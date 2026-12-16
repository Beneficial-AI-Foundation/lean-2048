#!/usr/bin/env python3
"""The claims of Lean 2048 and the files made from them.

    python3 SRC/TOOLS/claims.py write              write SRC/LEAN/SPEC/Challenge.lean and SPEC/Challenge/
    python3 SRC/TOOLS/claims.py check              fail if those files are not up to date
    python3 SRC/TOOLS/claims.py axioms <lake>      fail unless every claim is proved with the three usual
                                                   axioms only (run after `lake build`)

The Challenge states every claim with `sorry` in place of its proof, next to copies of the definitions it
uses, so that a checker can compare it with the proofs. The statements and texts are copied from PROOF/.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN = Path(__file__).resolve().parents[2] / "SRC" / "LEAN"

# Topic of the Challenge: (file with the proofs, claims).
CLAIMS = {
    "Rules/Board": ("Rules", ["board_is_four_by_four", "every_tile_is_a_power_of_two", "new_game_has_two_tiles",
                              "new_game_prefers_no_cell"]),
    "Rules/Moves": ("Rules", ["move_follows_the_rule", "useless_move_changes_nothing", "move_keeps_the_sum",
                              "tiles_never_get_lost"]),
    "Rules/New_tiles": ("Rules", ["nine_of_ten_new_tiles_are_twos", "every_empty_cell_has_an_equal_chance"]),
    "Rules/Score": ("Rules", ["score_grows_by_the_merged_tiles", "best_is_the_highest_score"]),
    "Rules/Game_over_and_won": ("Rules", ["over_and_won_are_exact"]),
    "Rules/Keep_going": ("Rules", ["keep_going_continues", "keep_going_is_remembered"]),
    "Screen/Winning_and_losing": ("Screen", ["game_over_is_shown_exactly_when_no_move_is_left",
                                             "win_is_shown_exactly_when_2048_is_first_made",
                                             "win_is_shown_in_every_position", "messages_are_always_true"]),
    "Screen/Tiles_and_scores": ("Screen", ["picture_shows_the_board", "scores_are_shown", "points_float_up",
                                            "no_points_without_a_move"]),
    "Screen/Animation": ("Animation", ["animation_begins_with_the_old_picture", "every_tile_glides_once",
                                       "tiles_glide_to_where_they_belong", "tiles_stay_on_their_way"]),
    "Screen/Time": ("App", ["screen_follows_the_game", "picture_comes_to_rest"]),
    "App/Keys_and_buttons": ("App", ["keys_do_what_they_should", "held_keys_are_recognised",
                                     "buttons_are_there_when_needed", "buttons_do_what_they_say",
                                     "buttons_are_where_they_are_drawn", "everything_else_does_nothing"]),
    "App/Saving": ("Saving", ["saved_game_comes_back", "saving_keeps_the_higher_best_score",
                              "lost_game_is_not_opened_again", "best_score_survives_a_damaged_file"]),
    "App/Running": ("App", ["app_always_plays_by_the_rules"]),
}
NAMES = [name for _, names in CLAIMS.values() for name in names]

# Definitions the claims use: copied whole, these files contain no theorems.
DEFINITIONS = {"Game": "CODE/Game.lean", "Draw": "CODE/Draw.lean", "App": "CODE/App.lean",
               "Rules": "SPEC/Rules.lean"}
IMPORTS = {"CODE.Game": "Challenge.Definitions.Game", "CODE.Draw": "Challenge.Definitions.Draw",
           "CODE.App": "Challenge.Definitions.App"}


def statement(source, name):
    """The docstring and statement of a theorem, without its proof."""
    found = re.search(r"/-- (?:(?!-/).)*? -/\ntheorem " + name + r"\b", source, re.S)
    if not found:
        sys.exit(f"claim not found: {name}")
    depth = 0  # the proof begins at the first `:=` outside all brackets
    for at in range(found.end(), len(source)):
        depth += (source[at] in "([{⟨") - (source[at] in ")]}⟩")
        if depth == 0 and source.startswith(":=", at):
            return source[found.start():at] + ":= sorry\n"
    sys.exit(f"no proof found: {name}")


def files():
    made = {}
    for name, path in DEFINITIONS.items():
        text = (LEAN / path).read_text(encoding="utf-8")
        if re.search(r"^(private |protected )?(theorem|lemma|example|axiom)\b", text, re.M):
            sys.exit(f"{path} must contain definitions only")
        text = re.sub(r"^import (\S+)$", lambda m: "import " + IMPORTS[m.group(1)], text, flags=re.M)
        made[f"Challenge/Definitions/{name}.lean"] = text
    for topic, (proofs, names) in CLAIMS.items():
        source = (LEAN / "PROOF" / f"{proofs}.lean").read_text(encoding="utf-8")
        made[f"Challenge/{topic}.lean"] = (
            "import Challenge.Definitions.Rules\n\nnamespace Lean2048\n\n"
            + "\n".join(statement(source, name) for name in names) + "\nend Lean2048\n")
    made["Challenge.lean"] = "".join(f"import Challenge.{t.replace('/', '.')}\n" for t in CLAIMS)
    return made


def write():
    folder = LEAN / "SPEC"
    made = files()
    for old in (folder / "Challenge").rglob("*.lean"):
        if old.relative_to(folder).as_posix() not in made:
            old.unlink()
    for name, text in made.items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {len(made)} files, {len(NAMES)} claims")


def check():
    folder = LEAN / "SPEC"
    made = files()
    there = {p.relative_to(folder).as_posix() for p in (folder / "Challenge").rglob("*.lean")} | {"Challenge.lean"}
    wrong = sorted(there ^ made.keys()) + [
        n for n, t in made.items()
        if n in there and (folder / n).read_text(encoding="utf-8") != t]
    if wrong:
        sys.exit("not up to date, run claims.py write: " + ", ".join(wrong))
    print(f"Challenge up to date, {len(NAMES)} claims")


def axioms(lake):
    for path in sorted(LEAN.glob("CODE/*.lean")) + sorted(LEAN.glob("PROOF/*.lean")) + [LEAN / "SPEC/Rules.lean"]:
        bad = re.search(r"\b(sorry|native_decide|bv_decide|partial|unsafe|implemented_by|csimp|extern|axiom)\b",
                        path.read_text(encoding="utf-8"))
        if bad:
            sys.exit(f"{path.name} contains `{bad.group(1)}`")
    text = "import PROOF.All\n" + "".join(f"#print axioms Lean2048.{n}\n" for n in NAMES)
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Axioms.lean"
        path.write_text(text, encoding="utf-8")
        run = subprocess.run([lake, "env", "lean", str(path)], cwd=LEAN, capture_output=True, text=True,
                             encoding="utf-8")
    out = run.stdout + run.stderr
    found = re.findall(r"'Lean2048\.(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    if run.returncode or [n for n, _ in found] != NAMES:
        sys.exit("could not read the axioms:\n" + out)
    for name, used in found:
        extra = {a.strip() for a in used.split(",") if a.strip()} - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            sys.exit(f"{name} uses {', '.join(sorted(extra))}")
    print(f"{len(found)} claims proved, only with propext, Classical.choice and Quot.sound")


if __name__ == "__main__":
    command = sys.argv[1] if len(sys.argv) > 1 else ""
    if command == "write":
        write()
    elif command == "check":
        check()
    elif command == "axioms" and len(sys.argv) == 3:
        axioms(sys.argv[2])
    else:
        sys.exit(__doc__)
