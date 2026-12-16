#!/usr/bin/env python3
"""Play many games through the compiled app and check every step with a second set of rules.

    python3 SRC/TEST/play.py <the program> [games] [seed]

The referee below is written independently of the Lean code. It plays the same moves with the same
random numbers, and after every move the board, the scores, "over", "won" and the picture must agree.
"""
import random
import subprocess
import sys

UP, RIGHT, DOWN, LEFT = "Up", "Right", "Down", "Left"
KEYS = {UP: ["Up", "w", "k"], RIGHT: ["Right", "d", "l"], DOWN: ["Down", "s", "j"], LEFT: ["Left", "a", "h"]}
BUTTONS = {"new": (47500, 14000), "alone": (29000, 56000), "keep": (20000, 56000), "again": (35000, 56000)}


class Referee:
    """2048 on a dictionary of tiles: each tile steps forward until something stops it."""

    def __init__(self, best=0):
        self.tiles, self.score, self.best, self.keep = {}, 0, best, False

    def add(self, cell, kind):
        free = [(r, c) for c in range(4) for r in range(4) if (r, c) not in self.tiles]
        if free:
            self.tiles[free[cell % len(free)]] = 4 if kind % 10 == 9 else 2

    def slid(self, direction):
        dr, dc = {UP: (-1, 0), DOWN: (1, 0), LEFT: (0, -1), RIGHT: (0, 1)}[direction]
        tiles, merged, points = dict(self.tiles), set(), 0
        for r, c in sorted(tiles, key=lambda p: -(p[0] * dr + p[1] * dc)):
            v = tiles.pop((r, c))
            while 0 <= r + dr < 4 and 0 <= c + dc < 4 and (r + dr, c + dc) not in tiles:
                r, c = r + dr, c + dc
            ahead = (r + dr, c + dc)
            if tiles.get(ahead) == v and ahead not in merged:
                tiles[ahead] = 2 * v
                merged.add(ahead)
                points += 2 * v
            else:
                tiles[r, c] = v
        return tiles, points

    @property
    def over(self):
        return all(self.slid(d)[0] == self.tiles for d in KEYS)

    @property
    def won(self):
        return max(self.tiles.values()) >= 2048 and not self.keep and not self.over

    def move(self, direction, cell, kind):
        if self.over or self.won:
            return
        tiles, points = self.slid(direction)
        if tiles != self.tiles:
            self.tiles = tiles
            self.score += points
            self.best = max(self.best, self.score)
            self.add(cell, kind)

    def text(self):
        cells = " ".join(str(self.tiles.get((r, c), 0)) for r in range(4) for c in range(4))
        return f"2048 1 {self.best} {self.score} {int(self.keep)} {cells}|{int(self.over)} {int(self.won)}"


WEIGHTS = [[2 ** (w / 2) for w in row] for row in
           ([15, 14, 13, 12], [8, 9, 10, 11], [7, 6, 5, 4], [0, 1, 2, 3])]


def value(tiles):
    return sum(v * WEIGHTS[r][c] for (r, c), v in tiles.items()) + (16 - len(tiles)) * 300


def best_next(game):
    """The best value one more move can reach, or a large loss if there is none."""
    values = [value(tiles) + points * 40 for tiles, points in map(game.slid, KEYS) if tiles != game.tiles]
    return max(values) if values else -1e6


def good_move(game, rng, careful):
    """A sensible move, so that games get long and reach high tiles; a careful player looks further."""
    if not careful and rng.random() < 0.02:
        return rng.choice(list(KEYS))
    choices = []
    for direction in KEYS:
        tiles, points = game.slid(direction)
        if tiles == game.tiles:
            continue
        worth = value(tiles)
        if careful:
            free = [(r, c) for r in range(4) for c in range(4) if (r, c) not in tiles]
            after = Referee()
            worth = 0
            for cell in free[:6]:
                after.tiles = {**tiles, cell: 2}
                worth += best_next(after) / len(free[:6])
        choices.append((worth + points * 40, direction))
    return max(choices)[1] if choices else rng.choice(list(KEYS))


def play(program, script):
    """Give the script to the program and return the lines it answers, the same way on every system."""
    run = subprocess.run([program, "--headless"], input="\n".join(script).encode(), capture_output=True)
    if run.returncode:
        sys.exit(f"the program failed: {run.stderr.decode()}")
    return run.stdout.decode().splitlines()


def numbers_in(picture):
    """The numbers of the tiles in a picture, by cell."""
    found = {}
    for line in picture:
        if line.startswith("text tile "):
            words = line.split()
            x, y = int(words[2]), int(words[3])
            found[(y - 21700) // 12100, (x - 5500) // 12100] = int(words[-1].strip("{}"))
    return found


def main():
    program, games, seed = sys.argv[1], int((sys.argv[2:] or ["300"])[0]), int((sys.argv[3:] or ["1"])[0])
    rng = random.Random(seed)
    first = Referee()
    first.add(0, 0)
    first.add(0, 0)
    game, script, expected, now = first, [""], [first.text()], 0
    moves = wins = losses = keeps = pictures = 0
    highest = 0

    def event(words, change):
        nonlocal now
        now += rng.choice([5, 60, 150, 250, 400, 1300, 2500])
        rolls = [rng.randrange(2 ** 64) for _ in range(4)]
        script.append(f"{words} {now} " + " ".join(map(str, rolls)))
        change(rolls)
        expected.append(game.text())

    def new_game(rolls):
        nonlocal game
        game = Referee(game.best)
        game.add(rolls[0], rolls[1])
        game.add(rolls[2], rolls[3])

    for number in range(games):
        careful = number % 5 == 4
        if number:
            if rng.random() < 0.5:
                event("key r 0", new_game)
            else:
                event("click %d %d" % BUTTONS["new"], new_game)
        while not game.over:
            if game.won:
                wins += 1
                event("key Left 0", lambda rolls: game.move(LEFT, *rolls[:2]))  # must do nothing
                now += 5000
                if rng.random() < 0.7:
                    keeps += 1

                    def keep(rolls):
                        game.keep = True
                    event("click %d %d" % BUTTONS["keep"], keep)
                else:
                    event("click %d %d" % BUTTONS["again"], new_game)
                    break
                continue
            direction = good_move(game, rng, careful)
            if rng.random() < 0.01:
                event(f"key {rng.choice(KEYS[direction])} 1", lambda rolls: None)  # with Shift: nothing
            event(f"key {rng.choice(KEYS[direction])} 0", lambda rolls: game.move(direction, *rolls[:2]))
            moves += 1
            highest = max(highest, *game.tiles.values())
            if rng.random() < 0.02:
                pictures += 1
                script.append(f"draw {now + rng.choice([300, 700, 2000, 9000])}")
                expected.append(dict(game.tiles))
        losses += game.over
    lines = iter(play(program, script))
    for number, want in enumerate(expected):
        if isinstance(want, dict):
            picture = []
            for line in lines:
                if line == "end":
                    break
                picture.append(line)
            got = numbers_in(picture)
        else:
            got = "|".join(next(lines, "").split("|")[:2])
        if got != want:
            sys.exit(f"step {number}, {script[number]!r}\n expected {want}\n got      {got}")
    if next(lines, None) is not None:
        sys.exit("the program printed more than expected")
    print(f"{games} games, {moves} moves, {pictures} pictures: all agree. {wins} times 2048, {keeps} times "
          f"Keep going, {losses} lost, highest tile {highest}")

    # The app's own random numbers: are the tiles really 9 to 1 and the cells even?
    count = 20000
    rolls = [tuple(map(int, line.split())) for line in play(program, [""] + ["roll"] * count)[1:]]
    fours = sum(r[1] % 10 == 9 for r in rolls) / count
    cells = [sum(r[0] % 14 == k for r in rolls) / count * 14 for k in range(14)]
    print(f"{count} random numbers of the app: {fours:.1%} fours, cells between {min(cells):.2f} and "
          f"{max(cells):.2f} of their share")
    if len(rolls) != count or not 0.09 < fours < 0.11 or min(cells) < 0.85 or max(cells) > 1.15:
        sys.exit("the random numbers look wrong")


if __name__ == "__main__":
    main()
