#!/usr/bin/env python3
"""Check the saved game on the real disk: opening, saving, damaged files, two copies of the app, a full disk.

    python3 SRC/TEST/saving.py <the program> [folder on a small, nearly full disk]

Runs the app's own functions for opening and saving, without the window. The last test needs a small disk, on
Linux for example `mount -t tmpfs -o size=16k tmpfs /mnt/small`; without one it is left out.
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

GAME = "2048 1 60 20 0 2 4 8 16 0 0 0 0 0 0 0 0 0 0 0 2"


class App:
    """One running copy of the program."""

    def __init__(self, program, folder):
        self.run = subprocess.Popen([program, "--headless"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, env=dict(os.environ, LEAN2048_DATA=str(folder)))
        self.ask("")

    def ask(self, line, answers=True):
        self.run.stdin.write((line + "\n").encode())
        self.run.stdin.flush()
        return self.run.stdout.readline().decode().split("|")[0].strip() if answers else None

    def open(self):
        return self.ask("open")

    def left(self):
        return self.ask("key Left 0 0 0 0 0 0")

    def save(self):
        self.ask("write", answers=False)
        self.ask("roll")  # wait until it is done

    def close(self):
        return self.run.communicate()[1].decode()


def check(what, right):
    print(("ok    " if right else "WRONG ") + what)
    if not right:
        sys.exit(1)


def best(text):
    return int(text.split()[2])


def main():
    program = sys.argv[1]
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name) / "new folder"
        file, bad = folder / "game.txt", folder / "game.bad"

        app = App(program, folder)
        first = app.open()
        check("without a file a new game begins", best(first) == 0 and not file.exists())
        app.left()
        moved = app.left()
        app.save()
        check("the game is written, in a new folder", file.read_text() == moved)
        check("nothing else is left there", os.listdir(folder) == ["game.txt"])
        app.close()

        for end in ("", "\n", "\r\n", "  \n\n"):
            file.write_bytes((GAME + end).encode())
            app = App(program, folder)
            check(f"a game with {end!r} behind it is opened", app.open() == GAME)
            check("opening alone writes nothing", file.read_bytes() == (GAME + end).encode())
            app.close()

        lost = "2048 1 90 70 0 2 4 2 4 4 2 4 2 2 4 2 4 4 2 4 2"
        file.write_text(lost)
        app = App(program, folder)
        new = app.open()
        check("a lost game is not opened again, its best score stays", best(new) == 90 and new.split()[3] == "0")
        app.close()

        for text, kept in ((b"2048 2 70 something new", 70), (b"2048 1 80 20 0 3 3", 80), (b"rubbish", 0),
                           (b"\xff\xfe\x00\x01", 0)):
            file.write_bytes(text)
            bad.unlink(missing_ok=True)
            app = App(program, folder)
            check(f"{text!r}: a new game with best score {kept}", best(app.open()) == kept)
            app.left()
            app.save()
            app.close()
            check("the file that could not be read is kept as game.bad", bad.read_bytes() == text)
            check("the new game is saved", best(file.read_text()) >= kept)
        bad.unlink()

        file.write_text("2048 1 0 0 0 2 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0")
        one, two = App(program, folder), App(program, folder)
        one.open()
        two.open()
        file.write_text("2048 1 500 500 0 2 4 8 0 0 0 0 0 0 0 0 0 0 0 0 0")  # a third one saved a high score
        one.left()
        one.save()
        check("a second copy does not lower the best score in the file", best(file.read_text()) == 500)
        two.left()
        two.save()
        check("nor does a third one", best(file.read_text()) == 500)
        check("no copy leaves its own file behind", os.listdir(folder) == ["game.txt"])
        one.close()
        two.close()

    if len(sys.argv) > 2:
        folder = Path(sys.argv[2])
        file = folder / "game.txt"
        file.write_text(GAME)
        size = 4096
        with (folder / "filler").open("wb", buffering=0) as filler:
            while size:
                try:
                    filler.write(b"x" * size)
                except OSError:
                    size //= 2
        app = App(program, folder)
        check("on a full disk the game is opened", app.open() == GAME)
        app.left()
        app.save()
        message = app.close()
        check("the old game is still there", file.read_text() == GAME)
        check("the app says that it could not save", "could not be saved" in message)
        check("and leaves no half-written file", sorted(os.listdir(folder)) == ["filler", "game.txt"])
        (folder / "filler").unlink()
    else:
        print("      full disk: not tested, no small disk given")


if __name__ == "__main__":
    main()
