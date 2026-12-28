#!/usr/bin/env python3
"""Download the files that ../../veriapps-build.toml names for one system, and check them.

    python3 SRC/PACKAGE/download.py linux-x86_64|macos-arm64|windows-x86_64 FOLDER

The build scripts then take them from FOLDER and need no network. A file that is already there is kept if it is right.
"""
import hashlib
import re
import sys
import time
import urllib.request
from pathlib import Path

PLACES = [
    (r"lean-gtk-(\w+)\.tar\.gz", r"https://github.com/Beneficial-AI-Foundation/lean-gtk/archive/\1.tar.gz"),
    (r"(gmp-.*)", r"https://ftp.gnu.org/gnu/gmp/\1"),
    (r"(libuv-(v[\d.]+)-dist\.tar\.gz)", r"https://dist.libuv.org/dist/\2/\1"),
    (r"(lean-([\d.]+)-windows\.zip)", r"https://github.com/leanprover/lean4/releases/download/v\2/\1"),
    (r"(python-([\d.]+)-embed-amd64\.zip)", r"https://www.python.org/ftp/python/\2/\1"),
    (r"(msys2-base-.*)", r"https://repo.msys2.org/distrib/x86_64/\1"),
    (r"(mingw-w64-clang-.*)", r"https://repo.msys2.org/mingw/clang64/\1"),
]


def main():
    system, folder = sys.argv[1], Path(sys.argv[2])
    folder.mkdir(parents=True, exist_ok=True)
    recipe = (Path(__file__).resolve().parents[2] / "veriapps-build.toml").read_text(encoding="utf-8")
    found = 0
    for table, body in re.findall(r"(?m)^\[\[(.*?)\]\]\n((?:.+\n)+)", recipe):
        entry = dict(re.findall(r'(?m)^(\w+) = "([^"]*)"', body))
        platforms = re.search(r"(?m)^platforms = \[(.*)\]", body)
        if table != f"platform.{system}.source" and not (table == "source" and platforms and system in platforms[1]):
            continue
        found += 1
        file = folder / entry["file"]
        url = next(re.sub(f"^{pattern}$", place, file.name) for pattern, place in PLACES if re.fullmatch(pattern, file.name))
        for wait in (5, 20, 60, None):
            if file.exists() and hashlib.sha256(file.read_bytes()).hexdigest() == entry["sha256"]:
                break
            if wait is None:
                sys.exit(f"{url}: not the file that veriapps-build.toml names")
            print(url, flush=True)
            try:
                with urllib.request.urlopen(url, timeout=120) as answer:
                    file.write_bytes(answer.read())
            except OSError as error:
                print(error, flush=True)
                time.sleep(wait)
    if not found:
        sys.exit(f"veriapps-build.toml names nothing for {system}")
    print(f"{found} files in {folder}")


if __name__ == "__main__":
    main()
