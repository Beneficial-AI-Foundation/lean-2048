#!/usr/bin/env python3
"""Check the proofs, build the program, put the app together and pack it. One script for all three systems.

    python3 SRC/PACKAGE/package.py --toolchain LEAN --gtk GTK --out FILE [--compat DIR] [--sysroot DIR]

LEAN is the Lean toolchain, GTK the source folder of lean-gtk at the commit in SRC/LEAN/lakefile.toml.
macOS also needs --compat: libgmp.a and libuv.a for macOS 14, with licence texts in licenses/.
Windows also needs --sysroot: the MSYS2 CLANG64 folder with the C compiler and headers, and a python3 in the PATH.
build_linux.sh, build_macos.sh and build_windows.ps1 make all of these from pinned sources and call this script.

The same inputs give the same bytes: sorted names, one time for all files (SOURCE_DATE_EPOCH), no build paths.
"""
import argparse
import gzip
import json
import os
import plistlib
import re
import shutil
import stat
import struct
import subprocess
import sys
import tarfile
import time
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "SRC" / "LEAN"
BUILD = ROOT / "build"
SYSTEM = {"darwin": "macos", "win32": "windows"}.get(sys.platform, "linux")
# Libraries that Windows itself has (Windows 10 1903 or later). Everything else must be in the package.
WINDOWS_LIBRARIES = {name + ".dll" for name in """kernel32 user32 gdi32 advapi32 shell32 ole32 oleaut32 comdlg32
    comctl32 imm32 netapi32 userenv ws2_32 psapi iphlpapi dbghelp crypt32 bcrypt ucrtbase icu uxtheme
    version""".split()} | {"winspool.drv"}


def run(*command, **options):
    print("+", " ".join(map(str, command)), flush=True)
    subprocess.run([str(part) for part in command], check=True, **options)


def output(*command):
    return subprocess.run([str(part) for part in command], check=True, capture_output=True, text=True).stdout


def version():
    """The version, which must be the same wherever it is written."""
    found = {re.search(pattern, path.read_text(encoding="utf-8")).group(1) for path, pattern in [
        (LEAN / "lakefile.toml", r'(?m)^version = "([^"]+)"'),
        (LEAN / "Window/App.lean", r'def version : String := "([^"]+)"')]}
    if len(found) != 1:
        sys.exit(f"different versions: {sorted(found)}")
    return found.pop()


def packages_file(gtk):
    """Tells Lake where lean-gtk is, so that it does not ask the network."""
    path = BUILD / "packages.json"
    path.write_text(json.dumps({"version": "1.2.0", "packages": [{
        "type": "path", "name": "«lean-gtk»", "scope": "", "inherited": False, "dir": str(gtk),
        "configFile": "lakefile.lean", "manifestFile": "lake-manifest.json"}]}, ensure_ascii=False), encoding="utf-8")
    return path


def build_program(options, number, program):
    """Check all proofs, test the pictures, and build the program with its window on lean-gtk."""
    packages = packages_file(options.gtk)
    exe = ".exe" if SYSTEM == "windows" else ""
    lake = options.toolchain / "bin" / ("lake" + exe)
    environment = dict(os.environ, PATH=str(options.toolchain / "bin") + os.pathsep + os.environ["PATH"])
    if options.sysroot:
        environment["LGTK_CLANG64"] = str(options.sysroot)
    in_project = {"cwd": LEAN, "env": environment}
    # On macOS lean-gtk's AppKit code has the program's main, so its own script links the program; see also start_mac.c.
    ours = ["LeanGtk"] if SYSTEM == "macos" else ["lean-2048"]
    run(lake, f"--packages={packages}", "build", **in_project)
    run(lake, f"--packages={packages}", "build", "Window", "picture-test", *ours, **in_project)
    for arguments in (["check"], ["axioms", lake, packages], ["window", lake, packages]):
        run(sys.executable, ROOT / "SRC/TOOLS/claims.py", *arguments, env=environment)
    built = LEAN / ".lake/build/bin"
    run(built / ("picture-test" + exe), env=dict(environment, LEAN2048_FONTS=str(ROOT / "assets/fonts")))
    if SYSTEM == "linux":
        shutil.copy(built / "lean-2048", program)
        run("strip", program)
    elif SYSTEM == "macos":
        root = BUILD / "root.c"
        run(lake, f"--packages={packages}", "env", "lean", "-c", root, "apps/Lean2048Mac.lean", **in_project)
        libraries = [subprocess.run([str(lake), f"--packages={packages}", "query", name + ":static"], check=True,
                                    stdout=subprocess.PIPE, text=True, **in_project).stdout.strip()
                     for name in ("Window", "CODE", "LeanGtk")]
        start = BUILD / "start_mac.o"
        run("/usr/bin/clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-c", "Window/start_mac.c", "-o", start, **in_project)
        # In lean-gtk's folder, so that its Lake calls need nothing from the network either.
        run(options.gtk / "scripts/macos-lean.sh", root, program, start, *libraries, "-L" + str(options.compat),
            "-Wl,-e,_lean2048_start", cwd=options.gtk, env=environment)
        run("/usr/bin/strip", "-S", "-x", program)
    else:
        plain = BUILD / "lean-2048.exe"
        shutil.copy(built / "lean-2048.exe", plain)
        forget_time(plain)
        run(sys.executable, options.gtk / "scripts/win-program.py", plain, program, "--name", "Lean 2048",
            "--version", number, "--icon", ROOT / "assets/icon/lean-2048.ico")


def forget_time(path):
    """The linker writes the time into a Windows program: put 0 there."""
    with path.open("r+b") as file:
        file.seek(0x3C)
        file.seek(struct.unpack("<I", file.read(4))[0] + 8)
        file.write(bytes(4))


def copy_fonts(folder):
    folder.mkdir()
    for name in ("ClearSans-Bold.ttf", "ClearSans-Regular.ttf"):
        shutil.copy(ROOT / "assets/fonts" / name, folder)


def copy_licenses(options, folder):
    folder.mkdir(parents=True)
    shutil.copy(ROOT / "LICENSE", folder / "Lean-2048-LICENSE.txt")
    shutil.copy(ROOT / "assets/fonts/LICENSE-ClearSans.txt", folder / "Clear-Sans-LICENSE.txt")
    shutil.copy(options.toolchain / "LICENSE", folder / "Lean-LICENSE.txt")
    # Also covers GMP, libuv and the other libraries that come with Lean.
    shutil.copy(options.toolchain / "LICENSES", folder / "Lean-libraries-LICENSES.txt")
    # lean-gtk and what it puts into the program: two fonts, icons, and tables of Unicode and of X11.
    shutil.copy(options.gtk / "LICENSE", folder / "lean-gtk-LICENSE.txt")
    for name in ("fonts/Inter-OFL.txt", "fonts/JetBrainsMono-OFL.txt", "icons/LICENSE", "unicode/LICENSE", "x11/LICENSE"):
        shutil.copy(options.gtk / "assets" / name,
                    folder / ("lean-gtk-" + name.removesuffix(".txt").replace("/", "-") + ".txt"))
    texts = []
    if SYSTEM == "macos":
        texts = sorted((options.compat / "licenses").iterdir())
    if SYSTEM == "windows":
        texts = sorted(p for p in (options.sysroot / "share/licenses/crt").iterdir() if p.is_file())
    for text in texts:
        shutil.copy(text, folder / (text.name if text.suffix == ".txt" else text.name + ".txt"))


def imports(path):
    """The libraries a Windows program or library asks for."""
    data = path.read_bytes()
    pe = struct.unpack_from("<I", data, 0x3C)[0]
    count, size = struct.unpack_from("<H", data, pe + 6)[0], struct.unpack_from("<H", data, pe + 20)[0]
    table = [struct.unpack_from("<IIII", data, pe + 24 + size + 40 * i + 8) for i in range(count)]

    def offset(address):
        return next(raw + address - start for length, start, raw_length, raw in table
                    if start <= address < start + max(length, raw_length))
    entry, names = offset(struct.unpack_from("<I", data, pe + 24 + 120)[0]), []
    while any(data[entry:entry + 20]):
        start = offset(struct.unpack_from("<I", data, entry + 12)[0])
        names.append(data[start:data.index(b"\0", start)].decode("ascii").lower())
        entry += 20
    return names


def stage_linux(options, number):
    tree = BUILD / "Lean2048"
    for folder in ("bin", "share/lean-2048", "share/applications", "share/icons/hicolor/512x512/apps"):
        (tree / folder).mkdir(parents=True)
    program = tree / "bin/lean-2048"
    build_program(options, number, program)
    needs = set(re.findall(r"NEEDED\s+(\S+)", output("objdump", "-p", program)))
    if not needs <= {"libc.so.6", "libm.so.6", "libpthread.so.0", "libdl.so.2", "librt.so.1", "ld-linux-x86-64.so.2"}:
        sys.exit(f"the program needs libraries that are not in the package: {sorted(needs)}")
    copy_fonts(tree / "share/lean-2048/fonts")
    shutil.copy(ROOT / "SRC/PACKAGE/lean-2048.desktop", tree / "share/applications")
    shutil.copy(ROOT / "assets/icon/lean-2048.png", tree / "share/icons/hicolor/512x512/apps")
    copy_licenses(options, tree / "share/licenses/lean-2048")
    return tree, program


def stage_windows(options, number):
    tree = BUILD / "Lean2048"
    tree.mkdir()
    program = tree / "Lean2048.exe"
    build_program(options, number, program)
    missing = [n for n in imports(program) if n not in WINDOWS_LIBRARIES and not n.startswith("api-ms-win-")]
    if missing:
        sys.exit(f"the program needs libraries that are not in the package: {', '.join(missing)}")
    copy_fonts(tree / "fonts")
    copy_licenses(options, tree / "licenses")
    return tree, program


def stage_macos(options, number):
    tree = BUILD / "Lean 2048.app"
    contents = tree / "Contents"
    for folder in ("MacOS", "Resources"):
        (contents / folder).mkdir(parents=True)
    build_program(options, number, contents / "MacOS/Lean2048")
    copy_fonts(contents / "Resources/fonts")
    copy_licenses(options, contents / "Resources/Licenses")
    shutil.copy(ROOT / "assets/icon/lean-2048.icns", contents / "Resources")
    with (contents / "Info.plist").open("wb") as file:
        plistlib.dump({
            "CFBundleDevelopmentRegion": "en", "CFBundleDisplayName": "Lean 2048", "CFBundleExecutable": "Lean2048",
            "CFBundleIconFile": "lean-2048.icns", "CFBundleIdentifier": "io.github.avrevic.lean-2048",
            "CFBundleInfoDictionaryVersion": "6.0", "CFBundleName": "Lean 2048", "CFBundlePackageType": "APPL",
            "CFBundleShortVersionString": number, "CFBundleVersion": number,
            "LSApplicationCategoryType": "public.app-category.puzzle-games", "LSMinimumSystemVersion": "14.0",
            "NSHighResolutionCapable": True,
            "NSHumanReadableCopyright": "MIT licence. The original 2048: (c) 2014 Gabriele Cirulli."}, file)
    run("/usr/bin/codesign", "--force", "--sign", "-", tree)
    run("/usr/bin/codesign", "--verify", "--deep", "--strict", tree)
    libraries = output("/usr/bin/otool", "-L", contents / "MacOS/Lean2048").splitlines()[1:]
    if any(not re.match(r"\s*(/usr/lib/|/System/Library/)", line) for line in libraries):
        sys.exit("the program asks for libraries that are not in the app:\n" + "\n".join(libraries))
    if not re.search(r"\bminos 14\.0\b", output("/usr/bin/otool", "-l", contents / "MacOS/Lean2048")):
        sys.exit("the program is not made for macOS 14.0")
    return tree, contents / "MacOS/Lean2048"


def entries(tree):
    """Every folder and file below `tree` with its name in the archive, sorted."""
    paths = [tree, *tree.rglob("*")]
    return sorted(((p.relative_to(tree.parent).as_posix(), p) for p in paths), key=lambda entry: entry[0].encode())


def is_program(path):
    if SYSTEM == "windows":
        return path.suffix == ".exe"
    return bool(path.stat().st_mode & stat.S_IXUSR)


def pack_tar(tree, archive, when):
    with archive.open("wb") as raw, gzip.GzipFile("", "wb", 9, raw, mtime=0) as packed, \
            tarfile.open(fileobj=packed, mode="w", format=tarfile.GNU_FORMAT) as file:
        for name, path in entries(tree):
            info = tarfile.TarInfo(name)
            info.mtime = when
            if path.is_dir():
                info.type, info.mode = tarfile.DIRTYPE, 0o755
                file.addfile(info)
            else:
                info.size, info.mode = path.stat().st_size, 0o755 if is_program(path) else 0o644
                with path.open("rb") as content:
                    file.addfile(info, content)


def pack_zip(tree, archive, when):
    moment = time.gmtime(max(when, 315532800))[:6]
    with zipfile.ZipFile(archive, "w") as file:
        for name, path in entries(tree):
            info = zipfile.ZipInfo(name + ("/" if path.is_dir() else ""), moment)
            info.create_system = 3
            if path.is_dir():
                info.external_attr = ((stat.S_IFDIR | 0o755) << 16) | 0x10
                file.writestr(info, b"")
            else:
                info.external_attr = (stat.S_IFREG | (0o755 if is_program(path) else 0o644)) << 16
                file.writestr(info, path.read_bytes(), zipfile.ZIP_DEFLATED, 9)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("toolchain", "gtk", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("compat", "sysroot"):
        parser.add_argument("--" + name, type=Path)
    options = parser.parse_args()
    for name in ("toolchain", "out", "gtk", "compat", "sysroot"):
        if getattr(options, name):
            setattr(options, name, getattr(options, name).resolve())
    when = int(os.environ["SOURCE_DATE_EPOCH"])
    number = version()
    if BUILD.exists():
        shutil.rmtree(BUILD)
    BUILD.mkdir()
    stage = {"linux": stage_linux, "macos": stage_macos, "windows": stage_windows}[SYSTEM]
    tree, program = stage(options, number)
    if SYSTEM != "windows":  # a program with a window has no text output there when it is started by hand
        if output(program, "--version").strip() != f"Lean 2048 {number}":
            sys.exit("the program does not report its version")
    run(sys.executable, ROOT / "SRC/TEST/play.py", program, 20)
    run(sys.executable, ROOT / "SRC/TEST/saving.py", program)
    (pack_tar if SYSTEM == "linux" else pack_zip)(tree, options.out, when)
    print("packed", options.out)


if __name__ == "__main__":
    main()
