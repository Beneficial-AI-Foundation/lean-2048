#!/usr/bin/env python3
"""Check the proofs, build the program, put the app together and pack it. One script for all three systems.

    python3 SRC/PACKAGE/package.py --toolchain LEAN --out FILE (--gtk GTK | --tcltk TCLTK) [--compat DIR] [--sysroot DIR]

LEAN is the Lean toolchain. The window on Linux is SRC/LEAN/Window: GTK is the source folder of lean-gtk at the commit in
SRC/LEAN/lakefile.toml. The window on macOS and Windows is SRC/NATIVE: TCLTK is an install of Tcl/Tk 9.0.4 with its
licence texts in TCLTK/licenses.
macOS also needs --compat: libgmp.a and libuv.a for macOS 14, with licence texts in licenses/.
Windows also needs --sysroot: the MSYS2 CLANG64 folder with the C headers.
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
import subprocess
import sys
import tarfile
import time
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "SRC" / "LEAN"
NATIVE = ROOT / "SRC" / "NATIVE"
BUILD = ROOT / "build"
SYSTEM = {"darwin": "macos", "win32": "windows"}.get(sys.platform, "linux")
MODULES = ["Game", "Draw", "App", "Main"]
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
        (NATIVE / "window.c", r'#define VERSION "([^"]+)"'),
        (NATIVE / "window.rc", r'"ProductVersion", "([^"]+)"'),
        (LEAN / "lakefile.toml", r'(?m)^version = "([^"]+)"'),
        (LEAN / "Window/App.lean", r'def version : String := "([^"]+)"')]}
    if len(found) != 1:
        sys.exit(f"different versions: {sorted(found)}")
    return found.pop()


def packages_file(gtk):
    """Tells Lake where lean-gtk is, so that it does not ask the network. Without lean-gtk (macOS and Windows) it is an
    empty package: nothing that is built there uses it, and Lake stops if something does."""
    if not gtk:
        gtk = BUILD / "no-lean-gtk"
        gtk.mkdir()
        (gtk / "lakefile.toml").write_text('name = "lean-gtk"\n', encoding="utf-8")
    path = BUILD / "packages.json"
    path.write_text(json.dumps({"version": "1.2.0", "packages": [{
        "type": "path", "name": "«lean-gtk»", "scope": "", "inherited": False, "dir": str(gtk),
        "configFile": "lakefile.lean" if (gtk / "lakefile.lean").exists() else "lakefile.toml",
        "manifestFile": "lake-manifest.json"}]}, ensure_ascii=False), encoding="utf-8")
    return path


def check_proofs(toolchain, packages):
    lake = toolchain / "bin" / ("lake.exe" if SYSTEM == "windows" else "lake")
    environment = dict(os.environ, PATH=str(toolchain / "bin") + os.pathsep + os.environ["PATH"])
    run(lake, f"--packages={packages}", "build", cwd=LEAN, env=environment)
    for arguments in (["check"], ["axioms", lake, packages]):
        run(sys.executable, ROOT / "SRC/TOOLS/claims.py", *arguments, env=environment)
    return lake, environment


def build_window(lake, environment, packages, program):
    """The program with the window on lean-gtk, its proofs, and a test of its pictures."""
    run(lake, f"--packages={packages}", "build", "Window", "lean-2048", "picture-test", cwd=LEAN, env=environment)
    run(sys.executable, ROOT / "SRC/TOOLS/claims.py", "window", lake, packages, env=environment)
    run(LEAN / ".lake/build/bin/picture-test", env=dict(environment, LEAN2048_FONTS=str(ROOT / "assets/fonts")))
    shutil.copy(LEAN / ".lake/build/bin/lean-2048", program)
    run("strip", program)
    needs = set(re.findall(r"NEEDED\s+(\S+)", output("objdump", "-p", program)))
    if not needs <= {"libc.so.6", "libm.so.6", "libpthread.so.0", "libdl.so.2", "librt.so.1", "ld-linux-x86-64.so.2"}:
        sys.exit(f"the program needs libraries that are not in the package: {sorted(needs)}")


def compile_program(options, program):
    """The C files that Lean made from CODE/, and the window, into one program."""
    toolchain, tcltk = options.toolchain, options.tcltk
    sources = []
    for name in MODULES:
        # A fixed place, so that no path of this computer gets into the program.
        shutil.copy(LEAN / ".lake/build/ir/CODE" / (name + ".c"), BUILD / (name + ".c"))
        sources.append(BUILD / (name + ".c"))
    paths = [f"-ffile-prefix-map={ROOT}=.", f"-ffile-prefix-map={toolchain}=lean"]
    leanc = toolchain / "bin" / ("leanc.exe" if SYSTEM == "windows" else "leanc")
    flags = ["-O2", "-DNDEBUG", *paths]
    include = ["-I", tcltk / "include"]
    if SYSTEM == "macos":
        os.environ["LEAN_CC"] = "/usr/bin/clang"
        sdk = output("/usr/bin/xcrun", "--show-sdk-path").strip()
        run(leanc, *flags, "-isysroot", sdk, *include, "-o", program, *sources, NATIVE / "window.c",
            "-L", options.compat, "-L", toolchain / "lib", "-L", tcltk / "lib", "-ltcl9.0", "-ltcl9tk9.0",
            "-framework", "CoreFoundation", "-framework", "CoreText",
            "-Wl,-rpath,@executable_path/../Frameworks", "-Wl,-S")
    else:
        # leanc has no Windows headers: compile the window with the same clang and the MinGW-w64 headers.
        root = str(toolchain)
        flags.append(f"-ffile-prefix-map={root[0].lower() + root[1:]}=lean")
        headers = sorted((options.sysroot / "lib/clang").glob("*/include"))[-1]
        run(toolchain / "bin/clang.exe", "--target=x86_64-w64-windows-gnu", *flags, "-nostdinc",
            "-isystem", headers, "-isystem", options.sysroot / "include", "-I", toolchain / "include", *include,
            "-c", NATIVE / "window.c", "-o", BUILD / "window.o")
        run(options.sysroot / "bin/windres.exe", "-i", "window.rc", "-O", "coff", "-o", BUILD / "icon.o", cwd=NATIVE)
        run(leanc, *flags, "-o", program, *sources, BUILD / "window.o", BUILD / "icon.o", "-L", tcltk / "lib",
            "-ltcl90", "-ltcl9tk90", "-Wl,--subsystem,windows", "-Wl,--no-insert-timestamp", "-Wl,--build-id=none")


def copy_resources(options, folder):
    """The font, and for the window with Tcl/Tk its scripts and the icon."""
    if options.tcltk:
        for name in ("tcl9.0", "tk9.0", "tcl9"):
            shutil.copytree(options.tcltk / "lib" / name, folder / name, ignore=shutil.ignore_patterns(
                "demos", "tzdata", "*.sh", "*.a", "*.lib", "pkgIndex.tcl.in"))
        shutil.copy(NATIVE / "window.tcl", folder)
    (folder / "fonts").mkdir()
    for name in ("ClearSans-Bold.ttf", "ClearSans-Regular.ttf"):
        shutil.copy(ROOT / "assets/fonts" / name, folder / "fonts")
    if SYSTEM == "windows":
        shutil.copy(ROOT / "assets/icon/lean-2048.png", folder / "icon.png")


def copy_licenses(options, folder):
    folder.mkdir(parents=True)
    shutil.copy(ROOT / "LICENSE", folder / "Lean-2048-LICENSE.txt")
    shutil.copy(ROOT / "assets/fonts/LICENSE-ClearSans.txt", folder / "Clear-Sans-LICENSE.txt")
    shutil.copy(options.toolchain / "LICENSE", folder / "Lean-LICENSE.txt")
    # Also covers GMP, libuv and the other libraries that come with Lean.
    shutil.copy(options.toolchain / "LICENSES", folder / "Lean-libraries-LICENSES.txt")
    if options.gtk:
        # lean-gtk and what it puts into the program: two fonts, icons, and tables of Unicode and of X11.
        shutil.copy(options.gtk / "LICENSE", folder / "lean-gtk-LICENSE.txt")
        for name in ("fonts/Inter-OFL.txt", "fonts/JetBrainsMono-OFL.txt", "icons/LICENSE", "unicode/LICENSE",
                     "x11/LICENSE"):
            shutil.copy(options.gtk / "assets" / name,
                        folder / ("lean-gtk-" + name.removesuffix(".txt").replace("/", "-") + ".txt"))
    texts = sorted((options.tcltk / "licenses").iterdir()) if options.tcltk else []
    if SYSTEM == "macos":
        texts += sorted((options.compat / "licenses").iterdir())
    if SYSTEM == "windows":
        texts += sorted(p for p in (options.sysroot / "share/licenses/crt").iterdir() if p.is_file())
    for text in texts:
        shutil.copy(text, folder / (text.name if text.suffix == ".txt" else text.name + ".txt"))


def imports(path):
    """The libraries a Windows program or library asks for."""
    import struct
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


def stage_linux(options, number, tools):
    tree = BUILD / "Lean2048"
    for folder in ("bin", "share/lean-2048", "share/applications", "share/icons/hicolor/512x512/apps"):
        (tree / folder).mkdir(parents=True)
    build_window(*tools, tree / "bin/lean-2048")
    copy_resources(options, tree / "share/lean-2048")
    shutil.copy(ROOT / "SRC/PACKAGE/lean-2048.desktop", tree / "share/applications")
    shutil.copy(ROOT / "assets/icon/lean-2048.png", tree / "share/icons/hicolor/512x512/apps")
    copy_licenses(options, tree / "share/licenses/lean-2048")
    return tree, tree / "bin/lean-2048"


def stage_windows(options, number, tools):
    tree = BUILD / "Lean2048"
    (tree / "lib").mkdir(parents=True)
    compile_program(options, tree / "Lean2048.exe")
    for name in ("tcl90.dll", "tcl9tk90.dll"):
        shutil.copy(options.tcltk / "bin" / name, tree)
    copy_resources(options, tree / "lib")
    copy_licenses(options, tree / "licenses")
    for name in ("Lean2048.exe", "tcl90.dll", "tcl9tk90.dll"):
        missing = [n for n in imports(tree / name) if n not in WINDOWS_LIBRARIES and not n.startswith("api-ms-win-")
                   and not (tree / n).exists()]
        if missing:
            sys.exit(f"{name} needs libraries that are not in the package: {', '.join(missing)}")
    return tree, tree / "Lean2048.exe"


def stage_macos(options, number, tools):
    tree = BUILD / "Lean 2048.app"
    contents = tree / "Contents"
    for folder in ("MacOS", "Frameworks", "Resources"):
        (contents / folder).mkdir(parents=True)
    compile_program(options, contents / "MacOS/Lean2048")
    for name in ("libtcl9.0.dylib", "libtcl9tk9.0.dylib"):
        shutil.copy(options.tcltk / "lib" / name, contents / "Frameworks")
    copy_resources(options, contents / "Resources")
    copy_licenses(options, contents / "Resources/Licenses")
    shutil.copy(ROOT / "assets/icon/lean-2048.icns", contents / "Resources")
    with (contents / "Info.plist").open("wb") as file:
        plistlib.dump({
            "ATSApplicationFontsPath": "fonts", "CFBundleDevelopmentRegion": "en", "CFBundleDisplayName": "Lean 2048", "CFBundleExecutable": "Lean2048",
            "CFBundleIconFile": "lean-2048.icns", "CFBundleIdentifier": "io.github.avrevic.lean-2048",
            "CFBundleInfoDictionaryVersion": "6.0", "CFBundleName": "Lean 2048", "CFBundlePackageType": "APPL",
            "CFBundleShortVersionString": number, "CFBundleVersion": number,
            "LSApplicationCategoryType": "public.app-category.puzzle-games", "LSMinimumSystemVersion": "14.0",
            "NSHighResolutionCapable": True,
            "NSHumanReadableCopyright": "MIT licence. The original 2048: (c) 2014 Gabriele Cirulli."}, file)
    for path in [*sorted((contents / "Frameworks").iterdir()), tree]:
        run("/usr/bin/codesign", "--force", "--sign", "-", path)
    run("/usr/bin/codesign", "--verify", "--deep", "--strict", tree)
    libraries = output("/usr/bin/otool", "-L", contents / "MacOS/Lean2048").splitlines()[1:]
    if any(not re.match(r"\s*(@rpath/libtcl9|/usr/lib/|/System/Library/)", line) for line in libraries):
        sys.exit("the program asks for libraries that are not in the app:\n" + "\n".join(libraries))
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
    for name in ("toolchain", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("gtk", "tcltk", "compat", "sysroot"):
        parser.add_argument("--" + name, type=Path)
    options = parser.parse_args()
    if not (options.gtk if SYSTEM == "linux" else options.tcltk) or (options.gtk and options.tcltk):
        parser.error("Linux needs --gtk, macOS and Windows need --tcltk")
    for name in ("toolchain", "out", "gtk", "tcltk", "compat", "sysroot"):
        if getattr(options, name):
            setattr(options, name, getattr(options, name).resolve())
    when = int(os.environ["SOURCE_DATE_EPOCH"])
    number = version()
    if BUILD.exists():
        shutil.rmtree(BUILD)
    BUILD.mkdir()
    packages = packages_file(options.gtk)
    tools = (*check_proofs(options.toolchain, packages), packages)
    stage = {"linux": stage_linux, "macos": stage_macos, "windows": stage_windows}[SYSTEM]
    tree, program = stage(options, number, tools)
    if SYSTEM != "windows":  # a program with a window has no text output there when it is started by hand
        if output(program, "--version").strip() != f"Lean 2048 {number}":
            sys.exit("the program does not report its version")
    run(sys.executable, ROOT / "SRC/TEST/play.py", program, 20)
    run(sys.executable, ROOT / "SRC/TEST/saving.py", program)
    (pack_tar if SYSTEM == "linux" else pack_zip)(tree, options.out, when)
    print("packed", options.out)


if __name__ == "__main__":
    main()
