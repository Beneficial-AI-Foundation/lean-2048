#!/bin/bash
# Build Lean2048-macos-arm64.zip (holds "Lean 2048.app") from pinned sources, without network access.
#
#   bash SRC/PACKAGE/build_macos.sh <sources> <out>
#
# <sources>  the archives named in veriapps-build.toml, as <sources>/<name>/<file> or <sources>/<file>
# Needs the Xcode Command Line Tools and Lean ($LEAN_TOOLCHAIN, default: where elan puts it).
# The app is signed ad hoc, which is no identity: whoever releases it signs it.
set -euo pipefail
[ $# = 2 ] || { echo "usage: bash SRC/PACKAGE/build_macos.sh <sources> <out>" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd -P); deps=$(cd "$1" && pwd -P); mkdir -p "$2"; out=$(cd "$2" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
lean=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-$(git -C "$root" log -1 --format=%ct)}
export TZ=UTC LC_ALL=C LANG=C PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1 PATH=/usr/bin:/bin:/usr/sbin:/sbin
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX
jobs=${JOBS:-$(sysctl -n hw.ncpu)}

work=$(cd "$(mktemp -d "${TMPDIR:-/tmp}/lean2048.XXXXXX")" && pwd -P)
trap 'rm -rf "$work"' EXIT
# The folder differs from build to build, so it must not get into the result: it is written as /build.
flags="-g0 -ffile-prefix-map=$work=/build"
compat=$work/compat
mkdir -p "$compat/licenses"

unpack() {  # name, file, sha256
    local path=$deps/$1/$2; [ -f "$path" ] || path=$deps/$2
    echo "$3  $path" | shasum -a 256 -c -
    mkdir -p "$work/$1"; tar -xf "$path" -C "$work/$1" --strip-components=1
}
# The commit is the one in SRC/LEAN/lakefile.toml.
commit=64796e2cc86b91fc988ad6f5d3d288f555fd7f3a
grep -q "$commit" "$root/SRC/LEAN/lakefile.toml" || { echo "SRC/LEAN/lakefile.toml names another lean-gtk" >&2; exit 1; }
unpack lean-gtk lean-gtk-$commit.tar.gz c863f992e503c0b96d71ad7dfc7484a86fffd81c60ccbecddf82b1aad5631c8a
unpack gmp gmp-6.3.0.tar.xz a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
unpack libuv libuv-v1.53.0-dist.tar.gz 21425fa398be98b51181a1885df31428092d5435c4373a396351e427322e5f1b

# Lean's own copies of these two are made for a newer macOS.
(cd "$work/gmp"
 ./configure --build=aarch64-apple-darwin --host=aarch64-apple-darwin --prefix="$work/gmp-done" \
     --enable-static --disable-shared CFLAGS="-O2 $flags"
 make -j"$jobs"; make install)
(cd "$work/libuv"
 ./configure --prefix="$work/libuv-done" --enable-static --disable-shared CFLAGS="-O2 $flags"
 make -j"$jobs"; make install)
cp "$work/gmp-done/lib/libgmp.a" "$work/libuv-done/lib/libuv.a" "$compat/"
for text in COPYING COPYING.LESSERv3 COPYINGv2; do cp "$work/gmp/$text" "$compat/licenses/GMP-$text.txt"; done
for text in LICENSE LICENSE-extra; do cp "$work/libuv/$text" "$compat/licenses/libuv-$text.txt"; done

zip=$out/Lean2048-macos-arm64.zip
python3 "$here/package.py" --toolchain "$lean" --gtk "$work/lean-gtk" --compat "$compat" --out "$zip"
# The app must come out of the zip as it went in, with a signature that fits.
/usr/bin/ditto -x -k "$zip" "$work/unpacked"
diff -r "$root/build/Lean 2048.app" "$work/unpacked/Lean 2048.app"
codesign --verify --deep --strict "$work/unpacked/Lean 2048.app"
shasum -a 256 "$zip"
