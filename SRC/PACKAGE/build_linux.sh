#!/bin/bash
# Build Lean2048-linux-x86_64.tar.gz from pinned sources, without network access.
#
#   bash SRC/PACKAGE/build_linux.sh <sources> <out>
#
# <sources>  the lean-gtk archive named in veriapps-build.toml, as <sources>/lean-gtk/<file> or <sources>/<file>
# Needs a C compiler named cc, binutils and python3 (Debian 12: gcc, python3).
# Lean is taken from $LEAN_TOOLCHAIN (default /opt/lean), lean-gtk is unpacked and built in $WORK (default /build).
set -euo pipefail
[ $# = 2 ] || { echo "usage: bash SRC/PACKAGE/build_linux.sh <sources> <out>" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd -P); deps=$(cd "$1" && pwd -P); mkdir -p "$2"; out=$(cd "$2" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
lean=${LEAN_TOOLCHAIN:-/opt/lean}; work=${WORK:-/build}
export TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-$(git -C "$root" log -1 --format=%ct)}

unpack() {  # name, file, sha256
    local path=$deps/$1/$2; [ -f "$path" ] || path=$deps/$2
    echo "$3  $path" | sha256sum -c -
    rm -rf "${work:?}/$1"; mkdir -p "$work/$1"
    tar -xf "$path" -C "$work/$1" --strip-components=1
}
# The commit is the one in SRC/LEAN/lakefile.toml.
commit=cbd1e9e317af28809b3c39671e57aa37ce20b222
grep -q "$commit" "$root/SRC/LEAN/lakefile.toml" || { echo "SRC/LEAN/lakefile.toml names another lean-gtk" >&2; exit 1; }
unpack lean-gtk lean-gtk-$commit.tar.gz 9531aa0cc157b79cd317c2f20d0cfc9c8b9af8079c3b406de5a0f13e17d3b6a5

python3 "$here/package.py" --toolchain "$lean" --gtk "$work/lean-gtk" --out "$out/Lean2048-linux-x86_64.tar.gz"
sha256sum "$out/Lean2048-linux-x86_64.tar.gz"
