#!/usr/bin/env bash
# Build PACKAGE (a dependency of PROJECT) from source, pack it with dep_cache.py into OUT_DIR/PACKAGE.tgz, then check the
# archive: move PROJECT to another path, delete the package's build, restore from the archive, and require that Lake would
# rebuild nothing for TARGET. Prints the archive's SHA-256 on the last line. Run from the repository root.
#   tools/dep_cache_ci.sh PROJECT PACKAGE TARGET OUT_DIR
set -euo pipefail
project=$1 package=$2 target=$3 out=$4
tools=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
(cd "$project" && lake exe cache get && lake build "$target")
python3 "$tools/dep_cache.py" pack "$project" "$package" "$out/$package.tgz" | tee "$out/pack.txt"
sha=$(cut -d' ' -f1 "$out/pack.txt")
moved=$(mktemp -d "$HOME/moved.XXXXXX")/$(basename "$project")
mv "$project" "$moved"
trap 'mv "$moved" "$project"' EXIT
build=$(python3 -c "import sys, pathlib; sys.path.insert(0, '$tools'); import dep_cache; print(dep_cache.package_info(pathlib.Path('$moved'), '$package')[0])")
rm -rf "$build"
python3 "$tools/dep_cache.py" restore "$moved" "$package" "$out/$package.tgz" --sha256 "$sha" --check "$target"
echo "$sha"
