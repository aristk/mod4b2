#!/bin/sh
# Build the preprint and source upload files from the same Git commit.
set -eu
cd "$(dirname "$0")/.."
commit=$(git rev-parse --verify HEAD)
version=$(git show "$commit:lakefile.toml" | sed -n 's/^version = "\([0-9][0-9.]*\)"$/\1/p')
test -n "$version"
base="mod4b2-$version"
mkdir -p dist
git show "$commit:mod4b2.pdf" > "dist/$base.pdf"
TZ=UTC git archive --format=zip --prefix="$base/" --output="dist/$base-source.zip" \
    "$commit" -- . ':(exclude)mod4b2.pdf'

cd dist
if command -v shasum >/dev/null 2>&1
then
    shasum -a 256 "$base.pdf" "$base-source.zip" > SHA256SUMS
else
    sha256sum "$base.pdf" "$base-source.zip" > SHA256SUMS
fi
printf 'Packaged commit %s\n' "$commit"
cat SHA256SUMS
