#!/usr/bin/env bash
# Download the paper's source from arXiv into .paper/ (ignored by Git), checking its SHA-256.
#
#   bash tools/fetch_paper.sh        prints the path of the root LaTeX file
#
# The source is fetched and never committed: arXiv holds only a non-exclusive licence to
# distribute it (paper/README.md).
set -euo pipefail
ID=2007.07731v3
SHA256=b491b813f486a188cee9d7f984d96caee481df5295444590b4b7d71e7ed6c75b
ROOT_TEX=mft_fbsde_revision.tex

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DEST="$ROOT/.paper/arxiv-$ID"
if [[ ! -f "$DEST/$ROOT_TEX" ]]; then
  tmp="$(mktemp)"
  trap 'rm -f "$tmp"' EXIT
  curl -sSfL --retry 3 --retry-delay 10 -A "mvfbsde-aposteriori-lean paper fetch" \
    -o "$tmp" "https://arxiv.org/e-print/$ID"
  echo "$SHA256  $tmp" | sha256sum --check --quiet -
  mkdir -p "$DEST"
  tar -xzf "$tmp" -C "$DEST"
fi
echo "$DEST/$ROOT_TEX"
