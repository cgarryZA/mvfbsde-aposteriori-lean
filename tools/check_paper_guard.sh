#!/usr/bin/env bash
# The paper is third-party copyright and may not be redistributed (paper/README.md). A copy is
# kept in paper/private/ while this repository is private. This check fails when the repository
# is public, or its visibility is not known, and a copy
#   - is tracked by Git,
#   - is not ignored by Git (`/paper/private/` missing from .gitignore), or
#   - is in the history of any ref, under any name (the blob ids of paper/private-blobs.txt),
# or when MachineChecked's working files, which hold the paper's source, are tracked.
#
#   bash tools/check_paper_guard.sh public|private|internal|unknown
#
# It needs the full history (`fetch-depth: 0` with actions/checkout).
set -euo pipefail
visibility="${1:-unknown}"
cd "$(dirname "$0")/.."
PRIVATE_DIR=paper/private
BLOBS=paper/private-blobs.txt

problems=()

if [[ -n "$(git ls-files -- "$PRIVATE_DIR")" ]]; then
  problems+=("files under $PRIVATE_DIR/ are tracked: $(git ls-files -- "$PRIVATE_DIR" | tr '\n' ' ')")
fi
if ! git check-ignore -q --no-index "$PRIVATE_DIR/paper.pdf"; then
  problems+=("$PRIVATE_DIR/ is not ignored: add '/$PRIVATE_DIR/' to .gitignore")
fi
if [[ -n "$(git rev-list --all --max-count=1 -- "$PRIVATE_DIR")" ]]; then
  problems+=("the history of this repository holds files under $PRIVATE_DIR/")
fi
for d in .machinechecked .paper MachineChecked.html; do
  if [[ -n "$(git ls-files -- "$d")" ]]; then
    problems+=("$d holds the paper and is tracked: git rm -r --cached $d")
  fi
done
ids="$(sed 's/#.*//' "$BLOBS" | tr -d ' \t' | grep -E '^[0-9a-f]{40}$' || true)"
if [[ -n "$ids" ]]; then
  found="$(git rev-list --all --objects | cut -d' ' -f1 | grep -Fx -f <(echo "$ids") || true)"
  if [[ -n "$found" ]]; then
    problems+=("a listed copy of the paper is reachable in Git: $(echo "$found" | tr '\n' ' ')")
  fi
fi

echo "paper guard: the repository is $visibility"
if [[ ${#problems[@]} -eq 0 ]]; then
  echo "paper guard: no copy of the paper is in Git"
  exit 0
fi
printf 'paper guard: %s\n' "${problems[@]}"
case "$visibility" in
  private|internal)
    echo "paper guard: allowed while the repository is $visibility; it cannot be made public as it stands"
    exit 0
    ;;
esac
cat <<'MSG'
paper guard: FAILED. A public repository must not hold the paper. To fix it:
  1. git rm -r --cached paper/private and add '/paper/private/' to .gitignore;
  2. remove the copies from the history of every branch and tag (for example with
     git filter-repo --invert-paths --path paper/private), or publish from a new repository;
  3. only then make the repository public.
MSG
exit 1
