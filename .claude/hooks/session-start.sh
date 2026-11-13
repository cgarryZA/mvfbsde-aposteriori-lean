#!/bin/bash
# Restore the Lean build in a new cloud container: Mathlib's cache, then the build of this
# repository and of its other dependencies (LevyStochCalc, BrownianMotion) that CI publishes to
# the `build-cache` release. The restore reads a private release, so it runs here, in the
# session, where GitHub credentials are available. The environment's setup script installs the
# tools (elan, zstd, MachineChecked, TeX Live); this script installs only what is missing.
set -euo pipefail

if [ "${CLAUDE_CODE_REMOTE:-}" != "true" ]; then
  exit 0
fi

cd "${CLAUDE_PROJECT_DIR:-.}"
export PATH="$HOME/.elan/bin:$PATH"

if ! command -v zstd >/dev/null; then
  apt-get update -q && apt-get install -y -q zstd
fi
# MachineChecked at the commit CI uses (newer than its last release, 0.1.25).
MC_COMMIT=62eed6dcf2a363498e91bbf24e3da184e2ac1612
if ! command -v machinechecked >/dev/null \
    || [ "$(cat "$HOME/.machinechecked-commit" 2>/dev/null)" != "$MC_COMMIT" ]; then
  python3 -m pip install -q "git+https://github.com/cgarryZA/MachineChecked@$MC_COMMIT" \
    && echo "$MC_COMMIT" > "$HOME/.machinechecked-commit"
fi
# The agents' briefs read MachineChecked's documentation from this path.
if [ ! -d /home/user/machinechecked/docs ]; then
  git clone -q --depth 1 https://github.com/cgarryZA/MachineChecked /home/user/machinechecked \
    || echo "session-start: could not clone MachineChecked's sources" >&2
fi

# Restore once per set of Lean inputs: skip when the build is there and the files that decide
# it are unchanged. Later commits only need `lake build --rehash`.
hashes=.lake/.session-start.sha256
if [ ! -f .lake/build/lib/lean/MVFBSDE.olean ] \
    || ! sha256sum --check --status "$hashes" 2>/dev/null; then
  rm -f "$hashes"
  lake exe cache get
  if ! machinechecked cache restore cgarryZA/mvfbsde-aposteriori-lean; then
    echo "session-start: no saved build restored; 'lake build' builds from source" >&2
  fi
  sha256sum .claude/hooks/session-start.sh lean-toolchain lakefile.toml lake-manifest.json \
    > "$hashes"
fi
