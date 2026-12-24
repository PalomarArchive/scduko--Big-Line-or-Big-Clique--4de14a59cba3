#!/usr/bin/env bash
# Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
# SPDX-License-Identifier: Apache-2.0

# Set up the Lean toolchain and Mathlib build cache for this repository.
#
#   bash scripts/setup.sh          # toolchain + Mathlib cache
#   bash scripts/setup.sh --build  # ... and build the BLBC library
#
# Idempotent. Installs elan if missing, installs the toolchain pinned in `lean-toolchain`
# (falling back to the GitHub release archive when elan's default download host is
# unreachable, e.g. behind a restrictive proxy), then downloads the prebuilt Mathlib cache.
set -euo pipefail

cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

toolchain="$(tr -d '[:space:]' < lean-toolchain)"   # e.g. leanprover/lean4:v4.36.0
tag="${toolchain##*:}"                              # e.g. v4.36.0
version="${tag#v}"                                  # e.g. 4.36.0

# 1. elan
if ! command -v elan > /dev/null; then
  echo "==> Installing elan"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
fi

# 2. Lean toolchain
if elan toolchain list 2> /dev/null | grep -qF "$toolchain"; then
  echo "==> Toolchain $toolchain already installed"
elif elan toolchain install "$toolchain" 2> /dev/null; then
  echo "==> Installed $toolchain with elan"
else
  if [[ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]]; then
    echo "error: elan could not download $toolchain (the fallback below is for Linux x86_64)" >&2
    exit 1
  fi
  echo "==> elan could not download $toolchain; installing from the GitHub release"
  dest="$HOME/.elan/toolchains/leanprover--lean4---$tag"
  base="https://github.com/leanprover/lean4/releases/download/$tag"
  tmp="$(mktemp -d)"
  if command -v zstd > /dev/null; then
    curl -sSfL --retry 4 -o "$tmp/lean.tar.zst" "$base/lean-$version-linux.tar.zst"
    mkdir -p "$dest"
    tar --zstd -xf "$tmp/lean.tar.zst" -C "$dest" --strip-components=1
  elif command -v unzip > /dev/null; then
    curl -sSfL --retry 4 -o "$tmp/lean.zip" "$base/lean-$version-linux.zip"
    unzip -q "$tmp/lean.zip" -d "$tmp"
    mkdir -p "$dest"
    cp -a "$tmp/lean-$version-linux/." "$dest/"
  else
    echo "error: need zstd or unzip to unpack the Lean release" >&2
    exit 1
  fi
  rm -rf "$tmp"
fi
lean --version

# 3. Mathlib cache (prebuilt .olean files from cache.mathlib.org)
echo "==> Fetching the Mathlib build cache"
lake exe cache get

# 4. Optional build
if [[ "${1:-}" == "--build" ]]; then
  echo "==> Building BLBC"
  lake build
fi
