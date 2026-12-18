# shellcheck shell=bash
# Sourced from the proofs directory by extract.sh and build-tools.sh.
aeneas_rev=$(jq -er '.packages[] | select(.name == "aeneas" and .inputRev == .rev) | .rev' lake-manifest.json)
charon_rev=bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9
RUSTUP_TOOLCHAIN=$(awk -F'"' '/^channel = / {print $2}' rust-toolchain.toml)
[[ $aeneas_rev =~ ^[0-9a-f]{40}$ && $charon_rev =~ ^[0-9a-f]{40}$ ]]
export RUSTUP_TOOLCHAIN
