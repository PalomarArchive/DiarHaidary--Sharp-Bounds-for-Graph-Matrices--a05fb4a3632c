# Local verification tooling

This repository provides a Palomar-style Challenge/Solution layout. Nothing has been
submitted to Palomar. These scripts do not create registry metadata, contact a
submission service, or require author, license, or `formalization.yaml` fields.

`comparator.json` selects the three imported classification declarations. Its
empty `definition_names` array means there are no definition holes; it does not
disable Comparator's recursive comparison of definitions used in the statements.

The root [`formalization.yaml`](../formalization.yaml) supplies the submission
metadata. Its separate [metadata check](../verification/metadata-check.json)
passed the official Palomar profile and formalization.yaml v0.4 JSON schema,
including the bundled subject taxonomies. That record identifies the exact
validator and schema revisions. The check calls
`load_formalization_metadata` and `normalized_provenance` from PalomarSubmission
`scripts/submission_contract.py`, then validates
the parsed data with `jsonschema.Draft7Validator` and the schema repository
file `schema/v0.4.schema.json`. It does not claim a full Palomar verification.
Older dated layout records predate this metadata addition.
The only permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`.
NanoDa is required and cannot be disabled by the local validator.

## What has actually run

The native Lean checks are recorded separately under `verification/`. The local
configuration validator passed. Python compilation, the policy regression tests,
Bash syntax, and PowerShell parsing were checked.

On 2026-09-08, the strict runner was invoked in the existing Ubuntu WSL distribution:

```powershell
wsl.exe -d Ubuntu -- bash '/mnt/f/Sandbox/Graph Matrices/Palomar/scripts/verify-comparator.sh' --preflight-only
wsl.exe -d Ubuntu -- bash '/mnt/f/Sandbox/Graph Matrices/Palomar/scripts/verify-comparator.sh'
```

Both requests stopped before downloading/building verifier tools or starting Comparator.
The saved [actual report](../verification/comparator-run.json) records:

- Linux `5.15.167.4-microsoft-standard-WSL2`, non-root UID 1000.
- Landlock ABI 1; this local runner requires at least ABI 4 for TCP confinement.
- The system manager required a sudo password. The user manager was unavailable in the initial probe but passed the final probe; insufficient Landlock support remained a blocking failure.
- `status: blocked`, `comparator_started: false`.

**Comparator and NanoDa have not completed a run on this machine.** The Linux CI
workflow is included; its latest remote status is available in the repository's
GitHub Actions tab. The checks of its scripts are not a claim that the complete Linux execution path passed. No WSL or
kernel upgrade, privileged setup, computer shutdown, or restart was performed.

## Toolchain and immutable revisions

The project remains on `leanprover/lean4:v4.33.0`. The pinned Palomar pipeline
[supports releases at or above v4.28.0](https://github.com/PalomarRegistry/PalomarSubmission/blob/ef2fa1eadcb246c2346ddba39b52eaa53d4bb763/toolchains.json).
The matching exporter source declares exactly
[Lean v4.33.0](https://github.com/leanprover/lean4export/blob/15f6055e299ad5b89345e533cc2192f4cc00f659/lean-toolchain).
Thus the project's version meets the published floor and has a matching exporter;
successful end-to-end replay still needs to be demonstrated by running the tools.

All executable source revisions are recorded in [tool-pins.json](../scripts/tool-pins.json):

| Tool | Immutable source commit |
|---|---|
| Comparator | `575674928e239f5bc452aab72d1dd7b0f1326494` |
| lean4export | `15f6055e299ad5b89345e533cc2192f4cc00f659` |
| NanoDa | `68d5ca9db226849b41a6fff59d796ff19d0a8840` |
| Landrun | `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4` |
| Palomar confinement helpers | `ef2fa1eadcb246c2346ddba39b52eaa53d4bb763` |

Comparator uses its own Lean `v4.34.0-rc1` toolchain to build its executable. This
does not change the project's Lean version. Its source pin, NanoDa pin, and
Landrun pin match the
[reviewed registry workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/ef2fa1eadcb246c2346ddba39b52eaa53d4bb763/.github/workflows/submission.yml).
The older starter's exporter pin was not reused because it targets Lean 4.32.0.

## Commands

Native Windows build and axiom audit:

```powershell
.\scripts\verify-local.ps1
```

Add `-Comparator` to request the strict runner through the existing Ubuntu WSL
distribution. An unavailable sandbox or failed check produces a nonzero result;
it does not fall back to an unsandboxed comparator.

On a suitable Linux host, first install ordinary development prerequisites:
Python 3.11 or later, Git, elan/Lake, Go 1.24 or later, Cargo, systemd-run, and
Landlock support. Run as a non-root user whose existing systemd manager can apply
the required isolation properties:

```bash
python3 scripts/validate_comparator.py
python3 -m unittest discover -s scripts/tests -v
bash scripts/verify-comparator.sh --preflight-only
bash scripts/verify-comparator.sh
```

The default cache is `~/.cache/graph-matrices-palomar`; `--cache /linux/path` chooses
another Linux-native location. Each run creates a fresh source snapshot and fresh
project `.lake` directory there. It excludes all existing project `.olean` files
and never follows the Windows `.lake/packages` junction. The tools and dependency
cache can require many gigabytes. Work directories are retained for inspection;
the script does not delete previous runs.

## Verification boundary

The local runner treats this reviewed Lake configuration and the manifest's
SHA-pinned Mathlib dependency closure as trusted inputs. It prepares the Mathlib
dependency cache without building Challenge or Solution. Comparator then builds
both modules from a fresh project snapshot, checks the statements and axiom closure,
and replays the solution through its Lean kernel and required NanoDa kernel.

Before that candidate build, the runner imports the exact pinned registry's
`verify_sandbox_confinement` and `sandboxed_run` helpers. These apply an outer
Landrun allowlist and a systemd boundary with private networking, restricted Unix
sockets, protected process visibility, and nonprivileged execution. Active
controls test allowed access, denied reads/writes, protected source/tool writes,
nested Landrun, sibling-process environment access, and outbound TCP access.
The same policy is used for the subsequent Comparator run. Tool and source
hashes are recorded and checked. Only the fresh project's `.lake` directory is
writable by the outer boundary.

Comparator invokes the pinned registry's `landrun_passthrough.py` adapter.
It supplies the fixed Git settings that Comparator's nested sandbox otherwise
drops, preventing failed host Git configuration reads from making Lake treat
cached dependencies as changed. It also preserves the command delimiter for
exporter arguments. The adapter executes the real Landrun binary, and its source
is included in the executable allowlist and protected tool hashes. This runner
does not set the protected-Challenge shortcut, so both modules are built.

NanoDa remains required. Although upstream tools request `--best-effort`, the
runner will not proceed unless its minimum ABI check and active confinement
controls pass. The outer filesystem, network, and systemd policies are unchanged.

This is local proof verification, not the complete registry submission pipeline:
registry intake, publication, author/license validation, and a fresh independent
registry provenance audit are outside this task. The prepared CI has separate
native Lean and strict Comparator jobs and no submission or deployment steps.

Reference snapshots: [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/e9c8c238f5695b10f75db7175648a1d0195352c1/CONTRIBUTING.md),
[starter](https://github.com/PalomarRegistry/PalomarTemplate/tree/128a6c5ce5f48622e69927ccd639cbff401022e8),
[Comparator trust assumptions](https://github.com/leanprover/comparator/blob/575674928e239f5bc452aab72d1dd7b0f1326494/README.md),
and [actual confinement implementation](https://github.com/PalomarRegistry/PalomarSubmission/blob/ef2fa1eadcb246c2346ddba39b52eaa53d4bb763/scripts/verify_submission.py).
