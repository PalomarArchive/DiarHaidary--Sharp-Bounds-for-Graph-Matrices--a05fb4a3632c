# Local statement diagnostics

These sources preserve the local signature/body inspection and proof-constant
checks used in `docs/challenge-signature-review.md`. They are diagnostic evidence,
**not Comparator, NanoDa, a sandboxed export, or an independent proof checker**.

They are outside the Challenge/Solution imports and outside all Lake build targets.

## Rerun

From the Palomar project root, after `lake build`:

```powershell
pwsh -NoProfile -File verification/diagnostics/run.ps1
```

The runner invokes these ordinary Lean commands and refreshes their adjacent logs:

```text
lake env lean verification/diagnostics/signature_body_review.lean
lake env lean verification/diagnostics/proof_constant_equalities.lean
```

## Sources and results

- `signature_body_review.lean` loads the already built Challenge and Solution
  as separate Lean environments. It checks same-name declarations after
  consistently renaming universe parameters, erasing binder names and expression
  metadata, while retaining argument order, binder kind, constants and expression
  structure. It also inspects definition bodies. The output is in
  `signature_body_review.log`.
- `proof_constant_equalities.lean` checks the two `rfl` equalities explaining
  the only structural body differences, and records the generated constants'
  types. Its output is in `proof_constant_equalities.log`.
- `run.ps1` records execution exit status in `run-status.txt` and stops on
  a nonzero Lean exit code.

The recorded result is 102 signatures with zero mismatches and 63 definition
bodies with three structural differences. Those differences are solely the
generated proof constant used to elaborate the numeral 2 in
`polynomialExponent`, `logarithmicExponent`, and `Classification.Shape.rate`.
The two equalities between these proofs of `(1 + 1).AtLeastTwo` compile by
`rfl`. References to these unstable generated names occur only in this
diagnostic, not in the public theorem API.

Frozen Challenge SHA256:
`411920E886D2C28FF361C6F7245A49BDFB1AB9C8ED42A50A9C204F864000C851`.

Frozen Solution SHA256:
`E58C21E1E0190E97513100CF13E9B4813F16A7AA94F58A852A21E384125C222F`.

A successful diagnostic does not establish Comparator's sandbox guarantees or
its full recursive comparison/replay. Full Comparator verification remains
unexecuted locally because the strict runner stopped at the host sandbox
preflight. See `docs/challenge-signature-review.md` for the complete limitations.
