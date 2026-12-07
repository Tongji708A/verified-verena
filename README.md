# Verified Verena End-to-End Web Application Integrity in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-verena/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-verena/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Verena: End-to-End Integrity Protection for Web Applications* by Nikolaos Karapanos, Alexandros Filios, Raluca Ada Popa, and Srdjan Čapkun (37th IEEE Symposium on Security and Privacy — S&P 2016, pp. 895–913), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Verena** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Boundary-Pair Completeness Proof (`AuthenticatedQueryProof.lean`)**: Proves over strictly sorted index arrays `idx[0] < idx[1] < ... < idx[n-1]` that exhibiting adjacent authenticated entries `idx[i] < target < idx[i + 1]` proves **`target` does NOT exist anywhere in the entire `n`-element database** in `O(log n)` time!
- **Split-Trust Rollback Prevention (`TwoServerFreshnessStamp.lean`)**: Proves that as long as either Web/DB server OR Integrity Server (`IS`) is honest, stale roots `epoch_old < epoch_cur` fail browser freshness verification.
- **Sublinear Browser Audit (`BrowserSublinearVerify.lean`)**: Proves `32 * 20 + 64 < 1000000 * 64` (`704 B` proof vs `64 MB` table!).
- **Positive-Membership-Only Omission & Whole-Root Rollback Counterexamples (`VerenaSoundnessExtractor.lean`)**: Proves (a) why individual row Merkle proofs fail to detect deleted search hits without Verena's sorted next-key chain, and (b) why a single compromised server without `IS` freshness co-signing can replay an authentic old Merkle root `R_{t-1}`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Verena's Merkle/authenticated-dictionary range & equality proof verifying BOTH soundness (no fabricated rows) AND completeness (no omitted rows via adjacent boundary witnesses `k_left < queryKey < k_right`!) | `adjacent_sorted_gap_proves_global_non_membership`, `sorted_range_boundary_proves_zero_omitted_rows_outside_slice`, `strictly_sorted_keys_are_injective`, `empty_range_certified_by_single_adjacent_pair`, `boundary_witness_overhead_constant_two_extra_leaves` | [`AuthenticatedQueryProof.lean`](VerifiedVerena/AuthenticatedQueryProof.lean) |
| Verena's lightweight Integrity Server (`IS`) co-signing monotonic `(epoch, rootHash)` snapshots so a compromised web/DB server cannot roll back the entire Merkle root to yesterday's valid root! | `stale_root_rollback_rejected_by_monotonic_epoch`, `compromised_db_alone_cannot_forge_fresh_uncommitted_root`, `compromised_integrity_server_alone_cannot_forge_fake_data_root`, `honest_fresh_dual_signed_snapshot_accepted`, `browser_cached_epoch_ratchets_monotonically` | [`TwoServerFreshnessStamp.lean`](VerifiedVerena/TwoServerFreshnessStamp.lean) |
| Browser JS verification checking `O(log N)` Merkle hashes + `1` root signature instead of re-executing full database scans | `single_row_lookup_proof_90000x_smaller_than_1m_table`, `empty_result_completeness_proof_still_only_1408_bytes`, `proof_scales_linearly_in_returned_rows_not_table_size`, `shared_subtree_hashes_further_compress_range_proof`, `integrity_server_state_O1_per_database_snapshot` | [`BrowserSublinearVerify.lean`](VerifiedVerena/BrowserSublinearVerify.lean) |
| Missing-neighbor omission attack counterexample (proving only positive Merkle membership of returned rows without boundary non-membership proof lets a compromised web server silently hide matching posts/invoices!) | `individual_row_merkle_proofs_without_sorted_gap_allow_silent_result_omission`, `non_adjacent_indices_detected_by_verena_contiguous_range_check`, `single_server_without_integrity_cosigner_replays_yesterday_valid_root`, `contiguous_positions_5_and_6_leave_zero_gap` | [`VerenaSoundnessExtractor.lean`](VerifiedVerena/VerenaSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Proving Absence / Query Completeness in `O(log N)` via Authenticated Sorted Gap Witnesses ([`AuthenticatedQueryProof.lean`](VerifiedVerena/AuthenticatedQueryProof.lean))**:
   - **Open Problem During Verification**: Standard Merkle trees prove `row ∈ DB`, NOT `"these 3 rows are ALL matching rows in DB"`!
   - **Our Solution**: In a strictly increasing Merkle-committed key list (`∀ a < b, key a < key b`), we prove that if `key i < q` and `q < key (i + 1)`, then `∀ j, key j ≠ q`! (If `j ≤ i`, `key j ≤ key i < q`; if `j ≥ i + 1`, `q < key (i + 1) ≤ key j` — **zero** unreturned matches can hide anywhere in `[0..n)`!!).
2. **Whole-Tree Rollback Attack Even Under Unbreakable SHA-256 Merkle Proofs ([`VerenaSoundnessExtractor.lean`](VerifiedVerena/VerenaSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: An attacker who hacks the web server doesn't need a SHA-256 collision — they can simply serve yesterday's 100%-valid `(root_{t-1}, proof_{t-1})` before Alice's revocation was written!
   - **Our Solution**: Separating the tiny append-only Freshness/Integrity Server (`IS`) co-signing `(timestamp, root_t)` blocks whole-root rollback unless both independent servers are simultaneously compromised.

## Scope

This repository mechanizes Verena's sorted-gap `O(log N)` non-membership/completeness proofs, two-server freshness rollback defense, browser proof-size bounds, and omission / root-replay counterexamples.

## Axiom Audit

[`VerifiedVerena/Audit/Axioms.lean`](VerifiedVerena/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedVerena/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_verena,
  author       = {Xu, Hao},
  title        = {{Verified Verena}: A {Lean~4} Formalization of Multi-Server Trust-Separated Query Proof Composition, Freshness-Stamped Authenticated Index Trees, Sublinear Browser Verification Cost, and Stale-Snapshot Replay Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-verena}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Verena: End-to-End Integrity Protection for Web Applications* by Nikolaos Karapanos, Alexandros Filios, Raluca Ada Popa, and Srdjan Čapkun (37th IEEE Symposium on Security and Privacy — S&P 2016, pp. 895–913). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
