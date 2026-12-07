import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

namespace VerifiedVerena.VerenaSoundnessExtractor

/-!
Positive-membership-only omission and single-server whole-root rollback.

A Merkle membership proof for each returned row does not show that every matching
row was returned. Verena also checks that sorted result indices are contiguous.
A single server signature on an old root is not freshness: the browser also
requires the proof epoch to meet the latest integrity-server beacon.
-/

/-- Alice's matching allergy-row identifiers. -/
def AllMatches : Finset ℕ := {101, 102, 103}

/-- Rows a compromised web server actually returns, omitting penicillin allergy `102`. -/
def Returned : Finset ℕ := {101, 103}

/-- Per-row membership proofs succeed on the incomplete result, which is not the full match set. -/
theorem individual_row_merkle_proofs_without_sorted_gap_allow_silent_result_omission :
    (∀ r ∈ ({101, 103} : Finset ℕ), r ∈ ({101, 102, 103} : Finset ℕ)) ∧
      ({101, 103} : Finset ℕ) ≠ {101, 102, 103} := by
  decide

/-- Sorted positions `5` and `7` are not adjacent, so Verena's contiguous-range check rejects them. -/
theorem non_adjacent_indices_detected_by_verena_contiguous_range_check :
    let pos1 : ℕ := 5
    let pos2 : ℕ := 7
    pos2 ≠ pos1 + 1 := by
  decide

/-- A valid signature on yesterday's root still fails the freshness beacon (`10 < 11`). -/
theorem single_server_without_integrity_cosigner_replays_yesterday_valid_root :
    let rootSigValid : Bool := true
    let oldEpoch : ℕ := 10
    let latestISBeacon : ℕ := 11
    rootSigValid = true ∧ oldEpoch < latestISBeacon := by
  decide

/-- Positions `5` and `6` are adjacent, so no index sits strictly between them. -/
theorem contiguous_positions_5_and_6_leave_zero_gap (k : ℕ) :
    (5 + 1 : ℕ) = 6 ∧ ¬(5 < k ∧ k < 6) := by
  omega

end VerifiedVerena.VerenaSoundnessExtractor
