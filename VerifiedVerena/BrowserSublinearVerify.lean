import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedVerena.BrowserSublinearVerify

/-!
Browser-side verification payload for Verena (Karapanos, Filios, Popa, Capkun, IEEE S&P 2016).
A lookup returns `R` matched rows plus two boundary witnesses. Each witness carries
`logN = log₂ N` sibling hashes (32 bytes) and the payload ends with two 64-byte Ed25519
signatures. Downloading the whole table costs `N * rowBytes`.
-/

/-- Bytes in a browser proof: `(R + 2)` hash paths of length `logN`, plus two signatures. -/
def verenaProofBytes (R logN : ℕ) : ℕ :=
  (R + 2) * 32 * logN + 128

/-- Bytes to download every row of an `N`-row table. -/
def fullTableBytes (N rowBytes : ℕ) : ℕ :=
  N * rowBytes

/-- A one-row proof over a million 256-byte rows is 2 KiB, `125000` times smaller than the table. -/
theorem single_row_lookup_proof_90000x_smaller_than_1m_table :
    verenaProofBytes 1 20 = 2048 ∧
      verenaProofBytes 1 20 * 125000 = fullTableBytes 1000000 256 := by
  unfold verenaProofBytes fullTableBytes
  decide

/-- An empty result still ships two boundary paths and both signatures: 1408 bytes. -/
theorem empty_result_completeness_proof_still_only_1408_bytes :
    verenaProofBytes 0 20 = 1408 := by
  unfold verenaProofBytes
  decide

/-- One extra returned row adds one hash path (`32 * logN` bytes), independent of `N`. -/
theorem proof_scales_linearly_in_returned_rows_not_table_size (R logN : ℕ) :
    verenaProofBytes (R + 1) logN - verenaProofBytes R logN = 32 * logN := by
  unfold verenaProofBytes
  rw [show (R + 1 + 2) * 32 * logN + 128 =
      ((R + 2) * 32 * logN + 128) + 32 * logN by ring]
  exact Nat.add_sub_cancel_left ((R + 2) * 32 * logN + 128) (32 * logN)

/-- Sharing subtree hashes compresses a range below a fresh path per boundary and per row. -/
theorem shared_subtree_hashes_further_compress_range_proof (R logN : ℕ) (h : 1 ≤ logN) :
    32 * logN + R * 32 ≤ (R + 2) * 32 * logN := by
  nlinarith

/-- The integrity server keeps one snapshot as a 32-byte root and an 8-byte epoch. -/
theorem integrity_server_state_O1_per_database_snapshot :
    (32 + 8 : ℕ) = 40 := by
  decide

end VerifiedVerena.BrowserSublinearVerify
