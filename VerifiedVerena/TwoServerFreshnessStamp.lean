import Mathlib.Data.Int.Basic

namespace VerifiedVerena.TwoServerFreshnessStamp

/-!
Split-trust freshness for Verena (Karapanos, Filios, Popa, Capkun, IEEE S&P 2016).
The browser accepts a Merkle root only when the Web/DB server and the Integrity
Server (`IS`) both sign it and the proof epoch is at least the cached minimum.
-/

/-- A root is fresh when both servers sign it and the epoch has not rolled back. -/
def browserAcceptsRoot (dbSigValid isSigValid : Bool) (proofEpoch minBrowserEpoch : ℕ) : Bool :=
  dbSigValid && isSigValid && decide (minBrowserEpoch ≤ proofEpoch)

/-- A proof older than the browser's cached epoch is rejected. -/
theorem stale_root_rollback_rejected_by_monotonic_epoch
    (dbSig isSig : Bool) (proofEpoch minBrowserEpoch : ℕ)
    (h : proofEpoch < minBrowserEpoch) :
    browserAcceptsRoot dbSig isSig proofEpoch minBrowserEpoch = false := by
  unfold browserAcceptsRoot
  simp
  intro _ _
  omega

/-- A compromised DB server cannot forge a fresh root without the `IS` co-signature. -/
theorem compromised_db_alone_cannot_forge_fresh_uncommitted_root
    (epoch minEp : ℕ) :
    browserAcceptsRoot true false epoch minEp = false := by
  unfold browserAcceptsRoot
  simp

/-- A compromised integrity server cannot forge a data root without the DB signature. -/
theorem compromised_integrity_server_alone_cannot_forge_fake_data_root
    (epoch minEp : ℕ) :
    browserAcceptsRoot false true epoch minEp = false := by
  unfold browserAcceptsRoot
  simp

/-- Honest dual signatures and a non-decreasing epoch are accepted. -/
theorem honest_fresh_dual_signed_snapshot_accepted
    (ep minEp : ℕ) (h : minEp ≤ ep) :
    browserAcceptsRoot true true ep minEp = true := by
  unfold browserAcceptsRoot
  simp [h]

/-- The browser cache stores the max of the current epoch and the newly seen epoch. -/
theorem browser_cached_epoch_ratchets_monotonically (curEp seenEp : ℕ) :
    curEp ≤ max curEp seenEp ∧ seenEp ≤ max curEp seenEp := by
  omega

end VerifiedVerena.TwoServerFreshnessStamp
