import Mathlib.Data.Int.Basic

namespace VerifiedVerena.AuthenticatedQueryProof

/-!
Sorted-gap non-membership and range completeness for a strictly increasing
Merkle-authenticated index, in the style of Verena (Karapanos, Filios, Popa,
Capkun, IEEE S&P 2016). A client that verifies the two boundary leaves of a
query range learns that every matching key sits strictly inside that index slice.
-/

/-- An adjacent sorted gap around `q` rules `q` out at every index. -/
theorem adjacent_sorted_gap_proves_global_non_membership
    (key : ℕ → ℤ)
    (h_sorted : ∀ a b : ℕ, a < b → key a < key b)
    (i : ℕ) (q : ℤ)
    (hlt : key i < q) (hgt : q < key (i + 1)) :
    ∀ j : ℕ, key j ≠ q := by
  intro j heq
  by_cases hji : j ≤ i
  · by_cases hjlt : j < i
    · have hkey : key j < key i := h_sorted j i hjlt
      omega
    · have hjEq : j = i := by omega
      rw [hjEq] at heq
      omega
  · have hge : i + 1 ≤ j := by omega
    by_cases hEq : i + 1 = j
    · rw [hEq] at hgt
      omega
    · have hltj : i + 1 < j := by omega
      have hkey : key (i + 1) < key j := h_sorted (i + 1) j hltj
      omega

/-- Boundary leaves certify that every in-range key lies strictly inside `(lo, hi)`. -/
theorem sorted_range_boundary_proves_zero_omitted_rows_outside_slice
    (key : ℕ → ℤ)
    (h_sorted : ∀ a b : ℕ, a < b → key a < key b)
    (lo hi : ℕ) (rangeMin rangeMax : ℤ)
    (hlo : key lo < rangeMin) (hhi : rangeMax < key hi) :
    ∀ j : ℕ, rangeMin ≤ key j ∧ key j ≤ rangeMax → lo < j ∧ j < hi := by
  intro j ⟨hmin, hmax⟩
  have hgt_lo : lo < j := by
    by_contra hle
    have hjle : j ≤ lo := by omega
    by_cases hjlt : j < lo
    · have hkey : key j < key lo := h_sorted j lo hjlt
      omega
    · have hjEq : j = lo := by omega
      rw [hjEq] at hmin
      omega
  have hlt_hi : j < hi := by
    by_contra hge
    have hhile : hi ≤ j := by omega
    by_cases hgt : hi < j
    · have hkey : key hi < key j := h_sorted hi j hgt
      omega
    · have hjEq : j = hi := by omega
      rw [hjEq] at hmax
      omega
  exact ⟨hgt_lo, hlt_hi⟩

/-- A strictly increasing key map is injective. -/
theorem strictly_sorted_keys_are_injective
    (key : ℕ → ℤ)
    (h_sorted : ∀ a b : ℕ, a < b → key a < key b)
    {i j : ℕ} (hne : i ≠ j) : key i ≠ key j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hkey : key i < key j := h_sorted i j hlt
    omega
  · exact hne rfl
  · have hkey : key j < key i := h_sorted j i hgt
    omega

/-- One adjacent pair certifies that a nonempty query range matches no key. -/
theorem empty_range_certified_by_single_adjacent_pair
    (key : ℕ → ℤ)
    (h_sorted : ∀ a b : ℕ, a < b → key a < key b)
    (i : ℕ) (rangeMin rangeMax : ℤ)
    (hlo : key i < rangeMin) (hhi : rangeMax < key (i + 1))
    (hspan : rangeMin ≤ rangeMax) :
    ∀ j : ℕ, ¬ (rangeMin ≤ key j ∧ key j ≤ rangeMax) := by
  intro j hmem
  suffices hstep : rangeMin ≤ rangeMax → False from hstep hspan
  intro _hspan
  have hinside :=
    sorted_range_boundary_proves_zero_omitted_rows_outside_slice
      key h_sorted i (i + 1) rangeMin rangeMax hlo hhi j hmem
  omega

/-- Two boundary leaves are a constant overhead on top of the result set. -/
theorem boundary_witness_overhead_constant_two_extra_leaves (R : ℕ) :
    (R + 2) - R = 2 := by
  omega

end VerifiedVerena.AuthenticatedQueryProof
