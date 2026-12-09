import Mathlib

/-- Signed integer positions of absolute value at most n. -/
abbrev BrentiSentinelliSignedPosition (n : ℕ) :=
  {i : ℤ // i ≠ 0 ∧ |i| ≤ (n : ℤ)}

/-- The positive position numbered one higher than its Lean index. -/
def brentiSentinelliPositivePosition {n : ℕ} (i : Fin n) :
    BrentiSentinelliSignedPosition n := by
  have hi : (i.val : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
  have hnonneg : 0 ≤ (i.val : ℤ) + 1 := by omega
  refine ⟨(i.val : ℤ) + 1, ?_, ?_⟩
  · omega
  · rw [abs_of_nonneg hnonneg]
    omega

def brentiSentinelliNegPosition {n : ℕ} (i : BrentiSentinelliSignedPosition n) :
    BrentiSentinelliSignedPosition n :=
  ⟨-i.val, neg_ne_zero.mpr i.property.1, by simpa only [abs_neg] using i.property.2⟩

/-- Signed permutations whose inverse positions of each positive pair differ by one. -/
def brentiSentinelliIsSignedWachs (m : ℕ)
    (σ : Equiv.Perm (BrentiSentinelliSignedPosition (2 * m))) : Prop :=
  (∀ i, (σ (brentiSentinelliNegPosition i)).val = -(σ i).val) ∧
  ∀ j : Fin m,
    let a : Fin (2 * m) := ⟨2 * j.val, by
      have hj := j.isLt
      omega⟩
    let b : Fin (2 * m) := ⟨2 * j.val + 1, by
      have hj := j.isLt
      omega⟩
    |(σ.symm (brentiSentinelliPositivePosition a)).val -
      (σ.symm (brentiSentinelliPositivePosition b)).val| = 1

/-- The real convex hull of the windows of all signed Wachs permutations of size 2m. -/
noncomputable def brentiSentinelliSignedWachsHull (m : ℕ) :
    Set (Fin (2 * m) → ℝ) :=
  convexHull ℝ {x | ∃ σ : Equiv.Perm (BrentiSentinelliSignedPosition (2 * m)),
    brentiSentinelliIsSignedWachs m σ ∧
    x = fun i => ((σ (brentiSentinelliPositivePosition i)).val : ℝ)}

/-- An edge is a convex face of affine dimension one. -/
def brentiSentinelliIsEdge {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop :=
  F ⊆ P ∧ Convex ℝ F ∧
    (∀ x ∈ P, ∀ y ∈ P, (∃ z ∈ F, z ∈ openSegment ℝ x y) → x ∈ F ∧ y ∈ F) ∧
    Module.finrank ℝ (affineSpan ℝ F).direction = 1

/-- Brenti–Sentinelli, Conjecture 6.4. Every vertex is incident to as many
edges as the affine dimension of the signed Wachs polytope. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 0 < m →
    let P := brentiSentinelliSignedWachsHull m
    ∀ v ∈ P,
      (∀ x ∈ P, ∀ y ∈ P, v ∈ openSegment ℝ x y → x = y) →
      Nat.card {F : Set (Fin (2 * m) → ℝ) // brentiSentinelliIsEdge P F ∧ v ∈ F} =
        Module.finrank ℝ (affineSpan ℝ P).direction
