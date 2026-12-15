-- trureturing-ref: 75fd571d10770117a214a76ba8ed108326592247
import Target
import D5.S3.Combinatorics.Permutation.Wachs.Simplicity

open WachsSignedProduct

private def SignedWachsBridge.number {m : ℕ} (s : Slot m) : Fin (2 * m) :=
  ⟨rank s, by
    have hi := s.1.isLt
    simp only [rank]
    split <;> omega⟩

private noncomputable def SignedWachsBridge.slots (m : ℕ) : Slot m ≃ Fin (2 * m) :=
  Equiv.ofBijective SignedWachsBridge.number ⟨
    fun _ _ h => rank_injective (congrArg Fin.val h),
    fun i => by
      have hi := i.isLt
      let j : Fin m := ⟨i.val / 2, by omega⟩
      by_cases h : i.val % 2 = 0
      · exact ⟨(j, false), Fin.ext (by change rank (j, false) = i.val; simp [rank, j]; omega)⟩
      · exact ⟨(j, true), Fin.ext (by change rank (j, true) = i.val; simp [rank, j]; omega)⟩⟩

private def SignedWachsBridge.integer {m : ℕ} (z : Label m) :
    BrentiSentinelliSignedPosition (2 * m) :=
  let i := brentiSentinelliPositivePosition (SignedWachsBridge.number z.1)
  if z.2 then brentiSentinelliNegPosition i else i

private theorem SignedWachsBridge.integer_val {m : ℕ} (z : Label m) :
    (SignedWachsBridge.integer z).val = signedLabel z := by
  obtain ⟨s, b⟩ := z
  cases b <;> rfl

private noncomputable def SignedWachsBridge.labels (m : ℕ) :
    Label m ≃ BrentiSentinelliSignedPosition (2 * m) :=
  Equiv.ofBijective SignedWachsBridge.integer ⟨
    by
      rintro ⟨a, s⟩ ⟨b, t⟩ h
      have hv := congrArg Subtype.val h
      simp only [SignedWachsBridge.integer_val] at hv
      cases s <;> cases t <;> simp [signedLabel] at hv ⊢
      all_goals first | exact rank_injective (by omega) | omega,
    fun i => by
      let n : ℕ := i.val.natAbs
      have hn : 0 < n ∧ n ≤ 2 * m := by
        have h := i.property
        rw [abs_le] at h
        omega
      let j : Fin (2 * m) := ⟨n - 1, by omega⟩
      let s := (SignedWachsBridge.slots m).symm j
      have hj : (rank s) = n - 1 :=
        congrArg Fin.val ((SignedWachsBridge.slots m).apply_symm_apply j)
      by_cases h : 0 < i.val
      · refine ⟨(s, false), Subtype.ext ?_⟩
        rw [SignedWachsBridge.integer_val]
        simp [signedLabel]
        omega
      · refine ⟨(s, true), Subtype.ext ?_⟩
        rw [SignedWachsBridge.integer_val]
        simp [signedLabel]
        omega⟩

private theorem SignedWachsBridge.neg {m : ℕ} (z : Label m) :
    SignedWachsBridge.labels m (negLabel z) =
      brentiSentinelliNegPosition (SignedWachsBridge.labels m z) := by
  obtain ⟨s, b⟩ := z
  cases b <;> apply Subtype.ext <;>
    change (SignedWachsBridge.integer (negLabel (s, _))).val =
      -(SignedWachsBridge.integer (s, _)).val <;>
    simp [SignedWachsBridge.integer_val, negLabel, signedLabel]

private theorem SignedWachsBridge.positive {m : ℕ} (s : Slot m) :
    SignedWachsBridge.labels m (s, false) =
      brentiSentinelliPositivePosition (SignedWachsBridge.slots m s) := rfl

private theorem SignedWachsBridge.samePerm {m : ℕ} (p : Equiv.Perm (Label m)) :
    brentiSentinelliIsSignedWachs m ((SignedWachsBridge.labels m).permCongr p) ↔ Wachs p := by
  let e := SignedWachsBridge.labels m
  unfold brentiSentinelliIsSignedWachs Wachs Signed
  apply and_congr
  · have step (z : Label m) :
        ((e.permCongr p) (brentiSentinelliNegPosition (e z))).val =
          -((e.permCongr p) (e z)).val ↔ p (negLabel z) = negLabel (p z) := by
      rw [← SignedWachsBridge.neg]
      change (e (p (e.symm (e (negLabel z))))).val =
        -(e (p (e.symm (e z)))).val ↔ _
      simp only [e.symm_apply_apply]
      constructor
      · intro h
        apply e.injective
        apply Subtype.ext
        change (e (p (negLabel z))).val = ((SignedWachsBridge.labels m) (negLabel (p z))).val
        rw [SignedWachsBridge.neg]
        exact h
      · intro h
        rw [h, SignedWachsBridge.neg]
        rfl
    exact ⟨fun h z => (step z).mp (h (e z)), fun h i => by
      obtain ⟨z, rfl⟩ := e.surjective i
      exact (step z).mpr (h z)⟩
  · apply forall_congr'
    intro j
    have h0 : (SignedWachsBridge.slots m (j, false)) =
        ⟨2 * j.val, by have := j.isLt; omega⟩ := rfl
    have h1 : (SignedWachsBridge.slots m (j, true)) =
        ⟨2 * j.val + 1, by have := j.isLt; omega⟩ := rfl
    dsimp only
    rw [← h0, ← h1, ← SignedWachsBridge.positive, ← SignedWachsBridge.positive]
    change |(e (p.symm (e.symm (e ((j, false), false))))).val -
      (e (p.symm (e.symm (e ((j, true), false))))).val| = 1 ↔ _
    simp only [e.symm_apply_apply]
    change |(SignedWachsBridge.integer (p.symm ((j, false), false))).val -
      (SignedWachsBridge.integer (p.symm ((j, true), false))).val| = 1 ↔ _
    simp only [SignedWachsBridge.integer_val]
    have hne : signedLabel (p.symm ((j, false), false)) ≠ signedLabel (p.symm ((j, true), false)) := by
      intro h
      have heq : e (p.symm ((j, false), false)) = e (p.symm ((j, true), false)) := by
        apply Subtype.ext
        change (SignedWachsBridge.integer _).val = (SignedWachsBridge.integer _).val
        simpa only [SignedWachsBridge.integer_val] using h
      have he := p.symm.injective (e.injective heq)
      exact Bool.noConfusion (congrArg (fun z : Label m => z.1.2) he)
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1), abs_le]
    omega

private noncomputable def SignedWachsBridge.coordinates (m : ℕ) :
    (Fin (2 * m) → ℝ) ≃ₗ[ℝ] WachsSignedProduct.Window m :=
  LinearEquiv.funCongrLeft ℝ ℝ (SignedWachsBridge.slots m)

private theorem SignedWachsBridge.hull_image (m : ℕ) :
    SignedWachsBridge.coordinates m '' brentiSentinelliSignedWachsHull m =
      convexHull ℝ (WachsSignedProduct.generators m) := by
  unfold brentiSentinelliSignedWachsHull
  change ⇑(SignedWachsBridge.coordinates m).toLinearMap '' convexHull ℝ _ = _
  rw [(SignedWachsBridge.coordinates m).toLinearMap.image_convexHull]
  congr 1
  ext w
  let e := SignedWachsBridge.labels m
  let f := SignedWachsBridge.coordinates m
  have window_eq (p : Equiv.Perm (Label m)) :
      f (fun i => (((e.permCongr p) (brentiSentinelliPositivePosition i)).val : ℝ)) =
        WachsSignedProduct.window p := by
    funext s
    change ((((e.permCongr p) (brentiSentinelliPositivePosition
      (SignedWachsBridge.slots m s))).val : ℤ) : ℝ) =
      (signedLabel (p (s, false)) : ℝ)
    rw [← SignedWachsBridge.positive]
    change ((e (p (e.symm (e (s, false))))).val : ℝ) = _
    rw [e.symm_apply_apply]
    exact_mod_cast SignedWachsBridge.integer_val (p (s, false))
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨p, rfl⟩ := e.permCongr.surjective q
    exact ⟨p, (SignedWachsBridge.samePerm p).mp hq, (window_eq p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨e.permCongr p, (SignedWachsBridge.samePerm p).mpr hp, rfl⟩, window_eq p⟩

private theorem SignedWachsBridge.dimension {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (P : Set E) :
    Module.finrank ℝ (affineSpan ℝ (e '' P)).direction =
      Module.finrank ℝ (affineSpan ℝ P).direction := by
  change Module.finrank ℝ (affineSpan ℝ (e.toLinearMap.toAffineMap '' P)).direction = _
  rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
  exact e.finrank_map_eq _

private theorem SignedWachsBridge.face_image {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) {P R : Set E} (h : IsExtreme ℝ P R) :
    IsExtreme ℝ (e '' P) (e '' R) := by
  refine ⟨Set.image_mono h.subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  have himage : e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment ℝ e.toLinearMap.toAffineMap x y
  rw [← himage, e.injective.mem_set_image] at hseg
  exact ⟨x, h.left_mem_of_mem_openSegment hx hy hz hseg, rfl⟩

private def SignedWachsBridge.imageEdge {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (P : Set E) (v : E)
    (R : WachsOrbitSimplicity.EdgeAt P v) :
    WachsOrbitSimplicity.EdgeAt (e '' P) (e v) :=
  ⟨e '' R.val, Set.mem_image_of_mem _ R.property.1,
    R.property.2.1.linear_image e.toLinearMap,
    SignedWachsBridge.face_image e R.property.2.2.1,
    (SignedWachsBridge.dimension e R.val).trans R.property.2.2.2⟩

private theorem SignedWachsBridge.imageEdge_bijective {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (P : Set E) (v : E) :
    Function.Bijective (SignedWachsBridge.imageEdge e P v) := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact e.injective.image_injective (congrArg Subtype.val h)
  · intro R
    have hp : e.symm '' (e '' P) = P := e.toEquiv.symm_image_image P
    have hv : e.symm (e v) = v := e.symm_apply_apply v
    let S := SignedWachsBridge.imageEdge e.symm (e '' P) (e v) R
    have hs : S.val = e.symm '' R.val := rfl
    let S' : WachsOrbitSimplicity.EdgeAt P v :=
      ⟨S.val, by simpa only [hv] using S.property.1, S.property.2.1,
        by simpa only [hp] using S.property.2.2.1, S.property.2.2.2⟩
    refine ⟨S', Subtype.ext ?_⟩
    change e '' S.val = R.val
    rw [hs]
    exact e.toEquiv.image_symm_image R.val

private def SignedWachsBridge.edges {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    {R : Set (Fin n → ℝ) // brentiSentinelliIsEdge P R ∧ v ∈ R} ≃
      WachsOrbitSimplicity.EdgeAt P v where
  toFun := fun ⟨R, ⟨hsub, hconv, hface, hdim⟩, hv⟩ =>
    ⟨R, hv, hconv, ⟨hsub, fun _ hx _ hy z hz hseg => (hface _ hx _ hy ⟨z, hz, hseg⟩).1⟩, hdim⟩
  invFun := fun ⟨R, hv, hconv, hface, hdim⟩ =>
    ⟨R, ⟨hface.subset, hconv, fun _ hx _ hy ⟨_, hz, hseg⟩ =>
      ⟨hface.left_mem_of_mem_openSegment hx hy hz hseg,
        hface.right_mem_of_mem_openSegment hx hy hz hseg⟩, hdim⟩, hv⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  dsimp only
  intro v hv hvertex
  let P := brentiSentinelliSignedWachsHull m
  let e := SignedWachsBridge.coordinates m
  have hext : v ∈ P.extremePoints ℝ := by
    refine ⟨hv, fun x hx y hy hseg => ?_⟩
    have heq := hvertex x hx y hy hseg
    subst y
    exact (Set.mem_singleton_iff.mp (by simpa only [openSegment_same] using hseg)).symm
  have hext' : e v ∈ (e '' P).extremePoints ℝ := by
    rw [← image_extremePoints (𝕜 := ℝ) e P]
    exact Set.mem_image_of_mem e hext
  have hsimple := (WachsJointEndpoint.signed_original m hm).2.2.2.1
  rw [← SignedWachsBridge.hull_image m] at hsimple
  have he := Equiv.ofBijective (SignedWachsBridge.imageEdge e P v)
    (SignedWachsBridge.imageEdge_bijective e P v)
  calc
    _ = Nat.card (WachsOrbitSimplicity.EdgeAt P v) :=
      Nat.card_congr (SignedWachsBridge.edges P v)
    _ = Nat.card (WachsOrbitSimplicity.EdgeAt (e '' P) (e v)) := Nat.card_congr he
    _ = Module.finrank ℝ (affineSpan ℝ (e '' P)).direction := (hsimple _ hext').2
    _ = _ := SignedWachsBridge.dimension e P
