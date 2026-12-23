import IGBlueprint.Lib.N7_2FinProf

/-!
# Node 7.2: the reference law of a profile, and nonnegative end values

* `ae_ref`, `part_mid`: almost every curve of the reference law is a middle curve with positive
  density.
* `part_pos`: the weighted law has positive mass.
* `part_ends`: for nonnegative end values the weighted law is proportional to the law of the actual
  word restricted to the avoidance event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {p : Profile} {k : ℝ}

theorem ref_eq (hp : p.valid) :
    p.reference k = chordal k ((shpP p hp).word (valP p hp k abs)) := by
  unfold Profile.reference Profile.protectedWord
  rw [wordFor_eq hp]

theorem ref_legal (hk : 0 < k) (hp : p.valid) : ((shpP p hp).word (valP p hp k abs)).legal :=
  Shp.legal _ (protected_gt hk hp)

/-- Almost sure facts for a legal word whose required shores are avoided. -/
theorem ae_word (hko : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, -2 < σ s j)
    {R : Side → Prop} (hR : ∀ s, R s → ∀ j, avoid k ≤ σ s j) :
    ∀ᵐ c ∂chordal k (S.word σ), N4_5I.Good c ∧ c ∈ avS R ∧ ∀ s, R s → Nrm c s := by
  have hl := S.legal hσ
  have h1 : ∀ᵐ c ∂chordal k (S.word σ), ∀ s, R s → Disjoint c.trace s.physicalRay := by
    have hct : Countable Side := by
      have : Finite Side := Finite.of_surjective
        (fun b : Bool => if b then Side.left else Side.right)
        (by intro s; cases s; exacts [⟨true, by simp⟩, ⟨false, by simp⟩])
      infer_instance
    rw [ae_all_iff]; intro s
    by_cases h : R s
    · filter_upwards [ae_avoid S hko hl (hR s h)] with c hc _ using hc
    · exact ae_of_all _ fun c h' => absurd h' h
  filter_upwards [h1, N4_5I.C3a k _ hko (N5_2.ready_of_legal hl) hl, ae_nrm hko hl] with c h1 h2 h3
  exact ⟨h2, ⟨h2.2.2.1, h1⟩, fun s hs => h3 s (h1 s hs)⟩

theorem ae_ref (hko : ordinary k) (hp : p.valid) :
    ∀ᵐ c ∂chordal k ((shpP p hp).word (valP p hp k abs)),
      N4_5I.Good c ∧ p.avoids c ∧ ∀ s, p.required s → Nrm c s :=
  ae_word hko (protected_gt hko.1 hp) fun _ h => protected_ge hp h

/-- **Almost every curve is a middle curve with positive density.** -/
theorem part_mid (hko : ordinary k) (hp : p.valid) :
    ∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c := by
  rw [ref_eq hp]
  filter_upwards [ae_ref hko hp] with c ⟨h1, h2, h3⟩
  exact ⟨⟨⟨h1.2.1, h1.2.2.1, h1.2.2.2.1⟩, h1.1, h2⟩, by rw [density_eq hp h3]; exact Real.exp_pos _⟩

theorem aem_denE (hko : ordinary k) (hp : p.valid) {σ : Vals (shpP p hp)}
    (hσ : ∀ s j, -2 < σ s j) (hR : ∀ s, p.required s → ∀ j, avoid k ≤ σ s j) :
    AEMeasurable (denE k p) (chordal k ((shpP p hp).word σ)) := by
  have hl := (shpP p hp).legal hσ
  have h : ∀ s, (∀ᵐ c ∂chordal k ((shpP p hp).word σ), Disjoint c.trace s.physicalRay) ∨
      IsEmpty (Fin ((shpP p hp).n s)) := fun s => by
    by_cases h : p.required s
    · exact .inl (ae_avoid _ hko hl (hR s h))
    · exact .inr (empty_of hp h)
  have h2 : ∀ s, AEMeasurable (fun c => facE k c (WP p s) s) (chordal k ((shpP p hp).word σ)) :=
    fun s => (aem_lamE hko hl (h s) (vW (WP p s))).sub
      (aem_lamE hko hl (h s) fun j => |vW (WP p s) j|)
  exact (h2 .left).add (h2 .right)

theorem weighted_eq (hko : ordinary k) (hp : p.valid) :
    p.weighted k = (chordal k ((shpP p hp).word (valP p hp k abs))).withDensity
      fun c => ENNReal.ofReal (Real.exp (denE k p c)) := by
  unfold Profile.weighted weight
  rw [ref_eq hp]
  exact withDensity_congr_ae ((ae_ref hko hp).mono fun c ⟨_, _, h3⟩ => by
    show ENNReal.ofReal (p.density k c) = _
    rw [density_eq hp h3])

/-- **The weighted law has positive mass.** -/
theorem part_pos (hko : ordinary k) (hp : p.valid) : 0 < p.weighted k univ := by
  have hP : IsProbabilityMeasure (chordal k ((shpP p hp).word (valP p hp k abs))) :=
    StageLaw.isProbabilityMeasure_chordal hko.1 (Shp.ordered _ _)
  rw [weighted_eq hko hp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    pos_iff_ne_zero, Ne, lintegral_eq_zero_iff' ((aem_denE hko hp (protected_gt hko.1 hp)
      fun _ h => protected_ge hp h).exp.ennreal_ofReal)]
  intro h
  have : ∀ᵐ c ∂chordal k ((shpP p hp).word (valP p hp k abs)), False := by
    filter_upwards [h] with c hc
    have h1 := ENNReal.ofReal_eq_zero.1 hc
    exact absurd h1 (not_le.2 (Real.exp_pos _))
  obtain ⟨c, hc⟩ := this.exists
  exact hc

/-! ### Nonnegative end values -/

theorem hExp_even (hk : k ≠ 0) (x : ℝ) :
    hExponent k (avoid k + |x|) = hExponent k (avoid k + x) := by
  have h : ∀ y, hExponent k (avoid k + y) = (y ^ 2 - (2 - k / 2) ^ 2) / (4 * k) := fun y => by
    unfold hExponent avoid; ring
  rw [h, h, sq_abs]

/-- The part with the side derivatives, for the partial sums of a profile. -/
theorem lam_val (hp : p.valid) (f : ℝ → ℝ) (c : Curve) (s : Side) :
    lamE k c ((shpP p hp).x s) (valP p hp k f s) =
      lamE k c (xW (WP p s) s) (fun j => f (vW (WP p s) j)) := by
  by_cases h : p.required s
  · refine lamE_congr fun i => ?_
    simp only [jmp, valP, gP, h, ite_true]
    ring
  · have h1 : IsEmpty (Fin (WP p s).steps.length) := empty_of hp h
    have h2 := empty_of hp h
    rw [lamE_empty, lamE_empty]

theorem ups_val (hk : k ≠ 0) (hp : p.valid) (c : Curve) (s : Side) :
    upsE k c s ((shpP p hp).x s) (valP p hp k id s) =
      upsE k c s ((shpP p hp).x s) (valP p hp k abs s) := by
  have h : ∀ j, hExponent k (valP p hp k id s j) = hExponent k (valP p hp k abs s j) := fun j => by
    unfold valP gP
    split_ifs
    · exact (hExp_even hk _).symm
    · rfl
  simp only [upsE, h]

theorem dE_ends (hk : k ≠ 0) (hp : p.valid) : ∃ κ : ℝ, ∀ c,
    dE k c (shpP p hp) (valP p hp k abs) (valP p hp k id) = denE k p c + κ := by
  refine ⟨(cstE k ((shpP p hp).x .left) (valP p hp k id .left) -
    cstE k ((shpP p hp).x .left) (valP p hp k abs .left)) +
    (cstE k ((shpP p hp).x .right) (valP p hp k id .right) -
    cstE k ((shpP p hp).x .right) (valP p hp k abs .right)), fun c => ?_⟩
  unfold dE tE denE facE
  simp only [ups_val hk hp, lam_val hp, id]
  ring

theorem valP_end (hp : p.valid) (he : p.endsOK) (s : Side) :
    valP p hp k abs s 0 = valP p hp k id s 0 ∧
      valP p hp k abs s (Fin.last _) = valP p hp k id s (Fin.last _) := by
  have h0 := vW_zero (WP p s)
  have h1 := vW_last (WP p s)
  by_cases h : p.required s
  · obtain ⟨e0, e1⟩ := he s h
    have w := WP_req h
    constructor
    · show gP p k abs s (vW (WP p s) 0) = gP p k id s (vW (WP p s) 0)
      rw [h0, w]; simp [gP, h, abs_of_nonneg e0]
    · show gP p k abs s (vW (WP p s) (Fin.last _)) = gP p k id s (vW (WP p s) (Fin.last _))
      rw [h1, w]; simp [gP, h, abs_of_nonneg e1]
  · constructor <;> simp [valP, gP, h]

/-- **The actual word on the avoidance event.** -/
theorem part_ends (hko : ordinary k) (hp : p.valid) (he : p.endsOK) :
    p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧ proportional (p.weighted k) (p.restricted k) := by
  obtain ⟨κ, -, hA⟩ := dens (S := shpP p hp) (σ := valP p hp k abs) (τ := valP p hp k id) hko
    (protected_gt hko.1 hp) (fun s => (valP_end hp he s).1) (fun s => (valP_end hp he s).2)
    (R := p.required) fun s hs => by
      by_contra h
      exact hs (funext fun j => by simp [valP, gP, h])
  obtain ⟨κ', hκ'⟩ := dE_ends (k := k) hko.1.ne' hp
  set P := chordal k ((shpP p hp).word (valP p hp k abs)) with hPdef
  have hav := measurableSet_avS p.required
  have hact : p.actual k = (shpP p hp).word (valP p hp k id) := wordFor_eq hp id
  have hr : p.restricted k = ENNReal.ofReal (Real.exp (κ' + κ)) • p.weighted k := by
    ext A hAm
    have e0 : p.restricted k A = chordal k ((shpP p hp).word (valP p hp k id)) (A ∩ avS p.required) :=
      by unfold Profile.restricted; rw [hact]; exact Measure.restrict_apply hAm
    have e2 : (A ∩ avS p.required : Set Curve) =ᵐ[P] A :=
      (ae_ref hko hp).mono fun c hc => propext ⟨fun h => h.1, fun h => ⟨h, hc.2.1⟩⟩
    rw [e0, hA A hAm, setLIntegral_congr e2, weighted_eq hko hp, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ hAm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun c => ?_
    rw [hκ', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hw : p.weighted k = ENNReal.ofReal (Real.exp (-(κ' + κ))) • p.restricted k := by
    rw [hr, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have hfin : p.restricted k univ < ⊤ := by
    have : IsProbabilityMeasure (chordal k (p.actual k)) := by
      rw [hact]; exact StageLaw.isProbabilityMeasure_chordal hko.1 (Shp.ordered _ _)
    unfold Profile.restricted
    exact measure_lt_top _ _
  refine ⟨?_, ?_, (Real.exp (-(κ' + κ))).toNNReal, Real.toNNReal_pos.2 (Real.exp_pos _), hw⟩
  · rw [hw, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · have h := part_pos hko hp
    rw [hw, Measure.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_right h zero_le

end IGBlueprint.Lib.N7_2Fin
