import IGBlueprint.Lib.N29_4BracketPatch
import IGBlueprint.Lib.N29_4FirstMomentBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- At a bounded safe stop, the continuous first sine moment is constant
whenever the actual capacity is constant. Consequently the continuous
driver is constant there too, since the mark images are capacity-continuous. -/
theorem stopped_driver_flat {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {q : ℝ}
    (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {W : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {R E : ℝ}
    (hR : 0 < R)
    (hg : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (W x) ∧ τ x ≠ ⊤ ∧
      ∀ t, (X x).track (cutAt τ t x) ⊆ closedBall 0 R ∧
        fillH ((X x).track (cutAt τ t x)) ⊆ closedBall 0 R ∧
        W x (cutAt τ t x) ∈ Icc ((X x).edge .left (cutAt τ t x)) ((X x).edge .right (cutAt τ t x)) ∧ |e x| ≤ E)
    {U Z : ℝ≥0 → Ω → ℝ} (hU : Martingale U (usualAugmentation F P) P)
    (hZ : Martingale Z (usualAugmentation F P) P)
    (hUZ : ∀ᵐ x ∂P, ∀ t,
      U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (W x (cutAt τ t x)) (e x)) ∧
      Z t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ)) :
    ∀ᵐ x ∂P, ∀ s t, s ≤ t → (X x).cap (cutAt τ s x) = (X x).cap (cutAt τ t x) →
      W x (cutAt τ s x) = W x (cutAt τ t x) := by
  let A := fun t x => 4*((X x).cap (cutAt τ t x) : ℝ)
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*wordRadius w R)+|chi q| *(32*R^2)
  have hgood : ∀ᵐ x ∂P, Continuous (U · x) ∧ Continuous (A · x) ∧ Monotone (A · x) ∧
      (∀ t, |U t x| ≤ K ∧ |A t x| ≤ 2*R^2) ∧ ∀ t, Z t x = (U t x)^2-A t x := by
    filter_upwards [hg,hUZ] with x hx he
    have hcut := cutAt_continuous τ hx.2.2.1
    have hRead := (readA_continuous hx.1 hw hx.2.1 (e x)).comp hcut
    have hcU : Continuous (U · x) := (continuous_const.mul (continuous_const.mul hRead)).congr fun t => (he t).1.symm
    have hcA : Continuous (A · x) := continuous_const.mul (NNReal.continuous_coe.comp
      ((n29_3 (X x) hx.1).2.2.1.comp hcut))
    have hcutmono : Monotone fun t => cutAt τ t x := fun s t hst => WithTop.coe_le_coe.1 (by
      rw [coe_cutAt,coe_cutAt]
      exact min_le_min_right _ (WithTop.coe_le_coe.2 hst))
    have hmA : Monotone (A · x) := fun s t hst => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (n29_3 (X x) hx.1).2.2.2.1 (hcutmono hst)) (by norm_num)
    refine ⟨hcU,hcA,hmA,fun t => ?_,fun t => (he t).2⟩
    obtain ⟨ht,hK,hW,hE⟩ := hx.2.2.2 t
    refine ⟨?_,?_⟩
    · rw [(he t).1]
      exact first_moment_bound hx.1 _ q hw b _ _ hR hK ht hW hE
    · dsimp [A]
      rw [abs_of_nonneg (by positivity)]
      linarith [cap_le_half_radius_sq hx.1 _ hK]
  obtain ⟨U',A',hU',hA',hcU,hcA,hmA,hUb,hAb,hEq⟩ := bounded_bracket_version hU hZ hgood
  have hflat := martingale_flat_of_bracket hU' hA' hcU hcA hmA hUb hAb
  filter_upwards [hg,hUZ,hEq,hflat] with x hx he he' hfl s t hst hcap
  have hAU : A' s x = A' t x := by rw [(he' s).2,(he' t).2]; simp [A,hcap]
  have hUe : U s x = U t x := by rw [←(he' s).1,←(he' t).1]; exact hfl s t hst hAU
  rw [(he s).1,(he t).1] at hUe
  have hcoef : -(Real.sqrt q)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 hq).ne')
  have hAe := mul_left_cancel₀ hcoef hUe
  have hmark (side : Side) (v : ℝ) (hv : 0 ≤ side.sign*v) :
      (X x).mark side v (cutAt τ s x) = (X x).mark side v (cutAt τ t x) := by
    obtain ⟨f,_,hf⟩ := (((n29_3 (X x) hx.1).2.2.2.2.2.1 side).2.2.2 v hv).2.1
    rw [hf,Function.comp_apply,Function.comp_apply,hcap]
  have hedge (side : Side) :
      (X x).edge side (cutAt τ s x) = (X x).edge side (cutAt τ t x) := by
    obtain ⟨f,_,hf⟩ := ((n29_3 (X x) hx.1).2.2.2.2.2.1 side).2.1
    rw [hf,Function.comp_apply,Function.comp_apply,hcap]
  have hmoment (side : Side) : moment (X x) w side (cutAt τ s x) = moment (X x) w side (cutAt τ t x) := by
    unfold moment
    apply Finset.sum_congr rfl
    intro i _
    rw [hmark side _ (by
      cases side
      · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
      · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i)]
  unfold readA at hAe
  rw [hmoment .left,hmoment .right,hedge .left,hedge .right] at hAe
  linarith

end IGBlueprint.Lib.N29_4
