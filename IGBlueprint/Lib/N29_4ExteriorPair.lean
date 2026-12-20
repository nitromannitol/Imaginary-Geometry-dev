import IGBlueprint.Lib.N29_4ExteriorLimit
import IGBlueprint.Lib.N29_4MixedLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The simple-path branch admits normalized high point means and all
mixed Green compensators at one common physical/time stop. -/
theorem exterior_normalized_pair {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t) {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {m₀ : ℂ → ℝ} (hh : GFF P h m₀) {M : ChordMeans Ω}
    (hm : IsMeanProcess P F X h M) (hc : ExteriorCovariance P F X h M)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ᵐ x ∂P, (X x).capContinuous (W x))
    (hf : ∀ᵐ x ∂P, ∀ t, (X x).formula q w b t (W x t) 0 (M x t))
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
      (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      (∀ r : ℝ, 8*(R+1)+2 < r → ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧
        (∀ x, Continuous (Y · x)) ∧ ∀ᵐ x ∂P, ∀ t,
          Y t x = (X x).forceMean q w b (cutAt τ t x) (W x (cutAt τ t x)) 0 (r*I)) ∧
      (∀ r s : ℝ, 8*(R+1)+2 < r → 8*(R+1)+2 < s → ∃ Z : ℝ≥0 → Ω → ℝ,
        Martingale Z (usualAugmentation F P) P ∧ (∀ x, Continuous (Z · x)) ∧
          ∀ᵐ x ∂P, ∀ t, Z t x =
            (X x).forceMean q w b (cutAt τ t x) (W x (cutAt τ t x)) 0 (r*I)*
            (X x).forceMean q w b (cutAt τ t x) (W x (cutAt τ t x)) 0 (s*I)-
              actualGreenDiff (X x) (cutAt τ t x) (r*I) (s*I)) := by
  letI : IsProbabilityMeasure P := hh.1
  obtain ⟨τ,hτ,hτT,hτe,hfirst,hsecond⟩ := exterior_high_stopped_moments hX hA hw b hh hm hc hW hf hR T
  have hR' : 0 < R+1 := by linarith
  have hg : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t, fillH ((X x).track (cutAt τ t x)) ⊆ closedBall 0 (R+1) := by
    filter_upwards [hX,hτe] with x hx he
    refine ⟨hx,fun t => ?_⟩
    have ht : (cutAt τ t x : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
    have ht' : (cutAt τ t x : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [he] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact (hull_bounded_of_before_exit hx hR ht').trans (closedBall_subset_closedBall (by linarith))
  let m := GFF.bumpMass
  have hm0 : m ≠ 0 := GFF.bumpMass_pos.ne'
  refine ⟨τ,hτ,hτT,hτe,?_,?_⟩
  · intro r hr
    let φ := highBump r (by linarith)
    obtain ⟨Y,hY,hYc,hYe⟩ := hfirst r hr
    refine ⟨fun t x => m⁻¹*Y t x,hY.smul _,fun x => continuous_const.mul (hYc x),?_⟩
    filter_upwards [hYe,hg,hf] with x hy hx hfx t
    let u := cutAt τ t x
    have hsurv := highBump_survives hx.1 hR' (hx.2 t) hr le_rfl
    have hM := formula_bump_read hx.1 (hfx u) zero_lt_one hsurv
    change M x u φ = _ at hM
    simp only [one_pow,one_mul] at hM
    have he : Y t x = M x u φ := hy t
    rw [he,hM]
    change m⁻¹*(_*m) = _
    field_simp <;> rfl
  · intro r s hr hs
    let φ := highBump r (by linarith)
    let ψ := highBump s (by linarith)
    let c := greenCov H φ ψ
    obtain ⟨Z,hZ,hZc,hZe⟩ := hsecond r s hr hs
    refine ⟨fun t x => (m^2)⁻¹*(Z t x-c),(hZ.sub (martingale_const _ _ _)).smul _,
      fun x => continuous_const.mul ((hZc x).sub continuous_const),?_⟩
    filter_upwards [hZe,hg,hf] with x hz hx hfx t
    let u := cutAt τ t x
    have hrB := highBump_survives hx.1 hR' (hx.2 t) hr le_rfl
    have hsB := highBump_survives hx.1 hR' (hx.2 t) hs le_rfl
    have hM := formula_bump_read hx.1 (hfx u) zero_lt_one hrB
    have hN := formula_bump_read hx.1 (hfx u) zero_lt_one hsB
    change M x u φ = _ at hM
    change M x u ψ = _ at hN
    have hQ := actualGreen_bumps hx.1 u zero_lt_one zero_lt_one hrB hsB
    change c-greenCov ((X x).exterior u) φ ψ = _ at hQ
    simp only [one_pow,one_mul] at hM hN hQ
    have hQ' : greenCov ((X x).exterior u) φ ψ = c-m*m*actualGreenDiff (X x) u (r*I) (s*I) := by
      change c-_ = m*m*actualGreenDiff (X x) u (r*I) (s*I) at hQ
      linarith
    have he : Z t x = M x u φ*M x u ψ+greenCov ((X x).exterior u) φ ψ := hz t
    rw [he,hM,hN,hQ']
    change (m^2)⁻¹*(_*m*(_*m)+(c-m*m*actualGreenDiff (X x) u (r*I) (s*I))-c) = _
    field_simp
    ring

end IGBlueprint.Lib.N29_4
