import IGBlueprint.Lib.N29_4GreenStopRead
import IGBlueprint.Lib.N29_4PlaneBounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

theorem green_stopped_normalized_at {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {M : ChordMeans Ω}
    (hc : GreenBrackets P F X M) {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (nullAugmented F P) τ) {T : ℝ≥0} (hτT : ∀ x, τ x ≤ T)
    {R E : ℝ} {z : ℂ} (hR : 0 < R) (hE : 0 ≤ E) (hr : 8*R+2 < z.im)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      (X x).track t ⊆ closedBall 0 R ∧ fillH ((X x).track t) ⊆ closedBall 0 R ∧
      V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) ∧ |e x| ≤ E)
    (hread : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t (highBumpAt z (by have := wordRadius_ge w R; linarith)) =
        (X x).forceMean q w b t (V x t) (e x) z*GFF.bumpMass) :
    ∃ Y Z : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧
      Martingale Z (usualAugmentation F P) P ∧ (∀ x, Continuous (Y · x)) ∧
      (∀ x, Continuous (Z · x)) ∧ ∀ᵐ x ∂P, ∀ t,
        Y t x = (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) z ∧
        Z t x = (Y t x)^2-actualGreenDiff (X x) (cutAt τ t x) z z := by
  let B := wordRadius w R
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  have hr' : 8*R+2 < z.im := by linarith
  have hr0 : 0 < z.im := by linarith
  let φ := highBumpAt z (by linarith)
  let m := GFF.bumpMass
  have hm0 : m ≠ 0 := GFF.bumpMass_pos.ne'
  let c := greenCov H φ φ
  let C := forceMeanBound q w b E*|m|
  let ζ := fun x => (X x).lifetime φ φ
  have hsafe : ∀ᵐ x ∂P, τ x < ζ x := by
    filter_upwards [hgeom] with x hx
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hτT x))
    have h := hx.2 t ht.le
    have hs := (GFF.tsupport_bumpFun_subset zero_lt_one).trans
      (high_survives_at hx.1 hR h.2.1 hr' (t := t) le_rfl)
    rw [←ht]
    exact (survives_iff_lifetime hx.1 φ φ t).1 ⟨hs,hs⟩
  have hmeanBound : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → |M x t φ| ≤ C := by
    filter_upwards [hgeom,hread] with x hx hy t ht
    obtain ⟨htrack,hK,hV,he⟩ := hx.2 t ht
    rw [hy t ht,abs_mul]
    exact mul_le_mul_of_nonneg_right (high_mean_bound_at hx.1 q w b t (V x t) (e x) hR hK (by linarith) he) (abs_nonneg _)
  have hsecondBound : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      |M x t φ*M x t φ+greenCov ((X x).exterior t) φ φ| ≤ C^2+|c| +m^2*(6*R/z.im) := by
    filter_upwards [hgeom,hmeanBound] with x hx hy t ht
    have hK := (hx.2 t ht).2.1
    have hB := high_survives_at hx.1 hR hK hr' le_rfl
    have hQ := actualGreen_bumps hx.1 t zero_lt_one zero_lt_one hB hB
    change c-greenCov ((X x).exterior t) φ φ = _ at hQ
    simp only [one_pow,one_mul] at hQ
    have hQ' : greenCov ((X x).exterior t) φ φ = c-m*m*actualGreenDiff (X x) t z z := by
      change c-_ = m*m*actualGreenDiff (X x) t z z at hQ
      linarith
    have hD := high_diagonal_bound_at hx.1 t hR hK hr'
    rw [hQ',show M x t φ*M x t φ+(c-m*m*actualGreenDiff (X x) t z z) =
      (M x t φ)^2+c+(-(m^2*actualGreenDiff (X x) t z z)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg m)]
    refine add_le_add ((abs_add_le _ _).trans ?_) (mul_le_mul_of_nonneg_left hD (sq_nonneg m))
    rw [abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (by nlinarith [abs_le.1 (hy t ht)]) le_rfl
  obtain ⟨Y,hY,hYc,hYe⟩ := stopped_martingale_of_green_local (hc.1 φ) hτ hτT hsafe hmeanBound
  obtain ⟨Z,hZ,hZc,hZe⟩ := stopped_martingale_of_green_local (hc.2 φ φ) hτ hτT hsafe hsecondBound
  have hYb : ∀ᵐ x ∂P, ∀ t, |Y t x| ≤ C := by
    filter_upwards [hYe,hmeanBound] with x hx hy t
    rw [hx t]
    exact hy (cutAt τ t x) (by rw [coe_cutAt]; exact min_le_right _ _)
  have hZb : ∀ᵐ x ∂P, ∀ t, |Z t x| ≤ C^2+|c|+m^2*(6*R/z.im) := by
    filter_upwards [hZe,hsecondBound] with x hx hy t
    rw [hx t]
    exact hy (cutAt τ t x) (by rw [coe_cutAt]; exact min_le_right _ _)
  let U := fun t x => m⁻¹*Y t x
  let N := fun t x => (m^2)⁻¹*(Z t x-c)
  refine ⟨U,N,(bounded_martingale_usual hY hYc hYb).smul _,
    ((bounded_martingale_usual hZ hZc hZb).sub (martingale_const _ _ _)).smul _,
    fun x => continuous_const.mul (hYc x),fun x => continuous_const.mul ((hZc x).sub continuous_const),?_⟩
  filter_upwards [hYe,hZe,hgeom,hread] with x hy hz hg hread' t
  let u := cutAt τ t x
  have ht : (u : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
  have hM := hread' u ht
  have hB := high_survives_at hg.1 hR (hg.2 u ht).2.1 hr' le_rfl
  have hQ := actualGreen_bumps hg.1 u zero_lt_one zero_lt_one hB hB
  change c-greenCov ((X x).exterior u) φ φ = _ at hQ
  simp only [one_pow,one_mul] at hQ
  have hQ' : greenCov ((X x).exterior u) φ φ = c-m*m*actualGreenDiff (X x) u z z := by
    change c-_ = m*m*actualGreenDiff (X x) u z z at hQ
    linarith
  have hU : U t x = (X x).forceMean q w b u (V x u) (e x) z := by
    dsimp [U]
    have he : Y t x = M x u φ := hy t
    rw [he,hM]
    change m⁻¹*(_*m) = _
    field_simp
  refine ⟨hU,?_⟩
  have he : Z t x = M x u φ*M x u φ+greenCov ((X x).exterior u) φ φ := hz t
  dsimp [N]
  rw [he,hU,hM,hQ']
  change (m^2)⁻¹*(_*m*(_*m)+(c-m*m*actualGreenDiff (X x) u z z)-c) = _
  field_simp
  ring


end IGBlueprint.Lib.N29_4
