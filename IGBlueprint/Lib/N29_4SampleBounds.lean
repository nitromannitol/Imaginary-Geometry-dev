import IGBlueprint.Lib.N29_4ForceWindow

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.MartChar InteractingSLE.Sec7.PocketTraversal

/-- A bounded physical prefix bounds the sampled stopped martingale and
the two support endpoints uniformly. -/
theorem sampled_window_bounds {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → HalfPath} {V : Ω → ℝ≥0 → ℝ} {t₀ : Ω → ℝ≥0} {w : Word} (hw : w.legal)
    (e : ℝ) {R : ℝ} (hR : 0 < R) {W : ℝ≥0 → Ω → ℝ} {C : Ω → ℝ≥0}
    (hWc : ∀ x, Continuous (W · x)) (hW0 : ∀ x, W 0 x = 0)
    (hWs : ∀ t x, W t x = W (min t (C x)) x)
    (hg : ∀ᵐ x ∂P, (X x).valid ∧ (X x).driven (V x) ∧ ∀ t ≤ t₀ x,
      (X x).track t ⊆ closedBall 0 R ∧ fillH ((X x).track t) ⊆ closedBall 0 R ∧
        V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t))
    (hEq : ∀ᵐ x ∂P, C x = (X x).cap (t₀ x) ∧ ∀ t ≤ t₀ x, W ((X x).cap t) x = V x t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂P,
      (C x : ℝ) ≤ R^2/2 ∧ ∀ u ≤ C x, |W u x| ≤ 6*R ∧
        |geomLW W (fun _ => augX w .left) 0 u x| ≤ 6*R ∧
        |geomRW W (fun _ => augX w .right) 0 u x| ≤ 6*R ∧
        |martProc (jointρ (augRho w .left e) (augRho w .right e)) W
          (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))) u x| ≤ K := by
  let L := (2+absTotal w .left+absTotal w .right+2*|e|) *(8*R^2+2*wordRadius w R)+|chi (1:ℝ)| *(32*R^2)
  let K := L/2+|initialA w|
  have hL : 0 ≤ L := by
    dsimp [L]
    have hword := wordRadius_ge w R
    have hrad : 0 ≤ wordRadius w R := by linarith
    have hLa := absTotal_nonneg w .left
    have hRa := absTotal_nonneg w .right
    positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hg,hEq] with x hx he
  refine ⟨by rw [he.1]; exact cap_le_half_radius_sq hx.1 _ (hx.2.2 _ le_rfl).2.1,fun u hu => ?_⟩
  obtain ⟨c,hc,hVc⟩ := hx.2.1.2.1
  have hWv (r : ℝ≥0) : W r x = c (min r ((X x).cap (t₀ x))) := by
    rw [hWs r x,he.1]
    obtain ⟨t,ht,htc⟩ := cap_range_Icc hx.1 (min_le_right r ((X x).cap (t₀ x)))
    rw [←htc,he.2 t ht,hVc]
    rfl
  obtain ⟨t,ht,hcap⟩ := cap_range_Icc hx.1 (show u ≤ (X x).cap (t₀ x) by rwa [←he.1])
  have hh := hx.2.2 t ht
  have hvl := edge_bound hx.1 t hR hh.2.1 hh.1 .left
  have hvr := edge_bound hx.1 t hR hh.2.1 hh.1 .right
  have hWb : |W u x| ≤ 6*R := by
    rw [←hcap,he.2 t ht]
    exact abs_le.2 ⟨(abs_le.1 hvl).1.trans hh.2.2.1,hh.2.2.2.trans (abs_le.1 hvr).2⟩
  have hL0 : geomLW W (fun _ => augX w .left) 0 u x = (X x).edge .left t := by
    have h := clamped_mark_read hx.1 hx.2.1 hc hVc (t₀ x) ht (hWc x) (hW0 x) hWv .left 0 (by simp)
    have hB : 0 ≤ (X x).extent .left t := N29_3M.extent_nonneg hx.1.1 hx.1.2.1 (by simp [Side.sign]) t
    simp [Side.sign,HalfPath.mark,hB,hcap] at h
    simp only [geomLW,augX,Fin.cases_zero,neg_zero,Bessel.realPath]
    change -(X x).edge .left t = RealFlow.rightImg (Bessel.realPath (fun t ω => -W t ω) x) 0 u at h
    linarith
  have hR0 : geomRW W (fun _ => augX w .right) 0 u x = (X x).edge .right t := by
    have h := clamped_mark_read hx.1 hx.2.1 hc hVc (t₀ x) ht (hWc x) (hW0 x) hWv .right 0 (by simp)
    have hB : 0 ≤ (X x).extent .right t := N29_3M.extent_nonneg hx.1.1 hx.1.2.1 (by simp [Side.sign]) t
    simp [Side.sign,HalfPath.mark,hB,hcap] at h
    exact h.symm
  refine ⟨hWb,by rwa [hL0],by rwa [hR0],?_⟩
  have hword := sampled_force_martProc hx.1 hw hx.2.1 hc hVc (t₀ x) (hWc x) (hW0 x) hWv e ht
  have hword' : martProc (jointρ (augRho w .left e) (augRho w .right e)) W
      (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))) u x =
      readA (X x) w t (V x t) e-initialA w := by
    rw [←hcap]
    simp only [martProc,martValue,Fintype.sum_sum_type,jointV,jointρ,Sum.elim_inl,Sum.elim_inr,geomLW,geomRW,Bessel.realPath] at hword ⊢
    exact hword
  have hA := first_moment_bound hx.1 t (1:ℝ) hw 0 (V x t) e hR hh.2.1 hh.1 hh.2.2 le_rfl
  have hAb : |readA (X x) w t (V x t) e| ≤ L/2 := by
    dsimp [L]
    simp only [Real.sqrt_one,inv_one,neg_one_mul,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_one,one_mul] at hA
    linarith
  rw [hword']
  exact (abs_sub _ _).trans (add_le_add_left hAb _)

end IGBlueprint.Lib.N29_4
