import IGBlueprint.Lib.N30_5FinMkMesh1

/-!
# Node 30.5, `MeshNor`: one cell of the mesh

`G` lies between `L` and `H` on the event `B`. On `B` the conditional character given `G` differs little from the normal
one with the mean at the lower end of the cell and the variance `V` (`cell_bound`, `cell_bound_eps`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

theorem norm_cis_sub (x y : ℝ) : ‖cis x - cis y‖ = 2 * |Real.sin ((x - y) / 2)| := by
  have h2 : cis x - cis y = (cis (x - y) - 1) * cis y := by
    have h := cis_addR (x - y) y
    rw [sub_add_cancel] at h
    rw [h]; ring
  rw [h2, norm_mul, norm_cisR, mul_one, cis, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two]

theorem norm_charG_sub_le {t a b v w V : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ V) (h2 : V ≤ v) :
    ‖charGaussian (t * b) (t ^ 2 * w) - charGaussian (t * a) (t ^ 2 * V)‖ ≤
      2 * |Real.sin (t * (b - a) / 2)| + t ^ 2 * (v - w) / 2 := by
  have e : charGaussian (t * b) (t ^ 2 * w) - charGaussian (t * a) (t ^ 2 * V) =
      (cis (t * b) - cis (t * a)) * (Real.exp (-(t ^ 2 * w / 2)) : ℂ) +
      cis (t * a) * ((Real.exp (-(t ^ 2 * w / 2)) - Real.exp (-(t ^ 2 * V / 2)) : ℝ) : ℂ) := by
    rw [charG_cis, charG_cis]; push_cast; ring
  have hw : 0 ≤ t ^ 2 * w := by positivity
  have hwV : t ^ 2 * w ≤ t ^ 2 * V := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  have hVv : t ^ 2 * V ≤ t ^ 2 * v := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  have hE1 : Real.exp (-(t ^ 2 * w / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 := Real.exp_pos (-(t ^ 2 * w / 2))
  have hE2 : Real.exp (-(t ^ 2 * V / 2)) ≤ Real.exp (-(t ^ 2 * w / 2)) := Real.exp_le_exp.2 (by linarith)
  have hE3 : Real.exp (-(t ^ 2 * w / 2)) - Real.exp (-(t ^ 2 * V / 2)) ≤ t ^ 2 * (v - w) / 2 := by
    have h3 : Real.exp (-(t ^ 2 * V / 2)) = Real.exp (-(t ^ 2 * w / 2)) * Real.exp (-(t ^ 2 * V / 2 - t ^ 2 * w / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 := Real.add_one_le_exp (-(t ^ 2 * V / 2 - t ^ 2 * w / 2))
    rw [h3]
    nlinarith
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_cis_sub, ← mul_sub, Complex.norm_real, Real.norm_of_nonneg hE0.le]
    exact mul_le_of_le_one_right (by positivity) hE1
  · rw [norm_mul, norm_cisR, one_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hE2)]
    exact hE3

section Cell
variable {Ω : Type} {G L H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit mΩ in
/-- What is read from `L` is read from `G` on `B`. -/
theorem measurable_indicator_of_inter {B : Set Ω} (hB : MeasurableSet[G] B)
    (hLB : ∀ T, MeasurableSet[L] T → MeasurableSet[G] (T ∩ B)) {a : Ω → ℝ} (ha : Measurable[L] a) :
    Measurable[G] (B.indicator a) := by
  intro s hs
  rw [indicator_preimage, Set.ite]
  refine (hLB _ (ha hs)).union (MeasurableSet.diff ?_ hB)
  exact (measurable_const (a := (0 : ℝ))) hs

/-- On `B` the conditional means given `G` and given `H` agree up to a further mean given `G`. -/
theorem condExp_indicator_through (hG : G ≤ mΩ) (hH : H ≤ mΩ) {B : Set Ω} (hB : MeasurableSet[G] B)
    (hGB : ∀ T, MeasurableSet[G] T → MeasurableSet[H] (T ∩ B)) {f : Ω → ℂ} (hf : Integrable f P) :
    B.indicator (P[f | G]) =ᵐ[P] P[B.indicator (P[f | H]) | G] := by
  have hBm := hG _ hB
  refine (condExp_indicator hf hB).symm.trans ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq hG (integrable_condExp.indicator hBm)
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hG (hf.indicator hBm) hs, setIntegral_indicator hBm, setIntegral_indicator hBm,
    setIntegral_condExp hH hf (hGB s hs)]

/-- **One cell of the mesh.** -/
theorem cell_bound (hG : G ≤ mΩ) (hLH : L ≤ H) (hH : H ≤ mΩ) {B C : Set Ω} (hB : MeasurableSet[G] B) (hBC : B ⊆ C)
    (hGB : ∀ T, MeasurableSet[G] T → MeasurableSet[H] (T ∩ B))
    (hLB : ∀ T, MeasurableSet[L] T → MeasurableSet[G] (T ∩ B))
    {Y Y' κ a b v w V : Ω → ℝ} {Λ : ℝ} (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P) (hκ : Measurable[G] κ)
    (hYκ : ∀ᵐ x ∂P, x ∈ B → Y x = Y' x + κ x)
    (ha : Measurable[L] a) (hv : Measurable[L] v) (hb : Measurable[H] b) (hw : Measurable[H] w) (hVm : Measurable[G] V)
    (hvw : ∀ᵐ x ∂P, x ∈ C → 0 ≤ w x ∧ w x ≤ v x ∧ v x ≤ Λ) (hV : ∀ᵐ x ∂P, x ∈ B → w x ≤ V x ∧ V x ≤ v x) (t : ℝ)
    (hHc : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y' y) | H]) x = charGaussian (t * b x) (t ^ 2 * w x)) :
    ∫ x in B, ‖(P[fun y => cis (t * Y y) | G]) x - charGaussian (t * (a x + κ x)) (t ^ 2 * V x)‖ ∂P ≤
      ∫ x in B, (2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 * (v x - w x) / 2) ∂P := by
  have hBm := hG _ hB
  have hf := integrable_cisR hY t
  have hf' := integrable_cisR hY' t
  set h := P[fun y => cis (t * Y' y) | H] with hh
  let g : Ω → ℂ := B.indicator fun x => cis (t * κ x)
  have hg : StronglyMeasurable[G] g := by
    let := G
    exact ((continuous_cisR.measurable.comp (measurable_const.mul hκ)).indicator hB).stronglyMeasurable
  have hgf : Integrable (fun x => g x * cis (t * Y' x)) P := by
    refine Integrable.of_bound (C := 1) ((hg.mono hG).aestronglyMeasurable.mul hf'.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_cisR, mul_one]
    exact (norm_indicator_le_norm_self _ _).trans (norm_cisR _).le
  have e2 : (B.indicator fun y => cis (t * Y y)) =ᵐ[P] fun x => g x * cis (t * Y' x) := by
    filter_upwards [hYκ] with x hx
    by_cases hxB : x ∈ B
    · simp only [g, indicator_of_mem hxB]
      rw [hx hxB, ← cis_addR]; congr 1; ring
    · simp only [g, indicator_of_notMem hxB, zero_mul]
  -- the normal character with the mean at the lower end
  let z : Ω → ℂ := fun x => B.indicator (fun _ => (1 : ℂ)) x * charGaussian (t * B.indicator a x) (t ^ 2 * V x)
  have hz : StronglyMeasurable[G] z := by
    have h1 := measurable_indicator_of_inter hB hLB ha
    let := G
    refine Measurable.stronglyMeasurable ((measurable_const.indicator hB).mul ?_)
    have h2 : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
    exact h2.measurable.comp ((measurable_const.mul h1).prodMk (measurable_const.mul hVm))
  have hzB : ∀ x ∈ B, z x = charGaussian (t * a x) (t ^ 2 * V x) := fun x hx => by
    simp only [z, indicator_of_mem hx, one_mul]
  have hzi : Integrable z P := by
    refine Integrable.of_bound (C := 1) (hz.mono hG).aestronglyMeasurable ?_
    filter_upwards [hvw, hV] with x h1 h2
    by_cases hx : x ∈ B
    · rw [hzB x hx, charG_cis, norm_mul, norm_cisR, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := mul_nonneg (sq_nonneg t) ((h1 (hBC hx)).1.trans (h2 hx).1)
      linarith
    · simp only [z, indicator_of_notMem hx, zero_mul, norm_zero]; exact zero_le_one
  have hhi : Integrable (B.indicator h) P := integrable_condExp.indicator hBm
  have e6 : ∀ᵐ x ∂P, x ∈ B →
      ‖(P[fun y => cis (t * Y y) | G]) x - charGaussian (t * (a x + κ x)) (t ^ 2 * V x)‖ ≤
        (P[fun y => ‖(B.indicator h - z) y‖ | G]) x := by
    filter_upwards [condExp_indicator hf hB, condExp_congr_ae (m := G) e2, condExp_mulC hg hgf hf',
      condExp_indicator_through hG hH hB hGB hf', condExp_sub hhi hzi G, norm_condExp_le (m := G) (μ := P) (B.indicator h - z)]
      with x h1 h2 h3 h4 h5 h6 hx
    refine le_trans (le_of_eq ?_) h6
    rw [indicator_of_mem hx] at h1 h4
    rw [h5, Pi.sub_apply, condExp_of_stronglyMeasurable hG hz hzi, ← h1, h2, h3, h4, hzB x hx]
    have h7 : charGaussian (t * (a x + κ x)) (t ^ 2 * V x) = g x * charGaussian (t * a x) (t ^ 2 * V x) := by
      simp only [g, indicator_of_mem hx]
      rw [charG_cis, charG_cis, ← mul_assoc, ← cis_addR]; congr 2; ring
    rw [h7, ← mul_sub, norm_mul]
    simp only [g, indicator_of_mem hx]
    rw [norm_cisR, one_mul]
  have hni : Integrable (fun y => ‖(B.indicator h - z) y‖) P := (hhi.sub hzi).norm
  calc _ ≤ ∫ x in B, (P[fun y => ‖(B.indicator h - z) y‖ | G]) x ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) integrable_condExp.integrableOn
          ((ae_restrict_iff' hBm).2 e6)
    _ = ∫ x in B, ‖(B.indicator h - z) x‖ ∂P := setIntegral_condExp hG hni hB
    _ ≤ _ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ?_ ?_
      · have hm : Measurable fun x => 2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 * (v x - w x) / 2 := by
          have ha' := ha.mono (hLH.trans hH) le_rfl
          have hv' := hv.mono (hLH.trans hH) le_rfl
          have hb' := hb.mono hH le_rfl
          have hw' := hw.mono hH le_rfl
          fun_prop
        refine Integrable.of_bound (C := 2 * 1 + t ^ 2 * Λ / 2) hm.aestronglyMeasurable ?_
        rw [ae_restrict_iff' hBm]
        filter_upwards [hvw] with x hx hxB
        obtain ⟨h1, h2, h3⟩ := hx (hBC hxB)
        have h4 := mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2)
        have h5 := mul_le_mul_of_nonneg_left (show v x - w x ≤ Λ by linarith) (sq_nonneg t)
        rw [Real.norm_of_nonneg (by positivity)]
        have := Real.abs_sin_le_one (t * (b x - a x) / 2)
        linarith
      · refine (ae_restrict_iff' hBm).2 ?_
        filter_upwards [hHc, hvw, hV] with x h1 h2 h3 hx
        rw [Pi.sub_apply, indicator_of_mem hx, hzB x hx, h1 (hBC hx)]
        exact norm_charG_sub_le (h2 (hBC hx)).1 (h3 hx).1 (h3 hx).2

end Cell
end IGBlueprint.Lib.N30_5Fin
