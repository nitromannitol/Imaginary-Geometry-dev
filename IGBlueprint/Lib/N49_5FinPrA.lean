import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 49.5, `ProdStep`: a limit of conditional expectations

`cond_lim`: the observations `Zn n` converge to `Z`, and the functions `ξn n` to `ξ`. If the integral of `ξn n` under the law given `Zn n` has a
limit which depends only on `Z`, then this limit is the integral of `ξ` under the law given `Z`. All of it is asked only on an event `Z ∈ G`,
which need not be measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω S : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Fib
variable [MeasurableSpace S] {F : Ω → S} {κ : S → Measure Ω}

/-- The observation is constant under the law given its value. -/
theorem fibre_eq [MeasurableEq S] [Nonempty Ω] (h : Given P F id κ) : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (F g), F g' = F g := by
  obtain ⟨κ', hκ', he, hj⟩ := N1_1.map_pair_eq_compProd h
  have hF := h.1
  have hE : MeasurableSet {p : S × Ω | hF.mk F p.2 = p.1} := measurableSet_eq_fun (hF.measurable_mk.comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ p ∂(P.map F) ⊗ₘ κ', hF.mk F p.2 = p.1 := by
    rw [← hj]
    refine (ae_map_iff (hF.prodMk aemeasurable_id) hE).2 ?_
    filter_upwards [hF.ae_eq_mk] with g hg using hg.symm
  have h2 := ae_of_ae_map hF (Measure.ae_ae_of_ae_compProd h1)
  filter_upwards [h2, ae_of_ae_map hF he, N27_1Fin.fibre_ae h hF.ae_eq_mk] with g a1 a2 a3
  rw [a2] at a1
  filter_upwards [a1, a3] with g' b1 b2
  rw [b2]; exact b1

/-- **The integral over the fibres.** -/
theorem int_fibre [Nonempty Ω] (h : Given P F id κ) {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hb : ∀ᵐ g ∂P, |ξ g| ≤ 1) :
    (∃ ρ : S → ℝ, StronglyMeasurable ρ ∧ ∀ᵐ g ∂P, ∫ x, ξ x ∂κ (F g) = ρ (F g)) ∧ AEStronglyMeasurable (fun g => ∫ x, ξ x ∂κ (F g)) P ∧ (∀ᵐ g ∂P, |∫ x, ξ x ∂κ (F g)| ≤ 1) ∧
      ∀ H : S → ℝ, Measurable H → (∃ C, ∀ x, |H x| ≤ C) → ∫ g, H (F g) * ξ g ∂P = ∫ g, H (F g) * ∫ x, ξ x ∂κ (F g) ∂P := by
  obtain ⟨κ', hκ', he, hj⟩ := N1_1.map_pair_eq_compProd h
  have hF := h.1
  have hm : StronglyMeasurable fun y => ∫ x, hξ.mk ξ x ∂κ' y :=
    (hξ.measurable_mk.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ')
  have e1 : (fun g => ∫ x, ξ x ∂κ (F g)) =ᵐ[P] fun g => ∫ x, hξ.mk ξ x ∂κ' (F g) := by
    filter_upwards [ae_of_ae_map hF he, N27_1Fin.fibre_ae h hξ.ae_eq_mk] with g a1 a2
    rw [a1]; exact integral_congr_ae a2
  have hb' : ∀ᵐ g ∂P, |∫ x, ξ x ∂κ (F g)| ≤ 1 := by
    filter_upwards [ae_of_ae_map hF h.2.2.2.1, N27_1Fin.fibre_ae h hb] with g hg hb2
    have hg' := hg
    have := norm_integral_le_of_norm_le_const (μ := κ (F g)) (f := ξ) hb2
    simpa using this
  refine ⟨⟨_, hm, e1⟩, (hm.aestronglyMeasurable.comp_aemeasurable hF).congr e1.symm, hb', fun H hH ⟨C, hC⟩ => ?_⟩
  have e2 : ∫ g, H (F g) * ξ g ∂P = ∫ p, H p.1 * hξ.mk ξ p.2 ∂P.map fun g => (F g, g) := by
    have e0 := integral_map (f := fun p : S × Ω => H p.1 * hξ.mk ξ p.2) (hF.prodMk (aemeasurable_id (μ := P)))
      ((hH.comp measurable_fst).mul (hξ.measurable_mk.comp measurable_snd)).aestronglyMeasurable
    refine Eq.trans ?_ e0.symm
    exact integral_congr_ae (hξ.ae_eq_mk.mono fun g hg => by simp only [id]; rw [hg])
  have hμ : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hbk : ∀ᵐ g ∂P, |hξ.mk ξ g| ≤ 1 := by
    filter_upwards [hξ.ae_eq_mk, hb] with g hg h1; rw [← hg]; exact h1
  have hi : Integrable (fun p : S × Ω => H p.1 * hξ.mk ξ p.2) ((P.map F) ⊗ₘ κ') := by
    rw [← hj]
    refine Integrable.of_bound (C := C * 1) ((hH.comp measurable_fst).mul (hξ.measurable_mk.comp measurable_snd)).aestronglyMeasurable ?_
    refine (ae_map_iff (hF.prodMk aemeasurable_id) ?_).2 (hbk.mono fun g hg => ?_)
    · exact measurableSet_le ((hH.comp measurable_fst).mul (hξ.measurable_mk.comp measurable_snd)).norm measurable_const
    · rw [norm_mul]
      exact mul_le_mul (hC _) hg (abs_nonneg _) ((abs_nonneg _).trans (hC (F g)))
  have hj' : P.map (fun g => (F g, g)) = (P.map F) ⊗ₘ κ' := hj
  rw [e2, hj', Measure.integral_compProd hi]
  have e3 : ∀ x, ∫ y, H (x, y).1 * hξ.mk ξ (x, y).2 ∂κ' x = H x * ∫ y, hξ.mk ξ y ∂κ' x := fun x => by
    simp only; rw [integral_const_mul]
  simp only [e3]
  refine (integral_map (f := fun x => H x * ∫ y, hξ.mk ξ y ∂κ' x) hF (hH.stronglyMeasurable.mul hm).aestronglyMeasurable).trans ?_
  exact integral_congr_ae (e1.mono fun g hg => by simp only at hg ⊢; rw [hg])

end Fib

variable [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableEq S] [Nonempty Ω]

omit [MeasurableEq S] in
/-- The mean of the difference goes to zero on each event of the limit. -/
theorem diff_lim {Z : Ω → S} {Zn : ℕ → Ω → S} {κn : ℕ → S → Measure Ω} (hZ : AEMeasurable Z P) (hn : ∀ n, Given P (Zn n) id (κn n))
    (hl : ∀ᵐ g ∂P, Tendsto (fun n => Zn n g) atTop (𝓝 (Z g))) {ξn : ℕ → Ω → ℝ} (hξn : ∀ n, AEMeasurable (ξn n) P) (hbn : ∀ n g, |ξn n g| ≤ 1)
    {φ : S → ℝ} (hφ : Measurable φ) (hφb : ∀ x, |φ x| ≤ 1) :
    Tendsto (fun n => ∫ g, φ (Z g) * (ξn n g - ∫ x, ξn n x ∂κn n (Zn n g)) ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  set an : ℕ → Ω → ℝ := fun n g => ∫ x, ξn n x ∂κn n (Zn n g) with han
  have hq := fun n => (int_fibre (hn n) (hξn n) (ae_of_all _ (hbn n))).2
  have hdm : ∀ n, AEStronglyMeasurable (fun g => ξn n g - an n g) P := fun n => (hξn n).aestronglyMeasurable.sub (hq n).1
  have hdb : ∀ n, ∀ᵐ g ∂P, |ξn n g - an n g| ≤ 2 := fun n => (hq n).2.1.mono fun g hg => by
    have h1 := abs_le.1 (hbn n g)
    have h2 := abs_le.1 hg
    exact abs_le.2 ⟨by simp only [han] at *; linarith, by simp only [han] at *; linarith⟩
  have hφi : Integrable φ (P.map Z) := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hφb)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H, hH, hHi⟩ := hφi.exists_boundedContinuous_integral_sub_le (show 0 < ε / 8 by linarith)
  have hHc : ∃ C, ∀ x, |H x| ≤ C := ⟨‖H‖, fun x => H.norm_coe_le_norm x⟩
  obtain ⟨C, hC⟩ := hHc
  have hHm : Measurable H := H.continuous.measurable
  -- the second error
  have h2 : Tendsto (fun n => ∫ g, |H (Z g) - H (Zn n g)| ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n g => |H (Z g) - H (Zn n g)|) (f := fun _ => (0 : ℝ)) (fun _ => 2 * C)
      (fun n => ((hHm.comp_aemeasurable hZ).sub (hHm.comp_aemeasurable (hn n).1)).aestronglyMeasurable.norm) (integrable_const _)
      (fun n => ae_of_all _ fun g => ?_) ?_
    · simpa using this
    · rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.1 (hC (Z g))
      have h2 := abs_le.1 (hC (Zn n g))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · filter_upwards [hl] with g hg
      have h3 : Tendsto (fun n => H (Zn n g)) atTop (𝓝 (H (Z g))) := (H.continuous.tendsto _).comp hg
      have h4 := (tendsto_const_nhds (x := H (Z g))).sub h3
      rw [sub_self] at h4
      simpa using h4.abs
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h2) (ε / 8) (by linarith)
  refine ⟨N, fun n hn' => ?_⟩
  have h3 := hN n hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h3
  have i1 : Integrable (fun g => |φ (Z g) - H (Z g)|) P := ((hφi.sub hHi).norm).comp_aemeasurable hZ
  have i2 : Integrable (fun g => |H (Z g) - H (Zn n g)|) P :=
    Integrable.of_bound ((hHm.comp_aemeasurable hZ).sub (hHm.comp_aemeasurable (hn n).1)).aestronglyMeasurable.norm (2 * C) (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.1 (hC (Z g))
      have h2 := abs_le.1 (hC (Zn n g))
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  have h4 : ∫ g, |φ (Z g) - H (Z g)| ∂P ≤ ε / 8 := by
    have := integral_map hZ (f := fun x => ‖φ x - H x‖) (hφi.sub hHi).norm.aestronglyMeasurable
    exact this.symm.trans_le hH
  have h5 : ∫ g, H (Zn n g) * (ξn n g - an n g) ∂P = 0 := by
    have i3 : Integrable (fun g => H (Zn n g) * ξn n g) P :=
      Integrable.of_bound ((hHm.comp_aemeasurable (hn n).1).mul (hξn n)).aestronglyMeasurable (C * 1) (ae_of_all _ fun g => by
        rw [norm_mul]; exact mul_le_mul (hC _) (hbn n g) (abs_nonneg _) ((abs_nonneg _).trans (hC (Z g))))
    have i4 : Integrable (fun g => H (Zn n g) * an n g) P :=
      Integrable.of_bound ((hHm.comp_aemeasurable (hn n).1).aestronglyMeasurable.mul (hq n).1) (C * 1) ((hq n).2.1.mono fun g hg => by
        rw [norm_mul]; exact mul_le_mul (hC _) hg (abs_nonneg _) ((abs_nonneg _).trans (hC (Z g))))
    simp only [mul_sub]
    rw [integral_sub i3 i4, (hq n).2.2 H hHm ⟨C, hC⟩, sub_self]
  have i5 : Integrable (fun g => H (Zn n g) * (ξn n g - an n g)) P :=
    Integrable.of_bound ((hHm.comp_aemeasurable (hn n).1).aestronglyMeasurable.mul (hdm n)) (C * 2) ((hdb n).mono fun g hg => by
      rw [norm_mul]; exact mul_le_mul (hC _) hg (abs_nonneg _) ((abs_nonneg _).trans (hC (Z g))))
  have i6 : Integrable (fun g => φ (Z g) * (ξn n g - an n g)) P :=
    Integrable.of_bound ((hφ.comp_aemeasurable hZ).aestronglyMeasurable.mul (hdm n)) (1 * 2) ((hdb n).mono fun g hg => by
      rw [norm_mul]; exact mul_le_mul (hφb _) hg (abs_nonneg _) zero_le_one)
  rw [Real.dist_eq, sub_zero]
  have h6 : ∫ g, φ (Z g) * (ξn n g - an n g) ∂P = ∫ g, (φ (Z g) * (ξn n g - an n g) - H (Zn n g) * (ξn n g - an n g)) ∂P := by
    rw [integral_sub i6 i5, h5, sub_zero]
  have h7 : |∫ g, (φ (Z g) * (ξn n g - an n g) - H (Zn n g) * (ξn n g - an n g)) ∂P| ≤
      ∫ g, 2 * (|φ (Z g) - H (Z g)| + |H (Z g) - H (Zn n g)|) ∂P := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae (i6.sub i5).abs ((i1.add i2).const_mul 2) ((hdb n).mono fun g hg => ?_))
    show |_| ≤ _
    rw [← sub_mul, abs_mul]
    have h8 : |φ (Z g) - H (Zn n g)| ≤ |φ (Z g) - H (Z g)| + |H (Z g) - H (Zn n g)| := abs_sub_le _ _ _
    calc _ ≤ (|φ (Z g) - H (Z g)| + |H (Z g) - H (Zn n g)|) * 2 := mul_le_mul h8 hg (abs_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  have h9 : ∫ g, 2 * (|φ (Z g) - H (Z g)| + |H (Z g) - H (Zn n g)|) ∂P = 2 * (∫ g, |φ (Z g) - H (Z g)| ∂P + ∫ g, |H (Z g) - H (Zn n g)| ∂P) := by
    rw [integral_const_mul, integral_add i1 i2]
  have h10 : |∫ g, φ (Z g) * (ξn n g - an n g) ∂P| ≤ 2 * (ε / 8 + ε / 8) := by
    rw [h6]; refine h7.trans (h9.le.trans ?_); linarith
  linarith

/-- **The limit of the conditional means.** -/
theorem cond_lim {Z : Ω → S} {Zn : ℕ → Ω → S} {κ : S → Measure Ω} {κn : ℕ → S → Measure Ω} (h : Given P Z id κ)
    (hn : ∀ n, Given P (Zn n) id (κn n)) (hl : ∀ᵐ g ∂P, Tendsto (fun n => Zn n g) atTop (𝓝 (Z g))) {ξ : Ω → ℝ} {ξn : ℕ → Ω → ℝ}
    (hξ : AEMeasurable ξ P) (hξn : ∀ n, AEMeasurable (ξn n) P) (hb : ∀ g, |ξ g| ≤ 1) (hbn : ∀ n g, |ξn n g| ≤ 1) {G : Set S} {θ : S → ℝ}
    (hG : ∀ᵐ g ∂P, Z g ∈ G → Tendsto (fun n => ξn n g) atTop (𝓝 (ξ g)) ∧ Tendsto (fun n => ∫ x, ξn n x ∂κn n (Zn n g)) atTop (𝓝 (θ (Z g)))) :
    ∀ᵐ g ∂P, Z g ∈ G → ∫ x, ξ x ∂κ (Z g) = θ (Z g) := by
  have hZ := h.1
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  obtain ⟨κ', hκ', he, hj⟩ := N1_1.map_pair_eq_compProd h
  have hq := fun n => (int_fibre (hn n) (hξn n) (ae_of_all _ (hbn n))).2
  set an : ℕ → Ω → ℝ := fun n g => ∫ x, ξn n x ∂κn n (Zn n g) with han
  set A : ℕ → Ω → ℝ := fun n => (hq n).1.mk _ with hA
  set X : ℕ → Ω → ℝ := fun n => (hξn n).mk _ with hX
  have hAm : ∀ n, Measurable (A n) := fun n => (hq n).1.stronglyMeasurable_mk.measurable
  have hXm : ∀ n, Measurable (X n) := fun n => (hξn n).measurable_mk
  have hAe : ∀ᵐ g ∂P, ∀ n, an n g = A n g := ae_all_iff.2 fun n => (hq n).1.ae_eq_mk
  have hXe : ∀ᵐ g ∂P, ∀ n, ξn n g = X n g := ae_all_iff.2 fun n => (hξn n).ae_eq_mk
  -- the event of convergence
  set G' : Set Ω := {g | Tendsto (fun n => X n g) atTop (𝓝 (hξ.mk ξ g))} ∩ {g | ∃ l, Tendsto (fun n => A n g) atTop (𝓝 l)} with hG'
  have hGm : MeasurableSet G' :=
    (measurableSet_tendsto_fun hXm hξ.measurable_mk).inter (measurableSet_exists_tendsto hAm)
  set f : Ω → ℝ := G'.indicator fun g => limUnder atTop fun n => A n g with hf
  have hfl : ∀ g ∈ G', Tendsto (fun n => A n g) atTop (𝓝 (f g)) := fun g hg => by
    rw [hf, indicator_of_mem hg]; exact tendsto_nhds_limUnder hg.2
  have hfm : Measurable f := by
    refine measurable_of_tendsto_metrizable (f := fun n => G'.indicator (A n)) (fun n => (hAm n).indicator hGm) (tendsto_pi_nhds.2 fun g => ?_)
    by_cases hg : g ∈ G'
    · simpa only [indicator_of_mem hg] using hfl g hg
    · simp only [hf, indicator_of_notMem hg]; exact tendsto_const_nhds
  set W : Set S := {x | κ' x G'ᶜ = 0} with hW
  have hWm : MeasurableSet W := (κ'.measurable_coe hGm.compl) (measurableSet_singleton 0)
  have c1 : ∀ᵐ g ∂P, Z g ∈ W → g ∈ G' := by
    have h1 := h.2.2.2.2 W G'ᶜ hWm hGm.compl
    have h2 : ∫⁻ g in Z ⁻¹' W, κ (Z g) G'ᶜ ∂P = 0 := by
      have h3 : ∀ᵐ g ∂P, Z g ∈ W → κ (Z g) G'ᶜ = 0 := (ae_of_ae_map hZ he).mono fun g hg h4 => hg ▸ h4
      have h4 : ∀ᵐ g ∂P.restrict (Z ⁻¹' W), κ (Z g) G'ᶜ = 0 := (ae_restrict_iff'₀ (hZ.nullMeasurableSet_preimage hWm)).2 h3
      rw [lintegral_congr_ae h4, lintegral_zero]
    rw [h2] at h1
    refine (ae_iff.2 ?_)
    refine measure_mono_null (fun g hg => ?_) h1
    simp only [mem_ofPred_eq, not_imp] at hg
    exact ⟨hg.1, hg.2⟩
  have c2 : ∀ᵐ g ∂P, Z g ∈ G → Z g ∈ W ∧ ∀ᵐ g' ∂κ' (Z g), ξ g' - f g' = ξ g' - θ (Z g) := by
    filter_upwards [fibre_eq h, N27_1Fin.fibre_ae h hG, N27_1Fin.fibre_ae h hAe, N27_1Fin.fibre_ae h hXe, N27_1Fin.fibre_ae h hξ.ae_eq_mk,
      ae_of_ae_map hZ he] with g a1 a2 a3 a4 a5 a6 hg
    have h1 : ∀ᵐ g' ∂κ' (Z g), g' ∈ G' ∧ f g' = θ (Z g) := by
      rw [a6]
      filter_upwards [a1, a2, a3, a4, a5] with g' b1 b2 b3 b4 b5
      obtain ⟨d1, d2⟩ := b2 (by rw [b1]; exact hg)
      have d2' : Tendsto (fun n => A n g') atTop (𝓝 (θ (Z g))) := by rw [← b1]; exact d2.congr b3
      have hg' : g' ∈ G' := ⟨by show Tendsto _ _ _; rw [← b5]; exact d1.congr b4, _, d2'⟩
      exact ⟨hg', tendsto_nhds_unique (hfl g' hg') d2'⟩
    exact ⟨h1.mono fun g' hg' => hg'.1, h1.mono fun g' hg' => by rw [hg'.2]⟩
  have hfb : ∀ᵐ g ∂P, Z g ∈ W → |f g| ≤ 1 := by
    filter_upwards [c1, hAe, ae_all_iff.2 fun n => (hq n).2.1] with g a1 a2 a3 hg
    exact le_of_tendsto (hfl g (a1 hg)).abs (Eventually.of_forall fun n => by rw [← a2 n]; exact a3 n)
  set r : Ω → ℝ := fun g => (Z ⁻¹' W).indicator (fun g => hξ.mk ξ g - f g) g with hr
  have hrm : AEMeasurable r P := by
    refine (hξ.measurable_mk.sub hfm).aemeasurable.indicator₀ (hZ.nullMeasurableSet_preimage hWm)
  have hrb : ∀ᵐ g ∂P, |r g| ≤ 2 := by
    filter_upwards [hfb, hξ.ae_eq_mk] with g a1 a2
    by_cases hg : Z g ∈ W
    · have e : r g = hξ.mk ξ g - f g := indicator_of_mem (show g ∈ Z ⁻¹' W from hg) _
      rw [e, ← a2]
      have h1 := abs_le.1 (hb g)
      have h2 := abs_le.1 (a1 hg)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have e : r g = 0 := indicator_of_notMem (show g ∉ Z ⁻¹' W from hg) _
      rw [e]; norm_num
  -- the mean of the difference on each event of `Z`
  have c3 : ∀ B : Set S, MeasurableSet B → ∫ g, B.indicator (fun _ => (1 : ℝ)) (Z g) * r g ∂P = 0 := by
    intro B hB
    set φ : S → ℝ := (B ∩ W).indicator fun _ => (1 : ℝ) with hφ
    have hφm : Measurable φ := measurable_const.indicator (hB.inter hWm)
    have hφb : ∀ x, |φ x| ≤ 1 := fun x => by
      by_cases hx : x ∈ B ∩ W
      · rw [hφ, indicator_of_mem hx, abs_one]
      · rw [hφ, indicator_of_notMem hx, abs_zero]; exact zero_le_one
    have h1 := diff_lim hZ hn hl hξn hbn hφm hφb
    refine tendsto_nhds_unique (Tendsto.congr (fun n => rfl) ?_) h1
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun n => (hφm.comp_aemeasurable hZ).aestronglyMeasurable.mul ((hξn n).aestronglyMeasurable.sub (hq n).1)) (integrable_const _)
      (fun n => (hq n).2.1.mono fun g hg => ?_) ?_
    · rw [norm_mul]
      have h2 : |ξn n g - ∫ x, ξn n x ∂κn n (Zn n g)| ≤ 2 := by
        have h1 := abs_le.1 (hbn n g)
        have h2 := abs_le.1 hg
        exact abs_le.2 ⟨by linarith, by linarith⟩
      calc _ ≤ (1 : ℝ) * 2 := mul_le_mul (hφb _) h2 (abs_nonneg _) zero_le_one
        _ = 2 := one_mul _
    · filter_upwards [c1, hAe, hXe] with g a1 a2 a3
      by_cases hg : Z g ∈ W
      · have h2 := a1 hg
        have e : r g = hξ.mk ξ g - f g := indicator_of_mem (show g ∈ Z ⁻¹' W from hg) _
        have e2 : φ (Z g) = B.indicator (fun _ => (1 : ℝ)) (Z g) := by
          by_cases hB' : Z g ∈ B
          · rw [hφ, indicator_of_mem (show Z g ∈ B ∩ W from ⟨hB', hg⟩), indicator_of_mem hB']
          · rw [hφ, indicator_of_notMem (fun h => hB' h.1), indicator_of_notMem hB']
        rw [e, ← e2]
        exact tendsto_const_nhds.mul ((h2.1.congr fun n => (a3 n).symm).sub ((hfl g h2).congr fun n => (a2 n).symm))
      · have e : r g = 0 := indicator_of_notMem (show g ∉ Z ⁻¹' W from hg) _
        have e2 : φ (Z g) = 0 := indicator_of_notMem (fun h => hg h.2) _
        simp only [e, e2, mul_zero, zero_mul]
        exact tendsto_const_nhds
  -- on the fibres
  have hrm2 : AEMeasurable (fun g => r g / 2) P := hrm.div_const 2
  obtain ⟨⟨ρ, hρm, hρ⟩, -, hρb, hρH⟩ := int_fibre h hrm2 (hrb.mono fun g hg => by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]; linarith)
  have hρi : Integrable ρ (P.map Z) := by
    refine Integrable.of_bound (C := 1) hρm.aestronglyMeasurable ((ae_map_iff hZ (measurableSet_le hρm.measurable.norm measurable_const)).2 ?_)
    filter_upwards [hρ, hρb] with g a1 a2
    rw [← a1]; exact a2
  have c4 : ∀ᵐ x ∂P.map Z, ρ x = 0 := by
    refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hρi fun B hB _ => ?_
    have h1 := hρH (B.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hB) ⟨1, fun x => by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, abs_one]
      · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one⟩
    have h2 : ∫ g, B.indicator (fun _ => (1 : ℝ)) (Z g) * (r g / 2) ∂P = 0 := by
      have h3 := c3 B hB
      have h4 : (fun g => B.indicator (fun _ => (1 : ℝ)) (Z g) * (r g / 2)) = fun g => B.indicator (fun _ => (1 : ℝ)) (Z g) * r g / 2 :=
        funext fun g => (mul_div_assoc _ _ _).symm
      rw [h4, integral_div, h3, zero_div]
    rw [h2] at h1
    rw [← integral_indicator hB, integral_map hZ (hρm.indicator hB).aestronglyMeasurable, h1]
    refine integral_congr_ae (hρ.mono fun g hg => ?_)
    simp only
    rw [hg]
    by_cases hx : Z g ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  filter_upwards [c2, ae_of_ae_map hZ c4, ae_of_ae_map hZ he, N27_1Fin.fibre_ae h hξ.ae_eq_mk, ae_of_ae_map hZ h.2.2.2.1, fibre_eq h, hρ]
    with g a1 a2 a3 a4 a5 a6 a7 hg
  obtain ⟨b1, b2⟩ := a1 hg
  have h5 := a5
  rw [a3] at b2
  have hξi : Integrable ξ (κ (Z g)) :=
    Integrable.of_bound (C := 1) ⟨_, hξ.measurable_mk.stronglyMeasurable, a4⟩ (ae_of_all _ hb)
  have h6 : ∫ x, r x / 2 ∂κ (Z g) = ∫ x, (ξ x - θ (Z g)) / 2 ∂κ (Z g) := by
    refine integral_congr_ae ?_
    filter_upwards [b2, a4, a6] with g' d1 d2 d3
    have e : r g' = hξ.mk ξ g' - f g' := indicator_of_mem (show g' ∈ Z ⁻¹' W by show Z g' ∈ W; rw [d3]; exact b1) _
    rw [e, ← d2, d1]
  rw [a7, a2, integral_div, integral_sub hξi (integrable_const _), integral_const, probReal_univ, one_smul] at h6
  linarith

end IGBlueprint.Lib.N49_5Fin
