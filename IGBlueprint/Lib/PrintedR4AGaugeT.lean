import IGBlueprint.Lib.PrintedR4ACanon

/-!
# A stopping time of the state path: the hull stays away from a compact set

`gaugeT K k f` is the last time up to `k` at which every point `y` of `K` is still alive with
`Im f_r y ≥ e^{-k} Im y`, for the driving function of the state path `f`. It is measurable in the
path, and a stopping time of any filtration in which the driving function is adapted.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ} {K : Set ℂ} {k : ℕ}

/-- The centred driving function of a state path. -/
def pathV (f : C(ℝ≥0, DState nL nR)) (t : ℝ≥0) : ℝ := (f t).1 - (f 0).1

theorem continuous_pathV (f : C(ℝ≥0, DState nL nR)) : Continuous (pathV f) :=
  (continuous_fst.comp f.continuous).sub continuous_const

theorem pathV_zero (f : C(ℝ≥0, DState nL nR)) : pathV f 0 = 0 := sub_self _

theorem eqOn_pathV_drvC (f : C(ℝ≥0, DState nL nR)) (r : ℝ≥0) :
    EqOn (fun t : ℝ => pathV f t.toNNReal) (drvC f r) (Icc 0 r) := by
  intro t ht
  simp only [drvC, pathV, min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)]

/-- The exit time of the path from the region where the hull is away from `K`. -/
def gaugeT (K : Set ℂ) (k : ℕ) (f : C(ℝ≥0, DState nL nR)) : ℝ≥0 :=
  exitT (pathV f) (fun _ => 0) K (winc k) k

theorem gaugeT_le (f : C(ℝ≥0, DState nL nR)) : gaugeT K k f ≤ k := exitT_le

theorem le_gaugeT_iff (hK : K ⊆ H) {f : C(ℝ≥0, DState nL nR)} {r : ℝ≥0} :
    r ≤ gaugeT K k f ↔ Good (pathV f) (fun _ => 0) K (winc k) k r :=
  le_exitT_iff (continuous_pathV f) continuous_const (pathV_zero f) (NNReal.coe_nonneg _) hK winc_pos
    winc_le_one

/-- Up to `gaugeT` the set `K` is off the hull. -/
theorem subset_of_le_gaugeT (hK : K ⊆ H) {f : C(ℝ≥0, DState nL nR)} {r : ℝ≥0}
    (hr : r ≤ gaugeT K k f) : K ⊆ H \ fwdHull (drvC f r) r := by
  have h := (le_gaugeT_iff hK).1 hr
  have hC := clear_congr_eqOn (eqOn_pathV_drvC f r) r.coe_nonneg h.2.1
  exact fun y hy => notMem_hull_of_clear hC (continuous_drvC f r) hK r.coe_nonneg winc_pos hy

/-- A compact set off the hull at `r` is away from it at every high enough level. -/
theorem eventually_le_gaugeT (hKc : IsCompact K) (hK : K ⊆ H) {f : C(ℝ≥0, DState nL nR)}
    {r : ℝ≥0} (hr : K ⊆ H \ fwdHull (drvC f r) r) : ∀ᶠ j : ℕ in atTop, r ≤ gaugeT K j f := by
  have hv := continuous_drvC f r
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  have hcont : ContinuousOn (fun y => (fwdMap (drvC f r) r y).im / y.im) K := by
    refine ContinuousOn.div ?_ Complex.continuous_im.continuousOn fun y hy =>
      (hK hy : 0 < y.im).ne'
    exact Complex.continuous_im.comp_continuousOn
      ((FwdHolo.differentiableOn_fwdMap hv hr0).continuousOn.mono hr)
  obtain ⟨c0, hc0, hc0le⟩ := hKc.exists_forall_le' (a := (0 : ℝ)) hcont
    fun y hy => div_pos (FwdHolo.mapsTo_fwdMap hv hr0 (hr hy)) (hK hy)
  have hw0 : Tendsto (fun j : ℕ => winc j) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop r,
    hw0.eventually_le_const hc0] with j h1 h2
  refine (le_gaugeT_iff hK).2 ⟨h1, ?_, fun _ _ => NNReal.coe_nonneg _⟩
  have hC : Clear (drvC f r) K (winc j) r := by
    intro y hy
    obtain ⟨-, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff hr0).1 (hr hy)
    refine ⟨⟨u, hu.1.mono (Icc_subset_Icc_right hT'.le),
      fun s hs => hu.2 s ⟨hs.1, hs.2.trans hT'.le⟩⟩, ?_⟩
    have hy0 : 0 < y.im := hK hy
    exact (mul_le_mul_of_nonneg_right h2 hy0.le).trans ((le_div_iff₀ hy0).1 (hc0le y hy))
  exact clear_congr_eqOn (eqOn_pathV_drvC f r).symm hr0 hC

/-! ### Measurability -/

/-- The filtration of the state paths. -/
def pathFilt (nL nR : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, DState nL nR)) where
  seq t := ⨆ s, ⨆ _ : s ≤ t,
    MeasurableSpace.comap (fun f : C(ℝ≥0, DState nL nR) => f s) inferInstance
  mono' _ _ hst := iSup₂_le fun s hs => le_iSup₂_of_le s (hs.trans hst) le_rfl
  le' _ := iSup₂_le fun s _ => (continuous_eval_const s).measurable.comap_le

theorem measurable_gaugeT (hK : K ⊆ H) : Measurable (gaugeT (nL := nL) (nR := nR) K k) := by
  set 𝓖 := (pathFilt nL nR).rightCont with h𝓖
  have hev : ∀ s t : ℝ≥0, s ≤ t → Measurable[𝓖 t] fun f : C(ℝ≥0, DState nL nR) => f s := by
    intro s t hst
    refine Measurable.mono (Measurable.of_comap_le
      (le_iSup₂_of_le (f := fun s (_ : s ≤ t) =>
        MeasurableSpace.comap (fun f : C(ℝ≥0, DState nL nR) => f s) inferInstance) s hst le_rfl))
      ((pathFilt nL nR).le_rightCont t) le_rfl
  have hW : ∀ t, Measurable[𝓖 t] fun f : C(ℝ≥0, DState nL nR) => pathV f t := fun t =>
    (measurable_fst.comp (hev t t le_rfl)).sub (measurable_fst.comp (hev 0 t zero_le))
  have h := isStoppingTime_exitT (𝓖 := 𝓖) (W := fun t f => pathV f t) (N := fun _ _ => 0)
    (S := K) (c := winc k) (L := (k : ℝ≥0)) hW (fun _ => measurable_const)
    (fun f => continuous_pathV f) (fun _ => continuous_const) (fun f => pathV_zero f)
    (fun _ => NNReal.coe_nonneg _) hK winc_pos winc_le_one
  have h' := h.measurable'
  exact WithTop.measurable_untopA.comp h'

end IGBlueprint.PrintedIV.R4A
