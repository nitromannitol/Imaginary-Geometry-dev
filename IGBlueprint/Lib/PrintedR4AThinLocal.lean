import IGBlueprint.Lib.PrintedR4AThinTrace
import InteractingSLE.Spec.Supplement.GB11RelParam

/-!
# The area estimate away from the past hull, with no condition on the weights

For an `SLE_κ(ρ)` evolution with `κ ≤ 4`: almost surely, for every rational time `q` and every later
time up to which all force gaps stay positive, the area of the part of a compact set `V` within
`5·2⁻ⁿ` of the hull is `o (1/n)`, provided `V` misses the hull at time `q`. Before the next collision
the driver is that of ordinary `SLE_κ` up to an absolutely continuous change, so nothing is asked of
the partial sums of the weights.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Real Metric
open scoped NNReal ENNReal
open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Dimension

namespace IGBlueprint.PrintedIV.R4A

/-- The area estimate from box counting of the part of the set near `V`. -/
theorem tendsto_volume_near_of_boxThin {d : ℝ} (hd : d < 2) {A V : Set ℂ} (hV : IsCompact V)
    {δ : ℝ} (hδ : 0 < δ) (hthin : BoxThin d (A ∩ cthickening δ V)) :
    Tendsto (fun n : ℕ => (n + 1) * volume.real (V ∩ cthickening (5 * (2 ^ n)⁻¹) A))
      atTop (𝓝 0) := by
  have hlim := hthin.tendsto_volume hd (m := 6) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) measureReal_nonneg) ?_ hlim
  filter_upwards [(tendsto_mul_two_pow_inv 6).eventually_le_const hδ] with n hn
  have ha : (0 : ℝ) < (2 ^ n)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) (by positivity)
  swap
  · refine ((Bornology.IsBounded.cthickening ?_).measure_lt_top).ne
    exact hV.cthickening.isBounded.subset inter_subset_right
  rintro x ⟨hxV, hx⟩
  have h1 : x ∈ thickening (6 * (2 ^ n)⁻¹) A :=
    cthickening_subset_thickening' (by positivity) (by linarith) A hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 h1
  refine mem_cthickening_of_dist_le x y _ _ ⟨hy, ?_⟩ hxy.le
  exact mem_cthickening_of_dist_le y x δ V hxV (by rw [dist_comm]; linarith)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The area estimate away from the past hull**, up to the next collision. -/
theorem ae_tendsto_volume_near_fwdHull_off [IsProbabilityMeasure P] {κ : ℝ} (hκ : 0 < κ)
    (hκ4 : κ ≤ 4) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ (q : ℚ) (k : ℕ) (t : ℝ≥0), t ≤ (k : ℝ≥0) →
      ((((q : ℝ).toNNReal + t : ℝ≥0)) : ℝ≥0∞) < ζ ω →
      (∀ s : ℝ≥0, (q : ℝ).toNNReal ≤ s → s ≤ (q : ℝ).toNNReal + t →
        GapsGE (1 / ((k : ℝ) + 1)) (W s ω) (fun i => VL i s ω) (fun i => VR i s ω)) →
      ∀ V : Set ℂ, IsCompact V → V ⊆ H →
        Disjoint V (fwdHull (fun s : ℝ => W s.toNNReal ω) ((q : ℝ).toNNReal : ℝ)) →
        Tendsto (fun n : ℕ => (n + 1) * volume.real
          (V ∩ cthickening (5 * (2 ^ n)⁻¹)
            (fwdHull (fun s : ℝ => W s.toNNReal ω) (((q : ℝ).toNNReal + t : ℝ≥0) : ℝ))))
          atTop (𝓝 0) := by
  have hκ8 : κ < 8 := by linarith
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hloc := fun p : ℚ × ℕ =>
    exists_brownian_localization hκ hE ((p.1 : ℝ).toNNReal) (p.2 : ℝ≥0) (hδ p.2)
  choose X hXm μ hμprob hμBM hac hXeq using hloc
  have hgood : ∀ p : ℚ × ℕ, ∀ᵐ ω ∂P,
      ContinuousOn (trace (drive κ canonBM (X p ω))) (Ici 0) ∧
      HasInteriorDimBound (interiorDimBound κ) (drive κ canonBM (X p ω)) := fun p => by
    have := hμprob p
    filter_upwards [ae_trace_good_of_absolutelyContinuous hκ hκ8 (hXm p).aemeasurable (hμBM p)
      (hac p)] with ω h using h.2
  have hchain : ∀ p : ℚ × ℕ, ∀ᵐ ω ∂P, Continuous (drive κ canonBM (X p ω)) ∧
      drive κ canonBM (X p ω) 0 = 0 ∧ WangWu.TraceGlue.IsSimpleRadialChain (drive κ canonBM (X p ω)) :=
    fun p => by
      have := hμprob p
      exact ae_of_ae_map (hXm p).aemeasurable
        ((hac p).ae_le (Zhan.ae_isSimpleRadialChain_drive (hμBM p) hκ hκ4))
  filter_upwards [ae_all_iff.2 hgood, ae_all_iff.2 hchain, ae_all_iff.2 hXeq, hE.2.2.2.2]
    with ω hg hc hx hp q k t htk htζ hgap V hV hVH hdis
  set a : ℝ≥0 := (q : ℝ).toNNReal with ha
  have hw : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := hp.2.2.2.1
  have hw0 : W 0 ω = 0 := hp.1
  obtain ⟨t₃, ht₂t₃, ht₃ζ⟩ := exists_real_btwn_of_lt htζ
  have ht₃ : 0 ≤ t₃ := (NNReal.coe_nonneg _).trans ht₂t₃.le
  set W' := frozenDrive (fun t => W t ω) t₃ with hW'def
  have hW' : Continuous W' := continuous_frozenDrive_of_lt hw ht₃ζ
  have hW'0 : W' 0 = 0 := by rw [hW'def, frozenDrive_zero ht₃]; exact hw0
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hEqW : ∀ r ∈ Icc (0 : ℝ) t₃, (fun s : ℝ => W s.toNNReal ω) r = W' r := fun r hr => by
    rw [hW'def, frozenDrive_eq hr]
  have hat : (a : ℝ) + t < t₃ := by rw [← NNReal.coe_add]; exact ht₂t₃
  have hKa : fwdHull (fun s : ℝ => W s.toNNReal ω) (a : ℝ) = fwdHull W' a :=
    Theorem14.GW4Reg.fwdHull_eq_of_eqOn_of_lt ha0 (lt_of_le_of_lt (le_add_of_nonneg_right ht0) hat) hEqW
  have hKat : fwdHull (fun s : ℝ => W s.toNNReal ω) ((a + t : ℝ≥0) : ℝ)
      = fwdHull W' ((a : ℝ) + t) := by
    rw [NNReal.coe_add]
    exact Theorem14.GW4Reg.fwdHull_eq_of_eqOn_of_lt (add_nonneg ha0 ht0) hat hEqW
  rw [hKat]
  rw [hKa] at hdis
  set D := drive κ canonBM (X (q, k) ω) with hD
  obtain ⟨hDc, -, hDs⟩ := hc (q, k)
  have hEqD : ∀ r ∈ Icc (0 : ℝ) t, shiftDrive W' a r = D r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hid : W (a + r.toNNReal) ω - W a ω = Real.sqrt κ * (X (q, k) ω).1 r.toNNReal := by
      refine hx (q, k) r.toNNReal (hrt.trans htk) (lt_of_le_of_lt ?_ htζ) fun s h1 h2 =>
        hgap s h1 (h2.trans (add_le_add_right hrt a))
      exact_mod_cast add_le_add_right hrt a
    have h1 : (a : ℝ) + r ∈ Icc (0 : ℝ) t₃ := ⟨add_nonneg ha0 hr0, by linarith [hr.2]⟩
    have h2 : (a : ℝ) ∈ Icc (0 : ℝ) t₃ := ⟨ha0, by linarith⟩
    have e : ((a : ℝ) + r).toNNReal = a + r.toNNReal := by
      rw [Real.toNNReal_add ha0 hr0, Real.toNNReal_coe]
    show W' (a + r) - W' a = Real.sqrt κ * canonBM r.toNNReal (X (q, k) ω)
    rw [← hEqW _ h1, ← hEqW _ h2]
    simp only [e, Real.toNNReal_coe]
    rw [hid]
    rfl
  have hKsh : fwdHull (shiftDrive W' a) t = trace D '' Ioc 0 (t : ℝ) := by
    rw [QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn (continuous_shiftDrive hW' a) hDc ht0 hEqD]
    exact (hDs t).2.2.2 t ⟨ht0, le_rfl⟩
  -- box counting on compact sets which miss the past hull
  have key : ∀ S : Set ℂ, IsCompact S → S ⊆ H \ fwdHull W' a →
      BoxThin (interiorDimBound κ) (fwdHull W' ((a : ℝ) + t) ∩ S) := by
    intro S hS hSsub
    set g := fwdMap W' a with hg'
    have hgc : ContinuousOn g S :=
      (FwdHolo.differentiableOn_fwdMap hW' ha0).continuousOn.mono hSsub
    have hgS : g '' S ⊆ H := by
      rintro _ ⟨z, hz, rfl⟩
      exact FwdHolo.mapsTo_fwdMap hW' ha0 (hSsub hz)
    set K := trace D '' Icc 0 (t : ℝ) ∩ g '' S with hK
    have hKc : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn
        ((hg (q, k)).1.mono Icc_subset_Ici_self)).inter (hS.image_of_continuousOn hgc)
    have hKH : K ⊆ H := inter_subset_right.trans hgS
    have hthin : BoxThin (interiorDimBound κ) K := by
      refine (boxThin_of_hasInteriorDimBound (hg (q, k)).2 hKc hKH).mono fun x hx' => ⟨?_, hx'⟩
      exact image_mono Icc_subset_Ici_self hx'.1
    refine (hthin.image hKc QuantumZipper.isOpen_H (differentiableOn_fwdMapInv hW' hW'0 ha0)
      hKH).mono ?_
    rintro z ⟨hz, hzS⟩
    have hzD := hSsub hzS
    have hmem : z ∈ fwdHull W' ((a : ℝ) + t) \ fwdHull W' a := ⟨hz, hzD.2⟩
    rw [fwdHull_add_diff hW' ha0 ht0] at hmem
    have h2 : g z ∈ fwdHull (shiftDrive W' a) t := hmem.2
    rw [hKsh] at h2
    exact ⟨g z, ⟨image_mono Ioc_subset_Icc_self h2, mem_image_of_mem _ hzS⟩,
      fwdMapInv_fwdMap hW' hW'0 ha0 hzD⟩
  have hVsub : V ⊆ H \ fwdHull W' a := fun z hz => ⟨hVH hz, disjoint_left.1 hdis hz⟩
  obtain ⟨δ, hδ0, hδsub⟩ :=
    hV.exists_cthickening_subset_open (FwdHolo.isOpen_compl_fwdHull hW' ha0) hVsub
  exact tendsto_volume_near_of_boxThin (Dimension.interiorDimBound_lt_two hκ8) hV hδ0
    (key _ hV.cthickening hδsub)

end IGBlueprint.PrintedIV.R4A
