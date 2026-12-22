import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinAreaEnd
import IGBlueprint.Lib.N76_1FinRefl

/-!
# Node 76.1, step 7: the length measure of a good sample and its coordinate change

`step_line_end`: from the window property of the circle averages on the diameter, the length measure of the
reflected field and of its pull-backs exists and is carried by the boundary chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical ComplexConjugate

namespace IGBlueprint.Lib.N76_1Fin

open N76_1ZeroWidth N76_1CirclePatch N76_1FreeWindowCore N76_1FreeTransferLength

/-- A chart which is real on `J`: the setting of the second clause. -/
structure RealChart (V : Window) (F : ℂ → ℂ) (J : Set ℝ) (f : ℝ → ℝ) : Prop where
  open' : IsOpen J
  mem : ∀ t ∈ J, (t : ℂ) ∈ points V ∧ F (t : ℂ) = (f t : ℂ)
  diff : DifferentiableOn ℂ F (points V)
  inj : InjOn F (points V)

variable {V : Window} {F : ℂ → ℂ} {J : Set ℝ} {f : ℝ → ℝ}

theorem RealChart.injOn (hc : RealChart V F J f) : InjOn f J := fun x hx y hy h => by
  have h1 : F (x : ℂ) = F (y : ℂ) := by rw [(hc.mem x hx).2, (hc.mem y hy).2, h]
  exact Complex.ofReal_injective (hc.inj (hc.mem x hx).1 (hc.mem y hy).1 h1)

theorem RealChart.strict (hc : RealChart V F J f) {t : ℝ} (ht : t ∈ J) :
    ∃ e : ℝ, HasStrictDerivAt f e t ∧ e ≠ 0 ∧ |e| = ‖deriv F (t : ℂ)‖ := by
  have hV := V.isOpen.mem_nhds (hc.mem t ht).1
  have h1 : HasStrictDerivAt F (deriv F (t : ℂ)) (t : ℂ) :=
    (hc.diff.analyticAt hV).hasStrictDerivAt
  have hev : ∀ᶠ x : ℝ in 𝓝 t, (F (x : ℂ)).re = f x := by
    filter_upwards [hc.open'.mem_nhds ht] with x hx
    rw [(hc.mem x hx).2, Complex.ofReal_re]
  have hf := h1.real_of_complex.congr_of_eventuallyEq hev
  have h2 : HasDerivAt (fun x : ℝ => F (x : ℂ)) (deriv F (t : ℂ)) t := h1.hasDerivAt.comp_ofReal
  have h3 : HasDerivAt (fun x : ℝ => F (x : ℂ)) (((deriv F (t : ℂ)).re : ℝ) : ℂ) t := by
    refine hf.hasDerivAt.ofReal_comp.congr_of_eventuallyEq ?_
    filter_upwards [hc.open'.mem_nhds ht] with x hx
    exact (hc.mem x hx).2
  have h4 := h2.unique h3
  have h5 : |(deriv F (t : ℂ)).re| = ‖deriv F (t : ℂ)‖ := by
    conv_rhs => rw [h4, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨_, hf, fun h0 => ?_, h5⟩
  have := deriv_pos hc.diff hc.inj _ (hc.mem t ht).1
  rw [← h5, h0, abs_zero] at this
  exact lt_irrefl _ this

theorem RealChart.iso (hc : RealChart V F J f) :
    IsOpen (f '' J) ∧ ∃ f' T : ℝ → ℝ, Iso J (f '' J) f' T ∧ EqOn f' f J := by
  have hJ := hc.open'
  have hi := hc.injOn
  have hcf : ContinuousOn f J := fun t ht => by
    obtain ⟨e, he, -⟩ := hc.strict ht
    exact he.hasDerivAt.continuousAt.continuousWithinAt
  have himg : ∀ {N : Set ℝ} {t : ℝ}, t ∈ J → N ∈ 𝓝 t → f '' N ∈ 𝓝 (f t) := fun {N t} ht hN => by
    obtain ⟨e, he, he0, -⟩ := hc.strict ht
    rw [← he.map_nhds_eq he0]
    exact image_mem_map hN
  have hW : IsOpen (f '' J) := isOpen_iff_mem_nhds.2 fun _ ⟨t, ht, e⟩ => e ▸ himg ht (hJ.mem_nhds ht)
  set g := Function.invFunOn f J with hgdef
  have hgF : ∀ x ∈ J, g (f x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hgc : ContinuousOn g (f '' J) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ContinuousWithinAt, hgF z hz]
    intro N hN
    have h1 : f '' (N ∩ J) ∈ 𝓝 (f z) := himg hz (inter_mem hN (hJ.mem_nhds hz))
    refine Filter.mem_map.2 (mem_nhdsWithin_of_mem_nhds (mem_of_superset h1 ?_))
    rintro _ ⟨w, hw, rfl⟩
    show g (f w) ∈ N
    rw [hgF w hw.2]
    exact hw.1
  set f' := J.piecewise f (fun _ => 0) with hF'def
  set T := (f '' J).piecewise g (fun _ => 0) with hGdef
  have hFe : EqOn f' f J := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hGe : EqOn T g (f '' J) := fun x hx => piecewise_eq_of_mem _ _ _ hx
  refine ⟨hW, f', T, ⟨hcf.measurable_piecewise continuousOn_const hJ.measurableSet,
    hgc.measurable_piecewise continuousOn_const hW.measurableSet,
    hcf.congr hFe, hgc.congr hGe, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_,
    fun y hy => ?_⟩, hFe⟩
  · rw [hFe hx]
    exact mem_image_of_mem f hx
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [hGe (mem_image_of_mem f hz), hgF z hz]
    exact hz
  · rw [hFe hx, hGe (mem_image_of_mem f hx), hgF x hx]
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [hGe (mem_image_of_mem f hz), hgF z hz, hFe hz]

theorem quantumQ_half {γ : ℝ} (hγ : 0 < γ) : γ / 2 * quantumQ γ = 1 + γ ^ 2 / 4 := by
  unfold quantumQ
  field_simp
  ring

/-- The comparison of the circle readings with the process on the diameter. -/
theorem line_compare {h : Fld dWin} (hh : ChartGood h) (hc : RealChart V F J f)
    (hm : MapsTo F (points V) (points dWin)) (hfI : f '' J ⊆ unitI) (Q : ℝ)
    (hb : ContinuousOn (fun z => Q * Real.log ‖deriv F z‖) (points V)) {K : Set ℝ} (hKJ : K ⊆ J)
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ K,
      |quantumCircle (pullAdd V F (fun z => Q * Real.log ‖deriv F z‖) (reflectedDisk h)) (t : ℂ) ε -
        (lineProc h (f t) (ε * ‖deriv F (t : ℂ)‖) + Q * Real.log ‖deriv F (t : ℂ)‖)| ≤ δ := by
  have hraw := raw_refl hh hc.diff hc.inj hm hb
  have hK' : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
  have hKV : Complex.ofReal '' K ⊆ points V :=
    image_subset_iff.2 fun t ht => (hc.mem t (hKJ ht)).1
  have hKV' : Complex.ofReal '' K ⊆ points (Vs V) := image_subset_iff.2 fun t ht => by
    show conj (t : ℂ) ∈ points V
    rw [Complex.conj_ofReal]
    exact (hc.mem t (hKJ ht)).1
  have hu : ContinuousOn (fun t : ℝ => ‖deriv F (t : ℂ)‖) K :=
    ((hc.diff.deriv V.isOpen).continuousOn.norm).comp Complex.continuous_ofReal.continuousOn
      fun t ht => (hc.mem t (hKJ ht)).1
  have hcf : ContinuousOn f K := fun t ht => by
    obtain ⟨e, he, -⟩ := hc.strict (hKJ ht)
    exact he.hasDerivAt.continuousAt.continuousWithinAt
  filter_upwards [eventually_small (unif_read hh hc.diff hc.inj hm hK' hKV (by positivity : 0 < δ / 4)),
    eventually_small (unif_read hh (Fs_diff hc.diff) (Fs_inj hc.inj) (Fs_maps hm) hK' hKV'
      (by positivity : 0 < δ / 4)),
    eventually_small (avg_small hb hK' hKV (half_pos hδ)),
    eventually_small (small_mul hK hu (ρ := fun t => coarseRad unitI (f t))
      ((continuous_coarseRad _).comp_continuousOn hcf)
      fun t ht => coarseRad_pos isOpen_unitI compl_nonempty_unitI (hfI (mem_image_of_mem f (hKJ ht)))),
    (patch_cont (hraw.patch Subset.rfl) hKV hK').2, self_mem_nhdsWithin] with ε e1 e2 e3 e4 e5 e6 t ht
  have ht' : (t : ℂ) ∈ Complex.ofReal '' K := mem_image_of_mem _ ht
  have h1 := e1 _ ht'
  have h2 := e2 _ ht'
  have h3 := e3 _ ht'
  have hFt := (hc.mem t (hKJ ht)).2
  have hFs : Fs F (t : ℂ) = (f t : ℂ) := by
    show conj (F (conj (t : ℂ))) = _
    rw [Complex.conj_ofReal, hFt, Complex.conj_ofReal]
  rw [hFs, Fs_deriv, Complex.conj_ofReal] at h2
  rw [hFt] at h1
  rw [hraw.quantum (z := (t : ℂ)) ⟨e6, e5 _ ht'⟩]
  simp only [Complex.conj_ofReal]
  unfold lineProc
  rw [min_eq_left (e4 t ht)]
  set q := quantumCircle h (f t : ℂ) (ε * ‖deriv F (t : ℂ)‖)
  set A := rawRead h (curve F (t : ℂ) ε)
  set B := rawRead h (curve (Fs F) (t : ℂ) ε)
  have hs0 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have h4 : (A + B) / √2 - √2 * q = ((A - q) + (B - q)) / √2 := by
    field_simp
    linear_combination (-q) * (by simp : √2 ^ 2 = (2 : ℝ))
  have h5 : |(A + B) / √2 - √2 * q| ≤ δ / 2 := by
    rw [h4, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    have := abs_add_le (A - q) (B - q)
    nlinarith
  rw [abs_le] at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- The length measure of a pull-back of the reflected field. -/
theorem line_transport {h : Fld dWin} (hh : ChartGood h) (hc : RealChart V F J f)
    (hm : MapsTo F (points V) (points dWin)) (hfI : f '' J ⊆ unitI) {γ : ℝ} (hγ : 0 < γ)
    {c c' : ℕ → ℝ} (hc1 : Tendsto c atTop (𝓝 1)) (hc1' : Tendsto c' atTop (𝓝 1)) {μ : Measure ℝ}
    (hW : HasWindowProperty volume (f '' J) (γ / 2) (γ ^ 2 / 4) c c' (lineProc h) μ) :
    let g := pullAdd V F (fun z => quantumQ γ * Real.log ‖deriv F z‖) (reflectedDisk h)
    let ν := lengthLimit γ J g
    CirclePatch g (Complex.ofReal '' J) ∧ LengthLimit γ J g ν ∧ diffuseSupport J ν ∧ ν.map f = μ := by
  intro g ν
  have hb : ContinuousOn (fun z => quantumQ γ * Real.log ‖deriv F z‖) (points V) := by
    simpa using corr_cont hc.diff hc.inj (v := fun _ => 0) continuousOn_const (quantumQ γ)
  have hraw := raw_refl hh hc.diff hc.inj hm hb
  have hpatch : CirclePatch g (points V) := hraw.patch Subset.rfl
  have hJV : Complex.ofReal '' J ⊆ points V := image_subset_iff.2 fun t ht => (hc.mem t ht).1
  have hKV : ∀ K ⊆ J, Complex.ofReal '' K ⊆ points V := fun K hK => (image_mono hK).trans hJV
  obtain ⟨hDo, f', T, hI, hfe⟩ := hc.iso
  have hu : ContinuousOn (fun t : ℝ => ‖deriv F (t : ℂ)‖) J :=
    ((hc.diff.deriv V.isOpen).continuousOn.norm).comp Complex.continuous_ofReal.continuousOn
      fun t ht => (hc.mem t ht).1
  choose! e he using fun t ht => hc.strict (t := t) ht
  have key := transport (vol := volume) hc.open' hDo hI (quantumQ_half hγ) hu
    (fun t ht => deriv_pos hc.diff hc.inj _ (hc.mem t ht).1)
    (fun φ => by
      rw [integral_image_eq_integral_abs_deriv_smul hc.open'.measurableSet
        (fun t ht => (he t ht).1.hasDerivAt.hasDerivWithinAt) hc.injOn]
      refine setIntegral_congr_fun hc.open'.measurableSet fun t ht => ?_
      simp only [hfe ht, smul_eq_mul, Real.rpow_one, (he t ht).2.2])
    hW hc1 hc1' (R := fun ε t => quantumCircle g (t : ℂ) ε)
    (fun ε => (measurable_circle g ε).comp Complex.measurable_ofReal)
    (fun K hKJ hK => by
      filter_upwards [(patch_cont hpatch (hKV K hKJ) (hK.image Complex.continuous_ofReal)).1] with ε hε
      exact hε.comp Complex.continuous_ofReal.continuousOn (mapsTo_image _ _))
    (fun K hKJ hK δ hδ => by
      filter_upwards [line_compare hh hc hm hfI (quantumQ γ) hb hKJ hK hδ] with ε hε t ht
      rw [hfe (hKJ ht)]
      exact hε t ht)
    (A := fun ε => {t ∈ J | closedBall (t : ℂ) ε ⊆ points V})
    (fun K hKJ hK => by
      filter_upwards [(patch_cont hpatch (hKV K hKJ) (hK.image Complex.continuous_ofReal)).2]
        with ε hε t ht
      exact ⟨hKJ ht, hε _ (mem_image_of_mem _ ht)⟩)
    (m := localLength γ J g) (fun ε => by
      unfold localLength
      congr 1
      funext t
      rw [show γ * quantumCircle g (t : ℂ) ε / 2 = γ / 2 * quantumCircle g (t : ℂ) ε by ring])
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨hraw.patch hJV, k1, k2, ?_⟩
  rw [← k3]
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 k1.1] with t ht
  exact (hfe (not_not.1 ht)).symm

/-- **Step 7.** -/
theorem step_line_end : StepLineEnd := by
  intro γ hγ c c' hc hc' h hh μ hW
  have hId : RealChart dWin id (Ioo (-1 : ℝ) 1) id :=
    ⟨isOpen_Ioo, fun t ht => ⟨by
      rw [mem_dWin, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht, rfl⟩,
      differentiableOn_id, injOn_id _⟩
  have hid := line_transport hh hId (mapsTo_id _) (by rw [image_id]; exact Subset.rfl) hγ.1 hc hc'
    (μ := μ) (by rw [image_id]; exact hW)
  rw [pullAdd_id (fun z => by simp)] at hid
  obtain ⟨a1, a2, a3, a4⟩ := hid
  rw [Measure.map_id] at a4
  refine ⟨a1, a2, a3, fun J f F W hJ hmem hF hi hfJ => ?_⟩
  have hopen : IsOpen (points W ∩ F ⁻¹' points dWin) :=
    hF.continuousOn.isOpen_inter_preimage W.isOpen dWin.isOpen
  have hV : points (win (points W ∩ F ⁻¹' points dWin)) = points W ∩ F ⁻¹' points dWin :=
    hopen.interior_eq
  have hC : RealChart (win (points W ∩ F ⁻¹' points dWin)) F J f :=
    ⟨hJ, fun t ht => ⟨by
      rw [hV]
      refine ⟨(hmem t ht).1, ?_⟩
      rw [mem_preimage, (hmem t ht).2, mem_dWin, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hfJ (mem_image_of_mem f ht), (hmem t ht).2⟩,
      hF.mono (by rw [hV]; exact inter_subset_left), hi.mono (by rw [hV]; exact inter_subset_left)⟩
  refine line_transport hh hC (fun z hz => ?_) hfJ hγ.1 hc hc' ?_
  · rw [hV] at hz
    exact hz.2
  · rw [a4]
    exact hasWindow_restrict isOpen_unitI hC.iso.1 hfJ hW

end IGBlueprint.Lib.N76_1Fin
