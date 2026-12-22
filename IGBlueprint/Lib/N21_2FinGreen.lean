import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N21_3Punct
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N21_1DiskSewResidual
import IGBlueprint.Lib.ArcNonconstancy

/-! # Node 21.2: the Green covariance outside the plane trace, in the disk chart

`green_step`: for a test `φ` in the exterior at the time `s`, pushed to the disk test `ψ`, the
covariance of `φ` on the complement of the trace at `s + t` is the covariance of `ψ` on the residual
disk of the inward path at `t`. The test may meet the trace. -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 RadSew QuantumZipper QuantumZipper.K3 InteractingSLE.LocalSets

/-- Measures that do not charge the other open pieces see only one open-and-closed piece. -/
theorem dualNormSq_piece {V C : Set ℂ} (hV : IsOpen V) (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) {μ : Measure ℂ} (hμ : μ (V \ C) = 0) :
    dualNormSq V (zeroSpace V) μ = dualNormSq C (zeroSpace C) μ := by
  have hr : ∀ {A : Set ℂ}, A ⊆ V → ∀ f ∈ zeroSpace A, ∫ x, f x ∂(μ.restrict V) = ∫ x, f x ∂μ :=
    fun hA f hf => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hA (hf.2.2 h))
  have he : ∀ {A : Set ℂ}, A ⊆ V → dualNormSq A (zeroSpace A) μ =
      dualNormSq A (zeroSpace A) (μ.restrict V) := fun hA =>
    iSup_congr fun f => iSup_congr fun hf => by rw [hr hA f hf.1]
  rw [he subset_rfl, he hCV]
  refine dualNormSq_eq_of_isClopen hC hCV hVC ?_
  rw [Measure.restrict_apply hC.measurableSet.compl]
  exact measure_mono_null (t := V \ C) (fun x hx => ⟨hx.2, hx.1⟩) hμ

/-- A point has zero capacity, for every measure that does not charge a neighbourhood of it. -/
theorem dualNormSq_puncture {V : Set ℂ} (hV : IsOpen V) (z₀ : ℂ) {μ : Measure ℂ} {ε : ℝ}
    (hε : 0 < ε) (hμ : μ (ball z₀ ε) = 0) :
    dualNormSq (V \ {z₀}) (zeroSpace (V \ {z₀})) μ = dualNormSq V (zeroSpace V) μ := by
  have hV' : IsOpen (V \ {z₀}) := hV.sdiff isClosed_singleton
  refine le_antisymm (dualNormSq_zeroSpace_mono hV' sdiff_subset) (iSup₂_le fun f hf => ?_)
  set S := dualNormSq (V \ {z₀}) (zeroSpace (V \ {z₀})) μ with hS
  set c := ∫ z, f z ∂μ with hc
  by_cases hc0 : c = 0
  · rw [hc0]; simp
  have hae : ∀ᵐ z ∂μ, z ∉ ball z₀ ε := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hμ
  set R := ε / 2 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨B, hB⟩ := hf.1.2.1.exists_bound_of_continuous (hf.1.1.continuous)
  have hB' : ∀ x, |f x| ≤ B := fun x => by simpa [Real.norm_eq_abs] using hB x
  have hEV : dirichletEnergyOn V f = energyC f := energy_eq_of_tsupport_subset hf.1.2.2
  have hEf : 0 < energyC f := hEV ▸ hf.2
  rw [hEV]
  set r : ℕ → ℝ := fun n => R * Real.exp (-((n : ℝ) + 1)) / 2 with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have h2r : ∀ n, 2 * r n < R := fun n => by
    have : Real.exp (-((n : ℝ) + 1)) < 1 :=
      (Real.exp_lt_exp.2 (show -((n : ℝ) + 1) < 0 by linarith)).trans_eq Real.exp_zero
    simp only [hr]; nlinarith
  have hlog : ∀ n, Real.log (R / (2 * r n)) = (n : ℝ) + 1 := fun n => by
    have : R / (2 * r n) = Real.exp ((n : ℝ) + 1) := by
      simp only [hr]
      rw [show 2 * (R * Real.exp (-((n : ℝ) + 1)) / 2) = R * Real.exp (-((n : ℝ) + 1)) by ring,
        Real.exp_neg]
      field_simp
    rw [this, Real.log_exp]
  set g : ℕ → ℂ → ℝ := fun n x => logCutoff z₀ (r n) R x * f x with hg
  have hgμ : ∀ n, ∫ z, g n z ∂μ = c := fun n => by
    refine integral_congr_ae (hae.mono fun z hz => ?_)
    have hd : R ≤ ‖z - z₀‖ := by
      by_contra h
      push Not at h
      exact hz (by rw [mem_ball, dist_eq_norm]; linarith)
    simp only [hg, bubbleCutoff_logCutoff_eq_one z₀ (hr0 n) (h2r n) hd, one_mul]
  have hgmem : ∀ n, g n ∈ zeroSpace (V \ {z₀}) := fun n => by
    refine ⟨(contDiff_logCutoff z₀ (hr0 n) (h2r n)).mul hf.1.1, hf.1.2.1.mul_left, ?_⟩
    intro z hz
    refine ⟨hf.1.2.2 (tsupport_mul_subset_right hz), ?_⟩
    rintro rfl
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    filter_upwards [ball_mem_nhds z (by have := hr0 n; positivity : 0 < 2 * r n)] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    simp only [hg, bubbleCutoff_logCutoff_eq_zero z (hr0 n) (h2r n) hy.le, zero_mul, Pi.zero_apply]
  have hEg : ∀ n, dirichletEnergyOn (V \ {z₀}) (g n) = energyC (g n) := fun n =>
    energy_eq_of_tsupport_subset (hgmem n).2.2
  have hgpos : ∀ n, 0 < energyC (g n) := fun n => by
    by_contra h
    have hE0 : energyC (g n) = 0 := le_antisymm (not_lt.1 h) (by unfold energyC; positivity)
    have hz := zeroSpace_eq_zero_of_energy_zero hV' (hgmem n).1 (hgmem n).2.1 (hgmem n).2.2
      ((hEg n).trans hE0)
    refine hc0 ?_
    rw [← hgμ n]
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_cases hzV : z ∈ V \ {z₀}
    · exact hz z hzV
    · exact image_eq_zero_of_notMem_tsupport (fun h => hzV ((hgmem n).2.2 h))
  have hδbound : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f)) ≤ S := by
    intro δ hδ
    have hterm : ∀ n : ℕ, ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f +
        (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1)))) ≤ S := fun n : ℕ => by
      refine le_trans ?_ (le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace (V \ {z₀}) |
        0 < dirichletEnergyOn (V \ {z₀}) g}) => ENNReal.ofReal ((∫ z, g z ∂μ) ^ 2 /
          dirichletEnergyOn (V \ {z₀}) g)) (g n) ⟨hgmem n, (hEg n).symm ▸ hgpos n⟩)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgμ n, hEg n]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (hgpos n) ?_
      have := energyC_mul_logCutoff_le hf.1.1 hf.1.2.1 hB' z₀ (hr0 n) (h2r n) hδ
      rwa [hlog n] at this
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f +
        (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1))))) atTop
        (𝓝 (ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have h1 : Tendsto (fun n : ℕ => B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 := (tendsto_const_nhds (x := (1 + δ) * energyC f)).add (h1.const_mul (1 + δ⁻¹))
      rw [mul_zero, add_zero] at h2
      exact tendsto_const_nhds.div h2 (by positivity)
    exact le_of_tendsto' hlim hterm
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (c ^ 2 / energyC f))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h : Tendsto (fun δ : ℝ => (1 + δ) * energyC f) (𝓝[>] 0) (𝓝 ((1 + 0) * energyC f)) :=
      ((continuous_const.add continuous_id).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [add_zero, one_mul] at h
    exact tendsto_const_nhds.div h hEf.ne'
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hδbound δ hδ)

theorem testMeas_null {φ : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A) (h : ∀ z ∈ A, φ z = 0) :
    testMeasPos φ A = 0 ∧ testMeasNeg φ A = 0 := by
  constructor
  · show (volume.withDensity _) A = 0
    rw [withDensity_apply _ hA, setLIntegral_congr_fun hA (g := fun _ => 0) fun z hz => by simp [h z hz]]
    simp
  · show (volume.withDensity _) A = 0
    rw [withDensity_apply _ hA, setLIntegral_congr_fun hA (g := fun _ => 0) fun z hz => by simp [h z hz]]
    simp

theorem greenCov_congr_of {V V' : Set ℂ} {A : Set ℂ} (hA : MeasurableSet A) {φ ψ : ℂ → ℝ}
    (hφ : ∀ z ∈ A, φ z = 0) (hψ : ∀ z ∈ A, ψ z = 0)
    (h : ∀ μ : Measure ℂ, μ A = 0 → dualNormSq V (zeroSpace V) μ = dualNormSq V' (zeroSpace V') μ) :
    greenCov V φ ψ = greenCov V' φ ψ := by
  have h2 : ∀ μ ν : Measure ℂ, μ A = 0 → ν A = 0 →
      dualCov V (zeroSpace V) μ ν = dualCov V' (zeroSpace V') μ ν := fun μ ν hμ hν => by
    unfold dualCov
    rw [h μ hμ, h ν hν, h (μ + ν) (by rw [Measure.add_apply, hμ, hν, add_zero])]
  unfold greenCov zeroGFFTestCov
  rw [h2 _ _ (testMeas_null hA hφ).1 (testMeas_null hA hψ).1,
    h2 _ _ (testMeas_null hA hφ).1 (testMeas_null hA hψ).2,
    h2 _ _ (testMeas_null hA hφ).2 (testMeas_null hA hψ).1,
    h2 _ _ (testMeas_null hA hφ).2 (testMeas_null hA hψ).2]

variable {e : PlaneRay}

theorem inward_valid (he : e.generated) (s : ℝ) : (e.inward s).valid := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun t _ => (((he (s + t)).2.2.2 s
    (by linarith [t.coe_nonneg])).2.2.2 t le_rfl).1⟩
  have h : Continuous (e.inward s).tip := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 := ((he (s + t + 1)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.1
    refine h1.continuousAt ?_
    have h2 : Continuous fun u : ℝ≥0 => s + (u : ℝ) := continuous_const.add NNReal.continuous_coe
    exact mem_of_superset ((isOpen_Iio.preimage h2).mem_nhds
      (show s + (t : ℝ) < s + t + 1 by linarith)) fun u hu => le_of_lt (show s + (u : ℝ) < s + t + 1 from hu)
  exact h.comp continuous_subtype_val

theorem trace_closed (he : e.generated) (t : ℝ) : IsClosed (e.trace t) :=
  isClosed_trace e t (he t).1 (he t).2.2.1

/-- A point of the punctured disk lies on the trace of the inward path exactly when its chart value
lies on the plane trace. -/
theorem mem_trace_iff (he : e.generated) (s : ℝ) (t : ℝ≥0) {w : ℂ}
    (hw : w ∈ (puncDisc : Set ℂ)) :
    chart (e.inv s) w ∈ e.trace (s + t) ↔ w ∈ (e.inward s).trace t := by
  have hf := rd he s
  have hdom : ∀ v ∈ D, e.inv s (pt v) ∈ unboundedComp (e.trace s) := fun v hv =>
    hf.1.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
  have hpt : pt (chart (e.inv s) w) = e.inv s (pt w) := by
    have hne : e.inv s (pt w) ≠ pole := fun h => hw.2 (by
      have := hf.1.1.2.2.1.injOn ⟨w, hw.1, rfl⟩ ⟨0, Metric.mem_ball_self one_pos, rfl⟩
        (h.trans hf.2.1.symm)
      exact OnePoint.coe_injective this)
    show pt (value (e.inv s (pt w))) = _
    induction' h : e.inv s (pt w) using OnePoint.rec with z
    · exact absurd h hne
    · rfl
  have hstep : ∀ u ≤ t, e.inv s (pt ((e.inward s).tip u)) = pt (e.η (s + u)) := fun u hu =>
    (((he (s + t)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.2 u
      (by have : (u : ℝ) ≤ t := NNReal.coe_le_coe.2 hu; linarith)).2.1
  have htip : ∀ u ≤ t, (e.inward s).tip u ∈ closure D := fun u hu =>
    tip_mem_closure (cont_inward he s) ((inward_valid he s).2 u ENNReal.coe_lt_top)
  constructor
  · intro h
    have hns : chart (e.inv s) w ∉ e.trace s := fun h' => by
      have h1 := hdom w hw.1
      rw [← hpt] at h1
      exact connectedComponentIn_subset _ _ h1 ⟨_, h', rfl⟩
    rcases h with h | ⟨v, hv, hve⟩
    · exact absurd (h ▸ zero_mem_trace e s) hns
    · have hsv : s < v := by
        by_contra hle
        exact hns (Or.inr ⟨v, not_lt.1 hle, hve⟩)
      set u : ℝ≥0 := (v - s).toNNReal with hu
      have hu' : (u : ℝ) = v - s := Real.coe_toNNReal _ (by linarith)
      have hut : u ≤ t := by
        rw [← NNReal.coe_le_coe, hu']
        have : v ≤ s + t := hv
        linarith
      refine ⟨u, ⟨zero_le, hut⟩, ?_⟩
      have h1 := hstep u hut
      rw [hu', show s + (v - s) = v by ring, hve, hpt] at h1
      by_cases hD : (e.inward s).tip u ∈ D
      · exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn ⟨_, hD, rfl⟩ ⟨w, hw.1, rfl⟩ h1)
      · exfalso
        have hc : pt ((e.inward s).tip u) ∈ unitCircle := by
          refine ⟨_, ?_, rfl⟩
          have h3 := htip u hut
          rw [show closure D = closedBall 0 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h3
          have h4 : ¬ ‖(e.inward s).tip u‖ < 1 := fun h => hD (mem_ball_zero_iff.2 h)
          exact mem_sphere_zero_iff_norm.2 (le_antisymm h3 (not_lt.1 h4))
        have h2 := ArcNonconstancy.mapsTo_frontier hf.1 hc
        rw [show e.inv s (pt ((e.inward s).tip u)) = e.inv s (pt w) from h1] at h2
        have h3 := h2.2
        rw [hf.1.1.2.1.1.interior_eq] at h3
        exact h3 (hdom w hw.1)
  · rintro ⟨u, hu, rfl⟩
    refine Or.inr ⟨s + u, by have : (u : ℝ) ≤ t := NNReal.coe_le_coe.2 hu.2; show s + (u : ℝ) ≤ _; linarith, ?_⟩
    have h1 := hstep u hu.2
    rw [← hpt] at h1
    exact (OnePoint.coe_injective h1).symm

theorem isPush_confPushTest {U V : Window} {f : ℂ → ℂ}
    (hf : SupercriticalConformalCovariance.IsConformalBijection f U V) (φ : Test U) :
    IsPush f U φ (SupercriticalConformalCovariance.confPushTest hf φ) := by
  have hinv : ∀ z ∈ points U, Function.invFunOn f (points U) (f z) = z :=
    fun z hz => hf.2.injOn.leftInvOn_invFunOn hz
  have himg : f '' points U = (V : Set ℂ) := hf.2.image_eq
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · rw [himg] at hy
    show (V : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points U)) y‖ ^ 2 *
      φ (Function.invFunOn f (points U) y)) y = 0
    exact indicator_of_notMem hy _
  · have hd := SmallGammaGeodesics.CC.hasDerivAt_leftInv U.isOpen hf.1 hf.2.injOn hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at hd
    show (V : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points U)) y‖ ^ 2 *
      φ (Function.invFunOn f (points U) y)) (f z) * _ = _
    rw [indicator_of_mem (hf.2.mapsTo hz), hd.deriv, hinv z hz, norm_inv]
    have : ‖deriv f z‖ ≠ 0 :=
      norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hf.1 hf.2.injOn hz)
    field_simp

/-- **The covariance outside the plane trace is the covariance on the residual disk.** -/
theorem green_step (he : e.generated) (s : ℝ) (t : ℝ≥0) {W : Window}
    (hW : points W ⊆ e.exterior s) {φ : Test W} {ψ : Test dWin} (hp : IsPush (e.jCoord s) W φ ψ) :
    greenCov (e.outside (s + t)) φ φ = greenCov ((e.inward s).residual t) ψ ψ := by
  have hf := rd he s
  have hdomO : IsOpen (unboundedComp (e.trace s)) := hf.1.1.2.1.1
  let E : Window := planePart (unboundedComp (e.trace s)) hdomO
  have hE : (E : Set ℂ) = e.exterior s := rfl
  have hWE : points W ⊆ points E := hW
  have hts : e.trace s ⊆ e.trace (s + t) := trace_mono e (by linarith [t.coe_nonneg])
  have hsO : IsOpen (e.outside s) := (trace_closed he s).isOpen_compl
  have hoO : IsOpen (e.outside (s + t)) := (trace_closed he (s + t)).isOpen_compl
  let C : Window := ⟨(E : Set ℂ) ∩ e.outside (s + t), E.isOpen.inter hoO⟩
  have hzero : ∀ z ∉ points W, φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
  -- restrict to the exterior piece
  have hrest : e.outside (s + t) \ (C : Set ℂ) = e.outside (s + t) ∩ (e.outside s \ (E : Set ℂ)) := by
    ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.1 (hts h'), fun h' => h.2 ⟨h', h.1⟩⟩,
      fun h => ⟨h.1, fun h' => h.2.2 h'.1⟩⟩
  have hrO : IsOpen (e.outside (s + t) \ (C : Set ℂ)) := by
    rw [hrest]
    exact hoO.inter (isOpen_compl_diff_planePart (trace_closed he s) hdomO)
  have h1 : greenCov (e.outside (s + t)) φ φ = greenCov (points C) φ φ := by
    have h0 : ∀ z ∈ e.outside (s + t) \ (C : Set ℂ), φ z = 0 := fun z hz =>
      hzero z fun h => hz.2 ⟨hWE h, hz.1⟩
    exact greenCov_congr_of hrO.measurableSet h0 h0 fun μ hμ =>
      dualNormSq_piece hoO C.isOpen inter_subset_right hrO hμ
  -- the disk side
  have hr := N21_1Pair.radial_residual_open (inward_valid he s) (s := t) ENNReal.coe_lt_top
  let Q : Window := ⟨(e.inward s).residual t \ {0}, hr.1.sdiff isClosed_singleton⟩
  have hjE : SupercriticalConformalCovariance.IsConformalBijection (e.jCoord s) E puncDisc := by
    refine ⟨differentiableOn_jCoord hf, fun z hz => jCoord_mem hf hz, fun x hx y hy h => ?_,
      fun w hw => ⟨chart (e.inv s) w, ?_, jCoord_chart hf hw⟩⟩
    · rw [← chart_jCoord hf hx, h, chart_jCoord hf hy]
    · have := (exterior_eq hf).subset ⟨w, hw, rfl⟩
      exact this
  have hjC : SupercriticalConformalCovariance.IsConformalBijection (e.jCoord s) C Q := by
    refine ⟨hjE.1.mono inter_subset_left, fun z hz => ?_, hjE.2.injOn.mono inter_subset_left,
      fun w hw => ⟨chart (e.inv s) w, ⟨?_, fun h => ?_⟩, jCoord_chart hf ⟨hw.1.1, hw.2⟩⟩⟩
    · have h := jCoord_mem hf hz.1
      refine ⟨⟨h.1, fun h' => hz.2 ?_⟩, h.2⟩
      have := (mem_trace_iff he s t h).2 h'
      rwa [chart_jCoord hf hz.1] at this
    · exact (exterior_eq hf).subset ⟨w, ⟨hw.1.1, hw.2⟩, rfl⟩
    · exact hw.1.2 ((mem_trace_iff he s t ⟨hw.1.1, hw.2⟩).1 h)
  obtain ⟨φE, hφE⟩ := exists_test_window (W := E) φ (φ.tsupport_subset.trans hWE)
  have hpE : IsPush (e.jCoord s) W φ (SupercriticalConformalCovariance.confPushTest hjE φE) := by
    have h := (isPush_confPushTest hjE φE).shrink hjE.1 hjE.2.injOn (V' := W) hWE
      (by rw [hφE]; exact hzero)
    rwa [hφE] at h
  have hψ : (ψ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest hjE φE :=
    hp.unique (jd he hW) (ji he hW) hpE
  have h2 := N21_1Pair.covariance_conformal_subdomain hjE (O := C) (Q := Q) inter_subset_left hjC φE φE
  rw [← hψ, hφE] at h2
  -- the puncture
  obtain ⟨ψ', hψ', hs⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) φ
  have hψψ : (ψ : ℂ → ℝ) = ψ' := hp.unique (jd he hW) (ji he hW) hψ'
  have h0 : (0 : ℂ) ∉ tsupport (ψ : ℂ → ℝ) := by
    rw [hψψ]
    intro h
    obtain ⟨z, hz, h'⟩ := hs h
    exact (jCoord_mem hf (hW (φ.tsupport_subset hz))).2 h'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport (ψ : ℂ → ℝ)).isOpen_compl 0 h0
  have h3 : greenCov (points Q) ψ ψ = greenCov ((e.inward s).residual t) ψ ψ := by
    have hz : ∀ z ∈ ball (0 : ℂ) ε, ψ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport (hball hz)
    exact greenCov_congr_of measurableSet_ball hz hz fun μ hμ => dualNormSq_puncture hr.1 0 hε hμ
  rw [h1, ← h2, h3]

end IGBlueprint.Lib.N21_2Fin
