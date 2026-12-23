import IGBlueprint.Lib.N80_5FinJnDsk3

/-! # Node 80.5: `DiskLimit` (4 of 4)

Taken over from the other group, `80.5/P21_diskLimit.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

section Final

open IGBlueprint.Lib.N79_2

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

theorem diskLimit_main (p : PairParameters) : DiskLimit p := by
  intro M hM _ s _ hst c P hP hcond hae hslope
  -- the chart of the outer lines
  set F := localCoord M.diskChart with hFdef
  have hpole : IGBlueprint.pole ∉ M.region := pole_not_mem_region hM.1 _
  obtain ⟨hFD, hFval⟩ := chart_conf hM.2.2.2.1 hpole
  have h0D : (0:ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hF0 : F 0 = 0 := by
    have h := hFval 0 h0D
    rw [hM.2.2.1] at h
    exact OnePoint.coe_injective h
  set U : Window := win (D \ {0}) with hUdef
  have hU : (U : Set ℂ) = D \ {0} := (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq
  have hreg : IsOpen (pt ⁻¹' M.region) := by
    rw [← hFD.2.image_eq]
    exact disc_image_open hFD Subset.rfl Metric.isOpen_ball
  set W : Window := win (pt ⁻¹' (M.region \ {pt 0})) with hWdef
  have hpre : pt ⁻¹' (M.region \ {pt 0}) = pt ⁻¹' M.region \ {0} := by
    rw [preimage_diff]
    congr 1
    ext z
    exact ⟨fun h => OnePoint.coe_injective h, fun h => by rw [mem_singleton_iff.1 h]; rfl⟩
  have hW : (W : Set ℂ) = pt ⁻¹' M.region \ {0} := by
    change interior (pt ⁻¹' (M.region \ {pt 0})) = _
    rw [hpre]
    exact (hreg.sdiff isClosed_singleton).interior_eq
  have hFc : IsConformalBijection F U W := by
    rw [hU, hW]
    refine ⟨hFD.1.mono diff_subset, fun z hz => ?_, hFD.2.injOn.mono diff_subset, fun y hy => ?_⟩
    · exact ⟨hFD.2.mapsTo hz.1, fun h => hz.2 (hFD.2.injOn hz.1 h0D (h.trans hF0.symm))⟩
    · obtain ⟨z, hz, rfl⟩ := hFD.2.surjOn hy.1
      refine ⟨z, ⟨hz, fun h => hy.2 ?_⟩, rfl⟩
      rw [mem_singleton_iff] at h ⊢
      rw [h]
      exact hF0
  have hmf : Measurable (fun h : Fld W => M.diskFieldAtZero p h) := by
    refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    have e : (fun h : Fld W => M.diskFieldAtZero p h φ) = fun h => h (confPushTest hFc φ) :=
      funext fun h => pullAdd_push hFc h φ
    rw [e]
    exact IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id _
  -- the harmonic mean of the disk
  have hdm : Harmonic D (M.diskMean p) ∧ (∃ L, ∀ z ∈ D, |M.diskMean p z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto (M.diskMean p) (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y + AnnularCut.γ p * y)) := by
    obtain ⟨h0, hh, hb, hlim⟩ := exists_disk_poisson (diskData p.r M.jumps)
      (measurable_diskData _ _) (diskData_periodic _ _) (abs_diskData_le p.r M.jumps)
    unfold OuterObservation.diskMean
    refine Classical.epsilon_spec
      (p := fun h : ℂ → ℝ => Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
        ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto h (𝓝[D] (cis y))
          (𝓝 (M.boundary.value y + AnnularCut.γ p * y)))
      ⟨h0, hh, ⟨_, hb⟩, fun y hy hyc => ?_⟩
    have htp : turnPart y = y := turnPart_of_mem ⟨hy.1.le, hy.2⟩
    have h1 := hlim y (continuousAt_diskData p.r M.jumps (by rw [htp]; exact ne_of_gt hy.1)
      (fun m hm h => hyc (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, h.trans htp⟩))))
    have e2 : diskData p.r M.jumps y = M.boundary.value y + AnnularCut.γ p * y := by
      unfold diskData
      rw [htp]
      rfl
    rw [e2] at h1
    exact h1
  have hdlim : ∀ y, turnPart y ≠ 0 → (∀ m ∈ M.jumps, m.1 ≠ turnPart y) →
      Tendsto (M.diskMean p) (𝓝[Metric.ball 0 1] Complex.exp (y * Complex.I))
        (𝓝 (diskData p.r M.jumps y)) := by
    intro y hy0 hj
    have ht : turnPart y ∈ Ioo 0 fullTurn :=
      ⟨lt_of_le_of_ne (turnPart_mem y).1 hy0.symm, (turnPart_mem y).2⟩
    have h1 := hdm.2.2 _ ht (fun h => by
      obtain ⟨m, hm, hmt⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact hj m hm hmt)
    have e1 : cis (turnPart y) = Complex.exp (y * Complex.I) := by
      unfold cis
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-⌊y / (2 * π)⌋, ?_⟩
      unfold turnPart
      push_cast
      ring
    have e2 : diskData p.r M.jumps y
        = M.boundary.value (turnPart y) + AnnularCut.γ p * turnPart y := rfl
    rw [e1] at h1
    rw [e2]
    exact h1
  set m0 : ℂ → ℝ := fun z => M.diskMean p z + c * Real.log (‖z‖⁻¹) with hm0def
  have hpd : (dWin : Set ℂ) = D := Metric.isOpen_ball.interior_eq
  have hm0 : LocallyIntegrableOn m0 (points dWin) := by
    change LocallyIntegrableOn m0 (dWin : Set ℂ)
    rw [hpd]
    have h1 : LocallyIntegrableOn (M.diskMean p) D :=
      ContinuousOn.locallyIntegrableOn (fun z hz => (hdm.1 z hz).1.continuousAt.continuousWithinAt)
        Metric.isOpen_ball.measurableSet
    have h2 : LocallyIntegrableOn (fun z : ℂ => Real.log ‖z‖) D :=
      QuantumZipper.K3.locallyIntegrable_log_norm.locallyIntegrableOn _
    have e : m0 = fun z => M.diskMean p z + (-c) * Real.log ‖z‖ := by
      funext z
      simp [hm0def, Real.log_inv]
    rw [e]
    exact h1.add (h2.smul (-c))
  have haD : LQGMetric.ZBAdmissible dWin :=
    LQGMetric.zbAdmissible_of_isBounded (by rw [hpd]; exact Metric.isBounded_ball)
  have haU : LQGMetric.ZBAdmissible U :=
    LQGMetric.zbAdmissible_of_isBounded (by rw [hU]; exact Metric.isBounded_ball.subset diff_subset)
  have hUd : U ≤ dWin := interior_mono diff_subset
  -- the deterministic behaviour of one history of cuts
  have deep : ∀ I : ℕ → AnnularCut,
      (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) →
      (⋃ n, (I n).region) = M.region \ {pt 0} →
      (∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
      Tendsto (fun n => (I n).slope p) atTop (𝓝 c) → ∀ φ : Test U,
      (∀ n, LQGMetric.ZBAdmissible (I n).window ∧
        LocallyIntegrableOn ((I n).physicalMean p) (points (I n).window) ∧ (I n).window ≤ W) ∧
      (∀ᶠ n in atTop, tsupport (confPushTest hFc φ) ⊆ points (I n).window) ∧
      Tendsto (fun n => ∫ z, (I n).physicalMean p z * confPushTest hFc φ z) atTop
        (𝓝 (∫ z, m0 z * φ z)) ∧
      Tendsto (fun n => QuantumZipper.zeroGFFTestCov (I n).window (confPushTest hFc φ)
        (confPushTest hFc φ)) atTop
        (𝓝 (QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ)) := by
    intro I hI hunion hpref hsl φ
    have hcut : ∀ n, CutOk (I n) := fun n => cutOk _ (hI n).1
    have hfit : ∀ n, (I n).fits := fun n => cut_fits _ (hI n).1
    have hout : ∀ n, (I n).outer = M := fun n => (hI n).2.2.1
    have hmod : ∀ n, (I n).modulus = s n := fun n => (hI n).2.2.2
    have hsub : ∀ n, (I n).region ⊆ M.region := fun n => by
      have h := (hcut n).sub
      rwa [hout n] at h
    have h0r : ∀ n, pt 0 ∉ (I n).region := fun n h => h.2 (hcut n).zeroFill
    have hwin : ∀ n, ((I n).window : Set ℂ) = pt ⁻¹' (I n).region := by
      intro n
      change interior _ = _
      refine IsOpen.interior_eq ?_
      have e : (I n).region = M.region \ (I n).fill := by
        unfold AnnularCut.region
        rw [hout n]
      rw [e, preimage_diff]
      exact hreg.sdiff ((hcut n).fillComp.isClosed.preimage OnePoint.continuous_coe)
    have hO : ∀ n ζ, ζ ∈ cutImage (I n) ↔ ζ ∈ D ∧ pt (F ζ) ∈ (I n).region := by
      intro n ζ
      unfold cutImage
      rw [hout n]
      constructor
      · rintro ⟨hz, h⟩
        exact ⟨hz, by rw [hFval ζ hz]; exact h⟩
      · rintro ⟨hz, h⟩
        exact ⟨hz, by rw [← hFval ζ hz]; exact h⟩
    have hOU : ∀ n, cutImage (I n) ⊆ D \ {0} := by
      intro n ζ hζ
      obtain ⟨hz, h⟩ := (hO n ζ).1 hζ
      refine ⟨hz, fun h0 => h0r n ?_⟩
      rw [mem_singleton_iff.1 h0, hF0] at h
      exact h
    have hOo : ∀ n, IsOpen (cutImage (I n)) := fun n =>
      (continuousOn_meanDisk p (hcut n) (hfit n)).1
    have hOim : ∀ n, F '' cutImage (I n) = pt ⁻¹' (I n).region := by
      intro n
      refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ ⟨ζ, hζ, rfl⟩
        exact ((hO n ζ).1 hζ).2
      · have hz' : z ∈ F '' D := by rw [hFD.2.image_eq]; exact hsub n hz
        obtain ⟨ζ, hζ, rfl⟩ := hz'
        exact ⟨ζ, (hO n ζ).2 ⟨hζ, hz⟩, rfl⟩
    have hmono : ∀ i n, i < n → (I i).region ⊆ (I n).region := by
      intro i n hin
      obtain ⟨⟨t, ht, e⟩, _⟩ := hpref i n hin
      have htr : (I n).stub.trace ⊆ (I i).stub.trace := by
        rw [← e, IGBlueprint.Lib.N15_1.trace_part (I i).stub le_rfl ht.1 ht.2]
        exact image_mono (Icc_subset_Icc le_rfl ht.2)
      have hfill : (I n).fill ⊆ (I i).fill :=
        compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 htr))
      unfold AnnularCut.region
      rw [hout i, hout n]
      exact diff_subset_diff_right hfill
    have hOm : Monotone fun n => cutImage (I n) := by
      intro i n hin
      rcases hin.lt_or_eq with h | rfl
      · intro ζ hζ
        obtain ⟨hz, h'⟩ := (hO i ζ).1 hζ
        exact (hO n ζ).2 ⟨hz, hmono i n h h'⟩
      · exact Subset.rfl
    have hcover : D \ {0} ⊆ ⋃ n, cutImage (I n) := by
      intro ζ hζ
      have h1 : pt (F ζ) ∈ M.region \ {pt 0} := by
        refine ⟨hFD.2.mapsTo hζ.1, fun h => hζ.2 ?_⟩
        have h2 : F ζ = 0 := OnePoint.coe_injective h
        exact hFD.2.injOn hζ.1 h0D (h2.trans hF0.symm)
      rw [← hunion] at h1
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨n, (hO n ζ).2 ⟨hζ.1, hn⟩⟩
    have hex : ∀ C, IsCompact C → C ⊆ D \ {0} → ∀ᶠ n in atTop, C ⊆ cutImage (I n) := by
      intro C hC hCD
      obtain ⟨n0, hn0⟩ := hC.elim_directed_cover (fun n => cutImage (I n)) hOo (hCD.trans hcover)
        hOm.directed_le
      exact eventually_atTop.2 ⟨n0, fun n hn => hn0.trans (hOm hn)⟩
    have hOc : ∀ n, IsConformalBijection F (⟨cutImage (I n), hOo n⟩ : Window) (I n).window := by
      intro n
      rw [hwin n]
      change IsConformalBijection F (cutImage (I n)) (pt ⁻¹' (I n).region)
      have hsD : cutImage (I n) ⊆ D := (hOU n).trans diff_subset
      refine ⟨hFD.1.mono hsD, ?_⟩
      rw [← hOim n]
      exact (hFD.2.injOn.mono hsD).bijOn_image
    have hmc : ∀ n, ContinuousOn (fun ζ => (I n).physicalMean p (F ζ)) (cutImage (I n)) := by
      intro n
      have h := (continuousOn_meanDisk p (hcut n) (hfit n)).2
      rw [hout n] at h
      exact h
    have hadm : ∀ n, LQGMetric.ZBAdmissible (I n).window := by
      intro n
      have hinv := SupercriticalConformalCovariance.Reversal.inverse_conformal (hOc n)
      refine SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf hinv
        (LQGMetric.zbAdmissible_of_isBounded ?_)
      exact Metric.isBounded_ball.subset ((hOU n).trans diff_subset)
    have hli : ∀ n, LocallyIntegrableOn ((I n).physicalMean p) (points (I n).window) := by
      intro n
      have hinv := SupercriticalConformalCovariance.Reversal.inverse_conformal (hOc n)
      have h1 := (hmc n).comp hinv.1.continuousOn hinv.2.mapsTo
      have h2 : ContinuousOn ((I n).physicalMean p) ((I n).window : Set ℂ) := by
        refine h1.congr fun z hz => ?_
        have h3 := Function.invFunOn_eq ((hOc n).2.surjOn hz)
        change _ = (I n).physicalMean p (F (Function.invFunOn F (cutImage (I n)) z))
        exact congrArg _ h3.symm
      exact h2.locallyIntegrableOn (I n).window.isOpen.measurableSet
    have hle : ∀ n, (I n).window ≤ W := fun n =>
      interior_mono (preimage_mono fun z hz => ⟨hsub n hz, fun h => h0r n (h ▸ hz)⟩)
    have hsupp : ∀ᶠ n in atTop, tsupport (confPushTest hFc φ) ⊆ points (I n).window := by
      have hC := (confPushTest hFc φ).hasCompactSupport
      have hcov : tsupport (confPushTest hFc φ) ⊆ ⋃ n, ((I n).window : Set ℂ) := by
        intro z hz
        have h1 := (confPushTest hFc φ).tsupport_subset hz
        rw [hW] at h1
        have h2 : pt z ∈ M.region \ {pt 0} :=
          ⟨h1.1, fun h => h1.2 (OnePoint.coe_injective h)⟩
        rw [← hunion] at h2
        obtain ⟨n, hn⟩ := mem_iUnion.1 h2
        exact mem_iUnion.2 ⟨n, by rw [hwin n]; exact hn⟩
      have hwm : Monotone fun n => ((I n).window : Set ℂ) := by
        intro i n hin
        change ((I i).window : Set ℂ) ⊆ ((I n).window : Set ℂ)
        rw [hwin i, hwin n, ← hOim i, ← hOim n]
        exact image_mono (hOm hin)
      obtain ⟨n0, hn0⟩ := hC.elim_directed_cover (fun n => ((I n).window : Set ℂ))
        (fun n => (I n).window.isOpen) hcov hwm.directed_le
      exact eventually_atTop.2 ⟨n0, fun n hn => hn0.trans (hwm hn)⟩
    -- the Green forms
    have hgreen : Tendsto (fun n => QuantumZipper.zeroGFFTestCov (I n).window (confPushTest hFc φ)
        (confPushTest hFc φ)) atTop (𝓝 (QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ)) := by
      have h1 := tendsto_zeroGFFTestCov (V := fun n => cutImage (I n)) (W := U) hOm
        (fun n => by rw [hU]; exact hOU n) (fun C hC hCU => hex C hC (by rwa [hU] at hCU)) haU φ φ
      rw [hU] at h1
      refine h1.congr fun n => ?_
      have hOU' : ((⟨cutImage (I n), hOo n⟩ : Window) : Set ℂ) ⊆ (U : Set ℂ) := by
        rw [hU]; exact hOU n
      exact (IGBlueprint.Lib.N21_1Pair.covariance_conformal_subdomain hFc hOU' (hOc n) φ φ).symm
    -- the means
    have hmt : Tendsto (fun n => (I n).modulus) atTop atTop := by
      simp only [hmod]; exact hst
    have hfar : ∀ M0 : ℝ, 2 ≤ M0 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ᶠ n in atTop,
        (∀ w ∈ strip (I n).modulus, (I n).modulus - M0 < w.re →
          ‖(I n).diskLift w - (w - (I n).modulus)‖ ≤ ε ∧ |(I n).diskTurn w| ≤ 2 * ε) ∧
        (∀ y : ℝ, |(I n).edgeAngle y - y| ≤ ε) ∧
        ∀ ζ : ℂ, Real.exp (-(M0 - 1)) < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip (I n).modulus,
          (I n).modulus - M0 < w.re ∧ ringMap (I n) (Complex.exp (w - (I n).modulus)) = ζ := by
      intro M0 hM0 ε hε hε4
      obtain ⟨L0, h⟩ := cut_far M0 ε hM0 hε hε4
      filter_upwards [hmt.eventually_ge_atTop L0] with n hn
      exact h (I n) (hcut n) (hfit n) hn
    obtain ⟨B, hB⟩ := cylinder_limit p.r (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) M.jumps
    have hsn : ∀ n, 0 < s n := fun n => hmod n ▸ (hcut n).pos
    have hslope_eq : ∀ n, (I n).slope p = (turnMean (fun y => leftData p.r (I n).driver (I n).force
        (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y) -
          turnMean (turnData p.r M.jumps (I n).edgeAngle)) / s n := by
      intro n
      have eL : (fun y => AnnularCut.leftHeight p (I n) y + AnnularCut.γ p * y)
          = fun y => leftData p.r (I n).driver (I n).force (-π * chi p.q / 2) (-lam p.q)
            (lam p.q - p.r) y + p.r / (2 * π) * y := rfl
      have eR : (fun y => AnnularCut.rightHeight p (I n) y + AnnularCut.γ p * y)
          = turnData p.r M.jumps (I n).edgeAngle := by
        funext y
        unfold AnnularCut.rightHeight AnnularCut.rightBank
        rw [hout n]
        rfl
      unfold AnnularCut.slope
      rw [eL, eR, hmod n]
      rfl
    have hcyl := hB s (fun n => (I n).driver) (fun n => (I n).force) (fun n => (I n).edgeAngle)
      (fun n => (I n).regularMean p) c (M.diskMean p) hsn hst
      (fun n => (cut_lift (hcut n) (hfit n)).2.1.continuousOn)
      (fun n => (cut_lift (hcut n) (hfit n)).2.2.1.injective.injOn)
      (fun y _ => by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [hfar 2 le_rfl (min (ε / 2) (1 / 4)) (lt_min (half_pos hε) (by norm_num))
          (min_le_right _ _)] with n hn
        rw [Real.dist_eq]
        exact (hn.2.1 y).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
      (fun n => by
        have h := cut_cyl p (hcut n) (hfit n)
        rw [hout n, hmod n] at h
        exact h)
      hdm.1 hdm.2.1 hdlim (hsl.congr hslope_eq)
    have hslc : Tendsto (fun n => (turnMean (fun y => leftData p.r (I n).driver (I n).force
        (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y) -
          turnMean (turnData p.r M.jumps (I n).edgeAngle)) / s n) atTop (𝓝 c) :=
      hsl.congr hslope_eq
    have hphys : ∀ n, ∀ w ∈ strip (I n).modulus, ∀ ζ : ℂ,
        ringMap (I n) (Complex.exp (w - (I n).modulus)) = ζ →
        (I n).physicalMean p (F ζ) = (I n).regularMean p w
          + AnnularCut.γ p * (((I n).diskLift w).im - w.im) + chi p.q * (I n).diskTurn w := by
      intro n w hw ζ hζ
      have h := physicalMean_eq p (hcut n) (hfit n) hw
      rw [hout n, hζ] at h
      exact h
    have him : ∀ n (w : ℂ), |((I n).diskLift w).im - w.im|
        ≤ ‖(I n).diskLift w - (w - (I n).modulus)‖ := by
      intro n w
      have h := Complex.abs_im_le_norm ((I n).diskLift w - (w - (I n).modulus))
      simpa using h
    have hdeep : ∀ r0 : ℝ, 0 < r0 → ∃ M0 : ℝ, 2 ≤ M0 ∧ Real.exp (-(M0 - 1)) < r0 := by
      intro r0 hr0
      refine ⟨max 2 (2 - Real.log r0), le_max_left _ _, ?_⟩
      have h1 : -(max 2 (2 - Real.log r0) - 1) < Real.log r0 := by
        linarith [le_max_right (2:ℝ) (2 - Real.log r0)]
      exact (Real.exp_lt_exp.2 h1).trans_eq (Real.exp_log hr0)
    have hpt : ∀ ζ ∈ D \ {0},
        Tendsto (fun n => (I n).physicalMean p (F ζ)) atTop (𝓝 (m0 ζ)) := by
      intro ζ hζ
      have hζ0 : ζ ≠ 0 := hζ.2
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ.1
      obtain ⟨M0, hM0, hMr⟩ := hdeep ‖ζ‖ (norm_pos_iff.2 hζ0)
      classical
      set w : ℕ → ℂ := fun n =>
        if h : ∃ w ∈ strip (I n).modulus, (I n).modulus - M0 < w.re ∧
          ringMap (I n) (Complex.exp (w - (I n).modulus)) = ζ then h.choose else 0 with hwdef
      have hw : ∀ᶠ n in atTop, w n ∈ strip (I n).modulus ∧ (I n).modulus - M0 < (w n).re ∧
          ringMap (I n) (Complex.exp (w n - (I n).modulus)) = ζ := by
        filter_upwards [hfar M0 hM0 (1 / 4) (by norm_num) le_rfl] with n hn
        have h := hn.2.2 ζ hMr hζ1
        have e : w n = h.choose := dif_pos h
        rw [e]
        exact h.choose_spec
      have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          ‖(I n).diskLift (w n) - (w n - (I n).modulus)‖ ≤ ε ∧ |(I n).diskTurn (w n)| ≤ 2 * ε := by
        intro ε hε
        filter_upwards [hw, hfar M0 hM0 (min ε (1 / 4)) (lt_min hε (by norm_num))
          (min_le_right _ _)] with n hn hf
        have h := hf.1 (w n) hn.1 hn.2.1
        exact ⟨h.1.trans (min_le_left _ _),
          h.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)⟩
      have hδ : Tendsto (fun n => (I n).diskLift (w n) - (w n - (I n).modulus)) atTop (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [hsmall (ε / 2) (half_pos hε)] with n hn
        rw [dist_zero_right]
        exact hn.1.trans_lt (half_lt_self hε)
      have hturn : Tendsto (fun n => (I n).diskTurn (w n)) atTop (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [hsmall (ε / 3) (by linarith)] with n hn
        rw [Real.dist_eq, sub_zero]
        exact hn.2.trans_lt (by linarith)
      have himt : Tendsto (fun n => ((I n).diskLift (w n)).im - (w n).im) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => him n (w n)) (by simpa using hδ.norm)
      have hexp : Tendsto (fun n => Complex.exp (w n - s n)) atTop (𝓝 ζ) := by
        have h1 : Tendsto (fun n => ζ * Complex.exp (-((I n).diskLift (w n) - (w n - (I n).modulus))))
            atTop (𝓝 (ζ * Complex.exp (-0))) := (hδ.neg.cexp).const_mul ζ
        rw [neg_zero, Complex.exp_zero, mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hw] with n hn
        have h2 := (cut_lift (hcut n) (hfit n)).1.2.1 (w n) hn.1
        rw [stripDisk_eq, hn.2.2] at h2
        rw [← h2, ← Complex.exp_add, ← hmod n]
        congr 1
        ring
      have hre : ∀ᶠ n in atTop, (w n).re ∈ Ioo 0 (s n) := by
        filter_upwards [hw] with n hn
        rw [← hmod n]
        exact hn.1
      have hu := hcyl.2 ζ hζ.1 hζ0 w hre hexp
      have h1 := (hu.add (himt.const_mul (AnnularCut.γ p))).add (hturn.const_mul (chi p.q))
      rw [mul_zero, mul_zero, add_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hw] with n hn
      exact (hphys n (w n) hn.1 ζ hn.2.2).symm
    have hbd : ∀ C : Set ℂ, IsCompact C → C ⊆ D \ {0} → ∃ B1 : ℝ,
        ∀ᶠ n in atTop, ∀ ζ ∈ C, |(I n).physicalMean p (F ζ)| ≤ B1 := by
      intro C hC hCD
      rcases C.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, Eventually.of_forall fun _ ζ hζ => absurd hζ (notMem_empty _)⟩
      obtain ⟨z0, hz0, hmin⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
      obtain ⟨M0, hM0, hMr⟩ := hdeep ‖z0‖ (norm_pos_iff.2 (hCD hz0).2)
      refine ⟨|B| + (|c| + 1) * M0 + |AnnularCut.γ p| * (1 / 4) + |chi p.q| * (1 / 2), ?_⟩
      have hsb : ∀ᶠ n in atTop, |(turnMean (fun y => leftData p.r (I n).driver (I n).force
          (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y) -
            turnMean (turnData p.r M.jumps (I n).edgeAngle)) / s n| ≤ |c| + 1 :=
        (hslc.abs.eventually_le_const (lt_add_one _))
      filter_upwards [hsb, hfar M0 hM0 (1 / 4) (by norm_num) le_rfl] with n hn hf ζ hζ
      obtain ⟨w, hw, hwr, hwζ⟩ := hf.2.2 ζ (hMr.trans_le (hmin hζ))
        (mem_ball_zero_iff.1 (hCD hζ).1)
      have hw' : w.re ∈ Ioo 0 (s n) := by rw [← hmod n]; exact hw
      have h1 := hcyl.1 n w hw'
      have h2 := hf.1 w hw hwr
      have h3 : |(I n).regularMean p w| ≤ |B| + (|c| + 1) * M0 := by
        refine h1.trans (add_le_add (le_abs_self _) ?_)
        refine mul_le_mul hn ?_ (sub_nonneg.2 hw'.2.le) (by positivity)
        rw [← hmod n]; linarith
      have h4 : |AnnularCut.γ p * (((I n).diskLift w).im - w.im)| ≤ |AnnularCut.γ p| * (1 / 4) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((him n w).trans h2.1) (abs_nonneg _)
      have h5 : |chi p.q * (I n).diskTurn w| ≤ |chi p.q| * (1 / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h2.2.trans (by norm_num)) (abs_nonneg _)
      rw [hphys n w hw ζ hwζ]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) h5)
    have hmean : Tendsto (fun n => ∫ z, (I n).physicalMean p z * confPushTest hFc φ z) atTop
        (𝓝 (∫ z, m0 z * φ z)) := by
      have e : ∀ n, ∫ z, (I n).physicalMean p z * confPushTest hFc φ z
          = ∫ ζ, (I n).physicalMean p (F ζ) * φ ζ := fun n =>
        SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hFc φ
          ((I n).physicalMean p)
      simp only [e]
      have hφU : tsupport φ ⊆ D \ {0} := φ.tsupport_subset.trans hU.subset
      obtain ⟨B1, hB1⟩ := hbd _ φ.hasCompactSupport hφU
      have hsup := hex _ φ.hasCompactSupport hφU
      refine tendsto_integral_filter_of_dominated_convergence (fun ζ => B1 * |φ ζ|) ?_ ?_ ?_ ?_
      · filter_upwards [hsup] with n hn
        refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun x => ?_)
        by_cases hx : x ∈ tsupport φ
        · exact ((hmc n).continuousAt ((hOo n).mem_nhds (hn hx))).mul φ.continuous.continuousAt
        · refine (continuousAt_const (y := (0:ℝ))).congr ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
          rw [hy, Pi.zero_apply, mul_zero]
      · filter_upwards [hB1] with n hn
        refine Eventually.of_forall fun ζ => ?_
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hx : ζ ∈ tsupport φ
        · exact mul_le_mul_of_nonneg_right (hn ζ hx) (abs_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hx]; simp
      · exact ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs).const_mul _
      · refine Eventually.of_forall fun ζ => ?_
        by_cases hx : ζ ∈ tsupport φ
        · exact (hpt ζ (hφU hx)).mul_const _
        · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
          exact tendsto_const_nhds
    exact ⟨fun n => ⟨hadm n, hli n, hle n⟩, hsupp, hmean, hgreen⟩
  -- the two laws
  have hν : IsProbabilityMeasure (M.regularDisk p c) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw haD hm0
  have hmap : Measurable (fun x : markedHistory M => M.diskFieldAtZero p x.2) :=
    hmf.comp measurable_snd
  refine ⟨hmap.aemeasurable, ?_⟩
  have hres := IGBlueprint.Lib.N2_3R.measurable_restrictField hUd
  have : IsProbabilityMeasure (P.map fun x => M.diskFieldAtZero p x.2) :=
    (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).2 hP
  have : IsProbabilityMeasure ((M.regularDisk p c).map (restrictField U)) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 hν
  refine IGBlueprint.Lib.N25_3.fld_measure_ext fun φ => ?_
  have hev : ∀ (V : Window) (ψ : Test V),
      Measurable (fun T : Fld V => Complex.exp (Complex.I * (T ψ : ℂ))) := fun V ψ =>
    ((Complex.measurable_ofReal.comp
      (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id ψ)).const_mul Complex.I).cexp
  have hcis : ∀ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) = cis u := fun u => by
    unfold cis; rw [mul_comm]
  have hcisc : Continuous cis := by
    unfold cis; fun_prop
  set L : ℂ := cis (∫ z, m0 z * φ z) *
    Complex.exp (-(QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ : ℂ) / 2) with hL
  have hR : ∫ T, Complex.exp (Complex.I * (T φ : ℂ)) ∂((M.regularDisk p c).map (restrictField U)) = L := by
    rw [integral_map hres.aemeasurable (hev U φ).aestronglyMeasurable]
    have hφD : tsupport φ ⊆ points dWin := by
      change tsupport φ ⊆ (dWin : Set ℂ)
      rw [hpd]
      exact φ.tsupport_subset.trans (hU.subset.trans diff_subset)
    set φd := asTest dWin φ with hφddef
    have hφd : (φd : ℂ → ℝ) = φ := asTest_coe' φ.contDiff φ.hasCompactSupport hφD
    have h0φ : (0:ℂ) ∉ tsupport φd := by
      rw [hφd]
      intro h
      exact (hU.subset (φ.tsupport_subset h)).2 rfl
    have e : ∀ h : Fld dWin, Complex.exp (Complex.I * (restrictField U h φ : ℂ)) = cis (h φd) := fun h => by
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply hUd, hcis]
    simp only [e]
    unfold OuterObservation.regularDisk
    rw [integral_cis_gffLaw haD hm0 φd]
    have hG : QuantumZipper.zeroGFFTestCov (dWin : Set ℂ) φd φd
        = QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ := by
      have h := IGBlueprint.Lib.N21_2.greenCov_remove_point (V := D) Metric.isOpen_ball 0 φd φd
        h0φ h0φ
      rw [hpd]
      rw [hφd] at h ⊢
      exact h
    rw [hL, hG, hφd]
  rw [hR, integral_map hmap.aemeasurable (hev U φ).aestronglyMeasurable]
  set ψ := confPushTest hFc φ with hψ
  have e : ∀ x : markedHistory M, Complex.exp (Complex.I * (M.diskFieldAtZero p x.2 φ : ℂ))
      = cis (x.2 ψ) := fun x => by
    rw [hcis]
    exact congrArg cis (pullAdd_push hFc x.2 φ)
  simp only [e]
  have hfm : Measurable fun y : markedHistory M => cis (y.2 ψ) :=
    hcisc.measurable.comp
      ((IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id ψ).comp measurable_snd)
  have hf1 : ∀ y : markedHistory M, ‖cis (y.2 ψ)‖ ≤ 1 := fun y => by
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  choose K hG hR' using hcond
  choose κ hκm hκp hκae hκi using fun n => given_integral (hG n)
  set g : ℕ → markedHistory M → ℂ := fun n x => ∫ y, cis (y.2 ψ) ∂κ n (x.1 n) with hg
  have hconst : ∀ n, ∫ x, cis (x.2 ψ) ∂P = ∫ x, g n x ∂P := fun n => hκi n _ hfm hf1
  have hlim : Tendsto (fun n => ∫ x, g n x ∂P) atTop (𝓝 (∫ _ : markedHistory M, L ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
    · have : ProbabilityTheory.IsMarkovKernel
          (⟨κ n, hκm n⟩ : ProbabilityTheory.Kernel AnnularCut (markedHistory M)) := ⟨hκp n⟩
      have h : StronglyMeasurable fun I => ∫ y, cis (y.2 ψ) ∂κ n I :=
        hfm.stronglyMeasurable.integral_kernel
          (κ := (⟨κ n, hκm n⟩ : ProbabilityTheory.Kernel AnnularCut (markedHistory M)))
      exact h.aestronglyMeasurable.comp_aemeasurable (hG n).1
    · have := hκp n (x.1 n)
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall hf1)).trans ?_
      rw [probReal_univ, mul_one]
    · have hall : ∀ᵐ x ∂P, ∀ n, HasLawOn (κ n (x.1 n))
          (fun y => restrictField (x.1 n).window y.2) ((x.1 n).gaussian p) := by
        refine ae_all_iff.2 fun n => ae_of_ae_map (p := fun I : AnnularCut => HasLawOn (κ n I)
          (fun y => restrictField I.window y.2) (I.gaussian p)) (hG n).1 ?_
        filter_upwards [hR' n, hκae n] with I h1 h2
        rw [h2]
        exact h1
      filter_upwards [hall, hae, hslope] with x hx hs' hc
      obtain ⟨h1, h2, h3, h4⟩ := deep x.1 hs'.1 hs'.2.1 hs'.2.2 hc φ
      have hl : Tendsto (fun n => cis (∫ z, (x.1 n).physicalMean p z * ψ z) * Complex.exp
          (-(QuantumZipper.zeroGFFTestCov (x.1 n).window ψ ψ : ℂ) / 2)) atTop (𝓝 L) :=
        ((hcisc.tendsto _).comp h3).mul
          (((Complex.continuous_ofReal.tendsto _).comp h4).neg.div_const 2).cexp
      refine hl.congr' ?_
      filter_upwards [h2] with n hn
      obtain ⟨ha, hm, hle⟩ := h1 n
      set ψn := asTest (x.1 n).window ψ with hψndef
      have hψn : (ψn : ℂ → ℝ) = ψ := asTest_coe' ψ.contDiff ψ.hasCompactSupport hn
      have hev2 : ∀ y : markedHistory M,
          cis (y.2 ψ) = cis (restrictField (x.1 n).window y.2 ψn) := fun y => by
        rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
        refine congrArg (fun t : Test W => cis (y.2 t)) ?_
        apply DFunLike.ext
        intro z
        have h := asTest_coe' (U := W) (g := ψn) ψn.contDiff ψn.hasCompactSupport
          (ψn.tsupport_subset.trans hle)
        rw [h, hψn]
      have hlaw := hx n
      have hmr : Measurable fun y : markedHistory M => restrictField (x.1 n).window y.2 :=
        (IGBlueprint.Lib.N2_3R.measurable_restrictField hle).comp measurable_snd
      have hcm : Measurable fun T : Fld (x.1 n).window => cis (T ψn) :=
        hcisc.measurable.comp (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id ψn)
      change _ = ∫ y, cis (y.2 ψ) ∂κ n (x.1 n)
      simp only [hev2]
      rw [← integral_map hmr.aemeasurable hcm.aestronglyMeasurable, hlaw.2]
      unfold AnnularCut.gaussian
      rw [integral_cis_gffLaw ha hm ψn, hψn]
  have hsame : Tendsto (fun n => ∫ x, g n x ∂P) atTop (𝓝 (∫ x, cis (x.2 ψ) ∂P)) :=
    tendsto_const_nhds.congr hconst
  rw [tendsto_nhds_unique hsame hlim, integral_const, probReal_univ, one_smul]

end Final

theorem diskLimit (p : PairParameters) (hp : p.good) : DiskLimit p := by
  exact diskLimit_main p

end IGBlueprint.Root80_5

