import IGBlueprint.Lib.N24_1ChordalMart

/-! Continuous martingale modification in the completed marked filtration. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow InteractingSLE.Sec7.PhaseSelFull QuantumZipper.K3

theorem exists_continuous_martingale_of_condExp {Q : Measure DiskPair}
    [IsProbabilityMeasure Q]
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair))
    (hcomplete : ∀ N : Set DiskPair, MeasurableSet N → Q N = 0 →
      MeasurableSet[𝓕 0] N)
    (F : DiskPair → ℝ) (X : ℝ≥0 → DiskPair → ℝ)
    (hX_cont : ∀ᵐ x ∂Q, Continuous fun s => X s x)
    (hce_eq : ∀ s, condExp (𝓕 s) Q F =ᵐ[Q] X s) :
    ∃ Y : ℝ≥0 → DiskPair → ℝ, (∀ x, Continuous fun s => Y s x) ∧ Martingale Y 𝓕 Q ∧
      ∀ᵐ x ∂Q, ∀ s, Y s x = X s x := by
  have hRat_ae : ∀ᵐ x ∂Q,
      (Continuous fun s => X s x) ∧
      ∀ r : ℚ≥0, condExp (𝓕 (r : ℝ≥0)) Q F x = X (r : ℝ≥0) x := by
    filter_upwards [hX_cont, ae_all_iff.2 fun r : ℚ≥0 => hce_eq (r : ℝ≥0)] with x hc hr
    exact ⟨hc, hr⟩
  obtain ⟨N, hN_sub, hN_m, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hRat_ae)
  let E_ok : Set DiskPair := Nᶜ
  have hE_ok_m0 : MeasurableSet[𝓕 0] E_ok := (hcomplete N hN_m hN_null).compl
  let Y : ℝ≥0 → DiskPair → ℝ := fun s => E_ok.indicator (X s)
  have hY_cont : ∀ x, Continuous fun s => Y s x := by
    intro x
    by_cases hx : x ∈ E_ok
    · have hc : Continuous fun s => X s x := by
        by_contra hnot
        exact hx (hN_sub fun h => hnot h.1)
      have heq : (fun s => Y s x) = fun s => X s x :=
        funext fun s => indicator_of_mem hx _
      rw [heq]
      exact hc
    · have heq : (fun s => Y s x) = fun _ => 0 :=
        funext fun s => indicator_of_notMem hx _
      rw [heq]
      exact continuous_const
  have hY_adap : StronglyAdapted 𝓕 Y := fun s => by
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ s) with rfl | hs_pos
    · have hEq0 : Y 0 = E_ok.indicator (condExp (𝓕 0) Q (fun y => F y)) := by
        funext x; by_cases hx : x ∈ E_ok
        · have hok : (Continuous fun s=>X s x) ∧
              ∀ r : ℚ≥0, condExp (𝓕 (r : ℝ≥0)) Q F x = X (r : ℝ≥0) x := by
            by_contra hnot; exact hx (hN_sub hnot)
          have h0 := hok.2 0
          simp only [NNRat.cast_zero] at h0
          simp only [Y, indicator_of_mem hx]
          exact h0.symm
        · simp [Y, indicator_of_notMem hx]
      rw [hEq0]; exact stronglyMeasurable_condExp.indicator hE_ok_m0
    · -- Approximate `s` from below by rationals `r_k : ℚ≥0`, `r_k ≤ s`, `r_k → s`!
      have hex : ∀ k : ℕ, ∃ r : ℚ≥0, (r : ℝ≥0) ≤ s ∧ (s : ℝ) - 1 / ((k : ℝ) + 1) < (r : ℝ) := fun k => by
        obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - 1 / ((k : ℝ) + 1)) < (s : ℝ) from
          max_lt (NNReal.coe_pos.2 hs_pos) (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
        have hq0 : 0 ≤ q' := by exact_mod_cast (le_max_left 0 _).trans_lt hq1 |>.le
        refine ⟨⟨q', hq0⟩, ?_, (le_max_right 0 _).trans_lt hq1⟩
        exact_mod_cast hq2.le
      choose r hr_le hr_gt using hex
      have hr_lim : Tendsto (fun k => (r k : ℝ≥0)) atTop (𝓝 s) := by
        rw [← NNReal.tendsto_coe]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using (tendsto_const_nhds (x:=(s:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
          tendsto_const_nhds (fun k => (hr_gt k).le) (fun k => NNReal.coe_le_coe.2 (hr_le k))
      have hY_lim : ∀ x, Tendsto (fun k => E_ok.indicator (condExp (𝓕 (r k : ℝ≥0)) Q (fun y => F y)) x)
          atTop (𝓝 (Y s x)) := fun x => by
        have h1 := (hY_cont x).tendsto s |>.comp hr_lim
        refine h1.congr fun k => ?_
        by_cases hx : x ∈ E_ok
        · have hok : (Continuous fun s=>X s x) ∧
              ∀ r : ℚ≥0, condExp (𝓕 (r : ℝ≥0)) Q F x = X (r : ℝ≥0) x := by
            by_contra hnot; exact hx (hN_sub hnot)
          simp only [Function.comp_apply, Y, indicator_of_mem hx, ← hok.2 (r k)]
        · simp [Y, indicator_of_notMem hx]
      exact stronglyMeasurable_of_tendsto atTop (fun k =>
        (stronglyMeasurable_condExp.mono (𝓕.mono (hr_le k))).indicator (𝓕.mono (show (0:ℝ≥0) ≤ s from bot_le) _ hE_ok_m0))
        (tendsto_pi_nhds.2 hY_lim)
  have hY_ae : ∀ s, Y s =ᵐ[Q] condExp (𝓕 s) Q (fun x => F x) := fun s => by
    filter_upwards [hce_eq s, measure_eq_zero_iff_ae_notMem.1 hN_null] with x hce hnotN
    rw [hce]; exact indicator_of_mem hnotN _
  have hY_mart : Martingale Y 𝓕 Q := by
    refine ⟨hY_adap, fun s t hst => ?_⟩
    have h1 : condExp (𝓕 s) Q (Y t) =ᵐ[Q] condExp (𝓕 s) Q (condExp (𝓕 t) Q (fun x => F x)) :=
      condExp_congr_ae (hY_ae t)
    exact (h1.trans (condExp_condExp_of_le (𝓕.mono hst) (𝓕.le t))).trans (hY_ae s).symm
  exact ⟨Y, hY_cont, hY_mart, by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN_null] with x hnotN s
    exact indicator_of_mem hnotN _⟩

set_option maxHeartbeats 1000000 in
/-- A uniform hull bound and conditional characters on the surviving far tests
give the actual stopped point-mean martingales. -/
theorem far_martingales_of_conditional_chars {q : ℝ} {o : Opening}
    {Q : Measure DiskPair} [IsProbabilityMeasure Q]
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair))
    (hcomplete : ∀ N : Set DiskPair, MeasurableSet N → Q N = 0 →
      MeasurableSet[𝓕 0] N)
    (F : DiskPair → HField) (hF : Measurable F) (hlawF : Q.map F = o.word.field q)
    (R : ℝ) (cap : DiskPair → ℝ≥0)
    (W : ℝ≥0 → DiskPair → ℝ)
    (VL : Fin o.word.left.length → ℝ≥0 → DiskPair → ℝ)
    (VR : Fin o.word.right.length → ℝ≥0 → DiskPair → ℝ)
    (hWc : ∀ x, Continuous fun s => W s x)
    (hVLc : ∀ j x, Continuous fun s => VL j s x)
    (hVRc : ∀ j x, Continuous fun s => VR j s x)
    (hordL : ∀ x s j, VL j s x ≤ W s x) (hordR : ∀ x s j, W s x ≤ VR j s x)
    (hHull : ∀ᵐ x ∂Q, ∀ s : ℝ≥0, s ≤ cap x →
      QuantumZipper.fwdHull (wpath W x) s ⊆ Metric.closedBall (0 : ℂ) R)
    (hchar : ∀ (s : ℝ≥0) (η : HTest),
      tsupport (η : ℂ → ℝ) ⊆ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R →
      ∀ᵐ x ∂Q, condExp (𝓕 s) Q (fun y => cis (F y η)) x =
        charGaussian (∫ w, coupProc q o.word.ρL o.word.ρR W VL VR w (min s (cap x)) x * η w)
          (greenCov (QuantumZipper.H \ QuantumZipper.fwdHull (wpath W x) (min s (cap x))) η η)) :
    ∀ z ∈ QuantumZipper.H, R < ‖z‖ →
      ∃ Y : ℝ≥0 → DiskPair → ℝ, (∀ x, Continuous fun s => Y s x) ∧ Martingale Y 𝓕 Q ∧
        ∀ᵐ x ∂Q, ∀ s, Y s x = coupProc q o.word.ρL o.word.ρR W VL VR z (min s (cap x)) x := by
  intro z hzH hzR
  let δ : ℝ := min (z.im / 2) ((‖z‖ - R) / 2)
  have hδ : 0 < δ := lt_min (by linarith [show 0 < z.im from hzH]) (by linarith)
  have hsubH : Metric.closedBall z δ ⊆ QuantumZipper.H := fun w hw => by
    have h1 := (Complex.abs_im_le_norm (w - z)).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
    rw [Complex.sub_im, abs_le] at h1
    show 0 < w.im; linarith [min_le_left (z.im / 2) ((‖z‖ - R) / 2)]
  have hsubOut : Metric.closedBall z δ ⊆ (Metric.closedBall (0 : ℂ) R)ᶜ := fun w hw hm => by
    have h1 : ‖w - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 hm
    have h3 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h3
    linarith [min_le_right (z.im / 2) ((‖z‖ - R) / 2)]
  let ψ := harmBumpH z hδ hsubH
  -- `F · ψ` is Gaussian under `Q` (since `Q.map h' = o.word.field q`), hence integrable!
  have hψ_int : Integrable (fun x : DiskPair => F x ψ) Q := by
    have hlaw := hlawF
    have hm := (N25_2.measurable_eval ψ).comp (hF)
    have hG : GFF (o.word.field q) id (o.word.mean q) := by
      have hloc : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
        obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
          q o.word.ρL o.word.ρR o.word.xL o.word.xR
        have hm' := Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
        exact ContinuousOn.locallyIntegrableOn
          (fun w hw => (hm'.1 w hw).1.continuousAt.continuousWithinAt) QuantumZipper.isOpen_H.measurableSet
      exact N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl) hloc
    have hgauss : HasLaw (fun f : HField => f ψ - ∫ w, o.word.mean q w * ψ w)
        (gaussianReal 0 (greenCov (points hWin) ψ ψ).toNNReal) (o.word.field q) := by
      have hloc : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
        obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
          q o.word.ρL o.word.ρR o.word.xL o.word.xR
        have hm' := Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
        exact ContinuousOn.locallyIntegrableOn
          (fun w hw => (hm'.1 w hw).1.continuousAt.continuousWithinAt) QuantumZipper.isOpen_H.measurableSet
      have hp := (((N25_2.gff_iff hloc).1 hG).2.2).process
      have he : (fun f : HField => (id f - regular hWin (o.word.mean q)) ψ) =
          fun f : HField => f ψ - ∫ w, o.word.mean q w * ψ w := funext fun f => by
        rw [show (id f - regular hWin (o.word.mean q)) ψ =
          f ψ - regular hWin (o.word.mean q) ψ from rfl, N25_2.regular_apply hloc]
      have hm := hp.measurable ψ
      have hc := hp.centered ψ
      have hv := hp.covariance_eq ψ ψ
      have hg := hp.gaussian.hasGaussianLaw_eval ψ
      rw [covariance_self hm.aemeasurable] at hv
      rw [he] at hm hc hv hg
      refine ⟨hm.aemeasurable, ?_⟩
      haveI := hg.isGaussian_map
      rw [ProbabilityTheory.IsGaussian.eq_gaussianReal
          ((o.word.field q).map fun f : HField => f ψ - ∫ w, o.word.mean q w * ψ w),
        integral_map hm.aemeasurable aestronglyMeasurable_id,
        variance_map aemeasurable_id hm.aemeasurable]
      simp only [id_eq, Function.id_comp]
      rw [hc, hv]
      rfl
      exact hg.isGaussian_map
    have hsub_int : Integrable (fun x : DiskPair => F x ψ - ∫ w, o.word.mean q w * ψ w) Q := by
      have hmap_law : (Q.map (fun x => F x ψ - ∫ w, o.word.mean q w * ψ w)) =
          gaussianReal 0 (greenCov (points hWin) ψ ψ).toNNReal := by
        rw [← hgauss.map_eq, ← hlaw]
        exact (Measure.map_map (g := fun f : HField => f ψ - ∫ w, o.word.mean q w * ψ w)
          ((N25_2.measurable_eval ψ).sub measurable_const) (hF)).symm
      have hgi : Integrable (id : ℝ → ℝ) (gaussianReal 0 (greenCov (points hWin) ψ ψ).toNNReal) :=
        (memLp_id_gaussianReal 1).integrable (by norm_num)
      rw [← hmap_law] at hgi
      exact hgi.comp_measurable (hm.sub measurable_const)
    refine (hsub_int.add (integrable_const (∫ w, o.word.mean q w * ψ w))).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hball : Metric.closedBall z δ ⊆ QuantumZipper.H \ Metric.closedBall (0 : ℂ) R :=
    fun w hw => ⟨hsubH hw, hsubOut hw⟩
  have hce_eq : ∀ s : ℝ≥0,
      condExp (𝓕 s) Q (fun x => F x ψ) =ᵐ[Q]
        fun x => coupProc q o.word.ρL o.word.ρR W VL VR z (min s (cap x)) x := by
    intro s
    let A : DiskPair → Set ℂ := fun x => QuantumZipper.H \
      QuantumZipper.fwdHull (wpath W x) (min s (cap x))
    have hA_op (x : DiskPair) : IsOpen (A x) :=
      (isHPHull_fwdHull (continuous_wpath hWc x) (min s (cap x)).2).isOpen
    refine condExp_eq_of_condExp_cis_eq_charGaussian (𝓕.le s) hψ_int
      (v := fun x => greenCov (A x) ψ ψ)
      (Filter.Eventually.of_forall fun x =>
        InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg (hA_op x) diff_subset ψ) fun t => ?_
    have hts : tsupport ((t • ψ : HTest) : ℂ → ℝ) ⊆
        QuantumZipper.H \ Metric.closedBall (0 : ℂ) R :=
      (tsupport_smul_subset_right (fun _ : ℂ => t) (ψ : ℂ → ℝ)).trans
        (Set.Subset.trans tsupport_mul_subset_right ((tsupport_rbump_subset hδ).trans hball))
    filter_upwards [hchar s (t • ψ) hts, hHull] with x hcx hh
    have hsubA : Metric.closedBall z δ ⊆ A x := fun w hw =>
      ⟨hsubH hw, fun hm => hsubOut hw (hh _ (min_le_right _ _) hm)⟩
    have hharm_cp : Harmonic (A x)
        (fun w => coupProc q o.word.ρL o.word.ρR W VL VR w (min s (cap x)) x) :=
      InteractingSLE.Sec7.SideHeight.harmonicOnNhd_couplingMean (continuous_wpath hWc x)
        (min s (cap x)).2 (isBoundedHarmonicExtension_meanExt q o.word.ρL o.word.ρR _ _ _).1
    have hint := integral_mul_harmBumpH_eq (hA_op x) hharm_cp hδ hsubH hsubA
    have hint_eq : ∫ w, coupProc q o.word.ρL o.word.ρR W VL VR w (min s (cap x)) x *
        ((t • ψ : HTest) : ℂ → ℝ) w =
          t * coupProc q o.word.ρL o.word.ρR W VL VR z (min s (cap x)) x := by
      rw [← hint, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        change _ * (t * (ψ : ℂ → ℝ) w) = _
        ring
    have hcov_eq : greenCov (A x) ⇑(t • ψ : HTest) ⇑(t • ψ : HTest) =
        t ^ 2 * greenCov (A x) ψ ψ := by
      calc
        _ = t * greenCov (A x) ψ ⇑(t • ψ : HTest) :=
          InteractingSLE.LocalExt.zeroGFFTestCov_smul_left (hA_op x) diff_subset t (t • ψ) ψ
        _ = t * (t * greenCov (A x) ψ ψ) := congrArg (t * ·)
          (InteractingSLE.LocalExt.zeroGFFTestCov_smul_right (hA_op x) diff_subset t ψ ψ)
        _ = _ := by ring
    have hsmul_f : (fun y : DiskPair => cis (F y (t • ψ))) =
        fun y => cis (t * F y ψ) := funext fun y => by rw [map_smul, smul_eq_mul]
    rw [← hsmul_f, hcx, hint_eq]
    exact congrArg (charGaussian _) hcov_eq
  have hXc : ∀ᵐ x ∂Q, Continuous fun s =>
      coupProc q o.word.ρL o.word.ρR W VL VR z (min s (cap x)) x := by
    filter_upwards [hHull] with x hx
    have hzD : z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (wpath W x) (cap x) :=
      ⟨hzH, fun hm => (not_le.2 hzR) (mem_closedBall_zero_iff.1 (hx _ le_rfl hm))⟩
    have hnot_sw : (cap x : WithTop ℝ≥0) <
        (QuantumZipper.swallowTime (wpath W x) z : WithTop ℝ≥0) := by
      have hnot : ¬ QuantumZipper.swallowTime (wpath W x) z ≤ ENNReal.ofReal (cap x : ℝ) :=
        fun h => hzD.2 ⟨hzH, h⟩
      rwa [not_le, ENNReal.ofReal_coe_nnreal] at hnot
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hlt : ((min s (cap x) : ℝ≥0) : WithTop ℝ≥0) <
        (QuantumZipper.swallowTime (wpath W x) z : WithTop ℝ≥0) :=
      (WithTop.coe_le_coe.2 (min_le_right _ _)).trans_lt hnot_sw
    have hc : ContinuousAt (fun u : ℝ≥0 => min u (cap x)) s :=
      (continuous_id.min continuous_const).continuousAt
    exact ContinuousAt.comp (f := fun u : ℝ≥0 => min u (cap x)) (x := s)
      (continuousAt_coupProc hWc hVLc hVRc hordL hordR hzH x hlt) hc
  exact exists_continuous_martingale_of_condExp 𝓕 hcomplete _ _ hXc hce_eq

end IGBlueprint.Lib.N25_6
