import IGBlueprint.Lib.N13_1FinChr
import IGBlueprint.Lib.N5_4FinTrace
import IGBlueprint.Lib.N8_2FinOrg
import InteractingSLE.Spec.ZhanGT4.D9Upper

/-!
# Node 13.4: the slit chart of a small stub

`collapse`: if a stub stays in a small ball around `0`, then its slit chart is close to the identity on the closed
half-plane, after a dilation. The bound comes from the driver of the stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open QuantumZipper (H Hbar revMap revHull fwdHull)

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value pole_mem pt_zero_mem aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **The boundary extension of a small arc is close to the identity.** -/
theorem ext_near {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = 0)
    (hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H) {δ : ℝ} (hδ : 0 < δ) (hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖γ u‖ ≤ δ) :
    ∃ F : ℂ → ℂ, ContinuousOn F Hbar ∧ BijOn F H (H \ γ '' Ioc 0 1) ∧ DifferentiableOn ℂ F H ∧
      Tendsto F (cobounded ℂ ⊓ 𝓟 Hbar) (cobounded ℂ) ∧ F 0 = γ 1 ∧ ∀ z ∈ Hbar, ‖F z - z‖ ≤ 176 * δ := by
  obtain ⟨W, hW, hW0, σ, hσ0, hσm, -, hσ, -⟩ :=
    InteractingSLE.WangWu.exists_trace_of_simple one_pos hc hi h0 hH (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hT : 0 < σ 1 := by
    rw [← hσ0]
    exact hσm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  set T := σ 1 with hTd
  have hK0 : fwdHull W T = γ '' Ioc 0 1 := hσ 1 (right_mem_Icc.2 zero_le_one)
  have hKb : fwdHull W T ⊆ Metric.closedBall ((0 : ℝ) : ℂ) δ := by
    rw [hK0]
    rintro _ ⟨u, hu, rfl⟩
    rw [Complex.ofReal_zero, mem_closedBall_zero_iff]
    exact hb u ⟨hu.1.le, hu.2⟩
  have hT2 : 2 * T ≤ δ ^ 2 := by
    refine QuantumZipper.TipXE.two_mul_le_sq_of_fwdHull_subset hW hW0 hT.le hδ ?_
    simpa using hKb
  have hWb : ∀ s ∈ Icc 0 T, |W s| ≤ 7 * δ := fun s hs => by
    have := InteractingSLE.ZhanGT4.abs_driver_sub_le hW hT.le hδ hKb (by rw [hW0]; simpa using hδ.le) hs
    simpa using this
  set V := QuantumZipper.ArcDriver.trev W T with hV
  have hVc : Continuous V := QuantumZipper.ArcDriver.continuous_trev hW T
  have hV0 : V 0 = 0 := QuantumZipper.ArcDriver.trev_zero W T
  have hVb : ∀ s ∈ Icc 0 T, |V s| ≤ 14 * δ := fun s hs => by
    have h1 := hWb (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 := hWb T ⟨hT.le, le_rfl⟩
    show |W (T - s) - W T| ≤ _
    exact (abs_sub _ _).trans (by linarith)
  have hK : revHull V T = γ '' Ioc 0 1 := by
    rw [hV, QuantumZipper.ArcDriver.revHull_trev hW hW0 hT]; exact hK0
  have hγ0 : (γ 0).im = 0 := by rw [h0]; rfl
  obtain ⟨F, hF⟩ := QuantumZipper.CaraR.extExists V hVc hV0 T hT γ hc hi hγ0 hH hK
  have htip := QuantumZipper.CaraR.revExt_zero_eq_tip QuantumZipper.CaraR.extExists hVc hV0 hT hc hi hγ0 hH hK hF
  have hb' := QuantumZipper.CaraR.bijOn_revMap_revHull hVc hT.le
  have hd := QuantumZipper.differentiableOn_revMap V hVc hT.le
  have hsq : Real.sqrt T ≤ δ := Real.sqrt_le_iff.2 ⟨hδ.le, by nlinarith⟩
  have hnear : ∀ z ∈ H, ‖F z - z‖ ≤ 176 * δ := fun z hz => by
    rw [hF.eqOn hz]
    refine (QuantumZipper.CoreArc.norm_revMap_sub_le hVc hV0 hT hVb hz).trans ?_
    nlinarith
  have hcl : closure H = Hbar := Complex.closure_setOfPred_lt_im 0
  have hnear' : ∀ z ∈ Hbar, ‖F z - z‖ ≤ 176 * δ := fun z hz => by
    have h5 : z ∈ closure H := by rw [hcl]; exact hz
    have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h5
    have h6 : Tendsto (fun w => ‖F w - w‖) (𝓝[H] z) (𝓝 ‖F z - z‖) :=
      (((hF.cont z hz).mono fun w hw => le_of_lt (show (0 : ℝ) < w.im from hw)).tendsto.sub
        (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
    exact le_of_tendsto h6 (eventually_nhdsWithin_of_forall hnear)
  refine ⟨F, hF.cont, ?_, hd.congr hF.eqOn, ?_, htip, hnear'⟩
  · rw [← hK]; exact hb'.congr hF.eqOn.symm
  · rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
    intro M
    rw [eventually_inf_principal]
    have h4 := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_ge_atTop (M + 176 * δ))
    filter_upwards [h4] with z hz hzH
    have h1 := hnear' z hzH
    have h2 := norm_sub_norm_le z (F z)
    rw [norm_sub_rev] at h2
    linarith

/-- **The slit chart of a small stub is close to the identity.** -/
theorem collapse {a : Curve} (ha : Stub a) {δ : ℝ} (hδ : 0 < δ) (hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖value (a.run u)‖ ≤ δ) :
    ∃ g r, Slit a g r ∧ ∀ z ∈ Hbar, ∃ w, g (pt z) = pt w ∧ ‖w - z‖ ≤ 176 * δ := by
  set γ : ℝ → ℂ := fun u => value (a.run u) with hγ
  have hc : ContinuousOn γ (Icc 0 1) := by
    intro u hu
    have h1 : Tendsto a.run (𝓝[Icc 0 1] u) (𝓝 (pt (γ u))) := by
      rw [ha.pt_val hu]
      exact ((N17_2Window.continuous_run a).tendsto u).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v => pt (γ v)) (𝓝[Icc 0 1] u) (𝓝 (pt (γ u))) :=
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (ha.pt_val hv).symm)
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2
  have hi : InjOn γ (Icc 0 1) := fun u hu v hv e => by
    refine ha.simple hu hv ?_
    rw [← ha.pt_val hu, ← ha.pt_val hv]
    exact congrArg pt e
  have h0 : γ 0 = 0 := by
    show value a.start = 0
    rw [ha.start]; rfl
  have hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H := fun u hu => by
    have := ha.sub ⟨u, hu, rfl⟩
    rw [← ha.pt_val ⟨hu.1.le, hu.2⟩] at this
    exact mem_half.1 this
  obtain ⟨F, f1, f2, f3, f4, f5, f6⟩ := ext_near hc hi h0 hH hδ hb
  set f := atInfinity F with hf
  have hfi : f pole = pole := rfl
  have hcont : ContinuousOn f (closure half) := lift_cont f1 f4
  have hbij : BijOn f half (half \ a.trace) := by
    rw [ha.diff_eq]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨F z, f2.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      exact congrArg pt (f2.injOn hz hw (pt_injective e))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := f2.surjOn hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, congrArg pt e⟩
  have hreg : IsRegion (half \ a.trace) := by
    refine ⟨N1_1.isOpen_half.sdiff (Stub.closed a), ?_⟩
    rw [← hbij.image_eq]
    exact N1_2.isRegion_half.2.image f (hcont.mono subset_closure)
  have hch : ChordChart f (half \ a.trace) a.finish pole := by
    refine ⟨⟨⟨N1_2.isRegion_half, hreg, hbij, hcont.mono subset_closure, fun z hz _ => ?_⟩, hcont⟩, ?_, hfi⟩
    · exact (f3 z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))
    · show pt (F 0) = a.finish
      rw [f5]
      exact ha.pt_val ⟨zero_le_one, le_rfl⟩
  obtain ⟨r, hs⟩ := Slit.of_chart ha hch
  exact ⟨f, r, hs, fun z hz => ⟨F z, rfl, f6 z hz⟩⟩

/-- The same in the spherical distance. -/
theorem near_dist {g : SphereMap} {η : ℝ} (hη : 0 ≤ η) (hp : g pole = pole)
    (h : ∀ z ∈ Hbar, ∃ w, g (pt z) = pt w ∧ ‖w - z‖ ≤ η) {p : Sph} (hpc : p ∈ closure half) :
    dist (g p) p ≤ Real.pi * η := by
  rcases N1_1.mem_cl_cases hpc with rfl | ⟨z, hz, rfl⟩
  · rw [hp, _root_.dist_self]; exact mul_nonneg Real.pi_pos.le hη
  · obtain ⟨w, e, hw⟩ := h z hz
    rw [e]
    exact (N8_2Fin.dist_pt_le w z).trans (mul_le_mul_of_nonneg_left hw Real.pi_pos.le)

end IGBlueprint.Lib.N13_4Fin
