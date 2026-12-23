import IGBlueprint.Lib.N80_5FinGrfUa
import IGBlueprint.Lib.N80_5FinGrfSa
import IGBlueprint.Lib.N24_3ActualPocketBanks
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N22_1FinCongr

/-!
# Node 80.5: the filled trace of a ray as a hull

* `hullOf e p s`: the complement of the exterior, with `extMean`.
* `hullOf_grounded`: `groundedE` is `grounded` for this hull. `hullOf_good`: the hull has `seamGood`.
* `green_fill`: for tests in the exterior the Green covariances off the trace and off the hull agree.
* `groundedE_of_grounded`: `grounded` gives `groundedE`; so every exit law has `ExteriorPrescriptionE`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 N21_3 N22_1 N30_2ExteriorCutoff N22_1.HullForm QuantumZipper
open scoped Real ENNReal

/-- `exists_exterior_mean_energy` (`N22_1ExteriorMeanCut`) for the filled trace. -/
theorem exists_extMean_energy {e : PlaneRay} {s : ℝ} (p : Seed)
    (hKt : IsCompact (e.trace s)) (hK : IsCompact (e.exterior s)ᶜ) (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hb : Harmonic (e.exterior s) (e.extMean p s)) {O : Window} (hO : Bornology.IsBounded (points O))
    (hKO : (e.exterior s)ᶜ⊆points O) :
    ∃ f : ℂ→ℝ,smooth f ∧ tsupport f⊆e.exterior s ∧
      EqOn f (e.extMean p s) (points O)ᶜ ∧
      (∃ C : ℝ,0≤C ∧ ∀ z,|f z|≤C) ∧ Integrable (fun z=>‖fderiv ℝ f z‖^2) := by
  obtain ⟨χ⟩ := exists_exterior_cutoff hK O.isOpen hKO
  let f := fun z=>χ.ψ z*e.extMean p s z
  have hfsup : tsupport f⊆e.exterior s := by
    exact tsupport_mul_subset_left.trans (χ.supported.trans (compl_subset_comm.1 (χ.inside.trans interior_subset)))
  have hfs : smooth f := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z∈tsupport χ.ψ
    · have hzo : z∈e.exterior s := (χ.supported.trans (compl_subset_comm.1 (χ.inside.trans interior_subset))) hz
      exact χ.smooth.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hb z hzo)).contDiffAt)
    · have he : f=ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ.ψ).isOpen_compl.mem_nhds hz] with w hw
        simp [f,image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hfo : EqOn f (e.extMean p s) (points O)ᶜ := by
    intro z hz
    simp [f,χ.outside hz]
  obtain ⟨R0,hR0⟩ := hKt.isBounded.subset_closedBall (0:ℂ)
  let R1 := max R0 1
  have hR1 : 0<R1 := zero_lt_one.trans_le (le_max_right _ _)
  have hR1K : e.trace s⊆closedBall (0:ℂ) R1 := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  let V : Window := ⟨ball 0 (R1⁻¹/2),isOpen_ball⟩
  let W : Window := ⟨recipChart (e.inv s) '' ball 0 1,isOpen_recipImage hf⟩
  have hV : insideCompactly V W := by
    have he : closure (points V)=closedBall 0 (R1⁻¹/2) := closure_ball (0:ℂ) (by positivity : R1⁻¹/2≠0)
    unfold insideCompactly
    rw [he]
    exact ⟨isCompact_closedBall _ _,(closedBall_subset_ball (by linarith [inv_pos.2 hR1] : R1⁻¹/2<R1⁻¹)).trans (recipBall_of_trace_subset hR1 hR1K hf)⟩
  obtain ⟨g,hg,hgEq⟩ := N25_2.exists_cutoff hV.1 hV.2 (harmonicOnNhd_meanRecip hf p)
  obtain ⟨R2,hR2⟩ := hO.subset_closedBall (0:ℂ)
  let R := max (max R2 (2*R1)) 1
  have hR : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  have hR2' : R2≤R := (le_max_left _ _).trans (le_max_left _ _)
  have hR1' : 2*R1≤R := (le_max_right _ _).trans (le_max_left _ _)
  have hG (z : ℂ) (hz : R<‖z‖) : f z=g z⁻¹ := by
    have hz0 : z≠0 := by intro h;rw [h,norm_zero] at hz;linarith
    have hzo : z∈(points O)ᶜ := fun h=>not_lt_of_ge ((mem_closedBall_zero_iff.1 (hR2 h)).trans hR2') hz
    have hzV : z⁻¹∈points V := by
      change z⁻¹∈ball 0 (R1⁻¹/2)
      rw [mem_ball_zero_iff,norm_inv,show R1⁻¹/2=(2*R1)⁻¹ by field_simp]
      exact (inv_lt_inv₀ (norm_pos_iff.2 hz0) (by positivity : 0<2*R1)).2 (hR1'.trans_lt hz)
    have hzW : z⁻¹∈points W := hV.2 (subset_closure hzV)
    rw [hfo hzo,hgEq _ hzV]
    simpa [Function.comp_apply,inv_inv] using extMean_inv_eq hf p hzW (inv_ne_zero hz0)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hfs.continuous.continuousOn
  obtain ⟨A,hA⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  let C := max (max A B) 0
  refine ⟨f,hfs,hfsup,hfo,⟨C,le_max_right _ _,?_⟩,integrable_gradient_sq_of_reciprocal hfs hg.1 hg.2.1 hR hG⟩
  intro z
  rw [←Real.norm_eq_abs]
  by_cases hz : ‖z‖≤R
  · exact (hB z (mem_closedBall_zero_iff.2 hz)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [hG z (lt_of_not_ge hz)]
    exact (hA _).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem recip_of {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) : reciprocalDisk (e.trace s) s (e.inv s) :=
  (he.2.2.2 s le_rfl).2.1.1

theorem trace_compact {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) : IsCompact (e.trace s) :=
  by
  obtain ⟨a, ha⟩ := (he.1.eventually (ball_mem_nhds (0 : ℂ) one_pos)).exists_forall_of_atBot
  have h1 : IsCompact (e.η '' Icc a s) := isCompact_Icc.image_of_continuousOn (he.2.2.1.mono fun _ h => h.2)
  have h2 : Bornology.IsBounded (insert (0 : ℂ) (e.η '' Icc a s) ∪ ball 0 1) := (h1.isBounded.insert 0).union isBounded_ball
  refine isCompact_of_isClosed_isBounded (isClosed_trace e s he.1 he.2.2.1) (h2.subset ?_)
  rintro z (rfl | ⟨t, ht, rfl⟩)
  · exact Or.inl (mem_insert _ _)
  · rcases le_total t a with h | h
    · exact Or.inr (ha t h)
    · exact Or.inl (mem_insert_of_mem _ ⟨t, ⟨h, ht⟩, rfl⟩)

theorem exterior_open {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) : IsOpen (e.exterior s) :=
  (recip_of he).1.1.2.1.1.preimage OnePoint.continuous_coe

theorem exterior_sub (e : PlaneRay) (s : ℝ) : e.exterior s ⊆ (e.trace s)ᶜ := fun z hz hK =>
  unboundedComp_subset _ hz ⟨z, hK, rfl⟩

theorem fill_compact {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) : IsCompact (e.exterior s)ᶜ := by
  obtain ⟨R, hR⟩ := (trace_compact he).isBounded.subset_closedBall (0 : ℂ)
  have hR0 : 0 ≤ R := by simpa using hR (show (0 : ℂ) ∈ e.trace s from mem_insert _ _)
  have hc : IsPreconnected (closedBall (0 : ℂ) R)ᶜ :=
    N74_1Cross.isPreconnected_compl_closedBall 0 hR0
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (exterior_open he).isClosed_compl
    (compl_subset_comm.1 (N22_1.Ext.compl_subset_exterior (isCompact_closedBall 0 R) hc hR))

/-- The filled trace with the exterior mean. -/
def hullOf (e : PlaneRay) (p : Seed) (s : ℝ) : Hull := ⟨(e.exterior s)ᶜ, e.extMean p s⟩

theorem hullOf_outside (e : PlaneRay) (p : Seed) (s : ℝ) : (hullOf e p s).outside s = e.exterior s := compl_compl _

theorem hullOf_banks {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) (p : Seed) : (hullOf e p s).hasBanks p s := by
  refine ⟨?_, trivial⟩
  rw [hullOf_outside]
  exact N24_3.actual_exterior_mean_harmonic (recip_of he) p

theorem hullOf_grounded {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) {p : Seed} {U : Window} {m : ℂ → ℝ} {M : Fld U}
    (h : groundedE e p m s M) : (hullOf e p s).grounded p m s M := by
  refine ⟨hullOf_banks he p, fun ψ hψ φ hφ => ?_⟩
  have hs : points U \ (hullOf e p s).trace s = points U ∩ e.exterior s := Set.sdiff_compl
  rw [hs] at hφ ⊢
  refine (h ψ hψ φ hφ).trans ?_
  unfold groundVal srcE Hull.sourceTerm
  rw [hullOf_outside]
  rfl

theorem hullOf_good {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) (p : Seed) : (hullOf e p s).seamGood p s := by
  refine ⟨(exterior_open he).isClosed_compl, ?_, fun O hO hKO => ?_⟩
  · refine InteractingSLE.GFF.zbAdmissible_mono ?_ (trace_zbAdmissible_to he)
    show (hullOf e p s).outside s ⊆ (e.trace s)ᶜ
    rw [hullOf_outside]
    exact exterior_sub e s
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_extMean_energy p (trace_compact he) (fill_compact he) (recip_of he)
      (N24_3.actual_exterior_mean_harmonic (recip_of he) p) hO hKO
    exact ⟨f, h1, by rw [hullOf_outside]; exact h2, h3, h4, h5⟩

/-- `N21_3.zeroGFFTestCov_eq_of_isClopen_general` for two tests. -/
theorem green_clopen {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V) (hVC : IsOpen (V \ C)) {φ ψ : ℂ → ℝ}
    (hφ : ∀ z ∉ C, φ z = 0) (hψ : ∀ z ∉ C, ψ z = 0) : greenCov V φ ψ = greenCov C φ ψ := by
  have hz : ∀ {g : ℂ → ℝ}, (∀ z ∉ C, g z = 0) → testMeasPos g Cᶜ = 0 ∧ testMeasNeg g Cᶜ = 0 := fun {g} hg =>
    ⟨withDensity_ofReal_compl_eq_zero hC hg,
      withDensity_ofReal_compl_eq_zero hC (g := fun z => -g z) fun z h => by simp [hg z h]⟩
  show zeroGFFTestCov V φ ψ = zeroGFFTestCov C φ ψ
  unfold zeroGFFTestCov
  rw [dualCov_eq_of_isClopen hC hCV hVC (hz hφ).1 (hz hψ).1, dualCov_eq_of_isClopen hC hCV hVC (hz hφ).1 (hz hψ).2,
    dualCov_eq_of_isClopen hC hCV hVC (hz hφ).2 (hz hψ).1, dualCov_eq_of_isClopen hC hCV hVC (hz hφ).2 (hz hψ).2]

theorem green_fill {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) (U : Window) {φ ψ : ℂ → ℝ}
    (hφ : ∀ z ∉ points U ∩ e.exterior s, φ z = 0) (hψ : ∀ z ∉ points U ∩ e.exterior s, ψ z = 0) :
    greenCov (points U \ e.trace s) φ ψ = greenCov (points U ∩ e.exterior s) φ ψ := by
  refine green_clopen (V := points U \ e.trace s) (C := points U ∩ e.exterior s) (U.isOpen.inter (exterior_open he))
    (fun z hz => ⟨hz.1, exterior_sub e s hz.2⟩) ?_ hφ hψ
  have h1 := isOpen_compl_diff_planePart (trace_compact he).isClosed (recip_of he).1.1.2.1.1
  have h2 : (points U \ e.trace s) \ (points U ∩ e.exterior s) = points U ∩ ((e.trace s)ᶜ \ e.exterior s) := by
    ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
  rw [h2]
  exact U.isOpen.inter h1

theorem green_fill_plane {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) {φ : ℂ → ℝ} (hφ : ∀ z ∉ e.exterior s, φ z = 0) :
    greenCov (e.outside s) φ φ = greenCov (e.exterior s) φ φ :=
  green_clopen (exterior_open he) (exterior_sub e s)
    (isOpen_compl_diff_planePart (trace_compact he).isClosed (recip_of he).1.1.2.1.1) hφ hφ

/-- The grounded mean of node 22.1 has the exterior values. -/
theorem groundedE_of_grounded {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) {p : Seed} {U : Window} {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) {M : Fld U} (h : e.grounded p m s M) : groundedE e p m s M := by
  intro ψ hψ φ hφ
  obtain ⟨hψs, hψc, hψU, N, hN, hKN, hone⟩ := hψ
  have hsub : e.trace s ⊆ N := fun z hz => hKN fun hx => exterior_sub e s hx hz
  have h1 := h.2 ψ ⟨hψs, hψc, hψU, N, hN, hsub, hone⟩ φ fun z hz => ⟨(hφ hz).1, exterior_sub e s (hφ hz).2⟩
  have hmean : ∀ z ∈ e.exterior s, e.mean p s z = e.extMean p s z := fun z hz => if_pos hz
  have hsrc : e.sourceTerm p s m ψ = srcE e p s m ψ := by
    funext z
    unfold PlaneRay.sourceTerm srcE
    by_cases hz : z ∈ e.exterior s
    · rw [indicator_of_mem (show z ∈ e.outside s from exterior_sub e s hz), indicator_of_mem hz]
      have hEq : ψ * (e.mean p s - m) =ᶠ[𝓝 z] ψ * (e.extMean p s - m) := by
        filter_upwards [(exterior_open he).mem_nhds hz] with w hw
        simp only [Pi.mul_apply, Pi.sub_apply, hmean w hw]
      exact congrArg Neg.neg (N22_1Fin.negLap_congr hEq)
    · rw [indicator_of_notMem hz]
      by_cases ho : z ∈ e.outside s
      · rw [indicator_of_mem ho]
        have hzN : z ∈ N := hKN hz
        have hzU : z ∈ points U := by
          by_contra hu
          have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hu (hψU h')
          exact one_ne_zero ((hone hzN).symm.trans h0)
        have hEq : ψ * (e.mean p s - m) =ᶠ[𝓝 z] fun w => e.mean p s w - m w := by
          filter_upwards [hN.mem_nhds hzN] with w hw
          simp only [Pi.mul_apply, Pi.sub_apply, hone hw, one_mul]
        have hh : InnerProductSpace.HarmonicAt (ψ * (e.mean p s - m)) z :=
          (InnerProductSpace.harmonicAt_congr_nhds hEq).2 ((h.1.1 z ho).sub (hm z hzU))
        rw [negLap_eq_at hh.1, hh.2.eq_of_nhds]
        simp
      · exact indicator_of_notMem ho _
  have hφ0 : ∀ z ∉ points U ∩ e.exterior s, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h' => hz (hφ h')
  rw [h1, hsrc]
  unfold groundVal
  congr 1
  · unfold against
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (m + ψ * (e.mean p s - m)) z * φ z = (m + ψ * (e.extMean p s - m)) z * φ z
    by_cases hz : z ∈ points U ∩ e.exterior s
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hmean z hz.2]
    · rw [hφ0 z hz, mul_zero, mul_zero]
  · refine green_fill he U (fun z hz => ?_) hφ0
    by_cases hx : z ∈ e.exterior s
    · unfold srcE
      rw [indicator_of_mem hx]
      have hu : z ∉ tsupport ψ := fun h' => hz ⟨hψU h', hx⟩
      have hEq : ψ * (e.extMean p s - m) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hu] with w hw
        simp only [Pi.mul_apply, hw, Pi.zero_apply, zero_mul]
      have hh : InnerProductSpace.HarmonicAt (ψ * (e.extMean p s - m)) z :=
        (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 0)
      rw [negLap_eq_at hh.1, hh.2.eq_of_nhds]
      simp
    · exact indicator_of_notMem hx _

/-- Every exit law of node 22.1 has the exterior form: the new text is weaker than the old ones. -/
theorem exteriorE_of_exit (p : Seed) {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    (hm : Harmonic (points U) m) (h : ExitPrescription p m V J) : ExteriorPrescriptionE p m V J := by
  refine ⟨h.1, h.2.1, fun τ hτ => ?_⟩
  obtain ⟨M, hM, hG⟩ := h.2.2 τ hτ
  refine ⟨M, ?_, fun φ => (hG.2.2 φ).mono fun ω hω _ => hω⟩
  filter_upwards [hM, h.2.1, hτ.2] with x h1 h2 h3
  exact groundedE_of_grounded (N30_1PastGeometry.geometricTo_mono h2.2.1.1 h3) hm h1

end IGBlueprint.Lib.N80_5FinGrf

end
