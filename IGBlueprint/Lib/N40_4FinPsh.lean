import IGBlueprint.Lib.N24_3FinSrc
import IGBlueprint.Lib.N22_1FinDict
import IGBlueprint.Lib.N39_3FinIso
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N30_2PlateProjection

/-!
# Node 40.4: functions of finite energy under a conformal map

`push_fun`, `pull_fun`: a smooth function with compact support is carried by a conformal map. `lap_push`: the test `P (-Δ g)` of
the pulled field is `-Δ u` for `g = u ∘ f`. `energy_push`: the energies agree. `dense_pull`: a countable family of the plane gives
functions `u ∘ f` which are dense in energy.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N22_1Fin (lapT en_eq_grad En ngl)
open SmallGammaGeodesics.CC (isOpen_image_conf hasDerivAt_leftInv)

variable {V : Window} {f : ℂ → ℂ}

local notation "sm" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem lapT_eq {U : Opens ℂ} (g : zsSub (U : Set ℂ)) (z : ℂ) : lapT g z = negLap g.1 z := by
  rw [← N30_2PlateProjection.cmTestOn_eq_negLap]; rfl

/-- **The energy as an integral against the Laplacian.** -/
theorem energy_eq {U : Opens ℂ} (g : zsSub (U : Set ℂ)) : gradEnergy g.1 = ∫ z, g.1 z * negLap g.1 z := by
  obtain ⟨R, hR⟩ := g.2.2.1.isCompact.isBounded.subset_ball 0
  let B : Window := ⟨ball 0 (max R 1), isOpen_ball⟩
  have hB : ZBAdmissible B := zbAdmissible_of_isBounded isBounded_ball
  have hne : (points B).Nonempty := ⟨0, mem_ball_self (lt_max_of_lt_right one_pos)⟩
  let g' : zsSub (B : Set ℂ) := ⟨g.1, g.2.1, g.2.2.1, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have h1 := N39_3Fin.rz_inner hB hne (cmTestOn g') g'
  rw [N39_3Fin.rz_cm hB, real_inner_self_eq_norm_sq, ngl, en_eq_grad g'.2] at h1
  rw [show gradEnergy g.1 = gradEnergy g'.1 from rfl, h1]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    show g.1 z * cmTestOn g' z = _
    rw [N30_2PlateProjection.cmTestOn_eq_negLap])

theorem smooth_at {A : Set ℂ} (hA : IsOpen A) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h A) {z : ℂ} (hz : z ∈ A) : ContDiffAt ℝ sm h z :=
  ((hd.analyticAt (hA.mem_nhds hz)).contDiffAt (n := sm)).restrict_scalars ℝ

/-- **A function is carried forward.** -/
theorem push_fun (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (g : zsSub (V : Set ℂ)) :
    ∃ u : zsSub ((⊤ : Opens ℂ) : Set ℂ), (∀ z ∈ points V, u.1 (f z) = g.1 z) ∧ tsupport u.1 ⊆ f '' points V := by
  classical
  have hW := isOpen_image_conf V.isOpen hd hi
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  set h := Function.invFunOn f (points V) with hh
  have hdh : DifferentiableOn ℂ h (f '' points V) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩).differentiableAt.differentiableWithinAt
  set u : ℂ → ℝ := (f '' points V).indicator fun y => g.1 (h y) with hu
  have hS : IsCompact (f '' tsupport g.1) := g.2.2.1.isCompact.image_of_continuousOn (hd.continuousOn.mono g.2.2.2)
  have h0 : Function.support u ⊆ f '' tsupport g.1 := by
    intro y hy
    have hyW : y ∈ f '' points V := by
      by_contra hn; exact hy (indicator_of_notMem hn _)
    obtain ⟨z, hz, rfl⟩ := hyW
    refine ⟨z, subset_tsupport _ fun h1 => hy ?_, rfl⟩
    rw [hu, indicator_of_mem (mem_image_of_mem f hz), hinv z hz, h1]
  have hts : tsupport u ⊆ f '' tsupport g.1 := closure_minimal h0 hS.isClosed
  refine ⟨⟨u, ?_, hS.of_isClosed_subset (isClosed_tsupport _) hts, fun _ _ => trivial⟩, fun z hz => ?_, hts.trans (image_mono g.2.2.2)⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport u
    · have hyW := image_mono g.2.2.2 (hts hy)
      have e : u =ᶠ[𝓝 y] fun y => g.1 (h y) := by
        filter_upwards [hW.mem_nhds hyW] with w hw
        exact indicator_of_mem hw _
      exact (g.2.1.contDiffAt.comp y (smooth_at hW hdh hyW)).congr_of_eventuallyEq e
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hy)
  · show u (f z) = _
    rw [hu, indicator_of_mem (mem_image_of_mem f hz), hinv z hz]

/-- **A function is carried back.** -/
theorem pull_fun (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (u : zsSub ((⊤ : Opens ℂ) : Set ℂ))
    (hu : tsupport u.1 ⊆ f '' points V) : ∃ g : zsSub (V : Set ℂ), ∀ z ∈ points V, g.1 z = u.1 (f z) := by
  have hW := isOpen_image_conf V.isOpen hd hi
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  set h := Function.invFunOn f (points V) with hh
  have hdh : DifferentiableOn ℂ h (f '' points V) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩).differentiableAt.differentiableWithinAt
  have hih : InjOn h (f '' points V) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [hinv z hz, hinv w hw] at e; rw [e]
  have him : h '' (f '' points V) = points V := by
    rw [image_image]
    exact (image_congr hinv).trans (image_id' _)
  let W : Window := ⟨f '' points V, hW⟩
  obtain ⟨g, h1, h2⟩ := push_fun (V := W) (f := h) hdh hih ⟨u.1, u.2.1, u.2.2.1, hu⟩
  refine ⟨⟨g.1, g.2.1, g.2.2.1, h2.trans_eq him⟩, fun z hz => ?_⟩
  have h3 := h1 (f z) ⟨z, hz, rfl⟩
  rwa [hinv z hz] at h3

/-- The function `g` on `V` is `u ∘ f`. -/
structure Pulled (f : ℂ → ℂ) (V : Window) (g : zsSub (V : Set ℂ)) (u : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : Prop where
  eq : ∀ z ∈ points V, g.1 z = u.1 (f z)
  sub : tsupport u.1 ⊆ f '' points V

section
variable {g : zsSub (V : Set ℂ)} {u : zsSub ((⊤ : Opens ℂ) : Set ℂ)}

theorem Pulled.lap (h : Pulled f V g u) (hd : DifferentiableOn ℂ f (points V)) {z : ℂ} (hz : z ∈ points V) :
    negLap g.1 z = ‖deriv f z‖ ^ 2 * negLap u.1 (f z) := by
  have e : g.1 =ᶠ[𝓝 z] fun x => u.1 (f x) := by
    filter_upwards [V.isOpen.mem_nhds hz] with x hx using h.eq x hx
  rw [N22_1Fin.negLap_congr e]
  exact N24_3Fin.negLap_comp (A := ⊤) V.isOpen (fun z _ => u.2.1.contDiffAt) hd hz trivial

/-- **The test of the pulled field.** -/
theorem Pulled.push (h : Pulled f V g u) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) {φ : Test ⊤}
    (h1 : tsupport (φ : ℂ → ℝ) ⊆ f '' points V) (h2 : ∀ z ∈ points V, φ (f z) * ‖deriv f z‖ ^ 2 = cmTestOn g z) :
    φ = lapT u := by
  refine DFunLike.ext _ _ fun y => ?_
  by_cases hy : y ∈ f '' points V
  · obtain ⟨z, hz, rfl⟩ := hy
    have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
    refine mul_right_cancel₀ hn ?_
    rw [h2 z hz, N30_2PlateProjection.cmTestOn_eq_negLap, h.lap hd hz, mul_comm]
    congr 1; exact (lapT_eq u _).symm
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hy (h1 h')]
    exact (image_eq_zero_of_notMem_tsupport fun h' => hy (h.sub (N22_1Fin.lapT_tsupport u h'))).symm

/-- **The energies agree.** -/
theorem Pulled.energy (h : Pulled f V g u) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) :
    gradEnergy g.1 = gradEnergy u.1 := by
  obtain ⟨P, p1, -, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤) (b := fun _ => 0) hd hi (fun _ _ => trivial) continuousOn_const
  have e := h.push hd hi (p1 (cmTestOn g)) (p4 (cmTestOn g))
  have h1 := p3 u.1 (cmTestOn g)
  rw [energy_eq, energy_eq]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show g.1 z * negLap g.1 z = u.1 (f z) * cmTestOn g z
    rw [N30_2PlateProjection.cmTestOn_eq_negLap]
    by_cases hz : z ∈ points V
    · rw [h.eq z hz]
    · rw [← N30_2PlateProjection.cmTestOn_eq_negLap,
        show cmTestOn g z = 0 from image_eq_zero_of_notMem_tsupport fun h' => hz ((cmTestOn g).tsupport_subset h'), mul_zero, mul_zero]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show u.1 z * P (cmTestOn g) z = _
    rw [e]; exact congrArg _ (lapT_eq u z)
end

/-- **A family of the plane is dense in energy in each conformal copy.** -/
theorem dense_pull {F : ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ)}
    (hF : ∀ (A : Opens ℂ), A ≤ ⊤ → ∀ (f : zsSub (A : Set ℂ)) (ε : ℝ), 0 < ε →
      ∃ᶠ j in atTop, ∃ h : (F j).1 ∈ zeroSpace (A : Set ℂ), ‖gradLin A f - gradLin A ⟨(F j).1, h⟩‖ < ε)
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (g₀ : zsSub (V : Set ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (g : zsSub (V : Set ℂ)), Pulled f V g (F j) ∧ ‖gradLin V g₀ - gradLin V g‖ < ε := by
  let W : Window := ⟨f '' points V, isOpen_image_conf V.isOpen hd hi⟩
  obtain ⟨u₀, h1, h2⟩ := push_fun hd hi g₀
  let u₁ : zsSub (W : Set ℂ) := ⟨u₀.1, u₀.2.1, u₀.2.2.1, h2⟩
  obtain ⟨j, hj, hlt⟩ := (hF W le_top u₁ ε hε).exists
  obtain ⟨g, hg⟩ := pull_fun hd hi (F j) hj.2.2
  refine ⟨j, g, ⟨hg, hj.2.2⟩, ?_⟩
  have hp : Pulled f V (g₀ - g) (u₀ - F j) := by
    refine ⟨fun z hz => ?_, (tsupport_sub _ _).trans (union_subset h2 hj.2.2)⟩
    show g₀.1 z - g.1 z = u₀.1 (f z) - (F j).1 (f z)
    rw [h1 z hz, hg z hz]
  have e1 : ‖gradLin V g₀ - gradLin V g‖ ^ 2 = ‖gradLin W u₁ - gradLin W ⟨(F j).1, hj⟩‖ ^ 2 := by
    rw [← map_sub, ← map_sub, ngl, ngl, en_eq_grad (g₀ - g).2, en_eq_grad (u₁ - ⟨(F j).1, hj⟩).2, hp.energy hd hi]
    rfl
  rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e1]

end IGBlueprint.Lib.N40_4Fin
