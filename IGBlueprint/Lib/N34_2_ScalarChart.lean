import IGBlueprint.Lib.N34_2_ScalarTools
import IGBlueprint.Lib.N21_3Stop

/-! Helpers for card 16 of node 34.2: the rectangle identity on a selected event,
measurable families of disk charts, and the transport of one test function. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric QuantumZipper LQGMetric
  SupercriticalConformalCovariance
open scoped NNReal ENNReal Topology Classical

namespace IGBlueprint.Lib.N34_2

/-- A conditional law on the ambient space restricts to the rectangle identity on an
event which is known from the observation. -/
theorem rect_readSigma {Ω H β : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace β] (ν : Measure Ω) [IsFiniteMeasure ν] (Z0 Z' : Ω → H)
    (hZ' : Measurable Z') (X : Ω → β) (hX : Measurable X) (κ : Kernel H β) [IsMarkovKernel κ]
    (hlaw : ν.map (fun x => (Z' x, X x)) = (ν.map Z') ⊗ₘ κ) (E : Set Ω) (Tk : Set H)
    (hTk : MeasurableSet Tk) (hE : E =ᵐ[ν] Z' ⁻¹' Tk) (hZe : Z0 =ᵐ[ν.restrict E] Z') :
    ∀ S, MeasurableSet[readSigma (ν.restrict E) Z0] S → ∀ B, MeasurableSet B →
      (ν.restrict E) (S ∩ X ⁻¹' B) = ∫⁻ x in S, κ (Z' x) B ∂(ν.restrict E) := by
  intro S hS B hB
  obtain ⟨B0, hB0, hSe⟩ := IGBlueprint.Lib.N21_3.known_of_readSigma _ Z0 hS
  obtain ⟨T, hT, rfl⟩ := hB0
  have hS' : S =ᵐ[ν.restrict E] Z' ⁻¹' T := by
    filter_upwards [hSe, hZe] with x hx hz
    refine propext ?_
    show x ∈ S ↔ x ∈ Z' ⁻¹' T
    rw [hx, mem_preimage, mem_preimage, hz]
  have hset : Z' ⁻¹' T ∩ X ⁻¹' B ∩ Z' ⁻¹' Tk =
      (fun x => (Z' x, X x)) ⁻¹' ((T ∩ Tk) ×ˢ B) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  have h1 : (ν.restrict E) (S ∩ X ⁻¹' B) = (ν.restrict E) (Z' ⁻¹' T ∩ X ⁻¹' B) := by
    refine measure_congr ?_
    filter_upwards [hS'] with x hx
    refine propext ?_
    show x ∈ S ∧ x ∈ X ⁻¹' B ↔ x ∈ Z' ⁻¹' T ∧ x ∈ X ⁻¹' B
    have h : x ∈ S ↔ x ∈ Z' ⁻¹' T := Iff.of_eq hx
    rw [h]
  rw [h1, setLIntegral_congr hS', Measure.restrict_congr_set hE,
    Measure.restrict_apply ((hZ' hT).inter (hX hB)), hset,
    ← Measure.map_apply (hZ'.prodMk hX) ((hT.inter hTk).prod hB), hlaw,
    Measure.compProd_apply_prod (hT.inter hTk) hB,
    Measure.restrict_restrict (hZ' hT), ← preimage_inter,
    setLIntegral_map (hT.inter hTk) (κ.measurable_coe hB) hZ']

/-- Measurable disk charts for the domains read at measurable times. -/
theorem chart_family {Ω : Type} [MeasurableSpace Ω] (V : Ω → Window) (hV : Measurable V)
    (S0 : Set Ω) (hS0 : MeasurableSet S0) (e : Ω → Inward) (s : Ω → ℝ)
    (h : ∀ x ∈ S0, (e x).chain ∧ V x = (e x).U (s x)) :
    ∃ (F : Ω → ℂ → ℂ) (v : Ω → ℝ) (U : Ω → Window), Measurable U ∧
      (∀ x, IsConformalBijection (F x) D (points (U x))) ∧ (∀ x, F x 0 = 0) ∧
      (∀ x, deriv (F x) 0 = (Real.exp (v x) : ℂ)) ∧
      (∀ z ∈ D, Measurable fun x => F x z) ∧
      (∀ z ∈ D, Measurable fun x => logRatio D (F x) (v x) z) ∧
      (∀ z ∈ D, Measurable fun x => logDeriv D (F x) (v x) z) ∧
      ∀ x ∈ S0, v x = -s x ∧ EqOn (localCoord ((e x).f (s x))) (F x) D := by
  set V' : Ω → Window := fun x => if x ∈ S0 then V x else dWin with hV'
  have hV'm : Measurable V' := Measurable.ite hS0 hV measurable_const
  have hchart : ∀ (e : Inward), e.chain → ∀ s : ℝ,
      IsConformalBijection (localCoord (e.f s)) D (points (e.U s)) := by
    intro e he s
    exact N24_3.disk_uniformization_local (he.2.2.2.1 s).1
  have hV'S : ∀ x ∈ S0, V' x = (e x).U (s x) := by
    intro x hx
    rw [hV']
    simp only [if_pos hx]
    exact (h x hx).2
  have hgw : ∀ x, GoodWindow (V' x) := by
    intro x
    by_cases hx : x ∈ S0
    · rw [hV'S x hx]
      exact goodWindow_of_chart (hchart _ (h x hx).1 _) (chain_chart _ (h x hx).1 _).2.2.1
    · have e : V' x = dWin := by
        rw [hV']
        simp only [if_neg hx]
      rw [e]
      refine goodWindow_of_chart (f := id) ?_ rfl
      rw [points_dWin]
      exact ⟨differentiableOn_id, bijOn_id _⟩
  obtain ⟨F, v, -, hF, hF0, hFd0, hFm, hlr, hld, huniq⟩ :=
    measurable_disk_chart V' hV'm hgw
  refine ⟨F, v, V', hV'm, hF, hF0, hFd0, hFm, hlr, hld, fun x hx => ?_⟩
  have hc := chain_chart _ (h x hx).1 (s x)
  obtain ⟨h1, h2⟩ := huniq x (localCoord ((e x).f (s x))) (-s x)
    (by rw [hV'S x hx]; exact hchart _ (h x hx).1 _) hc.2.2.1 hc.2.2.2
  exact ⟨h1.symm, h2⟩

/-- The density pushed forward by a measurable family of charts is measurable. -/
theorem measurable_push_chart {Ω : Type} [MeasurableSpace Ω] (U : Ω → Window)
    (hU : Measurable U) (F : Ω → ℂ → ℂ)
    (hF : ∀ x, IsConformalBijection (F x) D (points (U x)))
    (hFm : ∀ z ∈ D, Measurable fun x => F x z) (χ : ℂ → ℝ) (hχ : Continuous χ) (z : ℂ) :
    Measurable fun x => pushDensity (F x) χ z := by
  have hFc : ∀ x, ContinuousOn (F x) D := fun x => (hF x).1.continuousOn
  have hFi : ∀ x, InjOn (F x) D := fun x => (hF x).2.injOn
  have hFimg : ∀ x, F x '' D = points (U x) := fun x => (hF x).2.image_eq
  have hmem : MeasurableSet {x | z ∈ points (U x)} := by
    have h := hU (measurableSet_window_subset (isCompact_singleton (x := z)))
    simpa only [preimage_setOf_eq, singleton_subset_iff] using h
  have hinv : ∀ z : ℂ, Measurable fun x => Function.invFunOn (F x) D z := by
    intro z
    have h := @N29_2.measurable_invFunOn_chart Ω _ dWin F
      (fun x => by rw [points_dWin]; exact hFc x) (fun x => by rw [points_dWin]; exact hFi x)
      (fun y hy => hFm y (by rwa [points_dWin] at hy)) z
    rwa [points_dWin] at h
  have hder : Measurable fun x =>
      if z ∈ points (U x) then deriv (Function.invFunOn (F x) D) z else 0 := by
    refine measurable_deriv_at (fun x => Function.invFunOn (F x) D)
      (fun x => points (U x)) (fun x => (U x).isOpen) (fun x => ?_) z hmem
      (fun m => hinv _) (hinv z)
    have h := SmallGammaGeodesics.CC.differentiableOn_leftInv
      (show IsOpen D from isOpen_ball) (hF x).1 (hFi x)
      (fun y hy => (hFi x).leftInvOn_invFunOn hy)
    rwa [hFimg x] at h
  have e : (fun x => pushDensity (F x) χ z) = fun x =>
      ‖if z ∈ points (U x) then deriv (Function.invFunOn (F x) D) z else 0‖ ^ 2 *
        (if z ∈ points (U x) then χ (Function.invFunOn (F x) D z) else 0) := by
    funext x
    unfold pushDensity
    rw [hFimg x, indicator_apply]
    split_ifs with h
    · rfl
    · simp
  rw [e]
  exact (hder.norm.pow_const 2).mul
    (Measurable.ite hmem (hχ.measurable.comp (hinv z)) measurable_const)

/-- The disk pullback of a field on one test function. -/
theorem transport_one {F : ℂ → ℂ} {U : Window} (hF : IsConformalBijection F D (points U))
    (φ : Test dWin) :
    ∃ ψ : PlaneTest, (ψ : ℂ → ℝ) = pushDensity F φ ∧
      tsupport (ψ : ℂ → ℝ) ⊆ F '' tsupport (φ : ℂ → ℝ) ∧ mass ψ = mass φ ∧
      ∀ g : ℂ → ℝ, ContinuousOn g D → ∀ h : PlaneField,
        pullAdd dWin F g h φ = h ψ + ∫ z, g z * φ z := by
  obtain ⟨w, ξ, ψ, -, -, h3, -, -, -, h7, -, -, h10, h11, -, -⟩ :=
    transport_tests (n := 0) (r := 1) hF Fin.elim0 (fun _ => φ)
  exact ⟨ψ 0, h3 0, h7 0, h10 0, fun g hg h => h11 g hg h 0⟩

/-- Pulling a density back through a chart and pushing it forward again. -/
theorem pushDensity_pullback {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F D) (hFi : InjOn F D)
    (hFo : IsOpen (F '' D)) (ψ : ℂ → ℝ) (hψ : Function.support ψ ⊆ F '' D) :
    pushDensity F (D.indicator fun y => ‖deriv F y‖ ^ 2 * ψ (F y)) = ψ := by
  have hDo : IsOpen D := isOpen_ball
  funext z
  unfold pushDensity
  by_cases hz : z ∈ F '' D
  · rw [indicator_of_mem hz]
    set w := Function.invFunOn F D z with hwdef
    have hw : w ∈ D := Function.invFunOn_mem hz
    have hFw : F w = z := Function.invFunOn_eq hz
    rw [indicator_of_mem hw, hFw]
    have hinvd : DifferentiableOn ℂ (Function.invFunOn F D) (F '' D) :=
      SmallGammaGeodesics.CC.differentiableOn_leftInv hDo hFd hFi
        (fun y hy => hFi.leftInvOn_invFunOn hy)
    have h1 : deriv (Function.invFunOn F D ∘ F) w =
        deriv (Function.invFunOn F D) (F w) * deriv F w :=
      deriv_comp w (hinvd.differentiableAt (hFo.mem_nhds (mem_image_of_mem F hw)))
        (hFd.differentiableAt (hDo.mem_nhds hw))
    have h2 : Function.invFunOn F D ∘ F =ᶠ[𝓝 w] id :=
      Filter.mem_of_superset (hDo.mem_nhds hw) fun y hy => hFi.leftInvOn_invFunOn hy
    rw [h2.deriv_eq, deriv_id, hFw] at h1
    have h3 : ‖deriv (Function.invFunOn F D) z‖ ^ 2 * ‖deriv F w‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← h1, norm_one, one_pow]
    rw [← mul_assoc, h3, one_mul]
  · rw [indicator_of_notMem hz]
    by_contra h
    exact hz (hψ (Ne.symm h))

/-- Pushing by one chart and pulling back by a second one is the density of the
transition map between them. -/
theorem pull_push_eq {Fj Fi R : ℂ → ℂ} (hFj : DifferentiableOn ℂ Fj D) (hFji : InjOn Fj D)
    (hFjo : IsOpen (Fj '' D)) (hR : DifferentiableOn ℂ R D) (hRm : MapsTo R D D)
    (h : EqOn Fi (Fj ∘ R) D) (φ : ℂ → ℝ) :
    (D.indicator fun y => ‖deriv Fi y‖ ^ 2 * pushDensity Fj φ (Fi y)) =
      D.indicator fun y => ‖deriv R y‖ ^ 2 * φ (R y) := by
  have hDo : IsOpen D := isOpen_ball
  funext y
  by_cases hy : y ∈ D
  swap
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  rw [indicator_of_mem hy, indicator_of_mem hy]
  have hRy : R y ∈ D := hRm hy
  have hFiy : Fi y = Fj (R y) := h hy
  have hmem : Fj (R y) ∈ Fj '' D := mem_image_of_mem Fj hRy
  have hinvd : DifferentiableOn ℂ (Function.invFunOn Fj D) (Fj '' D) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv hDo hFj hFji
      (fun y hy => hFji.leftInvOn_invFunOn hy)
  have hRd : DifferentiableAt ℂ R y := hR.differentiableAt (hDo.mem_nhds hy)
  have hFjd : DifferentiableAt ℂ Fj (R y) := hFj.differentiableAt (hDo.mem_nhds hRy)
  have h1 : deriv Fi y = deriv Fj (R y) * deriv R y := by
    have h2 : Fi =ᶠ[𝓝 y] Fj ∘ R := Filter.mem_of_superset (hDo.mem_nhds hy) fun u hu => h hu
    rw [h2.deriv_eq, deriv_comp y hFjd hRd]
  have h3 : deriv (Function.invFunOn Fj D) (Fj (R y)) * deriv Fj (R y) = 1 := by
    have h4 : deriv (Function.invFunOn Fj D ∘ Fj) (R y) =
        deriv (Function.invFunOn Fj D) (Fj (R y)) * deriv Fj (R y) :=
      deriv_comp (R y) (hinvd.differentiableAt (hFjo.mem_nhds hmem)) hFjd
    have h5 : Function.invFunOn Fj D ∘ Fj =ᶠ[𝓝 (R y)] id :=
      Filter.mem_of_superset (hDo.mem_nhds hRy) fun u hu => hFji.leftInvOn_invFunOn hu
    rw [h5.deriv_eq, deriv_id] at h4
    exact h4.symm
  have h6 : ‖deriv (Function.invFunOn Fj D) (Fj (R y))‖ ^ 2 * ‖deriv Fj (R y)‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul, h3, norm_one, one_pow]
  unfold pushDensity
  rw [hFiy, indicator_of_mem hmem, hFji.leftInvOn_invFunOn hRy, h1, norm_mul, mul_pow]
  linear_combination (‖deriv R y‖ ^ 2 * φ (R y)) * h6

/-- Containment of one chart image of a set in a compact chart image is measurable. -/
theorem measurableSet_image_subset_image {Ω : Type*} [MeasurableSpace Ω] (F H : Ω → ℂ → ℂ)
    {K L : Set ℂ} (hK : K ⊆ D) (hL : IsCompact L) (hLD : L ⊆ D)
    (hF : ∀ x, ContinuousOn (F x) D) (hH : ∀ x, ContinuousOn (H x) D)
    (hFm : ∀ z ∈ D, Measurable fun x => F x z) (hHm : ∀ z ∈ D, Measurable fun x => H x z) :
    MeasurableSet {x | F x '' K ⊆ H x '' L} := by
  obtain ⟨t, htK, htc, hKt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  obtain ⟨s, hsL, hsc, hLs⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace L).exists_countable_dense_subset
  have e : {x | F x '' K ⊆ H x '' L} =
      ⋂ z ∈ t, ⋂ n : ℕ, ⋃ y ∈ s, {x | dist (F x z) (H x y) < 1 / ((n:ℝ) + 1)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    have hcl : IsClosed (H x '' L) := (hL.image_of_continuousOn ((hH x).mono hLD)).isClosed
    constructor
    · intro h z hz n
      obtain ⟨y0, hy0, hyz⟩ := h (mem_image_of_mem (F x) (htK hz))
      have hc : ContinuousWithinAt (H x) s y0 := (hH x y0 (hLD hy0)).mono (hsL.trans hLD)
      have h1 : H x y0 ∈ closure (H x '' s) := hc.mem_closure_image (hLs hy0)
      obtain ⟨b, ⟨y, hy, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 h1 (1 / ((n:ℝ) + 1))
        (by positivity)
      exact ⟨y, hy, hyz ▸ hb⟩
    · intro h
      have h1 : ∀ z ∈ t, F x z ∈ H x '' L := by
        intro z hz
        rw [← hcl.closure_eq]
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨y, hy, hd⟩ := h z hz n
        exact ⟨H x y, mem_image_of_mem _ (hsL hy), hd.trans hn⟩
      rintro _ ⟨w, hw, rfl⟩
      have hc : ContinuousWithinAt (F x) t w := (hF x w (hK hw)).mono (htK.trans hK)
      have h2 : F x w ∈ closure (F x '' t) := hc.mem_closure_image (hKt hw)
      have h3 : F x '' t ⊆ H x '' L := by
        rintro _ ⟨z, hz, rfl⟩
        exact h1 z hz
      exact closure_minimal h3 hcl h2
  rw [e]
  refine MeasurableSet.biInter htc fun z hz => MeasurableSet.iInter fun n =>
    MeasurableSet.biUnion hsc fun y hy => ?_
  exact measurableSet_lt ((hFm z (hK (htK hz))).dist (hHm y (hLD (hsL hy)))) measurable_const

/-- A measurable family of continuous functions is jointly measurable. -/
theorem measurable_uncurry_family {Ω : Type} [MeasurableSpace Ω] (ψ : Ω → ℂ → ℝ)
    (hc : ∀ x, Continuous (ψ x)) (hm : ∀ z, Measurable fun x => ψ x z) :
    Measurable fun q : ℂ × Ω => ψ q.2 q.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun w x => ψ x w) hc hm

/-- The squared modulus of an exponential times a random function at a random point. -/
theorem measurable_exp_mul_family {Ω : Type} [MeasurableSpace Ω] (a w : Ω → ℂ)
    (ha : Measurable a) (hw : Measurable w) (ψ : Ω → ℂ → ℝ)
    (hc : ∀ x, Continuous (ψ x)) (hm : ∀ z, Measurable fun x => ψ x z) :
    Measurable fun x => ‖Complex.exp (a x)‖ ^ 2 * ψ x (w x) :=
  ((Complex.measurable_exp.comp ha).norm.pow_const 2).mul
    ((measurable_uncurry_family ψ hc hm).comp (hw.prodMk measurable_id))

/-- A function continuous on an open set times a test function supported there. -/
theorem continuous_mul_of_tsupport {O : Set ℂ} (hO : IsOpen O) {g f : ℂ → ℝ}
    (hg : ContinuousOn g O) (hf : Continuous f) (hs : tsupport f ⊆ O) :
    Continuous fun z => g z * f z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact (hg.continuousAt (hO.mem_nhds hz)).mul hf.continuousAt
  · have h0 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)
    refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
    filter_upwards [h0] with y hy
    rw [hy]
    exact (mul_zero _).symm

end IGBlueprint.Lib.N34_2
