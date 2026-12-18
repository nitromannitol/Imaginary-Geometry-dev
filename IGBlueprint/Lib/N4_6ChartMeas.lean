import IGBlueprint.Lib.N4_6Component
import InteractingSLE.Spec.Supplement.WalkInfMeas

/-! Joint measurability and uniqueness of the normalized receiving charts.
Their domain is determined by compact rational-ball tests and their values
by measurable evaluations on dyadic grids. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ComplexOrder

namespace IGBlueprint.Lib.N4_6ChartMeas

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Component
open SupercriticalConformalCovariance Theorem14.WalkInf

/-- Membership in an observed open domain is jointly Borel. -/
theorem measurableSet_domain_prod {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Set ℂ}
    (ho : ∀ ω, IsOpen (U ω)) (hm : ∀ z r, MeasurableSet {ω | closedBall z r ⊆ U ω}) :
    MeasurableSet {p : Ω × ℂ | p.2 ∈ U p.1} := by
  have e : {p : Ω × ℂ | p.2 ∈ U p.1} =
      ⋃ (q : ℚ × ℚ) (r : ℚ), {ω | closedBall (WangWu.ratPt q.1 q.2) (r : ℝ) ⊆ U ω} ×ˢ
        closedBall (WangWu.ratPt q.1 q.2) (r : ℝ) := by
    ext ⟨ω,z⟩
    simp only [mem_ofPred_eq,mem_iUnion,mem_prod]
    constructor
    · intro hz
      obtain ⟨x,⟨q,rfl⟩,r,hzx,hsub⟩ := Theorem14.WalkLaw.exists_closedBall_subset_of_mem WangWu.denseRange_ratPt (ho ω) hz
      exact ⟨q,r,hsub,hzx⟩
    · rintro ⟨q,r,hsub,hz⟩
      exact hsub hz
  rw [e]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => (hm _ _).prod measurableSet_closedBall

/-- A pointwise measurable function, continuous on an observable open domain
and equal to zero outside it, is jointly measurable. -/
theorem measurable_eval {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Set ℂ}
    (ho : ∀ ω, IsOpen (U ω)) (hm : ∀ z r, MeasurableSet {ω | closedBall z r ⊆ U ω})
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {F : Ω → ℂ → E} (hFm : ∀ z, Measurable fun ω => F ω z)
    (hFc : ∀ ω, ContinuousOn (F ω) (U ω)) (hzero : ∀ ω z, z ∉ U ω → F ω z = 0) :
    Measurable fun p : Ω × ℂ => F p.1 p.2 := by
  let J : Set (Ω × ℂ) := {p | p.2 ∈ U p.1}
  have hJ : MeasurableSet J := measurableSet_domain_prod ho hm
  let f (n : ℕ) : Ω × ℂ → E := J.indicator fun p => F p.1 (gridPt n (Restart.dyadicIndexOf n p.2))
  have hfm (n : ℕ) : Measurable (f n) := by
    have hA : Measurable fun p : Ω × (ℤ × ℤ) => F p.1 (gridPt n p.2) :=
      measurable_from_prod_countable_left fun k => hFm (gridPt n k)
    have hB : Measurable fun p : Ω × ℂ => (p.1,Restart.dyadicIndexOf n p.2) :=
      measurable_fst.prodMk ((measurable_dyadicIndexOf n).comp measurable_snd)
    exact (hA.comp hB).indicator hJ
  refine measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.2 fun p => ?_)
  by_cases hp : p ∈ J
  · have hlim := ((hFc p.1).continuousAt ((ho p.1).mem_nhds hp)).tendsto.comp (tendsto_gridPt p.2)
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    change F p.1 (gridPt n (Restart.dyadicIndexOf n p.2)) = f n p
    simp [f,hp]
  · rw [hzero p.1 p.2 hp]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    change (0 : E) = f n p
    simp [f,hp]

/-- The normalized parameter choice is forced by the receiving component and
its probe. Including the zero extension, two choices coincide everywhere. -/
theorem normalized_chart_eq {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {φ ψ : ℂ → ℂ} (hφ : IsConformalBijection φ U (ball 0 1))
    (hψ : IsConformalBijection ψ U (ball 0 1)) (hφ0 : φ a = 0) (hψ0 : ψ a = 0)
    (hφd : 0 < deriv φ a) (hψd : 0 < deriv ψ a)
    (hφz : ∀ z ∉ U, φ z = 0) (hψz : ∀ z ∉ U, ψ z = 0) : φ = ψ := by
  have h1 := Complex.pos_iff.1 hφd
  have h2 := Complex.pos_iff.1 hψd
  have he := isConformalBijection_unique_of_deriv_pos hU ha hφ hψ hφ0 hψ0 h1.1 h1.2.symm h2.1 h2.2.symm
  funext z
  by_cases hz : z ∈ U
  · exact he hz
  · rw [hφz z hz,hψz z hz]

/-- The chart of the receiving component selected by a probe is jointly
measurable in the whole observed stopped curve and the coordinate argument. -/
theorem exists_normalized_local_chart_joint {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hsub : V ⊆ points C.inside)
    {Ω : Type} [MeasurableSpace Ω] {c : Ω → Curve} (hc : Measurable c) (a : ℂ)
    (ha : ∀ ω, a ∈ localOff V A (c ω)) (hsc : ∀ ω, IsSimplyConnected
      (connectedComponentIn (localOff V A (c ω)) a)) (hproper : V ≠ univ) :
    ∃ Φ : Ω → ℂ → ℂ,
      (∀ ω, IsConformalBijection (Φ ω) (connectedComponentIn (localOff V A (c ω)) a) (ball 0 1) ∧
        Φ ω a = 0 ∧ 0 < deriv (Φ ω) a) ∧
      (∀ ω, ∀ z ∉ connectedComponentIn (localOff V A (c ω)) a, Φ ω z = 0) ∧
      Measurable fun p : Ω × ℂ => Φ p.1 p.2 := by
  obtain ⟨Φ,hΦ,hzero,hm⟩ := exists_normalized_local_chart hA hV hsub hc a ha hsc hproper
  refine ⟨Φ,hΦ,hzero,measurable_eval (fun ω => (localOff_open hA hV hsub (c ω)).connectedComponentIn) ?_ hm
    (fun ω => (hΦ ω).1.1.continuousOn) hzero⟩
  intro z r
  exact hc (measurable_compact_component (fun d => localOff_open hA hV hsub d)
    (fun _ hK => measurable_localOff hA hsub hK) a (isCompact_closedBall z r))

end IGBlueprint.Lib.N4_6ChartMeas
