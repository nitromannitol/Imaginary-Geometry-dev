import IGBlueprint.Lib.N28_2WallCode
import IGBlueprint.Lib.N28_2ProjectiveConditional

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N20_0 N21_2 N25_2
open LQGMetric InteractingSLE.GFF

/-- Clipping a continuous decoded absolute record is measurable. -/
def trialClip (C : Window) (i j : ℕ) (x : PlaneCode) : PlaneCode :=
  encodePlane ((planeContinuous (decodePlane x)).exitRay (exhauster C i))

theorem measurable_trialClip (C : Window) (i j : ℕ) : Measurable (trialClip C i j) :=
  measurable_encodePlane.comp ((N22_1.measurable_exitRay_version _).comp measurable_decodePlane)

/-- The actual nested compact local stops use the same deterministic
clipping maps in every containing proper domain. -/
theorem localTrialCode_consistent {U C : Window} {a : Ray}
    (hU : Exhausts U (exhauster U)) (hC : Exhausts C (exhauster C)) (hCU : C≤U)
    (hc : Ray.consistent (exhauster U) a) (hg : ∀ n,(a n).geometricTo (Ray.endTime U a n))
    (ha : ∀ n,a n∈planeCont) {i j : ℕ} (hij : i≤j) :
    localTrialCode U C a i=trialClip C i j (localTrialCode U C a j) := by
  have hV (n : ℕ) : exitWindow (exhauster C n) U :=
    ⟨(hC.1 n).1.1,(hC.1 n).1.2.1,(hC.1 n).1.2.2.1,(hC.1 n).1.2.2.2.trans hCU⟩
  have hMono : Monotone (fun n=>points (exhauster C n)) :=
    monotone_nat_of_le_succ fun n=>subset_closure.trans (hC.1 n).2.2
  have hCl : closure (points (exhauster C i))⊆closure (points (exhauster C j)) := closure_mono (hMono hij)
  obtain ⟨n,hn⟩ := exhaustion_contains_exit hU (hV j)
  have hn' : insideCompactly (exhauster C i) (exhauster U n) :=
    ⟨(hC.1 i).1.2.2.1,hCl.trans hn.2⟩
  have hStop₁ := stop_eq_later_exit hU hc hg (fun n=>(ha n).1.2) (hV i) hn'
  have hStop₂ := stop_eq_later_exit hU hc hg (fun n=>(ha n).1.2) (hV j) hn
  have hcont : (a n).exitRay (exhauster C j)∈planeCont := by
    let t := (a n).exitTime (exhauster C j)
    change (a n).absolute t∈planeCont
    exact ⟨⟨(ha n).1.1.comp (continuous_const.min continuous_id),
      (ha n).1.2.comp (continuous_const.min continuous_id)⟩,(ha n).2.comp (continuous_const.min continuous_id)⟩
  rw [localTrialCode_eq ha,trialClip,hStop₁,hStop₂,decodePlane_encode hcont]
  simp only [planeContinuous,hcont,if_true]
  congr 1
  exact (N22_1.exitRay_nested (hV i).1 (hV j).1 (hMono hij) (subset_closure.trans hn.2)
    (hc n).1 (ha n).1.2 (hg n).1).symm

/-- On the entire actual maximal law the local compact code's
conditional distribution given the full field depends only on the
field in the fixed smaller trial window. -/
theorem maximal_trial_code_locality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good) (hq : p.q<4)
    {C U : Window} (hC : Exhausts C (exhauster C)) (hCU : C≤U)
    {m : ℂ→ℝ} (hProper : properData U m)
    (hUnique : ∀ n,∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p (exhauster C n) S →
      AbsoluteExitLaw p (exhauster C n) S' → S.map Prod.snd=(P.prod volume).map (model 1 h) →
      S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    let μ := maximal p U m
    let F := fun x : MaxPair U=>localTrialCode U C x.1
    Given μ Prod.snd F ((condDistrib F (fun x=>restrictDist C x.2) μ).comap
      (restrictDist C) (measurable_restrictDist C)) := by
  intro μ F
  have hMax := maximal_reference_law hp hProper
  letI : IsProbabilityMeasure μ := hMax.1.1
  have hU : Exhausts U (exhauster U) := Classical.epsilon_spec (n22_1 p U m hp hProper).2.1
  have hFm : Measurable F := (measurable_localTrialCode U C).comp measurable_fst
  have hV (n : ℕ) : exitWindow (exhauster C n) U :=
    ⟨(hC.1 n).1.1,(hC.1 n).1.2.1,(hC.1 n).1.2.2.1,(hC.1 n).1.2.2.2.trans hCU⟩
  have hK (n : ℕ) : ∃ K : Kernel (Fld C) PlaneCode,∃ _ : IsMarkovKernel K,
      Given μ Prod.snd (fun x=>F x n) (K.comap (restrictDist C) (measurable_restrictDist C)) := by
    obtain ⟨K,hK,hRead⟩ := maximal_local_exit_read hh hp (hC.1 n).1 (hUnique n)
    letI := hK
    refine ⟨K,hK,?_⟩
    exact RMk.given_congr (hRead U m hProper hCU (hV n)).2 EventuallyEq.rfl
      (hMax.2.2.mono fun x hx=>(congrFun (localTrialCode_eq hx) n).symm)
  choose K hK hRead using hK
  letI (n : ℕ) : IsMarkovKernel (K n) := hK n
  have hCons (i j : ℕ) (hij : i≤j) : ∀ᵐ x∂μ,F x i=trialClip C i j (F x j) := by
    filter_upwards [ae_maximal_geometry hp hq hProper,hMax.2.2] with x hx hy
    exact localTrialCode_consistent hU hC hCU hx.1 (fun n=>(hx.2 n).1) hy hij
  exact projective_conditional_locality measurable_snd (measurable_restrictDist C) hFm
    (trialClip C) (measurable_trialClip C) hCons K hRead

end IGBlueprint.Lib.N28_2
