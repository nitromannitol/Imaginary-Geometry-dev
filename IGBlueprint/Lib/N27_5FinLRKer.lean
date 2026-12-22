import IGBlueprint.Lib.N27_1FinKernel
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N21_2FinGiven

/-!
# Node 27.5: the exit path from a window, given a proper field

`ker hp V O`: the conditional law of the exit path from `V` of the plane ray, given the plane field in
`O` modulo the period. `exit_given`: it is also the conditional law of the exit path from `V` in every
proper window, given the whole field there; it only looks at the field in `O` modulo the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5FinLR

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open N21_2Fin (GivenL)

variable {p : Seed} {U V O : Window} {m : ℂ → ℝ}

theorem prob_entrance (hp : p.good) : IsProbabilityMeasure (entrance p) := (isEntrance hp).2.1.1

/-- The conditional law of the exit path from `V`, given the plane field in `O` modulo the period. -/
def ker (hp : p.good) (V O : Window) : Kernel (ModField O p.r) Curve :=
  have := prob_entrance hp
  condDistrib (fun x : PlanePair p => exitCurve V x.1) (pr O) (entrance p)

instance (hp : p.good) (V O : Window) : IsMarkovKernel (ker hp V O) := by
  have := prob_entrance hp
  unfold ker
  infer_instance

/-- Disintegrations are read on the source of a measurable map. -/
theorem givenL_map {Ω Y X C : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace C] {P : Measure Ω} {R : Ω → Y} (hR : Measurable R) {F : Y → X} {G : Y → C}
    (hF : Measurable F) (hG : Measurable G) {K : Kernel X C} [IsSFiniteKernel K]
    (h : GivenL P (F ∘ R) (G ∘ R) K) : GivenL (P.map R) F G K := by
  refine ⟨hF.aemeasurable, hG.aemeasurable, fun f hf => ?_⟩
  rw [lintegral_map (f := fun x => f (F x, G x)) (hf.comp (hF.prodMk hG)) hR,
    lintegral_map (f := fun x => ∫⁻ c, f (F x, c) ∂K (F x))
      (hf.lintegral_kernel_prod_right'.comp hF) hR]
  exact h.test f hf

/-- The exit path does not see the turns nor the ray after the exit. -/
theorem exitCurve_turn {a : PlaneRay} (hl : Leaves V a) (ha : a ∈ Starts) (n : ℤ)
    (hn : (a.addIndex n).exitRay V ∈ Starts) :
    exitCurve V ((a.addIndex n).exitRay V) = exitCurve V a := by
  rw [exitCurve_eq V hn, exitCurve_eq V ha]
  have hT : ((a.addIndex n).exitRay V).exitTime V = a.exitTime V :=
    (exitTime_congr (SamePast.absolute a _) hl le_rfl :)
  refine exitPath_congr hT fun s hs => ?_
  rw [hT] at hs
  show a.η (min (a.exitTime V) s) = a.η s
  rw [min_eq_right hs]

/-- **The exit path in a proper window**, given the whole field. The kernel does not depend on the window
`U` or the mean `m`. -/
theorem exit_given (hp : p.good) (hU : properData U m) (hV : exitWindow V U)
    (hOU : insideCompactly O U) (hVO : insideCompactly V O) :
    GivenL (exitJoint p m V U) Prod.snd (fun x => exitCurve V x.1)
      ((ker hp V O).comap (rd p.r O) (measurable_rd (subset_closure.trans hOU.2))) := by
  have := prob_entrance hp
  obtain ⟨T, M₀, S⟩ := exists_setup hp hU hV.1 hOU hVO
  have := S.prob
  rw [← eq_exitJoint (uniqueExit p hp U m hU V hV) S.prescription]
  have hf : Measurable fun x : PlanePair p => exitCurve V x.1 :=
    (measurable_exitCurve V).comp measurable_fst
  have h1 : Given S.Q Prod.snd ((fun x : PlanePair p => exitCurve V x.1) ∘ Prod.fst)
      fun h => condDistrib (fun x : PlanePair p => exitCurve V x.1) (pr O) (entrance p) (rd p.r O h) :=
    N27_1Fin.paste_given hp S.hJ S.hsnd hU hOU S.hO hf
  have h2 := N21_2Fin.givenL_of_given (K := (ker hp V O).comap (rd p.r O)
    (measurable_rd (subset_closure.trans hOU.2))) h1 (ae_of_all _ fun x => rfl)
  refine givenL_map S.measurable_pairMap measurable_snd ((measurable_exitCurve V).comp measurable_fst)
    (h2.congr (ae_of_all _ fun x => rfl) ?_)
  filter_upwards [S.pairMap_eq, S.ae_adm_ray, S.ae_of_plane S.hleave,
    S.ae_of_plane (ae_entrance_starts hp (entrance_fst hp))] with x h3 h4 h5 h6
  show exitCurve V x.1.1 = exitCurve V (S.pairMap x).1
  rw [h3]
  exact (exitCurve_turn h5.1 h6.1 _ (starts_of h4.good h4.tendsto)).symm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The exit path of a maximal ray**, given the whole field. -/
theorem stop_given (hp : p.good) (hU : properData U m) {γ : Ω → Ray} {X : Ω → Fld U}
    (hlaw : HasLawOn P (fun x => (γ x, X x)) (maximal p U m)) (hV : exitWindow V U)
    (hOU : insideCompactly O U) (hVO : insideCompactly V O) :
    GivenL P X (fun x => exitCurve V (Ray.stop U V (γ x)))
      ((ker hp V O).comap (rd p.r O) (measurable_rd (subset_closure.trans hOU.2))) := by
  have h1 := N25_1Fin.law_stop (N25_1Fin.exitLaws_of n22_1_of hp hU) hlaw hV
  have h2 := exit_given hp hU hV hOU hVO
  rw [← h1.2] at h2
  exact h2.of_map h1.1

/-- The exit path of a maximal ray is the measurable one, and stays in the closed window. -/
theorem ae_stop (hp : p.good) (hU : properData U m) {γ : Ω → Ray} {X : Ω → Fld U}
    (hlaw : HasLawOn P (fun x => (γ x, X x)) (maximal p U m)) (hV : exitWindow V U) :
    ∀ᵐ x ∂P, Adm p V (Ray.stop U V (γ x)) := by
  have hE := N25_1Fin.exitLaws_of n22_1_of hp hU
  filter_upwards [N25_1Fin.rg_proper hE hlaw] with x hx
  exact hx.adm_stop hV.1 hV.2.2

end IGBlueprint.Lib.N27_5FinLR
