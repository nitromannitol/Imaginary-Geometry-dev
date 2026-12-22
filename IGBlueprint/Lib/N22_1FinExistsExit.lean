import IGBlueprint.Lib.N22_1FinExist
import IGBlueprint.S21Entrance

/-!
# Node 22.1: the exit law exists and its local reading is absolutely continuous

`existsExit`: for every good seed, window and mean of the frozen hypotheses of node 22.1, there is
a law with the exit prescription whose local reading is absolutely continuous with respect to that
of the entrance law. No hypothesis is used besides those.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

theorem isEntrance {p : Seed} (hp : p.good) : IsEntrance p (entrance p) :=
  Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2

theorem entrance_fst {p : Seed} (hp : p.good) : (entrance p).map Prod.fst = p.rayLaw :=
  (isEntrance hp).1.1

theorem entrance_snd {p : Seed} (hp : p.good) : (entrance p).map Prod.snd = wpField p.r :=
  (isEntrance hp).1.2

/-- The data of the construction exist for every pair of nested windows. -/
theorem exists_setup {p : Seed} {U V O : Window} {m : ℂ → ℝ} (hp : p.good) (hU : properData U m)
    (hV : (0 : ℂ) ∈ points V) (hO : insideCompactly O U) (hVO : insideCompactly V O) :
    ∃ T M₀, Setup p (entrance p) m V O U T M₀ := by
  have hent := isEntrance hp
  have hJ := hent.2.1
  have := hJ.1
  obtain ⟨r, hr⟩ := hVO.1.isBounded.subset_closedBall (0 : ℂ)
  set R := max r 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hVR : points V ⊆ Metric.closedBall 0 R :=
    subset_closure.trans (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  set T := max 0 (Real.log R)
  have hl : ∀ᵐ x ∂entrance p, Leaves V x.1 ∧ x.1.exitTime V ≤ T := by
    filter_upwards [ae_entrance_starts hp (entrance_fst hp)] with x hx
    have h1 : Leaves V x.1 :=
      leaves_of hV (Starts.tendsto hx.1) hx.1.1.2.1 (hx.2.2.2 V O hVO)
    exact ⟨h1, (exit_le_log hx.2.1 hR hV hVR h1).trans (le_max_right _ _)⟩
  obtain ⟨M₁, n₁, h₁⟩ := exists_stopData hJ (stop_const T)
  obtain ⟨M₀, h₀⟩ := relift hp hJ h₁ T (Eventually.of_forall fun _ => le_rfl) 0
  rw [min_self] at h₀
  exact ⟨T, M₀, hp, hJ, entrance_snd hp, hent.2.2.1, hU, hO, hVO.2 (subset_closure hV), hVO, hV,
    le_max_left _ _, hl, h₀⟩

/-- **The exit law exists**, and its local reading is absolutely continuous. -/
theorem existsExit (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (V O : Window) (hV : exitWindow V U) (hO : exitWindow O U) (hVO : insideCompactly V O) :
    ExistsExit p U m V O := by
  obtain ⟨T, M₀, S⟩ := exists_setup hp hU hV.1 hO.2.2 hVO
  exact ⟨S.law, S.prescription, S.law_ac (aemeasurable_planeRead hp (entrance_fst hp))⟩

/-- The exit prescription has a solution for every exit window. -/
theorem exists_exit (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (V : Window) (hV : exitWindow V U) :
    ∃ J : Measure (ExitPair U), ExitPrescription p m V J := by
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  exact (existsExit p hp U m hU V O hV hO hVO).imp fun _ h => h.1

end IGBlueprint.Lib.N22_1Fin
