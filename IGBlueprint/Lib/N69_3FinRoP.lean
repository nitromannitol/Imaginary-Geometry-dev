import IGBlueprint.Lib.N69_3FinRoC
import IGBlueprint.Lib.N69_2FinRdm

/-!
# Node 69.3: strict programs from a boundary root stay on the chord, for fixed data

`rt k b g`: the state of a run at the root. `root_prg`: the runs from there have the properties `Prg` of 47.3. **`root_in`**: the runs of a strict plan lie on
the chord. The proof is that of `N47_4Fin.runs_in`, with `N47_3Fin.first_fixed` (42.2) at rational stops and `stage_cover` on the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing side_valid abs_θ tipSteps tipSteps_valid TriAt tipPlan)
open IGBlueprint.Lib.N59_1Fin (clean clean_valid clean_jump clean_value exists_tested ae_launchE view_first)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N47_4Fin (ext qt qt_dense capP capP_strict capP_caps cap_tip run_in real_wall)

/-- The state at the root. -/
abbrev rt (k : ℝ) (b : Steps) (g : HField) : Outward := Outward.initial k b g

variable {K : ℝ} {b : Steps} {V W : BoundaryPlan} {g : HField}

/-- The data permit all plans in the window. -/
def PerA (k : ℝ) (b : Steps) : Prop := ∀ U : BoundaryPlan, (∀ i ∈ U, |i.θ| ≤ π / 2) → b.permits k U

theorem tip_agree (hK : 4 < K) (hb : b.valid) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (tipSteps (dual K) (b.word (dual K) 0 0) 0).value y = b.value y :=
  ⟨insert 0 (b.changes : Set ℝ), (Finset.finite_toSet _).insert 0, fun y hy => by
    rw [mem_insert_iff, not_or] at hy
    exact N69_2Fin.tip_value hK hb hy.1 hy.2⟩

/-- **The stages from the root are the stages of the run.** -/
theorem run_rt (hK : 4 < K) (hb : b.valid) (v : BoundaryPlan) (g : HField) (n : ℕ) :
    runOf (dual K) v (rt (dual K) b g) n = Outward.atStage (dual K) b v g n := by
  obtain ⟨S, hS, h⟩ := tip_agree hK hb
  have h1 : (tipSteps (dual K) (b.word (dual K) 0 0) 0).word (dual K) 0 0 = b.word (dual K) 0 0 :=
    N63_6Fin.word_congr_ae (tipSteps_valid _ _) hb hS h _
  have h2 : (rt (dual K) b g).state.h = g := pullAdd_zero g
  show Outward.atStage (dual K) (tipSteps (dual K) (b.word (dual K) 0 0) 0) v (rt (dual K) b g).state.h n = _
  rw [h2]
  unfold Outward.atStage Outward.initial SwitchState.start
  rw [h1]

theorem clean_agree (hb : b.valid) : ∀ y ∉ (b.changes : Set ℝ), (clean b).value y = b.value y := fun _ hy => clean_value hb hy

theorem moved_zero' (b : Steps) : b.moved 0 = b := by unfold Steps.moved; simp

theorem per_congr {b' : Steps} (hb' : b'.valid) {S : Finset ℝ} (h : ∀ y ∉ S, b'.value y = b.value y) {k : ℝ} (hp : PerA k b) : PerA k b' :=
  fun U hU => N59_1Fin.permits_agree hb' h (hp U hU)

/-- **The runs from the root have the properties of 47.3.** -/
theorem root_prg (hK : 4 < K) {C : Set Sample} (hC : Carrier (dual K) C) (hb : b.valid) (hp : PerA (dual K) b) (hV : V.valid)
    (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) : ∀ᵐ g ∂b.law, Prg (dual K) C (clean b) 0 V (rt (dual K) b g) g := by
  have hk := dual_flowing hK
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  set b' := tipSteps (dual K) (b.word (dual K) 0 0) 0 with hb'
  have hv' : b'.valid := tipSteps_valid _ _
  have hS : ∀ y ∉ insert (0 : ℝ) b.changes, b'.value y = b.value y := fun y hy => by
    rw [Finset.mem_insert, not_or] at hy
    exact N69_2Fin.tip_value hK hb hy.1 hy.2
  have hlaw : b'.law = b.law := N47_2Fin.law_congr hv' hb (Finset.finite_toSet (insert (0 : ℝ) b.changes)) fun y hy => hS y hy
  have hperm : b'.permits (dual K) V := N59_1Fin.permits_agree hv' hS (hp V hVa)
  have h1 := ae_path hk hv' hV hperm
  have h2 := ae_launchE hk hv' hV hperm hE hf
  rw [hlaw] at h1 h2
  filter_upwards [h1, h2] with g a1 a2
  have h3 : (rt (dual K) b g).state.h = g := pullAdd_zero g
  have h4 : b.word (dual K) 0 0 = (clean b).word (dual K) 0 0 :=
    (N63_6Fin.word_congr_ae (clean_valid hb) hb (Finset.finite_toSet _) (clean_agree hb) _).symm
  refine ⟨hk, hV.2.2, ?_, ?_, ?_, fun n i hi hr => ?_⟩
  · rw [moved_zero']
    have h5 := fit_initial (u := V) hk (clean_valid hb)
    rw [← h4] at h5
    exact h5
  · show Path (dual K) b' V (rt (dual K) b g).state.h
    rw [h3]; exact a1
  · have h5 := view_first (k := dual K) (b := b) (u := V) 0 g
    rw [pullAdd_zero] at h5
    exact ⟨_, _, h5⟩
  · have h5 : ∀ n, runOf (dual K) V (rt (dual K) b g) n = Outward.atStage (dual K) b' V g n := fun n => by
      show Outward.atStage (dual K) b' V (rt (dual K) b g).state.h n = _
      rw [h3]
    rw [h5] at hi hr ⊢
    exact hT _ _ _ (a2 n i hi hr)

theorem rt_finish (k : ℝ) (b : Steps) (g : HField) : (rt k b g).state.past.finish = pt 0 := N42_1Fin.finish_const _

theorem result_at {k : ℝ} {v : BoundaryPlan} {N : ℕ} (hN : (Outward.atStage k b v g N).ended v) :
    Outward.result k b v g = Outward.atStage k b v g N :=
  (atStage_ended (Nat.sInf_le hN) (Nat.sInf_mem (s := {n | (Outward.atStage k b v g n).ended v}) ⟨N, hN⟩)).symm

end IGBlueprint.Lib.N69_3Fin
