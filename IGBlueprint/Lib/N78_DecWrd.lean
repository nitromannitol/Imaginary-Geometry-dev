import IGBlueprint.Lib.N78_1FinWrdB

/-! Node 78.1, the true marks. Words of the other group (`open-pieces/78.1/TrueMarks.lean`, commit 9f451b82, last section), names and texts
unchanged: `linesOf`, `baseSet`, `source_joint_eq`. New: `Fine`, the clauses of `Base` which the marks need (`fine_of_base`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The two observed lines of an outcome. -/
def linesOf (e : Exp) (q : DirectedPair × (Ray × Ray)) : Curve × Curve :=
  (line e q.1 q.2 false, line e q.1 q.2 true)

def baseSet (e : Exp) : Set (DirectedPair × (Ray × Ray)) := {q | Base e q.1 q.2}

variable {p P}

/-- The joint law of paths and rays is the same for all sources. -/
theorem source_joint_eq {J : Measure DirectedPair} [IsFiniteMeasure J] {e : Exp} (S T : Source p J e) :
    S.μ.map (fun ω => (S.X ω, S.Γ ω)) = T.μ.map (fun ω => (T.X ω, T.Γ ω)) := by
  have hS : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  have hT : AEMeasurable (fun ω => (T.X ω, T.Γ ω)) T.μ := T.hX.prodMk T.hΓ
  have key : ∀ (B : Set DirectedPair) (C : Set (Ray × Ray)), MeasurableSet B → MeasurableSet C →
      S.μ.map (fun ω => (S.X ω, S.Γ ω)) (B ×ˢ C) = T.μ.map (fun ω => (T.X ω, T.Γ ω)) (B ×ˢ C) := by
    intro B C hB hC
    rw [Measure.map_apply_of_aemeasurable hS (hB.prod hC), Measure.map_apply_of_aemeasurable hT (hB.prod hC)]
    exact (S.auxiliaries B C hB hC).trans (T.auxiliaries B C hB hC).symm
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro s ⟨B, hB, C, hC, rfl⟩
    exact key B C hB hC
  · rw [← univ_prod_univ]
    exact key _ _ MeasurableSet.univ MeasurableSet.univ

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- The clauses of `Base` which the marks need, for the two lines `m`. -/
structure Fine (e : Exp) (m : Curve × Curve) : Prop where
  off : pt 0 ∉ m.1.trace ∪ m.2.trace
  fin : ∀ j, (lineOf m j).finish = pole
  pol : ∀ j, (lineOf m j).times pole = {1}
  mid : ∀ j, midTime e j ∈ e.arc j
  arc : ∀ j, e.arc j ⊆ Ioo 0 1
  once : ∀ j, ∀ τ ∈ e.arc j, (lineOf m j).times ((lineOf m j).run τ) = {τ}

theorem fine_of_base {e : Exp} {q : DirectedPair × (Ray × Ray)} (h : Base e q.1 q.2) : Fine e (linesOf e q) := by
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
  have hl : ∀ j, lineOf (linesOf e q) j = line e q.1 q.2 j := by rintro (_ | _) <;> rfl
  have hne : ∀ j, ((e.2.2.2.2 j).1 : ℝ) < ((e.2.2.2.2 j).2 : ℝ) := by
    intro j
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨t, ht, -⟩, -⟩ := hj j
    exact ht.1.trans ht.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hfin, -, -, -, -, hfront, -⟩ := hj false
    have h1 := hfront hfin
    rw [connectedComponentIn_eq_empty (show pt 0 ∉ ((line e q.1 q.2 false).trace ∪ (line e q.1 q.2 true).trace)ᶜ from
      fun hc => hc h0), frontier_empty] at h1
    exact h1
  · intro j
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := hj j
    rw [hl]; exact hf
  · intro j
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hf, -⟩ := hj j
    rw [hl]; exact hf
  · intro j
    have := hne j
    constructor <;> unfold midTime <;> linarith
  · intro j
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, -⟩ := hj j
    exact Ioo_subset_Icc_self.trans hf
  · intro j
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, -⟩ := hj j
    intro τ hτ
    rw [hl]; exact hf τ hτ

namespace Fine
variable {e : Exp} {m : Curve × Curve} (h : Fine e m)
include h

theorem mid_mem (j : Bool) : midTime e j ∈ Ioo (0 : ℝ) 1 := h.arc j (h.mid j)

theorem ne_pole (j : Bool) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : (lineOf m j).run t ≠ pole := by
  intro hp
  have h1 : t ∈ (lineOf m j).times pole := ⟨⟨ht.1, ht.2.le⟩, hp⟩
  rw [h.pol j] at h1
  exact ht.2.ne h1

theorem run_mem (j : Bool) {t : ℝ} (ht : t ∈ unitInterval) : (lineOf m j).run t ∈ m.1.trace ∪ m.2.trace := by
  cases j
  · exact Or.inl ⟨t, ht, rfl⟩
  · exact Or.inr ⟨t, ht, rfl⟩

theorem ne_zero (j : Bool) {t : ℝ} (ht : t ∈ unitInterval) : (lineOf m j).run t ≠ pt 0 :=
  fun hp => h.off (hp ▸ h.run_mem j ht)

theorem pole_mem : pole ∈ m.1.trace ∪ m.2.trace := by
  rw [← h.fin false]
  exact h.run_mem false ⟨zero_le_one, le_rfl⟩

end Fine

end IGBlueprint.Lib.N78_Dec
