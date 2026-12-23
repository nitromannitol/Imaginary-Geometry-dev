import IGBlueprint.Lib.N11_1RepDefs
import IGBlueprint.Lib.N11_1FinAsmC
import IGBlueprint.Lib.N11_1RepBank

/-! # Node 11.1 with bank means: the statement from the nine remaining ones -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.N11_1FinDefs (obs initial log_near af_triangle nearby_congr agrees_mono)

variable {n N : ℕ} {k δ B : ℝ}

/-- The stop which never happens. -/
def never : PrefixStop := ⟨∅, id⟩

theorem never_valid : never.Valid := ⟨MeasurableSet.empty, measurable_id, fun _ h => h.elim⟩

theorem agrees_refl {P : Partition n} (h : P.valid N B δ) (Z : Region) : P.d.agrees P.d Z := by
  have key : ∀ u ∈ closure half \ half, P.d.f u ∈ Z → P.d.matchesAt P.d u := fun u hu _ => by
    refine ⟨u, hu, rfl, ?_, ?_⟩
    · rcases closure_pt subset_rfl hu.1 hu.2 with e | ⟨x, e⟩
      · exact Or.inl ⟨e, e⟩
      · refine Or.inr ?_
        rcases lt_trichotomy x 0 with hx | hx | hx
        · exact Or.inr ⟨.left, x, by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith, x,
            by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith, e, e, rfl⟩
        · refine Or.inl ?_
          rw [hx] at e
          exact ⟨by simpa using e, by simpa using e⟩
        · exact Or.inr ⟨.right, x, by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith, x,
            by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith, e, e, rfl⟩
    · refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨a, b⟩ := f_nc h (mem_image_of_mem P.d.f hz)
      exact (h.1.2.1.1.2.2.1.injOn a hz b).symm
  exact ⟨rfl, key, key⟩

/-- Two pairs of close factors give close logarithms. -/
theorem log_close {c s x x' a0 a1 a0' a1' : ℝ} (hc : 0 < c) (h0 : c ≤ a0) (h1 : c ≤ a1)
    (h0' : c ≤ a0') (h1' : c ≤ a1') (e : a1 = Real.exp (x / 2) * a0) (e' : a1' = Real.exp (x' / 2) * a0')
    (d0 : |a0 - a0'| ≤ s) (d1 : |a1 - a1'| ≤ s) : |x - x'| ≤ 4 * (s / c) := by
  have key : ∀ {x a0 a1 : ℝ}, c ≤ a0 → a1 = Real.exp (x / 2) * a0 → x = 2 * (Real.log a1 - Real.log a0) :=
    fun {x a0 a1} h0 e => by
      rw [e, Real.log_mul (Real.exp_pos _).ne' (hc.trans_le h0).ne', Real.log_exp]; ring
  have l0 := abs_le.1 (log_near hc h0 h0' d0)
  have l1 := abs_le.1 (log_near hc h1 h1' d1)
  rw [key h0 e, key h0' e']
  exact abs_le.2 ⟨by linarith [l0.1, l0.2, l1.1, l1.2], by linarith [l0.1, l0.2, l1.1, l1.2]⟩

end IGBlueprint.Lib.N11_1Rep
