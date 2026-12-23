import IGBlueprint.Lib.N51_4FinDefs
import IGBlueprint.Lib.N57_2FinGen
import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.N57_2FinCel
import IGBlueprint.Lib.N47_2FinLawPrdWrd

/-!
# Node 51.4, `CritStep`: the disks of the plain path are critical

No side of a disk of the plain path has an interval on the original line (`N57_2Fin.genuine_empty`). Then the word of the disk is the critical one;
`crit_disk` is the lemma of the same name in `N64_6FinInn`, whose file imports later nodes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {u : ℂ} {w : Word} {d : RoundCell}

/-- **A cell without an original interval is critical.** -/
theorem crit_disk (hK : narrow K) (h : (d.projected u).inherits K w u) (hg : (d.projected u).genuine u = ∅) : criticalDisk K d := by
  have e0 : (d.projected u).b = d.b := rfl
  have hw := N57_2Fin.crit_word hK h hg
  rw [e0] at hw
  suffices h0 : ∀ s r, 0 ≤ r → (d.b.innerWord K).cum s r = crit K from ⟨h0, hw⟩
  intro s r hr
  have h6 := h.2.2.2.2.2.1
  rw [e0] at h6
  have h1 := cum_near (d.b.innerWord K) s r
  have h2 : ∀ᶠ r' in 𝓝[>] r, (s.opp.sign * r'⁻¹) ∉ (d.b.changes : Set ℝ) := by
    have hinj : InjOn (fun r' : ℝ => s.opp.sign * r'⁻¹) ((fun r' : ℝ => s.opp.sign * r'⁻¹) ⁻¹' (d.b.changes : Set ℝ)) := fun a _ b _ e => by
      have : s.opp.sign ≠ 0 := by cases s <;> simp [Side.sign, Side.opp]
      exact inv_injective (mul_left_cancel₀ this e)
    have hf := ((Finset.finite_toSet d.b.changes).preimage hinj)
    have h3 := (hf.sdiff (t := {r})).isClosed.isOpen_compl.mem_nhds (show r ∈ _ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with x a (b : r < x) c
    exact a ⟨c, ne_of_gt b⟩
  obtain ⟨r', ⟨a1, a2⟩, a3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hr' : 0 < r' := hr.trans_lt a3
  have h4 : s.opp.sign * r'⁻¹ ∈ s.opp.ray := by
    show 0 < s.opp.sign * (s.opp.sign * r'⁻¹)
    have : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.sign, Side.opp]
    rw [← mul_assoc, this, one_mul]; exact inv_pos.2 hr'
  have h5 := (h6 s.opp _ h4 a2 (by rw [hg]; exact notMem_empty _)).2
  have e1 : |(s.opp.sign * r'⁻¹)⁻¹| = r' := by
    rw [mul_inv, inv_inv, abs_mul, abs_of_pos hr']
    cases s <;> simp [Side.sign, Side.opp]
  have e2 : s.opp.opp = s := by cases s <;> rfl
  rw [e1, e2] at h5
  rw [← a1]; exact h5

/-- **The step `CritStep`.** -/
theorem critStep : CritStep := fun _ _ _ _ _ hK hu h =>
  crit_disk hK h.2.2.2.1 (N57_2Fin.genuine_empty hK h.2.2.2.1 (N57_2Fin.chart_count hu h.1.1.2))

end IGBlueprint.Lib.N51_4Fin
