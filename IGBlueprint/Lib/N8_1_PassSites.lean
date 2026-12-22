import IGBlueprint.Lib.N8_1Words
import IGBlueprint.Lib.N61_1B

/-!
# Words of one pass move by one strictly increasing map of the positions (8.1, card 06).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base

theorem pass_sites {w : Word} {v : ℕ → Word} (hw : w.ordered) (hm : PassMoving w v) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, f n 0 = 0) ∧
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 x)) ∧
      (∀ n s, (v n).atSide s = (w.atSide s).map (fun p => (f n p.1,p.2))) ∧
      ∀ᶠ n in atTop, StrictMonoOn (f n) (↑w.breaks : Set ℝ) := by
  classical
  have hlen : ∀ n s, ((v n).atSide s).length = (w.atSide s).length := fun n s => by
    simpa using congrArg List.length (hm.1 n s)
  have hpos : ∀ (u : Word) (s : Side) (i : ℕ) (h : i < (u.atSide s).length),
      pos u s i = ((u.atSide s)[i]).1 := fun u s i h => by
    unfold pos; rw [List.getD_eq_getElem _ _ h]
  have hout : ∀ (s : Side) (i : ℕ), pos w s i ≠ 0 → i < (w.atSide s).length := by
    intro s i h
    by_contra hc
    apply h
    unfold pos; rw [List.getD_eq_default _ _ (not_lt.mp hc)]
  have hsame : ∀ s i t j, pos w s i = pos w t j → pos w s i ≠ 0 →
      ∀ n, pos (v n) s i = pos (v n) t j := by
    intro s i t j h h0 n
    have hst : s = t := by
      by_contra hne
      have hi := hout s i h0
      have hj := hout t j (h ▸ h0)
      have h1 := (N61_1.entry_props hw (s := s) (List.getElem_mem hi)).2
      have h2 := (N61_1.entry_props hw (s := t) (List.getElem_mem hj)).2
      rw [← hpos w s i hi] at h1
      rw [← hpos w t j hj, ← h] at h2
      cases s <;> cases t <;> first
        | exact hne rfl
        | (simp only [Side.sign] at h1 h2; exact h0 (by linarith))
    subst hst
    exact hm.2.2.2 s i j h0 h n
  let f : ℕ → ℝ → ℝ := fun n x =>
    if x = 0 then 0 else
      if h : ∃ p : Side × ℕ, pos w p.1 p.2 = x then pos (v n) h.choose.1 h.choose.2 else x
  have hf : ∀ n s i, f n (pos w s i) = pos (v n) s i := by
    intro n s i
    by_cases h0 : pos w s i = 0
    · simp only [f, if_pos h0]
      exact ((hm.2.1 n s i).mp h0).symm
    · have hex : ∃ p : Side × ℕ, pos w p.1 p.2 = pos w s i := ⟨(s,i), rfl⟩
      simp only [f, if_neg h0, dif_pos hex]
      have hc := hex.choose_spec
      exact hsame _ _ s i hc (by rw [hc]; exact h0) n
  have htend : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 x) := by
    intro x
    by_cases h0 : x = 0
    · simp only [f, if_pos h0]; rw [h0]; exact tendsto_const_nhds
    by_cases h : ∃ p : Side × ℕ, pos w p.1 p.2 = x
    · simp only [f, if_neg h0, dif_pos h]
      have := hm.2.2.1 h.choose.1 h.choose.2
      rwa [h.choose_spec] at this
    · simp only [f, if_neg h0, dif_neg h]; exact tendsto_const_nhds
  refine ⟨f, fun n => by simp [f], htend, ?_, ?_⟩
  · intro n s
    apply List.ext_getElem
    · rw [List.length_map]; exact hlen n s
    · intro i h1 h2
      have hi : i < (w.atSide s).length := by simpa using h2
      rw [List.getElem_map]
      refine Prod.ext ?_ ?_
      · show (((v n).atSide s)[i]).1 = f n (((w.atSide s)[i]).1)
        rw [← hpos w s i hi, hf n s i, hpos (v n) s i h1]
      · have := congrArg (fun l => l[i]?) (hm.1 n s)
        simpa [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hi]
          using this
  · have : ∀ᶠ n in atTop, ∀ x ∈ w.breaks, ∀ y ∈ w.breaks, x < y → f n x < f n y := by
      rw [Finset.eventually_all]
      intro x _
      rw [Finset.eventually_all]
      intro y _
      by_cases hxy : x < y
      · filter_upwards [(htend x).eventually_lt (htend y) hxy] with n hn _
        exact hn
      · exact Eventually.of_forall fun n h => absurd h hxy
    filter_upwards [this] with n hn x hx y hy hxy
    exact hn x hx y hy hxy

end IGBlueprint.Lib.N8_1StageAlign
