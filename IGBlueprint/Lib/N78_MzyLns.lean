import IGBlueprint.Lib.N78_MxvLnk
import IGBlueprint.Lib.N78_MxvPlc
import IGBlueprint.Lib.N78_MscSde

/-!
# Node 78.1, `TrialBackStep`: the lens of a seed exists if the seed is on its side

`up`: a side lens at `s`, moved by a translate. **`lens_of_side`**: the converse of `N78_Mxv.place_lens`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N36_2Fin (dl project_dl liftMap_dl H_sub)
open IGBlueprint.Lib.N78_Mxl (LensAt lensProp_lifts translate_translate translate_zero lifts_translate incident_pas)
open IGBlueprint.Lib.N78_Mxv (near)

attribute [-instance] IGBlueprint.curveTopology

variable {e : Exp} {a b c d : Passage} {i j : Bool} {x : DirectedPair} {l : Lens} {s : ℂ}

/-- A lens moved by a translate. -/
theorem up (hc : ProperLine c.pos) (hd : ProperLine d.pos) (m : ℤ) (h : sideLensProp c d s l) :
    (dl l m).incident (c.translate m) (d.translate m) ∧ (∃ u ∈ H, u.im = 1 ∧ (dl l m).liftMap u = deck m s) ∧ deck m s ∈ points (dl l m).dom := by
  obtain ⟨h1, ⟨u, hu, hu1, eu⟩, h3⟩ := h
  obtain ⟨g1, g2⟩ := N36_2Fin.incident_dl (j := m) hc (N77_2Fin.proper_deck hc m) hd (N77_2Fin.proper_deck hd m)
    (show (c.translate m).pos = _ from rfl) (show (d.translate m).pos = _ from rfl) h1
  exact ⟨g2, ⟨u, hu, hu1, by rw [liftMap_dl g1 (H_sub hu), eu]⟩, ⟨s, h3, rfl⟩⟩

/-- **A side lens of the held path at a logarithm of the seed is the lens of the seed, up to a translate.** -/
theorem lens_of_side (h0 : orderedLifts (liftA x) (liftB x) x) (ho : orderedLifts a b (pr x j, pr x (!j))) (hs : Complex.exp s = Complex.exp (e.logSeed i))
    (hl : ∃ l, sideLensProp (sidePair a b (near e j i)).1 (sidePair a b (near e j i)).2 s l) : ∃ l, lensProp e x i l := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨m, hm⟩ := N78_FlfFin.deck_of_exp hs.symm
  have hc := N77_2Fin.core_of_ordered ho
  have hc1 : ProperLine (a.translate 1).pos := N77_2Fin.proper_deck hc.lf 1
  cases j
  · rw [show (∃ l, lensProp e x i l) ↔ ∃ l, ∃ k, LensAt e a b i k l from exists_congr fun l => lensProp_lifts h0 (show orderedLifts a b x from ho)]
    cases hs : e.side i
    · have e1 : near e false i = false := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨g1, g2, g3⟩ := up hc.lg hc1 m hl
      rw [← hm] at g2 g3
      refine ⟨dl l m, m, ?_, g2, g3⟩
      rw [hs, ite_eq_right (by simp)]
      rwa [N78_Mxl.translate_translate] at g1
    · have e1 : near e false i = true := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨g1, g2, g3⟩ := up hc.lf hc.lg m hl
      rw [← hm] at g2 g3
      refine ⟨dl l m, m, ?_, g2, g3⟩
      rw [hs, ite_eq_left rfl]
      exact g1
  · have ho' : orderedLifts b (a.translate 1) x :=
      N77_2Fin.ordered_of_core ho.2.1 (N78_Mxl.lifts_translate ho.1 1) (Msc.swap_core hc)
    rw [show (∃ l, lensProp e x i l) ↔ ∃ l, ∃ k, LensAt e b (a.translate 1) i k l from exists_congr fun l => lensProp_lifts h0 ho']
    cases hs : e.side i
    · have e1 : near e true i = true := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨g1, g2, g3⟩ := up hc.lf hc.lg m hl
      rw [← hm] at g2 g3
      refine ⟨dl l m, m - 1, ?_, g2, g3⟩
      rw [hs, ite_eq_right (by simp), N78_Mxl.translate_translate, show m - 1 + 1 = m by ring]
      exact g1
    · have e1 : near e true i = false := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨g1, g2, g3⟩ := up hc.lg hc1 m hl
      rw [← hm] at g2 g3
      refine ⟨dl l m, m, ?_, g2, g3⟩
      rw [hs, ite_eq_left rfl]
      exact g1

end IGBlueprint.Lib.N78_Mzy
