import IGBlueprint.Lib.N78_MxvLaw
import IGBlueprint.Lib.N78_MxlLaw
import IGBlueprint.Lib.N78_BonRay

/-!
# Node 78.1, `WorldStep`: the lens of a seed seen from the held path

The words of a trial (`lensProp`, `chartSeed`, `auxLaw`) use the lifts of `(x.1, x.2)`. The experiment of `OneField` uses the lift `a` of the held path and the
lift `b` of the moving path in the gap of `a`. For `j = false` these are the same, for `j = true` the ordered lifts of `x` are `b` and `a + 1`.

**`place`**: the lens of the seed `i` is, up to a translate, a side lens of the pair `(a, b)` at a logarithm `s` of the seed, with the same chart seed, the same
map to the plane and the same law of the ray. `gap_hel`: `s` lies in a lens of the gap of `a`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N36_2Fin (dl project_dl liftMap_dl H_sub)
open IGBlueprint.Lib.N78_Mxl (LensAt lensProp_lifts translate_translate translate_zero lifts_translate incident_pas)
open IGBlueprint.Lib.N78_Mof (Hel)

attribute [-instance] IGBlueprint.curveTopology

variable {e : Exp} {a b c d : Passage} {i j : Bool} {x : DirectedPair} {l l' : Lens} {s : ℂ}

/-- The side of the seed `i`, seen from the held path `j`. -/
def near (e : Exp) (j i : Bool) : Bool := e.side i != j

/-- A lens between two translates, moved down. -/
theorem down (hc : ProperLine c.pos) (hd : ProperLine d.pos) {m : ℤ} (hi : l.incident (c.translate m) (d.translate m))
    (hu : ∃ u ∈ H, u.im = 1 ∧ l.liftMap u = s) (hs : s ∈ points l.dom) :
    N29_7Fin.LiftOK l ∧ sideLensProp c d (deck (-m) s) (dl l (-m)) := by
  have e1 : ∀ f : Passage, f.pos = deck (-m) ∘ (f.translate m).pos := fun f => by
    show f.pos = deck (-m) ∘ deck m ∘ f.pos
    rw [N77_2Fin.deck_comp, neg_add_cancel, deck_zero_comp]
  obtain ⟨h1, h2⟩ := N36_2Fin.incident_dl (j := -m) (N77_2Fin.proper_deck hc m) hc (N77_2Fin.proper_deck hd m) hd (e1 c) (e1 d) hi
  obtain ⟨u, hu, hu1, eu⟩ := hu
  exact ⟨h1, h2, ⟨u, hu, hu1, by rw [liftMap_dl h1 (H_sub hu), eu]⟩, ⟨s, hs, rfl⟩⟩

/-- **The lens of the seed is a side lens of the held path, up to a translate.** -/
theorem place_lens (h0 : orderedLifts (liftA x) (liftB x) x) (ho : orderedLifts a b (pr x j, pr x (!j))) (hl : lensProp e x i l) :
    ∃ m : ℤ, N29_7Fin.LiftOK l ∧
      sideLensProp (sidePair a b (near e j i)).1 (sidePair a b (near e j i)).2 (deck (-m) (e.logSeed i)) (dl l (-m)) := by
  have hc := N77_2Fin.core_of_ordered ho
  have hc1 : ProperLine (a.translate 1).pos := N77_2Fin.proper_deck hc.lf 1
  cases j
  · obtain ⟨k, h1, h2, h3⟩ := (lensProp_lifts h0 (show orderedLifts a b x from ho)).1 hl
    cases hs : e.side i
    · rw [hs, ite_eq_right (by simp)] at h1
      have e1 : near e false i = false := by unfold near; rw [hs]; rfl
      rw [e1]
      exact ⟨k, down hc.lg hc1 (by rwa [translate_translate, add_comm k 1] at *) h2 h3⟩
    · rw [hs, ite_eq_left rfl] at h1
      have e1 : near e false i = true := by unfold near; rw [hs]; rfl
      rw [e1]
      exact ⟨k, down hc.lf hc.lg h1 h2 h3⟩
  · have ho' : orderedLifts b (a.translate 1) x :=
      N77_2Fin.ordered_of_core ho.2.1 (lifts_translate ho.1 1) (Msc.swap_core hc)
    obtain ⟨k, h1, h2, h3⟩ := (lensProp_lifts h0 ho').1 hl
    cases hs : e.side i
    · rw [hs, ite_eq_right (by simp), translate_translate] at h1
      have e1 : near e true i = true := by unfold near; rw [hs]; rfl
      rw [e1]
      exact ⟨k + 1, down hc.lf hc.lg h1 h2 h3⟩
    · rw [hs, ite_eq_left rfl] at h1
      have e1 : near e true i = false := by unfold near; rw [hs]; rfl
      rw [e1]
      exact ⟨k, down hc.lg hc1 h1 h2 h3⟩

/-- Two side lenses at one point have one chart. -/
theorem side_same (hcd : SeedM.Core c.pos d.pos) (h1 : sideLensProp c d s l) (h2 : sideLensProp c d s l') : EqOn l.chart l'.chart (closure half) := by
  obtain ⟨i1, ⟨u, hu, hu1, hz⟩, hm⟩ := h1
  obtain ⟨i2, ⟨u', hu', hu1', hz'⟩, hm'⟩ := h2
  exact SeedM.lens_eq hcd ((incident_pas hcd.lf hcd.lg).1 i1) ((incident_pas hcd.lf hcd.lg).1 i2) hm hm' hu hu' hu1 hu1' hz hz'

/-- The two lines of a side are a pair of the same kind. -/
theorem side_core (ho : orderedLifts a b (pr x j, pr x (!j))) (n : Bool) : SeedM.Core (sidePair a b n).1.pos (sidePair a b n).2.pos := by
  cases n
  · exact SeedM.core_of_ordered (N77_2Fin.ordered_of_core ho.2.1 (lifts_translate ho.1 1) (Msc.swap_core (N77_2Fin.core_of_ordered ho)))
  · exact SeedM.core_of_ordered ho

/-- **A lens of a trial in the words of the experiment.** -/
theorem place {p : PairParameters} (hp : p.good) (h0 : orderedLifts (liftA x) (liftB x) x) (ho : orderedLifts a b (pr x j, pr x (!j)))
    (hl : ∃ l, lensProp e x i l) :
    let S := sidePair a b (near e j i)
    ∃ s, Complex.exp s = Complex.exp (e.logSeed i) ∧ (∃ l, sideLensProp S.1 S.2 s l) ∧ sideSeed S.1 S.2 s = chartSeed e x i ∧ chartSeed e x i ∈ H ∧
      (∀ z ∈ closure H, (sideLens S.1 S.2 s).project z = (lensOf e x i).project z) ∧ auxLaw p e x i = sideRayLaw p (e.side i) i (chartSeed e x i) := by
  intro S
  have hl0 : lensProp e x i (lensOf e x i) := Classical.epsilon_spec hl
  obtain ⟨m, hok, hm⟩ := place_lens (j := j) h0 ho hl0
  set s := deck (-m) (e.logSeed i) with hs
  have hex : ∃ l, sideLensProp S.1 S.2 s l := ⟨_, hm⟩
  have h1 : sideLensProp S.1 S.2 s (sideLens S.1 S.2 s) := Classical.epsilon_spec hex
  have hc := side_core ho (near e j i)
  have he : EqOn (dl (lensOf e x i) (-m)).chart (sideLens S.1 S.2 s).chart (closure half) := side_same hc hm h1
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
  have hlm : ∀ z ∈ closure H, (dl (lensOf e x i) (-m)).liftMap z = (sideLens S.1 S.2 s).liftMap z := fun z hz => by
    show unpack ((dl (lensOf e x i) (-m)).chart (pt z)) = unpack ((sideLens S.1 S.2 s).chart (pt z))
    rw [he (hcl z hz)]
  have hu : chartSeed e x i ∈ H ∧ (lensOf e x i).liftMap (chartSeed e x i) = e.logSeed i :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x i).liftMap u = e.logSeed i) (hl0.2.1.imp fun u hu => ⟨hu.1, hu.2.2⟩)
  have hv : sideSeed S.1 S.2 s ∈ H ∧ (sideLens S.1 S.2 s).liftMap (sideSeed S.1 S.2 s) = s :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (sideLens S.1 S.2 s).liftMap u = s) (h1.2.1.imp fun u hu => ⟨hu.1, hu.2.2⟩)
  have hu' : (sideLens S.1 S.2 s).liftMap (chartSeed e x i) = s := by
    rw [← hlm _ (subset_closure hu.1), liftMap_dl hok (H_sub hu.1), hu.2]
  have hseed : sideSeed S.1 S.2 s = chartSeed e x i := (SeedM.liftMap_diff h1.1.1).2.1 hv.1 hu.1 (hv.2.trans hu'.symm)
  refine ⟨s, N29_5Fin.exp_deck _ _, hex, hseed, hu.1, fun z hz => ?_, ?_⟩
  · have h3 : (dl (lensOf e x i) (-m)).project z = (sideLens S.1 S.2 s).project z := by
      show Complex.exp (Lens.liftMap _ z) = Complex.exp (Lens.liftMap _ z)
      rw [hlm z hz]
    rw [← h3, project_dl]
  · unfold auxLaw
    rw [ite_eq_left ⟨hl, (N78_Bon.flow_both hp hl).1⟩]
    rfl

/-- **A point of a side lens lies in a lens of the gap of the held path.** -/
theorem gap_hel (ho : orderedLifts a b (pr x j, pr x (!j))) {n : Bool} (hl : ∃ l, sideLensProp (sidePair a b n).1 (sidePair a b n).2 s l) :
    s ∈ a.gapRegion (a.translate 1) ∧ ∃ l, gapLensProp a s l := by
  obtain ⟨l, hi, -, hs⟩ := hl
  have hc := N77_2Fin.core_of_ordered ho
  have h1 := N78_Mxl.gap_strip (SeedM.core_of_ordered ho) 0
  simp only [deck_zero_comp, zero_add] at h1
  have key : points l.dom ⊆ (sidePair a b n).1.gapRegion (sidePair a b n).2 := by
    obtain ⟨q, -, hq⟩ := hi.2.1
    rw [hq]; exact connectedComponentIn_subset _ _
  have hg : s ∈ a.gapRegion (a.translate 1) := by
    cases n
    · exact h1.2 (key hs)
    · exact h1.1 (key hs)
  refine ⟨hg, ?_⟩
  obtain ⟨m, ⟨hm, hsc⟩, hd⟩ := (N77_1Fin.clauses ho).1 _ ⟨_, hg, rfl⟩
  have hsd : s ∈ points m.dom := by rw [hd]; exact mem_connectedComponentIn hg
  exact ⟨m, hm, hsc, hsd, (N77_1Fin.Lin.lift_ok hc hm).surj hsd⟩

end IGBlueprint.Lib.N78_Mxv
