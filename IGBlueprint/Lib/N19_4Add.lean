import IGBlueprint.Lib.N6_1Law
import InteractingSLE.Spec.Sec4.ZeroMarks

/-!
# 19.4 (c1), step (a): marks of weight zero do not change the chordal law

* `pathOf_killed_congr`: the path read off a killed drive only sees the driver and the lifetime;
* `chordal_eq_of_zero`: if `w'` is `w` with some marks of weight zero deleted (order embeddings
  `eL`, `eR` of the kept marks), then `chordal q w = chordal q w'`. One evolution of `w` (Leo's
  `exists_isIntegratedSLEEvolution`) is, after deletion (`IsIntegratedSLEEvolution.compEmb`), an
  evolution of `w'` with the same driver and lifetime, and both chordal laws are read off it
  (`N6_1.chordal_eq_of_evolves`);
* `addMark l r e = ⟨[(0, l)], [(0, r), (e, 0)]⟩` and `chordal_addMark`: for `e ≥ 0`,
  `chordal q (adjacent l r) = chordal q (addMark l r e)`. This is the passive mark at the new target
  needed by Leo's target change (`Zhan.Retarget.retargetEvolutionStatement`, target at a mark).
-/

noncomputable section

open MeasureTheory Set Filter Topology

open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Add

open IGBlueprint IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1

/-- The path of a killed drive depends only on the driver and the lifetime. -/
theorem pathOf_killed_congr {b b' : Drive} (w w' : Word) (hW : b.W = b'.W)
    (hl : b.life = b'.life) : pathOf (b.killed w) = pathOf (b'.killed w') := by
  have h1 : (b.killed w).W = (b'.killed w').W := funext fun t => by
    simp only [Drive.killed, hW, hl]
  have h2 : (b.killed w).life = (b'.killed w').life := hl
  unfold pathOf
  exact congrArg Curve.ofRaw (raw_congr (by simp only [mkStage, ctrace, h1, h2]) h2)

/-- **Deleting marks of weight zero does not change the chordal law.** -/
theorem chordal_eq_of_zero {q : ℝ} (hq : 0 < q) {w w' : Word} (hw : w.ordered) (hw' : w'.ordered)
    (eL : Fin w'.left.length ↪o Fin w.left.length) (eR : Fin w'.right.length ↪o Fin w.right.length)
    (hxL : ∀ j, w'.xL j = w.xL (eL j)) (hxR : ∀ j, w'.xR j = w.xR (eR j))
    (hρL : ∀ j, w'.ρL j = w.ρL (eL j)) (hρR : ∀ j, w'.ρR j = w.ρR (eR j))
    (hzL : ∀ i, i ∉ range eL → w.ρL i = 0) (hzR : ∀ i, i ∉ range eR → w.ρR i = 0) :
    chordal q w = chordal q w' := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, VL, VR, B, ζ, hE⟩ :=
    InteractingSLE.exists_isIntegratedSLEEvolution hq w.xL w.xR w.ρL w.ρR hw
  have hE' := hE.compEmb eL eR hzL hzR
  rw [show (fun j => w.xL (eL j)) = w'.xL from funext fun j => (hxL j).symm,
    show (fun j => w.xR (eR j)) = w'.xR from funext fun j => (hxR j).symm,
    show (fun j => w.ρL (eL j)) = w'.ρL from funext fun j => (hρL j).symm,
    show (fun j => w.ρR (eR j)) = w'.ρR from funext fun j => (hρR j).symm] at hE'
  obtain ⟨hev, -⟩ := evolves_driveOf (w := w) hq hE
  obtain ⟨hev', -⟩ := evolves_driveOf (w := w') hq hE'
  rw [N6_1.chordal_eq_of_evolves hq hw hev, N6_1.chordal_eq_of_evolves hq hw' hev',
    AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable
      (N2_1.aemeasurable_killed hq hev),
    AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable
      (N2_1.aemeasurable_killed hq hev')]
  congr 1

/-- The adjacent word with a passive right mark at `e`. -/
def addMark (l r e : ℝ) : Word := ⟨[(0, l)], [(0, r), (e, 0)]⟩

theorem ordered_addMark (l r : ℝ) {e : ℝ} (he : 0 ≤ e) : (addMark l r e).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · have hi := Fin.fin_one_eq_zero i
    have hj := Fin.fin_one_eq_zero j
    subst hi; subst hj; exact le_rfl
  · have hi := Fin.fin_one_eq_zero i
    subst hi; exact le_rfl
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xR, addMark]
  · fin_cases i <;> simp [Word.xR, addMark, he]

theorem ordered_adjacent_word (l r : ℝ) : (Word.adjacent l r).ordered := by
  have hL : ∀ i, (Word.adjacent l r).xL i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  have hR : ∀ i, (Word.adjacent l r).xR i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  exact ⟨fun i j _ => by rw [hL, hL], fun i => (hL i).le, fun i j _ => by rw [hR, hR],
    fun i => (hR i).ge⟩

/-- **The passive mark at `e`.** -/
theorem chordal_addMark {q : ℝ} (hq : 0 < q) (l r : ℝ) {e : ℝ} (he : 0 ≤ e) :
    chordal q (Word.adjacent l r) = chordal q (addMark l r e) := by
  refine (chordal_eq_of_zero hq (ordered_addMark l r he) (ordered_adjacent_word l r)
    (Fin.castLEOrderEmb le_rfl) (Fin.castLEOrderEmb (show 1 ≤ 2 by norm_num))
    (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun i hi => ?_) (fun i hi => ?_)).symm
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · exact absurd ⟨i, rfl⟩ hi
  · fin_cases i
    · exact absurd ⟨⟨0, by simp [Word.adjacent]⟩, rfl⟩ hi
    · rfl

end IGBlueprint.Lib.N19_4Add
