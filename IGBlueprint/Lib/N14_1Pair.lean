import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N15_6
import IGBlueprint.S05

/-!
# Node 14.1: the two flow lines of one field (IG.tex 6735-6745)

Let `h` have the field law of the left marginal word `wL = w.more 0 2`, `L = graphPath k wL h` and
`R = graphPath k wR (h - 2λ)` with `wR = w.more 2 0`.

* `pathOf_graphPath`: a graph path of a field with the field law of an ordered word is a `PathOf`;
* `pathOf_left`, `pathOf_right`: `L` and `R` are paths of `wL` and `wR` (the latter by
  `field_more`);
* `pair_marginals`: the law of `(L, R)` has marginals `chordal k wL` and `chordal k wR`;
* `pair_reads`: for `κ < 4` (or `κ = 4` with `Raywise` words) node 5.3 applies with `d = 2λ`: each
  path, given the other with its field, reads the second word with weight `2λ/λ - 2 = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- **A graph path of a field with the field law is a path of the word.** -/
theorem pathOf_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} (hh : HasLawOn P h (w.field k)) :
    PathOf k w P h (fun ω => graphPath k w (h ω)) := by
  obtain ⟨hGm, hG⟩ := N15_6.fieldGraph_graphPath hk hw
  set Φ : HField → Curve × HField := fun g => (graphPath k w g, g) with hΦ
  have hΦm : Measurable Φ := hGm.prodMk measurable_id
  refine ⟨hΦm.comp_aemeasurable hh.1, ?_⟩
  show P.map (Φ ∘ h) = paired k w
  rw [← AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hh.1, hh.2,
    ← N37_3.paired_snd hk hw, Measure.map_map hΦm measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := paired k w)]
  refine Measure.map_congr ?_
  filter_upwards [hG] with p hp
  show (graphPath k w p.2, p.2) = p
  rw [hp]

/-- The left path. -/
def pathL (k : ℝ) (w : Word) (h : HField) : Curve := graphPath k (w.more 0 2) h

/-- The right path: the flow line of `h - 2λ`. -/
def pathR (k : ℝ) (w : Word) (h : HField) : Curve :=
  graphPath k (w.more 2 0) (shift h (-(2 * lam k)))

theorem hasLawOn_id (μ : Measure HField) : HasLawOn μ id μ :=
  ⟨aemeasurable_id, Measure.map_id⟩

theorem pathOf_left {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    PathOf k (w.more 0 2) ((w.more 0 2).field k) id (pathL k w) :=
  pathOf_graphPath hk (ordered_more' hw 0 2) (hasLawOn_id _)

theorem measurable_shift_c (c : ℝ) : Measurable fun T : HField => shift T c :=
  N25_2.measurable_add_fld _

theorem pathOf_right {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    PathOf k (w.more 2 0) ((w.more 0 2).field k) (fun g => shift g (-(2 * lam k)))
      (pathR k w) := by
  refine pathOf_graphPath hk (ordered_more' hw 2 0) ⟨(measurable_shift_c _).aemeasurable, ?_⟩
  rw [field_more]

/-- The law of the pair `(L, R)`. -/
def pairLaw (k : ℝ) (w : Word) : Measure (Curve × Curve) :=
  ((w.more 0 2).field k).map fun g => (pathL k w g, pathR k w g)

theorem measurable_pathL {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    Measurable (pathL k w) :=
  (N15_6.fieldGraph_graphPath hk (ordered_more' hw 0 2)).1

theorem measurable_pathR {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    Measurable (pathR k w) :=
  (N15_6.fieldGraph_graphPath hk (ordered_more' hw 2 0)).1.comp (measurable_shift_c _)

/-- **The marginals of the pair.** -/
theorem pair_marginals {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (pairLaw k w).map Prod.fst = chordal k (w.more 0 2) ∧
    (pairLaw k w).map Prod.snd = chordal k (w.more 2 0) := by
  have hm := (measurable_pathL hk hw).prodMk (measurable_pathR hk hw)
  constructor
  · unfold pairLaw
    rw [Measure.map_map measurable_fst hm, ← N15_6.paired_fst hk (ordered_more' hw 0 2),
      ← (pathOf_left hk hw).2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (pathOf_left hk hw).1]
    rfl
  · unfold pairLaw
    rw [Measure.map_map measurable_snd hm, ← N15_6.paired_fst hk (ordered_more' hw 2 0),
      ← (pathOf_right hk hw).2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (pathOf_right hk hw).1]
    rfl

theorem isProb_field {k : ℝ} (w : Word) : IsProbabilityMeasure ((w.more 0 2).field k) :=
  N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3.locInt_mean k _)

theorem lam_pos' {k : ℝ} (hk : 0 < k) : 0 < lam k := by
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- **Node 5.3 for the two flow lines** (separating height `2λ`, weight `0`). -/
theorem pair_reads {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) :
    let P := (w.more 0 2).field k
    Conditional P (pathL k w) (fun g => (pathR k w g, shift g (-(2 * lam k))))
        (ReadsSecond k .right (w.more 2 0) 0) ∧
      Conditional P (pathR k w) (fun g => (pathL k w g, g))
        (ReadsSecond k .left (w.more 0 2) 0) := by
  intro P
  have hd : 0 < 2 * lam k := by have := lam_pos' hk.1; linarith
  have hw0 : 2 * lam k / lam k - 2 = 0 := by
    have := lam_pos' hk.1
    field_simp
    ring
  have h := n5_3 P (isProb_field w) k (2 * lam k) hk hd (w.more 0 2) (w.more 2 0)
    (legal_more' hw (le_refl 0) zero_le_two) (legal_more' hw zero_le_two (le_refl 0))
    (diffBy_more k w) h4 id (pathL k w) (pathR k w) (pathOf_left hk.1 hw.1) (pathOf_right hk.1 hw.1)
  rw [hw0] at h
  exact h


theorem isProb_pairLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (pairLaw k w) := by
  haveI := isProb_field (k := k) w
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_pathL hk hw).prodMk (measurable_pathR hk hw)).aemeasurable).2 inferInstance

/-- **14.1 from the two remaining facts**: the law of the two flow lines is a `Bichord`, and
`Bichord` laws are unique. -/
theorem n14_1_of_pair {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hB : Bichord k w (pairLaw k w))
    (hU : ∀ ν ν', Bichord k w ν → Bichord k w ν' → ν = ν') :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f k (w.more 2 0) :=
  n14_1_of hk.1 hw.1 hf ⟨pairLaw k w, hB, pair_marginals hk.1 hw.1⟩ hU

end IGBlueprint.Lib.N14_1
