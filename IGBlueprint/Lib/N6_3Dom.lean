import IGBlueprint.Lib.N6_3Altered
import IGBlueprint.Lib.N6_3Null
import IGBlueprint.Lib.N6_3Line

/-!
# Node 6.3: domination of the line from `y` by the terminal reference

IG.tex 2370-2374 and 2401-2404: "We transfer a terminal null event for the adjacent opening
`(v,u)` from infinity. By the opening comparison and Theorem 3.2 it is null for the terminal germ
of an adjacent `(u,v)` chord from any fixed real `y` to infinity. [...] On this event the interval
comparison gives absolute continuity of the restricted law of `B` with respect to the adjacent
chord."

* `OpeningNull k u v`: the opening comparison as used here: null terminal germ sets of the
  terminal reference stay null when the opening is translated. It is a hypothesis of this file.
* `adj_null_from`: from the first clause of 3.2 and `OpeningNull`, the reversed adjacent chord
  from `y` charges no null terminal germ set of the reference.
* `dom_altered`: a line `B` from `y` in the altered field, whose moved law is the chord law of its
  word, has its reversal in a null terminal germ set only on a null event, when it misses one of
  the strips over `[-M-y, -e]` of radius `rad n`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3Dom
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N6_3Interval

/-- **The opening comparison** (IG.tex 2372), as used in node 6.3: null terminal germ sets of the
terminal reference stay null when the opening is translated. -/
def OpeningNull (k u v : ℝ) : Prop :=
  ∀ (y : ℝ) (G : Set Curve), N6_3.Germ N6_3.stubSeq G → N6_3.termRef k u v G = 0 →
    N6_3.termRef k u v ((fun c : Curve => c.map (translate y)) ⁻¹' G) = 0

theorem rev_map_translate (c : Curve) (y : ℂ) :
    (c.map (translate y)).rev = c.rev.map (translate y) :=
  N3_2.rev_map isCompact_univ (subset_univ _) (N5_2.continuous_translate y).continuousOn

theorem measurableSet_transRev {G : Set Curve} (hG : N6_3.Germ N6_3.stubSeq G) (y : ℂ) :
    MeasurableSet {c : Curve | (c.map (translate y)).rev ∈ G} :=
  (N17_2Rev.continuous_rev.comp
    (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate y))).measurable
    (N6_3.measurableSet_of_germ hG)

theorem translate_neg_cancel (y : ℂ) : translate y ∘ translate (-y) = id := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((z + -y + y : ℂ) : Sph) = (z : Sph)
    congr 1
    ring

/-- **The adjacent chord from `y` charges no null terminal germ set** of the reference, given
the first clause of 3.2 and the opening comparison. -/
theorem adj_null_from {k L R : ℝ}
    (hrev : (adjLaw k L R).map Curve.rev = N6_3.termRef k R L) (hopen : OpeningNull k R L)
    (y : ℝ) {G : Set Curve} (hG : N6_3.Germ N6_3.stubSeq G) (h0 : N6_3.termRef k R L G = 0) :
    chordal k (Word.adjacent L R) {c | (c.map (translate y)).rev ∈ G} = 0 := by
  have hT : MeasurableSet ((fun c : Curve => c.map (translate y)) ⁻¹' G) :=
    (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate _)).measurable
      (N6_3.measurableSet_of_germ hG)
  have e : {c : Curve | (c.map (translate y)).rev ∈ G} =
      Curve.rev ⁻¹' ((fun c : Curve => c.map (translate y)) ⁻¹' G) := by
    ext c
    simp only [Set.mem_ofPred_eq, mem_preimage, rev_map_translate]
  rw [e, ← Measure.map_apply N17_2Rev.continuous_rev.measurable hT]
  show (adjLaw k L R).map Curve.rev _ = 0
  rw [hrev]
  exact hopen y G hG h0

/-- **Domination of the line from `y` in the altered field.** If the moved line has the chord law
of its word, then its reversal lies in a null terminal germ set of the reference only on a null
event, once it misses one of the strips over `[-M-y, -e]`. -/
theorem dom_altered {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} {M y e : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (hy : M + 1 < y) (he : 0 < e)
    (he1 : e < 1) (hL : -2 < w.total .left) (hR : -2 < w.total .right)
    (hrev : (adjLaw k (w.total .left) (w.total .right)).map Curve.rev =
      N6_3.termRef k (w.total .right) (w.total .left))
    (hopen : OpeningNull k (w.total .right) (w.total .left))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → Curve}
    (hBm : AEMeasurable (fun ω => (B ω).map (translate (-y))) P)
    (hBlaw : P.map (fun ω => (B ω).map (translate (-y))) =
      chordal k ((N7_1H.stepsOf k (pairWord w (y - e) y
        (-2 - w.total .left - w.total .right))).word k y 0))
    {G : Set Curve} (hG : N6_3.Germ N6_3.stubSeq G)
    (h0 : N6_3.termRef k (w.total .right) (w.total .left) G = 0) :
    P ({ω | ∃ n : ℕ, (B ω).map (translate (-y)) ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n))} ∩
      (fun ω => (B ω).rev) ⁻¹' G) = 0 := by
  set Bm : Ω → Curve := fun ω => (B ω).map (translate (-y)) with hBmdef
  set T : Set Curve := {c : Curve | (c.map (translate y)).rev ∈ G} with hTdef
  have hT : MeasurableSet T := measurableSet_transRev hG y
  have hB : ∀ ω, (Bm ω).map (translate y) = B ω := by
    intro ω
    rw [hBmdef, N61_1.map_comp_curve (N5_2.continuous_translate _)
      (N5_2.continuous_translate _), translate_neg_cancel, N61_1.map_id_curve]
  have hsub : {ω | ∃ n : ℕ, Bm ω ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n))} ∩
      (fun ω => (B ω).rev) ⁻¹' G ⊆
      ⋃ n : ℕ, Bm ⁻¹' (T ∩ MissS (Strip (-M - y) (-e) (N6_3.rad n))) := by
    rintro ω ⟨⟨n, hn⟩, hg⟩
    refine mem_iUnion.2 ⟨n, ?_, hn⟩
    show ((Bm ω).map (translate y)).rev ∈ G
    rw [hB]
    exact hg
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  refine nonpos_iff_eq_zero.1 ((Measure.le_map_apply hBm _).trans ?_)
  rw [hBlaw]
  have hequiv := N6_3Altered.equiv_altered hk hcomp hM hy he he1 (N6_3.rad_pos n) hL hR
  have hadj : ((chordal k (Word.adjacent (w.total .left) (w.total .right))).restrict
      (MissS (Strip (-M - y) (-e) (N6_3.rad n)))) T = 0 := by
    rw [Measure.restrict_apply hT]
    exact measure_mono_null inter_subset_left (adj_null_from hrev hopen y hG h0)
  have h1 := hequiv.1 hadj
  rw [Measure.restrict_apply hT] at h1
  exact h1.le

end IGBlueprint.Lib.N6_3Dom
