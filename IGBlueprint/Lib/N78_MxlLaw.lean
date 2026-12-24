import IGBlueprint.Lib.N78_MxlTrn
import IGBlueprint.Lib.N78_TrlFinSed
import IGBlueprint.Lib.N81_1FinRsv

/-!
# Node 78.1: the lens of a seed is unique, and its law at every translate

* `lens_unique`: two lenses of one seed are at the same translate, have the same domain and the same chart on the closed half plane; `lensProp_unique`.
* `lensProp_lifts`: `lensProp` can be read in any pair of ordered lifts.
* `PairAt p A M k`: the clauses of `pairComponents` between the translates `k` and `k + 1` of the held line. `pairAt_of`: they hold for every `k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mxl
open IGBlueprint IGBlueprint.E3 IGBlueprint.SeedM IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N36_2Fin (dl dk)

variable {e : Exp} {a b a' b' : Passage} {j : Bool} {l l' : Lens} {k k' : ℤ} {x : DirectedPair}

/-! ### The lens is unique -/

theorem core_next {f g : ℝ → ℂ} (h : Core f g) (k : ℤ) : Core (deck k ∘ g) (deck (k + 1) ∘ f) := by
  have h1 : Core g (deck 1 ∘ f) := ⟨h.lg, proper_deck h.lf 1, h.hi, below_trans h.lf h.lg h.lo 1, h.n2,
    fun s t hst hsub => h.n1 s t hst ((sub_trans 1).1 hsub)⟩
  have h2 := h1.trans k
  rwa [deck_comp] at h2

theorem incident_pas {c d : Passage} (hc : ProperLine c.pos) (hd : ProperLine d.pos) :
    l.incident c d ↔ l.incident (pas c.pos) (pas d.pos) :=
  incident_congr (a' := pas c.pos) (c' := pas d.pos) hc hd (OrderIso.refl ℝ) (OrderIso.refl ℝ) rfl rfl l

/-- **One lens for each seed**, at one translate. -/
theorem lens_unique (h : orderedLifts a b x) (hl : LensAt e a b j k l) (hl' : LensAt e a b j k' l') :
    k = k' ∧ points l.dom = points l'.dom ∧ EqOn l.chart l'.chart (closure half) := by
  obtain rfl := one_level h hl hl'
  have hc := core_of_ordered h
  have key : ∀ c d : Passage, Core c.pos d.pos → l.incident c d → l'.incident c d →
      points l.dom = points l'.dom ∧ EqOn l.chart l'.chart (closure half) := by
    intro c d hcd h1 h2
    obtain ⟨-, ⟨u, hu, hu1, hz⟩, hm⟩ := hl
    obtain ⟨-, ⟨u', hu', hu1', hz'⟩, hm'⟩ := hl'
    refine ⟨?_, lens_eq hcd ((incident_pas hcd.lf hcd.lg).1 h1) ((incident_pas hcd.lf hcd.lg).1 h2) hm hm' hu hu' hu1 hu1' hz hz'⟩
    obtain ⟨q, -, hq⟩ := h1.2.1
    obtain ⟨q', -, hq'⟩ := h2.2.1
    rw [hq] at hm ⊢
    rw [hq'] at hm' ⊢
    exact (connectedComponentIn_eq hm).trans (connectedComponentIn_eq hm').symm
  refine ⟨rfl, ?_⟩
  have h1 := hl.1
  have h2 := hl'.1
  have c0 : Core (a.translate k).pos (b.translate k).pos := hc.trans k
  have c1 : Core (b.translate k).pos (a.translate (k + 1)).pos := core_next hc k
  split_ifs at h1 h2
  · exact key _ _ c0 h1 h2
  · exact key _ _ c1 h1 h2

theorem lensProp_unique (h : orderedLifts (liftA x) (liftB x) x) (hl : lensProp e x j l) (hl' : lensProp e x j l') :
    points l.dom = points l'.dom ∧ EqOn l.chart l'.chart (closure half) := by
  obtain ⟨k, h1⟩ := lensProp_iff_at.1 hl
  obtain ⟨k', h2⟩ := lensProp_iff_at.1 hl'
  exact (lens_unique h h1 h2).2

/-! ### Any pair of ordered lifts gives the same lenses -/

/-- Two pairs of ordered lifts differ by one translation and changes of time. -/
theorem ordered_same (h : orderedLifts a b x) (h' : orderedLifts a' b' x) :
    ∃ (n : ℤ) (o o' : ℝ ≃o ℝ), a'.pos = deck n ∘ a.pos ∘ o ∧ b'.pos = deck n ∘ b.pos ∘ o' := by
  obtain ⟨n, o, ho⟩ := lift_unique h.1 h'.1
  obtain ⟨m, o', ho'⟩ := lift_unique h.2.1 h'.2.1
  have c := core_of_ordered h
  have c' := core_of_ordered h'
  have d : Core (deck n ∘ a.pos) (deck n ∘ deck (m - n) ∘ b.pos) := by
    have h1 := c'.time o.symm o'.symm
    have e1 : a'.pos ∘ o.symm = deck n ∘ a.pos := by rw [ho]; funext t; simp
    have e2 : b'.pos ∘ o'.symm = deck n ∘ deck (m - n) ∘ b.pos := by
      rw [ho', deck_comp, add_sub_cancel]; funext t; simp
    rwa [e1, e2] at h1
  have d' := d.trans (-n)
  rw [deck_comp, deck_comp, neg_add_cancel, deck_zero_comp, deck_zero_comp] at d'
  have hm := c.sheet d'
  exact ⟨n, o, o', ho, by rw [ho', show m = n by omega]⟩

theorem lensAt_same (h : orderedLifts a b x) (h' : orderedLifts a' b' x) :
    ∃ n : ℤ, ∀ (e : Exp) (j : Bool) (k : ℤ) (l : Lens), LensAt e a' b' j k l ↔ LensAt e a b j (k + n) l := by
  obtain ⟨n, o, o', ho, ho'⟩ := ordered_same h h'
  have c := core_of_ordered h
  refine ⟨n, fun e j k l => ?_⟩
  have pa (i : ℤ) : ProperLine (a.translate i).pos := proper_deck c.lf i
  have pb (i : ℤ) : ProperLine (b.translate i).pos := proper_deck c.lg i
  have ea (i : ℤ) : (a'.translate i).pos = (a.translate (i + n)).pos ∘ o := by
    show deck i ∘ a'.pos = (deck (i + n) ∘ a.pos) ∘ o
    rw [ho, deck_comp]; rfl
  have eb (i : ℤ) : (b'.translate i).pos = (b.translate (i + n)).pos ∘ o' := by
    show deck i ∘ b'.pos = (deck (i + n) ∘ b.pos) ∘ o'
    rw [ho', deck_comp]; rfl
  unfold LensAt
  refine and_congr_left' ?_
  split_ifs
  · exact incident_congr (pa _) (pb _) o o' (ea k) (eb k) l
  · have := incident_congr (pb _) (pa _) o' o (eb k) (ea (k + 1)) l
    rwa [show k + 1 + n = k + n + 1 by ring] at this

/-- **`lensProp` in any pair of ordered lifts.** -/
theorem lensProp_lifts (h0 : orderedLifts (liftA x) (liftB x) x) (h : orderedLifts a b x) :
    lensProp e x j l ↔ ∃ k, LensAt e a b j k l := by
  obtain ⟨n, hn⟩ := lensAt_same h h0
  rw [lensProp_iff_at]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨_, (hn e j k l).1 hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - n, (hn e j _ l).2 (by rwa [sub_add_cancel])⟩

/-! ### The law of the lenses at every translate -/

theorem dk_dk (k : ℤ) (y : Sph) : dk k (dk (-k) y) = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show dk k (dk (-k) (pt w)) = pt w
    rw [N36_2Fin.dk_pt, N36_2Fin.dk_pt]
    have h := N36_2Fin.tw_neg (fullTurn * ((-k : ℤ) : ℝ)) w
    rw [show -(fullTurn * ((-k : ℤ) : ℝ)) = fullTurn * (k : ℝ) by push_cast; ring] at h
    rw [h]

theorem dl_dl (l : Lens) (k : ℤ) : dl (dl l (-k)) k = l := by
  have hd : ∀ w : ℂ, deck k (deck (-k) w) = w := fun w => by simp only [deck]; push_cast; ring
  have h1 : (dl (dl l (-k)) k).dom = l.dom := by
    apply TopologicalSpace.Opens.ext
    show deck k '' (deck (-k) '' points l.dom) = points l.dom
    rw [image_image]; simp [hd]
  have h2 : (dl (dl l (-k)) k).chart = l.chart := funext fun z => dk_dk k (l.chart z)
  have h3 : (dl (dl l (-k)) k).turn = l.turn := rfl
  cases l
  simp only at h1 h2 h3 ⊢
  exact congr (congr (congrArg Lens.mk h1) h2) h3

/-- The clauses of `pairComponents` between the translates `k` and `k + 1` of the held line. -/
def PairAt (p : PairParameters) (A : Curve) (M : Measure Curve) (k : ℤ) : Prop :=
  let a := (heldLift A).translate k
  let c := (heldLift A).translate (k + 1)
  let L := {l : Lens | l.incident a c ∧ l.scaled}
  let part := fun (l : Lens) B => l.traversal ((relativeLift (heldLift A) B).translate k).packedLine
  (∀ U, IsComp (a.gapRegion c) U → ∃ l ∈ L, points l.dom = U) ∧
    (∀ l ∈ L, HasLawOn M (part l) (chordal p.q p.word)) ∧
    AcrossLenses M (fun l => l ∈ L) part ∧
    (∀ᵐ B ∂M, let b := (relativeLift (heldLift A) B).translate k
      orderedLifts a b (A, B) ∧
      (∀ l ∈ L, l.crosses b.packedLine) ∧
      ∀ l j, l ∈ L → j ∈ L → a.packedLine.precedes l.exit j.entry →
        b.packedLine.precedes l.exit j.entry)

/-- **The law of the lenses at every translate.** -/
theorem pairAt_of {p : PairParameters} {A : Curve} {M : Measure Curve} (hA : (heldLift A).line) (h : pairComponents p A M) (k : ℤ) :
    PairAt p A M k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set a := heldLift A with ha
  have pa := (proper_of_line hA).1
  have pp (i : ℤ) : ProperLine (a.translate i).pos := proper_deck pa i
  -- a lens at `k` is the translate of a lens at `0`
  have hdown : ∀ l : Lens, l.incident (a.translate k) (a.translate (k + 1)) → l.scaled →
      (dl l (-k)).incident a (a.translate 1) ∧ (dl l (-k)).scaled := by
    intro l hl hs
    refine ⟨(N36_2Fin.incident_dl (j := -k) (pp k) pa (pp (k + 1)) (pp 1) ?_ ?_ hl).2, N36_2Fin.scaled_dl.2 hs⟩
    · show a.pos = deck (-k) ∘ deck k ∘ a.pos
      rw [deck_comp, neg_add_cancel, deck_zero_comp]
    · show deck 1 ∘ a.pos = deck (-k) ∘ deck (k + 1) ∘ a.pos
      rw [deck_comp, show -k + (k + 1) = 1 by ring]
  have hup : ∀ l : Lens, l.incident a (a.translate 1) → l.scaled →
      N29_7Fin.LiftOK l ∧ (dl l k).incident (a.translate k) (a.translate (k + 1)) ∧ (dl l k).scaled := by
    intro l hl hs
    obtain ⟨i1, i2⟩ := N36_2Fin.incident_dl (j := k) pa (pp k) (pp 1) (pp (k + 1)) rfl
      (show deck (k + 1) ∘ a.pos = deck k ∘ deck 1 ∘ a.pos by rw [deck_comp]) hl
    exact ⟨i1, i2, N36_2Fin.scaled_dl.2 hs⟩
  -- the traversals agree
  have hpart : ∀ᵐ B ∂M, ∀ l : Lens, l.incident (a.translate k) (a.translate (k + 1)) → l.scaled →
      (dl l (-k)).traversal (relativeLift a B).packedLine = l.traversal ((relativeLift a B).translate k).packedLine := by
    filter_upwards [h4] with B hB l hl hs
    obtain ⟨d1, d2⟩ := hdown l hl hs
    have hc := hB.2.1 _ ⟨d1, d2⟩
    have := Root811.Piece.trav_dl d1.1 (hup _ d1 d2).1 (proper_of_line hB.1.2.1.1).1 hc k
    rw [dl_dl] at this
    exact this.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro U ⟨z, hz, rfl⟩
    have hz0 : deck (-k) z ∈ a.gapRegion (a.translate 1) := by
      have s1 := (side_deck pa k (-k) z).1
      have s2 := (side_deck pa (k + 1) (-k) z).2
      rw [show k + -k = 0 by ring, deck_zero_comp] at s1
      rw [show k + 1 + -k = 1 by ring] at s2
      exact ⟨s1.2 hz.1, s2.2 hz.2⟩
    obtain ⟨l, ⟨hl, hs⟩, hd⟩ := h1 _ ⟨_, hz0, rfl⟩
    obtain ⟨-, i2, i3⟩ := hup l hl hs
    refine ⟨dl l k, ⟨i2, i3⟩, ?_⟩
    have hm : z ∈ points (dl l k).dom := by
      show z ∈ deck k '' points l.dom
      rw [hd]
      exact ⟨_, mem_connectedComponentIn hz0, by simp only [deck]; push_cast; ring⟩
    obtain ⟨q, -, hq⟩ := i2.2.1
    rw [hq] at hm ⊢
    exact connectedComponentIn_eq hm
  · rintro l ⟨hl, hs⟩
    have h5 := h2 _ (hdown l hl hs)
    have h6 : (fun B => (dl l (-k)).traversal (relativeLift a B).packedLine) =ᵐ[M]
        fun B => l.traversal ((relativeLift a B).translate k).packedLine := hpart.mono fun B hB => hB l hl hs
    exact ⟨h5.1.congr h6, (Measure.map_congr h6).symm.trans h5.2⟩
  · intro n l hl hi
    have h5 := h3 n (fun i => dl (l i) (-k)) (fun i => hdown _ (hl i).1 (hl i).2) fun i i' hii => by
      refine hi (TopologicalSpace.Opens.ext ?_)
      have h7 : points (dl (l i) (-k)).dom = points (dl (l i') (-k)).dom := congrArg points hii
      exact (N36_2Fin.dH (-k)).injective.image_injective h7
    exact h5.congr fun i => hpart.mono fun B hB => hB (l i) (hl i).1 (hl i).2
  · filter_upwards [h4] with B hB
    have ho : orderedLifts a (relativeLift a B) (A, B) := hB.1
    have hp := (ho.2.2 k).2.2.2.2
    exact ⟨ordered_translate ho k, fun l hl => hp.2.2.2.2.2.1 l hl.1, fun l j hl hj hlj => (hp.2.2.2.2.2.2 l j hl.1 hj.1 hlj).2⟩

end IGBlueprint.Lib.N78_Mxl
