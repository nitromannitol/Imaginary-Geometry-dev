import IGBlueprint.Lib.N79_1RulNulEnd
import IGBlueprint.Lib.N78_MhdOrd
import IGBlueprint.Lib.N78_MhdDef

/-!
# Node 78.1, `pair_agree_boundary`: the strip off both paths of an ordered pair

`room I X`: the strip off all lifts of both paths. `exists_seat`: up to a translation a point of it lies between two consecutive lines, one of each path.
`chart_of`: the component there has a chart from `H`, continuous up to the line, whose boundary runs, off finitely many points, along one of the two lines
or along a free piece of an edge. `comp_look`: it is read as a component of `pairDomain`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 N29_1 N29_5Fin N79_1RulWal N79_1RulHld N79_1Rul N79_1Rul.Law N79_1Rul.Rai N79_1Rul.Nea N79_1RulNul
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (E cover map_facts)

variable {I : AnnularCut} {X : DirectedPair} {A B : Curve} {M e e' Y Y' : ℝ} {f g : ℝ → ℂ} {U : Set ℂ}

/-- The strip off all lifts of both paths. -/
def room (I : AnnularCut) (X : DirectedPair) : Set ℂ := {w ∈ I.openStrip | look I w ∈ pairDomain (I, X)}

theorem points_off (hI : I.marked) (P : Arm A e I.modulus Y) :
    points (off I A) = pt ⁻¹' (I.region \ inRegion I A) := by
  have hcont : ContinuousOn (I.logPoint ∘ value) A.trace := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h1 := (N80_3Fin.Grw.cont_log hI) _ (P.re t ht)
    rw [P.run_pt ht]
    refine ContinuousWithinAt.comp (t := {w | w.re ∈ Icc 0 I.modulus}) h1 (N74_1Full.continuousAt_value' _).continuousWithinAt ?_
    rintro _ ⟨s, hs, rfl⟩; exact P.re s hs
  have hset : IsOpen (pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' A.trace)) := by
    have h1 : IsOpen (pt ⁻¹' I.region) := by rw [← (map_facts hI).2.2]; exact (cover hI).isOpen_image
    have h2 : IsClosed ((I.logPoint ∘ value) '' A.trace) :=
      ((isClosed_trace A).isCompact.image_of_continuousOn hcont).isClosed
    exact h1.inter (h2.isOpen_compl.preimage OnePoint.continuous_coe)
  exact hset.interior_eq

/-- The lines of an ordered pair with their order. -/
structure Rank (I : AnnularCut) (X : DirectedPair) (Y₁ Y₂ : ℝ) : Prop where
  mark : I.marked
  one : Arm X.1 I.driver I.modulus Y₁
  two : Arm X.2 I.force I.modulus Y₂
  low : Below (ext X.1) (ext X.2)
  high : Below (ext X.2) (deck 1 ∘ ext X.1)

theorem rank_of (hI : I.marked) (o : I.ordered X) : ∃ Y₁ Y₂, Rank I X Y₁ Y₂ := by
  obtain ⟨P, Q⟩ := N78_Mhd.arms_of hI.2.2.2.1 (X := X.1) (A := X.2) o
  have h0 := o.2.2 0
  have e : ∀ B : Curve, ((I.extendedLine B).translate 0).pos = ext B := fun B => by
    funext t; show deck 0 _ = _; simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]; rfl
  refine ⟨_, _, hI, P, Q, ?_, ?_⟩
  · have h4 : downSet ((I.extendedLine X.1).translate 0).pos ⊆ downSet ((I.extendedLine X.2).translate 0).pos ∧
      upSet ((I.extendedLine X.2).translate 0).pos ⊆ upSet ((I.extendedLine X.1).translate 0).pos := ⟨h0.1.1, h0.1.2.1⟩
    rw [e, e] at h4; exact h4
  · have h4 : downSet ((I.extendedLine X.2).translate 0).pos ⊆ downSet (deck (0 + 1) ∘ ext X.1) ∧
      upSet (deck (0 + 1) ∘ ext X.1) ⊆ upSet ((I.extendedLine X.2).translate 0).pos := ⟨h0.2.1.1, h0.2.1.2.1⟩
    rw [e] at h4; exact h4

namespace Rank
variable {Y₁ Y₂ : ℝ} (R : Rank I X Y₁ Y₂)
include R

theorem dom : pairDomain (I, X) = points (off I X.1) ∩ points (off I X.2) := by
  rw [points_off R.mark R.one, points_off R.mark R.two]
  ext z; show _ ∧ _ ↔ (_ ∧ _) ∧ (_ ∧ _)
  simp only [mem_union, not_or]; tauto

theorem isOpen_dom : IsOpen (pairDomain (I, X)) := by
  rw [R.dom]; exact (off_spec R.mark R.one).1.inter (off_spec R.mark R.two).1

theorem mem {w : ℂ} (hw : w ∈ I.openStrip) :
    look I w ∈ pairDomain (I, X) ↔ (∀ n : ℤ, w ∉ range (deck n ∘ ext X.1)) ∧ ∀ n : ℤ, w ∉ range (deck n ∘ ext X.2) := by
  have h1 := (off_spec R.mark R.one).2.2 w hw
  have h2 := (off_spec R.mark R.two).2.2 w hw
  rw [R.dom]
  exact ⟨fun h => ⟨(h1.1 h.1).2, (h2.1 h.2).2⟩, fun h => ⟨h1.2 ⟨hw, h.1⟩, h2.2 ⟨hw, h.2⟩⟩⟩

theorem mem_room {w : ℂ} : w ∈ room I X ↔ w ∈ I.openStrip ∧ (∀ n : ℤ, w ∉ range (deck n ∘ ext X.1)) ∧ ∀ n : ℤ, w ∉ range (deck n ∘ ext X.2) :=
  ⟨fun h => ⟨h.1, (R.mem h.1).1 h.2⟩, fun h => ⟨h.1, (R.mem h.1).2 h.2⟩⟩

theorem isOpen_room : IsOpen (room I X) := (cover R.mark).diff.continuousOn.isOpen_inter_preimage isOpen_strip R.isOpen_dom

theorem sub_clear (i : Bool) : room I X ⊆ clear I (pr X i) := fun w hw => ⟨hw.1, by
  have h := hw.2; rw [R.dom] at h; cases i; exacts [h.1, h.2]⟩

end Rank

theorem look_deck (j : ℤ) (w : ℂ) : look I (deck j w) = look I w := look_dk j w

theorem deck_room {w : ℂ} (hw : w ∈ room I X) (j : ℤ) : deck j w ∈ room I X :=
  ⟨I.deck_mem_openStrip j hw.1, by rw [look_deck]; exact hw.2⟩

/-- Two consecutive lines, one of each path: `f` a lift of the path `i`, `g` of the other. -/
structure Seat2 (I : AnnularCut) (X : DirectedPair) (f g : ℝ → ℂ) (i : Bool) (m n : ℤ) (e e' Y Y' : ℝ) : Prop where
  two : Two f g e e' I.modulus Y Y'
  next : Below g (deck 1 ∘ f)
  hf : f = deck m ∘ ext (pr X i)
  hg : g = deck n ∘ ext (pr X (!i))

theorem deck_comp (m n : ℤ) (f : ℝ → ℂ) : deck m ∘ (deck n ∘ f) = deck (m + n) ∘ f := by
  funext t; simp only [Function.comp, deck]; push_cast; ring

theorem Below.deck {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (n : ℤ) :
    Below (IGBlueprint.deck n ∘ f) (IGBlueprint.deck n ∘ g) := by
  have e : ∀ z, IGBlueprint.deck n (IGBlueprint.deck (-n) z) = z := fun z => by simp only [IGBlueprint.deck]; push_cast; ring
  have k : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ z, (z ∈ upSet (IGBlueprint.deck n ∘ f) ↔ IGBlueprint.deck (-n) z ∈ upSet f) ∧
      (z ∈ downSet (IGBlueprint.deck n ∘ f) ↔ IGBlueprint.deck (-n) z ∈ downSet f) := fun hf z => by
    have := side_deck hf 0 n (IGBlueprint.deck (-n) z)
    rwa [e, zero_add, deck_zero_comp] at this
  exact ⟨fun z hz => ((k hg z).2).2 (h.1 (((k hf z).2).1 hz)), fun z hz => ((k hf z).1).2 (h.2 (((k hg z).1).1 hz))⟩

namespace Seat2
variable {i : Bool} {m n : ℤ} (S : Seat2 I X f g i m n e e' Y Y')
include S

theorem self : Below f (deck 1 ∘ f) := S.two.b.trans S.next

theorem self' : Below (deck (-1) ∘ g) f := by
  have h := Below.deck S.two.G.proper (N29_2.properLine_deck S.two.F.proper 1) S.next (-1)
  rwa [deck_comp, show (-1 : ℤ) + 1 = 0 by norm_num, deck_zero_comp] at h

theorem free {z : ℂ} (hz : z ∈ Gap f g) : (∀ k : ℤ, z ∉ range (deck k ∘ f)) ∧ ∀ k : ℤ, z ∉ range (deck k ∘ g) := by
  refine ⟨gap_free S.two.F.proper S.self ⟨hz.1, S.next.1 hz.2⟩, fun k => ?_⟩
  have h1 : Below (deck (-1) ∘ g) (deck 1 ∘ (deck (-1) ∘ g)) := by
    rw [deck_comp, show (1 : ℤ) + -1 = 0 by norm_num, deck_zero_comp]; exact S.self'.trans S.two.b
  have h2 : z ∈ Gap (deck (-1) ∘ g) (deck 1 ∘ (deck (-1) ∘ g)) := by
    rw [deck_comp, show (1 : ℤ) + -1 = 0 by norm_num, deck_zero_comp]; exact ⟨S.self'.2 hz.1, hz.2⟩
  have := gap_free (N29_2.properLine_deck S.two.G.proper (-1)) h1 h2 (k + 1)
  rwa [deck_comp, show k + 1 + -1 = k by ring] at this

theorem gap_room {Y₁ Y₂ : ℝ} (R : Rank I X Y₁ Y₂) {z : ℂ} (hz : z ∈ Gap f g) (hs : z ∈ I.openStrip) : z ∈ room I X := by
  obtain ⟨h1, h2⟩ := S.free hz
  have k1 : ∀ k : ℤ, z ∉ range (deck k ∘ ext (pr X i)) := fun k => by
    have := h1 (k - m); rwa [S.hf, deck_comp, sub_add_cancel] at this
  have k2 : ∀ k : ℤ, z ∉ range (deck k ∘ ext (pr X (!i))) := fun k => by
    have := h2 (k - n); rwa [S.hg, deck_comp, sub_add_cancel] at this
  refine R.mem_room.2 ⟨hs, ?_⟩
  cases i
  exacts [⟨k1, k2⟩, ⟨k2, k1⟩]

theorem off_lines {Y₁ Y₂ : ℝ} (R : Rank I X Y₁ Y₂) {z : ℂ} (hz : z ∈ room I X) : z ∉ range f ∧ z ∉ range g := by
  obtain ⟨-, h1, h2⟩ := R.mem_room.1 hz
  rw [S.hf, S.hg]
  cases i
  exacts [⟨h1 m, h2 n⟩, ⟨h2 m, h1 n⟩]

/-- **The component at a point of the gap.** -/
theorem comp {Y₁ Y₂ : ℝ} (R : Rank I X Y₁ Y₂) {w : ℂ} (hw : w ∈ room I X) (hG : w ∈ Gap f g) :
    Comp f g I.modulus (connectedComponentIn (room I X) w) := by
  set U := connectedComponentIn (room I X) w with hU
  have hUc : U ⊆ room I X := connectedComponentIn_subset _ _
  have hUp : IsPreconnected U := isPreconnected_connectedComponentIn
  have hwU : w ∈ U := mem_connectedComponentIn hw
  refine ⟨⟨hUp, fun z hz => ⟨?_, ?_⟩, fun z hz => (hUc hz).1⟩, R.isOpen_room.connectedComponentIn, ⟨w, hwU⟩, fun z hz hzG hre => ?_⟩
  · exact stay_up S.two.F.proper hUp (fun x hx => (S.off_lines R (hUc hx)).1) hwU hG.1 hz
  · exact stay_down S.two.G.proper hUp (fun x hx => (S.off_lines R (hUc hx)).2) hwU hG.2 hz
  · have h1 : IsPreconnected (insert z U) := hUp.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
    exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hwU) (insert_subset (S.gap_room R hzG hre) hUc) (mem_insert _ _)

theorem look_inj (hI : I.marked) {z w : ℂ} (hz : z ∈ Gap f g) (hw : w ∈ Gap f g) (hzs : z ∈ I.openStrip) (hws : w ∈ I.openStrip)
    (h : look I z = look I w) : z = w := by
  obtain ⟨j, hj⟩ := (map_facts hI).2.1 z hzs w hws h
  have hj' : w = deck j z := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
  have k : ∀ {z}, z ∈ Gap f g → z ∈ Gap f (deck 1 ∘ f) := fun h => ⟨h.1, S.next.1 h.2⟩
  exact ((hj').trans (gap_inj S.two.F.proper S.self (k hz) (hj' ▸ k hw))).symm

end Seat2

/-- Up to a translation a point of the room lies between two consecutive lines. -/
theorem exists_seat {Y₁ Y₂ : ℝ} (R : Rank I X Y₁ Y₂) {w : ℂ} (hw : w ∈ room I X) :
    ∃ (k : ℤ) (f g : ℝ → ℂ) (i : Bool) (m n : ℤ) (e e' Y Y' : ℝ), Seat2 I X f g i m n e e' Y Y' ∧ deck k w ∈ Gap f g := by
  have L1 := line_of R.one 0
  have L2 := line_of R.two 0
  have L1' := line_of R.one 1
  rw [deck_zero_comp] at L1 L2
  have hs : Below (ext X.1) (deck 1 ∘ ext X.1) := R.low.trans R.high
  obtain ⟨-, h1, h2⟩ := R.mem_room.1 hw
  obtain ⟨w', hG, he⟩ := (bijOn_gap L1.proper hs).surjOn (show Complex.exp w ∈ Slit (ext X.1) from by
    rintro (h | ⟨_, ⟨t, rfl⟩, h⟩)
    · exact Complex.exp_ne_zero _ h
    · obtain ⟨n, hn⟩ := exp_eq_deck h.symm
      exact h1 n ⟨t, hn.symm⟩)
  obtain ⟨k, rfl⟩ := exp_eq_deck he
  obtain ⟨-, -, h2'⟩ := R.mem_room.1 (deck_room hw k)
  have h3 := h2' 0
  rw [deck_zero_comp] at h3
  by_cases hu : deck k w ∈ upSet (ext X.2)
  · exact ⟨k, _, _, true, 0, 1, _, _, _, _, ⟨⟨L2, L1', R.high, R.one.wide⟩, Below.deck L1.proper L2.proper R.low 1,
      (deck_zero_comp _).symm, rfl⟩, hu, hG.2⟩
  · have hd : deck k w ∈ downSet (ext X.2) := by
      by_contra hd
      exact h3 (by have := L2.proper.sides.2.2.2; first | exact (mem_range_of_notMem L2.proper hu hd))
    exact ⟨k, _, _, false, 0, 0, _, _, _, _, ⟨⟨L1, L2, R.low, R.one.wide⟩, R.high, (deck_zero_comp _).symm, (deck_zero_comp _).symm⟩, hG.1, hd⟩

/-- **A component of the room is read as a component of the domain.** -/
theorem comp_look {Y₁ Y₂ : ℝ} (R : Rank I X Y₁ Y₂) {z : ℂ} (hz : z ∈ room I X) :
    look I '' connectedComponentIn (room I X) z = connectedComponentIn (pairDomain (I, X)) (look I z) := by
  have hI := R.mark
  have hE := cover hI
  have hcont : ContinuousOn (look I) I.openStrip := hE.diff.continuousOn
  set U := connectedComponentIn (room I X) z with hUd
  have hUR : U ⊆ room I X := connectedComponentIn_subset _ _
  have hUs : U ⊆ I.openStrip := fun w hw => (hUR hw).1
  have hUo : IsOpen U := R.isOpen_room.connectedComponentIn
  have hUp : IsPreconnected U := isPreconnected_connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hUS : look I '' U ⊆ pairDomain (I, X) := by rintro _ ⟨w, hw, rfl⟩; exact (hUR hw).2
  refine Subset.antisymm ((hUp.image _ (hcont.mono hUs)).subset_connectedComponentIn ⟨z, hzU, rfl⟩ hUS) ?_
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_image hI hUo hUs)
    ⟨_, mem_connectedComponentIn hz.2, z, hzU, rfl⟩ ?_
  rintro w ⟨hw, hwS⟩
  have hwS := connectedComponentIn_subset _ _ hwS
  obtain ⟨v, hv, rfl⟩ : w ∈ E I '' I.openStrip := by
    rw [R.dom] at hwS; exact (off_spec hI R.one).2.1 hwS.1
  have hvR : v ∈ room I X := ⟨hv, hwS⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 R.isOpen_room v hvR
  obtain ⟨_, ⟨a, ha, rfl⟩, u, hu, he⟩ := _root_.mem_closure_iff.1 hw _
    (isOpen_image hI isOpen_ball fun w hw => (hball hw).1) ⟨v, mem_ball_self hr, rfl⟩
  obtain ⟨j, hj⟩ := (map_facts hI).2.1 a (hball ha).1 u (hUs hu) he.symm
  have hj' : u = deck j a := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
  have hc : Continuous (deck j) := by unfold deck; fun_prop
  have h1 : deck j '' ball v r ⊆ U := by
    rw [hUd, connectedComponentIn_eq hu]
    refine ((convex_ball v r).isPreconnected.image _ hc.continuousOn).subset_connectedComponentIn ⟨a, ha, hj'.symm⟩ ?_
    rintro _ ⟨b, hb, rfl⟩; exact deck_room (hball hb) j
  exact ⟨deck j v, h1 ⟨v, mem_ball_self hr, rfl⟩, look_deck j v⟩

end IGBlueprint.Lib.N78_Mue
