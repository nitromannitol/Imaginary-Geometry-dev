import IGBlueprint.Lib.N79_1RulHldEnd
import IGBlueprint.Lib.N79_1RulOrdAsm

/-!
# Step 1b of 79.1: `HoldStep` from statements at single contacts

The line and its next copy are an ordered pair in the sense of `N79_1RulOrd` (gap `r`), so `CopyStep` follows from the local rule at the contacts of
the line with its copy: `CopyMeetStep` in the strip, `CopyBaseStep` on the inner edge. They have the form of `MeetStep` and `BaseStep` of
`OrderStep`, with the copy in the place of the other line. `SkipStep` is `MarkStep` of `OrderStep` for the first line and `SkipSecondStep` for the second.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N79_1Rul N79_1RulOrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext)

/-- **Open.** Contacts of a line with its next copy in the open strip: the local rule, with the readings which differ by `r`. -/
def CopyMeetStep : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A : Curve), I.graphAt p h s A →
  ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1,
    let x := full p s 0 A
    let y := full p s 1 A
    x.pos u = y.pos v → (x.pos u).re ∈ Ioo 0 I.modulus → Contact p.q x y u v

/-- **Open.** Contacts of a line with its next copy on the inner edge: the copy does not go below the line. -/
def CopyBaseStep : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A : Curve), I.graphAt p h s A →
  ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1,
    let x := full p s 0 A
    let y := full p s 1 A
    x.pos u = y.pos v → (x.pos u).re = 0 → (∀ w ≤ v, y.pos w ∈ closure (upSet x.pos)) →
      ¬ ∃ᶠ w in 𝓝[>] v, y.pos w ∈ downSet x.pos

/-- **Open.** The second line meets the inner edge at most between `driver` and `driver + 2π`, as far as the next intervals are concerned. -/
def SkipSecondStep : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.graphAt p h true A →
  ∀ y ∈ Icc (I.force - fullTurn) I.driver ∪ Icc (I.driver + fullTurn) (I.force + fullTurn), pt ((y : ℂ) * Complex.I) ∉ A.trace

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window}

/-- **A line and its next copy form an ordered pair.** -/
theorem copy_pair (hp : p.good) (hI : 0 < I.modulus) {s : Bool} {A : Curve} (gA : I.graphAt p h s A)
    (hMeet : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (full p s 0 A).pos u = (full p s 1 A).pos v →
      ((full p s 0 A).pos u).re ∈ Ioo 0 I.modulus → Contact p.q (full p s 0 A) (full p s 1 A) u v)
    (hBase : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (full p s 0 A).pos u = (full p s 1 A).pos v →
      ((full p s 0 A).pos u).re = 0 → (∀ w ≤ v, (full p s 1 A).pos w ∈ closure (upSet (full p s 0 A).pos)) →
        ¬ ∃ᶠ w in 𝓝[>] v, (full p s 1 A).pos w ∈ downSet (full p s 0 A).pos)
    (mA : ∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ A.openTrace)
    (hthin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, A.run r ∉ I.base) :
    Pair p.q I.modulus (full p s 0 A) (full p s 1 A) (deck 0 (value (I.start s))) (deck 1 (value (I.start s))) := by
  have GA := graph_of hI gA
  have hT : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  have ex : ∀ u, (full p s 0 A).pos u = deck 0 (ext A u) := fun _ => rfl
  have ey : ∀ v, (full p s 1 A).pos v = deck 1 (ext A v) := fun _ => rfl
  have split : ∀ {u v}, (full p s 0 A).pos u = (full p s 1 A).pos v →
      (ext A u).re = (ext A v).re ∧ (ext A u).im = (ext A v).im + fullTurn := by
    intro u v e
    rw [ex, ey] at e
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    rw [deck_re, deck_re] at h1
    rw [deck_im, deck_im] at h2
    exact ⟨h1, by push_cast at h2; linarith⟩
  have ne : ∀ {u v}, (full p s 0 A).pos u = (full p s 1 A).pos v → u ≠ v := by
    rintro u _ e rfl; have := (split e).2; linarith
  have hedge : ∀ u v, (full p s 0 A).pos u = (full p s 1 A).pos v → ((full p s 0 A).pos u).re < I.modulus := by
    intro u v e
    by_contra hn
    rw [ex, deck_re] at hn
    have hre := (split e).1
    have late : ∀ w, ¬ (ext A w).re < I.modulus → 1 ≤ w := by
      intro w hw
      by_contra h1
      rcases lt_or_ge w 0 with h2 | h2
      · rw [GA.re_neg h2] at hw; linarith [not_lt.1 hw]
      · exact hw (GA.re_mid ⟨h2, not_le.1 h1⟩).2
    have hu := late u hn
    have hv := late v (hre ▸ hn)
    rw [GA.re_ge hu, GA.re_ge hv] at hre
    exact ne e (by linarith)
  have hmark : ∀ u v, (full p s 0 A).pos u = (full p s 1 A).pos v → 0 ≤ ((full p s 0 A).pos u).re →
      u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 := by
    intro u v e h0
    have h1 := hedge u v e
    have h2 := e
    rw [ex, ey] at h2
    rw [ex, deck_re] at h0 h1
    have hre := (split e).1
    have hu := GA.time_of h0 h1
    have hv := GA.time_of (hre ▸ h0) (hre ▸ h1)
    have h3 : 0 < u := by
      refine lt_of_le_of_ne hu.1 fun hu0 => ?_
      have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun hv0 => ne e (hu0.symm.trans hv0)
      rw [← hu0, GA.ext_zero] at h2
      refine mA (0 - 1) s ⟨v, ⟨hv0, hv.2⟩, ?_⟩
      rw [← GA.pt_ext ⟨hv.1, hv.2.le⟩, deck_back h2.symm]
    have h4 : 0 < v := by
      refine lt_of_le_of_ne hv.1 fun hv0 => ?_
      rw [← hv0, GA.ext_zero] at h2
      refine mA (1 - 0) s ⟨u, ⟨h3, hu.2⟩, ?_⟩
      rw [← GA.pt_ext ⟨hu.1, hu.2.le⟩, deck_back h2]
    exact ⟨⟨h3, hu.2⟩, h4, hv.2⟩
  refine ⟨GA.line s 0, GA.line s 1, ?_, ?_, fun u v e hr => ?_, fun u v e h0 hup => ?_, hedge, fun u v huv => ?_⟩
  · rw [deck_im, deck_im]; push_cast; linarith
  · show -(if s then p.d else 0) - ((1 : ℤ) : ℝ) * p.r < -(if s then p.d else 0) - ((0 : ℤ) : ℝ) * p.r
    have h1 := hp.2.1
    have h2 := hp.2.2
    push_cast; linarith
  · obtain ⟨hu, hv⟩ := hmark u v e hr.1.le
    exact hMeet u hu v hv e hr
  · obtain ⟨hu, hv⟩ := hmark u v e h0.ge
    exact hBase u hu v hv e h0 hup
  · have key : ∃ r ∈ Ioo u v, (ext A r).re ≠ 0 := by
      rcases lt_or_ge u 0 with h1 | h1
      · obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min huv h1)
        have h3 := hr2.trans_le (min_le_right _ _)
        exact ⟨r, ⟨hr1, hr2.trans_le (min_le_left _ _)⟩, by rw [GA.re_neg h3]; exact h3.ne⟩
      rcases lt_or_ge u 1 with h2 | h2
      · obtain ⟨r, hr, hb⟩ := hthin u (min v 1) h1 (lt_min huv h2) (min_le_right _ _)
        have hrI : r ∈ Icc (0:ℝ) 1 := ⟨h1.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
        refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, fun h0 => hb ?_⟩
        rw [← GA.pt_ext hrI]; exact ⟨_, h0, rfl⟩
      · obtain ⟨r, hr1, hr2⟩ := exists_between huv
        exact ⟨r, ⟨hr1, hr2⟩, by rw [GA.re_ge (h2.trans hr1.le)]; have := h2.trans hr1.le; linarith⟩
    obtain ⟨r, hr, h0⟩ := key
    exact ⟨r, hr, by rw [ex, deck_re]; exact h0⟩

/-- The order of two lines is read off their positions. -/
theorem lower_congr {a a' b b' : Passage} (ha : a.pos = a'.pos) (hb : b.pos = b'.pos) (hl : a.lower b) : a'.lower b' := by
  have e1 : a.above = a'.above := congrArg upSet ha
  have e2 : a.below = a'.below := congrArg downSet ha
  have e3 : b.above = b'.above := congrArg upSet hb
  have e4 : b.below = b'.below := congrArg downSet hb
  unfold Passage.lower at hl ⊢
  rwa [← e1, ← e2, ← e3, ← e4, ← ha, ← hb]

/-- `CopyStep` from the contacts of a line with its copy. -/
theorem copyStep_of (hMeet : CopyMeetStep) (hBase : CopyBaseStep) (hMark : MarkStep) : CopyStep := by
  intro p hp hL I hI hs hm second
  filter_upwards [held_graph hI (hL I hI hs) (receiveStep I hI _), ae_restrict_of_ae (hMeet p hp hL I hI hs),
    ae_restrict_of_ae (hBase p hp hL I hI hs), ae_restrict_of_ae (hMark p hp hL I hI hs)] with h g h1 h2 h3
  obtain ⟨m1, -, m3⟩ := h3 _ _ g
  have h4 := (copy_pair hp hI.2.2.2.1 g (h1 _ _ g) (h2 _ _ g) m1 m3).lower
  have h5 : (full p (!second) 0 (held second (I.experiment p h))).pos = (I.extendedLine (held second (I.experiment p h))).pos :=
    funext fun t => deck_zero _
  exact lower_congr h5 rfl h4

/-- `SkipStep` from `MarkStep` (first line) and `SkipSecondStep` (second line). -/
theorem skipStep_of (hMark : MarkStep) (hSec : SkipSecondStep) : SkipStep := by
  intro p hp hL I hI hs hm second
  filter_upwards [held_graph hI (hL I hI hs) (receiveStep I hI _), ae_restrict_of_ae (hMark p hp hL I hI hs),
    ae_restrict_of_ae (hSec p hp hL I hI hs)] with h g h1 h2 y hy ht
  cases second
  · exact h2 _ g y hy ht
  · obtain ⟨hy1, hy2⟩ : y ∈ Icc (I.force - fullTurn) I.force ∧ y ∉ ({I.driver} : Set ℝ) := hy
    refine Set.disjoint_left.1 ((h1 _ _ g).2.1 rfl) ⟨ht, fun e => hy2 ?_⟩ ⟨_, ⟨y, hy1, rfl⟩, rfl⟩
    have e' : pt ((y : ℂ) * Complex.I) = I.start false := (mem_singleton_iff.1 e).trans g.2.1
    have h5 := congrArg (fun z => (value z).im) e'
    rw [start_value] at h5
    simpa [N79_1Cross.value_pt] using h5

/-- **`HoldStep` from four parts.** `MarkStep` is the part of `OrderStep`. -/
theorem holdStep_of_parts (hMeet : CopyMeetStep) (hBase : CopyBaseStep) (hMark : MarkStep) (hSec : SkipSecondStep) : N79_1Rul.HoldStep :=
  holdStep_of (copyStep_of hMeet hBase hMark) (skipStep_of hMark hSec)

end IGBlueprint.Lib.N79_1RulHld
