import IGBlueprint.Lib.N79_1RulMrkEdg
import IGBlueprint.Lib.N79_1PosOpnPts
import IGBlueprint.Lib.N79_1RulOrdPts
import IGBlueprint.Lib.N79_1RulOrdGrf

/-!
# Step 1b of 79.1: `MarkStep`

`graph_off`: a line of the field does not visit, at a time in `(0,1)`, the points of a countable set of heights of the inner edge, nor an interval of
heights where the datum, with the turn of the line, is constant and at least `lam` in absolute value. **`markStep`** follows: marks and rational heights
are countably many, and for the first line the datum is `lam` and `-lam` on the two intervals between `force - 2π`, `driver` and `force`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulMrk

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec angle_turn)
open IGBlueprint.Lib.N79_1Pos (turn time_in)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne)

variable {I : AnnularCut} {p : PairParameters} {s : Bool}

/-- **Heights which a line of the field does not visit.** -/
theorem graph_off (hp : p.good) (hI : I.marked) (s : Bool) {l u V : ℝ} (hV : ∀ y ∈ Ioo l u, I.leftHeight p y = V)
    (hl : lam p.q ≤ |V + π * chi p.q / 2 + turn p s|) {Q : Set ℝ} (hQ : Q.Countable) :
    ∀ᵐ h ∂I.gaussian p, ∀ A, I.graphAt p h s A → ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Ioo l u ∪ Q, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
  have hord : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have key : ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → |(x : ℝ) - c| < ε →
      (edgeWord p I s c ε x).ready → (I.edgeLine p s c ε x h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1,
        (∃ z : ℂ, (I.edgeLine p s c ε x h).run τ = pt (-Complex.I * z) ∧ ‖z + (c : ℝ)‖ ≤ ε) ∧
          ∀ z ∈ Ioo (-(min u ((c : ℝ) + 2 * ε))) (-(max l ((c : ℝ) - 2 * ε))) ∪ (fun y => -y) '' Q,
            (I.edgeLine p s c ε x h).run τ ≠ pt (-Complex.I * (z : ℝ)) := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases h0 : 0 < ε
    swap
    · exact Eventually.of_forall fun h h1 => absurd h1 h0
    by_cases h2 : 2 * (ε : ℝ) < min π I.modulus
    swap
    · exact Eventually.of_forall fun h _ h1 => absurd h1 h2
    by_cases h3 : |(x : ℝ) - c| < ε
    swap
    · exact Eventually.of_forall fun h _ _ h1 => absurd h1 h3
    by_cases hW : (edgeWord p I s c ε x).ready
    swap
    · exact Eventually.of_forall fun h _ _ _ h1 => absurd h1 hW
    obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
    have hQ' : ((fun y : ℝ => -y) '' Q).Countable := hQ.image _
    have a1 := N79_1RulMrk.ae_wall (l := -(min u ((c : ℝ) + 2 * ε))) (u := -(max l ((c : ℝ) - 2 * ε)))
      (V := V + π * chi p.q / 2 + turn p s) hord hv hW (fun y hy hyc => by
        have b1 := lt_neg.1 hy.2
        have b2 := neg_lt.1 hy.1
        rw [hval y hyc, min_eq_right (b2.trans_le (min_le_right _ _)).le, max_eq_right ((le_max_right _ _).trans_lt b1).le,
          hV (-y) ⟨(le_max_left _ _).trans_lt b1, b2.trans_le (min_le_left _ _)⟩, angle_turn hp]) hl
    have a2 : ∀ᵐ L ∂chordal p.q (edgeWord p I s c ε x), ∀ z ∈ (fun y : ℝ => -y) '' Q, z ≠ -(x : ℝ) → realPt (z - -(x : ℝ)) ∈ L.trace →
        L.finish = realPt (z - -(x : ℝ)) := by
      refine (ae_ball_iff hQ').2 fun z _ => ?_
      by_cases hz : z = -(x : ℝ)
      · exact Eventually.of_forall fun L h => absurd hz h
      · exact (ae_point hord hW (sub_ne_zero.2 hz)).mono fun L h _ => h
    refine (edge_only hp hI (by exact_mod_cast h0) h2 h3 hW isOpen_Ioo hQ' ?_).mono fun h hh _ _ _ _ => hh
    filter_upwards [a1, a2] with L b1 b2 z hz hne
    rcases hz with hz | hz
    · exact b1 _ (by rw [sub_add_cancel]; exact hz) (sub_ne_zero.2 hne)
    · exact b2 z hz hne
  filter_upwards [key] with h hh A g t ht z hz e
  have hb : A.run t ∈ I.base := by rw [e]; exact ⟨_, by simp, rfl⟩
  obtain ⟨c, ε, y, a, b, h0, h2, h3, h4, hW, htb, hb1, hsub⟩ := g.2.2.2.2.2.2 t ⟨ht.1.le, ht.2⟩ hb
  rcases h4 with ⟨h4, -⟩ | ⟨ha, hat, x, rfl⟩
  · exact ht.1.ne' h4
  obtain ⟨hS, hE⟩ := hh c ε x h0 h2 h3 hW
  obtain ⟨τ, hτ, eτ, -⟩ := time_in g.1 hS ha.le hat htb hb1.le hsub
  obtain ⟨⟨w, ew, hw⟩, hoff⟩ := hE τ hτ
  have hturn : ∀ r : ℝ, pt (-Complex.I * ((-r : ℝ) : ℂ)) = pt ((r : ℂ) * Complex.I) := fun r => by
    congr 1; push_cast; ring
  have hwz : w = ((-z : ℝ) : ℂ) := by
    have e1 : pt (-Complex.I * w) = pt (-Complex.I * ((-z : ℝ) : ℂ)) := by rw [hturn, ← ew, eτ, e]
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (OnePoint.coe_injective e1)
  have hε : (0 : ℝ) < ε := by exact_mod_cast h0
  refine hoff (-z) ?_ (by rw [hturn, eτ, e])
  rcases hz with hz | hz
  · rw [hwz, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hw
    have h5 := abs_le.1 hw
    exact .inl ⟨neg_lt_neg (lt_min hz.2 (by linarith)), neg_lt_neg (max_lt hz.1 (by linarith))⟩
  · exact .inr ⟨z, hz, rfl⟩

/-- Countably many heights. -/
theorem graph_countable (hp : p.good) (hI : I.marked) (s : Bool) {Q : Set ℝ} (hQ : Q.Countable) :
    ∀ᵐ h ∂I.gaussian p, ∀ A, I.graphAt p h s A → ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Q, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
  have h0 : lam p.q ≤ |lam p.q - π * chi p.q / 2 - turn p s + π * chi p.q / 2 + turn p s| := by
    rw [show lam p.q - π * chi p.q / 2 - turn p s + π * chi p.q / 2 + turn p s = lam p.q by ring]; exact le_abs_self _
  filter_upwards [graph_off hp hI s (l := 0) (u := 0) (fun y hy => absurd (hy.1.trans hy.2) (lt_irrefl _)) h0 hQ] with h hh A g t ht z hz
  exact hh A g t ht z (.inr hz)

/-! ### The datum between the marks -/

theorem height_first (p : PairParameters) (hs : I.separated) {y : ℝ} (hy : y ∈ Ioo I.driver I.force) :
    I.leftHeight p y = -(π * chi p.q / 2) - lam p.q := by
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hn : ⌊(y - I.driver) / fullTurn⌋ = 0 := Int.floor_eq_zero_iff.2
    ⟨div_nonneg (by linarith [hy.1]) h2.le, (div_lt_one h2).2 (by linarith [hy.2, hs.2])⟩
  unfold AnnularCut.leftHeight
  simp only [hn, Int.cast_zero, mul_zero, sub_zero, zero_mul]
  rw [ite_eq_left hy.2]; ring

theorem height_below (p : PairParameters) (hs : I.separated) {y : ℝ} (hy : y ∈ Ioo (I.force - fullTurn) I.driver) :
    I.leftHeight p y = -(π * chi p.q / 2) + lam p.q := by
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hn : ⌊(y - I.driver) / fullTurn⌋ = -1 := Int.floor_eq_iff.2 (by
    push_cast
    exact ⟨by rw [le_div_iff₀ h2]; linarith [hy.1, hs.1], by rw [neg_add_cancel]; exact div_neg_of_neg_of_pos (by linarith [hy.2]) h2⟩)
  unfold AnnularCut.leftHeight
  simp only [hn, Int.cast_neg, Int.cast_one]
  rw [ite_eq_right (by linarith [hy.1])]; ring

theorem height_above (p : PairParameters) (hs : I.separated) {y : ℝ} (hy : y ∈ Ioo (I.driver + fullTurn) (I.force + fullTurn)) :
    I.leftHeight p y = -(π * chi p.q / 2) - lam p.q - p.r := by
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hn : ⌊(y - I.driver) / fullTurn⌋ = 1 := Int.floor_eq_iff.2 (by
    push_cast
    exact ⟨by rw [le_div_iff₀ h2]; linarith [hy.1], by rw [div_lt_iff₀ h2]; linarith [hy.2, hs.2]⟩)
  unfold AnnularCut.leftHeight
  simp only [hn, Int.cast_one, mul_one, one_mul]
  rw [ite_eq_left (by linarith [hy.2])]; ring

/-! ### The step -/

theorem mark_eq (I : AnnularCut) (j : ℤ) (e : Bool) :
    pt (deck j (value (I.start e))) = pt ((((if e then I.force else I.driver) + fullTurn * j : ℝ) : ℂ) * Complex.I) := by
  rw [N79_1RulOrd.start_value]
  congr 1
  unfold deck
  cases e <;> · simp only [Bool.false_eq_true, ite_false, ite_true]; push_cast; ring

/-- The end of a line is not on the inner edge. -/
theorem finish_off (hI : I.marked) {h : Fld I.window} {A : Curve} (g : I.graphAt p h s A) (z : ℝ) : A.run 1 ≠ pt ((z : ℂ) * Complex.I) := by
  intro e
  obtain ⟨w, hw, ew⟩ := g.2.2.1
  have h1 : w = (z : ℂ) * Complex.I := OnePoint.coe_injective (ew.trans e)
  have h2 : w.re = I.modulus := hw
  rw [h1] at h2
  have := hI.2.2.2.1
  simp at h2
  linarith

/-- **`MarkStep`.** -/
theorem markStep : N79_1RulOrd.MarkStep := by
  intro p hp _ I hI hs
  have hm : 0 < I.modulus := hI.2.2.2.1
  set Q : Set ℝ := range (fun q : ℚ => (q : ℝ)) ∪ range fun x : ℤ × Bool => (if x.2 then I.force else I.driver) + fullTurn * x.1 with hQd
  have hQ : Q.Countable := (countable_range _).union (countable_range _)
  have hl1 : lam p.q ≤ |-(π * chi p.q / 2) - lam p.q + π * chi p.q / 2 + turn p false| := by
    rw [show -(π * chi p.q / 2) - lam p.q + π * chi p.q / 2 + turn p false = -lam p.q by simp only [turn, Bool.false_eq_true, ite_false]; ring, abs_neg]; exact le_abs_self _
  have hl2 : lam p.q ≤ |-(π * chi p.q / 2) + lam p.q + π * chi p.q / 2 + turn p false| := by
    rw [show -(π * chi p.q / 2) + lam p.q + π * chi p.q / 2 + turn p false = lam p.q by simp only [turn, Bool.false_eq_true, ite_false]; ring]; exact le_abs_self _
  filter_upwards [graph_countable hp hI false hQ, graph_countable hp hI true hQ,
    graph_off hp hI false (fun y hy => height_first p hs hy) hl1 hQ, graph_off hp hI false (fun y hy => height_below p hs hy) hl2 hQ]
    with h k1 k2 k3 k4 s A g
  have hall : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Q, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
    cases s
    · exact k1 A g
    · exact k2 A g
  have hmark : ∀ (j : ℤ) (e : Bool), (if e then I.force else I.driver) + fullTurn * j ∈ Q := fun j e => .inr ⟨(j, e), rfl⟩
  refine ⟨fun j e he => ?_, fun hsf => ?_, fun u v hu huv hv => ?_⟩
  · obtain ⟨t, ht, e1⟩ := he
    exact hall t ht _ (hmark j e) (e1.trans (mark_eq I j e))
  · subst hsf
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨t, ht, rfl⟩, hne⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
    have e : A.run t = pt ((y : ℂ) * Complex.I) := e.symm
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => hne (by rw [← h0]; rfl)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => finish_off hI g y (by rw [← h1]; exact e)
    have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht0, ht1⟩
    rcases hy.2.eq_or_lt with h2 | h2
    · exact hall t htI y (by have := hmark 0 true; simp only [ite_true, Int.cast_zero, mul_zero, add_zero] at this; rw [h2]; exact this) e
    rcases hy.1.eq_or_lt with h1 | h1
    · refine hall t htI y ?_ e
      have := hmark (-1) true
      simp only [ite_true, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at this
      rw [← h1]; exact this
    rcases lt_trichotomy y I.driver with h3 | h3 | h3
    · exact k4 A g t htI y (.inl ⟨h1, h3⟩) e
    · refine hall t htI y ?_ e
      have := hmark 0 false
      simp only [Bool.false_eq_true, ite_false, Int.cast_zero, mul_zero, add_zero] at this
      rw [h3]; exact this
    · exact k3 A g t htI y (.inl ⟨h3, h2⟩) e
  · by_contra hn
    push Not at hn
    have G := N79_1RulOrd.graph_of hm g
    have hpos : ∀ r ∈ Ioo u v, A.run r = pt (((ext A r).im : ℂ) * Complex.I) := fun r hr => by
      have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hu.trans hr.1.le, hr.2.le.trans hv⟩
      obtain ⟨z, hz, ez⟩ := hn r hr
      have hz : z.re = 0 := hz
      rw [N79_1RulOrd.Graph.ext_mid hrI, ← ez, value_pt]
      congr 1
      exact Complex.ext (by simp [hz]) (by simp)
    obtain ⟨a, ha1, ha2⟩ := exists_between huv
    obtain ⟨b, hb1, hb2⟩ := exists_between ha2
    have haI : a ∈ Ioo u v := ⟨ha1, ha2⟩
    have hbI : b ∈ Ioo u v := ⟨ha1.trans hb1, hb2⟩
    have hsub : Icc a b ⊆ Ioo u v := fun r hr => ⟨ha1.trans_le hr.1, hr.2.trans_lt hb2⟩
    have hne : (ext A a).im ≠ (ext A b).im := fun e => by
      have e1 : A.run a = A.run b := by rw [hpos a haI, hpos b hbI, e]
      exact hb1.ne (g.1 ⟨hu.trans haI.1.le, haI.2.le.trans hv⟩ ⟨hu.trans hbI.1.le, hbI.2.le.trans hv⟩ e1)
    have hc : ContinuousOn (fun r => (ext A r).im) (uIcc a b) := (Complex.continuous_im.comp G.proper.1).continuousOn
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (min_lt_max.2 hne)
    obtain ⟨r, hr, er⟩ := intermediate_value_uIcc hc (show (q : ℝ) ∈ uIcc (ext A a).im (ext A b).im from ⟨hq1.le, hq2.le⟩)
    rw [uIcc_of_le hb1.le] at hr
    have hr' := hsub hr
    refine hall r ⟨hu.trans_lt hr'.1, hr'.2.trans_le hv⟩ q (.inl ⟨q, rfl⟩) ?_
    rw [hpos r hr']
    have er : (ext A r).im = q := er
    rw [er]

end IGBlueprint.Lib.N79_1RulMrk
