import IGBlueprint.Lib.N79_1RulMrk
import IGBlueprint.Lib.N79_1DkxDef

/-!
# Node 79.1, second line: where the first line meets the inner edge

`line_off`: `N79_1RulMrk.graph_off` for every simple curve which follows the lines of the field, also for a stopped line. `lineOneArcT`: the datum with the turn
of the first line is constant on every arc between two marks, and it is less than `lam` in absolute value only on the arcs of `TurnArc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Dkx

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1RulMrk
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec angle_turn)
open IGBlueprint.Lib.N79_1Pos (turn time_in)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne)

variable {I : AnnularCut} {p : PairParameters}

/-- **Heights which a line of the field does not visit.** -/
theorem line_off (hp : p.good) (hI : I.marked) (s : Bool) {l u V : ℝ} (hV : ∀ y ∈ Ioo l u, I.leftHeight p y = V)
    (hl : lam p.q ≤ |V + π * chi p.q / 2 + turn p s|) {Q : Set ℝ} (hQ : Q.Countable) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, A.Simple → I.follows p h s A → ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Ioo l u ∪ Q, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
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
  filter_upwards [key] with h hh A hA hF t ht z hz e
  have hb : A.run t ∈ I.base := by rw [e]; exact ⟨_, by simp, rfl⟩
  obtain ⟨c, ε, y, a, b, h0, h2, h3, h4, hW, htb, hb1, hsub⟩ := hF.2 t ⟨ht.1.le, ht.2⟩ hb
  rcases h4 with ⟨h4, -⟩ | ⟨ha, hat, x, rfl⟩
  · exact ht.1.ne' h4
  obtain ⟨hS, hE⟩ := hh c ε x h0 h2 h3 hW
  obtain ⟨τ, hτ, eτ, -⟩ := time_in hA hS ha.le hat htb hb1.le hsub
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

/-- The marks. -/
def marks (I : AnnularCut) : Set ℝ := range fun x : ℤ × Bool => (if x.2 then I.force else I.driver) + fullTurn * x.1

/-- Countably many heights, for both lines. -/
theorem line_countable (hp : p.good) (hI : I.marked) (s : Bool) {Q : Set ℝ} (hQ : Q.Countable) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, A.Simple → I.follows p h s A → ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Q, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
  have h0 : lam p.q ≤ |lam p.q - π * chi p.q / 2 - turn p s + π * chi p.q / 2 + turn p s| := by
    rw [show lam p.q - π * chi p.q / 2 - turn p s + π * chi p.q / 2 + turn p s = lam p.q by ring]; exact le_abs_self _
  filter_upwards [line_off hp hI s (l := 0) (u := 0) (fun y hy => absurd (hy.1.trans hy.2) (lt_irrefl _)) h0 hQ] with h hh A hA hF t ht z hz
  exact hh A hA hF t ht z (.inr hz)

theorem height_low (p : PairParameters) (hs : I.separated) (n : ℤ) {y : ℝ} (hy : y ∈ Ioo (I.driver + fullTurn * n) (I.force + fullTurn * n)) :
    I.leftHeight p y = -(π * chi p.q / 2) - lam p.q - n * p.r := by
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hn : ⌊(y - I.driver) / fullTurn⌋ = n := Int.floor_eq_iff.2
    ⟨by rw [le_div_iff₀ h2]; linarith [hy.1], by rw [div_lt_iff₀ h2]; linarith [hy.2, hs.2]⟩
  unfold AnnularCut.leftHeight
  simp only [hn]
  rw [ite_eq_left (by linarith [hy.2])]; ring

theorem height_high (p : PairParameters) (hs : I.separated) (n : ℤ) {y : ℝ}
    (hy : y ∈ Ioo (I.force + fullTurn * n) (I.driver + fullTurn * (n + 1))) : I.leftHeight p y = -(π * chi p.q / 2) + lam p.q - (n + 1) * p.r := by
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hn : ⌊(y - I.driver) / fullTurn⌋ = n := Int.floor_eq_iff.2
    ⟨by rw [le_div_iff₀ h2]; linarith [hy.1, hs.1], by rw [div_lt_iff₀ h2]; linarith [hy.2]⟩
  unfold AnnularCut.leftHeight
  simp only [hn]
  rw [ite_eq_right (by linarith [hy.1])]; ring

/-- Every height is a mark or lies between two neighbours. -/
theorem arcs (hs : I.separated) (y : ℝ) : y ∈ marks I ∨ ∃ n : ℤ, y ∈ Ioo (I.driver + fullTurn * n) (I.force + fullTurn * n) ∨
    y ∈ Ioo (I.force + fullTurn * n) (I.driver + fullTurn * (n + 1)) := by
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  set n : ℤ := ⌊(y - I.driver) / fullTurn⌋ with hn
  have h3 : fullTurn * n ≤ y - I.driver := by have := (le_div_iff₀ h2).1 (Int.floor_le ((y - I.driver) / fullTurn)); linarith
  have h4 : y - I.driver < fullTurn * (n + 1) := by have := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one ((y - I.driver) / fullTurn)); linarith
  rcases h3.eq_or_lt with h5 | h5
  · exact .inl ⟨(n, false), by simp only [Bool.false_eq_true, ite_false]; linarith⟩
  rcases lt_trichotomy y (I.force + fullTurn * n) with h6 | h6 | h6
  · exact .inr ⟨n, .inl ⟨by linarith, h6⟩⟩
  · exact .inl ⟨(n, true), by simp only [ite_true]; linarith⟩
  · exact .inr ⟨n, .inr ⟨h6, by linarith⟩⟩

theorem marks_countable (I : AnnularCut) : (marks I).Countable := countable_range _

/-- **The first line meets the inner edge only in the arcs of `TurnArc`.** -/
theorem lineOneArcT (p : PairParameters) (hp : p.good) : Line2Contacts.LineOneArcT p := by
  rintro I ⟨hI, hs, -⟩
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hq0 : 0 < lam p.q := N14_1.lam_pos' hp.1.1
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have k1 : ∀ᵐ h ∂I.gaussian p, ∀ n : ℤ, lam p.q ≤ |-lam p.q - n * p.r| → ∀ A : Curve, A.Simple → I.follows p h false A → ∀ t ∈ Ioo (0:ℝ) 1,
      ∀ z ∈ Ioo (I.driver + fullTurn * n) (I.force + fullTurn * n) ∪ marks I, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : lam p.q ≤ |-lam p.q - n * p.r|
    · refine (line_off hp hI false (fun y hy => height_low p hs n hy) ?_ (marks_countable I)).mono fun h hh _ => hh
      rw [show -(π * chi p.q / 2) - lam p.q - n * p.r + π * chi p.q / 2 + turn p false = -lam p.q - n * p.r by
        simp only [turn, Bool.false_eq_true, ite_false]; ring]
      exact hn
    · exact Eventually.of_forall fun h h' => absurd h' hn
  have k2 : ∀ᵐ h ∂I.gaussian p, ∀ n : ℤ, lam p.q ≤ |lam p.q - (n + 1) * p.r| → ∀ A : Curve, A.Simple → I.follows p h false A → ∀ t ∈ Ioo (0:ℝ) 1,
      ∀ z ∈ Ioo (I.force + fullTurn * n) (I.driver + fullTurn * (n + 1)) ∪ marks I, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : lam p.q ≤ |lam p.q - (n + 1) * p.r|
    · refine (line_off hp hI false (fun y hy => height_high p hs n hy) ?_ (marks_countable I)).mono fun h hh _ => hh
      rw [show -(π * chi p.q / 2) + lam p.q - (n + 1) * p.r + π * chi p.q / 2 + turn p false = lam p.q - (n + 1) * p.r by
        simp only [turn, Bool.false_eq_true, ite_false]; ring]
      exact hn
    · exact Eventually.of_forall fun h h' => absurd h' hn
  filter_upwards [k1, k2, line_countable hp hI false (marks_countable I)] with h h1 h3 h4 A hA t ht hb
  obtain ⟨w, hw, e⟩ := hb
  have hw : w.re = 0 := hw
  set y : ℝ := w.im with hy
  have ey : A.run t = pt ((y : ℂ) * Complex.I) := by
    rw [← e]; congr 1; exact Complex.ext (by simp [hw]) (by simp [hy])
  have hS := hA.1
  have hF := hA.2.2.2.2
  rcases arcs hs y with hm | ⟨n, hn | hn⟩
  · exact absurd ey (h4 A hS hF t ht y hm)
  · have h5 : |-lam p.q - n * p.r| < lam p.q := by
      by_contra hc
      exact h1 n (not_lt.1 hc) A hS hF t ht y (.inl hn) ey
    obtain ⟨h6, h7⟩ := abs_lt.1 h5
    have hn0 : (n:ℝ) < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.1 hc) hr.le
      linarith
    have hn1 : n < 0 := by exact_mod_cast hn0
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k:ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have hk' : (n:ℝ) = -((k:ℝ) + 1) := by rw [hk]; push_cast; ring
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    refine ⟨?_, y, ⟨k, .inr ⟨?_, ?_⟩⟩, ey⟩
    · rw [hk'] at h7; nlinarith [mul_nonneg hk0 hr.le]
    · have := hn.1; rw [hk'] at this; linarith
    · have := hn.2; rw [hk'] at this; linarith
  · have h5 : |lam p.q - (n + 1) * p.r| < lam p.q := by
      by_contra hc
      exact h3 n (not_lt.1 hc) A hS hF t ht y (.inl hn) ey
    obtain ⟨h6, h7⟩ := abs_lt.1 h5
    have hn0 : (0:ℝ) < n + 1 := by
      by_contra hc
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) hr.le
      linarith
    have hn1 : 0 < n + 1 := by exact_mod_cast hn0
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k:ℤ) := ⟨n.toNat, by omega⟩
    have hk' : (n:ℝ) = (k:ℝ) := by rw [hk]; push_cast; ring
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    refine ⟨?_, y, ⟨k, .inl ⟨?_, ?_⟩⟩, ey⟩
    · rw [hk'] at h6; nlinarith [mul_nonneg hk0 hr.le]
    · have := hn.1; rw [hk'] at this; linarith
    · have := hn.2; rw [hk'] at this; linarith

end IGBlueprint.Lib.N79_1Dkx
