import IGBlueprint.Lib.N79_1DkxArc
import IGBlueprint.Lib.N79_1DkxBas
import IGBlueprint.Lib.N79_1DkxPrw
import IGBlueprint.Lib.N79_1RulStyGeo
import IGBlueprint.Lib.N79_1RulStnMet
import IGBlueprint.Lib.N79_1RulCalTop
import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1CloFin

/-!
# Node 79.1, second line: the order of two stopped lines

`lines_level`: almost surely each stopped line is an initial piece of the line stopped at its first visit of every high level. `strands_pair`: almost surely
two such lines of the same level form a `PairW`, in both orders of the two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Dkx

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1RulOrd (Graph full next start_value deck_re deck_im deck_back InGood Contact)
open IGBlueprint.Lib.N79_1RulSty (lev line_trace strand_of Strand)
open IGBlueprint.Lib.N79_1RulStn (Run meet_run calRun_of_near)
open IGBlueprint.Lib.N79_1RulBas (EdgeNear ae_fine start_im)
open IGBlueprint.Lib.N79_1Pos (turn)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne)
open IGBlueprint.Lib.N29_1 (upSet downSet)

variable {p : PairParameters} {I : AnnularCut}

/-- A line stopped at its first visit of the level `n`. -/
structure AtLevel (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (n : ℕ) (B : Curve) : Prop where
  pos : 0 < lev I n
  line : I.lineBefore p h s B
  fin : ∃ w, B.finish = pt w ∧ w.re = lev I n
  first : B.firstTime (pt '' {z : ℂ | z.re = lev I n}) = 1

theorem AtLevel.graph (hI : I.marked) {h : Fld I.window} {s : Bool} {n : ℕ} {B : Curve} (b : AtLevel p I h s n B) :
    Graph (lev I n) B (value (I.start s)) := strand_of hI.2.2.2.1 b.line b.pos b.fin b.first

/-- Almost surely each stopped line is an initial piece of a line of every high level. -/
theorem lines_level (hI : I.marked) (hL : I.linesGiven p) : ∀ᵐ h ∂I.gaussian p, ∀ s A, I.lineBefore p h s A →
    ∃ N : ℕ, ∀ n ≥ N, ∃ B, AtLevel p I h s n B ∧ A.Prefix B := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have l2 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus → ∃ A, I.lineBefore p h s A ∧
      (∃ w, A.finish = pt w ∧ w.re = lev I n) ∧ A.firstTime (pt '' {z : ℂ | z.re = lev I n}) = 1 :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => by
      by_cases hn : 1/((n:ℝ)+1) < I.modulus
      · exact (hL.2.1 s n hn).mono fun h hh _ => hh
      · exact Eventually.of_forall fun h h' => absurd h' hn
  filter_upwards [l2, hL.2.2.2.1] with h h2 h3 s A hA
  have hc : ContinuousOn (fun t => (value (A.run t)).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (N79_1Gwg.run_contOn hM hA.2.2.2.1)
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hc
  obtain ⟨z, ez, hz⟩ := line_trace hM hA hv
  have hvM : (value (A.run v)).re < I.modulus := by rw [ez]; exact hz.2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hM (sub_pos.2 hvM))
  refine ⟨N, fun n hNn => ?_⟩
  have hn : 1 / ((n:ℝ) + 1) < min I.modulus (I.modulus - (value (A.run v)).re) :=
    (one_div_le_one_div_of_le (by positivity) (by have : (N:ℝ) ≤ n := by exact_mod_cast hNn
                                                  linarith)).trans_lt hN
  obtain ⟨B, b1, b2, b3⟩ := h2 s n (hn.trans_le (min_le_left _ _))
  have hlt : (value (A.run v)).re < lev I n := by
    have := hn.trans_le (min_le_right _ _); unfold lev; linarith
  refine ⟨B, ⟨?_, b1, b2, b3⟩, ?_⟩
  · unfold lev; exact sub_pos.2 (hn.trans_le (min_le_left _ _))
  rcases h3 s A B hA b1 with h4 | h4
  · exact h4
  · exfalso
    obtain ⟨T, hT, e⟩ := h4
    obtain ⟨w, hw, hwr⟩ := b2
    have h5 : A.run T = pt w := by rw [← hw, ← e, N31_6.finish_part]
    have h6 : (value (A.run T)).re ≤ (value (A.run v)).re := hmax hT
    rw [h5, value_pt, hwr] at h6
    exact absurd h6 (not_le.2 hlt)

/-- Heights which no line visits: the marks and the rational heights. -/
def heights (I : AnnularCut) : Set ℝ := range (fun q : ℚ => (q : ℝ)) ∪ marks I

/-- A curve which does not visit the rational heights has no arc on the inner edge. -/
theorem thin_of {A : Curve} {M : ℝ} {W : ℂ} (G : Graph M A W)
    (hall : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ heights I, A.run t ≠ pt ((z : ℂ) * Complex.I)) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ r ∈ Ioo u v, A.run r ∉ I.base := by
  by_contra hn
  push Not at hn
  have hpos : ∀ r ∈ Ioo u v, A.run r = pt (((ext A r).im : ℂ) * Complex.I) := fun r hr => by
    have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hu.trans hr.1.le, hr.2.le.trans hv⟩
    obtain ⟨z, hz, ez⟩ := hn r hr
    have hz : z.re = 0 := hz
    rw [Graph.ext_mid hrI, ← ez, value_pt]
    congr 1
    exact Complex.ext (by simp [hz]) (by simp)
  obtain ⟨a, ha1, ha2⟩ := exists_between huv
  obtain ⟨b, hb1, hb2⟩ := exists_between ha2
  have haI : a ∈ Ioo u v := ⟨ha1, ha2⟩
  have hbI : b ∈ Ioo u v := ⟨ha1.trans hb1, hb2⟩
  have hsub : Icc a b ⊆ Ioo u v := fun r hr => ⟨ha1.trans_le hr.1, hr.2.trans_lt hb2⟩
  have hne : (ext A a).im ≠ (ext A b).im := fun e => by
    have e1 : A.run a = A.run b := by rw [hpos a haI, hpos b hbI, e]
    exact hb1.ne (G.good.simple ⟨hu.trans haI.1.le, haI.2.le.trans hv⟩ ⟨hu.trans hbI.1.le, hbI.2.le.trans hv⟩ e1)
  have hc : ContinuousOn (fun r => (ext A r).im) (uIcc a b) := (Complex.continuous_im.comp G.proper.1).continuousOn
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (min_lt_max.2 hne)
  obtain ⟨r, hr, er⟩ := intermediate_value_uIcc hc (show (q : ℝ) ∈ uIcc (ext A a).im (ext A b).im from ⟨hq1.le, hq2.le⟩)
  rw [uIcc_of_le hb1.le] at hr
  have hr' := hsub hr
  refine hall r ⟨hu.trans_lt hr'.1, hr'.2.trans_le hv⟩ q (.inl ⟨q, rfl⟩) ?_
  rw [hpos r hr']
  have er : (ext A r).im = q := er
  rw [er]

theorem mark_off {A : Curve} (hall : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ heights I, A.run t ≠ pt ((z : ℂ) * Complex.I)) (j : ℤ) (e : Bool) :
    pt (deck j (value (I.start e))) ∉ A.openTrace := by
  rintro ⟨t, ht, e1⟩
  exact hall t ht _ (.inr ⟨(j, e), rfl⟩) (e1.trans (N79_1RulMrk.mark_eq I j e))

/-- **Two lines with the geometry of a graph of the same width.** The proof is the one of `N79_1RulOrd.pair_of`. -/
theorem pairW_of (hp : p.good) (hI : 0 < I.modulus) (hs : I.separated) {M : ℝ} (hMI : M ≤ I.modulus) {s : Bool} {A B : Curve}
    (GA : Graph M A (value (I.start s))) (GB : Graph M B (value (I.start (!s))))
    (hMeet : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (full p s 0 A).pos u = (full p (!s) (next s) B).pos v →
      ((full p s 0 A).pos u).re ∈ Ioo 0 I.modulus → Contact p.q (full p s 0 A) (full p (!s) (next s) B) u v)
    (hBase : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (full p s 0 A).pos u = (full p (!s) (next s) B).pos v →
      ((full p s 0 A).pos u).re = 0 → ¬ ∃ᶠ w in 𝓝[>] v, (full p (!s) (next s) B).pos w ∈ downSet (full p s 0 A).pos)
    (mA : ∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ A.openTrace)
    (mB : ∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ B.openTrace)
    (hthin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, A.run r ∉ I.base) :
    PairW p.q M (full p s 0 A) (full p (!s) (next s) B) (deck 0 (value (I.start s))) (deck (next s) (value (I.start (!s)))) := by
  have hM0 : 0 < M := by
    have h1 := GA.good.width
    rcases h1.eq_or_lt with h2 | h2
    · exfalso
      have h3 := GA.last 0 ⟨le_rfl, zero_le_one⟩ (by rw [show A.run 0 = A.start from rfl, GA.start, start_value]; simpa using h2)
      exact zero_ne_one h3
    · exact h2
  have hstart : (deck 0 (value (I.start s))).im < (deck (next s) (value (I.start (!s)))).im := by
    have h1 : I.driver < I.force := by linarith [hs.1]
    have h2 : I.force < I.driver + fullTurn := by linarith [hs.2]
    rw [deck_im, deck_im, start_value, start_value]
    cases s <;> simp [next] <;> linarith
  have ex : ∀ u, (full p s 0 A).pos u = deck 0 (ext A u) := fun _ => rfl
  have ey : ∀ v, (full p (!s) (next s) B).pos v = deck (next s) (ext B v) := fun _ => rfl
  have early : ∀ {C : Curve} {W : ℂ}, Graph M C W → ∀ s, (ext C s).re < M → ∀ r ≤ s, (ext C r).re < M := fun g s hs r hr => by
    have h1 : s < 1 := by
      by_contra h1
      rw [g.re_ge (not_lt.1 h1)] at hs; linarith [not_lt.1 h1]
    rcases lt_or_ge r 0 with h2 | h2
    · rw [g.re_neg h2]; linarith
    · exact (g.re_mid ⟨h2, hr.trans_lt h1⟩).2
  have hmark : ∀ u v, (full p s 0 A).pos u = (full p (!s) (next s) B).pos v → 0 ≤ ((full p s 0 A).pos u).re →
      ((full p s 0 A).pos u).re < M → u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 := by
    intro u v e h0 h1
    have h2 := e
    rw [ex, ey] at h2
    rw [ex, deck_re] at h0 h1
    have hre := congrArg Complex.re h2
    rw [deck_re, deck_re] at hre
    have hu := GA.time_of h0 h1
    have hv := GB.time_of (hre ▸ h0) (hre ▸ h1)
    have huv : u = 0 → v = 0 → False := by
      rintro rfl rfl
      rw [GA.ext_zero, GB.ext_zero] at h2
      rw [h2] at hstart
      exact lt_irrefl _ hstart
    have h3 : 0 < u := by
      refine lt_of_le_of_ne hu.1 fun hu0 => ?_
      have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun hv0 => huv hu0.symm hv0.symm
      rw [← hu0, GA.ext_zero] at h2
      refine mB (0 - next s) s ⟨v, ⟨hv0, hv.2⟩, ?_⟩
      rw [← GB.pt_ext ⟨hv.1, hv.2.le⟩, deck_back h2.symm]
    have h4 : 0 < v := by
      refine lt_of_le_of_ne hv.1 fun hv0 => ?_
      rw [← hv0, GB.ext_zero] at h2
      refine mA (next s - 0) (!s) ⟨u, ⟨h3, hu.2⟩, ?_⟩
      rw [← GA.pt_ext ⟨hu.1, hu.2.le⟩, deck_back h2]
    exact ⟨⟨h3, hu.2⟩, h4, hv.2⟩
  refine ⟨GA.line s 0, GB.line (!s) (next s), hstart, ?_, fun u v e hr => ?_, fun u v e h0 _ => ?_, fun u hu r hr => ?_, fun u hu r hr => ?_,
    fun u v e hu r hr => ?_, fun u v huv => ?_⟩
  · show -(if (!s) then p.d else 0) - ((next s : ℤ) : ℝ) * p.r < -(if s then p.d else 0) - ((0 : ℤ) : ℝ) * p.r
    cases s <;> simp [next]
    · exact hp.2.1
    · exact hp.2.2
  · obtain ⟨hu, hv⟩ := hmark u v e hr.1.le hr.2
    exact hMeet u hu v hv e ⟨hr.1, hr.2.trans_le hMI⟩
  · obtain ⟨hu, hv⟩ := hmark u v e h0.ge (by rw [h0]; exact hM0)
    exact hBase u hu v hv e h0
  · rw [ex, deck_re] at hu ⊢; exact early GA u hu r hr
  · rw [ey, deck_re] at hu ⊢; exact early GB u hu r hr
  · have h1 : ∀ {C : Curve} {W : ℂ}, Graph M C W → ∀ s, M ≤ (ext C s).re → 1 ≤ s := fun g s hs => by
      by_contra h1
      rcases lt_or_ge s 0 with h2 | h2
      · rw [g.re_neg h2] at hs; linarith
      · linarith [(g.re_mid ⟨h2, not_le.1 h1⟩).2]
    have hre := congrArg Complex.re e
    rw [ex, ey, deck_re, deck_re] at hre
    rw [ex, deck_re] at hu
    have h2 := h1 GA u hu
    have h3 := h1 GB v (hre ▸ hu)
    have h4 : ∀ C : Curve, ∀ s, 1 ≤ s → ext C (s + r) = ext C s + (r : ℂ) := fun C s hs => by
      rw [Graph.ext_ge hs, Graph.ext_ge (hs.trans (by linarith))]; push_cast; ring
    have h5 : ∀ (j : ℤ) (z w : ℂ), deck j (z + w) = deck j z + w := fun j z w => by unfold deck; ring
    rw [ex, ey] at e ⊢
    rw [h4 A u h2, h4 B v h3, h5, h5, e]
  · have key : ∃ r ∈ Ioo u v, (ext A r).re ≠ 0 := by
      rcases lt_or_ge u 0 with h1 | h1
      · obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min huv h1)
        exact ⟨r, ⟨hr1, hr2.trans_le (min_le_left _ _)⟩, by rw [GA.re_neg (hr2.trans_le (min_le_right _ _))]; exact (hr2.trans_le (min_le_right _ _)).ne⟩
      rcases lt_or_ge u 1 with h2 | h2
      · obtain ⟨r, hr, hb⟩ := hthin u (min v 1) h1 (lt_min huv h2) (min_le_right _ _)
        have hrI : r ∈ Icc (0:ℝ) 1 := ⟨h1.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
        refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, fun h0 => hb ?_⟩
        rw [← GA.pt_ext hrI]; exact ⟨_, h0, rfl⟩
      · obtain ⟨r, hr1, hr2⟩ := exists_between huv
        exact ⟨r, ⟨hr1, hr2⟩, by rw [GA.re_ge (h2.trans hr1.le)]; have := h2.trans hr1.le; linarith⟩
    obtain ⟨r, hr, h0⟩ := key
    exact ⟨r, hr, by rw [ex, deck_re]; exact h0⟩

/-- **Almost surely two lines of the same level are ordered**, in both orders. -/
theorem strands_pair (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) :
    ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (n : ℕ) (A B : Curve), AtLevel p I h s n A → AtLevel p I h (!s) n B →
      PairW p.q (lev I n) (full p s 0 A) (full p (!s) (next s) B) (deck 0 (value (I.start s))) (deck (next s) (value (I.start (!s)))) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hC := calRun_of_near N79_1RulCal.calNear
  have hQ : (heights I).Countable := (countable_range _).union (marks_countable I)
  filter_upwards [meet_run hC (next false) false true p hp hL I hI hs, meet_run hC (next true) true false p hp hL I hI hs,
    ae_all_iff.2 fun s : Bool => N79_1Clo.ae_edges N79_1Cov.coverHalf hp hI s, ae_fine hp hI, ae_all_iff.2 fun s : Bool => line_countable hp hI s hQ]
    with h m1 m2 hE hf hh s n A B a b
  have near : ∀ {s : Bool} {C : Curve}, I.lineBefore p h s C → EdgeNear p I h s C := fun {s C} hC t ht hst N hN =>
    N79_1Clo.near_base hM (hE s) hC.1 hC.2.1 hC.2.2.2.1 hC.2.2.2.2 ht hst hN
  have GA := a.graph hI
  have GB := b.graph hI
  have rA : Run p I h s A := .inr ⟨a.line, _, a.pos, GA⟩
  have rB : Run p I h (!s) B := .inr ⟨b.line, _, b.pos, GB⟩
  have fA := hh s A a.line.1 a.line.2.2.2.2
  have fB := hh (!s) B b.line.1 b.line.2.2.2.2
  refine pairW_of hp hM hs (by unfold lev; linarith [show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity]) GA GB ?_ (fun u hu v hv huv h0 => ?_)
    (mark_off fA) (mark_off fB) fun u v hu huv hv => thin_of GA fA hu huv hv
  · cases s
    · exact m1 A B rA rB
    · exact m2 A B rA rB
  · refine general_lines hf GA GB (near a.line) (near b.line) (i := 0) (j := next s) ?_ ?_ hu hv huv h0
    · rw [start_im, start_im]
      cases s
      · simpa [next] using hs.1
      · have h3 := hs.2
        simp [next]; linarith
    · have h3 := hp.2.1
      have h4 := hp.2.2
      cases s
      · simpa [next, turn] using h3
      · simpa [next, turn] using h4

end IGBlueprint.Lib.N79_1Dkx
