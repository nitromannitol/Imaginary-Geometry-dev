import IGBlueprint.Lib.N8_4FinDie
import IGBlueprint.Lib.N8_1FinBack
import IGBlueprint.Lib.N9_3FinMarks
import IGBlueprint.Lib.N10_7FinDie

/-!
# Node 10.7: one step of a pass

`Step k s c c' ζ x`: the cursor `c'` follows the cursor `c` through the chart `ζ` of the piece of `c`, which
lands at `x`. The marks ahead of `c'` are marks ahead of `c` beyond `x`, the marks behind are marks behind
or points of the piece, and the weights are weights of `c` or read off its heights.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (pieceOf step_past piece_facts)
open IGBlueprint.Lib.N5_2Fin (limL limR eventually_limL eventually_limR mem_sites_word)

/-- The boundary values lie in `V`, off finitely many points. -/
def InV (b : ℝ → ℝ) (V : Set ℝ) : Prop := ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, b y ∈ V

/-- The weights read off heights in `V`. -/
def DV (k : ℝ) (V : Set ℝ) : Set ℝ :=
  (fun a => a / InteractingSLE.sleLambda k - 1) '' V ∪ (fun a => -a / InteractingSLE.sleLambda k - 1) '' V ∪
    (fun q : ℝ × ℝ => (q.1 - q.2) / InteractingSLE.sleLambda k) '' (V ×ˢ V)

theorem finite_DV (k : ℝ) {V : Set ℝ} (hV : V.Finite) : (DV k V).Finite :=
  ((hV.image _).union (hV.image _)).union ((hV.prod hV).image _)

theorem lim_mem {w : Word} {k : ℝ} {V : Set ℝ} (h : InV (w.heights k) V) (x : ℝ) :
    limL (w.heights k) x ∈ V ∧ limR (w.heights k) x ∈ V := by
  obtain ⟨S, hS, hv⟩ := h
  have hb := breaks_valid w k
  have hoff : ∀ᶠ z in 𝓝[≠] x, z ∉ S := by
    have h1 : (S \ {x})ᶜ ∈ 𝓝 x := (hS.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z h2 h3 h4
    exact h2 ⟨h4, h3⟩
  constructor
  · have h1 := (eventually_limL hb x).and (hoff.filter_mono (nhdsWithin_mono x fun z hz => ne_of_lt hz))
    obtain ⟨z, hz, h2⟩ := h1.exists
    rw [← hz.2]; exact hv z h2
  · have h1 := (eventually_limR hb x).and (hoff.filter_mono (nhdsWithin_mono x fun z hz => ne_of_gt hz))
    obtain ⟨z, hz, h2⟩ := h1.exists
    rw [← hz.2]; exact hv z h2

theorem root_weights {w : Word} {k : ℝ} {V : Set ℝ} (h : InV (w.heights k) V) (x : ℝ) (σ : Side) :
    ∀ r ∈ wts (w.atNewRoot k x) σ, r ∈ DV k V := by
  intro r hr
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
  cases σ
  · have hm' : m ∈ ((⟨w.heights k, w.breaks⟩ : Steps).word k x 0).left := hm
    rw [N8_1Fin.word_left, List.mem_cons] at hm'
    rcases hm' with rfl | hm'
    · refine Or.inl (Or.inr ⟨_, (lim_mem h x).1, ?_⟩)
      show _ = -(_ + 0 * _) / _ - 1
      rw [zero_mul, add_zero]
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hm')
      exact Or.inr ⟨(_, _), ⟨(lim_mem h y).2, (lim_mem h y).1⟩, rfl⟩
  · have hm' : m ∈ ((⟨w.heights k, w.breaks⟩ : Steps).word k x 0).right := hm
    rw [N8_1Fin.word_right, List.mem_cons] at hm'
    rcases hm' with rfl | hm'
    · refine Or.inl (Or.inl ⟨_, (lim_mem h x).2, ?_⟩)
      show _ = (_ + 0 * _) / _ - 1
      rw [zero_mul, add_zero]
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm'
      exact Or.inr ⟨(_, _), ⟨(lim_mem h y).2, (lim_mem h y).1⟩, rfl⟩

/-- One unfinished step of a pass. -/
structure Step (k : ℝ) (s : Side) (c c' : Cursor) (ζ : SphereMap) (x : ℝ) : Prop where
  chart : c'.chart = c.chart ∘ ζ
  past : c'.past = c.past.join ((pieceOf k s c).map c.chart)
  trav : Trav s ζ (pieceOf k s c)
  simple : (pieceOf k s c).Simple
  zero : ζ (pt 0) = realPt x
  fin : (pieceOf k s c).finish = realPt x
  pos : 0 < s.sign * x
  mark : ∃ m ∈ c.w.sites s, 0 < s.sign * m ∧ s.sign * m ≤ s.sign * x
  low : c.w.ready → c.w.cum s (s.sign * x) ≤ -2
  stop : ¬ c.w.ready → x ∈ c.w.sites s
  ahd : ∀ m ∈ c'.w.sites s, 0 < s.sign * m → ∃ m' ∈ c.w.sites s, s.sign * x < s.sign * m' ∧
    ζ (realPt m) = realPt m'
  rear : ∀ m ∈ c'.w.sites s.opp, ζ (realPt m) ∈ (pieceOf k s c).trace ∨
    ∃ m' ∈ c.w.sites s.opp, ζ (realPt m) = realPt m'
  wt : ∀ V, InV (c.w.heights k) V → ∀ σ, ∀ r ∈ wts c'.w σ, r ∈ wts c.w σ ∨ r ∈ DV k V

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}

theorem mark_of_cum {w : Word} (hw : w.ordered) (hr : w.ready) {x : ℝ} (hx : 0 < s.sign * x)
    (h : w.cum s (s.sign * x) ≤ -2) : ∃ m ∈ w.sites s, 0 < s.sign * m ∧ s.sign * m ≤ s.sign * x := by
  by_contra hno
  push Not at hno
  have h1 : w.cum s (s.sign * x) = w.cum s 0 := by
    rw [cum_eq hw, cum_eq hw]
    congr 1
    refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
    constructor
    · intro h3
      by_contra h4
      exact absurd h3 (not_le.2 (hno m.1 ⟨m.2, hm⟩ (not_le.1 h4)))
    · exact fun h3 => h3.trans hx.le
  have h2 : ¬ (w.cum .left 0 ≤ -2 ∨ w.cum .right 0 ≤ -2) := by
    rw [← N15_1.threshold_iff_cum]
    exact hr.2
  rw [h1] at h
  cases s
  · exact h2 (Or.inl h)
  · exact h2 (Or.inr h)

theorem step_active (hk : ordinary k) (hS : St k s u h c) (hr : c.w.ready)
    (hF : Fit s c.w (sampleStage (k, c.w, c.h))) (hl : (sampleStage (k, c.w, c.h)).life ≠ ⊤) :
    ∃ ζ x, Step k s c (c.step k s) ζ x := by
  have hlt := lt_top_iff_ne_top.2 hl
  obtain ⟨x, hX, hw, ho⟩ := hF.stop_at hlt
  obtain ⟨A, hA⟩ := N8_4Fin.ax_of_stop hX
  have hcum := N8_4Fin.cum_land hk hS.ord hF hl hA
  have hp : pieceOf k s c = (sampleStage (k, c.w, c.h)).path := by
    unfold pieceOf; simp only [hr, ite_true]
  have hstep : c.step k s = c.activeStep k := by
    unfold Cursor.step; simp only [hS.run, hr, ite_true, Bool.false_eq_true, ite_false]
  have hw' : (c.step k s).w = pushed c.w (sampleStage (k, c.w, c.h)).toDrive.realDriver
      (sampleStage (k, c.w, c.h)).life.toNNReal := by
    rw [hstep]; unfold Cursor.activeStep; simp only [hl, ite_false]; exact hw
  refine ⟨(sampleStage (k, c.w, c.h)).zipChart (sampleStage (k, c.w, c.h)).life.toNNReal, x, ?_⟩
  refine ⟨?_, step_past hS.run, by rw [hp]; exact hX.trav, by rw [hp]; exact hF.simple, hX.zero,
    by rw [hp]; exact hX.fin, hX.lnd.pos, mark_of_cum hS.ord hr hX.lnd.pos hcum, fun _ => hcum, fun h => absurd hr h, ?_, ?_, ?_⟩
  · rw [hstep]; unfold Cursor.activeStep; simp only [hl, ite_false]
  · rintro m ⟨q, hq⟩ hpos
    rw [hw', atSide_pushed] at hq
    obtain ⟨m', hm', e⟩ := List.mem_map.1 hq
    have e1 : loc s _ _ m'.1 = m := congrArg Prod.fst e
    have h3 : s.sign * x < s.sign * m'.1 := by
      by_contra h3
      rw [← e1, (hX.lnd.iff _).2 (not_lt.1 h3)] at hpos
      simp at hpos
    exact ⟨m'.1, ⟨m'.2, hm'⟩, h3, by rw [← e1]; exact N8_1Fin.back_side hX h3.le⟩
  · rintro m ⟨q, hq⟩
    rw [hw', atSide_pushed] at hq
    obtain ⟨m', hm', e⟩ := List.mem_map.1 hq
    have e1 : loc s.opp _ _ m'.1 = m := congrArg Prod.fst e
    exact Or.inr ⟨m'.1, ⟨m'.2, hm'⟩, by rw [← e1]; exact N8_1Fin.back_opp hX (signs hS.ord s.opp m' hm')⟩
  · intro V _ σ r hr
    left
    unfold wts at hr ⊢
    rw [hw', atSide_pushed, List.map_map] at hr
    exact hr

theorem step_connect (hk : ordinary k) (hS : St k s u h c) (hr : ¬ c.w.ready)
    (hE : c.w.sites s ∩ s.ray ≠ ∅) : ∃ ζ x, Step k s c (c.step k s) ζ x := by
  have hthr := hS.hgt.thr hk hS.ord hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := conn_facts hk hS.ord hS.trav hS.hgt hthr hE
  obtain ⟨h6, h7, h8⟩ := trav_translate h1
  obtain ⟨g1, g2⟩ := nextMark_spec hE
  have hp : pieceOf k s c = linePiece 0 (nextMark c.w s) := by
    unfold pieceOf; simp only [hr, ite_false, hE]
  have hstep : c.step k s = c.connect k s := by
    unfold Cursor.step; simp only [hS.run, hr, Bool.false_eq_true, ite_false]
  have hw' : (c.step k s).w = c.w.atNewRoot k (nextMark c.w s) := by
    rw [hstep]; unfold Cursor.connect; simp only [hE, ite_false]; rfl
  have hz : translate ((nextMark c.w s : ℝ) : ℂ) (pt 0) = realPt (nextMark c.w s) := by
    have := translate_realPt (nextMark c.w s) 0
    rwa [zero_add, realPt_zero] at this
  refine ⟨translate ((nextMark c.w s : ℝ) : ℂ), nextMark c.w s, ?_⟩
  refine ⟨?_, step_past hS.run, by rw [hp]; exact h6, by rw [hp]; exact h7, hz,
    by rw [hp, h6.tip, hz], h1, ⟨_, (mem_ahead.1 g1).1, h1, le_rfl⟩, fun h => absurd h hr,
    fun _ => (mem_ahead.1 g1).1, ?_, ?_, ?_⟩
  · rw [hstep]; unfold Cursor.connect; simp only [hE, ite_false]; rfl
  · intro m hm hpos
    have h9 : m ∈ ((⟨c.w.heights k, c.w.breaks⟩ : Steps).word k (nextMark c.w s) 0).sites s := by
      rw [hw'] at hm; exact hm
    rw [mem_sites_word] at h9
    have hm0 : m ≠ 0 := by rintro rfl; simp at hpos
    have h10 := (h9.resolve_left hm0).2.2
    have h11 : s.sign * nextMark c.w s < s.sign * (m + nextMark c.w s) := by rw [mul_add]; linarith
    exact ⟨_, mem_spots.1 (side_of_mark hS.ord h10 (h1.trans h11)), h11, translate_realPt _ _⟩
  · intro m hm
    have h9 : m ∈ ((⟨c.w.heights k, c.w.breaks⟩ : Steps).word k (nextMark c.w s) 0).sites s.opp := by
      rw [hw'] at hm; exact hm
    rw [translate_realPt, hp, h8]
    by_cases hs : 0 ≤ s.sign * (m + nextMark c.w s)
    · left
      refine ⟨_, ⟨hs, ?_⟩, rfl⟩
      obtain ⟨q, hq⟩ := hm
      have h10 := signs (by rw [hw']; exact h4) s.opp (m, q) hq
      rw [sign_opp] at h10
      change 0 ≤ -s.sign * m at h10
      rw [mul_add]
      linarith
    · right
      rw [mem_sites_word] at h9
      rcases h9 with rfl | h9
      · rw [zero_add] at hs
        exact absurd h1.le hs
      · refine ⟨_, mem_spots.1 (side_of_mark hS.ord h9.2.2 ?_), rfl⟩
        rw [sign_opp]
        linarith [not_le.1 hs]
  · intro V hV σ r hr
    right
    rw [hw'] at hr
    exact root_weights hV _ σ r hr

/-- **One step of a regular pass.** -/
theorem exists_step {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (hn : (p.cursor (n + 1)).done = false) :
    ∃ ζ x, Step p.k p.side (p.cursor n) (p.cursor (n + 1)) ζ x := by
  have h0 := not_done_of_succ hn
  have hS := (st_all hk hu hR n h0).1
  have hl : ¬ isLast p.k p.side (p.cursor n) := fun hl => by
    rw [done_of_last h0 hl] at hn
    exact absurd hn (by simp [Cursor.complete])
  rw [cursor_succ]
  unfold isLast at hl
  by_cases hr : (p.cursor n).w.ready
  · simp only [hr, ite_true] at hl
    exact step_active hk hS hr (hR n h0 hr) hl
  · simp only [hr, ite_false] at hl
    exact step_connect hk hS hr hl

end IGBlueprint.Lib.N10_7Fin
