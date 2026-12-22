import IGBlueprint.Lib.N10_7FinStep
import IGBlueprint.Lib.N9_3FinCount

/-!
# Node 10.7: the positions of a pass

`Pos p n t`: the cursor number `n` of a regular pass is launched at the real point `t`; its marks ahead are
steps of the wall beyond `t`, and its marks behind lie on the part already drawn. `past_sub`: that part is
covered by the interval up to `t` and the active pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (pieceOf step_past piece_facts OnPiece Rim rim_cases)

variable {s : Side} {f : SphereMap} {P : Curve}

theorem sgn (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]

/-- The chart of a walk keeps the order of the side. -/
theorem Trav.order (h : Trav s f P) : ∃ g : ℝ → ℝ, (∀ x, 0 ≤ x → f (realPt (s.sign * x)) =
    realPt (s.sign * g x)) ∧ StrictMonoOn g (Ici 0) ∧ 0 ≤ g 0 := by
  obtain ⟨g, h1, h2⟩ := h.real
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ s.sign * (s.sign * x) := fun x hx => by rwa [sgn]
  refine ⟨fun x => s.sign * g (s.sign * x), fun x hx => by rw [h1 _ (h3 x hx), sgn], ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : (0 : ℝ) ≤ y := hy
    cases s
    · have := h2 (a := -y) (b := -x) (by simpa [Side.sign] using hy') (by simpa [Side.sign] using hx')
        (by linarith)
      simp only [Side.sign, neg_mul, one_mul]
      linarith
    · have := h2 (a := x) (b := y) (by simpa [Side.sign] using hx') (by simpa [Side.sign] using hy') hxy
      simpa [Side.sign] using this
  · have h4 : f (realPt 0) ∈ Rim s := h.rim (Or.inl rfl)
    rw [h1 0 (by simp)] at h4
    rcases rim_cases h4 with h5 | ⟨x, hx, h5⟩
    · exact absurd h5 (OnePoint.coe_ne_infty _)
    · show 0 ≤ s.sign * g (s.sign * 0)
      rw [mul_zero, realPt_inj h5]; exact hx

/-- The position of the cursor number `n`. -/
structure Pos (p : Pass) (n : ℕ) (t : ℝ) : Prop where
  tip : (p.cursor n).chart (pt 0) = realPt (p.side.sign * t)
  nn : 0 ≤ t
  first : n = 0 → t = 0
  mark : 0 < n → ∃ m ∈ p.data.steps, m.1 ≤ t
  fwd : ∀ m ∈ (p.cursor n).w.sites p.side, 0 < p.side.sign * m → ∃ i ∈ p.data.steps, t < i.1 ∧
    (p.cursor n).chart (realPt m) = realPt (p.side.sign * i.1)
  rear : ∀ m ∈ (p.cursor n).w.sites p.side.opp, (p.cursor n).chart (realPt m) ∈ (p.cursor n).past.trace

variable {p : Pass}

theorem pos_zero (hu : p.data.valid) : Pos p 0 0 where
  tip := by rw [mul_zero]; rfl
  nn := le_rfl
  first := fun _ => rfl
  mark := fun h => absurd h (lt_irrefl _)
  fwd := by
    rintro m ⟨q, hq⟩ hm
    have hq' : (m, q) ∈ (passWord p.k p.side p.data).atSide p.side := hq
    rw [(N8_4Fin.pw_side p.side hu).1, List.mem_cons] at hq'
    rcases hq' with e | hq'
    · have e0 : m = 0 := congrArg Prod.fst e
      rw [e0] at hm; simp at hm
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 hq'
      have e1 : p.side.sign * i.1 = m := congrArg Prod.fst e
      exact ⟨i, hi, ((valid_iff _).1 hu).2 i hi, by rw [← e1]; rfl⟩
  rear := by
    rintro m ⟨q, hq⟩
    have hq' : (m, q) ∈ (passWord p.k p.side p.data).atSide p.side.opp := hq
    rw [(N8_4Fin.pw_side p.side hu).2, List.mem_singleton] at hq'
    have e0 : m = 0 := congrArg Prod.fst hq'
    rw [e0]
    have := start_mem (Curve.const (pt 0))
    rwa [show (Curve.const (pt 0)).start = pt 0 from (trav_id p.side).walk.start] at this

/-- **The next position.** -/
theorem pos_succ (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} {t : ℝ}
    (hp : Pos p n t) {ζ : SphereMap} {x : ℝ}
    (hs : Step p.k p.side (p.cursor n) (p.cursor (n + 1)) ζ x) (h0 : (p.cursor n).done = false) :
    ∃ t', Pos p (n + 1) t' ∧ t < t' ∧ (p.cursor n).chart (realPt x) = realPt (p.side.sign * t') ∧
      ∀ q ∈ (p.cursor (n + 1)).past.trace, q ∈ (p.cursor n).past.trace ∨ OnPiece p n q ∨
        ∃ y, 0 ≤ y ∧ y ≤ t' ∧ q = realPt (p.side.sign * y) := by
  have hT := (st_all hk hu hR n h0).1.trav
  obtain ⟨g, g1, g2, g3⟩ := Trav.order hT
  have hx0 : 0 < p.side.sign * x := hs.pos
  have e0 : t = g 0 := by
    have h1 := g1 0 le_rfl
    rw [mul_zero, realPt_zero, hp.tip] at h1
    exact mul_left_cancel₀ (sign_ne _) (realPt_inj h1)
  have ex : (p.cursor n).chart (realPt x) = realPt (p.side.sign * g (p.side.sign * x)) := by
    rw [← g1 _ hx0.le, sgn]
  have htt : t < g (p.side.sign * x) := by rw [e0]; exact g2 (mem_Ici.2 le_rfl) hx0.le hx0
  have hpast : (p.cursor (n + 1)).past.trace = (p.cursor n).past.trace ∪
      (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace := by
    rw [hs.past]
    exact (hT.ext hs.trav.walk hs.simple).2.2.2
  have hmark : ∀ m : ℝ, 0 < p.side.sign * m → ∀ i : ℝ,
      (p.cursor n).chart (realPt m) = realPt (p.side.sign * i) → i = g (p.side.sign * m) := by
    intro m hm i hi
    rw [← sgn p.side m, g1 _ hm.le] at hi
    exact (mul_left_cancel₀ (sign_ne _) (realPt_inj hi)).symm
  refine ⟨g (p.side.sign * x), ⟨?_, hp.nn.trans htt.le, fun h => absurd h (Nat.succ_ne_zero n),
    fun _ => ?_, ?_, ?_⟩, htt, ex, ?_⟩
  · rw [hs.chart]
    show (p.cursor n).chart (ζ (pt 0)) = _
    rw [hs.zero, ex]
  · obtain ⟨m, hm, hm0, hmx⟩ := hs.mark
    obtain ⟨i, hi, -, e⟩ := hp.fwd m hm hm0
    refine ⟨i, hi, ?_⟩
    rw [hmark m hm0 i.1 e]
    exact g2.monotoneOn (mem_Ici.2 hm0.le) (mem_Ici.2 hx0.le) hmx
  · intro m hm hm0
    obtain ⟨m', hm', hxm, e⟩ := hs.ahd m hm hm0
    obtain ⟨i, hi, -, e'⟩ := hp.fwd m' hm' (hx0.trans hxm)
    refine ⟨i, hi, ?_, ?_⟩
    · rw [hmark m' (hx0.trans hxm) i.1 e']
      exact g2 (mem_Ici.2 hx0.le) (mem_Ici.2 (hx0.trans hxm).le) hxm
    · rw [hs.chart]
      show (p.cursor n).chart (ζ (realPt m)) = _
      rw [e, e']
  · intro m hm
    rw [hs.chart, hpast]
    rcases hs.rear m hm with h1 | ⟨m', hm', e⟩
    · exact Or.inr ⟨_, h1, rfl⟩
    · refine Or.inl ?_
      show (p.cursor n).chart (ζ (realPt m)) ∈ _
      rw [e]; exact hp.rear m' hm'
  · intro q hq
    rw [hpast] at hq
    rcases hq with hq | ⟨y, hy, rfl⟩
    · exact Or.inl hq
    · right
      by_cases hr : (p.cursor n).w.ready
      · left
        refine ⟨h0, hr, y, ?_, rfl⟩
        rwa [show pieceOf p.k p.side (p.cursor n) = (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path
          by unfold pieceOf; simp only [hr, ite_true]] at hy
      · right
        have hE : (p.cursor n).w.sites p.side ∩ p.side.ray ≠ ∅ := by
          obtain ⟨m, hm, hm0, -⟩ := hs.mark
          exact nonempty_iff_ne_empty.1 ⟨m, hm, hm0⟩
        rw [show pieceOf p.k p.side (p.cursor n) = linePiece 0 (nextMark (p.cursor n).w p.side)
          by unfold pieceOf; simp only [hr, ite_false, hE]] at hy
        have hfin := hs.fin
        rw [show pieceOf p.k p.side (p.cursor n) = linePiece 0 (nextMark (p.cursor n).w p.side)
          by unfold pieceOf; simp only [hr, ite_false, hE]] at hfin
        have hpos := (Finset.mem_filter.1 (nextMark_spec hE).1).2
        have h6 := trav_translate hpos
        have hxe : nextMark (p.cursor n).w p.side = x := by
          have h7 := h6.1.tip
          rw [hfin, ← realPt_zero, translate_realPt, zero_add] at h7
          exact (realPt_inj h7).symm
        rw [h6.2.2, hxe] at hy
        obtain ⟨z, ⟨hz0, hzx⟩, rfl⟩ := hy
        refine ⟨g (p.side.sign * z), ?_, g2.monotoneOn (mem_Ici.2 hz0) (mem_Ici.2 hx0.le) hzx, ?_⟩
        · exact g3.trans (g2.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hz0) hz0)
        · rw [← g1 _ hz0, sgn]

/-- **Every cursor has a position.** -/
theorem exists_pos (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) :
    ∀ n, (p.cursor n).done = false → ∃ t, Pos p n t ∧ ∀ q ∈ (p.cursor n).past.trace,
      (∃ y, 0 ≤ y ∧ y ≤ t ∧ q = realPt (p.side.sign * y)) ∨ ∃ m < n, OnPiece p m q := by
  intro n
  induction n with
  | zero =>
    refine fun _ => ⟨0, pos_zero hu, fun q hq => Or.inl ⟨0, le_rfl, le_rfl, ?_⟩⟩
    have h1 : (p.cursor 0).past.trace = {pt 0} := DefectA06.trace_const _
    rw [h1] at hq
    rw [mul_zero, realPt_zero]; exact hq
  | succ n ih =>
    intro h
    have h0 := not_done_of_succ h
    obtain ⟨t, ht, hc⟩ := ih h0
    obtain ⟨ζ, x, hs⟩ := exists_step hk hu hR h
    obtain ⟨t', ht', htt, -, hc'⟩ := pos_succ hk hu hR ht hs h0
    refine ⟨t', ht', fun q hq => ?_⟩
    rcases hc' q hq with h1 | h1 | h1
    · rcases hc q h1 with ⟨y, h2, h3, h4⟩ | ⟨m, hm, h2⟩
      · exact Or.inl ⟨y, h2, h3.trans htt.le, h4⟩
      · exact Or.inr ⟨m, hm.trans (Nat.lt_succ_self n), h2⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, h1⟩
    · exact Or.inl h1

theorem pos_unique {n : ℕ} {t t' : ℝ} (h : Pos p n t) (h' : Pos p n t') : t = t' :=
  mul_left_cancel₀ (sign_ne _) (realPt_inj (h.tip.symm.trans h'.tip))

/-- The bank ahead of a cursor lies beyond its position. -/
theorem rim_beyond (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} {t : ℝ}
    (h0 : (p.cursor n).done = false) (hp : Pos p n t) {q : Sph} (hq : q ∈ Rim p.side) :
    (p.cursor n).chart q = pole ∨ ∃ y, t ≤ y ∧ (p.cursor n).chart q = realPt (p.side.sign * y) := by
  have hT := (st_all hk hu hR n h0).1.trav
  obtain ⟨g, g1, g2, g3⟩ := Trav.order hT
  rcases rim_cases hq with rfl | ⟨x, hx, rfl⟩
  · exact Or.inl hT.emb.inf
  · refine Or.inr ⟨g (p.side.sign * x), ?_, by rw [← g1 _ hx, sgn]⟩
    have h1 := g1 0 le_rfl
    rw [mul_zero, realPt_zero, hp.tip] at h1
    rw [mul_left_cancel₀ (sign_ne _) (realPt_inj h1)]
    exact g2.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx

end IGBlueprint.Lib.N10_7Fin
