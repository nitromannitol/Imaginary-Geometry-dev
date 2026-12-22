import IGBlueprint.Lib.N29_5PinOrder

/-! # 34.4 `room_ends`: the corner data of a room and the two sides of a common point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N29_1

/-- The entry `c0` and exit `c1` of a room are common points of the two lines, at the parameters
`s0 < s1` on the first and `t0 < t1` on the second, and the two open arcs between them bound the
room. -/
structure RoomCorners (a c : Passage) (D : Set ℂ) (c0 c1 : ℂ) (s0 s1 t0 t1 : ℝ) : Prop where
  s_lt : s0 < s1
  t_lt : t0 < t1
  a0 : a.pos s0 = c0
  b0 : c.pos t0 = c0
  a1 : a.pos s1 = c1
  b1 : c.pos t1 = c1
  a_mem : a.pos '' Ioo s0 s1 ⊆ closure D
  b_mem : c.pos '' Ioo t0 t1 ⊆ closure D
  apart : Disjoint (a.pos '' Ioo s0 s1) (c.pos '' Ioo t0 t1)
  front : frontier D ⊆ a.pos '' Icc s0 s1 ∪ c.pos '' Icc t0 t1

/-- The two sides of the common point of the two lines at the parameters `s` on `a`, `t` on `c`. -/
structure CutSides (a c : Passage) (s t : ℝ) (V W : Set ℂ) : Prop where
  open_lo : IsOpen V
  open_hi : IsOpen W
  disj : Disjoint V W
  cover : a.gapRegion c ⊆ V ∪ W
  a_lo : ∀ u < s, a.pos u ∈ V
  a_hi : ∀ u, s < u → a.pos u ∈ W
  b_lo : ∀ u < t, c.pos u ∈ V
  b_hi : ∀ u, t < u → c.pos u ∈ W

/-! ## Proved: the cuts exist -/

theorem exists_cutSides {a c : Passage} (ha : a.line) (hc : c.line) (hac : Above a.pos c.pos)
    {s t : ℝ} {z : ℂ} (hs : a.pos s = z) (ht : c.pos t = z) : ∃ V W, CutSides a c s t V W := by
  obtain ⟨V, W, hV, hW, hd, hcov, hf⟩ := N29_5.exists_pin_cut_of ha hc hac (z := z) ⟨s, hs⟩ ⟨t, ht⟩
  have pa := N29_5.properLine_of_line ha
  have pc := N29_5.properLine_of_line hc
  have h1 := hf a.pos pa (disjoint_left.2 fun w hw h => N29_5.notMem_of_mem_down pa h hw)
    (pc.disjoint_closure_down.mono_right (Above.dual pa pc hac)).symm s hs
  have h2 := hf c.pos pc (pa.disjoint_closure_up.mono_right hac).symm
    (disjoint_left.2 fun w hw h => N29_5.notMem_of_mem_up pc h hw) t ht
  exact ⟨V, W, ⟨hV, hW, hd, hcov, h1.1, h1.2, h2.1, h2.2⟩⟩

end IGBlueprint.Lib.N34_4
