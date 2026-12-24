import IGBlueprint.Lib.N69_2FinBnkPrt
import IGBlueprint.Lib.N69_2FinBnkGo

/-!
# Node 69.2, `BankStep`: the right walk of the first copy goes along the line to the right port

`line_to` (deterministic): a walk which goes on along the line at every point below `y` comes to `y` along the line. **`right_line`**: this holds for the right walk of the first copy and
the point which goes to the right port.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_valid ev Track LineAt)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {K : ℝ} {a : Arrival} {W : Curve} {v y : ℝ} {C : Set Sample}

theorem line_to (hW : W.Simple) (h0 : W.run 0 = realPt 0) (hy : 0 < y) (hb : ∃ p ∈ Ioc (0 : ℝ) 1, ∃ z > 0, W.part 0 p = linePiece 0 z)
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 y, W.run t = realPt x → ∃ y' > x, ∀ x', x < x' → x' ≤ y' → ∃ q ∈ Ioc t 1, W.part t q = linePiece x x')
    (hv : v ∈ Ioo (0 : ℝ) 1) (hyv : W.run v = realPt y) : ∀ t ∈ Icc 0 v, ∃ x ∈ Icc 0 y, W.run t = realPt x := by
  set s : Set ℝ := {t | W.run t ∈ realPt '' Icc 0 y} with hs
  have hcp : IsCompact (realPt '' Icc 0 y) := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hcl : IsClosed s := hcp.isClosed.preimage (N17_2Window.continuous_run W)
  have piece : ∀ {t q x x' : ℝ}, 0 ≤ t → t < q → q ≤ 1 → x < x' → 0 ≤ x → x' ≤ y → W.part t q = linePiece x x' → ∀ r ∈ Icc t q, r ∈ s := fun {t q x x'} h1 h2 h3 h4 h5 h6 h r hr => by
    have h7 : W.run r ∈ (W.part t q).trace := by rw [N47_3Fin.trace_part W h1 h2.le h3]; exact mem_image_of_mem _ hr
    rw [h, N62_7Fin.Slit.line_trace, uIcc_of_le h4.le] at h7
    exact image_mono (Icc_subset_Icc h5 h6) h7
  have key : Icc 0 v ⊆ s := by
    refine (hcl.inter isClosed_Icc).Icc_subset_of_forall_exists_gt ⟨0, ⟨le_rfl, hy.le⟩, h0.symm⟩ fun t ht z hz => ?_
    obtain ⟨⟨x, hx, hxt⟩, ht0, htv⟩ := ht
    have hz : t < z := hz
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, htv.le.trans hv.2.le⟩
    have fin : ∀ {q x' : ℝ}, t < q → q ≤ 1 → x < x' → x' ≤ y → W.part t q = linePiece x x' → (s ∩ Ioc t z).Nonempty := fun {q x'} h1 h2 h3 h4 h =>
      ⟨min q z, piece ht0 h1 h2 h3 hx.1 h4 h _ ⟨(lt_min h1 hz).le, min_le_left _ _⟩, lt_min h1 hz, min_le_right _ _⟩
    rcases hx.1.eq_or_lt with h1 | h1
    · obtain rfl : t = 0 := hW htI ⟨le_rfl, zero_le_one⟩ (by rw [← hxt, ← h1, h0])
      obtain ⟨p, hp, z', hz', h2⟩ := hb
      obtain rfl := h1
      -- shorten the piece
      set x' := min z' y with hx'
      have hx'0 : 0 < x' := lt_min hz' hy
      obtain ⟨r, r', k1, k2, k3, k4, -, k5⟩ := line_piece (p := 0) (q := z') (v := 0) (v' := x') le_rfl hx'0 (min_le_left _ _)
      rw [k5 rfl] at k2 k4
      have h4 : W.part 0 (p * r') = linePiece 0 x' := by
        rw [← k4, ← h2, N64_6Fin.part_prefix _ ⟨hp.1.le, hp.2⟩ ⟨le_rfl, zero_le_one⟩ ⟨k2.le, k3⟩, mul_zero]
      exact fin (mul_pos hp.1 k2) (by nlinarith [hp.1, hp.2]) hx'0 (min_le_right _ _) h4
    · have h2 : x < y := hx.2.lt_of_ne fun h => htv.ne (hW htI ⟨hv.1.le, hv.2.le⟩ (by rw [← hxt, h, hyv]))
      have h3 : 0 < t := ht0.lt_of_ne fun h => h1.ne' (N43_3Fin.realPt_injective (by rw [hxt, ← h, h0]))
      obtain ⟨y', hy', h4⟩ := hg t ⟨h3, htv.trans hv.2⟩ x ⟨h1, h2⟩ hxt.symm
      obtain ⟨q, hq, h5⟩ := h4 (min y' y) (lt_min hy' h2) (min_le_left _ _)
      exact fin hq.1 hq.2 (lt_min hy' h2) (min_le_right _ _) h5
  exact fun t ht => by obtain ⟨x, hx, h⟩ := key ht; exact ⟨x, hx, h.symm⟩

theorem line_at (hW : W.Simple) (hy : 0 < y) (hv : v ∈ Ioo (0 : ℝ) 1) (hyv : W.run v = realPt y) (h : ∀ t ∈ Icc 0 v, ∃ x ∈ Icc 0 y, W.run t = realPt x) : LineAt W 0 v y := by
  refine ⟨0, ⟨le_rfl, hv.1⟩, fun t ht => ?_⟩
  obtain ⟨x, hx, h1⟩ := h t ⟨ht.1.le, ht.2.le⟩
  refine ⟨x, h1, fun σ hσ => ?_⟩
  obtain rfl : σ = .right := N59_1Fin.side_unique (x := y - 0) hσ (by show 0 < (1:ℝ) * _; linarith)
  have h2 : x < y := hx.2.lt_of_ne fun h => ht.2.ne (hW ⟨ht.1.le, ht.2.le.trans hv.2.le⟩ ⟨hv.1.le, hv.2.le⟩ (by rw [h1, h, hyv]))
  show 0 < (1:ℝ) * _; linarith

/-- The points of the first copy which go to the right bank. -/
theorem right_bank (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hf : fin a 0 y) (hv : imR a 0 y = a.port .right) (hy : 0 < y) : ∀ x ∈ Ioo 0 y,
    FarAt a 0 x ∧ imR a 0 x ∈ Ioo a.seam (a.port .right) := by
  intro x hx
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hg := gap_ne (i := 0) hz.mid
  obtain ⟨-, -, hp, -⟩ := port_side hz (Nat.zero_le _) hf hv hy.ne'
  have hsq : 0 < gapV a 0 * gapV a 0 := mul_self_pos.2 hg
  have hp' : ∀ x ∈ Icc 0 y, 0 = a.index.natAbs ∨ 0 < gapV a 0 * (gapV a 0 + x) := fun x hx => hp.imp id fun h => by
    rcases lt_or_gt_of_ne hg with h1 | h1 <;> nlinarith [hx.1, hx.2]
  have hpos : ∀ x ∈ Icc 0 y, ∀ x' ∈ Icc 0 y, 0 = a.index.natAbs ∨ 0 < (gapV a 0 + x) * (gapV a 0 + x') := fun x hx x' hx' => by
    rcases hp' x hx with h | h
    · exact Or.inl h
    rcases hp' x' hx' with h' | h'
    · exact Or.inl h'
    right
    refine pos_of_mul_pos_right (a := gapV a 0 * gapV a 0) ?_ hsq.le
    calc (0:ℝ) < _ := mul_pos h h'
      _ = _ := by ring
  have hxI : x ∈ Icc 0 y := ⟨hx.1.le, hx.2.le⟩
  have h1 := im_mono hg hx.1 (hpos 0 ⟨le_rfl, hy.le⟩ x hxI)
  have h2 := im_mono hg hx.2 (hpos x hxI y ⟨hy.le, le_rfl⟩)
  rw [imR_zero, show srcV a 0 = a.seam from ite_eq_left rfl] at h1
  rw [hv] at h2
  refine ⟨⟨(hp' x hxI).imp id fun h h' => ?_, ⟨hm.1.trans h1, h2⟩, fun h => absurd h (lt_irrefl _), h1.ne'⟩, h1, h2⟩
  rw [show gapV a 0 + x = 0 by linarith, mul_zero] at h; exact lt_irrefl _ h

/-- **The right walk of the first copy comes to the right port along the line.** -/
theorem right_line (hk : flowing (dual K)) (hek : a.k = dual K) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid)
    (hP : N42_1Fin.Path (dual K) (stp a 0) [ev .right] (ofV a 0)) (h0 : (wlkV K a 0 .right).run 0 = realPt 0)
    (hT : Track C (dual K) Side.right.θ (clean (stp a 0)) (shift (ofV a 0) (Side.right.θ * chi (dual K))) 0 (Curve.const (realPt 0)) (wlkV K a 0 .right))
    (hf : fin a 0 y) (hy' : imR a 0 y = a.port .right) (hy : 0 < y) (hv : v ∈ Ioo (0 : ℝ) 1) (hyv : (wlkV K a 0 .right).run v = realPt y) :
    ∀ t ∈ Icc 0 v, ∃ x ∈ Icc 0 y, (wlkV K a 0 .right).run t = realPt x := by
  have hsv := stp_valid (i := 0) hz hb (gap_ne hz.mid)
  have hread : ∀ x ∈ Ioo 0 y, (stp a 0).reading (dual K) Side.right.θ .right x = -2 ∧ x ∉ (clean (stp a 0)).changes ∧ (clean (stp a 0)).reading (dual K) Side.right.θ .right x = -2 := fun x hx => by
    obtain ⟨h1, h2⟩ := right_bank hz hf hy' hy x hx
    obtain ⟨-, h3, -⟩ := right_near hz h1 hx.1
    have h4 := right_read (hek ▸ hk) hθ hz h1.fin h2 h3
    rw [hek] at h4
    obtain ⟨h5, h6⟩ := far_clean hz hb (Nat.zero_le _) h1
    exact ⟨h4, h5, by rw [← h4]; unfold Steps.reading; rw [h6]⟩
  have hnear : N59_1Fin.Near (stp a 0) (dual K) Side.right.θ .right 0 fun v => v ≤ -2 := by
    unfold N59_1Fin.Near
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy), self_mem_nhdsWithin] with x h1 h2
    have h2 : 0 < (1:ℝ) * (x - 0) := h2
    exact (hread x ⟨by linarith, h1⟩).1.le
  obtain ⟨p, hp, z, hz', h1⟩ := ray_begin hk hsv hP hnear
  have hz' : 0 < (1:ℝ) * z := hz'
  refine line_to hT.simple h0 hy ⟨p, hp, z, by linarith, h1⟩ (fun t ht x hx hxt => ?_) hv hyv
  obtain ⟨h2, h3, h4⟩ := hread x hx
  rcases hT.go t ht x hxt .right (by show 0 < (1:ℝ) * (x - 0); linarith [hx.1]) with ⟨-, y', h5, h6⟩ | ⟨h5, -⟩
  · have h5 : 0 < (1:ℝ) * (y' - x) := h5
    refine ⟨y', by linarith, fun x' h7 h8 => h6 x' ?_ ?_⟩
    · show 0 < (1:ℝ) * _; linarith
    · show 0 ≤ (1:ℝ) * _; linarith
  · have := near_iff (clean_valid hsv) h3 h5
    rw [h4] at this; exact absurd this (lt_irrefl _)

end IGBlueprint.Lib.N69_2Fin
