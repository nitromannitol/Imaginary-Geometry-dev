import IGBlueprint.Lib.N14_1FinTrcRomChr
import IGBlueprint.Lib.N11_4RdpTrk

/-!
# Node 11.4, `RearStep`: a chord after a slit

The chord `d.after a t` for a usable stage: its region, its two ends, its values on the line (points of the slit, or values of `d` at alive
points), and its word when `d` has one mark `m` with weight `q` on the side `s` and the slit does not reach the line beyond `m`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW
open IGBlueprint.Lib.N14_1FinTrcRom (ray_val after_side loc_sign drv_of)
open IGBlueprint.Lib.N7_3Fin (loc)
open IGBlueprint.Lib.N6_4Fin (Al img cut_of)

variable {d : ChordData} {a : Stage} {t : ℝ≥0}

theorem sgn2 (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

theorem abs_sgn (s : Side) {x : ℝ} (hx : 0 ≤ x) : |s.sign * x| = x := by cases s <;> simp [Side.sign, abs_of_nonneg hx]

theorem aft_region : (d.after a t).region = left d a t := by
  show (d.f ∘ a.zipChart t) '' half = _
  rw [image_comp]; rfl

theorem aft_tip (hd : d.good) (hu : N11_3Fin.Usable d.w a) (hs : SlitMap a t) :
    (d.after a t).f (pt 0) = ((a.segment t).map d.f).finish := by
  obtain ⟨U, -, -, h0, -⟩ := StrongMarkov.zipChart_chord hu.good.2.2.1 hu.good.2.2.2 hu.good.1 hu.good.2.1 hs.2.2.1
  rw [N15_4Fin.finish_map_on hd.2.1.2 (seg_sub hs), ← h0]
  rfl

theorem aft_goal (hu : N11_3Fin.Usable d.w a) (hs : SlitMap a t) : (d.after a t).f pole = d.f pole := by
  obtain ⟨U, -, -, -, h1⟩ := StrongMarkov.zipChart_chord hu.good.2.2.1 hu.good.2.2.2 hu.good.1 hu.good.2.1 hs.2.2.1
  show d.f (a.zipChart t pole) = _
  rw [h1]

/-- The values on the line. -/
theorem aft_val (hd : d.good) (hu : N11_3Fin.Usable d.w a) (hs : SlitMap a t) (s : Side) {x : ℝ} (hx : 0 < x) :
    (d.after a t).f (realPt (s.sign * x)) ∈ ((a.segment t).map d.f).trace ∨
      ∃ z, 0 < z ∧ a.zipChart t (realPt (s.sign * x)) = realPt (s.sign * z) ∧ Al a.toDrive.realDriver t (s.sign * z) ∧
        img a.toDrive.realDriver t (s.sign * z) = s.sign * x := by
  rcases ray_val hu.good hs.2.2.1 (i := s) (x := s.sign * x) (by show 0 < s.sign * (s.sign * x); rwa [sgn2]) with h | ⟨y, hy, h1, h2, h3⟩
  · left
    rw [cut_trace hd hs]
    exact mem_image_of_mem _ h
  · exact Or.inr ⟨s.sign * y, hy, by rwa [sgn2], by rwa [sgn2], by rwa [sgn2]⟩

/-- **The word.** -/
theorem aft_word (hd : d.good) (hu : N11_3Fin.Usable d.w a) (hs : SlitMap a t) {s : Side} {m q : ℝ} (hm : 0 < m)
    (hw : d.w.atSide s = [(0, 0), (s.sign * m, q)]) (hal : ∀ x : ℝ, m ≤ x → realPt (s.sign * x) ∉ (a.segment t).trace) :
    ∃ M : ℝ, 0 < M ∧ (∀ y, 0 ≤ y → (d.after a t).w.cum s y = if M ≤ y then q else 0) ∧
      (∀ y, M ≤ y → ∃ z, m ≤ z ∧ (d.after a t).f (realPt (s.sign * y)) = d.f (realPt (s.sign * z))) ∧
      ∀ x z, 0 < x → m ≤ z → Al a.toDrive.realDriver t (s.sign * z) → img a.toDrive.realDriver t (s.sign * z) = s.sign * x → M ≤ x := by
  have ha := hu.good
  have ht : 0 < t := hs.2.2.1
  have hdr := drv_of ha ht
  have hcut := cut_of ha ht
  have hmA := N10_7Fin.alive_beyond ha s hm (t := t) fun v hv x hx e => hal x hx (by
    rw [N10_7Fin.mem_seg ha.1]; exact ⟨v, hv, by rw [e]; rfl⟩)
  have hm0 : 0 < s.sign * (s.sign * m) := by rwa [sgn2]
  set M := s.sign * loc s a.toDrive.realDriver t (s.sign * m) with hM
  have hself := hdr.loc_self hm0 hmA
  have hzip := hcut.zip hmA
  rw [← hself] at hzip
  have hsM : s.sign * M = loc s a.toDrive.realDriver t (s.sign * m) := by rw [hM, sgn2]
  have hM0 : 0 ≤ M := loc_sign ha ht hm0.le
  have hMpos : 0 < M := by
    refine lt_of_le_of_ne hM0 fun h => ?_
    rw [← hsM, ← h, mul_zero, N7_3Fin.realPt_zero] at hzip
    obtain ⟨U, -, -, h0, -⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
    refine hal m le_rfl ?_
    have h2 : realPt (s.sign * m) = (a.segment t).finish := hzip.symm.trans h0
    rw [h2]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hle : ∀ x z, 0 < x → m ≤ z → Al a.toDrive.realDriver t (s.sign * z) → img a.toDrive.realDriver t (s.sign * z) = s.sign * x → M ≤ x := by
    intro x z hx hz hAl him
    rcases hz.eq_or_lt with rfl | hz
    · rw [← hself] at him
      rw [hM, him, sgn2]
    · have hz0 : 0 < s.sign * (s.sign * z) := by rw [sgn2]; exact hm.trans hz
      have h1 := (hdr.order (m := s.sign * m) hz0 hAl fun e => hz.ne (by
        have := congrArg (fun v => s.sign * v) e
        simpa only [sgn2] using this)).2 (by rw [sgn2, sgn2]; exact hz)
      rwa [him, sgn2] at h1
  refine ⟨M, hMpos, fun y hy => ?_, fun y hy => ?_, hle⟩
  · have h0 : loc s a.toDrive.realDriver t 0 = loc s a.toDrive.realDriver t 0 := rfl
    rw [cum_eq, after_side hd.1.1 ha, hw]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_self, zero_add, add_zero]
    rw [← hsM, abs_sgn s hM0]
  · rcases hy.eq_or_lt with rfl | hy
    · refine ⟨m, le_rfl, ?_⟩
      show d.f (a.zipChart t (realPt (s.sign * M))) = _
      rw [hsM, hzip]
    · obtain ⟨z, hz, h1, h2⟩ := hdr.surj (s := s) (m := s.sign * m) (y := s.sign * y) hm0.le (by rw [sgn2]; exact hy)
      rw [sgn2] at hz
      refine ⟨s.sign * z, hz.le, ?_⟩
      show d.f (a.zipChart t (realPt (s.sign * y))) = _
      rw [sgn2, ← h2, hcut.zip h1]

end IGBlueprint.Lib.N11_4Rdp
