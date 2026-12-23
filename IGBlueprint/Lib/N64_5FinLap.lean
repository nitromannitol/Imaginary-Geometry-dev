import IGBlueprint.Lib.N64_5FinDefs
import IGBlueprint.Lib.N65_2FinNew
import IGBlueprint.Lib.N63_6FinWin
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 64.5: the lap (`LapStep`)

`lapP d w` is the image of the point `lapAt w` of the boundary. `seg_facts`: the image of a piece of the boundary is a simple curve. `lapStep`: the lap of 60.4
is `lap d` and the foot cuts it into `back` and `ahead`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N57_2Fin (wp wp_inj wp_cont wp_ne wp_closure real_of pt_half)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N65_2Fin (gg right_lap)
open IGBlueprint.Lib.N63_6Fin (cont_toRight toRight_cl)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_all join_adj join_split sub_part part_tr)

local notation "I" => unitInterval

/-! ### The points of the boundary -/

theorem lapAt_wp (w : ℝ) : lapAt w = wp ((2 * π * w : ℝ) : ℂ) := by
  have := right_lap .right w
  simp only [Side.sign, one_mul] at this
  exact this

theorem lapAt_inj : Function.Injective lapAt := fun a b h => by
  rw [lapAt_wp, lapAt_wp] at h
  have := Complex.ofReal_injective (wp_inj h)
  exact mul_left_cancel₀ Real.two_pi_pos.ne' this

theorem lapAt_cont : Continuous lapAt := by
  rw [show lapAt = fun w => wp ((2 * π * w : ℝ) : ℂ) from funext lapAt_wp]
  exact wp_cont.comp (by fun_prop)

theorem lapAt_cl (w : ℝ) : lapAt w ∈ closure half := by rw [lapAt_wp]; exact wp_closure (by simp)

theorem lapAt_zero : lapAt 0 = pole := by rw [lapAt_wp, mul_zero, Complex.ofReal_zero]; exact N57_2Fin.wp_zero

theorem lapAt_not_half (w : ℝ) : lapAt w ∉ half := fun h => by
  have h1 := N57_2Fin.half_wc h
  rw [lapAt_wp, N57_2Fin.wc_wp, Complex.ofReal_im] at h1
  exact lt_irrefl _ h1

theorem lapAt_of {x : Sph} (hx : x ∈ frontier half) (h0 : lapOf x ≠ 0) : lapAt (lapOf x) = x := by
  rcases N17_2Far.frontier_half_cases hx with rfl | ⟨r, rfl⟩
  · exact absurd (show coverLap (0 : ℂ).re = 0 by simp [coverLap]) h0
  · have hv : lapOf (realPt r) = -1 / (2 * π * r) := rfl
    have hr : r ≠ 0 := fun e => h0 (hv.trans (by rw [e]; simp))
    have hp := Real.pi_pos.ne'
    show lapAt (lapOf (realPt r)) = realPt r
    rw [hv]
    show exchange (realPt (2 * π * (-1 / (2 * π * r)))) = _
    rw [show 2 * π * (-1 / (2 * π * r)) = -r⁻¹ by field_simp, N47_2Fin.exch_real (neg_ne_zero.2 (inv_ne_zero hr)), inv_neg, inv_inv, neg_neg]

/-! ### Curves -/

/-- The rest of a simple curve after a beginning. -/
theorem after_simple {c : Curve} (hc : c.Simple) {a : ℝ} (ha : a ∈ I) : c.after (c.part 0 a) = c.part a 1 := by
  have h1 : ∃ e, ∃ t ∈ I, c.part 0 t = c.part 0 a ∧ c.part t 1 = e := ⟨_, a, ha, rfl, rfl⟩
  obtain ⟨t, ht, e, h2⟩ := Classical.epsilon_spec h1
  have h3 := congrArg Curve.finish e
  rw [part_finish, part_finish] at h3
  obtain rfl := hc ht ha h3
  exact h2.symm

theorem rev_facts {c : Curve} (hc : c.Simple) : c.rev.Simple ∧ c.rev.trace = c.trace ∧ c.rev.start = c.finish ∧ c.rev.finish = c.start := by
  have hF : ContinuousOn (fun s => c.run (1 + (0 - 1) * s)) (Icc 0 1) := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, 1 + (0 - 1) * s ∈ I := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨hφ.simple fun s hs t ht e => by linarith [hc (hm s hs) (hm t ht) e], hφ.trace.trans ?_, hφ.start.trans ?_, hφ.finish.trans ?_⟩
  · ext x
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, hm s hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by show c.run (1 + (0 - 1) * (1 - s)) = _; congr 1; ring⟩
  · show c.run _ = c.run 1; norm_num
  · show c.run _ = c.run 0; norm_num

/-- Two simple curves with one start and one end are the same if one lies on the other. -/
theorem same_of_sub {c e : Curve} (hc : c.Simple) (he : e.Simple) (h0 : c.start = e.start) (h1 : c.finish = e.finish) (hs : c.trace ⊆ e.trace) : c = e := by
  obtain ⟨χ, T⟩ := Trk.of_sub (F := id) hc he mem0 mem1 zero_lt_one mem0 mem1 zero_lt_one continuousOn_id (injOn_id _) (by rw [image_id]; exact hs) h0 h1
  have h2 := T.imageC
  rw [image_id] at h2
  exact N9_4Fin.simple_eq hc he h2.symm h0 h1

/-! ### Images of pieces of the boundary -/

section Seg

variable {d : Fusion} (h : N65_2Fin.Good d)
include h

theorem inc_cont : ContinuousOn (inclusion d) (closure half) := (N57_2Fin.Ph_cont h.run.gen).congr h.incl
theorem inc_inj : InjOn (inclusion d) (closure half) := h.Ph_injOn.congr h.incl.symm

theorem upp_cont : ContinuousOn (upp d) (closure half) := (inc_cont h).comp (cont_toRight _).continuousOn fun _ hx => toRight_cl _ hx

theorem upp_inj : InjOn (upp d) (closure half) := fun x hx y hy e => by
  have h1 := inc_inj h (toRight_cl _ hx) (toRight_cl _ hy) e
  rw [← N1_1.toRight_invol (Fusion.side d) x, h1, N1_1.toRight_invol]

theorem seg_facts {a b : ℝ} (hab : a ≠ b) : ((lapArc a b).map (upp d)).Simple ∧ ((lapArc a b).map (upp d)).start = upp d (lapAt a) ∧
    ((lapArc a b).map (upp d)).finish = upp d (lapAt b) ∧
    ((lapArc a b).map (upp d)).trace = (fun t => upp d (lapAt (a + (b - a) * t))) '' Icc 0 1 := by
  have h1 : ContinuousOn (fun t : ℝ => lapAt (a + (b - a) * t)) (Icc 0 1) := (lapAt_cont.comp (by fun_prop)).continuousOn
  have h2 : ContinuousOn (fun t : ℝ => upp d (lapAt (a + (b - a) * t))) (Icc 0 1) := (upp_cont h).comp h1 fun t _ => lapAt_cl _
  have e : (lapArc a b).map (upp d) = Curve.ofFun fun t => upp d (lapAt (a + (b - a) * t)) := N62_7Fin.map_ofFun h1 h2
  obtain ⟨φ, hφ⟩ := exists_clocked h2
  rw [e]
  refine ⟨hφ.simple fun s _ t _ e' => ?_, hφ.start.trans (by simp), hφ.finish.trans (by simp), hφ.trace⟩
  have h3 := lapAt_inj (upp_inj h (lapAt_cl _) (lapAt_cl _) e')
  exact mul_left_cancel₀ (sub_ne_zero.2 hab.symm) (by linarith)

/-- The trace of the image of a piece which runs down. -/
theorem seg_trace {a b : ℝ} (hab : b < a) : ((lapArc a b).map (upp d)).trace = upp d '' (lapAt '' Icc b a) := by
  rw [(seg_facts h hab.ne').2.2.2, image_image]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hd : 0 < a - b := by linarith
    refine ⟨(a - w) / (a - b), ⟨div_nonneg (by linarith [hw.2]) hd.le, (div_le_one hd).2 (by linarith [hw.1])⟩, ?_⟩
    simp only
    congr 2
    have : (b - a) * ((a - w) / (a - b)) = -(a - w) := by field_simp; ring
    linarith

theorem seg_trace' {a b : ℝ} (hab : a < b) : ((lapArc a b).map (upp d)).trace = upp d '' (lapAt '' Icc a b) := by
  rw [(seg_facts h hab.ne).2.2.2, image_image]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hd : 0 < b - a := by linarith
    refine ⟨(w - a) / (b - a), ⟨div_nonneg (by linarith [hw.1]) hd.le, (div_le_one hd).2 (by linarith [hw.2])⟩, ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem up_zero : upp d (lapAt 0) = rPlus d := by rw [h.upp_lap, h.gg_zero]
theorem up_one : upp d (lapAt (-1)) = rMinus d := by rw [h.upp_lap, h.gg_neg_one]

end Seg

end IGBlueprint.Lib.N64_5Fin
