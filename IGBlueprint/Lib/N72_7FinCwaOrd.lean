import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_8FinGorLkB

/-!
# Node 72.7, `WallSide`: the order of the contacts, and the embedding in the coordinate of the cover

`contact_order`: a simple chord from `0` to `∞` in the closed half-plane meets each half-line away from `0`. `emb_em`: the embedding of a record is the lift `em` of the inverse
map, so it moves by `2π` when the line moves by one turn (`em_down`), and it takes `0` to the lifted tip (`em_tip`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good T Old old)
open IGBlueprint.Lib.N72_3Fin.Lap (em Em dn cu)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- **The order of the contacts.** -/
theorem contact_order {C : Curve} (hs : C.Simple) (hh : halfChord C) {q q' a b : ℝ} (hq : 0 < q) (hqq : q < q') (hq' : q' < 1)
    (ea : C.run q = realPt a) (eb : C.run q' = realPt b) : (0 < a → 0 < b → a < b) ∧ (a < 0 → b < 0 → b < a) := by
  obtain ⟨β, hβ, -⟩ := N72_5Fin.chord_sec hs hh
  have hp := Real.pi_pos
  have h1 := real_sec hs hh hβ ⟨hq, hqq.trans hq'⟩ (by rw [ea]; exact Complex.ofReal_im a) q' ⟨hqq, hq'⟩
  obtain ⟨h2, h3⟩ := N72_8Fin.sec_before hs hh hβ (s := b) ⟨hq.trans hqq, hq'⟩ eb
  obtain ⟨h4, h5⟩ := hβ.1.2 (q, q') ⟨⟨hq.le, hqq.trans hq'⟩, ⟨(hq.trans hqq).le, hq'⟩, hqq⟩
  have h6 : value (C.run q') - value (C.run q) = ((b - a : ℝ) : ℂ) := by
    rw [ea, eb]; show (b : ℂ) - (a : ℂ) = _; push_cast; rfl
  simp only [h6] at h4 h5
  have h7 : ‖((b - a : ℝ) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 h4
  have h7' : 0 < ‖((b - a : ℝ) : ℂ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h7)
  have h8 : b - a = ‖((b - a : ℝ) : ℂ)‖ * Real.cos (β q q') := by
    have := congrArg Complex.re h5
    unfold cis at this
    rwa [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
  constructor <;> intro ha hb
  · have h9 := h2 hb q ⟨hq.le, hqq⟩
    rw [show β q q' = 0 from le_antisymm h9.2 h1.1, Real.cos_zero, mul_one] at h8
    linarith
  · have h9 := h3 hb q ⟨hq.le, hqq⟩
    rw [show β q q' = π from le_antisymm h1.2 h9.1, Real.cos_pi] at h8
    linarith

theorem dn_real {c : ℝ} (hc : c ≠ 0) : dn (c : ℂ) = realPt (-c⁻¹) := by
  show exchange (pt (c : ℂ)) = _
  rw [N33_1Fin.exchange_pt (by exact_mod_cast hc)]
  show pt _ = pt _
  push_cast; rfl

theorem cu_real {t : ℝ} (ht : t ≠ 0) : cu (realPt t) = ((-t⁻¹ : ℝ) : ℂ) := by
  show value (exchange (pt (t : ℂ))) = _
  rw [N33_1Fin.exchange_pt (by exact_mod_cast ht)]
  show -(t : ℂ)⁻¹ = _
  push_cast; rfl

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision}

/-- **The embedding of a record is the lift of the inverse map.** -/
theorem emb_em (h : Good p x.1) (hd : d.record p x) : InjOn d.embed (closure half) ∧ ∀ y : ℝ, d.embed (realPt y) = dn (em x.1.W (T p x.1) y) := by
  obtain ⟨hW, -⟩ := N72_5Fin.rec_old h hd
  obtain ⟨q, L⟩ := N72_3Fin.Lap.gm_loop h
  obtain ⟨a, hA, e⟩ := N72_3Fin.Lap.cut_right h hW L
  have g := h.sound.gen
  have hO : Old x.1 (T p x.1) (Em x.1 (T p x.1)) d.old (old p x.1) ((d.old .right).part a 1) := by
    refine ⟨N72_3Fin.Lap.chart_ext g, N72_3Fin.Lap.E_ext h hW L hA e, N72_3Fin.Lap.E_inj h hW L hA e, N72_3Fin.Lap.Em_pole, N72_3Fin.Lap.E_half h hW L hA e,
      N72_3Fin.Lap.Em_cover g, h.old_lift.start, ?_, h.old_lift.map, hW, N72_3Fin.Lap.wall_split h hW L hA e, ?_, N72_3Fin.Lap.band_meet h hW L hA e,
      fun x hx y hy e1 => N72_3Fin.Lap.band_once h hW L hA e hx hy e1, fun x hx => N72_3Fin.Lap.band_off h hW L hA e hx⟩
    · rw [N72_3Fin.Lap.old_fin h, N72_3Fin.Lap.E_end h hW L hA e]
    · rw [N60_4Fin.part_start, N72_3Fin.Lap.E_neg h hW L hA e, ← e, N72_3Fin.Lap.dn_wal h hW L hA e (hA.sub ⟨hA.mem.1.le, le_rfl⟩)]
  have h1 := N72_5Fin.emb_eq h hd hO
  exact ⟨hO.inj.congr h1.symm, fun y => (h1 (N72_3Fin.real_cl y)).trans (N72_3Fin.Lap.Em_pt _)⟩

theorem em_down (h : Good p x.1) (y : ℝ) : em x.1.W (T p x.1) ((y - 1 : ℝ) : ℂ) = em x.1.W (T p x.1) y - 2 * π := by
  have := N72_3Fin.Lap.em_int (T := T p x.1) h.sound.gen (y : ℂ) (-1)
  rw [show ((y - 1 : ℝ) : ℂ) = (y : ℂ) + ((-1 : ℤ) : ℂ) by push_cast; ring, this]; push_cast; ring

theorem em_tip (h : Good p x.1) : em x.1.W (T p x.1) ((0 : ℝ) : ℂ) = radialCoverTip x.1.W (T p x.1) := by
  unfold N72_3Fin.Lap.em N23_1.radialCoverTip
  rw [Complex.ofReal_zero, mul_zero, add_zero]

/-- The point over the tip is on the line exactly if the tip is on the circle. -/
theorem em_im (h : Good p x.1) (hd : d.record p x) (hf : coneProjection (d.embed (realPt 0)) ∈ frontier disc) : (em x.1.W (T p x.1) ((0 : ℝ) : ℂ)).im = 0 := by
  rw [(emb_em h hd).2, N72_5Fin.frontier_disc_eq, N72_5Fin.cone_cu (N72_3Fin.Lap.dn_ne _), N72_3Fin.Lap.cu_dn] at hf
  obtain ⟨z, hz, e⟩ := hf
  rw [OnePoint.coe_injective e, mem_sphere_zero_iff_norm, Complex.norm_exp, Real.exp_eq_one_iff] at hz
  simpa using hz

end IGBlueprint.Lib.N72_7Fin
