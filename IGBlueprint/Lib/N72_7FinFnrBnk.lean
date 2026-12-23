import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_6FinCrtDet
import IGBlueprint.Lib.N72_7FinFnrLap
import IGBlueprint.Lib.N77_3FinWay
import IGBlueprint.Lib.N77_3FinPull

/-!
# Node 72.7, `NearStep`: the right bank up to the end of the lap

`emb_em`: the embedding of a record is the explicit lift `Em`. `bank_split`: up to the foot the right bank is the image of the wall, then it runs on the lap to the left.
`lap_order`: the order of the times on the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good real_cl Old old)
open IGBlueprint.Lib.N72_3Fin.Lap (Em Em_pt dn cu cu_dn)
open QuantumZipper (H Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

/-- The lift of the chart is the embedding of `lapStep`. -/
theorem old_em {r : Radial} {W : BankPair} (h : Good p r) (hW : W.encloses (old p r)) : ∃ R, Old r (T p r) (Em r (T p r)) W (old p r) R := by
  obtain ⟨q, L⟩ := N72_3Fin.Lap.gm_loop h
  obtain ⟨a, hA, e⟩ := N72_3Fin.Lap.cut_right h hW L
  have g := h.sound.gen
  refine ⟨(W .right).part a 1, N72_3Fin.Lap.chart_ext g, N72_3Fin.Lap.E_ext h hW L hA e, N72_3Fin.Lap.E_inj h hW L hA e, N72_3Fin.Lap.Em_pole, N72_3Fin.Lap.E_half h hW L hA e,
    N72_3Fin.Lap.Em_cover g, h.old_lift.start, ?_, h.old_lift.map, hW, N72_3Fin.Lap.wall_split h hW L hA e, ?_, N72_3Fin.Lap.band_meet h hW L hA e,
    fun x hx y hy e1 => N72_3Fin.Lap.band_once h hW L hA e hx hy e1, fun x hx => N72_3Fin.Lap.band_off h hW L hA e hx⟩
  · rw [N72_3Fin.Lap.old_fin h, N72_3Fin.Lap.E_end h hW L hA e]
  · rw [N60_4Fin.part_start, N72_3Fin.Lap.E_neg h hW L hA e, ← e, N72_3Fin.Lap.dn_wal h hW L hA e (hA.sub ⟨hA.mem.1.le, le_rfl⟩)]

theorem emb_em (h : Good p x.1) (hd : d.record p x) : EqOn d.embed (Em x.1 (T p x.1)) (closure half) := by
  obtain ⟨R, hE⟩ := old_em h (N72_5Fin.rec_old h hd).1
  exact N72_5Fin.emb_eq h hd hE

theorem emb_pt (h : Good p x.1) (hd : d.record p x) {z : ℂ} (hz : 0 ≤ z.im) : d.embed (pt z) = dn (N72_3Fin.Lap.em x.1.W (T p x.1) z) := by
  rw [emb_em h hd (N4_5.pt_mem_closure_half hz), Em_pt]

theorem val_dn (w : ℂ) : value (dn w) = -w⁻¹ := by
  unfold N72_3Fin.Lap.dn
  by_cases h : w = 0
  · rw [h, N33_1Fin.exchange_zero, inv_zero, neg_zero]; rfl
  · rw [N33_1Fin.exchange_pt h]; rfl

theorem emb_val (h : Good p x.1) (hd : d.record p x) {z : ℂ} (hz : 0 ≤ z.im) : value (d.embed (pt z)) = Fm x.1.W (T p x.1) z := by
  rw [emb_pt h hd hz, val_dn]; rfl

theorem em_injb (h : Good p x.1) (hd : d.record p x) : InjOn (N72_3Fin.Lap.em x.1.W (T p x.1)) Hbar := fun z hz w hw e => by
  have h1 := N72_6Fin.emb_inj h hd (N4_5.pt_mem_closure_half hz) (N4_5.pt_mem_closure_half hw) (by rw [emb_pt h hd hz, emb_pt h hd hw, e])
  exact OnePoint.coe_injective h1

/-- The point of the lap `z` over the disc is not the opening. -/
theorem em_nz_of (h : Good p x.1) (hd : d.record p x) {z : ℂ} (hz : 0 ≤ z.im) (hc : d.embed (pt z) ≠ pole) : N72_3Fin.Lap.em x.1.W (T p x.1) z ≠ 0 := fun e => hc (by
  rw [emb_pt h hd hz, e]; exact N33_1Fin.exchange_zero)

/-! ### Times -/

/-- A part of a part from its start. -/
theorem part_head {c : Curve} {θ v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hθ : θ ≤ 1) : ∃ t ∈ Icc θ 1, (c.part θ 1).part 0 v = c.part θ t := by
  have hf : ContinuousOn (fun s : ℝ => c.run (θ + (1 - θ) * s)) (Icc 0 1) := ((N60_4Fin.run_cont c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, h1, h2, h3, h4⟩ := N77_3Fin.Sup.sub_part hf
  obtain ⟨u, hu, e⟩ : v ∈ φ '' Icc 0 1 := intermediate_value_Icc zero_le_one h1 (by rwa [h2, h3])
  refine ⟨θ + (1 - θ) * u, ⟨by have := mul_nonneg (sub_nonneg.2 hθ) hu.1; linarith, by have := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hθ); linarith⟩, ?_⟩
  have h5 := h4 0 ⟨le_rfl, zero_le_one⟩ u hu hu.1
  rw [h2, e] at h5
  refine (show (c.part θ 1).part 0 v = _ from h5).trans ?_
  unfold Curve.part
  refine congrArg _ (funext fun s => ?_)
  congr 1; ring

/-- **The right bank to the end of the lap.** -/
theorem bank_split (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ t₁ ∈ Icc t₀ 1, (banks p x .right).run t₀ = d.embed (realPt d.foot) ∧ (banks p x .right).part 0 t₀ = (d.walls .right).map d.embed ∧
      (banks p x .right).part t₀ t₁ = Curve.ofFun fun u => d.embed (realPt (d.foot + u * (-1 - d.foot))) := by
  obtain ⟨-, -, h1, -, -, h2, -, h3, h4, -⟩ := hd.glu
  have h5 : d.remainder.start = d.lap.finish := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h.2
  obtain ⟨e1, e2⟩ := bank_ends hs .right
  have hq0 := old_ne hg hd.rcd .right (lap_old hd.lap h5 h3.1)
  set B := d.lap.between (d.embed (realPt d.foot)) d.lap.finish with hB
  have h7 : B.finish = d.remainder.start := ((N60_4Fin.part_finish _ _ _).trans (N47_2Fin.first_run ⟨1, N47_2Fin.mem1, rfl⟩)).trans h5.symm
  have h6 : B.start = d.embed (realPt d.foot) := (N60_4Fin.part_start _ _ _).trans (N47_2Fin.first_run h3.1)
  have hj : ((d.walls .right).map d.embed).finish = (B.join d.remainder).start := by rw [h1, start_join h7, h6]
  obtain ⟨θ, hθ, e3, e4⟩ := N60_4Fin.join_split hj
  rw [← h2] at e3 e4
  have e5 : (banks p x .right).run θ = d.embed (realPt d.foot) := by rw [← N60_4Fin.part_finish _ 0 θ, e3, h1]
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ.1.lt_of_ne fun e0 => hq0 (by rw [← e5, ← e0]; exact e1), hθ.2.lt_of_ne fun e0 => by
    have h8 : d.embed (realPt d.foot) = pole := by rw [← e5, e0]; exact e2
    rw [h8, cone_pole] at h4; exact one_disc h4⟩
  obtain ⟨v, hv, e6, -⟩ := N60_4Fin.join_split h7
  obtain ⟨t, ht, e7⟩ := part_head (c := banks p x .right) (v := v) hv hθ.2
  refine ⟨θ, hθ', t, ht, e5, e3, ?_⟩
  rw [← e7, e4, e6]
  -- the piece of the lap
  have h8 : (linePiece (-1) d.foot).map d.embed = B.rev := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.2.1; exact h
  have h9 : B = (linePiece d.foot (-1)).map d.embed := by
    rw [← N6_5Fin.rev_rev B, ← h8, N77_3Fin.Sup.map_rev (hE.mono (line_sub _ _)), line_rev]
  have hc : Continuous (fun u : ℝ => realPt (d.foot + u * (-1 - d.foot))) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  rw [h9]
  exact N62_7Fin.map_ofFun hc.continuousOn (hE.comp hc.continuousOn fun u _ => real_cl _)

/-- **The order on a simple piece.** -/
theorem lap_order {B : Curve} (hB : B.Simple) {t₀ t₁ : ℝ} (h0 : 0 ≤ t₀) (h1 : t₀ ≤ t₁) (h2 : t₁ ≤ 1) {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hi : InjOn F (Icc 0 1))
    (e : B.part t₀ t₁ = Curve.ofFun F) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u < v) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (es : B.run s = F u) (et : B.run t = F v) : t₀ ≤ s ∧ s < t ∧ t ≤ t₁ := by
  have hG : ContinuousOn (fun a : ℝ => B.run (t₀ + (t₁ - t₀) * a)) (Icc 0 1) := ((N60_4Fin.run_cont B).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hG
  have hψ' : ∀ a ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).run (ψ a) = B.run (t₀ + (t₁ - t₀) * a) := fun a ha => by rw [← e]; exact hψ.run a ha
  have hsim : (Curve.ofFun F).Simple := hφ.simple hi
  have hst := hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne (hi ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ h.symm)⟩
  have key : ∀ w ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, B.run r = F w → ∃ a ∈ Icc (0 : ℝ) 1, r = t₀ + (t₁ - t₀) * a ∧ ψ a = φ w := fun w hw r hr h => by
    have h3 : B.run r ∈ (B.part t₀ t₁).trace := by rw [e, h, ← hφ.run w hw]; exact ⟨φ w, hφ.maps hw, rfl⟩
    rw [e] at h3
    obtain ⟨b, hb, h4⟩ := h3
    obtain ⟨a, ha, rfl⟩ : b ∈ ψ '' Icc 0 1 := hψ.surj hb
    rw [hψ' a ha] at h4
    have h5 : t₀ + (t₁ - t₀) * a ∈ Icc (0 : ℝ) 1 := ⟨by have := mul_nonneg (sub_nonneg.2 h1) ha.1; linarith, by have := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 h1); linarith⟩
    have h6 := hB h5 hr h4
    refine ⟨a, ha, h6.symm, hsim (hψ.maps ha) (hφ.maps hw) ?_⟩
    rw [hψ' a ha, h4, h, hφ.run w hw]
  obtain ⟨a, ha, a1, a2⟩ := key u hu s hs es
  obtain ⟨b, hb, b1, b2⟩ := key v hv t ht et
  have h3 : ψ a < ψ b := by rw [a2, b2]; exact hst hu hv huv
  have h4 : a < b := by by_contra h; exact absurd (hψ.mono hb ha (not_lt.1 h)) (not_le.2 h3)
  have h5 : 0 < t₁ - t₀ := by
    refine (sub_nonneg.2 h1).lt_of_ne fun h => ?_
    have : B.run s = B.run t := by rw [a1, b1, ← h, zero_mul, zero_mul]
    rw [es, et] at this; exact huv.ne (hi hu hv this)
  refine ⟨by rw [a1]; have := mul_nonneg h5.le ha.1; linarith, by rw [a1, b1]; have := mul_lt_mul_of_pos_left h4 h5; linarith,
    by rw [b1]; have := mul_le_mul_of_nonneg_left hb.2 h5.le; linarith⟩

end IGBlueprint.Lib.N72_7Fin.Fnr
