import IGBlueprint.Lib.N72_7FinCwaOrd
import IGBlueprint.Lib.N72_7FinCwaRep

/-!
# Node 72.7, `WallSide`

`left_seg`: just before the start of the lap the left bank is the image of a segment right of `0`. `right_ord`: the right bank passes the image of the segment one turn below
before the end of the lap. A contact of the left bank just before the start of the lap would give one of the right bank, and `contact_order` for the two banks is a contradiction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_3Fin.Lap (em dn cu)
open IGBlueprint.Lib.N57_2Fin (rim_of)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

theorem banks_chord (hs : shape p x (banks p x)) (s : Side) : (banks p x s).Simple ∧ halfChord (banks p x s) := by
  have h1 := hs.2.2.1.1.1 s
  obtain ⟨h2, h3⟩ := bank_ends hs s
  exact ⟨h1.1, h2, h3, fun y hy => hs.2.2.1.2.2.1 (Or.inr (rim_of hy))⟩

theorem emb_cont (hd : d.record p x) : ContinuousOn d.embed (closure half) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.1; exact h1.2

/-- **The left bank before the start of the lap.** -/
theorem left_seg (hg : Good p x.1) (hp : Fit p) (hd : Cur p S x d) (hc : p.c = crit p.K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h0 : (banks p x .left).part 0 t = (d.walls .left).map d.embed) :
    ∃ v ∈ Ioo (0 : ℝ) t, ∀ u ∈ Icc v t, ∃ y ∈ Icc 0 (1 + d.foot), (banks p x .left).run u = d.embed (realPt y) := by
  have hr : p.r = p.a₀ := by rw [← N72_3Fin.crit_iff hp]; exact hc
  obtain ⟨a1, -, a2, -, -, -, -, -, -, -, -, -, a5, -⟩ := hd.rcd.2.1
  obtain ⟨b, hb, b1, -⟩ := a5 hr
  have hE := emb_cont hd.rcd
  have hW : (d.walls .left).trace ⊆ closure half := fun y hy => hd.root.inside (Or.inr (Or.inl hy))
  have hF : ContinuousOn (fun u => d.embed ((d.walls .left).run u)) (Icc 0 1) :=
    hE.comp (N17_2Window.continuous_run _).continuousOn fun u hu => hW ⟨u, hu, rfl⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hF
  have hf := a1.1
  have hf' := a1.2
  have hseg : ∀ w ∈ Icc b 1, ∃ y ∈ Icc 0 (1 + d.foot), (d.walls .left).run w = realPt y := fun w hw => by
    have h1 : (d.walls .left).run w ∈ ((d.walls .left).part b 1).trace := by
      rw [N15_1.trace_part _ hb.1.le hb.2.le le_rfl]; exact ⟨w, hw, rfl⟩
    rw [b1, N62_7Fin.Slit.line_trace, uIcc_of_ge (by linarith)] at h1
    obtain ⟨y, hy, e⟩ := h1
    exact ⟨y, hy, e.symm⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrun : ∀ w ∈ Icc (0 : ℝ) 1, (banks p x .left).run (t * κ w) = d.embed ((d.walls .left).run w) := fun w hw => by
    rw [← hκ.run w hw, ← N17_1Fin.part_run _ ⟨ht.1.le, ht.2.le⟩ (hκ.maps hw), h0]; rfl
  have hκb := hκ.maps hbI
  have hlt : κ b < 1 := hκb.2.lt_of_ne fun e => by
    have e1 := hrun b hbI
    rw [e, ← hκ.one, hrun 1 h1I] at e1
    have e2 : (d.walls .left).run 1 = realPt 0 := a2
    have e3 : (d.walls .left).run b = realPt (1 + d.foot) := by
      rw [← N60_4Fin.part_start _ b 1, b1]
      exact (N59_1Fin.line_simple (by linarith : (1 + d.foot) ≠ 0)).2
    rw [e2, e3] at e1
    have := N72_3Fin.real_inj ((emb_em hg hd.rcd).1 (real_cl _) (real_cl _) e1)
    linarith
  refine ⟨max (t * κ b) (t / 2), ⟨lt_max_of_lt_right (by linarith [ht.1]), max_lt (by nlinarith [ht.1]) (by linarith [ht.1])⟩, fun u hu => ?_⟩
  have hu1 := (le_max_left _ _).trans hu.1
  have hm : u / t ∈ Icc (κ b) (κ 1) := by
    rw [hκ.one]; exact ⟨by rw [le_div_iff₀ ht.1]; linarith, (div_le_one ht.1).2 hu.2⟩
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc hb.2.le (hκ.cont.mono (Icc_subset_Icc hb.1.le le_rfl)) hm
  obtain ⟨y, hy, e1⟩ := hseg w hw
  refine ⟨y, hy, ?_⟩
  rw [← e1, ← hrun w ⟨hb.1.le.trans hw.1, hw.2⟩, e, mul_div_cancel₀ _ ht.1.ne']

/-- **The right bank before the end of the lap.** -/
theorem right_ord (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : p.c = crit p.K) {y : ℝ} (hy : y ∈ Ioc (-1 : ℝ) d.foot) :
    ∃ s s' : ℝ, 0 < s ∧ s < s' ∧ s' < 1 ∧ (banks p x .right).run s = d.embed (realPt y) ∧ (banks p x .right).run s' = d.embed (realPt (-1)) := by
  obtain ⟨a1, -, -, -, -, -, -, -, -, a4, -⟩ := hd.rcd.2.1
  obtain ⟨-, -, g1, -, -, g2, -, g3, -⟩ := hd.glu
  have hE := emb_cont hd.rcd
  have hrem : d.remainder.start = d.lap.finish := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  have hbt : d.lap.between (d.embed (realPt d.foot)) d.lap.finish = (linePiece d.foot (-1)).map d.embed := by
    have e1 := congrArg Curve.rev a4
    rw [N6_5Fin.rev_rev] at e1
    rw [← e1, N77_3Fin.Sup.map_rev (hE.mono (line_sub _ _)), line_rev]
  have h6 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).start = d.embed (realPt d.foot) :=
    (N60_4Fin.part_start _ _ _).trans (N47_2Fin.first_run g3.1)
  have h7 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).finish = d.lap.finish :=
    (N60_4Fin.part_finish _ _ _).trans (N47_2Fin.first_run ⟨1, N47_2Fin.mem1, rfl⟩)
  have hmem : d.embed (realPt y) ∈ (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).trace := by
    rw [hbt, map_tr (hE.mono (line_sub _ _)), N62_7Fin.Slit.line_trace, uIcc_of_ge (hy.1.le.trans hy.2)]
    exact ⟨_, ⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩, rfl⟩
  set B := d.lap.between (d.embed (realPt d.foot)) d.lap.finish with hB
  have hj : ((d.walls .right).map d.embed).finish = (B.join d.remainder).start := by rw [g1, start_join (h7.trans hrem.symm), h6]
  obtain ⟨θ, hθ, -, e2⟩ := N60_4Fin.join_split hj
  obtain ⟨θ', hθ', e3, -⟩ := N60_4Fin.join_split (h7.trans hrem.symm)
  rw [← g2] at e2
  -- the two points in the second part
  have h8 : ∃ w ∈ Icc (0 : ℝ) θ', (B.join d.remainder).run w = d.embed (realPt y) := by
    rw [← e3, N15_1.trace_part _ le_rfl hθ'.1 hθ'.2] at hmem; exact hmem
  obtain ⟨w, hw, e4⟩ := h8
  have e5 : (B.join d.remainder).run θ' = d.embed (realPt (-1)) := by
    rw [← N60_4Fin.part_finish _ 0 θ', e3, h7, (lap_start hd.rcd).2]
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun s => (banks p x .right).run (θ + (1 - θ) * s))
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  have hφr : ∀ u ∈ Icc (0 : ℝ) 1, ((banks p x .right).part θ 1).run (φ u) = (banks p x .right).run (θ + (1 - θ) * u) := hφ.run
  rw [e2] at hφr
  have hsur : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, φ v = u := fun u hu =>
    intermediate_value_Icc zero_le_one hφ.cont (by rw [hφ.zero, hφ.one]; exact hu)
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hθ'.2⟩
  obtain ⟨v, hv, k1⟩ := hsur w hwI
  obtain ⟨v', hv', k2⟩ := hsur θ' hθ'
  have hne : d.embed (realPt y) ≠ d.embed (realPt (-1)) := fun e => by
    have := N72_3Fin.real_inj ((emb_em hg hd.rcd).1 (real_cl _) (real_cl _) e)
    linarith [hy.1]
  have r1 : (banks p x .right).run (θ + (1 - θ) * v) = d.embed (realPt y) := by rw [← hφr v hv, k1, e4]
  have r2 : (banks p x .right).run (θ + (1 - θ) * v') = d.embed (realPt (-1)) := by rw [← hφr v' hv', k2, e5]
  have hvv : v ≤ v' := by
    by_contra hn
    have h9 := hφ.mono hv' hv (not_le.1 hn).le
    rw [k1, k2] at h9
    exact hne (by rw [← e4, ← e5, le_antisymm h9 hw.2])
  obtain ⟨n1, n2⟩ := bank_ends hs .right
  have h0θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have h10 : θ + (1 - θ) * v ≠ 0 := fun e => by
    rw [e] at r1
    exact N72_3Fin.Lap.dn_ne _ (((emb_em hg hd.rcd).2 y).symm.trans (r1.symm.trans n1))
  have h11 : θ + (1 - θ) * v' ≠ 1 := fun e => by
    rw [e] at r2
    have h12 : coneProjection d.lap.finish = pt 1 := by rw [(lap_start hd.rcd).2, ← r2, ← cone_pole]; exact congrArg _ n2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c2⟩ := hd.lap
    exact (c2 hc).2 h12
  refine ⟨θ + (1 - θ) * v, θ + (1 - θ) * v', lt_of_le_of_ne (add_nonneg hθ.1 (mul_nonneg h0θ hv.1)) (Ne.symm h10), lt_of_le_of_ne ?_ fun e => hne ?_,
    lt_of_le_of_ne ?_ h11, r1, r2⟩
  · linarith [mul_le_mul_of_nonneg_left hvv h0θ]
  · rw [← r1, ← r2, e]
  · nlinarith [mul_le_mul_of_nonneg_left hv'.2 h0θ]

/-- **The wall is free, if the collision is on the right side.** -/
theorem wallSide : WallSide := by
  intro p x hp hc hg hT hs S d hd t ht et
  have hpi := Real.pi_pos
  obtain ⟨hinj, hem⟩ := emb_em hg hd.rcd
  obtain ⟨l1, l2⟩ := lap_start hd.rcd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c2⟩ := hd.lap
  have hf : coneProjection (d.embed (realPt 0)) ∈ frontier disc := by
    have := (c2 hc).1
    obtain ⟨k1, k2⟩ := N72_5Fin.emb_zero hg hd.rcd
    rwa [l2, k2, ← k1] at this
  -- the start is a real point
  set g : ℝ → ℂ := fun y => em x.1.W (T p x.1) y with hgd
  set c : ℝ := (g 0).re with hcd
  have hg0 : g 0 = (c : ℂ) := Complex.ext (by simp [hcd]) (by rw [Complex.ofReal_im]; exact em_im hg hd.rcd hf)
  have hcm : c ∈ Ioo 0 (2 * π) := by
    have := em_tip hg
    show (em x.1.W (T p x.1) ((0 : ℝ) : ℂ)).re ∈ _
    rw [this]; exact hT
  have hstart : d.lap.start = realPt (-c⁻¹) := by
    rw [l1, hem 0, ← dn_real hcm.1.ne']; exact congrArg dn hg0
  refine ⟨⟨_, hstart⟩, ?_⟩
  -- the time of the start
  obtain ⟨t', ht', e1, e2⟩ := start_time hg hp hs hd
  obtain ⟨hLs, hLh⟩ := banks_chord hs .left
  obtain ⟨hRs, hRh⟩ := banks_chord hs .right
  have htt : t' = t := hLs ⟨ht'.1.le, ht'.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (e1.trans et.symm)
  subst htt
  obtain ⟨v, hv, hseg⟩ := left_seg hg hp hd hc ht e2
  -- near `t` the lifted point is near `c`
  have hne : (banks p x .left).run t' ≠ pt 0 := by rw [et, l1, hem]; exact N72_3Fin.Lap.dn_ne _
  have hcu : cu ((banks p x .left).run t') = (c : ℂ) := by rw [et, l1, hem 0, N72_3Fin.Lap.cu_dn]; exact hg0
  have hcont : ContinuousAt (fun u => (cu ((banks p x .left).run u)).re) t' :=
    Complex.continuous_re.continuousAt.comp ((N72_3Fin.Lap.cu_cont hne).comp (f := fun u => (banks p x .left).run u) (N17_2Window.continuous_run _).continuousAt)
  have hnear : ∀ᶠ u in 𝓝 t', (cu ((banks p x .left).run u)).re ∈ Ioo 0 (2 * π) :=
    hcont.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hcu, Complex.ofReal_re]; exact hcm))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨max v (t' - δ / 2), ⟨lt_max_of_lt_left hv.1, max_lt hv.2 (by linarith)⟩, ?_⟩
  rintro u ⟨hu1, hu2⟩ ⟨a, ea⟩
  have hvu := (le_max_left _ _).trans hu1
  have hu0 : 0 < u := hv.1.trans_le hvu
  have hcm' := hball (y := u) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right v (t' - δ / 2)).trans hu1])
  obtain ⟨y, hy, ey⟩ := hseg u ⟨hvu, hu2.le⟩
  have ha0 : a ≠ 0 := fun e => by
    rw [e] at ea
    exact hu0.ne (hLs ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, (hu2.trans ht.2).le⟩ ((bank_ends hs .left).1.trans (by rw [← ea]; rfl)))
  set c' : ℝ := -a⁻¹ with hc'
  have hgy : g y = (c' : ℂ) := by rw [← cu_real ha0, ea, ey, hem, N72_3Fin.Lap.cu_dn]
  have hcm2 : c' ∈ Ioo 0 (2 * π) := by rwa [← ea, cu_real ha0, Complex.ofReal_re] at hcm'
  have hy0 : y ≠ 0 := fun e => hu2.ne (hLs ⟨hu0.le, (hu2.trans ht.2).le⟩ ⟨ht.1.le, ht.2.le⟩ (by rw [ey, et, l1, e]))
  have hy1 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  -- the left bank
  have o1 := (contact_order hLs hLh hu0 hu2 ht.2 (a := -c'⁻¹) (b := -c⁻¹) (by rw [ey, hem, ← dn_real hcm2.1.ne']; exact congrArg dn hgy)
    (et.trans hstart)).2 (neg_neg_of_pos (inv_pos.2 hcm2.1)) (neg_neg_of_pos (inv_pos.2 hcm.1))
  have o2 : c < c' := (inv_lt_inv₀ hcm2.1 hcm.1).1 (by linarith)
  -- the right bank
  obtain ⟨s, s', hs0, hss, hs1, r1, r2⟩ := right_ord hg hs hd hc (y := y - 1) ⟨by linarith, by linarith [hy.2]⟩
  have low : ∀ {b z : ℝ}, g z = (b : ℂ) → g (z - 1) = ((b - 2 * π : ℝ) : ℂ) := fun {b z} e => by
    show em x.1.W (T p x.1) ((z - 1 : ℝ) : ℂ) = _
    rw [em_down hg]; show g z - _ = _; rw [e]; push_cast; ring
  have n1 : c' - 2 * π < 0 := by linarith [hcm2.2]
  have n2 : c - 2 * π < 0 := by linarith [hcm.2]
  have o3 := (contact_order hRs hRh hs0 hss hs1 (a := -(c' - 2 * π)⁻¹) (b := -(c - 2 * π)⁻¹)
    (by rw [r1, hem, ← dn_real n1.ne]; exact congrArg dn (low hgy))
    (by rw [r2, show (-1 : ℝ) = 0 - 1 by ring, hem, ← dn_real n2.ne]; exact congrArg dn (low hg0))).1
    (neg_pos.2 (inv_lt_zero.2 n1)) (neg_pos.2 (inv_lt_zero.2 n2))
  have o4 : c' - 2 * π < c - 2 * π := (inv_lt_inv_of_neg n2 n1).1 (by linarith)
  linarith

end IGBlueprint.Lib.N72_7Fin
