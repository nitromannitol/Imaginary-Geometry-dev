import IGBlueprint.Lib.CurveMapCongr
import IGBlueprint.Lib.N72_7FinCcbCrv
import IGBlueprint.Lib.N72_7FinCcbTop
import IGBlueprint.Lib.N72_7FinCcbMon
import IGBlueprint.Lib.N72_7FinCwaTip
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 72.7, `CcpBank`

`core`: at a late time the left side of the chord, near its start, goes by the lifted map to the left wall, with an increasing time. `ccpBank`: the part `CcpBank` of `CapStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_3Fin (T Good old Fit)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop dn cu cu_dn dn_cont wal time_cont)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri pt_value')
open IGBlueprint.Lib.RadSew (shiftW)

variable {p : ConeProfile} {r : Radial} {v : ℝ≥0} {c y τ ρ : ℝ}

/-- The wall in both coordinates. -/
theorem wal_run {W : BankPair} (h : Good p r) (hW : W.encloses (old p r)) (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (W s).run u = dn (wal W s u) ∧ ∃ t ∈ Icc (0 : ℝ) 1, wal W s u = gm p r t := by
  have h1 := N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hW.1) (N57_2Fin.rim_of (N47_2Fin.run_mem (W s) hu))
  rw [N72_3Fin.Lap.old_trace h] at h1
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
  have e' : wal W s u = gm p r t := by unfold wal; rw [← e, cu_dn]
  exact ⟨by rw [e', e], t, ht, e'⟩

/-- **The left side of the chord goes along the wall.** -/
theorem core {W : BankPair} (hW : W.encloses (old p r)) {L R Y : Curve} (tri : Tri L R Y) (h : Late p r v c y τ (Y.map exchange).finiteTrace)
    (h0 : 0 < ρ) (h1 : ρ < 1) (hcl : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)) :
    ∃ c₀ ∈ Ioo (0 : ℝ) 1, (L.part 0 c₀).trace ⊆ kc ρ τ '' (pt '' Metric.ball 0 1 ∩ closure half) ∧ ∃ m ∈ Ioo (0 : ℝ) 1,
      ∀ (Q : Curve), Q.trace ⊆ hd2 → Q.map (kc ρ τ) = L.part 0 c₀ →
        Q.map (fun z => dn (radialCoverInv r.W v ((y : ℂ) + ρ * hdc z))) = (W .left).part 0 m := by
  obtain ⟨γ, hγ, hγ0, -, eL, hsub, him, hoff, hlim, hpos⟩ := tri_top tri
  set K := (Y.map exchange).finiteTrace with hK
  set A := wal W .left with hA
  have hw : Lw A c := lw_of h.good hW h.c_pos h.last
  obtain ⟨δ, hδ, g1, g2, g3, g4, g5, g6, g7⟩ := h.near
  set G := gt r v y τ with hG
  have hG0 : G 0 = c := h.gt_zero
  have hN : Near γ K G A c δ := ⟨hw, hγ, hγ0, hsub, him, hoff, fun x _ hx => hlim x hx, hpos, hδ, g1, hG0, g2,
    fun w hwb hw0 hwK => by obtain ⟨t, ht, e⟩ := g3 w hwb hw0 hwK; rw [e]; exact path_up h.good hW h.c_pos h.last ht,
    fun w hwb hwK hwo hr => by
      have hw0 : 0 ≤ w.im := hwo.elim le_of_lt fun h => h.1.ge
      obtain ⟨t, ht, e⟩ := hw.mem_wall (g7 w hwb hw0) hr
      obtain ⟨-, t', ht', e'⟩ := wal_run h.good hW .left ht
      exact hwK (g4 w hwb hwo t' ht' (e.trans e'))⟩
  obtain ⟨δ', hδ', hle, hwall⟩ := hN.on_wall
  obtain ⟨δ₂, hδ₂, honto⟩ := kc_onto h0 h1 hcl
  -- the curve in the plane
  set a : ℝ → ℂ := fun u => value (L.run u) with ha
  have hLr : ∀ u ∈ Ico (0 : ℝ) 1, L.run u ≠ pole := fun u hu e => hu.2.ne (tri.sL ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans tri.hL.2.1.symm))
  have hpa : ∀ u ∈ Ico (0 : ℝ) 1, pt (a u) = L.run u := fun u hu => pt_value' (hLr u hu)
  have hac : ContinuousOn a (Ico 0 1) := fun u hu =>
    (ContinuousAt.comp (g := value) (N59_2Fin.continuousAt_value' (hLr u hu)) (N17_2Window.continuous_run L).continuousAt).continuousWithinAt
  have ha0 : a 0 = 0 := by show value (L.run 0) = 0; rw [show L.run 0 = pt 0 from tri.hL.1]; rfl
  have har : ∀ u ∈ Ico (0 : ℝ) 1, a u ∈ range γ := fun u hu => by
    rw [← eL]; show pt (a u) ∈ L.trace; rw [hpa u hu]; exact ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
  have hai : InjOn a (Ico 0 1) := fun u hu u' hu' e => tri.sL ⟨hu.1, hu.2.le⟩ ⟨hu'.1, hu'.2.le⟩ (by rw [← hpa u hu, ← hpa u' hu', e])
  -- the short piece
  obtain ⟨d, hd, hd1, hsm⟩ : ∃ d > 0, d < 1 ∧ ∀ u ∈ Icc 0 d, ‖a u‖ < min δ' δ₂ := by
    have h2 := (hac 0 ⟨le_rfl, one_pos⟩).eventually_mem (Metric.ball_mem_nhds (a 0) (lt_min hδ' hδ₂))
    obtain ⟨s, hs, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    refine ⟨min (s / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun u hu => ?_⟩
    have h4 := h3 ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2.trans (min_le_left _ _)],
      hu.1, by linarith [hu.2.trans (min_le_right _ _)]⟩
    have h5 : a u ∈ Metric.ball (a 0) (min δ' δ₂) := h4
    rwa [ha0, mem_ball_zero_iff] at h5
  have hId : Icc 0 d ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hd1⟩
  have hai0 : ∀ u ∈ Icc 0 d, 0 ≤ (a u).im := fun u hu => him _ (hsub (har u (hId hu)))
  have hball : ∀ u ∈ Icc 0 d, a u ∈ Metric.ball (0 : ℂ) δ := fun u hu => mem_ball_zero_iff.2 ((hsm u hu).trans_le ((min_le_left _ _).trans hle))
  have hφ : ∀ u : ℝ, ∃ t ∈ Icc (0 : ℝ) 1, u ∈ Icc 0 d → G (a u) = A t := fun u => by
    by_cases hu : u ∈ Icc 0 d
    · obtain ⟨t, ht, e⟩ := hw.mem_wall (g7 _ (hball u hu) (hai0 u hu)) (hwall _ (har u (hId hu)) ((hsm u hu).trans_le (min_le_left _ _)))
      exact ⟨t, ht, fun _ => e⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => absurd h hu⟩
  choose φ hφI hφe using hφ
  have hrun : ∀ u ∈ Icc 0 d, (W .left).run (φ u) = dn (G (a u)) := fun u hu => by rw [(wal_run h.good hW .left (hφI u)).1, hφe u hu]
  have hGa : ContinuousOn (fun u => dn (G (a u))) (Icc 0 d) := dn_cont.comp_continuousOn (g1.comp (hac.mono hId) fun u hu => ⟨hball u hu, hai0 u hu⟩)
  have hφc : ContinuousOn φ (Icc 0 d) := time_cont (hW.1.1 .left).1 hGa (fun u _ => hφI u) hrun
  have hm0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hφ0 : φ 0 = 0 := hw.inj (hφI 0) ⟨le_rfl, zero_le_one⟩ (by rw [← hφe 0 hm0, ha0, hG0, hw.zero])
  have hreal : ∀ u ∈ Icc 0 d, (a u).im = 0 → a u = (((a u).re : ℝ) : ℂ) := fun u _ e => Complex.ext rfl (by simp [e])
  have hre : ∀ u ∈ Icc 0 d, (a u).im = 0 → (a u).re < 0 → (a u).re ∈ Ioo (-δ) 0 := fun u hu e hn => ⟨by
    have := mem_ball_zero_iff.1 (hball u hu)
    rw [hreal u hu e, Complex.norm_real, Real.norm_eq_abs] at this; exact (abs_lt.1 this).1, hn⟩
  have hzero : ∀ u ∈ Icc 0 d, (a u).im = 0 → (a u).re < 0 → G (a u) ≠ c := fun u hu e hn e1 => by
    obtain ⟨b, hb, e2⟩ := g2 _ (hre u hu e hn)
    rw [← hreal u hu e, e1] at e2
    exact hb.2.ne (Complex.ofReal_injective e2).symm
  have hzz : ∀ u ∈ Icc 0 d, (a u).im = 0 → (a u).re = 0 → a u = 0 := fun u hu e e1 => by rw [hreal u hu e, e1, Complex.ofReal_zero]
  have hmono : StrictMonoOn φ (Icc 0 d) := by
    refine mono_time (G := G) hd (hac.mono hId) (hai.mono hId) hai0 hφc hφ0 (fun u _ => (hφI u).1) (fun u hu u' hu' e => by rw [hφe u hu, hφe u' hu', e])
      (fun u hu hu0 u' hu' e => g5 _ (hball u hu) hu0 _ (hball u' hu') (hai0 u' hu') e) (fun u hu u' hu' e1 e2 n1 n2 e => ?_) fun u₁ hu₁ u₂ hu₂ hlt hn => ?_
    · rcases n1.lt_or_eq with n1 | n1 <;> rcases n2.lt_or_eq with n2 | n2
      · rw [hreal u hu e1, hreal u' hu' e2] at e ⊢
        rw [g6 _ (hre u hu e1 n1) _ (hre u' hu' e2 n2) e]
      · rw [hzz u' hu' e2 n2, hG0] at e; exact absurd e (hzero u hu e1 n1)
      · rw [hzz u hu e1 n1, hG0] at e; exact absurd e.symm (hzero u' hu' e2 n2)
      · rw [hzz u hu e1 n1, hzz u' hu' e2 n2]
    · have hs : Icc u₁ u₂ ⊆ Icc 0 d := Icc_subset_Icc hu₁.1 hu₂.2
      have h2 := hpos (a '' Icc u₁ u₂) (by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨har u (hId (hs hu)), _, (hn u hu).2, (hreal u (hs hu) (hn u hu).1).symm⟩) (isPreconnected_Icc.image _ (hac.mono (hs.trans hId)))
      exact hlt.ne (hai (hId hu₁) (hId hu₂) (h2 ⟨u₁, ⟨le_rfl, hlt.le⟩, rfl⟩ ⟨u₂, ⟨hlt.le, le_rfl⟩, rfl⟩))
  -- the result
  set c₀ := d / 2 with hc₀
  have hc0 : c₀ ∈ Icc 0 d := ⟨by positivity, by linarith⟩
  have hc01 : c₀ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hcI : c₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc01
  have hm1 : 0 < φ c₀ := by have := hmono hm0 hc0 hc01.1; rwa [hφ0] at this
  have hm2 : φ c₀ < 1 := (hmono hc0 ⟨hd.le, le_rfl⟩ (by linarith)).trans_le (hφI d).2
  have htr : ∀ q ∈ (L.part 0 c₀).trace, ∃ u ∈ Icc 0 d, q = pt (a u) := fun q hq => by
    rw [N49_3Fin.trace_part L hcI] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    have hu' : u ∈ Icc 0 d := ⟨hu.1, hu.2.trans hc0.2⟩
    exact ⟨u, hu', (hpa u (hId hu')).symm⟩
  refine ⟨c₀, hc01, fun q hq => ?_, φ c₀, ⟨hm1, hm2⟩, fun Q hQ e => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := htr q hq
    obtain ⟨z, hz, hz0, e⟩ := honto (a u) ((hsm u hu).trans_le (min_le_right _ _)) (hai0 u hu)
    exact ⟨pt z, ⟨⟨z, hz, rfl⟩, N4_1.pt_mem_closure_half hz0⟩, e⟩
  · set Ψ : SphereMap := fun q => dn (G (value q)) with hΨ
    have k1 : ContinuousOn (kc ρ τ) Q.trace := (kc_cont h0 h1 hcl).mono hQ
    have k2 : kc ρ τ '' Q.trace = (L.part 0 c₀).trace := by rw [← e, N53_2Fin.trace_map_on k1]
    have hQc : IsCompact Q.trace := (N9_8.isClosed_trace Q).isCompact
    have k3 : ContinuousOn Ψ (kc ρ τ '' Q.trace) := by
      rw [k2]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := htr q hq
      refine dn_cont.continuousAt.comp_continuousWithinAt ?_
      refine ContinuousWithinAt.comp (g := G) (t := Metric.ball 0 δ ∩ {z | 0 ≤ z.im}) (g1 (a u) ⟨hball u hu, hai0 u hu⟩)
        (N59_2Fin.continuousAt_value (z := a u)).continuousWithinAt fun q hq => ?_
      obtain ⟨u', hu', rfl⟩ := htr q hq
      exact ⟨hball u' hu', hai0 u' hu'⟩
    have k4 : EqOn (fun z => dn (radialCoverInv r.W v ((y : ℂ) + ρ * hdc z))) (Ψ ∘ kc ρ τ) Q.trace := fun q hq => by
      obtain ⟨z, rfl, hz, hz1⟩ := hd2_mem (hQ hq)
      obtain ⟨w, -, e1, e2, -⟩ := kc_lam y h0 h1 hcl (hdc_disk hz hz1)
      show dn _ = dn (G (value (kc ρ τ (pt z))))
      rw [e1, ← e2]; rfl
    rw [CurveMapCongr.map_congr k4, ← N17_2Chart.map_map hQc (hQc.image_of_continuousOn k1) subset_rfl k1 (mapsTo_image _ _) k3, e]
    have k5 := N47_2Fin.part_of (d := W .left) (G := fun u => dn (G (a u))) (σ := φ) (a := 0) (b := c₀) hc0.1 (hφc.mono (Icc_subset_Icc_right hc0.2))
      (hmono.monotoneOn.mono (Icc_subset_Icc_right hc0.2)) fun u hu => hrun u ⟨hu.1, hu.2.trans hc0.2⟩
    rw [hφ0] at k5
    rw [k5]
    refine N1_2.ofFun_congr fun s hs => ?_
    show dn (G (value ((L.part 0 c₀).run s))) = dn (G (value (L.run (0 + (c₀ - 0) * s))))
    rw [N48_3Fin.part_run L hcI hs, sub_zero, zero_add]

/-- **A beginning of a tail.** -/
theorem tail_part (B : Curve) {t m : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (0 : ℝ) 1) : ∃ r ∈ Ioo t 1, (B.part t 1).part 0 m = B.part t r := by
  have hF : ContinuousOn (fun s : ℝ => B.run (t + (1 - t) * s)) (Icc 0 1) := ((N17_2Window.continuous_run B).comp (by fun_prop)).continuousOn
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hF
  obtain ⟨s, hs, rfl⟩ := hκ.surj ⟨hm.1.le, hm.2.le⟩
  have hs0 : 0 < s := hs.1.lt_of_ne fun h => by have := hm.1; rw [← h, hκ.zero] at this; exact lt_irrefl _ this
  have hs1 : s < 1 := hs.2.lt_of_ne fun h => by have := hm.2; rw [h, hκ.one] at this; exact lt_irrefl _ this
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  refine ⟨t + (1 - t) * s, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  have h1 := N47_2Fin.part_of (d := B.part t 1) (σ := κ) hs.1 (hκ.cont.mono (Icc_subset_Icc_right hs.2)) (hκ.mono.mono (Icc_subset_Icc_right hs.2))
    fun u hu => hκ.run u ⟨hu.1, hu.2.trans hs.2⟩
  rw [hκ.zero] at h1
  rw [h1]
  refine N1_2.ofFun_congr fun u _ => ?_
  show B.run _ = B.run _
  congr 1; ring

end IGBlueprint.Lib.N72_7Fin.Ccb

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good old Fit)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop dn cu cu_dn)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **The left side of the chord is the left bank.** -/
theorem ccpBank : CcpBank := by
  intro p hp hc S _
  filter_upwards [N72_3Fin.pairStep p hp _ ((tipSide p hp hc).and (N72_5Fin.ae_usd hp 0))] with x ⟨h1, h2⟩ hf hG hs d hd t ht t₀ hte ht0 _
  -- the angle of the start of the lap
  have e0 : dn (N72_3Fin.Lap.em x.1.W (T p x.1) ((0 : ℝ) : ℂ)) = realPt t₀ := by rw [← ht0, (lap_start hd.rcd).1, (emb_em hG hd.rcd).2]
  have ht₀ : t₀ ≠ 0 := fun h => N72_3Fin.Lap.dn_ne _ (e0.trans (by rw [h]; exact congrArg pt Complex.ofReal_zero))
  have ec : radialCoverTip x.1.W (T p x.1) = ((-t₀⁻¹ : ℝ) : ℂ) := by rw [← em_tip hG, ← cu_dn (N72_3Fin.Lap.em _ _ _), e0, cu_real ht₀]
  set c := -t₀⁻¹ with hcd
  have hc0 : 0 < c := by
    have h4 : (radialCoverTip x.1.W (T p x.1)).re ∈ Ioo 0 (2 * π) := h1 hf
    rw [ec, Complex.ofReal_re] at h4; exact h4.1
  have e1 : gm p x.1 1 = c := by rw [Ccb.gm_eq, mul_one, Real.toNNReal_coe, ec]
  obtain ⟨hW, -⟩ := N72_5Fin.rec_old hG hd.rcd
  -- the late times
  obtain ⟨w₀, hw₀, hsh⟩ := Abt.sheet_near hG
  have hT : (0 : ℝ) < T p x.1 := hG.sound.pos
  obtain ⟨q, Lp⟩ := gm_loop hG
  have hne : gm p x.1 1 ≠ (c : ℂ) - 2 * π := fun h => by
    rw [e1] at h
    exact N72_3Fin.Lap.two_pi_ne (by linear_combination h)
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 (Lp.cont.continuousAt.eventually_ne hne)
  set w₁ : ℝ≥0 := T p x.1 * (1 - min ε 1 / 2).toNNReal with hw₁
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  have hnn : (0 : ℝ) ≤ 1 - min ε 1 / 2 := by linarith [min_le_right ε 1]
  have hw1 : (w₁ : ℝ) = T p x.1 * (1 - min ε 1 / 2) := by rw [hw₁, NNReal.coe_mul, Real.coe_toNNReal _ hnn]
  have hw1T : w₁ < T p x.1 := by rw [← NNReal.coe_lt_coe, hw1]; nlinarith
  refine ⟨max w₀ w₁, max_lt hw₀ hw1T, fun v hv => ⟨1, one_pos, fun ρ hρ hA _ h w τ g _ hcl hwh L R' tri => ?_⟩⟩
  obtain ⟨θ, k1, k2, k3⟩ := hsh v ((le_max_left _ _).trans_lt hv.1) hv.2
  have hv1 : w₁ < v := (le_max_right _ _).trans_lt hv.1
  have hAs := N28_1Fin.allGen_shift hG.sound.gen v
  obtain ⟨m1, m2, m3⟩ := Ccb.whole_tr (y := corA p x v) (tsub_pos_of_lt hv.2) hAs tri hwh.2
  set y := corA p x v with hy
  have hy' : y = x.1.V (lst p) v := rfl
  have hθ : θ = y := by
    have e2 : cis θ = cis y := by rw [← m1, ← N23_1.radialCoverTip_exp hAs.cont (hAs.gen0 _), k1, N23_1Fin.cis_eq_exp]
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq (z := (θ : ℂ)) (w := (y : ℂ)) (by rw [← N23_1Fin.cis_eq_exp, ← N23_1Fin.cis_eq_exp]; exact e2)
    have e3 : θ = y + 2 * π * n := by exact_mod_cast hn
    have a1 : y ≤ θ := k2 (N72_3Fin.i1 p)
    have a2 : x.1.W v < y := by have := hA.low; linarith [hA.pos]
    have hpi := Real.pi_pos
    have b1 : (n : ℝ) < 1 := by by_contra! hh; nlinarith
    have b2 : (-1 : ℝ) < n := by by_contra! hh; nlinarith
    have b1' : n < 1 := by exact_mod_cast b1
    have b2' : -1 < n := by exact_mod_cast b2
    have : n = 0 := by omega
    rw [e3, this]; simp
  have hL : Ccb.Late p x.1 v c y τ ((crd p.K w g).map exchange).finiteTrace :=
    ⟨hG, hv.2, N72_5Fin.untouched_lt h2 hv.2, hc0, e1, hy', hθ ▸ k3, by rw [k1, hθ], fun s hs' => h5 (by
      have : 1 - min ε 1 / 2 < s := lt_of_lt_of_le (by rw [lt_div_iff₀ hT]; have := NNReal.coe_lt_coe.2 hv1; rw [hw1] at this; linarith) hs'.1
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs'.2])]; linarith [min_le_left ε 1]), fun u hu _ => m2 u hu, m3⟩
  obtain ⟨c₀, hc₀, n1, m, hm, n2⟩ := Ccb.core hW tri hL hρ.1 hρ.2 hcl.1
  refine ⟨c₀, hc₀, n1, fun R σ _ hR hRm => ?_⟩
  have hB : (banks p x .left).part t 1 = d.old .left := by
    obtain ⟨-, -, g1, g2, g3, g4, g5, g6, -⟩ := hd.glu
    have hb := (hs.2.2.1.1.1 .left).1
    obtain ⟨θ', hθ', j1, j2⟩ := N60_4Fin.join_split g3
    rw [← g5] at j1 j2
    have e : t = θ' := hb ⟨ht.1.le, ht.2.le⟩ hθ' (by rw [hte, ← N60_4Fin.part_finish _ 0 θ', j1, g2])
    rw [e, j2]
  obtain ⟨r, hr, e⟩ := Ccb.tail_part (banks p x .left) ht hm
  exact ⟨r, hr, by rw [← e, hB]; exact n2 _ hR hRm⟩

example : CcpBank := ccpBank

end IGBlueprint.Lib.N72_7Fin
