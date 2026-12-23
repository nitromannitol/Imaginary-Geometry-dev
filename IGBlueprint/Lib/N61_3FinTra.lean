import IGBlueprint.Lib.N61_3FinEvt
import IGBlueprint.Lib.N61_2Fin

/-!
# Node 61.3: the comparison at the cut

`fib_cmp`: under the disk kernel at the word of the cut, the bare path of the comparison field continues the path, if the path stays in the cap.
`cut_cmp`: the same almost surely under the field, for all choices at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N36_2Fin.Rad (cw circ_eq)
open IGBlueprint.Lib.N61_2Fin (Pst)
open IGBlueprint.Lib.N49_1Fin (nfm meas_nfm dtf_hF)
open IGBlueprint.Lib.N49_2Fin (rK)
open IGBlueprint.Lib.N35_2Fin (exists_cls)

variable {K : ℝ} {w : Word} {u : ℂ} {a : CircleWord} {t : ℝ≥0} {Y : Pst → ℝ} {c : Chc} {p : Pst}

/-- The turn of the disc field at the cut. -/
def tY (t : ℝ≥0) (Y : Pst → ℝ) (p : Pst) : ℝ := 2 * π - (p.1 t + Y p)

/-- The bare path of the comparison field, as a function of the past and the rest. -/
def RT (K : ℝ) (a : CircleWord) (t : ℝ≥0) (Y : Pst → ℝ) (c : Chc) (x : Pst × DiskPair) : Radial :=
  IGBlueprint.jointDisk K 0 ((rK K, cw (vY (Y x.1)).arg K), nfm K (x.2.2 - corr K a t Y c x.1, tY t Y x.1))

theorem meas_tY (hY : Measurable Y) : Measurable (tY t Y) := measurable_const.sub ((meas_drv t).add hY)

theorem meas_RT (hK0 : 0 < K) (hY : Measurable Y) (hn : a.data ≠ []) (c : Chc) : Measurable (RT K a t Y c) := by
  have h1 : Measurable fun x : Pst × DiskPair => corr K a t Y c x.1 := (meas_corr hY hn c).comp measurable_fst
  have h3 : Measurable fun x : Pst × DiskPair => x.2.2 - corr K a t Y c x.1 :=
    N21_1RestartCore.measurable_sub_fld.comp (measurable_snd.snd.prodMk h1)
  have h4 : Measurable fun x : Pst × DiskPair => tY t Y x.1 := (meas_tY hY).comp measurable_fst
  have h5 : Measurable fun x : Pst × DiskPair => (vY (Y x.1)).arg :=
    Complex.measurable_arg.comp (N22_1Fin.continuous_cis.measurable.comp ((measurable_const.sub (hY.comp measurable_fst)).div_const 2))
  have h6 : Measurable fun x : Pst × DiskPair => cw (vY (Y x.1)).arg K := (N36_2Fin.Rad.meas_cw K).comp h5
  exact (Lib.jointDisk_spec (b := 0) hK0).1.comp ((measurable_const.prodMk h6).prodMk ((meas_nfm K).comp (h3.prodMk h4)))

theorem rt_eq (hK0 : 0 < K) (hY : Y p ∈ Ioo 0 (2 * π)) {ch : Pst → Chc} (hc : ch p = c) (x : DiskPair) :
    radialTarget K .bare (vY (Y p)) (HH K a t Y ch (p, x)) = RT K a t Y c (p, x) := by
  have hv := (vY_mem hY).1
  rw [HH_eq hY, hc]
  show IGBlueprint.jointDisk K 0 ((Word.bare.diskConstant K (vY (Y p)), Word.bare.circular K (vY (Y p))),
    diskTargetField K (vY (Y p)) (Uq K (vY (Y p)) (tY t Y p) (x.2 - corr K a t Y c p))) = _
  unfold Uq
  rw [dtf_hF K hv, circ_eq, N51_1Fin.const_val hK0 N36_2Fin.bare_legal.1 hv, show π * (K - 5) / Real.sqrt K - chi K * (π / 2) = rK K by unfold rK; ring]
  rfl

theorem pw_gap (i : (pw K t Y p).Idx) : (pw K t Y p).gap i = Y p := pW_gap (W := p.1 t) i

theorem rr_nonneg {g m M : ℝ} {q : Prm} (hq : Ok g m M q) (j : ℕ) : 0 ≤ rr q j := by
  have h1 : (1 : ℝ) ≤ q.2.2.1 := by exact_mod_cast hq.2.1
  have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  unfold rr; linarith

/-- The first full fusion of the rest is positive. -/
theorem full_pos {b : CircleWord} {r : Radial} (hb : Wd K b) (hn : b.data ≠ []) (h : Fz b r) (hV : ∀ i : b.Idx, r.V i.val 0 = b.v i) :
    0 < r.firstFull b := by
  rw [pos_iff_ne_zero]
  intro h0
  have h1 := N51_1Fin.ffz_zero.1 h.at
  rw [h0] at h1
  have hg : ∀ i, r.gap b i 0 = b.gap i := fun i => by
    rw [h.gap, hV, h.W0]; unfold CircleWord.gap; rw [hb.off]; ring
  have i : b.Idx := ⟨0, List.length_pos_of_ne_nil hn⟩
  rcases h1 with h1 | h1
  · have := h1 i; rw [hg] at this; exact absurd this (hb.gap i).1.ne'
  · have := h1 i; rw [hg] at this; exact absurd this (hb.gap i).2.ne

/-- **The comparison under the kernel.** -/
theorem fib_cmp (h35 : Open35_3) (hK : narrow K) (hoff : ∀ i, a.offset i = 0) (htot : a.total = K - 6) (hn : a.data ≠ []) (hG : Gp a t p)
    (hS : p ∈ SS a t Y c) (j : ℕ) :
    ∀ᵐ x ∂diskK K 0 (rK K) (bw a t p), x.1 ∈ EE a.data.length c.1 c.2 (rr c.2 j) → RT K a t Y c (p, x) ∈ Cset ∧
      ∀ i, (RT K a t Y c (p, x)).W (dq i) = x.1.W (dq i) + tY t Y p := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hb, hbw, he, hbg⟩ := wd_past (K := K) hoff htot hn hG hS.1
  have hpos := List.length_pos_of_ne_nil hn
  have hC := hS.1
  have hq := SS_ok hS
  have hgc := gap_two_pi hn hS
  have hcor : corr K a t Y c p = regular dWin (dlt K c.1 (bw a t p) (pw K t Y p) c.2) := ite_eq_left hS
  obtain ⟨-, hS1, hS2, hS3, hS4, hS5, -⟩ := hS
  have hm := (hC 0 hpos).1
  have hM := (hC (lst a) (by unfold lst; omega)).2
  have hY : Y p ∈ Ioo 0 (2 * π) := ⟨hm.trans_le hS4.1, hS4.2.trans_lt hM⟩
  have hb' : Wd K (pw K t Y p) := wd_pole hK hY
  have hbn : (bw a t p).data ≠ [] := by
    obtain ⟨i, -⟩ := he.fst
    exact List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i.2)
  have hw : (pw K t Y p).w = (bw a t p).w := hbw.symm
  have hne : ∀ i, (bw a t p).gap i ≠ c.1 := fun i => by obtain ⟨k, h1, h2⟩ := hbg i; rw [h2]; exact hS3 k h1
  have hne' : ∀ i, (pw K t Y p).gap i ≠ c.1 := fun i => by rw [pw_gap]; exact hS5
  have hmem' : ∀ i, (pw K t Y p).gap i ∈ Icc (gp t p 0) (gp t p (lst a)) := fun i => by rw [pw_gap]; exact hS4
  have hcm : Measurable (cmpF K c.1 (bw a t p) (pw K t Y p) c.2) := N25_2.measurable_sub_fld (W := dWin) _
  have hac := (cmp_equiv h35 hK hb hb' hw ⟨hS1, hS2⟩ hm hM he.mem hmem' hne hne' hq).1
  obtain ⟨l1, l2⟩ := bar_law h35 hK (p.1 t) hY
  have hbar : Word.bare.branching K := N36_2Fin.bare_branching hK.1
  obtain ⟨ε, hε, hcl⟩ := exists_cls (N35_3.circular35 K .bare hK.1 hbar _ (vY_mem hY).1).1
  obtain ⟨hma, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hbar (vY_mem hY).1
  have a0 := ae_of_ae_map hma (hL ▸ N35_2Fin.ae_good (μ := 0) hK0 hε hcl)
  have a1 := ae_of_ae_map hcm.aemeasurable (hac.ae_le (ae_of_ae_map (meas_uq (vY_mem hY).1 _).aemeasurable (l1.symm ▸ a0)))
  have a2 := ae_of_ae_map hcm.aemeasurable (hac.ae_le l2)
  have a3 := loc_disc h35 hK hb hb' hw he hmem' (List.cons_ne_nil _ _) ⟨hS1, hS2⟩ hm hM hne hne' hq
  have a4 := ae_of_ae_map (measurable_snd.aemeasurable (μ := diskK K 0 (rK K) (bw a t p))) (a1.and (a2.and a3))
  have hlen : (bw a t p).data.length = a.data.length := by rw [hG.eq]; exact N33_1Fin.cut_len _ _ _
  filter_upwards [a4, path_ae hK0 hb.legal, ae_rn' hK hb (rK K)] with x hx h2 h3 hE
  obtain ⟨h4, h5, h6⟩ := hx
  have e1 : cmpF K c.1 (bw a t p) (pw K t Y p) c.2 x.2 = x.2 - corr K a t Y c p := by rw [hcor]; rfl
  have e2 : radialTarget K .bare (vY (Y p)) (Uq K (vY (Y p)) (tY t Y p) (x.2 - corr K a t Y c p)) = RT K a t Y c (p, x) := by
    rw [← rt_eq hK0 hY (ch := fun _ => c) rfl x, HH_eq hY]; rfl
  have h4 : radialTarget K .bare (vY (Y p)) (Uq K (vY (Y p)) (tY t Y p) (cmpF K c.1 (bw a t p) (pw K t Y p) c.2 x.2)) ∈ Cset := ⟨h4.1.contW, h4.1.contV⟩
  have h5 : ∀ s, (radialTarget K .bare (vY (Y p)) (Uq K (vY (Y p)) (tY t Y p) (cmpF K c.1 (bw a t p) (pw K t Y p) c.2 x.2))).W s =
      (JD K (pw K t Y p) (cmpF K c.1 (bw a t p) (pw K t Y p) c.2 x.2)).W s + tY t Y p := h5
  rw [e1, e2] at h4
  rw [e1, e2] at h5
  refine ⟨h4, fun i => ?_⟩
  rw [h5]
  have hfz := h3.fz
  have hin := inn_of_ee hgc hq hfz (full_pos hb hbn hfz h3.V0) (hlen.symm ▸ hE)
  have h7 := h6 (rr c.2 j) (rr_nonneg hq j) (rr_lt c.2 j) (h2.symm ▸ hin) (dq i)
  rw [e1, h2] at h7
  rw [h7]

theorem meas_rt (hK0 : 0 < K) (w : Word) (hu : u ∈ H) : Measurable (radialTarget K w u) := by
  have hdt : Measurable (diskTargetField K u) := N9_5Fin.meas_pull (N51_1Fin.dh_conf hu) (by rw [N33_1Fin.points_dWin]; exact N49_1Fin.lift1 K)
  exact (Lib.jointDisk_spec (b := 0) hK0).1.comp (measurable_const.prodMk hdt)

theorem reg_mono {g ρ ρ' : ℝ} {q : Prm} {b : CircleWord} {r : Radial} (h : ρ ≤ ρ') (hi : Inn g q ρ b r) : Inn g q ρ' b r := fun s hs => by
  obtain ⟨w, hw, e⟩ := hi s hs
  exact ⟨w, ⟨hw.1, hw.2.trans h⟩, e⟩

theorem exists_rr {q : Prm} {ρ : ℝ} (h : ρ < q.2.2.1) : ∃ j, ρ ≤ rr q j := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  exact ⟨j, by unfold rr; linarith⟩

theorem cset_eq {r r' : Radial} {d : ℝ} (hr : r ∈ Cset) (hr' : Continuous r'.W) (h : ∀ i, r.W (dq i) = r'.W (dq i) + d) (s : ℝ≥0) :
    r.W s = r'.W s + d :=
  congrFun (dq_dense.equalizer hr.1 (hr'.add continuous_const) (funext h)) s

/-- The rest at a cut before a full fusion. -/
theorem fz_rest {r : Radial} (hoff : ∀ i, a.offset i = 0) (hr : N49_3Fin.Run a r) (hb : Wd K (bw a t (r.past t))) (hG : Gp a t (r.past t))
    (hf : ∃ s, t ≤ s ∧ r.allFused a s) : Fz (bw a t (r.past t)) (r.rest t) := by
  have e : bw a t (r.past t) = r.atCut a t := by rw [hG.eq, cut_past]
  have hR := N61_2Fin.whole_rest hr.whole hr.gen t
  have hg : ∀ (i : (bw a t (r.past t)).Idx) s, (r.rest t).gap (bw a t (r.past t)) i s = (r.rest t).V i.val s - (r.rest t).W s := fun i s => by
    show _ + _ - _ = _; rw [hb.off, add_zero]
  have hlen : (bw a t (r.past t)).data.length = a.data.length := by rw [hG.eq]; exact N33_1Fin.cut_len _ _ _
  have hg' : ∀ (i : (bw a t (r.past t)).Idx) s, (r.rest t).gap (bw a t (r.past t)) i s = r.gap a ⟨i.val, i.2.trans_eq hlen⟩ (t + s) := fun i s => by
    rw [hg]; show r.V i.val (t + s) - r.W (t + s) = r.V i.val (t + s) + _ - r.W (t + s); rw [hoff, add_zero]
  refine ⟨N28_1Fin.allGen_shift hr.gen t, fun i => ?_, hg, ?_, ?_, hR.tip_cont⟩
  · have h1 := (hr.cont ⟨i.val, i.2.trans_eq hlen⟩).add hr.whole.cont
    have h2 : (r.V i.val) = fun s => r.gap a ⟨i.val, i.2.trans_eq hlen⟩ s + r.W s := funext fun s => by
      show _ = r.V i.val s + _ - r.W s + r.W s; rw [hoff]; ring
    show Continuous fun s => r.V i.val (t + s)
    rw [h2]; exact h1.comp (continuous_const.add continuous_id)
  · rw [e]; show r.W (t + 0) = r.W t; rw [add_zero]
  · obtain ⟨s, hs, h1⟩ := hf
    obtain ⟨s', rfl⟩ := exists_add_of_le hs
    refine ⟨s', h1.imp (fun h i => ?_) fun h i => ?_⟩ <;> rw [hg', h]

/-- **The comparison at the cut.** -/
theorem cut_cmp (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) (hY : Measurable Y) :
    ∀ᵐ g ∂w.field K, ∀ c, (radialTarget K w u g).past t ∈ SS (w.circular K u) t Y c →
      (∃ s, t ≤ s ∧ (radialTarget K w u g).allFused (w.circular K u) s) → ∀ ρ : ℝ, 0 ≤ ρ → ρ < c.2.2.2.1 →
      Inn c.1 c.2 ρ (bw (w.circular K u) t ((radialTarget K w u g).past t)) ((radialTarget K w u g).rest t) →
      ∀ ch : Pst → Chc, ch ((radialTarget K w u g).past t) = c → ∀ s,
        (radialTarget K .bare (vY (Y ((radialTarget K w u g).past t))) (HH K (w.circular K u) t Y ch ((radialTarget K w u g).past t, rst K w u t g))).W s =
          ((radialTarget K w u g).rest t).W s + tY t Y ((radialTarget K w u g).past t) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  obtain ⟨hGiv, hGp⟩ := given_past h35 hK hw hu t
  have hF : Measurable fun g => (radialTarget K w u g).past t := (N20_1Z.measurable_past t).comp (meas_rt hK0 w hu)
  have h1 : ∀ c : Chc, ∀ j : ℕ, ∀ᵐ g ∂w.field K, (radialTarget K w u g).past t ∈ SS (w.circular K u) t Y c →
      ((radialTarget K w u g).past t, rst K w u t g) ∈ {x : Pst × DiskPair | x.2.1 ∈ EE (w.circular K u).data.length c.1 c.2 (rr c.2 j) →
        RT K (w.circular K u) t Y c x ∈ Cset ∧ ∀ i, (RT K (w.circular K u) t Y c x).W (dq i) = x.2.1.W (dq i) + tY t Y x.1} := fun c j => by
    refine N49_1Fin.giv_ae hGiv hF (meas_SS hY c) ?_ (hGp.mono fun g hg hS => fib_cmp h35 hK hoff htot hn hg hS j)
    have m1 := meas_RT hK0 hY hn c (t := t)
    have e : {x : Pst × DiskPair | x.2.1 ∈ EE (w.circular K u).data.length c.1 c.2 (rr c.2 j) →
        RT K (w.circular K u) t Y c x ∈ Cset ∧ ∀ i, (RT K (w.circular K u) t Y c x).W (dq i) = x.2.1.W (dq i) + tY t Y x.1} =
        {x | x.2.1 ∈ EE (w.circular K u).data.length c.1 c.2 (rr c.2 j)}ᶜ ∪ (RT K (w.circular K u) t Y c ⁻¹' Cset ∩
          ⋂ i, {x | (RT K (w.circular K u) t Y c x).W (dq i) = x.2.1.W (dq i) + tY t Y x.1}) := by
      ext x; simp [imp_iff_not_or]
    rw [e]
    refine (measurable_snd.fst (meas_EE _ _ _ _)).compl.union ((m1 N21_3.measurableSet_Cset).inter (MeasurableSet.iInter fun i => ?_))
    exact measurableSet_eq_fun ((meas_W _).comp m1) (((meas_W _).comp measurable_snd.fst).add ((meas_tY hY).comp measurable_fst))
  have h2 := ae_all_iff.2 fun c => ae_all_iff.2 (h1 c)
  filter_upwards [h2, hGp, N51_1Fin.Tre.start_ae h35 hK hw hu] with g h2 hG hr c hS hf ρ hρ0 hρ hin ch hch
  have hr := hr.1
  have hgc := gap_two_pi hn hS
  have hpos := List.length_pos_of_ne_nil hn
  have hYm : Y ((radialTarget K w u g).past t) ∈ Ioo 0 (2 * π) :=
    ⟨(hS.1 0 hpos).1.trans_le hS.2.2.2.2.1.1, hS.2.2.2.2.1.2.trans_lt (hS.1 (lst _) (by unfold lst; omega)).2⟩
  obtain ⟨hb, -⟩ := wd_past (K := K) hoff htot hn hG hS.1
  have hfz := fz_rest hoff hr hb hG hf
  obtain ⟨j, hj⟩ := exists_rr hρ
  have hlen : (bw (w.circular K u) t ((radialTarget K w u g).past t)).data.length = (w.circular K u).data.length := by
    rw [hG.eq]; exact N33_1Fin.cut_len _ _ _
  obtain ⟨h3, h4⟩ := h2 c j hS (hlen ▸ ee_of_inn hgc (SS_ok hS) hfz (reg_mono hj hin))
  rw [rt_eq hK0 hYm hch]
  exact cset_eq h3 hfz.gen.cont h4

end IGBlueprint.Lib.N61_3Fin
