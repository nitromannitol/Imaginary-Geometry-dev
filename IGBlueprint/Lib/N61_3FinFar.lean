import IGBlueprint.Lib.N61_3FinSel

/-!
# Node 61.3: the whole rest of the path is in the cap

`cut_far`: if the rest of the path is in the cap up to the full fusion, it is there at all times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N20_1T (tipM)
open IGBlueprint.Lib.N61_2Fin (Pst)
open IGBlueprint.Lib.N49_2Fin (rK)

variable {K : ℝ} {w : Word} {u : ℂ} {a b : CircleWord} {t : ℝ≥0} {p : Pst} {Y : Pst → ℝ} {c : Chc} {r : Radial} {g m M ρ : ℝ} {q : Prm}

/-- After the fusion the path is in the domain at the fusion. -/
theorem Inn.all (hb : Wd K b) (he : Ends b m M) (hr : Rn b r) (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) (hp : Ok g m M q)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ q.2.2.1) (hin : Inn g q ρ b r) (s : ℝ≥0) : r.tip s ∈ chO g (b.w + g) '' Reg q ρ := by
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  rcases le_total s (r.firstFull b) with h1 | h1
  · exact hin s h1
  obtain ⟨y, rfl⟩ := exists_add_of_le h1
  have hT := hr.gen.gen0 (r.firstFull b)
  have e : r.tip (r.firstFull b + y) = radialInv r.W (r.firstFull b) (radialTip (RadSew.shiftW r.W (r.firstFull b)) y) :=
    RadSew.radialTip_add hr.gen.cont hT.1 (hr.gen.gen _ y).1
  have hcl := (creg_compact (β := b.w + g) (ρ := ρ) hg' hp).isClosed
  have h2 : MapsTo (radialInv r.W (r.firstFull b)) (closure D) (chO g (b.w + g) '' Reg q ρ) := by
    have h3 : MapsTo (radialInv r.W (r.firstFull b)) D (chO g (b.w + g) '' Reg q ρ) := fun z hz =>
      image_mono inter_subset_left (Inn.cell hb he hr hg hm hM hp hρ hin hρ0 (hT.2.2.1.mapsTo hz))
    have h4 := h3.closure_of_continuousOn hT.1
    rwa [hcl.closure_eq] at h4
  rw [e]
  refine h2 ?_
  have h5 := N49_3Fin.norm_tip (N28_1Fin.allGen_shift hr.gen (r.firstFull b)) y
  rw [show closure D = Metric.closedBall 0 1 from closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.2 h5

theorem fib_far (hK : narrow K) (hoff : ∀ i, a.offset i = 0) (htot : a.total = K - 6) (hn : a.data ≠ []) (hG : Gp a t p)
    (hS : p ∈ SS a t Y c) (j : ℕ) :
    ∀ᵐ x ∂diskK K 0 (rK K) (bw a t p), x.1 ∈ EE a.data.length c.1 c.2 (rr c.2 j) →
      ∀ i, cis (-x.1.W 0) * tipM (dq i) x.1.W ∈ Rg c.1 c.2 (rr c.2 j) := by
  obtain ⟨hb, hbw, he, hbg⟩ := wd_past (K := K) hoff htot hn hG hS.1
  have hpos := List.length_pos_of_ne_nil hn
  have hC := hS.1
  have hgc := gap_two_pi hn hS
  have hq := SS_ok hS
  obtain ⟨-, hS1, hS2, -⟩ := hS
  have hm := (hC 0 hpos).1
  have hM := (hC (lst a) (by unfold lst; omega)).2
  have hbn : (bw a t p).data ≠ [] := by
    obtain ⟨i, -⟩ := he.fst
    exact List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i.2)
  have hlen : (bw a t p).data.length = a.data.length := by rw [hG.eq]; exact N33_1Fin.cut_len _ _ _
  filter_upwards [ae_rn' hK hb (rK K)] with x h3 hE i
  have hfz := h3.fz
  have hin := inn_of_ee hgc hq hfz (full_pos hb hbn hfz h3.V0) (hlen.symm ▸ hE)
  exact (rg_iff hgc hq hfz _).2 (Inn.all hb he h3 ⟨hS1, hS2⟩ hm hM hq (rr_nonneg hq j) (rr_lt _ _).le hin _)

/-- **The rest of the path is in the cap.** -/
theorem cut_far (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) (hY : Measurable Y) :
    ∀ᵐ g ∂w.field K, ∀ c, (radialTarget K w u g).past t ∈ SS (w.circular K u) t Y c →
      (∃ s, t ≤ s ∧ (radialTarget K w u g).allFused (w.circular K u) s) → ∀ ρ : ℝ, 0 ≤ ρ → ρ < c.2.2.2.1 →
      Inn c.1 c.2 ρ (bw (w.circular K u) t ((radialTarget K w u g).past t)) ((radialTarget K w u g).rest t) →
      ∃ ρ' : ℝ, 0 ≤ ρ' ∧ ρ' < c.2.2.2.1 ∧ ∀ s, ((radialTarget K w u g).rest t).tip s ∈
        chO c.1 ((bw (w.circular K u) t ((radialTarget K w u g).past t)).w + c.1) '' Reg c.2 ρ' := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  obtain ⟨hGiv, hGp⟩ := given_past h35 hK hw hu t
  have hF : Measurable fun g => (radialTarget K w u g).past t := (N20_1Z.measurable_past t).comp (meas_rt hK0 w hu)
  have h1 : ∀ c : Chc, ∀ j : ℕ, ∀ᵐ g ∂w.field K, (radialTarget K w u g).past t ∈ SS (w.circular K u) t Y c →
      ((radialTarget K w u g).past t, rst K w u t g) ∈ {x : Pst × DiskPair | x.2.1 ∈ EE (w.circular K u).data.length c.1 c.2 (rr c.2 j) →
        ∀ i, cis (-x.2.1.W 0) * tipM (dq i) x.2.1.W ∈ Rg c.1 c.2 (rr c.2 j)} := fun c j => by
    refine N49_1Fin.giv_ae hGiv hF (meas_SS hY c) ?_ (hGp.mono fun g hg hS => fib_far hK hoff htot hn hg hS j)
    have e : {x : Pst × DiskPair | x.2.1 ∈ EE (w.circular K u).data.length c.1 c.2 (rr c.2 j) →
        ∀ i, cis (-x.2.1.W 0) * tipM (dq i) x.2.1.W ∈ Rg c.1 c.2 (rr c.2 j)} =
        {x | x.2.1 ∈ EE (w.circular K u).data.length c.1 c.2 (rr c.2 j)}ᶜ ∪ 
          ⋂ i, {x | cis (-x.2.1.W 0) * tipM (dq i) x.2.1.W ∈ Rg c.1 c.2 (rr c.2 j)} := by
      ext x; simp [imp_iff_not_or]
    rw [e]
    refine (measurable_snd.fst (meas_EE _ _ _ _)).compl.union (MeasurableSet.iInter fun i => ?_)
    have h2 : Measurable fun r : Radial => cis (-r.W 0) * tipM (dq i) r.W :=
      (N22_1Fin.continuous_cis.measurable.comp (meas_W 0).neg).mul ((N20_1T.measurable_tipM _).comp N20_1T.measurable_W)
    exact (h2.comp measurable_snd.fst) isClosed_closure.measurableSet
  have h2 := ae_all_iff.2 fun c => ae_all_iff.2 (h1 c)
  filter_upwards [h2, hGp, N51_1Fin.Tre.start_ae h35 hK hw hu] with g h2 hG hr c hS hf ρ hρ0 hρ hin
  have hr := hr.1
  have hgc := gap_two_pi hn hS
  obtain ⟨hb, -⟩ := wd_past (K := K) hoff htot hn hG hS.1
  have hfz := fz_rest hoff hr hb hG hf
  obtain ⟨j, hj⟩ := exists_rr hρ
  have hlen : (bw (w.circular K u) t ((radialTarget K w u g).past t)).data.length = (w.circular K u).data.length := by
    rw [hG.eq]; exact N33_1Fin.cut_len _ _ _
  have h3 := h2 c j hS (hlen ▸ ee_of_inn hgc (SS_ok hS) hfz (reg_mono hj hin))
  refine ⟨rr c.2 j, rr_nonneg (SS_ok hS) j, rr_lt _ _, fun s => ?_⟩
  have hc : IsClosed {s : ℝ≥0 | ((radialTarget K w u g).rest t).tip s ∈
      chO c.1 ((bw (w.circular K u) t ((radialTarget K w u g).past t)).w + c.1) '' Reg c.2 (rr c.2 j)} :=
    (creg_compact hgc (SS_ok hS)).isClosed.preimage hfz.tip
  have h4 : range dq ⊆ {s : ℝ≥0 | ((radialTarget K w u g).rest t).tip s ∈
      chO c.1 ((bw (w.circular K u) t ((radialTarget K w u g).past t)).w + c.1) '' Reg c.2 (rr c.2 j)} := by
    rintro _ ⟨i, rfl⟩
    exact (rg_iff hgc (SS_ok hS) hfz _).1 (h3 i)
  exact closure_minimal h4 hc (dq_dense s)

end IGBlueprint.Lib.N61_3Fin
