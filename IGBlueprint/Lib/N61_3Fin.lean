import IGBlueprint.Lib.N61_3FinPln

/-!
# Node 61.3: the local comparison through the full fusion

`n61_3_of`: the statement, from 35.3 (`Open35_3`) and the first clause of 50.2 for the bare word (`Used50_2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Pst)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The tip at the full fusion is in the open disc. -/
theorem tip_in (hu : u ∈ H) {g : HField} (hR : N49_3Fin.Run (w.circular K u) (radialTarget K w u g))
    (h : (Fusion.past (fusedAt K w g u)).finish ∈ half) :
    ‖(radialTarget K w u g).tip ((radialTarget K w u g).firstFull (w.circular K u))‖ < 1 := by
  have hfin : (Fusion.past (fusedAt K w g u)).finish = diskToHalf u (pt ((radialTarget K w u g).tip (Fusion.time (fusedAt K w g u)))) := by
    show (((radialTarget K w u g).arc _).map (diskToHalf u)).finish = _
    rw [show (((radialTarget K w u g).arc (Fusion.time (fusedAt K w g u))).map (diskToHalf u)).finish = diskToHalf u ((radialTarget K w u g).arc _).finish from
      N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf u hu) _, hR.whole.arc_finish]
  rw [hfin] at h
  refine lt_of_le_of_ne (N49_3Fin.norm_tip hR.gen _) fun h1 => ?_
  have h1 : ‖(radialTarget K w u g).tip (Fusion.time (fusedAt K w g u))‖ = 1 := h1
  set z := (radialTarget K w u g).tip (Fusion.time (fusedAt K w g u)) with hz
  obtain ⟨y, hy, e⟩ := h
  by_cases h2 : z = 1
  · rw [h2, show diskToHalf u (pt 1) = pole by simp [diskToHalf, pt]] at e
    exact OnePoint.coe_ne_infty _ e
  · rw [N33_1Fin.diskToHalf_pt h2] at e
    have h3 : y = N33_1Fin.dh u z := OnePoint.coe_injective e
    have h4 : 0 < y.im := hy
    rw [h3, N33_1Fin.dh_im, Complex.normSq_eq_norm_sq, h1] at h4
    simp at h4

/-- Times below `T` have a common bound below `T`. -/
theorem below {T t₀ : ℝ≥0} (h : t₀ < T) {S : Set ℝ≥0} (hS : S.Finite) (hT : ∀ x ∈ S, x < T) : ∃ t < T, t₀ < t ∧ ∀ x ∈ S, x < t := by
  have hne : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨t₀, h⟩
  have h1 : ∀ x < T, ∀ᶠ y in 𝓝[<] T, x < y := fun x hx => mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)
  have h2 : ∀ᶠ y in 𝓝[<] T, ∀ x ∈ S, x < y := (Filter.eventually_all_finite hS).2 fun x hx => h1 x (hT x hx)
  obtain ⟨y, h3, h4, h5⟩ := ((h1 t₀ h).and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨y, h5, h3, h4⟩

/-- **Node 61.3**, conditional on 35.3 and on the first clause of 50.2 for the bare word. -/
theorem n61_3_of (h35 : Open35_3) (h50 : Used50_2) : Statement := by
  intro K w u hK hw hu
  have hK0 : 0 < K := by linarith [hK.1]
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  have hpos := List.length_pos_of_ne_nil hn
  have hF : ∀ t, Measurable fun g => (radialTarget K w u g).past t := fun t => (N20_1Z.measurable_past t).comp (meas_rt hK0 w hu)
  have hf : ∀ t, AEMeasurable (fun g => ((radialTarget K w u g).past t, rst K w u t g)) (w.field K) := fun t =>
    (hF t).aemeasurable.prodMk (given_past h35 hK hw hu t).1.2.1
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ℚ
  choose ch hcm hsel hbad using fun q : ℚ => exists_sel (a := w.circular K u) hn (q : ℝ).toNNReal (hf (q : ℝ).toNNReal) (hδ q)
  refine ⟨fun q g => HH K (w.circular K u) (q : ℝ).toNNReal (Ym (w.circular K u) (q : ℝ).toNNReal) (ch q)
    ((radialTarget K w u g).past (q : ℝ).toNNReal, rst K w u (q : ℝ).toNNReal g), fun q => cond_clause h35 hK hw hu _ (hcm q) (hsel q), ?_⟩
  have hBC : ∀ᵐ g ∂w.field K, Set.Finite {q : ℚ | g ∈ {g | ((radialTarget K w u g).past (q : ℝ).toNNReal, rst K w u (q : ℝ).toNNReal g) ∈
      Bad (w.circular K u) (q : ℝ).toNNReal (ch q)}} :=
    ae_finite_setOfPred_mem (((ENNReal.tsum_le_tsum hbad).trans_lt (hsum.trans ENNReal.one_lt_top)).ne)
  obtain ⟨ε, hε, hgood⟩ := N61_2Fin.good_ae h35 hK hw hu
  have h61 := (N61_2Fin.n61_2_of h35 K w u hK hw hu).1
  have a1 := ae_all_iff.2 fun q : ℚ => (given_past h35 hK hw hu (q : ℝ).toNNReal).2
  have a2 := ae_all_iff.2 fun q : ℚ => cut_shape h35 h50 hK hw hu (q : ℝ).toNNReal
  have a3 := ae_all_iff.2 fun q : ℚ => cut_far h35 hK hw hu (q : ℝ).toNNReal (Y := Ym (w.circular K u) (q : ℝ).toNNReal) meas_ym
  filter_upwards [hBC, hgood, h61, a1, a2, a3] with g hB ⟨hR, hV, hC, hG⟩ h61 a1 a2 a3
  have hT := hV.2.1.1
  obtain ⟨t₀, ht₀, hlate⟩ := late_avoid hR hC hn hoff (fun t => ((N21_1Pair.ordered_cut_iff _ _ _).1 (hG.cut t).ord).1) (tip_in hu hR h61.1)
  obtain ⟨t₁, ht₁, h01, hS⟩ := below ht₀ ((hB.image fun q : ℚ => (q : ℝ).toNNReal).inter_of_left (Iio _)) fun x hx => hx.2
  refine ⟨t₁, ht₁, fun q hq hcl => ?_⟩
  obtain ⟨-, hqT, hgap⟩ := hcl
  have hnb : ((radialTarget K w u g).past (q : ℝ).toNNReal, rst K w u (q : ℝ).toNNReal g) ∉ Bad (w.circular K u) (q : ℝ).toNNReal (ch q) :=
    fun h => absurd (hS _ ⟨⟨q, h, rfl⟩, hqT⟩) (not_lt.2 hq.le)
  obtain ⟨hlt, hav⟩ := hlate q (h01.trans hq) hqT hgap
  have hGq := a1 q
  have hfu : ∃ s, (q : ℝ).toNNReal ≤ s ∧ (radialTarget K w u g).allFused (w.circular K u) s := ⟨_, hqT.le, hT⟩
  have hCq : (radialTarget K w u g).past (q : ℝ).toNNReal ∈ Clr (w.circular K u) (q : ℝ).toNNReal := fun i hi => by
    have h1 := hgap ⟨i, hi⟩
    rw [gp_past]
    have h2 : (radialTarget K w u g).gap (w.circular K u) ⟨i, hi⟩ (q : ℝ).toNNReal = (radialTarget K w u g).V i (q : ℝ).toNNReal - (radialTarget K w u g).W (q : ℝ).toNNReal := by
      show _ + _ - _ = _; rw [hoff, add_zero]
    rw [← h2]; exact h1
  obtain ⟨hb, hbw, he, -⟩ := wd_past (K := K) hoff htot hn hGq hCq
  obtain ⟨c, j, hSc, hin⟩ := late_choice hR hoff hb hGq hCq (hbw.trans (drv_past _ _)) hfu hT hqT.le hlt hav
  have hfz := fz_rest hoff hR hb hGq hfu
  have hlen : (bw (w.circular K u) (q : ℝ).toNNReal ((radialTarget K w u g).past (q : ℝ).toNNReal)).data.length = (w.circular K u).data.length := by
    rw [hGq.eq]; exact N33_1Fin.cut_len _ _ _
  have hEE := ee_of_inn (gap_two_pi hn hSc) (SS_ok hSc) hfz hin
  rw [hlen] at hEE
  have hS2 := hsel q _ hCq (hSc.2.1.trans hSc.2.2.1)
  obtain ⟨k, hk⟩ := en_surj (ch q ((radialTarget K w u g).past (q : ℝ).toNNReal))
  obtain ⟨i, rfl⟩ := en_surj c
  have hE2 : ∃ j', (radialTarget K w u g).rest (q : ℝ).toNNReal ∈ EE (w.circular K u).data.length (ch q ((radialTarget K w u g).past (q : ℝ).toNNReal)).1
      (ch q ((radialTarget K w u g).past (q : ℝ).toNNReal)).2 (rr (ch q ((radialTarget K w u g).past (q : ℝ).toNNReal)).2 j') := by
    by_contra h
    push Not at h
    exact hnb ⟨i, j, hSc, hEE, k, hk.symm, by rw [hk]; exact h⟩
  obtain ⟨j', hE2⟩ := hE2
  have hbn : (bw (w.circular K u) (q : ℝ).toNNReal ((radialTarget K w u g).past (q : ℝ).toNNReal)).data ≠ [] :=
    List.ne_nil_of_length_pos (hlen ▸ hpos)
  have hV0 : ∀ i : (bw (w.circular K u) (q : ℝ).toNNReal ((radialTarget K w u g).past (q : ℝ).toNNReal)).Idx,
      ((radialTarget K w u g).rest (q : ℝ).toNNReal).V i.val 0 = (bw (w.circular K u) (q : ℝ).toNNReal ((radialTarget K w u g).past (q : ℝ).toNNReal)).v i := by
    rw [show bw (w.circular K u) (q : ℝ).toNNReal ((radialTarget K w u g).past (q : ℝ).toNNReal) =
      (radialTarget K w u g).atCut (w.circular K u) (q : ℝ).toNNReal by rw [hGq.eq, cut_past]]
    intro i
    rw [N61_2Fin.cut_v]
    show (radialTarget K w u g).V i.val (_ + 0) = _
    rw [add_zero]
  have hin2 := inn_of_ee (gap_two_pi hn hS2) (SS_ok hS2) hfz (full_pos hb hbn hfz hV0) (hlen.symm ▸ hE2)
  obtain ⟨b1, b2⟩ := a2 q _ hS2 hfu _ (rr_nonneg (SS_ok hS2) j') (rr_lt _ j') hin2 (ch q) rfl
  exact plain_of hK hw hu hR hGq hS2 (a3 q _ hS2 hfu _ (rr_nonneg (SS_ok hS2) j') (rr_lt _ j') hin2) b1 b2

/-- The same from the statement 50.2. -/
theorem n61_3_of' (h35 : Open35_3) (h50 : N50_2Fin.Statement) : Statement := n61_3_of h35 (used50 h50)

end IGBlueprint.Lib.N61_3Fin
