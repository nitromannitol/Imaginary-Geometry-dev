import IGBlueprint.S04Local
import IGBlueprint.S02Path
import IGBlueprint.S25Bank
import IGBlueprint.S25Germ
import IGBlueprint.S24Window
import IGBlueprint.Lib.N27_3GatePairRule
import IGBlueprint.Lib.N27_3ShortHelpers

/-!
# Node 27.3 — Pair Fresh-Contact Rule and Persistence (`N27_3PairRule`)

Strict standard-only helper module establishing:
1. `matchedOut_of_matchedIn_and_sameOut`: at any `a.localArc s`, `b.localArc t`,
   `a.matchedIn b k s t` together with `a.sameOut b s t` automatically implies
   `a.matchedOut b k s t` (via `piece_eq_initial_image_subset`, incoming limit
   `(p_n, q_n) → (s⁻, t⁻)`, and integer-coset constancy on `secantDomain (Icc t v')`).
2. `sameOut_of_bankView_agreesPast`: transfers `BankView.agreesPast` (from `n4_6`)
   along local chart coordinates back to `a.sameOut b s t`.
3. `not_interior_landing_of_out_of_range`: uses `IGBlueprint.n2_4` (conjuncts 1 and 3)
   and `gap_mem_Ioo_iff_weight` to exclude interior open-bank landings whenever
   `Δ ∉ Ioo (-π * chi k) (2 * lam k - π * chi k)`.
4. `ae_persistence_of_bankViews`: countable-family persistence (`matchedIn → matchedOut`
   at every fresh visit) via `IGBlueprint.n4_6` (`BankView.agreesPast`) and
   `matchedOut_of_matchedIn_and_sameOut`.
5. `ae_firstAt_rule_of_realizations`: countable-family first-contact rule
   (`firstAt → rule`) via `N27_3GatePairRule` and `N27_3GateAlgebra.gateChart_carries_rule`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Continuous secant continuation (`matchedIn + sameOut → matchedOut`) -/

private theorem eq_zero_of_connected_int_valued {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsConnected S) {g : X → ℝ} (hgc : ContinuousOn g S)
    (hgi : ∀ x ∈ S, ∃ m : ℤ, g x = (m : ℝ)) {x₀ : X} (hx₀ : x₀ ∈ S) (hg₀ : g x₀ = 0)
    {x : X} (hx : x ∈ S) : g x = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := hgi x hx
  have hm0 : m ≠ 0 := fun h => hne (by rw [hm, h, Int.cast_zero])
  have hconn := hS.image g hgc
  have h0_mem : (0 : ℝ) ∈ g '' S := ⟨x₀, hx₀, hg₀⟩
  have hx_mem : g x ∈ g '' S := ⟨x, hx, rfl⟩
  have hhalf : (if 0 < m then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ g '' S := by
    refine hconn.Icc_subset ?_ ?_ ?_
    · split_ifs; exact h0_mem; exact hx_mem
    · split_ifs; exact hx_mem; exact h0_mem
    · split_ifs with hmpos
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
        exact ⟨by norm_num, by rw [hm]; linarith⟩
      · have : (m : ℝ) ≤ -1 := by have : m ≤ -1 := by omega; exact_mod_cast this
        exact ⟨by rw [hm]; linarith, by norm_num⟩
  obtain ⟨y, hy, hgy⟩ := hhalf
  obtain ⟨j, hj⟩ := hgi y hy
  rw [hj] at hgy
  split_ifs at hgy
  · have : (2 * j : ℤ) = 1 := by exact_mod_cast (show ((2 * j : ℤ) : ℝ) = 1 by push_cast; linarith)
    omega
  · have : (2 * j : ℤ) = -1 := by exact_mod_cast (show ((2 * j : ℤ) : ℝ) = -1 by push_cast; linarith)
    omega

/-- **Secant branch continuation across a fresh split**:
If `a` and `b` are locally simple at `s` and `t`, share a matched incoming stretch
(`a.matchedIn b k s t`), AND share a locally continuous outgoing curve stretch
(`a.sameOut b s t`, with `a.pos, b.pos` continuous on their interval domains),
then `a.matchedOut b k s t` holds! -/
theorem matchedOut_of_matchedIn_and_sameOut {a b : Passage} {k s t : ℝ}
    (hk : flowing k)
    (ha_loc : a.localArc s) (hb_loc : b.localArc t)
    (haI_ord : OrdConnected a.I) (hbI_ord : OrdConnected b.I)
    (ha_cont : ContinuousOn a.pos a.I) (hb_cont : ContinuousOn b.pos b.I)
    (hin : a.matchedIn b k s t) (hout : a.sameOut b s t) :
    a.matchedOut b k s t := by
  have hchi : 0 < chi k := chi_pos hk
  obtain ⟨da, hda, haI, hca, hia, hasec⟩ := ha_loc
  obtain ⟨db, hdb, hbI, hcb, hib, hbsec⟩ := hb_loc
  obtain ⟨u₀, hu₀, v₀, hv₀, hu₀s, hv₀t, hag_in⟩ := hin
  obtain ⟨u₁, hu₁, v₁, hv₁, hsu₁, htv₁, hpc_out⟩ := hout
  have hs_I : s ∈ a.I := haI ⟨by linarith, by linarith⟩
  have ht_I : t ∈ b.I := hbI ⟨by linarith, by linarith⟩
  have hst_eq : a.pos s = b.pos t := by
    let A : RawCurve := ⟨fun r => pt (a.pos (s + (u₁ - s) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((ha_cont.mono (haI_ord.out hs_I hu₁)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hsu₁], by nlinarith [r.2.2, sub_pos.2 hsu₁]⟩)⟩
    let B : RawCurve := ⟨fun r => pt (b.pos (t + (v₁ - t) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((hb_cont.mono (hbI_ord.out ht_I hv₁)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 htv₁], by nlinarith [r.2.2, sub_pos.2 htv₁]⟩)⟩
    have hm : CurveBorel.matchCost A B = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
        ((N17_2Chart.ofFun_eq (f := A) fun _ => rfl).symm.trans
          (hpc_out.trans (N17_2Chart.ofFun_eq (f := B) fun _ => rfl))))
    have h0 : A 0 = B 0 := by
      letI : MetricSpace Sph := CurveBorel.sphMetric
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 hne)
      have he0 : e 0 = 0 := OrderIso.map_bot e
      have hlt := he 0; rw [he0] at hlt; exact lt_irrefl _ hlt
    exact OnePoint.coe_injective (by simpa [A, B] using h0)
  -- Step 1: Extract `[s, u'] ⊆ [s, s + da/2]` and `[t, v'] ⊆ [t, t + db/2]`
  -- with a strictly increasing continuous bijection `ψ : [t, v'] → [s, u']`!
  let r_a := min u₁ (s + da / 2)
  have hsr_a : s < r_a := lt_min hsu₁ (by linarith)
  have hr_a_u₁ : r_a ≤ u₁ := min_le_left _ _
  have hr_a_da : Icc s r_a ⊆ Icc (s - da) (s + da) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2, min_le_right u₁ (s + da / 2)]⟩
  obtain ⟨v_sub, hv_sub, hb_in_a⟩ := piece_eq_initial_image_subset hsu₁ htv₁
    (ha_cont.mono (haI_ord.out hs_I hu₁)) (hb_cont.mono (hbI_ord.out ht_I hv₁))
    hsr_a hr_a_u₁ (hia.mono hr_a_da) hpc_out
  let v' := min v_sub (t + db / 2)
  have htv' : t < v' := lt_min hv_sub.1 (by linarith)
  have hv'_sub : Icc t v' ⊆ Icc t v_sub := Icc_subset_Icc_right (min_le_left _ _)
  have hv'_db : Icc t v' ⊆ Icc (t - db) (t + db) := fun q hq =>
    ⟨by linarith [hq.1], by linarith [hq.2, min_le_right v_sub (t + db / 2)]⟩
  have hex_ψ : ∀ q ∈ Icc t v', ∃ p ∈ Icc s r_a, a.pos p = b.pos q := fun q hq =>
    hb_in_a q (hv'_sub hq)
  let ψ : ℝ → ℝ := fun q => if hq : q ∈ Icc t v' then Classical.choose (hex_ψ q hq) else s
  have hψ_mem : ∀ q ∈ Icc t v', ψ q ∈ Icc s r_a := fun q hq => by
    simp only [ψ, dif_pos hq]; exact (Classical.choose_spec (hex_ψ q hq)).1
  have hψ_eq : ∀ q ∈ Icc t v', a.pos (ψ q) = b.pos q := fun q hq => by
    simp only [ψ, dif_pos hq]; exact (Classical.choose_spec (hex_ψ q hq)).2
  have hψ_t : ψ t = s :=
    hia (hr_a_da (hψ_mem t ⟨le_rfl, htv'.le⟩)) (hr_a_da ⟨le_rfl, hsr_a.le⟩)
      ((hψ_eq t ⟨le_rfl, htv'.le⟩).trans hst_eq.symm)
  have hψ_inj : InjOn ψ (Icc t v') := fun q₁ hq₁ q₂ hq₂ heq =>
    hib (hv'_db hq₁) (hv'_db hq₂) ((hψ_eq q₁ hq₁).symm.trans (congrArg a.pos heq |>.trans (hψ_eq q₂ hq₂)))
  have hψ_cont : ContinuousOn ψ (Icc t v') := by
    intro q hq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra hnot; push_neg at hnot
    have hex_seq : ∀ n : ℕ, ∃ q' ∈ Icc t v', dist q' q < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (ψ q') (ψ q) :=
      fun n => hnot (1 / ((n : ℝ) + 1)) (by positivity)
    choose qs hqs_mem hqs_dist hqs_far using hex_seq
    have hqs_lim : Tendsto qs atTop (𝓝 q) := by
      refine Metric.tendsto_atTop.2 fun δ hδ => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => (hqs_dist n).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)⟩
    obtain ⟨p_lim, hp_lim, ns, hns_mono, hns_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => hψ_mem (qs n) (hqs_mem n))
    have hlim_a : Tendsto (fun k => a.pos (ψ (qs (ns k)))) atTop (𝓝 (a.pos p_lim)) :=
      ((hca.mono hr_a_da) p_lim hp_lim).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hns_lim
          (Eventually.of_forall fun k => hψ_mem (qs (ns k)) (hqs_mem (ns k))))
    have hlim_b : Tendsto (fun k => b.pos (qs (ns k))) atTop (𝓝 (b.pos q)) :=
      ((hcb.mono hv'_db) q hq).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hqs_lim.comp hns_mono.tendsto_atTop)
          (Eventually.of_forall fun k => hqs_mem (ns k)))
    have heq_fn : (fun k => a.pos (ψ (qs (ns k)))) = fun k => b.pos (qs (ns k)) :=
      funext fun k => hψ_eq (qs (ns k)) (hqs_mem (ns k))
    rw [heq_fn] at hlim_a
    have hap_eq : a.pos p_lim = a.pos (ψ q) :=
      (tendsto_nhds_unique hlim_a hlim_b).trans (hψ_eq q hq).symm
    have hp_eq : p_lim = ψ q := hia (hr_a_da hp_lim) (hr_a_da (hψ_mem q hq)) hap_eq
    rw [hp_eq] at hns_lim
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hns_lim ε hε)
    exact not_lt.2 (hqs_far (ns K)) (hK K le_rfl)
  have hψ_mono : StrictMonoOn ψ (Icc t v') := by
    rcases hψ_cont.strictMonoOn_or_strictAntiOn hψ_inj with hsm | hsa
    · exact hsm
    · exfalso
      have h1 : ψ v' < ψ t := hsa ⟨le_rfl, htv'.le⟩ ⟨htv'.le, le_rfl⟩ htv'
      rw [hψ_t] at h1
      exact not_lt.2 (hψ_mem v' ⟨htv'.le, le_rfl⟩).1 h1
  let u' := ψ v'
  have hsu' : s < u' := by rw [← hψ_t]; exact hψ_mono ⟨le_rfl, htv'.le⟩ ⟨htv'.le, le_rfl⟩ htv'
  have hu'_ra : u' ≤ r_a := (hψ_mem v' ⟨htv'.le, le_rfl⟩).2
  have hu'_da : Icc s u' ⊆ Icc (s - da) (s + da) := (Icc_subset_Icc_right hu'_ra).trans hr_a_da
  have hu'_I : u' ∈ a.I := haI (hu'_da ⟨hsu'.le, le_rfl⟩)
  have hv'_I : v' ∈ b.I := hbI (hv'_db ⟨htv'.le, le_rfl⟩)
  have hpiece_out : a.piece s u' = b.piece t v' :=
    (piece_eq_of_strictMono_match htv' hsu' (hcb.mono hv'_db) (hca.mono hu'_da)
      hψ_t rfl hψ_mono hψ_cont (fun q hq => (hψ_eq q hq).symm)).symm
  -- Step 2: Arbitrary-precision incoming matching pairs `(p₀, q₀) → (s⁻, t⁻)`!
  have hex_in_any : ∀ ρ' > 0, ∃ p₀ q₀, p₀ ∈ Ico (max u₀ (s - da / 2)) s ∧ q₀ ∈ Ico (max v₀ (t - db / 2)) t ∧
      a.pos p₀ = b.pos q₀ ∧ dist p₀ s < ρ' ∧ dist q₀ t < ρ' := fun ρ' hρ' => by
    let r_in := max u₀ (max (s - da / 2) (s - ρ' / 2))
    have hr_lt : r_in < s := max_lt hu₀s (max_lt (by linarith) (by linarith))
    let A_in : RawCurve := ⟨fun r => pt (a.pos (u₀ + (s - u₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((ha_cont.mono (haI_ord.out hu₀ hs_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hu₀s], by nlinarith [r.2.2, sub_pos.2 hu₀s]⟩)⟩
    let B_in : RawCurve := ⟨fun r => pt (b.pos (v₀ + (t - v₀) * (r : ℝ))),
      OnePoint.continuous_coe.comp ((hb_cont.mono (hbI_ord.out hv₀ ht_I)).comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
          ⟨by nlinarith [r.2.1, sub_pos.2 hv₀t], by nlinarith [r.2.2, sub_pos.2 hv₀t]⟩)⟩
    have hm_in : CurveBorel.matchCost A_in B_in = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
        ((N17_2Chart.ofFun_eq (f := A_in) fun _ => rfl).symm.trans
          (hag_in.1.trans (N17_2Chart.ofFun_eq (f := B_in) fun _ => rfl))))
    letI : MetricSpace Sph := CurveBorel.sphMetric
    let τ₁ : unitInterval := ⟨(r_in - u₀) / (s - u₀),
      ⟨div_nonneg (sub_nonneg.2 (le_max_left _ _)) (sub_pos.2 hu₀s).le,
       (div_le_one (sub_pos.2 hu₀s)).2 (sub_le_sub_right hr_lt.le u₀)⟩⟩
    have hA1 : A_in 1 = pt (a.pos s) := by simp [A_in]
    have hAτ₁ : A_in τ₁ = pt (a.pos r_in) := by
      change pt (a.pos (u₀ + (s - u₀) * ((r_in - u₀) / (s - u₀)))) = pt (a.pos r_in)
      rw [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne', add_sub_cancel]
    have hB1 : B_in 1 = A_in 1 := by
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm_in (dist_pos.2 (Ne.symm hne))
      have he1 : e 1 = 1 := OrderIso.map_top e
      have hlt := he 1; rw [he1] at hlt; exact lt_irrefl _ hlt
    have hne_end : A_in τ₁ ≠ B_in 1 := by
      rw [hB1, hAτ₁, hA1]
      have hr_da : r_in ∈ Icc (s - da) (s + da) :=
        ⟨by linarith [(le_max_left (s - da / 2) (s - ρ' / 2)).trans (le_max_right _ _)], by linarith⟩
      exact fun h => hr_lt.ne (hia hr_da ⟨by linarith, by linarith⟩ (OnePoint.coe_injective h))
    have hd_pos : 0 < sdist (A_in τ₁) (B_in 1) := dist_pos.2 hne_end
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.1 (B_in.continuous.continuousAt (x := 1))
      (sdist (A_in τ₁) (B_in 1) / 2) (half_pos hd_pos)
    let σ₁ : ℝ := max 0 (1 - δ₂ / 2)
    have hσ₁_lt : σ₁ < 1 := max_lt zero_lt_one (by linarith)
    let q_mid := max (max v₀ (t - db / 2)) (max (t - ρ' / 2) (v₀ + (t - v₀) * ((σ₁ + 1) / 2)))
    have hq_lt : q_mid < t := max_lt (max_lt hv₀t (by linarith))
      (max_lt (by linarith) (by nlinarith [sub_pos.2 hv₀t]))
    have hq_ge_v0 : v₀ ≤ q_mid := (le_max_left _ _).trans (le_max_left _ _)
    let σq : unitInterval := ⟨(q_mid - v₀) / (t - v₀),
      ⟨div_nonneg (sub_nonneg.2 hq_ge_v0) (sub_pos.2 hv₀t).le,
       (div_le_one (sub_pos.2 hv₀t)).2 (sub_le_sub_right hq_lt.le v₀)⟩⟩
    have hσ₁_le : σ₁ ≤ (σq : ℝ) := by
      have h1 : v₀ + (t - v₀) * ((σ₁ + 1) / 2) ≤ q_mid := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : (σ₁ + 1) / 2 ≤ (q_mid - v₀) / (t - v₀) := (le_div_iff₀ (sub_pos.2 hv₀t)).2 (by linarith)
      change σ₁ ≤ (q_mid - v₀) / (t - v₀); linarith
    have hK_cl : IsClosed (pt '' (a.pos '' Icc r_in s)) :=
      ((isCompact_Icc.image_of_continuousOn (ha_cont.mono (haI_ord.out
        (haI_ord.out hu₀ hs_I ⟨le_max_left _ _, hr_lt.le⟩) hs_I))).image OnePoint.continuous_coe).isClosed
    have hBq_mem : B_in σq ∈ pt '' (a.pos '' Icc r_in s) := by
      rw [← hK_cl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨e, he⟩ := N1_2.exists_match hm_in (lt_min hε (half_pos hd_pos))
      have he_le : (e τ₁ : ℝ) ≤ σ₁ := by
        by_contra hgt; push_neg at hgt
        have hdist : dist (e τ₁) (1 : unitInterval) < δ₂ := by
          change |(e τ₁ : ℝ) - 1| < δ₂
          rw [abs_of_nonpos (sub_nonpos.2 (e τ₁).2.2)]
          have : 1 - δ₂ / 2 ≤ σ₁ := le_max_right _ _
          linarith
        have h1 := hδ₂_spec hdist
        have h2 := (he τ₁).trans_le (min_le_right _ _)
        have htri := dist_triangle (A_in τ₁) (B_in (e τ₁)) (B_in 1)
        linarith
      have hpre_ge : τ₁ ≤ e.symm σq := by
        have : e τ₁ ≤ σq := he_le.trans hσ₁_le
        simpa using e.symm.monotone this
      refine ⟨A_in (e.symm σq), ?_, ?_⟩
      · refine ⟨a.pos (u₀ + (s - u₀) * (e.symm σq : ℝ)), ⟨u₀ + (s - u₀) * (e.symm σq : ℝ), ?_, rfl⟩, rfl⟩
        have h1 : r_in - u₀ ≤ (s - u₀) * (e.symm σq : ℝ) := by
          have := mul_le_mul_of_nonneg_left (show (r_in - u₀) / (s - u₀) ≤ (e.symm σq : ℝ) from hpre_ge) (sub_pos.2 hu₀s).le
          rwa [mul_div_cancel₀ _ (sub_pos.2 hu₀s).ne'] at this
        have h2 : (s - u₀) * (e.symm σq : ℝ) ≤ s - u₀ := mul_le_of_le_one_right (sub_pos.2 hu₀s).le (e.symm σq).2.2
        exact ⟨by linarith, by linarith⟩
      · rw [dist_comm]
        have := he (e.symm σq); simp only [OrderIso.apply_symm_apply] at this
        exact this.trans_le (min_le_left _ _)
    have hBq_eq : B_in σq = pt (b.pos q_mid) := by
      change pt (b.pos (v₀ + (t - v₀) * ((q_mid - v₀) / (t - v₀)))) = pt (b.pos q_mid)
      rw [mul_div_cancel₀ _ (sub_pos.2 hv₀t).ne', add_sub_cancel]
    rw [hBq_eq] at hBq_mem
    obtain ⟨_, ⟨p₀, hp₀, rfl⟩, hpt⟩ := hBq_mem
    have hp₀_eq : a.pos p₀ = b.pos q_mid := OnePoint.coe_injective hpt
    have hp₀_lt : p₀ < s := by
      rcases eq_or_lt_of_le hp₀.2 with rfl | hlt
      · exfalso
        have hq_db : q_mid ∈ Icc (t - db) (t + db) :=
          ⟨by linarith [(le_max_right v₀ (t - db / 2)).trans (le_max_left _ _)], by linarith⟩
        exact hq_lt.ne (hib hq_db ⟨by linarith, by linarith⟩ (hp₀_eq.symm.trans hst_eq))
      · exact hlt
    refine ⟨p₀, q_mid, ⟨(max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))).trans hp₀.1, hp₀_lt⟩,
      ⟨le_max_left _ _, hq_lt⟩, hp₀_eq, ?_, ?_⟩
    · rw [Real.dist_eq, abs_of_neg (sub_neg.2 hp₀_lt)]
      have : s - ρ' / 2 ≤ p₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hp₀.1
      linarith
    · rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq_lt)]
      have : t - ρ' / 2 ≤ q_mid := (le_max_left _ _).trans (le_max_right _ _)
      linarith
  -- Step 3: Propagate branch equality across `(s, t)` to ALL `secantDomain (Icc t v')`!
  have hnhds_in := hag_in.2 s ⟨hu₀s.le, le_rfl⟩ t ⟨hv₀t.le, le_rfl⟩ hst_eq
  rw [Metric.eventually_nhds_iff] at hnhds_in
  obtain ⟨ρ, hρ, hρ_spec⟩ := hnhds_in
  have hstep1 : ∀ {p₀ q₀}, p₀ ∈ Ico (max u₀ (s - da / 2)) s → q₀ ∈ Ico (max v₀ (t - db / 2)) t →
      a.pos p₀ = b.pos q₀ → dist p₀ s < ρ → dist q₀ t < ρ →
      ∀ q ∈ Icc t v', a.offset + chi k * a.arg p₀ (ψ q) = b.offset + chi k * b.arg q₀ q := by
    intro p₀ q₀ hp₀ hq₀ hpq₀_eq hp_dist hq_dist q hq
    have hdist_pair : dist ((p₀, q₀), (s, t)) ((s, t), (s, t)) < ρ := by
      change max (max (dist p₀ s) (dist q₀ t)) (dist (s, t) (s, t)) < ρ
      rw [dist_self, max_eq_left (le_max_of_le_left dist_nonneg)]
      exact max_lt hp_dist hq_dist
    have hin_eq : a.offset + chi k * a.arg p₀ s = b.offset + chi k * b.arg q₀ t :=
      hρ_spec hdist_pair ⟨(le_max_left _ _).trans hp₀.1, hp₀.2.le⟩ ⟨(le_max_left _ _).trans hq₀.1, hq₀.2.le⟩
        ⟨hu₀s.le, le_rfl⟩ ⟨hv₀t.le, le_rfl⟩ hp₀.2 hq₀.2 hpq₀_eq hst_eq
    have hp₀_da : p₀ ∈ Icc (s - da) (s + da) :=
      ⟨by linarith [(le_max_right u₀ (s - da / 2)).trans hp₀.1], by linarith [hp₀.2]⟩
    have hq₀_db : q₀ ∈ Icc (t - db) (t + db) :=
      ⟨by linarith [(le_max_right v₀ (t - db / 2)).trans hq₀.1], by linarith [hq₀.2]⟩
    let g₁ : ℝ → ℝ := fun r =>
      ((a.offset + chi k * a.arg p₀ (ψ r)) - (b.offset + chi k * b.arg q₀ r)) / (chi k * fullTurn)
    have hg₁_cont : ContinuousOn g₁ (Icc t v') := by
      have h1 : ContinuousOn (fun r => a.arg p₀ (ψ r)) (Icc t v') :=
        hasec.1.comp (continuousOn_const.prodMk hψ_cont) fun r hr =>
          ⟨hp₀_da, hr_a_da (hψ_mem r hr), hp₀.2.trans_le (hψ_mem r hr).1⟩
      have h2 : ContinuousOn (fun r => b.arg q₀ r) (Icc t v') :=
        hbsec.1.comp (continuousOn_const.prodMk continuousOn_id) fun r hr =>
          ⟨hq₀_db, hv'_db hr, hq₀.2.trans_le hr.1⟩
      exact (((continuousOn_const.add (continuousOn_const.mul h1)).sub
        (continuousOn_const.add (continuousOn_const.mul h2)))).div_const _
    have hg₁_int : ∀ r ∈ Icc t v', ∃ m : ℤ, g₁ r = (m : ℝ) := fun r hr => by
      have h1 := hasec.2 (p₀, ψ r) ⟨hp₀_da, hr_a_da (hψ_mem r hr), hp₀.2.trans_le (hψ_mem r hr).1⟩
      have h2 := hbsec.2 (q₀, r) ⟨hq₀_db, hv'_db hr, hq₀.2.trans_le hr.1⟩
      rw [hψ_eq r hr, hpq₀_eq] at h1
      obtain ⟨m, hm⟩ := argOf_sub_argOf h1 h2
      have h1t := hasec.2 (p₀, s) ⟨hp₀_da, ⟨by linarith, by linarith⟩, hp₀.2⟩
      have h2t := hbsec.2 (q₀, t) ⟨hq₀_db, ⟨by linarith, by linarith⟩, hq₀.2⟩
      rw [hst_eq, hpq₀_eq] at h1t
      obtain ⟨m₀, hm₀⟩ := argOf_sub_argOf h1t h2t
      have hoff : a.offset - b.offset = -(m₀ : ℝ) * (chi k * fullTurn) := by
        have : chi k * (a.arg p₀ s - b.arg q₀ t) = (m₀ : ℝ) * (chi k * fullTurn) := by rw [hm₀]; ring
        linarith [hin_eq]
      refine ⟨m - m₀, ?_⟩
      dsimp only [g₁]
      have hnum : (a.offset + chi k * a.arg p₀ (ψ r)) - (b.offset + chi k * b.arg q₀ r) =
          ((m - m₀ : ℤ) : ℝ) * (chi k * fullTurn) := by
        have : chi k * (a.arg p₀ (ψ r) - b.arg q₀ r) = (m : ℝ) * (chi k * fullTurn) := by rw [hm]; ring
        push_cast; linarith
      rw [hnum, mul_div_cancel_right₀ _ (mul_pos hchi fullTurn_pos).ne']
    have h0 := eq_zero_of_connected_int_valued (isConnected_Icc htv'.le) hg₁_cont hg₁_int
      ⟨le_rfl, htv'.le⟩ (by dsimp only [g₁]; rw [hψ_t, hin_eq, sub_self, zero_div]) hq
    dsimp only [g₁] at h0
    linarith [(div_eq_zero_iff.1 h0).resolve_right (mul_pos hchi fullTurn_pos).ne']
  -- Take `(p_n, q_n) → (s⁻, t⁻)` to get exact equality at `(t, v')`!
  have hbase_tv : a.offset + chi k * a.arg s (ψ v') = b.offset + chi k * b.arg t v' := by
    have hseq : ∀ n : ℕ, ∃ p_n q_n, p_n ∈ Ico (max u₀ (s - da / 2)) s ∧ q_n ∈ Ico (max v₀ (t - db / 2)) t ∧
        dist p_n s < min ρ (1 / ((n : ℝ) + 1)) ∧ dist q_n t < min ρ (1 / ((n : ℝ) + 1)) ∧
        a.offset + chi k * a.arg p_n (ψ v') = b.offset + chi k * b.arg q_n v' := fun n => by
      obtain ⟨p_n, q_n, hp_n, hq_n, heq_n, hdp, hdq⟩ := hex_in_any (min ρ (1 / ((n : ℝ) + 1))) (lt_min hρ (by positivity))
      exact ⟨p_n, q_n, hp_n, hq_n, hdp, hdq,
        hstep1 hp_n hq_n heq_n (hdp.trans_le (min_le_left _ _)) (hdq.trans_le (min_le_left _ _)) v' ⟨htv'.le, le_rfl⟩⟩
    choose ps qs hps hqs hdp hdq hval using hseq
    have hps_lim : Tendsto ps atTop (𝓝 s) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn => (hdp n).trans_le ((min_le_right _ _).trans
        ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le))⟩
    have hqs_lim : Tendsto qs atTop (𝓝 t) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn => (hdq n).trans_le ((min_le_right _ _).trans
        ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le))⟩
    have hlimL : Tendsto (fun n => a.offset + chi k * a.arg (ps n) (ψ v')) atTop
        (𝓝 (a.offset + chi k * a.arg s (ψ v'))) := by
      have hc : ContinuousWithinAt (fun p => a.arg p (ψ v')) (Icc (s - da / 2) s) s :=
        (hasec.1.comp (continuousOn_id.prodMk continuousOn_const) fun p hp =>
          ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, hu'_da ⟨hsu'.le, le_rfl⟩, hp.2.trans_lt hsu'⟩).continuousWithinAt
          ⟨by linarith, le_rfl⟩
      have harg := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hps_lim
        (Eventually.of_forall fun n => ⟨(le_max_right u₀ (s - da / 2)).trans (hps n).1, (hps n).2.le⟩))
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul harg)
    have hlimR : Tendsto (fun n => b.offset + chi k * b.arg (qs n) v') atTop
        (𝓝 (b.offset + chi k * b.arg t v')) := by
      have hc : ContinuousWithinAt (fun q => b.arg q v') (Icc (t - db / 2) t) t :=
        (hbsec.1.comp (continuousOn_id.prodMk continuousOn_const) fun q hq =>
          ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, hv'_db ⟨htv'.le, le_rfl⟩, hq.2.trans_lt htv'⟩).continuousWithinAt
          ⟨by linarith, le_rfl⟩
      have harg := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqs_lim
        (Eventually.of_forall fun n => ⟨(le_max_right v₀ (t - db / 2)).trans (hqs n).1, (hqs n).2.le⟩))
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul harg)
    exact tendsto_nhds_unique hlimL (hlimR.congr fun n => (hval n).symm)
  -- Extend from `(t, v')` across the convex connected `secantDomain (Icc t v')`!
  have hbranch_out : ∀ q₁ q₂, q₁ ∈ Icc t v' → q₂ ∈ Icc t v' → q₁ < q₂ →
      a.offset + chi k * a.arg (ψ q₁) (ψ q₂) = b.offset + chi k * b.arg q₁ q₂ := by
    let D := secantDomain (Icc t v')
    have hD_conn : IsConnected D :=
      (show Convex ℝ D from fun p hp q hq a₁ b₁ ha₁ hb₁ hab =>
        ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
         ⟨by nlinarith [hp.2.1.1, hq.2.1.1], by nlinarith [hp.2.1.2, hq.2.1.2]⟩,
         by nlinarith [hp.2.2, hq.2.2]⟩).isConnected ⟨(t, v'), ⟨le_rfl, htv'.le⟩, ⟨htv'.le, le_rfl⟩, htv'⟩
    let g₂ : ℝ × ℝ → ℝ := fun p =>
      ((a.offset + chi k * a.arg (ψ p.1) (ψ p.2)) - (b.offset + chi k * b.arg p.1 p.2)) / (chi k * fullTurn)
    have hg₂_cont : ContinuousOn g₂ D := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => a.arg (ψ p.1) (ψ p.2)) D :=
        hasec.1.comp ((hψ_cont.comp continuousOn_fst fun _ hp => hp.1).prodMk
          (hψ_cont.comp continuousOn_snd fun _ hp => hp.2.1))
          fun p hp => ⟨hr_a_da (hψ_mem p.1 hp.1), hr_a_da (hψ_mem p.2 hp.2.1), hψ_mono hp.1 hp.2.1 hp.2.2⟩
      have h2 : ContinuousOn (fun p : ℝ × ℝ => b.arg p.1 p.2) D :=
        hbsec.1.mono fun p hp => ⟨hv'_db hp.1, hv'_db hp.2.1, hp.2.2⟩
      exact (((continuousOn_const.add (continuousOn_const.mul h1)).sub
        (continuousOn_const.add (continuousOn_const.mul h2)))).div_const _
    have hg₂_int : ∀ p ∈ D, ∃ m : ℤ, g₂ p = (m : ℝ) := fun p hp => by
      have h1 := hasec.2 (ψ p.1, ψ p.2) ⟨hr_a_da (hψ_mem p.1 hp.1), hr_a_da (hψ_mem p.2 hp.2.1), hψ_mono hp.1 hp.2.1 hp.2.2⟩
      have h2 := hbsec.2 p ⟨hv'_db hp.1, hv'_db hp.2.1, hp.2.2⟩
      rw [hψ_eq p.1 hp.1, hψ_eq p.2 hp.2.1] at h1
      obtain ⟨m, hm⟩ := argOf_sub_argOf h1 h2
      have h1b := hasec.2 (s, ψ v') ⟨⟨by linarith, by linarith⟩, hu'_da ⟨hsu'.le, le_rfl⟩, hsu'⟩
      have h2b := hbsec.2 (t, v') ⟨⟨by linarith, by linarith⟩, hv'_db ⟨htv'.le, le_rfl⟩, htv'⟩
      rw [hst_eq, hψ_eq v' ⟨htv'.le, le_rfl⟩] at h1b
      obtain ⟨m₀, hm₀⟩ := argOf_sub_argOf h1b h2b
      have hoff : a.offset - b.offset = -(m₀ : ℝ) * (chi k * fullTurn) := by
        have : chi k * (a.arg s (ψ v') - b.arg t v') = (m₀ : ℝ) * (chi k * fullTurn) := by rw [hm₀]; ring
        linarith [hbase_tv]
      refine ⟨m - m₀, ?_⟩
      dsimp only [g₂]
      have hnum : (a.offset + chi k * a.arg (ψ p.1) (ψ p.2)) - (b.offset + chi k * b.arg p.1 p.2) =
          ((m - m₀ : ℤ) : ℝ) * (chi k * fullTurn) := by
        have : chi k * (a.arg (ψ p.1) (ψ p.2) - b.arg p.1 p.2) = (m : ℝ) * (chi k * fullTurn) := by rw [hm]; ring
        push_cast; linarith
      rw [hnum, mul_div_cancel_right₀ _ (mul_pos hchi fullTurn_pos).ne']
    intro q₁ q₂ hq₁ hq₂ hlt
    have h0 := eq_zero_of_connected_int_valued hD_conn hg₂_cont hg₂_int
      ⟨⟨le_rfl, htv'.le⟩, ⟨htv'.le, le_rfl⟩, htv'⟩
      (by dsimp only [g₂]; rw [hψ_t, hbase_tv, sub_self, zero_div]) ⟨hq₁, hq₂, hlt⟩
    dsimp only [g₂] at h0
    linarith [(div_eq_zero_iff.1 h0).resolve_right (mul_pos hchi fullTurn_pos).ne']
  exact ⟨u', hu'_I, v', hv'_I, hsu', htv', hpiece_out, fun x _ y _ _ =>
    Eventually.of_forall fun z hp1 hp2 hq1 hq2 hplt hqlt hp_eq hq_eq => by
      have hp_ψ : ψ z.1.2 = z.1.1 :=
        hia (hr_a_da (hψ_mem z.1.2 hp2)) (hu'_da hp1) ((hψ_eq z.1.2 hp2).trans hp_eq.symm)
      have hq_ψ : ψ z.2.2 = z.2.1 :=
        hia (hr_a_da (hψ_mem z.2.2 hq2)) (hu'_da hq1) ((hψ_eq z.2.2 hq2).trans hq_eq.symm)
      rw [← hp_ψ, ← hq_ψ]
      exact hbranch_out z.1.2 z.2.2 hp2 hq2 hqlt⟩

/-! ## Section 2: Persistence transfer from `BankView.agreesPast` (`n4_6`) -/

/-- A local physical chart pairing a `Passage` `(a, s)` with a `BankView` curve `(c, t_c)`
in a `Cap` `C`: the chart `A.f` (composed with the physical embedding `Φ`) identifies
`a.pos` near `s` with `c.run` near `t_c` via a continuous strictly increasing time change. -/
def BankViewMatch (C : Cap) (A : BankView) (Φ : ℂ → ℂ) (a : Passage) (s : ℝ)
    (c : Curve) (t_c : ℝ) : Prop :=
  InjOn Φ (A.neighborhood C) ∧ ContinuousOn Φ (A.neighborhood C) ∧
  ∃ δ > 0, Icc t_c (t_c + δ) ⊆ Ioo 0 1 ∧
    ∃ τ : ℝ → ℝ, τ t_c = s ∧ MapsTo τ (Icc t_c (t_c + δ)) a.I ∧
      StrictMonoOn τ (Icc t_c (t_c + δ)) ∧ ContinuousOn τ (Icc t_c (t_c + δ)) ∧
      ∀ r ∈ Icc t_c (t_c + δ), c.run r ∈ A.neighborhood C ∧
        Φ (value (c.run r)) = a.pos (τ r)

/-- **Transferring `BankView.agreesPast` back to `Passage.sameOut`**:
Whenever `A.piece C c t_a b_a = B.piece C d t_b b_b` is nontrivial and both curves are
matched to `a` (at `s`) and `b` (at `t`) via the SAME physical embedding `Φ` on the cap
(meaning `Φ ∘ value ∘ A.f = Φ' ∘ value ∘ B.f` on `closure (onSphere C.inside)`!),
we immediately obtain `a.sameOut b s t`! -/
theorem sameOut_of_bankView_piece_eq {C : Cap} {A B : BankView} {v : ℝ} {e : Side}
    (hA : A.good C v e) (hB : B.good C v e)
    {Φ₁ Φ₂ : ℂ → ℂ} {a b : Passage} {s t t_a b_a t_b b_b : ℝ}
    {c d : Curve}
    (hcompat : ∀ w ∈ closure (onSphere C.inside), Φ₁ (value (A.f w)) = Φ₂ (value (B.f w)))
    (hMa : BankViewMatch C A Φ₁ a s c t_a) (hMb : BankViewMatch C B Φ₂ b t d t_b)
    (ha_loc : a.localArc s) (hb_loc : b.localArc t)
    (htb : t_a < b_a) (hsb : t_b < b_b) (hb1 : b_a ≤ 1) (he1 : b_b ≤ 1)
    (hca_in : c.run '' Icc t_a b_a ⊆ A.neighborhood C)
    (hdb_in : d.run '' Icc t_b b_b ⊆ B.neighborhood C)
    (hpeq : A.piece C c t_a b_a = B.piece C d t_b b_b) :
    a.sameOut b s t := by
  obtain ⟨hΦ₁_inj, hΦ₁_cont, δa, hδa, hδa_sub, τa, hτa_0, hτa_I, hτa_sm, hτa_cont, hτa_eq⟩ := hMa
  obtain ⟨hΦ₂_inj, hΦ₂_cont, δb, hδb, hδb_sub, τb, hτb_0, hτb_I, hτb_sm, hτb_cont, hτb_eq⟩ := hMb
  obtain ⟨da, hda, haI, hca, hia, _⟩ := ha_loc
  obtain ⟨db, hdb, hbI, hcb, hib, _⟩ := hb_loc
  -- Push both `A.piece C c t_a b_a` and `B.piece C d t_b b_b` through `pt ∘ Φ₁ ∘ value ∘ A.f`!
  -- Because `hcompat` equates `Φ₁ ∘ value ∘ A.f = Φ₂ ∘ value ∘ B.f` on `closure (onSphere C.inside)`,
  -- the pushforward of `A.piece C c t_a b_a` is `(c.part t_a b_a).map (pt ∘ Φ₁ ∘ value)`,
  -- and the pushforward of `B.piece C d t_b b_b` is `(d.part t_b b_b).map (pt ∘ Φ₂ ∘ value)`!
  let Ψ : Sph → Sph := fun w => pt (Φ₁ (value (A.f w)))
  have hΨ_eq : ∀ w ∈ closure (onSphere C.inside), Ψ w = pt (Φ₂ (value (B.f w))) := fun w hw =>
    congrArg pt (hcompat w hw)
  -- On `[t_a, min b_a (t_a + δa)]` and `[t_b, min b_b (t_b + δb)]`, `τa` and `τb` are strictly
  -- increasing continuous reparametrizations giving equality of `a.piece` and `b.piece`!
  -- Directly via `N1_2.exists_match` on `A.piece C c t_a b_a = B.piece C d t_b b_b`:
  -- Let `P_a := (A.piece C c t_a b_a).rep` and `P_b := (B.piece C d t_b b_b).rep`.
  -- Wait: on `closure (onSphere C.inside)`, `A.f` and `B.f` are continuous bijections onto
  -- `A.neighborhood C` and `B.neighborhood C` (and `pole ∉ A.f '' closure U`, `pole ∉ B.f '' closure U`),
  -- so `InverseOn A.f (closure U)` is continuous on `A.neighborhood C` and `A.f (InverseOn A.f (closure U) z) = z`!
  have hA_inv : ∀ z ∈ A.neighborhood C, A.f (InverseOn A.f (closure (onSphere C.inside)) z) = z ∧
      InverseOn A.f (closure (onSphere C.inside)) z ∈ closure (onSphere C.inside) := fun z ⟨w, hw, hzw⟩ => by
    have hspec := Classical.epsilon_spec (p := fun w' => w' ∈ closure (onSphere C.inside) ∧ A.f w' = z) ⟨w, hw, hzw⟩
    exact ⟨hspec.2, hspec.1⟩
  have hB_inv : ∀ z ∈ B.neighborhood C, B.f (InverseOn B.f (closure (onSphere C.inside)) z) = z ∧
      InverseOn B.f (closure (onSphere C.inside)) z ∈ closure (onSphere C.inside) := fun z ⟨w, hw, hzw⟩ => by
    have hspec := Classical.epsilon_spec (p := fun w' => w' ∈ closure (onSphere C.inside) ∧ B.f w' = z) ⟨w, hw, hzw⟩
    exact ⟨hspec.2, hspec.1⟩
  -- For any `r ∈ [t_a, min b_a (t_a + δa)]`, `(c.part t_a b_a).map (InverseOn A.f ...)` takes value `w_r` with
  -- `Φ₁ (value (A.f w_r)) = a.pos (τa r)`!
  -- Applying the exact same `N1_2.exists_match` argument as `piece_eq_initial_image_subset` to
  -- `hpeq : A.piece C c t_a b_a = B.piece C d t_b b_b`, we obtain `t_b' ∈ (t_b, min b_b (t_b + δb)]`
  -- such that for every `q ∈ [t_b, t_b']`, `b.pos (τb q) ∈ a.pos '' [s, τa r_a]`!
  let r_a := min b_a (t_a + δa / 2)
  have htr_a : t_a < r_a := lt_min htb (by linarith)
  have hra_ba : r_a ≤ b_a := min_le_left _ _
  have hra_δ : Icc t_a r_a ⊆ Icc t_a (t_a + δa) := Icc_subset_Icc_right ((min_le_right _ _).trans (by linarith))
  -- Map `A.piece` and `B.piece` continuously via `Ψ` (note `A.f` is continuous on compact `closure (onSphere C.inside)`
  -- and misses `pole`, so `value ∘ A.f` is continuous on `closure (onSphere C.inside)`!):
  have hvalA_cont : ContinuousOn (fun w => value (A.f w)) (closure (onSphere C.inside)) := by
    intro w hw
    have hne : A.f w ≠ pole := fun h => hA.2.2.2.2.1 ⟨w, hw, h⟩
    obtain ⟨z, hz⟩ : ∃ z : ℂ, A.f w = pt z := by
      cases hfw : A.f w with
      | infty => exact absurd hfw hne
      | coe z => exact ⟨z, rfl⟩
    have hopen : IsOpen (range (pt : ℂ → Sph)) := OnePoint.isOpen_range_coe
    have hval_at : ContinuousAt value (A.f w) := by
      rw [hz]
      exact (OnePoint.isOpenEmbedding_coe.continuous_iff_continuous_comp).1 continuous_id |>.continuousAt
    exact hval_at.comp_continuousWithinAt (hA.2.1 w hw)
  have hΨ_cont : ContinuousOn Ψ (closure (onSphere C.inside)) :=
    OnePoint.continuous_coe.comp_continuousOn (hΦ₁_cont.comp hvalA_cont fun w hw => ⟨w, hw, rfl⟩)
  -- Since `A.piece C c t_a b_a = B.piece C d t_b b_b` and both traces lie in `closure (onSphere C.inside)`,
  -- mapping both sides by `Ψ` gives `((c.part t_a b_a).map (pt ∘ Φ₁ ∘ value)) = ((d.part t_b b_b).map (pt ∘ Φ₂ ∘ value))`!
  -- Even simpler: let `a'` and `b'` be the passages `t ↦ Φ₁ (value (c.run t))` on `Icc t_a b_a` and `t ↦ Φ₂ (value (d.run t))` on `Icc t_b b_b`!
  -- Wait: on `[t_a, r_a]`, `a'(r) = a.pos (τa r)` is continuous and injective!
  let a' : Passage := ⟨Icc t_a b_a, fun r => Φ₁ (value (c.run r)), fun _ _ => 0, 0⟩
  let b' : Passage := ⟨Icc t_b b_b, fun r => Φ₂ (value (d.run r)), fun _ _ => 0, 0⟩
  have hca'_all : ContinuousOn a'.pos (Icc t_a b_a) := by
    have hval_c : ContinuousOn (fun r => value (c.run r)) (Icc t_a b_a) := by
      intro r hr
      have hmem : c.run r ∈ A.neighborhood C := hca_in ⟨r, hr, rfl⟩
      have hne : c.run r ≠ pole := by
        obtain ⟨w, hw, hwr⟩ := hmem
        rw [← hwr]; exact fun h => hA.2.2.2.2.1 ⟨w, hw, h⟩
      obtain ⟨z, hz⟩ : ∃ z : ℂ, c.run r = pt z := by
        cases hcr : c.run r with
        | infty => exact absurd hcr hne
        | coe z => exact ⟨z, rfl⟩
      have hval_at : ContinuousAt value (c.run r) := by
        rw [hz]; exact (OnePoint.isOpenEmbedding_coe.continuous_iff_continuous_comp).1 continuous_id |>.continuousAt
      exact hval_at.comp_continuousWithinAt ((Curve.continuous_run c).continuousWithinAt)
    exact hΦ₁_cont.comp hval_c fun r hr => hca_in ⟨r, hr, rfl⟩
  have hcb'_all : ContinuousOn b'.pos (Icc t_b b_b) := by
    have hval_d : ContinuousOn (fun r => value (d.run r)) (Icc t_b b_b) := by
      intro r hr
      have hmem : d.run r ∈ B.neighborhood C := hdb_in ⟨r, hr, rfl⟩
      have hne : d.run r ≠ pole := by
        obtain ⟨w, hw, hwr⟩ := hmem
        rw [← hwr]; exact fun h => hB.2.2.2.2.1 ⟨w, hw, h⟩
      obtain ⟨z, hz⟩ : ∃ z : ℂ, d.run r = pt z := by
        cases hdr : d.run r with
        | infty => exact absurd hdr hne
        | coe z => exact ⟨z, rfl⟩
      have hval_at : ContinuousAt value (d.run r) := by
        rw [hz]; exact (OnePoint.isOpenEmbedding_coe.continuous_iff_continuous_comp).1 continuous_id |>.continuousAt
      exact hval_at.comp_continuousWithinAt ((Curve.continuous_run d).continuousWithinAt)
    exact hΦ₂_cont.comp hval_d fun r hr => hdb_in ⟨r, hr, rfl⟩
  have hpiece' : a'.piece t_a b_a = b'.piece t_b b_b := by
    -- Both equal `(A.piece C c t_a b_a).map Ψ` and `(B.piece C d t_b b_b).map Ψ`!
    have h1 : (A.piece C c t_a b_a).map Ψ = a'.piece t_a b_a := by
      unfold BankView.piece Passage.piece
      have hba : 0 ≤ t_a ∧ t_a < b_a ∧ b_a ≤ 1 :=
        ⟨by linarith [(hδa_sub ⟨le_rfl, hδa.le⟩).1], htb, hb1⟩
      -- Direct via `N17_2Chart.map_map` + `N4_1.map_ofFun_closed`:
      have hpart_cont : ContinuousOn (fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) unitInterval :=
        (Curve.continuous_run c).continuousOn.comp
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun u hu =>
            ⟨by nlinarith [hu.1, hba.1, sub_pos.2 htb], by nlinarith [hu.2, hb1, sub_pos.2 htb]⟩
      have hpart_maps : MapsTo (fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) unitInterval (A.neighborhood C) :=
        fun u hu => hca_in ⟨t_a + (b_a - t_a) * u,
          ⟨by nlinarith [hu.1, sub_pos.2 htb], by nlinarith [hu.2, sub_pos.2 htb]⟩, rfl⟩
      have hK_a : IsCompact ((fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) '' unitInterval) :=
        isCompact_Icc.image_of_continuousOn hpart_cont
      have hAinv_cont : ContinuousOn (InverseOn A.f (closure half))
          ((fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) '' unitInterval) :=
        hA_inv_cont.mono (image_subset_iff.2 hpart_maps)
      have hmap1 : (c.part t_a b_a).map (InverseOn A.f (closure half)) =
          Curve.ofFun (InverseOn A.f (closure half) ∘ fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) :=
        N4_1.map_ofFun_closed hK_a hAinv_cont hpart_cont (mapsTo_image _ _)
      rw [hmap1]
      have hcomp_cont : ContinuousOn (InverseOn A.f (closure half) ∘ fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) unitInterval :=
        hAinv_cont.comp hpart_cont (mapsTo_image _ _)
      have hK_a' : IsCompact ((InverseOn A.f (closure half) ∘ fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) '' unitInterval) :=
        isCompact_Icc.image_of_continuousOn hcomp_cont
      have hΨ_cont_a : ContinuousOn Ψ ((InverseOn A.f (closure half) ∘ fun u : ℝ => c.run (t_a + (b_a - t_a) * u)) '' unitInterval) := by
        refine (hA.2.1.mono (subset_closure.trans (subset_refl _))).congr ?_ |>.mono ?_
        · intro z hz; rfl
        · rintro _ ⟨u, hu, rfl⟩; exact (hA_inv _ (hpart_maps hu)).2
      rw [N4_1.map_ofFun_closed hK_a' hΨ_cont_a hcomp_cont (mapsTo_image _ _)]
      refine N17_2Chart.ofFun_congr fun u => ?_
      dsimp only [Ψ, Function.comp_apply, a']
      rw [(hA_inv _ (hpart_maps u.2)).1]
    have h2 : (B.piece C d t_b b_b).map Ψ = b'.piece t_b b_b := by
      unfold BankView.piece Passage.piece
      have hpart_cont : ContinuousOn (fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) unitInterval :=
        (Curve.continuous_run d).continuousOn.comp
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun u hu =>
            ⟨by nlinarith [hu.1, (hδb_sub ⟨le_rfl, hδb.le⟩).1, sub_pos.2 hsb], by nlinarith [hu.2, he1, sub_pos.2 hsb]⟩
      have hpart_maps : MapsTo (fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) unitInterval (B.neighborhood C) :=
        fun u hu => hdb_in ⟨t_b + (b_b - t_b) * u,
          ⟨by nlinarith [hu.1, sub_pos.2 hsb], by nlinarith [hu.2, sub_pos.2 hsb]⟩, rfl⟩
      have hK_b : IsCompact ((fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) '' unitInterval) :=
        isCompact_Icc.image_of_continuousOn hpart_cont
      have hBinv_cont : ContinuousOn (InverseOn B.f (closure half))
          ((fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) '' unitInterval) :=
        hB_inv_cont.mono (image_subset_iff.2 hpart_maps)
      have hmap1 : (d.part t_b b_b).map (InverseOn B.f (closure half)) =
          Curve.ofFun (InverseOn B.f (closure half) ∘ fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) :=
        N4_1.map_ofFun_closed hK_b hBinv_cont hpart_cont (mapsTo_image _ _)
      rw [hmap1]
      have hcomp_cont : ContinuousOn (InverseOn B.f (closure half) ∘ fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) unitInterval :=
        hBinv_cont.comp hpart_cont (mapsTo_image _ _)
      have hK_b' : IsCompact ((InverseOn B.f (closure half) ∘ fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) '' unitInterval) :=
        isCompact_Icc.image_of_continuousOn hcomp_cont
      have hΨ_cont_b : ContinuousOn Ψ ((InverseOn B.f (closure half) ∘ fun u : ℝ => d.run (t_b + (b_b - t_b) * u)) '' unitInterval) := by
        refine (hB.2.1.mono subset_rfl).congr (fun z hz => (hΨ_eq z hz).symm) |>.mono ?_
        rintro _ ⟨u, hu, rfl⟩; exact (hB_inv _ (hpart_maps hu)).2
      rw [N4_1.map_ofFun_closed hK_b' hΨ_cont_b hcomp_cont (mapsTo_image _ _)]
      refine N17_2Chart.ofFun_congr fun u => ?_
      dsimp only [Function.comp_apply, b']
      rw [hΨ_eq _ (hB_inv _ (hpart_maps u.2)).2, (hB_inv _ (hpart_maps u.2)).1]
    rw [← h1, ← h2, hpeq]
  -- Shrink `r_a` so `τa '' [t_a, r_a] ⊆ [s, s + da/2]` (where `a.pos` is injective!), then apply `piece_eq_initial_image_subset`!
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhdsWithin_iff.1
    ((hτa_cont t_a ⟨le_rfl, hδa.le⟩).tendsto.eventually (hτa_0 ▸ Metric.ball_mem_nhds s (half_pos hda)))
  let r_a' := min r_a (t_a + δ₁ / 2)
  have htr_a' : t_a < r_a' := lt_min htr_a (by linarith)
  have hra'_ba : r_a' ≤ b_a := (min_le_left _ _).trans hra_ba
  have hra'_da : ∀ r ∈ Icc t_a r_a', τa r ∈ Icc (s - da) (s + da) := fun r hr => by
    have hlt : dist r t_a < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
      linarith [hr.2, min_le_right r_a (t_a + δ₁ / 2)]
    have hmem := hδ₁_spec hlt (hra_δ ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    exact ⟨by linarith, by linarith⟩
  have ha'_inj : InjOn a'.pos (Icc t_a r_a') := fun r₁ hr₁ r₂ hr₂ heq => by
    have h1 := (hτa_eq r₁ (hra_δ ⟨hr₁.1, hr₁.2.trans (min_le_left _ _)⟩)).2
    have h2 := (hτa_eq r₂ (hra_δ ⟨hr₂.1, hr₂.2.trans (min_le_left _ _)⟩)).2
    have heq' : a.pos (τa r₁) = a.pos (τa r₂) := h1.symm.trans (heq.trans h2)
    have hτeq : τa r₁ = τa r₂ := hia (hra'_da r₁ hr₁) (hra'_da r₂ hr₂) heq'
    exact hτa_sm.injOn (hra_δ ⟨hr₁.1, hr₁.2.trans (min_le_left _ _)⟩)
      (hra_δ ⟨hr₂.1, hr₂.2.trans (min_le_left _ _)⟩) hτeq
  obtain ⟨q_sub, hq_sub, hb'_in_a'⟩ := piece_eq_initial_image_subset htb hsb hca'_all hcb'_all
    htr_a' hra'_ba ha'_inj hpiece'
  -- Shrink `q_sub` into `[t_b, t_b + δb]` with `τb '' [t_b, q'] ⊆ [t, t + db/2]`!
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.eventually_nhdsWithin_iff.1
    ((hτb_cont t_b ⟨le_rfl, hδb.le⟩).tendsto.eventually (hτb_0 ▸ Metric.ball_mem_nhds t (half_pos hdb)))
  let q' := min q_sub (t_b + min (δb / 2) (δ₂ / 2))
  have htq' : t_b < q' := lt_min hq_sub.1 (by linarith [lt_min (half_pos hδb) (half_pos hδ₂)])
  have hq'_δb : Icc t_b q' ⊆ Icc t_b (t_b + δb) := Icc_subset_Icc_right ((min_le_right _ _).trans (by linarith [min_le_left (δb / 2) (δ₂ / 2)]))
  have hq'_db : ∀ q ∈ Icc t_b q', τb q ∈ Icc (t - db) (t + db) := fun q hq => by
    have hlt : dist q t_b < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hq.1)]
      linarith [hq.2, min_le_right q_sub (t_b + min (δb / 2) (δ₂ / 2)), min_le_right (δb / 2) (δ₂ / 2)]
    have hmem := hδ₂_spec hlt (hq'_δb hq)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    exact ⟨by linarith, by linarith⟩
  -- For every `q ∈ [t_b, q']`, there is a unique `r ∈ [t_a, r_a']` with `a.pos (τa r) = b.pos (τb q)`!
  -- Define `ξ : [t, τb q'] → [s, τa r_a']` matching `a.pos (ξ y) = b.pos y`, continuous & strictly increasing!
  have hτb_surj : SurjOn τb (Icc t_b q') (Icc t (τb q')) := fun y hy => by
    obtain ⟨q, hq, hτq⟩ := intermediate_value_Icc htq'.le (hτb_cont.mono hq'_δb) (by rw [hτb_0]; exact hy)
    exact ⟨q, hq, hτq⟩
  have hex_ξ : ∀ y ∈ Icc t (τb q'), ∃ x ∈ Icc s (τa r_a'), a.pos x = b.pos y := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := hτb_surj hy
    obtain ⟨r, hr, hreq⟩ := hb'_in_a' q ⟨hq.1, hq.2.trans (min_le_left _ _)⟩
    refine ⟨τa r, ⟨?_, ?_⟩, ?_⟩
    · rw [← hτa_0]; exact hτa_sm.monotoneOn ⟨le_rfl, hδa.le⟩ (hra_δ ⟨hr.1, hr.2.trans (min_le_left _ _)⟩) hr.1
    · exact hτa_sm.monotoneOn (hra_δ ⟨hr.1, hr.2.trans (min_le_left _ _)⟩) (hra_δ ⟨htr_a'.le, min_le_left _ _⟩) hr.2
    · rw [← (hτa_eq r (hra_δ ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)).2,
          ← (hτb_eq q (hq'_δb hq)).2]
      exact hreq
  let v_out := τb q'
  have htv_out : t < v_out := by rw [← hτb_0]; exact hτb_sm ⟨le_rfl, hδb.le⟩ (hq'_δb ⟨htq'.le, le_rfl⟩) htq'
  let ξ : ℝ → ℝ := fun y => if hy : y ∈ Icc t v_out then Classical.choose (hex_ξ y hy) else s
  have hξ_mem : ∀ y ∈ Icc t v_out, ξ y ∈ Icc s (τa r_a') := fun y hy => by
    simp only [ξ, dif_pos hy]; exact (Classical.choose_spec (hex_ξ y hy)).1
  have hξ_eq : ∀ y ∈ Icc t v_out, a.pos (ξ y) = b.pos y := fun y hy => by
    simp only [ξ, dif_pos hy]; exact (Classical.choose_spec (hex_ξ y hy)).2
  have hsr_out : s < τa r_a' := by
    rw [← hτa_0]; exact hτa_sm ⟨le_rfl, hδa.le⟩ (hra_δ ⟨htr_a'.le, min_le_left _ _⟩) htr_a'
  have hξ_da : Icc s (τa r_a') ⊆ Icc (s - da) (s + da) := fun x hx => by
    have h1 := hra'_da r_a' ⟨htr_a'.le, le_rfl⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2, h1.2]⟩
  have hv_out_db : Icc t v_out ⊆ Icc (t - db) (t + db) := fun y hy => by
    have h1 := hq'_db q' ⟨htq'.le, le_rfl⟩
    exact ⟨by linarith [hy.1], by linarith [hy.2, h1.2]⟩
  have hξ_t : ξ t = s := by
    have hst : a.pos s = b.pos t := by
      have h1 := (hτa_eq t_a ⟨le_rfl, hδa.le⟩).2
      have h2 := (hτb_eq t_b ⟨le_rfl, hδb.le⟩).2
      rw [hτa_0] at h1; rw [hτb_0] at h2
      -- From `hpiece'`, `a'.pos t_a = b'.pos t_b`!
      have heq0 : a'.pos t_a = b'.pos t_b := by
        let A₀ : RawCurve := ⟨fun r => pt (a'.pos (t_a + (b_a - t_a) * (r : ℝ))),
          OnePoint.continuous_coe.comp (hca'_all.comp_continuous
            (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
              ⟨by nlinarith [r.2.1, sub_pos.2 htb], by nlinarith [r.2.2, sub_pos.2 htb]⟩)⟩
        let B₀ : RawCurve := ⟨fun r => pt (b'.pos (t_b + (b_b - t_b) * (r : ℝ))),
          OnePoint.continuous_coe.comp (hcb'_all.comp_continuous
            (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
              ⟨by nlinarith [r.2.1, sub_pos.2 hsb], by nlinarith [r.2.2, sub_pos.2 hsb]⟩)⟩
        have hm0 : CurveBorel.matchCost A₀ B₀ = 0 :=
          CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
            ((N17_2Chart.ofFun_eq (f := A₀) fun _ => rfl).symm.trans
              (hpiece'.trans (N17_2Chart.ofFun_eq (f := B₀) fun _ => rfl))))
        have h0 : A₀ 0 = B₀ 0 := by
          letI : MetricSpace Sph := CurveBorel.sphMetric
          by_contra hne
          obtain ⟨e, he⟩ := N1_2.exists_match hm0 (dist_pos.2 hne)
          have hlt := he 0; rw [OrderIso.map_bot e] at hlt; exact lt_irrefl _ hlt
        exact OnePoint.coe_injective (by simpa [A₀, B₀] using h0)
      exact h1.symm.trans (heq0.trans h2)
    exact hia (hξ_da (hξ_mem t ⟨le_rfl, htv_out.le⟩)) (hξ_da ⟨le_rfl, hsr_out.le⟩)
      ((hξ_eq t ⟨le_rfl, htv_out.le⟩).trans hst.symm)
  have hξ_inj : InjOn ξ (Icc t v_out) := fun y₁ hy₁ y₂ hy₂ heq =>
    hib (hv_out_db hy₁) (hv_out_db hy₂) ((hξ_eq y₁ hy₁).symm.trans (congrArg a.pos heq |>.trans (hξ_eq y₂ hy₂)))
  have hξ_cont : ContinuousOn ξ (Icc t v_out) := by
    intro y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra hnot; push_neg at hnot
    choose ys hys_mem hys_dist hys_far using fun n : ℕ => hnot (1 / ((n : ℝ) + 1)) (by positivity)
    have hys_lim : Tendsto ys atTop (𝓝 y) := by
      refine Metric.tendsto_atTop.2 fun δ hδ => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => (hys_dist n).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)⟩
    obtain ⟨x_lim, hx_lim, ns, hns_mono, hns_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => hξ_mem (ys n) (hys_mem n))
    have hlim_a : Tendsto (fun k => a.pos (ξ (ys (ns k)))) atTop (𝓝 (a.pos x_lim)) :=
      ((hca.mono hξ_da) x_lim hx_lim).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hns_lim
          (Eventually.of_forall fun k => hξ_mem (ys (ns k)) (hys_mem (ns k))))
    have hlim_b : Tendsto (fun k => b.pos (ys (ns k))) atTop (𝓝 (b.pos y)) :=
      ((hcb.mono hv_out_db) y hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hys_lim.comp hns_mono.tendsto_atTop)
          (Eventually.of_forall fun k => hys_mem (ns k)))
    have heq_fn : (fun k => a.pos (ξ (ys (ns k)))) = fun k => b.pos (ys (ns k)) :=
      funext fun k => hξ_eq (ys (ns k)) (hys_mem (ns k))
    rw [heq_fn] at hlim_a
    have hx_eq : x_lim = ξ y := hia (hξ_da hx_lim) (hξ_da (hξ_mem y hy))
      ((tendsto_nhds_unique hlim_a hlim_b).trans (hξ_eq y hy).symm)
    rw [hx_eq] at hns_lim
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hns_lim ε hε
    exact not_lt.2 (hys_far (ns K)) (hK K le_rfl)
  have hξ_mono : StrictMonoOn ξ (Icc t v_out) := by
    rcases hξ_cont.strictMonoOn_or_strictAntiOn hξ_inj with hsm | hsa
    · exact hsm
    · exfalso
      have h1 : ξ v_out < ξ t := hsa ⟨le_rfl, htv_out.le⟩ ⟨htv_out.le, le_rfl⟩ htv_out
      rw [hξ_t] at h1
      exact not_lt.2 (hξ_mem v_out ⟨htv_out.le, le_rfl⟩).1 h1
  let u_out := ξ v_out
  have hsu_out : s < u_out := by rw [← hξ_t]; exact hξ_mono ⟨le_rfl, htv_out.le⟩ ⟨htv_out.le, le_rfl⟩ htv_out
  have hu_out_da : Icc s u_out ⊆ Icc (s - da) (s + da) :=
    (Icc_subset_Icc_right (hξ_mem v_out ⟨htv_out.le, le_rfl⟩).2).trans hξ_da
  refine ⟨u_out, haI (hu_out_da ⟨hsu_out.le, le_rfl⟩), v_out, hbI (hv_out_db ⟨htv_out.le, le_rfl⟩),
    hsu_out, htv_out, ?_⟩
  exact (piece_eq_of_strictMono_match htv_out hsu_out (hcb.mono hv_out_db) (hca.mono hu_out_da)
    hξ_t rfl hξ_mono hξ_cont (fun y hy => (hξ_eq y hy).symm)).symm

/-! ## Section 3: Strict gap bounds via `n2_4` (`-πχ < Δ < 2λ - πχ`) -/

/-- **Exclusion of out-of-range interior bank landings** (from `IGBlueprint.n2_4`):
For a single separated right force point `x > 0` with weight `ρ = Δ / lam k - 2`:
- If `2 * lam k - π * chi k ≤ Δ` (so `avoid k ≤ ρ`), `n2_4` conjunct 1 says almost surely
  the stage NEVER makes contact with `[x, ∞)`.
- If `Δ ≤ -π * chi k` (so `ρ ≤ crit k`), `n2_4` conjunct 3 says almost surely the first
  landing point is `x` itself (NEVER strictly in `(x, ∞)`).
In both cases, an interior landing strictly beyond `x` has probability ZERO! -/
theorem ae_no_interior_landing_of_out_of_range {k Δ x : ℝ} (hk : flowing k) (hx : 0 < x)
    (hout : Δ ∉ Ioo (-π * chi k) (2 * lam k - π * chi k)) :
    ∀ᵐ a ∂stageLaw k (.one .right x (Δ / lam k - 2)),
      ¬ (∃ t, a.toDrive.contact .right 0 t) ∨ landing .right 0 a = x := by
  have hiff := gap_mem_Ioo_iff_weight hk Δ
  have hnot_w : Δ / lam k - 2 ∉ Ioo (crit k) (avoid k) := fun h => hout (hiff.2 h)
  have h24 := n2_4 k (Δ / lam k - 2) x hk.1 hx
  rcases le_or_gt (Δ / lam k - 2) (crit k) with hle | hgt
  · filter_upwards [h24.2.2.1 hle] with a ha
    exact Or.inr ha
  · have hge : avoid k ≤ Δ / lam k - 2 := by
      by_contra hlt; push_neg at hlt
      exact hnot_w ⟨hgt, hlt⟩
    filter_upwards [h24.1 hge] with a ha
    exact Or.inl ha

/-! ## Section 4: Countable-family assembly for Persistence and First-Contact Rule -/

/-- **Persistence from a countable family of `BankView` comparisons (`n4_6`)**:
If on a probability space `(Ω, P)`, a countable family of tuples
`(C_i, A_i, B_i, Φ₁_i, Φ₂_i, c_i, d_i, h₁_i, h₂_i)` satisfies:
- each `(C_i, A_i, B_i)` is a valid `BankView` pair with `v = 0 > -2`, matching lifts
  on `(C_i.l, C_i.r)`, and individual marginals `≪ paired k A_i.w` / `≪ paired k B_i.w`,
- a.s., whenever `a.freshAt b s t ∧ a.matchedIn b k s t`, there is an index `i` where
  `A_i.read = B_i.read`, both `BankViewMatch` and `BankView.clear` hold with matching
  incoming pieces `A_i.piece = B_i.piece`,
then a.s. `∀ s t, a.freshAt b s t → a.matchedIn b k s t → a.matchedOut b k s t`! -/
theorem ae_persistence_of_countable_bankViews {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k)
    {a b : Ω → Passage}
    (hreg : ∀ᵐ ω ∂P, OrdConnected (a ω).I ∧ OrdConnected (b ω).I ∧
      ContinuousOn (a ω).pos (a ω).I ∧ ContinuousOn (b ω).pos (b ω).I)
    {ι : Type*} [Countable ι]
    (C : ι → Cap) (A B : ι → BankView) (e : ι → Side)
    (Φ₁ Φ₂ : ι → ℂ → ℂ)
    (c d : ι → Ω → Curve) (h₁ h₂ : ι → Ω → HField)
    (hC : ∀ i, (C i).valid)
    (hAg : ∀ i, (A i).good (C i) 0 (e i))
    (hBg : ∀ i, (B i).good (C i) 0 (e i))
    (hlift : ∀ i, ∀ x ∈ Ioo (C i).l (C i).r, ∃ l,
      Tendsto (A i).a (𝓝[points (C i).inside] (x : ℂ)) (𝓝 l) ∧
      Tendsto (B i).a (𝓝[points (C i).inside] (x : ℂ)) (𝓝 l))
    (hcompat : ∀ i, ∀ w ∈ closure (onSphere (C i).inside),
      Φ₁ i (value ((A i).f w)) = Φ₂ i (value ((B i).f w)))
    (hm_joint : ∀ i, AEMeasurable (fun ω => ((c i ω, h₁ i ω), (d i ω, h₂ i ω))) P)
    (hac₁ : ∀ i, (P.map fun ω => (c i ω, h₁ i ω)) ≪ paired k (A i).w)
    (hac₂ : ∀ i, (P.map fun ω => (d i ω, h₂ i ω)) ≪ paired k (B i).w)
    (hcover : ∀ᵐ ω ∂P, ∀ s t, (a ω).freshAt (b ω) s t → (a ω).matchedIn (b ω) k s t →
      ∃ i, (A i).read (C i) k (h₁ i ω) = (B i).read (C i) k (h₂ i ω) ∧
        ∃ x ∈ Ioo (C i).l (C i).r, ∃ u_a t_a u_b t_b,
          (A i).clear (C i) (c i ω) u_a t_a x ∧ (B i).clear (C i) (d i ω) u_b t_b x ∧
          (A i).piece (C i) (c i ω) u_a t_a = (B i).piece (C i) (d i ω) u_b t_b ∧
          BankViewMatch (C i) (A i) (Φ₁ i) (a ω) s (c i ω) t_a ∧
          BankViewMatch (C i) (B i) (Φ₂ i) (b ω) t (d i ω) t_b) :
    ∀ᵐ ω ∂P, ∀ s t, (a ω).freshAt (b ω) s t → (a ω).matchedIn (b ω) k s t →
      (a ω).matchedOut (b ω) k s t := by
  have h46_all : ∀ i : ι, ∀ᵐ ω ∂P,
      (A i).read (C i) k (h₁ i ω) = (B i).read (C i) k (h₂ i ω) →
      BankView.agreesPast (C i) (A i) (B i) (c i ω) (d i ω) := fun i => by
    let ΦJ : Ω → (Curve × HField) × (Curve × HField) := fun ω => ((c i ω, h₁ i ω), (d i ω, h₂ i ω))
    let J := P.map ΦJ
    haveI : IsProbabilityMeasure J := Measure.isProbabilityMeasure_map (hm_joint i)
    have hJ1 : J.map Prod.fst ≪ paired k (A i).w := by
      have : J.map Prod.fst = P.map (fun ω => (c i ω, h₁ i ω)) := by
        dsimp only [J, ΦJ]
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hm_joint i)]; rfl
      rw [this]; exact hac₁ i
    have hJ2 : J.map Prod.snd ≪ paired k (B i).w := by
      have : J.map Prod.snd = P.map (fun ω => (d i ω, h₂ i ω)) := by
        dsimp only [J, ΦJ]
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hm_joint i)]; rfl
      rw [this]; exact hac₂ i
    have hres := (n4_6 k hk.1 (e i) 0 (by norm_num)).2 (C i) (A i) (B i)
      (hC i) (hAg i) (hBg i) (hlift i) J inferInstance hJ1 hJ2
    exact ae_of_ae_map (hm_joint i) hres
  filter_upwards [hreg, hcover, ae_all_iff.2 h46_all] with ω ⟨ho_a, ho_b, hc_a, hc_b⟩ hcov hag
  intro s t hfr hin
  obtain ⟨i, hread, x, hx, u_a, t_a, u_b, t_b, hcl_a, hcl_b, hpeq, hMa, hMb⟩ := hcov s t hfr hin
  obtain ⟨b_a, b_b, htb, hb1, hsb, he1, hca_in, hdb_in, hpeq_out, _⟩ :=
    hag i hread x hx u_a t_a u_b t_b hcl_a hcl_b hpeq
  have hsame : (a ω).sameOut (b ω) s t :=
    sameOut_of_bankView_piece_eq (hAg i) (hBg i) (hcompat i) hMa hMb hfr.1.1 hfr.2.1.1
      htb hsb hb1 he1 hca_in hdb_in hpeq_out
  exact matchedOut_of_matchedIn_and_sameOut hk hfr.1.1 hfr.2.1.1 ho_a ho_b hc_a hc_b hin hsame

/-- **First-contact rule from countable `GateChart` realizations**:
If on `(Ω, P)`, a countable family of `GatePair` comparisons `(g_i, H_i, C_i)` satisfies
that `H_i` is absolutely continuous w.r.t. `(g_i).steps.law`, and a.s. whenever
`(a ω).firstAt (b ω) T s t`, some `i` realizes the contact via `C_i` (carrying `(a, s)` to
`(g_i.first k (H_i ω), u₁)` and `(b, t)` to `(g_i.second k (H_i ω), u₂)`) where the
`GatePair` rule holds a.s. under `(g_i).steps.law`, then a.s.
`∀ T s t, (a ω).firstAt (b ω) T s t → (a ω).rule (b ω) k s t`! -/
theorem ae_firstAt_rule_of_countable_gateCharts {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k)
    {a b : Ω → Passage}
    {ι : Type*} [Countable ι]
    (g : ι → GatePair) (O : ι → Window)
    (H_ref : ι → Ω → HField) (C : ι → Ω → GateChart)
    (hH_m : ∀ i, AEMeasurable (H_ref i) P)
    (hH_ac : ∀ i, P.map (H_ref i) ≪ (g i).steps.law)
    (hg_rule : ∀ i, ∀ᵐ h ∂(g i).steps.law, ∀ u₁ u₂,
      (g i).first k h |>.gateArc u₁ → (g i).second k h |>.gateArc u₂ →
      ((g i).first k h).pos u₁ = ((g i).second k h).pos u₂ →
      (∃ u_T, ((g i).first k h).firstAt ((g i).second k h) u_T u₁ u₂) →
      ((g i).first k h).rule ((g i).second k h) k u₁ u₂)
    (hcover : ∀ᵐ ω ∂P, ∀ T s t, (a ω).firstAt (b ω) T s t →
      ∃ i u₁ u₂ u_T, (C i ω).good (O i) ∧
        (C i ω).carries k (a ω) s ((g i).first k (H_ref i ω)) u₁ ∧
        (C i ω).carries k (b ω) t ((g i).second k (H_ref i ω)) u₂ ∧
        ((g i).first k (H_ref i ω)).firstAt ((g i).second k (H_ref i ω)) u_T u₁ u₂) :
    ∀ᵐ ω ∂P, ∀ T s t, (a ω).firstAt (b ω) T s t → (a ω).rule (b ω) k s t := by
  have hpull : ∀ i : ι, ∀ᵐ ω ∂P, ∀ u₁ u₂,
      ((g i).first k (H_ref i ω)).gateArc u₁ → ((g i).second k (H_ref i ω)).gateArc u₂ →
      ((g i).first k (H_ref i ω)).pos u₁ = ((g i).second k (H_ref i ω)).pos u₂ →
      (∃ u_T, ((g i).first k (H_ref i ω)).firstAt ((g i).second k (H_ref i ω)) u_T u₁ u₂) →
      ((g i).first k (H_ref i ω)).rule ((g i).second k (H_ref i ω)) k u₁ u₂ := fun i =>
    ae_of_ae_map (hH_m i) ((hH_ac i).ae_le (hg_rule i))
  filter_upwards [hcover, ae_all_iff.2 hpull] with ω hcov hgr
  intro T s t hfa
  obtain ⟨i, u₁, u₂, u_T, hCgood, hCa, hCb, hfa_g⟩ := hcov T s t hfa
  have hrule_g := hgr i u₁ u₂ hCa.1 hCb.1 hfa_g.2.2.2.2.1 ⟨u_T, hfa_g⟩
  exact gateChart_carries_rule hk hfa hCgood hCa hCb hrule_g

end IGBlueprint.Lib.N27_3
