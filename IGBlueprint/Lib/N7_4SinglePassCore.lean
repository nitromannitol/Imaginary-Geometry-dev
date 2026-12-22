import IGBlueprint.Lib.N7_4Assembly

/-!
# Node 7.4, Module 13 (board draft): Core lemmas for `UpPassExchange`

Proves strictly (standard axioms only, zero `sorry`):
1. **`SafeWalks_of_good`**: for ANY side `s`, any simple half-plane chord `M` avoiding `s.ray`
   (NO requirement that `M` avoid `s.opp.ray` — handles one-wall profiles with `p.r < avoid k`!),
   and any `A : Pass` with `A.side = s`, `A.good`, and `A.down.good`, the transported walk pair
   `(A.arc.map (incident M s.sign).chart, A.downArc.map (incident M s.sign).chart)` satisfies
   all 7 clauses of `SafeWalks s M`.
2. **`avoids_iff_afterUp_avoids`**: for any good upward walk `U` avoiding `s.opp.ray` and any
   simple half-plane chord `M` lying in `closure (onSphere (incident U s.opp.sign).dom)` with
   `Disjoint U.openTrace M.openTrace`,
   `p.avoids M ↔ (p.afterUp s (incident U s.opp.sign) u_rem).avoids (M.map (InverseOn q_U.chart (closure half)))`.
3. **`up_exchange_of_ambient_coupling`**: reduces `UpPassExchange.up_exchange` cleanly via
   `N7_4BayesRestrict.given_normalize_restrict` to unconditioned ambient-pass freshness on
   `paired k (p.actual k)` + a.e. pocket-ambient coupling agreement on `E_avoid`.
4. **`inChart_normalize_restrict`**: commutation of `inChart f` with `normalize (·.restrict ·)`
   for injective continuous `f` on `closure half`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. `SafeWalks` from `A.good ∧ A.down.good` (without requiring `Middle M`) -/

theorem incident_side_of_free {s : Side} {M : Curve}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    let q := incident M s.sign
    N9_8.ispec M s.sign q ∧ q.ofChord M ∧ q.side = s ∧ q.first = 0 ∧ q.last = 1 ∧
    q.entry = pt 0 ∧ q.exit = pole ∧ q.base = s.physicalRay ∧
    bank q.chart s.opp = M.openTrace := by
  intro q
  have hspec : N9_8.ispec M s.sign q :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hMs hMh.1 hMh.2.1 hMh.2.2
      (fun h => disjoint_left.1 hMfree h (by show 0 < s.sign * s.sign; rw [N4_5G.sign_sq]; norm_num)))
  have hq : q.ofChord M := hspec.1
  have hqs : q.side = s :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hspec) (by rw [N4_5G.sign_sq]; norm_num)
  have hfl := N14_1.first_last hMs hMh.1 hMh.2.1 hq (hqs ▸ hMfree)
  have hends := free_ends hMfree hMs hMh hq hqs
  have hbase : q.base = s.physicalRay := N14_1.base_eq' hMs hMh.1 hMh.2.1 hMfree hq hqs
  have hbank : bank q.chart s.opp = M.openTrace := by
    have hb := hq.2.2.2.2.2.2.2.1
    rw [hqs] at hb
    simpa [Pocket.arc, hfl.1, hfl.2, N1_1.part_zero_one] using hb
  exact ⟨hspec, hq, hqs, hfl.1, hfl.2, hends.1, hends.2, hbase, hbank⟩

/-- **All 7 clauses of `SafeWalks s M`** follow directly from `A.good ∧ A.down.good` whenever
`M` is a simple half-plane chord avoiding `s.ray` (even if `M` touches `s.opp.ray`!). -/
theorem SafeWalks_of_good {s : Side} {M : Curve} {A : Pass}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hAs : A.side = s) (hAg : A.good) (hAdg : A.down.good) :
    let q := incident M s.sign
    SafeWalks s M (A.arc.map q.chart, A.downArc.map q.chart) := by
  intro q
  obtain ⟨-, hq, -, -, -, hq0, hq1, -, hqbank⟩ := incident_side_of_free hMs hMh hMfree
  obtain ⟨-, hAh, hAsimp, hAdisj, hret_of, hret_base, -, -⟩ := hAg
  obtain ⟨-, hDh, hDsimp, hDdisj, -, -, -, -⟩ := hAdg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq_pc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hq_maps : MapsTo q.chart (closure half) (closure half) := fun z hz => by
    have hsub : onSphere q.dom ⊆ half :=
      fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hq hw).1, rfl⟩
    exact closure_mono hsub (ChartChoice.chart_mem_closure hq.2.2.2.2.1 hz)
  have hq_dom_maps : MapsTo q.chart (closure half) (closure (onSphere q.dom)) := fun z hz =>
    ChartChoice.chart_mem_closure hq.2.2.2.2.1 hz
  -- Upward walk `W₁ := A.arc.map q.chart`
  obtain ⟨hW1_s, hW1_st, hW1_fn, -⟩ := map_ends_and_openTrace hK hAh.2.2 hq_pc hq_pi hAsimp
  have hW1_sub_dom : (A.arc.map q.chart).trace ⊆ closure (onSphere q.dom) := by
    rw [N17_2Chart.map_eq hK hAh.2.2 hq_pc, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩; exact hq_dom_maps (hAh.2.2 (N17_2Chart.rep_mem_trace _ u))
  have hW1_hc : halfChord (A.arc.map q.chart) := by
    have hsub : onSphere q.dom ⊆ half :=
      fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hq hw).1, rfl⟩
    exact ⟨by rw [hW1_st, hAh.1]; exact hq0, by rw [hW1_fn, hAh.2.1]; exact hq1,
      hW1_sub_dom.trans (closure_mono hsub)⟩
  have hW1_disj : Disjoint (A.arc.map q.chart).trace M.openTrace := by
    rw [← hqbank, N17_2Chart.map_eq hK hAh.2.2 hq_pc, N19_2.trace_ofRaw]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨_, ⟨x, hxr, rfl⟩, hxe⟩
    have hu_eq : A.arc.rep u = realPt x :=
      hq_pi (hAh.2.2 (N17_2Chart.rep_mem_trace _ u)) (N9_8.realPt_mem_closure_half x) hxe.symm
    have hmem : realPt x ∈ A.arc.trace := hu_eq ▸ N17_2Chart.rep_mem_trace _ u
    exact disjoint_left.1 (hAs ▸ hAdisj) hmem (show realPt x ∈ s.opp.physicalRay from ⟨x, hxr, rfl⟩)
  -- Downward walk `A.downArc = A.down.arc.map (A.retained.chart ∘ exchange)`
  have hret_side : A.retained.side = s.opp := by
    have hsub := hret_of.2.2.2.2.2.1
    rw [hret_base, hAs] at hsub
    have hmem : realPt s.opp.sign ∈ A.retained.side.physicalRay :=
      hsub (show realPt s.opp.sign ∈ s.opp.physicalRay from
        ⟨s.opp.sign, by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num, rfl⟩)
    obtain ⟨t, ht, hte⟩ := hmem
    have : t = s.opp.sign := N4_5D.realPt_inj hte
    subst this
    cases hs : s <;> cases hr : A.retained.side <;> rw [hs, hr] at ht <;>
      simp [Side.opp, Side.ray, Side.sign] at ht ⊢ <;> norm_num at ht
  have hAdisj_r : Disjoint A.arc.realTrace s.opp.ray :=
    disjoint_left.2 fun x hx hxr =>
      disjoint_left.1 (hAs ▸ hAdisj) (show realPt x ∈ A.arc.trace from hx)
        (show realPt x ∈ s.opp.physicalRay from ⟨x, hxr, rfl⟩)
  have hret_fl := N14_1.first_last hAsimp hAh.1 hAh.2.1 hret_of (hret_side ▸ hAdisj_r)
  have hret_ends := free_ends hAdisj_r hAsimp hAh hret_of hret_side
  have hret_pc : ContinuousOn A.retained.chart (closure half) := hret_of.2.2.2.2.1.1.1.2
  have hret_pi : InjOn A.retained.chart (closure half) := hret_of.2.2.2.2.1.2
  have hret_maps : MapsTo A.retained.chart (closure half) (closure half) := fun z hz => by
    have hsub : onSphere A.retained.dom ⊆ half :=
      fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hret_of hw).1, rfl⟩
    exact closure_mono hsub (ChartChoice.chart_mem_closure hret_of.2.2.2.2.1 hz)
  have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
    have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
  have hcomp_pc : ContinuousOn (A.retained.chart ∘ exchange) (closure half) :=
    hret_pc.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
  have hcomp_pi : InjOn (A.retained.chart ∘ exchange) (closure half) :=
    fun a ha b hb h => hex_inj ha hb (hret_pi (N3_2.mapsTo_exchange ha) (N3_2.mapsTo_exchange hb) h)
  obtain ⟨hDA_s, hDA_st, hDA_fn, -⟩ := map_ends_and_openTrace hK hDh.2.2 hcomp_pc hcomp_pi hDsimp
  have hret0 : A.retained.chart (pt 0) = pt 0 := by
    have h := hret_of.2.2.2.2.1.1.2.1
    rw [hret_fl.1] at h
    exact (by simpa [Curve.start, hAh.1, hret_ends.1] using h : A.retained.chart (pt 0) = A.arc.run 0).trans hAh.1
  have hret1 : A.retained.chart pole = pole := by
    have h := hret_of.2.2.2.2.1.1.2.2
    rw [hret_fl.2] at h
    exact (by simpa [Curve.finish, hAh.2.1, hret_ends.2] using h : A.retained.chart pole = A.arc.run 1).trans hAh.2.1
  have hDA_st' : A.downArc.start = pole := by
    change (A.down.arc.map (A.retained.chart ∘ exchange)).start = pole
    rw [hDA_st, hDh.1]; simp [Function.comp_apply, exchange_pt_zero, hret1]
  have hDA_fn' : A.downArc.finish = pt 0 := by
    change (A.down.arc.map (A.retained.chart ∘ exchange)).finish = pt 0
    rw [hDA_fn, hDh.2.1]; simp [Function.comp_apply, exchange_pole, hret0]
  have hDA_tr : A.downArc.trace ⊆ closure half := by
    change (A.down.arc.map (A.retained.chart ∘ exchange)).trace ⊆ closure half
    rw [N17_2Chart.map_eq hK hDh.2.2 hcomp_pc, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩; exact hret_maps (N3_2.mapsTo_exchange (hDh.2.2 (N17_2Chart.rep_mem_trace _ u)))
  have hDA_disj_opp : Disjoint A.downArc.trace s.opp.physicalRay := by
    change Disjoint (A.down.arc.map (A.retained.chart ∘ exchange)).trace s.opp.physicalRay
    have hbase_ret : A.retained.chart '' s.opp.physicalRay = s.opp.physicalRay := by
      have hb := hret_base; unfold Pocket.base bank at hb; rwa [hret_side, hAs] at hb
    rw [← hbase_ret, N17_2Chart.map_eq hK hDh.2.2 hcomp_pc, N19_2.trace_ofRaw]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨y, hy, hye⟩
    have heq : exchange (A.down.arc.rep u) = y :=
      hret_pi (N3_2.mapsTo_exchange (hDh.2.2 (N17_2Chart.rep_mem_trace _ u)))
        (by obtain ⟨t, -, rfl⟩ := hy; exact N9_8.realPt_mem_closure_half t) hye.symm
    have hrep_eq : A.down.arc.rep u = exchange y := by rw [← heq, N3_2.exchange_exchange]
    have hmem_s : exchange y ∈ s.physicalRay := by
      have h1 := exchange_physicalRay s.opp
      have hsopp : s.opp.opp = s := by cases s <;> rfl
      rw [hsopp] at h1
      exact h1 ▸ mem_image_of_mem exchange hy
    have hDdisj' : Disjoint A.down.arc.trace s.physicalRay := by
      have hsopp : A.down.side.opp = s := by
        show A.side.opp.opp = s; rw [hAs]; cases s <;> rfl
      rwa [hsopp] at hDdisj
    exact disjoint_left.1 hDdisj' (hrep_eq ▸ N17_2Chart.rep_mem_trace _ u) hmem_s
  -- Map `A.downArc` by `q.chart` to get `W₂ := A.downArc.map q.chart`
  obtain ⟨hW2_s, hW2_st, hW2_fn, -⟩ := map_ends_and_openTrace hK hDA_tr hq_pc hq_pi hDA_s
  have hW2_sub_dom : (A.downArc.map q.chart).trace ⊆ closure (onSphere q.dom) := by
    rw [N17_2Chart.map_eq hK hDA_tr hq_pc, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩; exact hq_dom_maps (hDA_tr (N17_2Chart.rep_mem_trace _ u))
  have hW2_rev_hc : halfChord (A.downArc.map q.chart).rev := by
    have hsub : onSphere q.dom ⊆ half :=
      fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hq hw).1, rfl⟩
    exact ⟨by rw [start_rev_curve, hW2_fn, hDA_fn']; exact hq0,
      by rw [finish_rev_curve, hW2_st, hDA_st']; exact hq1,
      N3_2.trace_rev_subset isClosed_closure (hW2_sub_dom.trans (closure_mono hsub))⟩
  have hW2_disj : Disjoint (A.downArc.map q.chart).trace M.openTrace := by
    rw [← hqbank, N17_2Chart.map_eq hK hDA_tr hq_pc, N19_2.trace_ofRaw]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨_, ⟨x, hxr, rfl⟩, hxe⟩
    have hu_eq : A.downArc.rep u = realPt x :=
      hq_pi (hDA_tr (N17_2Chart.rep_mem_trace _ u)) (N9_8.realPt_mem_closure_half x) hxe.symm
    exact disjoint_left.1 hDA_disj_opp (hu_eq ▸ N17_2Chart.rep_mem_trace _ u) ⟨x, hxr, rfl⟩
  exact ⟨hW1_hc, hW2_rev_hc, hW1_s, hW2_s, disjoint_union_left.2 ⟨hW1_disj, hW2_disj⟩,
    hW1_sub_dom, hW2_sub_dom⟩

/-! ### 2. Exact equivalence of survival events across `q_U = incident U s.opp.sign` -/

/-- Inside the opposite-side pocket `qU = incident U s.opp.sign` of a good upward curve `U`
avoiding `s.opp.ray`, a simple half-plane chord `M` with `M.trace ⊆ closure (onSphere qU.dom)`
avoids `p`'s required walls iff `M' = M.map (InverseOn qU.chart (closure half))` avoids
`(p.afterUp s qU u_rem)`'s required walls. -/
theorem avoids_iff_afterUp_avoids {p : Profile} {s : Side} {U M : Curve} {u_rem : Wall}
    (hs : p.required s)
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s.opp.ray)
    (hMs : M.Simple) (hMh : halfChord M)
    (hMsub : M.trace ⊆ closure (onSphere (incident U s.opp.sign).dom)) :
    let qU := incident U s.opp.sign
    let M' := M.map (InverseOn qU.chart (closure half))
    (p.avoids M ∧ Disjoint U.openTrace M.openTrace) ↔
    (p.afterUp s qU u_rem).avoids M' := by
  intro qU M'
  obtain ⟨-, hqU, hqU_side, -, -, hqU0, hqU1, hqU_base, hqU_bank⟩ :=
    incident_side_of_free hUs hUh hUfree
  have hqU_pc : ContinuousOn qU.chart (closure half) := hqU.2.2.2.2.1.1.1.2
  have hqU_pi : InjOn qU.chart (closure half) := hqU.2.2.2.2.1.2
  have hcl_dom : closure (onSphere qU.dom) = qU.chart '' closure half :=
    (N6_6Branch.closed_image hqU).symm
  have hMsub' : M.trace ⊆ qU.chart '' closure half := hcl_dom ▸ hMsub
  have hK1 : IsCompact (qU.chart '' closure half) :=
    isClosed_closure.isCompact.image_of_continuousOn hqU_pc
  have hinv_c : ContinuousOn (InverseOn qU.chart (closure half)) (qU.chart '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hqU_pc hqU_pi
  have hinv_i : InjOn (InverseOn qU.chart (closure half)) (qU.chart '' closure half) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ he
    rw [N6_6Branch.inverse_at hqU hw₁, N6_6Branch.inverse_at hqU hw₂] at he; rw [he]
  obtain ⟨-, hM'st, hM'fn, hM'op⟩ := map_ends_and_openTrace hK1 hMsub' hinv_c hinv_i hMs
  have hM'tr : M'.trace = InverseOn qU.chart (closure half) '' M.trace := by
    dsimp only [M']
    rw [N17_2Chart.map_eq hK1 hMsub' hinv_c, N19_2.trace_ofRaw]
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨M.rep u, N17_2Chart.rep_mem_trace M u, rfl⟩
    · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩
  have hM'fn_pole : M'.finish = pole := by
    rw [hM'fn, hMh.2.1]
    conv_lhs => rw [← show qU.chart pole = pole from hqU1]
    exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem
  have hM'st_0 : M'.start = pt 0 := by
    rw [hM'st, hMh.1]
    conv_lhs => rw [← show qU.chart (pt 0) = pt 0 from hqU0]
    exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half
  have hsopp_opp : s.opp.opp = s := by cases s <;> rfl
  have hbank_s : qU.chart '' s.physicalRay = U.openTrace := by
    have hb := hqU_bank; rw [hsopp_opp] at hb; exact hb
  have hbase_opp : qU.chart '' s.opp.physicalRay = s.opp.physicalRay := by
    have hb := hqU_base; unfold Pocket.base bank at hb; rwa [hqU_side] at hb
  have hdisj_opp_iff : Disjoint M.trace s.opp.physicalRay ↔ Disjoint M'.trace s.opp.physicalRay := by
    rw [hM'tr]
    constructor
    · intro h
      refine disjoint_left.2 ?_
      rintro z ⟨w, hwM, rfl⟩ hz
      obtain ⟨y, hycl, rfl⟩ := hMsub' hwM
      rw [N6_6Branch.inverse_at hqU hycl] at hz
      have hqy : qU.chart y ∈ s.opp.physicalRay := hbase_opp ▸ mem_image_of_mem qU.chart hz
      exact disjoint_left.1 h hwM hqy
    · intro h
      refine disjoint_left.2 fun w hwM hwopp => ?_
      obtain ⟨y, hyopp, rfl⟩ := hbase_opp ▸ hwopp
      have hycl : y ∈ closure half := by
        obtain ⟨x, -, rfl⟩ := hyopp; exact N9_8.realPt_mem_closure_half x
      exact disjoint_left.1 h ⟨qU.chart y, hwM, N6_6Branch.inverse_at hqU hycl⟩ hyopp
  have hdisj_s_iff : Disjoint U.openTrace M.openTrace ↔ Disjoint M'.trace s.physicalRay := by
    rw [hM'tr]
    constructor
    · intro h
      refine disjoint_left.2 ?_
      rintro z ⟨w, hwM, rfl⟩ hz
      obtain ⟨y, hycl, rfl⟩ := hMsub' hwM
      rw [N6_6Branch.inverse_at hqU hycl] at hz
      have hqy : qU.chart y ∈ U.openTrace := hbank_s ▸ mem_image_of_mem qU.chart hz
      have hne0 : qU.chart y ≠ pt 0 := fun h0 => by
        have hy0 : y = pt 0 := hqU_pi hycl N6_6.pt_zero_mem_closure_half (h0.trans hqU0.symm)
        obtain ⟨x, hx, hxe⟩ := hz
        have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using hxe.trans hy0)
        rw [this] at hx; simp [Side.ray] at hx
      have hne1 : qU.chart y ≠ pole := fun h1 => by
        have hy1 : y = pole := hqU_pi hycl N17_2Chart.pole_mem (h1.trans hqU1.symm)
        obtain ⟨x, -, hxe⟩ := hz; exact OnePoint.coe_ne_infty _ (hxe.trans hy1)
      obtain ⟨t, ht, htr⟩ := hwM
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => hne0 (htr.symm.trans (by rw [← h0]; exact hMh.1))
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => hne1 (htr.symm.trans (by rw [h1]; exact hMh.2.1))
      exact disjoint_left.1 h hqy ⟨t, ⟨ht0, ht1⟩, htr⟩
    · intro h
      refine disjoint_left.2 fun w hwU hwM => ?_
      obtain ⟨y, hys, rfl⟩ := hbank_s ▸ hwU
      have hycl : y ∈ closure half := by
        obtain ⟨x, -, rfl⟩ := hys; exact N9_8.realPt_mem_closure_half x
      have hwM_tr : qU.chart y ∈ M.trace := by
        obtain ⟨t, ht, htr⟩ := hwM; exact ⟨t, Ioo_subset_Icc_self ht, htr⟩
      exact disjoint_left.1 h ⟨qU.chart y, hwM_tr, N6_6Branch.inverse_at hqU hycl⟩ hys
  constructor
  · rintro ⟨⟨-, hMav⟩, hUM⟩
    refine ⟨hM'fn_pole, fun d hd => ?_⟩
    rw [Profile.afterUp_required_iff] at hd
    by_cases hds : d = s
    · rw [hds]; exact hdisj_s_iff.1 hUM
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hdo]; exact hdisj_opp_iff.1 (hMav s.opp (hdo ▸ hd))
  · rintro ⟨-, hM'av⟩
    refine ⟨⟨hMh.2.1, fun d hd => ?_⟩, hdisj_s_iff.2 (hM'av s hs)⟩
    by_cases hds : d = s
    · -- `M.trace ⊆ closure (onSphere qU.dom)` and `Disjoint M.openTrace U.openTrace`;
      -- since `qU.chart` maps `closure half` onto `closure (onSphere qU.dom)` and `s.physicalRay ∩ closure (onSphere qU.dom) ⊆ U.openTrace ∪ {pt 0, pole}`!
      rw [hds]
      refine disjoint_left.2 fun w hwM hws => ?_
      obtain ⟨y, hycl, rfl⟩ := hMsub' hwM
      have hy_not_half : y ∉ half := fun hyh => by
        have hmem := hqU.2.2.2.2.1.1.1.1.2.2.1.mapsTo hyh
        obtain ⟨z, hz, hze⟩ := hmem
        obtain ⟨x, -, hxe⟩ := hws
        have hzx : z = (x : ℂ) := OnePoint.coe_injective (hze.trans hxe.symm)
        have hzim : 0 < z.im := (N9_8.dom_subset hqU hz).1
        rw [hzx] at hzim; simp at hzim
      rcases N17_2Far.frontier_half_cases (by rw [frontier_half_eq]; exact ⟨hycl, hy_not_half⟩) with rfl | ⟨t, rfl⟩
      · obtain ⟨x, -, hxe⟩ := hws; exact OnePoint.coe_ne_infty _ (hxe.trans hqU1)
      · by_cases ht0 : t = 0
        · subst ht0
          obtain ⟨x, hx, hxe⟩ := hws
          have hx0 : x = 0 := N4_5D.realPt_inj (hxe.trans (by simpa [realPt] using show qU.chart (pt 0) = pt 0 from hqU0))
          rw [hx0] at hx; simp [Side.ray] at hx
        · rcases N4_5H.ray_cases s ht0 with ht | ht
          · exact disjoint_left.1 (hM'av s hs) (show InverseOn qU.chart (closure half) (qU.chart (realPt t)) ∈ M'.trace from
              hM'tr ▸ ⟨qU.chart (realPt t), hwM, rfl⟩)
              (by
                have hinv := N6_6Branch.inverse_at hqU hycl
                change InverseOn qU.chart (closure half) (qU.chart (pt ↑t)) = pt ↑t at hinv
                change InverseOn qU.chart (closure half) (qU.chart (pt ↑t)) ∈ s.physicalRay
                rw [hinv]; exact ⟨t, ht, rfl⟩)
          · have hmem_opp : qU.chart (realPt t) ∈ s.opp.physicalRay :=
              hbase_opp ▸ mem_image_of_mem qU.chart (show realPt t ∈ s.opp.physicalRay from ⟨t, ht, rfl⟩)
            obtain ⟨x₁, hx₁, he₁⟩ := hws
            obtain ⟨x₂, hx₂, he₂⟩ := hmem_opp
            have heq : x₁ = x₂ := N4_5D.realPt_inj (he₁.trans he₂.symm)
            rw [heq] at hx₁
            have h1 : 0 < s.sign * x₂ := hx₁
            have h2 : 0 < s.opp.sign * x₂ := hx₂
            rw [N6_6.opp_sign] at h2; linarith
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hdo]; exact hdisj_opp_iff.2 (hM'av s.opp (hdo ▸ hd))

/-! ### 3. Commutation of `inChart` with `normalize (·.restrict ·)` and Bayes reduction -/

/-- Pushing `normalize (μ.restrict E)` forward through `f` equals `normalize ((inChart f μ).restrict F)`
whenever `c ∈ E ↔ c.map f ∈ F` holds `μ`-a.e. -/
theorem inChart_normalize_restrict {μ : Measure Curve} {f : SphereMap}
    {E F : Set Curve} (hEm : MeasurableSet E) (hFm : MeasurableSet F)
    (heq : ∀ᵐ c ∂μ, c ∈ E ↔ c.map f ∈ F)
    (hae_f : AEMeasurable (fun c : Curve => c.map f) μ) :
    inChart f (normalize (μ.restrict E)) = normalize ((inChart f μ).restrict F) := by
  let g := hae_f.mk (fun c : Curve => c.map f)
  have hgm : Measurable g := hae_f.measurable_mk
  have hgae : (fun c : Curve => c.map f) =ᵐ[μ] g := hae_f.ae_eq_mk
  have hrest_map : inChart f (μ.restrict E) = (inChart f μ).restrict F := by
    have hmap1 : inChart f (μ.restrict E) = (μ.restrict E).map g :=
      Measure.map_congr (ae_restrict_of_ae hgae)
    have hmap2 : inChart f μ = μ.map g := Measure.map_congr hgae
    rw [hmap1, hmap2]
    ext A hA
    rw [Measure.map_apply hgm hA, Measure.restrict_apply (hgm hA),
      Measure.restrict_apply hA, Measure.map_apply hgm (hA.inter hFm)]
    refine measure_congr ?_
    have hae_E : ∀ᵐ c ∂μ, c ∈ E ↔ c.map f ∈ F := heq
    filter_upwards [hae_E, hgae] with c hc hcg
    exact propext (by show (g c ∈ A ∧ c ∈ E) ↔ (g c ∈ A ∧ g c ∈ F); rw [hc, hcg])
  have huniv : μ.restrict E univ = (inChart f μ).restrict F univ := by
    rw [← hrest_map, inChart, Measure.map_apply_of_aemeasurable hae_f.restrict MeasurableSet.univ,
      preimage_univ]
  unfold normalize
  rw [inChart, Measure.map_smul _ hae_f.restrict, ← inChart, hrest_map, huniv]

/-- For any `c : Curve` with `c.trace ⊆ closure half` and good upward curve `U` avoiding `s.opp.ray`,
`(p.afterUp s qU u_rem).avoids c` holds iff `p.avoids (c.map qU.chart) ∧ Disjoint (c.map qU.chart).trace U.openTrace`. -/
theorem afterUp_avoids_iff_map {p : Profile} {s : Side} {U c : Curve} {u_rem : Wall}
    (hs : p.required s)
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s.opp.ray)
    (hc_tr : c.trace ⊆ closure half) :
    let qU := incident U s.opp.sign
    (p.afterUp s qU u_rem).avoids c ↔
      p.avoids (c.map qU.chart) ∧ Disjoint (c.map qU.chart).trace U.openTrace := by
  intro qU
  obtain ⟨-, hqU, hqU_side, -, -, hqU0, hqU1, hqU_base, hqU_bank⟩ :=
    incident_side_of_free hUs hUh hUfree
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqU_pc := hqU.2.2.2.2.1.1.1.2
  have hqU_pi := hqU.2.2.2.2.1.2
  have hmap_eq := N17_2Chart.map_eq hK hc_tr hqU_pc
  have hmap_tr : (c.map qU.chart).trace = qU.chart '' c.trace := by
    rw [hmap_eq, N19_2.trace_ofRaw]
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨c.rep u, N17_2Chart.rep_mem_trace c u, rfl⟩
    · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩
  have hmap_fn : (c.map qU.chart).finish = qU.chart c.finish := by
    rw [hmap_eq, N4_3Rep.finish_ofRaw]; change qU.chart (c.rep 1) = qU.chart (c.run 1); rw [N7_1C.rep_one]
  have hfn_iff : c.finish = pole ↔ (c.map qU.chart).finish = pole := by
    rw [hmap_fn]
    constructor
    · intro h; rw [h]; exact hqU1
    · intro h
      have hmem : c.finish ∈ closure half := hc_tr ⟨1, unitInterval.one_mem, rfl⟩
      exact hqU_pi hmem N17_2Chart.pole_mem (h.trans hqU1.symm)
  have hsopp_opp : s.opp.opp = s := by cases s <;> rfl
  have hbank_s : qU.chart '' s.physicalRay = U.openTrace := by
    have hb := hqU_bank; rw [hsopp_opp] at hb; exact hb
  have hbase_opp : qU.chart '' s.opp.physicalRay = s.opp.physicalRay := by
    have hb := hqU_base; unfold Pocket.base bank at hb; rwa [hqU_side] at hb
  have hdisj_s_iff : Disjoint c.trace s.physicalRay ↔ Disjoint (c.map qU.chart).trace U.openTrace := by
    rw [hmap_tr, ← hbank_s]
    constructor
    · intro h
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, hye⟩
      have hycl : y ∈ closure half := by obtain ⟨x, -, rfl⟩ := hy; exact N9_8.realPt_mem_closure_half x
      have hwy : w = y := hqU_pi (hc_tr hw) hycl hye.symm
      exact disjoint_left.1 h hw (hwy ▸ hy)
    · intro h
      refine disjoint_left.2 fun w hw hws =>
        disjoint_left.1 h (mem_image_of_mem qU.chart hw) (mem_image_of_mem qU.chart hws)
  have hdisj_opp_iff : Disjoint c.trace s.opp.physicalRay ↔
      Disjoint (c.map qU.chart).trace s.opp.physicalRay := by
    rw [hmap_tr]
    conv_rhs => rw [← hbase_opp]
    constructor
    · intro h
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, hye⟩
      have hycl : y ∈ closure half := by obtain ⟨x, -, rfl⟩ := hy; exact N9_8.realPt_mem_closure_half x
      have hwy : w = y := hqU_pi (hc_tr hw) hycl hye.symm
      exact disjoint_left.1 h hw (hwy ▸ hy)
    · intro h
      refine disjoint_left.2 fun w hw hwo =>
        disjoint_left.1 h (mem_image_of_mem qU.chart hw) (mem_image_of_mem qU.chart hwo)
  constructor
  · rintro ⟨hfn, hav⟩
    have hds : Disjoint (c.map qU.chart).trace U.openTrace := hdisj_s_iff.1 (hav s hs)
    refine ⟨⟨hfn_iff.1 hfn, fun d hd => ?_⟩, hds⟩
    by_cases hde : d = s
    · rw [hde, hmap_tr]
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ hws
      have hwcl := hc_tr hw
      have hw_nh : w ∉ half := fun hwh => by
        obtain ⟨z, hz, hze⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.mapsTo hwh
        obtain ⟨x, -, hxe⟩ := hws
        have hzx : z = (x : ℂ) := OnePoint.coe_injective (hze.trans hxe.symm)
        have hzim : 0 < z.im := (N9_8.dom_subset hqU hz).1
        rw [hzx] at hzim; simp at hzim
      rcases N17_2Far.frontier_half_cases (by rw [frontier_half_eq]; exact ⟨hwcl, hw_nh⟩) with rfl | ⟨t, rfl⟩
      · obtain ⟨x, -, hxe⟩ := hws; exact OnePoint.coe_ne_infty _ (hxe.trans hqU1)
      · by_cases ht0 : t = 0
        · subst ht0
          obtain ⟨x, hx, hxe⟩ := hws
          have hx0 : x = 0 := N4_5D.realPt_inj (hxe.trans (by simpa [realPt] using show qU.chart (pt 0) = pt 0 from hqU0))
          rw [hx0] at hx; simp [Side.ray] at hx
        · rcases N4_5H.ray_cases s ht0 with ht | ht
          · exact disjoint_left.1 (hav s hs) hw ⟨t, ht, rfl⟩
          · have hmo : qU.chart (realPt t) ∈ s.opp.physicalRay :=
              hbase_opp ▸ mem_image_of_mem qU.chart (show realPt t ∈ s.opp.physicalRay from ⟨t, ht, rfl⟩)
            obtain ⟨x₁, hx₁, he₁⟩ := hws
            obtain ⟨x₂, hx₂, he₂⟩ := hmo
            have heq : x₁ = x₂ := N4_5D.realPt_inj (he₁.trans he₂.symm)
            rw [heq] at hx₁
            have h1 : 0 < s.sign * x₂ := hx₁
            have h2 : 0 < s.opp.sign * x₂ := hx₂
            rw [N6_6.opp_sign] at h2; linarith
    · have hdo : d = s.opp := by cases s <;> cases d <;> first | rfl | exact (hde rfl).elim
      rw [hdo]; exact hdisj_opp_iff.1 (hav s.opp (hdo ▸ hd))
  · rintro ⟨⟨hfn, hav⟩, hds⟩
    refine ⟨hfn_iff.2 hfn, fun d hd => ?_⟩
    rw [Profile.afterUp_required_iff] at hd
    by_cases hde : d = s
    · rw [hde]; exact hdisj_s_iff.2 hds
    · have hdo : d = s.opp := by cases s <;> cases d <;> first | rfl | exact (hde rfl).elim
      rw [hdo]; exact hdisj_opp_iff.2 (hav s.opp (hdo ▸ hd))

/-- Borel measurability of `{(U, M) | Disjoint M.trace (U.rep '' (0, 1))}` on `Curve × Curve`. -/
theorem measurableSet_disjoint_trace_repOpen :
    MeasurableSet {UM : Curve × Curve |
      Disjoint UM.2.trace ((fun u : unitInterval => UM.1.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1})} := by
  letI := CurveBorel.sphMetric
  letI := CurveBorel.sph_secondCountable
  letI := PathMeasurable.sph_borel
  have hdecomp : {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} =
      ⋃ n : ℕ, {u : unitInterval | 1 / ((n : ℝ) + 3) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 3)} := by
    ext ⟨u, hu0, hu1⟩; simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / u) (1 / (1 - u)))
      refine ⟨n, ?_, ?_⟩
      · have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        rw [div_le_iff₀ hpos]
        have hgt : 1 / u < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hn (by linarith))
        have := (div_lt_iff₀ h0).1 hgt; linarith
      · have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        have hgt : 1 / (1 - u) < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hn (by linarith))
        have h1m : 0 < 1 - u := by linarith
        have := (div_lt_iff₀ h1m).1 hgt
        have hdiv : 1 / ((n : ℝ) + 3) ≤ 1 - u := (div_le_iff₀ hpos).2 (by linarith)
        linarith
    · rintro ⟨n, h1, h2⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      exact ⟨lt_of_lt_of_le hpos h1, lt_of_le_of_lt h2 (by linarith)⟩
  have hset_eq : {UM : Curve × Curve |
      Disjoint UM.2.trace ((fun u : unitInterval => UM.1.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1})} =
      ⋂ n : ℕ, {UM : Curve × Curve |
        ¬ ∃ p : {u : unitInterval | 1 / ((n : ℝ) + 3) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 3)} × unitInterval,
          UM.2.rep p.2 = UM.1.rep p.1.1} := by
    ext ⟨U, M⟩
    simp only [mem_ofPred_eq, mem_iInter, Set.disjoint_left, hdecomp, image_iUnion, mem_iUnion,
      not_exists]
    constructor
    · intro h n ⟨⟨u, hu⟩, t⟩ heq
      exact h (N17_2Chart.rep_mem_trace M t) n ⟨u, hu, heq.symm⟩
    · intro h z hzM n ⟨u, hu, hzu⟩
      rw [N7_1C.trace_eq_range] at hzM
      obtain ⟨t, rfl⟩ := hzM
      exact h n ⟨⟨u, hu⟩, t⟩ hzu.symm
  rw [hset_eq]
  refine MeasurableSet.iInter fun n => MeasurableSet.compl ?_
  let K : Set unitInterval := {u : unitInterval | 1 / ((n : ℝ) + 3) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 3)}
  have hKc : IsCompact K :=
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const) |>.isCompact
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hclosed : IsClosed {w : RawCurve × RawCurve | ∃ p : K × unitInterval, w.2 p.2 = w.1 p.1.1} := by
    have hcl : IsClosed {q : (RawCurve × RawCurve) × (K × unitInterval) | q.1.2 q.2.2 = q.1.1 q.2.1.1} :=
      isClosed_eq
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
        (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
    convert isClosedMap_fst_of_compactSpace _ hcl using 1
    ext w; simp [Set.mem_image]
  exact hclosed.measurableSet.preimage
    ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd))

/-- **Bayes reduction of `up_exchange`**: reduces `UpPassExchange.up_exchange` cleanly to
unconditioned ambient-pass freshness on `paired k (p.actual k)` + a.e. pocket-ambient coupling
agreement on `E_avoid`. -/
theorem up_exchange_of_ambient_coupling {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hs : p.required s)
    (h72 : N7_2At k)
    {U_amb : HField → Curve} (hUamb_m : Measurable U_amb)
    {u_rem : Curve → Wall}
    {U_pocket : Curve × HField → Curve}
    {E_good : Set (Curve × HField)} (hEgood_m : MeasurableSet E_good)
    (hAmb_good : Given ((paired k (p.actual k)).restrict E_good)
      (fun z => U_amb z.2) Prod.fst
      (fun U => inChart (incident U s.opp.sign).chart
        (chordal k ((p.afterUp s (incident U s.opp.sign) (u_rem U)).actual k))))
    (hU_safe_ae : ∀ᵐ U ∂((paired k (p.actual k)).restrict E_good).map (fun z => U_amb z.2),
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧ (u_rem U).valid)
    (hAv_sub_good : ∀ᵐ z ∂restrictedPaired p k,
      z ∈ E_good ∧ (U_amb z.2).Simple ∧ Disjoint z.1.trace (U_amb z.2).openTrace)
    (hAgree : ∀ᵐ z ∂restrictedPaired p k, U_amb z.2 = U_pocket z) :
    Given (restrictedPaired p k) U_pocket Prod.fst
      (fun U => inChart (incident U s.opp.sign).chart
        ((p.afterUp s (incident U s.opp.sign) (u_rem U)).ordinaryLaw k)) := by
  obtain ⟨hmass_pos, hmass_lt, -, -, -⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hord := Profile.wordFor_ordered hp k id
  haveI : IsProbabilityMeasure (paired k (p.actual k)) := N4_5K.isProb_paired hk (Profile.actual_ready hk hp he)
  let P_good : Measure (Curve × HField) := (paired k (p.actual k)).restrict E_good
  haveI : IsFiniteMeasure P_good := inferInstance
  let repOpen : Curve → Set Sph := fun U =>
    (fun u : unitInterval => U.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1}
  have hrepOpen_eq : ∀ U : Curve, U.Simple → repOpen U = U.openTrace := fun U hUs => by
    have hrep := N17_2Chart.ofRaw_rep U
    conv_rhs => rw [← hrep]
    exact (N4_5B.openTrace_ofRaw (N7_1C.injective_rep hUs)).symm
  let Q : Set (Curve × Curve) := {UM | p.avoids UM.2 ∧ Disjoint UM.2.trace (repOpen UM.1)}
  have hQ_m : MeasurableSet Q :=
    ((measurableSet_avoids p).preimage measurable_snd).inter measurableSet_disjoint_trace_repOpen
  have hE_av_m : MeasurableSet {z : Curve × HField | p.avoids z.1} :=
    (measurableSet_avoids p).preimage measurable_fst
  let E_sub : Set (Curve × HField) := {z | z ∈ E_good ∧ (U_amb z.2, z.1) ∈ Q}
  have hEsub_m : MeasurableSet E_sub :=
    hEgood_m.inter (((hUamb_m.comp measurable_snd).prodMk measurable_fst) hQ_m)
  have hAv_sub_Esub : ∀ᵐ z ∂restrictedPaired p k, z ∈ E_sub := by
    have hav_ae : ∀ᵐ z ∂restrictedPaired p k, p.avoids z.1 := by
      rw [ae_iff]
      show ((paired k (p.actual k)).restrict {z | p.avoids z.1} univ)⁻¹ *
        ((paired k (p.actual k)).restrict {z | p.avoids z.1} {z | ¬ p.avoids z.1}) = 0
      rw [show {z : Curve × HField | ¬ p.avoids z.1} = {z | p.avoids z.1}ᶜ from rfl,
        Measure.restrict_apply hE_av_m.compl,
        show {z : Curve × HField | p.avoids z.1}ᶜ ∩ {z | p.avoids z.1} = ∅ by ext z; simp,
        measure_empty, mul_zero]
    filter_upwards [hAv_sub_good, hav_ae] with z ⟨hg, hUs, hdisj⟩ hav
    exact ⟨hg, hav, hrepOpen_eq _ hUs ▸ hdisj⟩
  have hmass_eq : (paired k (p.actual k)) {z : Curve × HField | p.avoids z.1} = p.mass k := by
    have hfst : (paired k (p.actual k)).map Prod.fst = chordal k (p.actual k) :=
      N4_5ZT.paired_fst hk.1 hord
    have h2 := Measure.map_apply measurable_fst (measurableSet_avoids p) (μ := paired k (p.actual k))
    rw [hfst] at h2
    change (paired k (p.actual k)) (Prod.fst ⁻¹' {c | p.avoids c}) = p.restricted k univ
    rw [← h2, Profile.restricted, Measure.restrict_apply_univ]
  have hnull_compl : (paired k (p.actual k)).restrict {z : Curve × HField | p.avoids z.1} E_subᶜ = 0 := by
    have h1 : restrictedPaired p k E_subᶜ = 0 := ae_iff.1 hAv_sub_Esub
    unfold restrictedPaired normalize at h1
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hmass_eq] at h1
    rcases mul_eq_zero.1 h1 with hinv | hzero
    · exact absurd hinv (ENNReal.inv_ne_zero.2 hmass_lt.ne)
    · exact hzero
  have hrest_eq : (paired k (p.actual k)).restrict {z : Curve × HField | p.avoids z.1} =
      P_good.restrict {z | (U_amb z.2, z.1) ∈ Q} := by
    ext S hS
    have hQ_pre : MeasurableSet {z : Curve × HField | (U_amb z.2, z.1) ∈ Q} :=
      ((hUamb_m.comp measurable_snd).prodMk measurable_fst) hQ_m
    dsimp only [P_good]
    rw [Measure.restrict_restrict hQ_pre,
      Measure.restrict_apply hS, Measure.restrict_apply hS]
    have hsub_eq : {z : Curve × HField | (U_amb z.2, z.1) ∈ Q} ∩ E_good = E_sub := by
      ext z; simp only [E_sub, mem_inter_iff, mem_setOf_eq]; tauto
    rw [hsub_eq]
    have hsub_le : E_sub ⊆ {z : Curve × HField | p.avoids z.1} := fun _ hz => hz.2.1
    have hdiff : S ∩ {z | p.avoids z.1} = (S ∩ E_sub) ∪ (S ∩ ({z | p.avoids z.1} ∩ E_subᶜ)) := by
      ext z; simp only [mem_inter_iff, mem_union, mem_compl_iff]
      constructor
      · intro ⟨h1, h2⟩; by_cases h3 : z ∈ E_sub <;> [exact Or.inl ⟨h1, h3⟩; exact Or.inr ⟨h1, h2, h3⟩]
      · rintro (⟨h1, h3⟩ | ⟨h1, h2, -⟩) <;> [exact ⟨h1, hsub_le h3⟩; exact ⟨h1, h2⟩]
    have hdisj : Disjoint (S ∩ E_sub) (S ∩ ({z | p.avoids z.1} ∩ E_subᶜ)) :=
      disjoint_left.2 fun z h1 h2 => h2.2.2 h1.2
    rw [hdiff, measure_union hdisj (hS.inter (hE_av_m.inter hEsub_m.compl))]
    have hnull : (paired k (p.actual k)) (S ∩ ({z | p.avoids z.1} ∩ E_subᶜ)) = 0 := by
      have hle : (paired k (p.actual k)) (S ∩ ({z | p.avoids z.1} ∩ E_subᶜ)) ≤
          (paired k (p.actual k)) (E_subᶜ ∩ {z | p.avoids z.1}) :=
        measure_mono fun z hz => ⟨hz.2.2, hz.2.1⟩
      rw [← Measure.restrict_apply hEsub_m.compl] at hle
      exact le_antisymm (hle.trans (le_of_eq hnull_compl)) zero_le
    rw [hnull, add_zero]
  have hRP_eq : restrictedPaired p k = normalize (P_good.restrict {z | (U_amb z.2, z.1) ∈ Q}) := by
    unfold restrictedPaired; rw [hrest_eq]
  have hpos_Q : 0 < P_good {z | (U_amb z.2, z.1) ∈ Q} := by
    have h1 : P_good {z | (U_amb z.2, z.1) ∈ Q} = p.mass k := by
      rw [← Measure.restrict_apply_univ, ← hrest_eq, Measure.restrict_apply_univ, hmass_eq]
    rw [h1]; exact hmass_pos
  obtain ⟨-, -, hBayes⟩ :=
    given_normalize_restrict (hUamb_m.comp measurable_snd) measurable_fst hAmb_good hQ_m hpos_Q
  change Given (normalize (P_good.restrict {z | (U_amb z.2, z.1) ∈ Q})) _ _ _ at hBayes
  rw [← hRP_eq] at hBayes
  have hBayes_congr : Given (restrictedPaired p k) (fun z => U_amb z.2) Prod.fst
      (fun U => inChart (incident U s.opp.sign).chart
        ((p.afterUp s (incident U s.opp.sign) (u_rem U)).ordinaryLaw k)) := by
    refine N20_0.given_kernel_congr hBayes ?_
    have hac_base : restrictedPaired p k ≪ P_good := by
      rw [hRP_eq]
      unfold normalize
      exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    have hac_U : (restrictedPaired p k).map (fun z => U_amb z.2) ≪
        P_good.map (fun z => U_amb z.2) :=
      hac_base.map (hUamb_m.comp measurable_snd)
    filter_upwards [hac_U hU_safe_ae] with U ⟨hUs, hUh, hUfree, hurem_v⟩
    set qU := incident U s.opp.sign
    set p₁ := p.afterUp s qU (u_rem U)
    obtain ⟨-, hqU, hqU_side, -, -, -, -, -, -⟩ := incident_side_of_free hUs hUh hUfree
    have hp₁_v : p₁.valid := Profile.afterUp_valid hp hurem_v hUs hUh hUfree hqU hqU_side
    have hord₁ := Profile.wordFor_ordered hp₁_v k id
    have hae_f := N14_1.aemeasurable_map_chordal hk.1 hord₁ hqU.2.2.2.2.1.1.1.2
    have htr₁ := N3_2.ae_trace hk.1 hord₁
    have hslice_m : MeasurableSet {M : Curve | (U, M) ∈ Q} := measurable_prodMk_left hQ_m
    have heq_ev : ∀ᵐ c ∂chordal k (p₁.actual k),
        c ∈ {c | p₁.avoids c} ↔ c.map qU.chart ∈ {M | (U, M) ∈ Q} := by
      filter_upwards [htr₁] with c hc
      change p₁.avoids c ↔ p.avoids (c.map qU.chart) ∧ Disjoint (c.map qU.chart).trace (repOpen U)
      rw [hrepOpen_eq U hUs]
      exact afterUp_avoids_iff_map hs hUs hUh hUfree hc
    exact (inChart_normalize_restrict (measurableSet_avoids p₁) hslice_m heq_ev hae_f).symm
  exact RMk.given_congr hBayes_congr hAgree EventuallyEq.rfl

/-- `AEMeasurable`-map version of `setLIntegral_map_ae` (exported for downstream modules). -/
theorem setLIntegral_map_aem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} {g : Y → ℝ≥0∞} {A : Set Y}
    (hA : MeasurableSet A) (hg : AEMeasurable g (μ.map f)) (hf : AEMeasurable f μ) :
    ∫⁻ y in A, g y ∂(μ.map f) = ∫⁻ x in f ⁻¹' A, g (f x) ∂μ := by
  have hfm := hf.measurable_mk
  have haef : f =ᵐ[μ] hf.mk f := hf.ae_eq_mk
  have hmap : μ.map f = μ.map (hf.mk f) := Measure.map_congr haef
  rw [hmap, setLIntegral_map_ae hA (hmap ▸ hg) hfm]
  have hset : ((hf.mk f) ⁻¹' A : Set X) =ᵐ[μ] f ⁻¹' A :=
    haef.mono fun x hx => propext (by simp [hx])
  calc ∫⁻ x in hf.mk f ⁻¹' A, g (hf.mk f x) ∂μ
      = ∫⁻ x in hf.mk f ⁻¹' A, g (f x) ∂μ :=
        setLIntegral_congr_fun_ae (hfm hA) (haef.mono fun x hx _ => by rw [hx])
    _ = ∫⁻ x in f ⁻¹' A, g (f x) ∂μ := setLIntegral_congr hset

end IGBlueprint.Lib.N7_4

