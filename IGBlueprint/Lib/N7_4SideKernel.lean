import IGBlueprint.Lib.N7_4WallCode

/-!
# Node 7.4, Module 26 (board draft): Complete discharge of `UpPassExchange.sideKernel_ok`
# and single-`M` downward conditional law `bufferedWalks_down_given_up` from exact `n7_2` + `n7_3`

Proves strictly from exact `N7_2At k` and `N7_3At k` ALONE (standard axioms only, zero `sorry`):
1. **`downWalkCode k s : Wall × Curve × Curve → Measure Curve`**: jointly Borel Markov kernel in
   `(u, M, U)` giving the conditional law of `V` given `(M, U)` under `bufferedWalks k s u M`.
2. **`bufferedWalks_down_given_up`**: for every `ordinary k`, `s : Side`, valid `u : Wall`,
   `h73 : N7_3At k`, and every `M : Curve` with `M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray`
   (NO `Middle M` hypothesis needed — covers one-wall `p.r < avoid k`!):
   - `IsProbabilityMeasure (bufferedWalks k s u M)`,
   - `∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W`,
   - `∀ᵐ W ∂bufferedWalks k s u M, W.1.Simple ∧ halfChord W.1 ∧ Disjoint W.1.realTrace s.opp.ray ∧ physDescribes s u W.1 (physRemaining s u W.1) ∧ (physRemaining s u W.1).valid ∧ (physRemaining s u W.1).bottom = 0 ∧ (physRemaining s u W.1).top = 0 ∧ (∀ x ≥ 0, (physRemaining s u W.1).val x ≤ 0) ∧ ((∀ x ≥ 0, 0 ≤ u.val x) → ∀ x ≥ 0, (physRemaining s u W.1).val x = 0)`,
   - `Given (bufferedWalks k s u M) Prod.fst (fun uv => (pocketPullback s uv.1 uv.2).map exchange) (fun U => (bufferedWalks k s.opp (physRemaining s u U).flip (revEx (pocketPullback s U M))).map Prod.fst)`,
   - `bufferedWalks k s u M = (upWalkCode k hk.1 s (u, M)) ⊗ₘ (downWalkKernel k hk.1 s hsamp (u, M))`!
3. **`sideKernel_ok_of_n7_2_n7_3`**: completely discharges `UpPassExchange.sideKernel_ok` for
   every valid `endsOK` profile `p` and required side `s`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Jointly Borel Markov kernel `downWalkKernel` for `V | (u, M, U)` -/

/-- Jointly Borel Markov kernel for `V | (u, M, U)` in physical coordinates. -/
def downWalkCode (k : ℝ) (hk : 0 < k) (s : Side) (u : Wall) (M U : Curve) : Measure Curve :=
  (upWalkCode k hk s.opp (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))).map
    fun V' => downTransport s U V'

theorem measurable_downWalkCode {k : ℝ} (hk : 0 < k) (s : Side) (hsamp : Sampler sampleStage) :
    Measurable (fun q : (Wall × Curve) × Curve => downWalkCode k hk s q.1.1 q.1.2 q.2) := by
  let κ_raw : Kernel ((Wall × Curve) × Curve) Curve :=
    ⟨fun q => upWalkCode k hk s.opp (flipCode (remCode s (q.1.1, q.2)), revEx (pocketPullback s q.2 q.1.2)),
     (measurable_upWalkCode hk s.opp hsamp).comp
       ((measurable_flipCode.comp ((measurable_remCode s).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
         (measurable_revEx.comp ((measurable_pocketPullback s).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))⟩
  haveI : IsMarkovKernel κ_raw := ⟨fun q => by
    change IsProbabilityMeasure (upWalkCode k hk s.opp _)
    unfold upWalkCode
    set L := (N5_3.exists_word_field_kernel k hk).choose
    set p := (flipCode (remCode s (q.1.1, q.2)), revEx (pocketPullback s q.2 q.1.2))
    set v := inSideCode s.opp p
    set P_v := L (passWordCode k s.opp v)
    haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
      split_ifs with h <;> [exact h; infer_instance]
    have hm : Measurable (fun h : HField =>
        N42_1RecordOperations.mapCurve (wallChart s.opp p.2) (upArcCode k s.opp (v, h))) :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk ((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩
  let Φ : ((Wall × Curve) × Curve) × Curve → Curve := fun z =>
    downTransport s z.1.2 z.2
  have hΦ : Measurable Φ :=
    (measurable_downTransport s).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have heq : (fun q : (Wall × Curve) × Curve => downWalkCode k hk s q.1.1 q.1.2 q.2 E) =
      fun q => ∫⁻ V', (Φ ⁻¹' E).indicator 1 (q, V') ∂κ_raw q := funext fun q => by
    change (κ_raw q).map (fun V' => Φ (q, V')) E = _
    rw [Measure.map_apply (hΦ.comp (measurable_const.prodMk measurable_id)) hE]
    have h1 : (fun V' => (Φ ⁻¹' E).indicator (1 : ((Wall × Curve) × Curve) × Curve → ℝ≥0∞) (q, V')) =
        ((fun V' => Φ (q, V')) ⁻¹' E).indicator 1 := by
      funext V'; by_cases hm : Φ (q, V') ∈ E <;> simp [hm]
    rw [h1, lintegral_indicator_one ((hΦ.comp (measurable_const.prodMk measurable_id)) hE)]
  rw [heq]
  exact (measurable_const.indicator (hΦ hE)).lintegral_kernel_prod_right

theorem isProbabilityMeasure_downWalkCode {k : ℝ} (hk : 0 < k) (s : Side) (hsamp : Sampler sampleStage)
    (u : Wall) (M U : Curve) : IsProbabilityMeasure (downWalkCode k hk s u M U) := by
  unfold downWalkCode
  haveI : IsProbabilityMeasure (upWalkCode k hk s.opp (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))) := by
    unfold upWalkCode
    set L := (N5_3.exists_word_field_kernel k hk).choose
    set p := (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))
    set v := inSideCode s.opp p
    set P_v := L (passWordCode k s.opp v)
    haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
      split_ifs with h <;> [exact h; infer_instance]
    have hm : Measurable (fun h : HField =>
        N42_1RecordOperations.mapCurve (wallChart s.opp p.2) (upArcCode k s.opp (v, h))) :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk ((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hm : Measurable (fun V' : Curve => downTransport s U V') :=
    (measurable_downTransport s).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-! ### 2. `physRemaining` sign & endpoint properties from `A.good` -/

theorem physRemaining_props_of_good {k : ℝ} {s : Side} {u : Wall} {M : Curve} {h : HField} {a : ℝ}
    (hu : u.valid) (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (ha : 0 < a)
    (hgood : (upPass k s (u.inSide (incident M s.sign)) h).good)
    (hdil_eq : let qM := incident M s.sign
      let A := upPass k s (u.inSide qM) h
      let U := A.arc.map qM.chart
      let qU := incident U s.opp.sign
      let M₁' := revEx (pocketPullback s U M)
      let q' := incident M₁' s.opp.sign
      EqOn (exchange ∘ InverseOn qU.chart (closure half) ∘ qM.chart ∘ A.retained.chart ∘ exchange)
        (q'.chart ∘ dilation a) (closure half)) :
    let qM := incident M s.sign
    let A := upPass k s (u.inSide qM) h
    let U := A.arc.map qM.chart
    let v := physRemaining s u U
    physDescribes s u U v ∧ v.valid ∧ v.bottom = 0 ∧ v.top = 0 ∧
      (∀ x : ℝ, 0 ≤ x → v.val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → v.val x = 0) := by
  set qM := incident M s.sign
  set A := upPass k s (u.inSide qM) h
  set U := A.arc.map qM.chart
  set qU := incident U s.opp.sign
  set M₁' := revEx (pocketPullback s U M)
  set q' := incident M₁' s.opp.sign
  set v := physRemaining s u U
  obtain ⟨hdesc, halg⟩ := remaining_flip_eq_physRemaining_inSide_dil hu hMs hMh hMfree ha hgood hdil_eq
  have hv_v : v.valid := hdesc.1
  have hA_rem_v : A.remaining.valid := hgood.2.2.2.2.2.2.1.1
  have hA_le0 : ∀ x : ℝ, 0 ≤ x → A.remaining.val x ≤ 0 := hgood.2.2.2.2.2.2.2
  have hA_u_v : (u.inSide qM).valid := (inSide_valid_and_val hu hMs hMh hMfree).1
  have hA_bot0 : A.remaining.bottom = 0 := (remaining_ends_zero_of_good hA_u_v hgood).1
  have hA_top0 : A.remaining.top = 0 := (remaining_ends_zero_of_good hA_u_v hgood).2.1
  -- Extract `v.top = 0` and `v.bottom = 0` directly from `halg : A.remaining.flip = ((v.flip.inSide q').dil a⁻¹)`!
  have hv_top0 : v.top = 0 := by
    have hb := congrArg Wall.bottom halg
    rw [Wall.flip_eq hA_rem_v, Wall.flip_eq hv_v] at hb
    simp only [Wall.dil, Wall.inSide] at hb
    linarith
  have hv_bot0 : v.bottom = 0 := by
    have ht := congrArg Wall.top halg
    rw [Wall.flip_top hA_rem_v] at ht
    have ht_dil : ((v.flip.inSide q').dil a⁻¹).top = v.flip.top := by
      unfold Wall.top Wall.dil Wall.inSide
      simp only [List.map_map]
      congr 1
      let e : Fin (v.flip.steps.map _).length ≃ Fin v.flip.steps.length := finCongr (by simp)
      exact Fintype.sum_equiv e _ _ fun i => by simp [Wall.diff, List.get_eq_getElem, e]
    rw [ht_dil, Wall.flip_top hv_v] at ht
    linarith
  -- Check `M₁'` avoids `s.opp.ray` (for `inSide_valid_and_val` on `q'`)
  have hM₁'_free : M₁'.Simple ∧ halfChord M₁' ∧ Disjoint M₁'.realTrace s.opp.ray := by
    obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree rfl hgood
    have hMsub : M.trace ⊆ closure (onSphere qU.dom) :=
      (retained_dom_and_M_subset hMs hMh hMfree rfl hgood).2
    obtain ⟨hU_spec, hqU, _, hqU_f, hqU_l, _, _, _, hqU_bank⟩ := incident_side_of_free hUs hUh hUfree
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hK_qU : IsCompact (closure (onSphere qU.dom)) := isClosed_closure.isCompact
    have hqU_cl : qU.chart '' closure half = closure (onSphere qU.dom) := N6_6Branch.closed_image hqU
    have hqU_pc := hqU.2.2.2.2.1.1.1.2
    have hqU_pi := hqU.2.2.2.2.1.2
    have hinvU_c : ContinuousOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
      rw [← hqU_cl]; exact N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
    have hinvU_i : InjOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
      intro x hx y hy hxy
      rw [← hqU_cl] at hx hy
      obtain ⟨u₁, hu₁, rfl⟩ := hx; obtain ⟨u₂, hu₂, rfl⟩ := hy
      rw [N6_6Branch.inverse_at hqU hu₁, N6_6Branch.inverse_at hqU hu₂] at hxy; rw [hxy]
    have hM₁_eq : pocketPullback s U M = M.map (InverseOn qU.chart (closure half)) := by
      set c₀ := M.map (InverseOn qU.chart (closure half))
      have hc₀_tr : c₀.trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK_qU hMsub hinvU_c, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩
        obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
        change InverseOn qU.chart (closure half) (M.rep t) ∈ closure half
        rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl
      have hc₀_map : c₀.map qU.chart = M := by
        rw [N17_2Chart.map_map hK_qU hK hMsub hinvU_c (by
            rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
            rw [N6_6Branch.inverse_at hqU hycl]; exact hycl) hqU_pc]
        rw [N17_2Chart.map_eq hK_qU hMsub (hqU_pc.comp hinvU_c (by
            rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
            rw [N6_6Branch.inverse_at hqU hycl]; exact hycl))]
        have hrep := N17_2Chart.ofRaw_rep M
        conv_rhs => rw [← hrep]
        congr 1; ext t
        obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
        change qU.chart (InverseOn qU.chart (closure half) (M.rep t)) = M.rep t
        rw [← hy, N6_6Branch.inverse_at hqU hycl]
      obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK_qU hMsub hinvU_c hinvU_i hMs
      have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
      have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
      have hc₀_in : halfChord c₀ :=
        ⟨by rw [hst, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
         by rw [hfn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, hc₀_tr⟩
      unfold pocketPullback
      cases s with
      | left => exact readRight_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
      | right => exact N3_2.readLeft_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
    obtain ⟨hM₁s, hM₁st, hM₁fn, hM₁op⟩ := map_ends_and_openTrace hK_qU hMsub hinvU_c hinvU_i hMs
    rw [← hM₁_eq] at hM₁s hM₁st hM₁fn hM₁op
    have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
    have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
    have hM₁h : halfChord (pocketPullback s U M) :=
      ⟨by rw [hM₁st, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
       by rw [hM₁fn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, by
         rw [hM₁_eq, N17_2Chart.map_eq hK_qU hMsub hinvU_c, N4_1.trace_ofRaw]
         rintro _ ⟨t, rfl⟩
         obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
         change InverseOn qU.chart (closure half) (M.rep t) ∈ closure half
         rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl⟩
    have hex_inj : InjOn exchange (closure half) := fun x _ y _ hxy => by
      have := congrArg exchange hxy; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    have hM₁r_tr := N3_2.trace_rev_subset isClosed_closure hM₁h.2.2
    obtain ⟨hM₁'s, hM₁'st, hM₁'fn, hM₁'op⟩ := map_ends_and_openTrace hK hM₁r_tr
      N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hM₁s)
    have hM₁'h : halfChord M₁' :=
      ⟨by rw [hM₁'st, start_rev_curve, hM₁h.2.1, exchange_pole],
       by rw [hM₁'fn, finish_rev_curve, hM₁h.1, exchange_pt_zero], by
         rw [show M₁' = (pocketPullback s U M).rev.map exchange from rfl,
           N17_2Chart.map_eq hK hM₁r_tr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
         rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hM₁r_tr (N17_2Chart.rep_mem_trace _ t))⟩
    refine ⟨hM₁'s, hM₁'h, disjoint_left.2 fun x hx hxr => ?_⟩
    change realPt x ∈ M₁'.trace at hx
    have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
      have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
    have hx_open : realPt x ∈ M₁'.openTrace := by
      rw [trace_eq_ends_union_openTrace, hM₁'h.1, hM₁'h.2.1] at hx
      rcases hx with (h0 | h1) | ho
      · exact absurd h0 hx_ne0
      · exact absurd h1 (OnePoint.coe_ne_infty _)
      · exact ho
    rw [hM₁'op, openTrace_rev_curve hM₁s] at hx_open
    obtain ⟨w, hwM₁, hwx⟩ := hx_open
    have hw_eq : w = exchange (realPt x) := by rw [← hwx, N3_2.exchange_exchange]
    have hsopp : s.opp.opp = s := by cases s <;> rfl
    have hw_s : w ∈ s.physicalRay := by
      rw [hw_eq]; have : exchange '' s.opp.physicalRay = s.physicalRay := by rw [exchange_physicalRay s.opp, hsopp]
      rw [← this]; exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
    have hqUw_U : qU.chart w ∈ U.openTrace := by
      have hb := hqU_bank; rw [hsopp] at hb; rw [← hb]; exact mem_image_of_mem _ hw_s
    obtain ⟨m, hmM, hwm⟩ := hM₁op ▸ hwM₁
    obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hMsub (openTrace_subset_trace M hmM)
    rw [N6_6Branch.inverse_at hqU hycl] at hwm
    have hm_in_U : qU.chart y ∈ U.openTrace := hwm ▸ hqUw_U
    obtain ⟨-, hqM, _, hqM_f, hqM_l, _, _, _, hqM_bank⟩ := incident_side_of_free hMs hMh hMfree
    have hqM_sc : StripChart qM.chart (onSphere qM.dom) (pt 0) pole := by
      have := hqM.2.2.2.2.1; rwa [hqM_f, hqM_l, hMh.1, hMh.2.1] at this
    have hUop_eq : U.openTrace = qM.chart '' A.arc.openTrace :=
      (map_ends_and_openTrace hK hgood.2.1.2.2 hqM_sc.1.1.1.1.2 hqM_sc.2 hgood.2.2.1).2.2.2
    rw [hUop_eq] at hm_in_U
    obtain ⟨z, hzA, hzm⟩ := hm_in_U
    rw [← hqM_bank] at hmM
    obtain ⟨z', hz'opp, hz'm⟩ := hmM
    have hzz' : z = z' := hqM_sc.2 (hgood.2.1.2.2 (openTrace_subset_trace A.arc hzA))
      (by obtain ⟨t, -, rfl⟩ := hz'opp; exact N9_8.realPt_mem_closure_half t) (hzm.trans hz'm.symm)
    exact disjoint_left.1 hgood.2.2.2.1 (openTrace_subset_trace A.arc hzA) (hzz' ▸ hz'opp)
  -- `v.val x ≤ 0` for all `x ≥ 0`: from `A.remaining.flip ≥ 0` via `halg` + right-continuity!
  have hv_le0 : ∀ x : ℝ, 0 ≤ x → v.val x ≤ 0 := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hxpos
    · rw [Wall.val_zero hv_v, hv_bot0]
    · have hA_flip_ge : ∀ t : ℝ, 0 ≤ t → 0 ≤ A.remaining.flip.val t :=
        (Wall.flip_props_of_nonpos hA_rem_v hA_le0).2.2.2
      -- Evaluate `halg` on `t` with `x` approximated from the right off `range v.pos`!
      have hev := wall_val_eventually_eq_right hv_v x
      rw [Metric.eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδ_eq⟩ := hev
      -- Pick `y ∈ (x, x + δ)` not in `Set.range v.pos`!
      have hne_y : (Ioo x (x + δ) \ Set.range v.pos).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Ioo x (x + δ) ⊆ Set.range v.pos := diff_eq_empty.1 hemp
        have h0 : volume (Ioo x (x + δ)) = 0 := measure_mono_null hsub (Set.toFinite _).measure_zero
        rw [Real.volume_Ioo] at h0
        exact (ENNReal.ofReal_pos.2 (by linarith)).ne' h0
      obtain ⟨y, ⟨hxy, hyd⟩, hynot⟩ := hne_y
      have hypos : 0 < y := hxpos.trans hxy
      have hvx_eq : v.val x = v.val y := (hδ_eq (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxy)]; linarith) hxy.le).symm
      rw [hvx_eq]
      have hfv := Wall.flip_val_of_ne hv_v hypos (fun i hi => hynot ⟨i, hi⟩)
      -- Express `v.flip.val y⁻¹ = A.remaining.flip.val t` for `t = a⁻¹ * |q'.realInv (s.opp.sign * y⁻¹)|`!
      obtain ⟨-, hq', hq'_side, -, -, hq'0, hq'1, hq'_base, -⟩ := incident_side_of_free hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2
      obtain ⟨-, -, hq'_ri_spec, -⟩ := atReal_realInv_props hq' hq'_side hq'_base hq'0 hq'1
      have hyr : s.opp.sign * y⁻¹ ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * y⁻¹); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact inv_pos.2 hypos
      have hinv_ray := (hq'_ri_spec _ hyr).1
      set r₀ := |q'.realInv (s.opp.sign * y⁻¹)|
      have hr₀ : 0 < r₀ := abs_pos.2 fun h0 => by rw [h0] at hinv_ray; simp [Side.ray] at hinv_ray
      have hs_r₀ : s.opp.sign * r₀ = q'.realInv (s.opp.sign * y⁻¹) := by
        have : 0 < s.opp.sign * q'.realInv (s.opp.sign * y⁻¹) := hinv_ray
        dsimp only [r₀]; rw [N14_1.abs_of_ray this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      have hge := hA_flip_ge (a⁻¹ * r₀) (mul_nonneg (inv_nonneg.2 ha.le) hr₀.le)
      rw [halg, Wall.val_dil (inv_pos.2 ha), show a⁻¹ * r₀ / a⁻¹ = r₀ by field_simp [ha.ne']] at hge
      have hs_r0_ray : s.opp.sign * r₀ ∈ s.opp.ray := by rwa [hs_r₀]
      have hin := (inSide_valid_and_val (Wall.valid_flip hv_v) hq' hq'_side hq'_base hq'0 hq'1).2 _ hs_r0_ray
      rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr₀, hs_r₀, (hq'_ri_spec _ hyr).2,
        abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (inv_pos.2 hypos)] at hin
      rw [hin] at hge
      linarith
  -- If `∀ x ≥ 0, 0 ≤ u.val x`, then `physExposed ≥ 0`, so `v.val = 0` a.e. on `Ioi 0`, hence everywhere on `[0, ∞)`!
  have hv_zero_of_ge : (∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → v.val x = 0 := by
    intro huge x hx
    rcases hx.eq_or_lt with rfl | hxpos
    · rw [Wall.val_zero hv_v, hv_bot0]
    · have hexp_ge : ∀ r : ℝ, 0 ≤ physExposed s u U r := fun r => by
        unfold physExposed; split_ifs
        · exact huge _ (abs_nonneg _)
        · exact le_rfl
      have hveq0_ae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = 0 := by
        have hr_pos := ae_restrict_mem measurableSet_Ioi
        filter_upwards [hdesc.2.2, hr_pos] with r hr hpos
        exact le_antisymm (hv_le0 r hpos.le) (hr.symm ▸ hexp_ge r)
      have hev := wall_val_eventually_eq_right hv_v x
      rw [Metric.eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδ_eq⟩ := hev
      have hne : (Ioo x (x + δ) ∩ {r | v.val r = 0}).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Ioo x (x + δ) ⊆ {r | ¬ v.val r = 0} := fun r hr h0 => by
          have : r ∈ (∅ : Set ℝ) := hemp ▸ ⟨hr, h0⟩; exact this
        have h0 : volume.restrict (Ioi (0 : ℝ)) (Ioo x (x + δ)) = 0 :=
          measure_mono_null hsub (ae_iff.1 hveq0_ae)
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.2 (fun r hr => hxpos.trans hr.1), Real.volume_Ioo] at h0
        exact (ENNReal.ofReal_pos.2 (by linarith)).ne' h0
      obtain ⟨r, ⟨hxr, hrd⟩, hr0⟩ := hne
      rw [← hδ_eq (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxr)]; linarith) hxr.le, hr0]
  exact ⟨hdesc, hv_v, hv_bot0, hv_top0, hv_le0, hv_zero_of_ge⟩

/-! ### 3. Single-`M` downward conditional law `bufferedWalks_down_given_up` and `bufferedWalks = compProd` -/

/-- Exact single-`M` characterization of `bufferedWalks k s u M` from `N7_3At k` alone:
probability, `SafeWalks`, `physRemaining` properties, conditional law of `V | U`, and
exact `compProd` representation `(upWalkCode) ⊗ₘ (downWalkCode)`. -/
theorem bufferedWalks_characterization {k : ℝ} {s : Side} {u : Wall} {M : Curve}
    (hk : ordinary k) (hu : u.valid) (h73 : N7_3At k)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    let hsamp := (h73 s (u.inSide (incident M s.sign)) (inSide_valid_and_val hu hMs hMh hMfree).1).1
    let μ := bufferedWalks k s u M
    IsProbabilityMeasure μ ∧
    (∀ᵐ W ∂μ, SafeWalks s M W) ∧
    (∀ᵐ W ∂μ,
      W.1.Simple ∧ halfChord W.1 ∧ Disjoint W.1.realTrace s.opp.ray ∧
      physDescribes s u W.1 (physRemaining s u W.1) ∧
      (physRemaining s u W.1).valid ∧ (physRemaining s u W.1).bottom = 0 ∧
      (physRemaining s u W.1).top = 0 ∧
      (∀ x : ℝ, 0 ≤ x → (physRemaining s u W.1).val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → (physRemaining s u W.1).val x = 0)) ∧
    Given μ Prod.fst (fun uv => downPullbackEx s uv.1 uv.2)
      (fun U => (bufferedWalks k s.opp (physRemaining s u U).flip (revEx (pocketPullback s U M))).map Prod.fst) ∧
    μ = (upWalkCode k hk.1 s (u, M)) ⊗ₘ
      ⟨fun U => downWalkCode k hk.1 s u M U,
        (measurable_downWalkCode hk.1 s hsamp).comp (measurable_const.prodMk measurable_id)⟩ := by
  set qM := incident M s.sign
  set v := u.inSide qM
  have hv_v : v.valid := (inSide_valid_and_val hu hMs hMh hMfree).1
  obtain ⟨hsamp, hP_prob, hgood_ae, hfresh, hfresh_dn, _⟩ := h73 s v hv_v
  haveI : IsProbabilityMeasure ((passWord k s v).field k) := hP_prob
  set P := (passWord k s v).field k
  set A := upPass k s v
  obtain ⟨hspecM, hqM, _, _, _, _, _, _, _⟩ := incident_side_of_free hMs hMh hMfree
  have hch_c : ContinuousOn qM.chart (closure half) := hqM.2.2.2.2.1.1.1.2
  have hch_eq : ∀ z : N42_1ChartRead.K, wallChart s M z = qM.chart z := fun z => by
    have h := N3_2.wallChart_spec hspecM z.2; rwa [N3_2.fill_at _ z.2] at h
  -- `AEMeasurable` of `bothPasses` and `qM.chart` pushforward (as in `upWalkCode_eq`):
  have harc_ae : ∀ᵐ h ∂P, upArcCode k s (v, h) = (A h).arc :=
    upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl) (Filter.Eventually.of_forall fun _ => hv_v) hfresh
  have h1_aem : AEMeasurable (fun h => (A h).arc) P :=
    ((measurable_upArcCode s hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr harc_ae
  have hrem_aem : AEMeasurable (fun h => (A h).remaining) P :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable hfresh.2.1
  have hnoise_aem : AEMeasurable (fun h => (A h).noise) P := hfresh.2.2.1
  have htf_m : Measurable (turnedMap k s) := by
    have hJd : DifferentiableOn ℂ N7_1F.J (points hWin) := N7_1F.cJ_conformal.1
    have hJi : InjOn N7_1F.J (points hWin) := N7_1F.cJ_conformal.2.1
    have hJm : MapsTo N7_1F.J (points hWin) (points hWin) := N7_1F.cJ_conformal.2.2.1
    have hbc : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π) + s.sign * 2 * lp k) (points hWin) := by
      refine (continuousOn_const.mul ((continuousOn_const.mul ?_).sub continuousOn_const)).add continuousOn_const
      intro z hz; exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr hz.ne'))).continuousWithinAt
    obtain ⟨P_J, -, hPe, -, -⟩ := N4_6FieldCompose.pullAdd_rule hJd hJi hJm hbc
    refine Measurable.of_comap_le (measurable_pi_iff.2 fun φ : HTest => ?_).comap_le
    have heq : (fun g : HField => turnedMap k s g φ) =
        fun g => g (P_J φ) + ∫ z, (chi k * (2 * z.arg - π) + s.sign * 2 * lp k) * φ z :=
      funext fun g => hPe g φ
    rw [heq]; exact ((measurable_pi_apply (P_J φ)).comp (comap_measurable _)).add measurable_const
  have hdn_ae : ∀ᵐ h ∂P, upArcCode k s.opp ((A h).down.data, (A h).down.field) = (A h).down.arc :=
    upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
      (hgood_ae.mono fun _ hg => Wall.valid_flip hg.1.2.2.2.2.2.2.1.1) hfresh_dn
  have hdn_aem : AEMeasurable (fun h => (A h).down.arc) P :=
    ((measurable_upArcCode s.opp hsamp).comp_aemeasurable
      (((measurable_flipCode.comp_aemeasurable hrem_aem).congr
          (hgood_ae.mono fun _ hg => flipCode_eq hg.1.2.2.2.2.2.2.1.1)).prodMk
        (htf_m.comp_aemeasurable hnoise_aem))).congr hdn_ae
  have hdnArc_aem : AEMeasurable (fun h => (A h).downArc) P := by
    have h_aem : AEMeasurable (fun h =>
        N42_1RecordOperations.mapCurve (wallChart s.opp (A h).arc) (((A h).down.arc).map exchange)) P :=
      N42_1RecordOperations.measurable_mapCurve.comp_aemeasurable
        (((measurable_wallChart s.opp).comp_aemeasurable h1_aem).prodMk
          (measurable_map_exchange.comp_aemeasurable hdn_aem))
    refine h_aem.congr ?_
    filter_upwards [hgood_ae] with h ⟨hg, hgd, -⟩
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hret_spec := (incident_side_of_free hg.2.2.1 hg.2.1 (disjoint_left.2 fun x hx hxr =>
      disjoint_left.1 hg.2.2.2.1 hx ⟨x, hxr, rfl⟩)).1
    have hret_c := hg.2.2.2.2.1.2.2.2.2.1.1.1.2
    have hret_eq : ∀ z : N42_1ChartRead.K, wallChart s.opp (A h).arc z = (A h).retained.chart z := fun z => by
      have := N3_2.wallChart_spec hret_spec z.2; rwa [N3_2.fill_at _ z.2] at this
    have hex_tr : (((A h).down.arc).map exchange).trace ⊆ closure half := by
      rw [N17_2Chart.map_eq hK hgd.2.1.2.2 N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
      rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hgd.2.1.2.2 (N17_2Chart.rep_mem_trace _ t))
    rw [N42_1RecordOperations.mapCurve_eq hret_c hret_eq hex_tr,
      N17_2Chart.map_map hK hK hgd.2.1.2.2 N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange hret_c]
    rfl
  have hae_both : AEMeasurable (bothPasses k s v) P := h1_aem.prodMk hdnArc_aem
  have hm_map_qM : AEMeasurable (fun ab : WalkPair => (ab.1.map qM.chart, ab.2.map qM.chart))
      (directWalkLaw k s v) := by
    have h_m : Measurable (fun ab : WalkPair =>
        (N42_1RecordOperations.mapCurve (wallChart s M) ab.1,
          N42_1RecordOperations.mapCurve (wallChart s M) ab.2)) :=
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_fst)).prodMk
        (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_snd))
    have htr_m : MeasurableSet {ab : WalkPair | ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half} :=
      ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst).inter
        ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd)
    have htr_ae : ∀ᵐ ab ∂directWalkLaw k s v, ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half := by
      unfold directWalkLaw
      rw [Measure.ae_map_iff hae_both htr_m]
      filter_upwards [hgood_ae] with h ⟨hg, hgd, -⟩
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hdn_tr : (A h).downArc.trace ⊆ closure half := by
        have hret_c := hg.2.2.2.2.1.2.2.2.2.1.1.1.2
        have hret_cl : MapsTo (A h).retained.chart (closure half) (closure half) := fun z hz => by
          have := N6_6Branch.closed_image hg.2.2.2.2.1
          have hsub : closure (onSphere (A h).retained.dom) ⊆ closure half :=
            closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1
          exact hsub (this ▸ mem_image_of_mem _ hz)
        rw [Pass.downArc, N17_2Chart.map_eq hK hgd.2.1.2.2 (hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange),
          N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact hret_cl (N3_2.mapsTo_exchange (hgd.2.1.2.2 (N17_2Chart.rep_mem_trace _ t)))
      exact ⟨hg.2.1.2.2, hdn_tr⟩
    exact h_m.aemeasurable.congr (htr_ae.mono fun ab ⟨h1, h2⟩ =>
      Prod.ext (N42_1RecordOperations.mapCurve_eq hch_c hch_eq h1)
        (N42_1RecordOperations.mapCurve_eq hch_c hch_eq h2))
  have hμ_eq : bufferedWalks k s u M = P.map (fun h => (((A h).arc).map qM.chart, ((A h).downArc).map qM.chart)) := by
    unfold bufferedWalks directWalkLaw
    exact AEMeasurable.map_map_of_aemeasurable hm_map_qM hae_both
  have hPhi_aem : AEMeasurable (fun h => (((A h).arc).map qM.chart, ((A h).downArc).map qM.chart)) P :=
    hm_map_qM.comp_aemeasurable hae_both
  have hμ_prob : IsProbabilityMeasure (bufferedWalks k s u M) := by
    rw [hμ_eq]; exact (Measure.isProbabilityMeasure_map_iff hPhi_aem).2 hP_prob
  -- Safety and `physRemaining` properties via `SafeWalks_of_good`, `retained_stripChart_eq_incident_dil`, `physRemaining_props_of_good`!
  have hgood_P : ∀ᵐ h ∂P,
      let U := (A h).arc.map qM.chart
      let V := (A h).downArc.map qM.chart
      SafeWalks s M (U, V) ∧
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      physDescribes s u U (physRemaining s u U) ∧
      (physRemaining s u U).valid ∧ (physRemaining s u U).bottom = 0 ∧
      (physRemaining s u U).top = 0 ∧
      (∀ x : ℝ, 0 ≤ x → (physRemaining s u U).val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → (physRemaining s u U).val x = 0) := by
    filter_upwards [hgood_ae] with h ⟨hg, hgd, -⟩
    have hsafe := SafeWalks_of_good hMs hMh hMfree hg hgd
    obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree rfl hg
    obtain ⟨hWsub, hMsub⟩ := retained_dom_and_M_subset hMs hMh hMfree rfl hg
    obtain ⟨a, ha, hdil_eq⟩ := retained_stripChart_eq_incident_dil hMs hMh hMfree rfl hg hMsub hWsub
    have hM₁_eq : pocketPullback s ((A h).arc.map qM.chart) M =
        M.map (InverseOn (incident ((A h).arc.map qM.chart) s.opp.sign).chart (closure half)) := by
      set U := (A h).arc.map qM.chart
      set qU := incident U s.opp.sign
      obtain ⟨hU_spec, hqU, _, hqU_f, hqU_l, _, _, _, _⟩ := incident_side_of_free hUs hUh hUfree
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hK_qU : IsCompact (closure (onSphere qU.dom)) := isClosed_closure.isCompact
      have hqU_cl : qU.chart '' closure half = closure (onSphere qU.dom) := N6_6Branch.closed_image hqU
      have hqU_pc := hqU.2.2.2.2.1.1.1.2
      have hqU_pi := hqU.2.2.2.2.1.2
      have hinvU_c : ContinuousOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        rw [← hqU_cl]; exact N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
      have hinvU_i : InjOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        intro x hx y hy hxy
        rw [← hqU_cl] at hx hy; obtain ⟨u₁, hu₁, rfl⟩ := hx; obtain ⟨u₂, hu₂, rfl⟩ := hy
        rw [N6_6Branch.inverse_at hqU hu₁, N6_6Branch.inverse_at hqU hu₂] at hxy; rw [hxy]
      set c₀ := M.map (InverseOn qU.chart (closure half))
      have hc₀_tr : c₀.trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK_qU hMsub hinvU_c, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩
        obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
        change InverseOn qU.chart (closure half) (M.rep t) ∈ closure half
        rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl
      have hc₀_map : c₀.map qU.chart = M := by
        rw [N17_2Chart.map_map hK_qU hK hMsub hinvU_c (by
            rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
            rw [N6_6Branch.inverse_at hqU hycl]; exact hycl) hqU_pc]
        rw [N17_2Chart.map_eq hK_qU hMsub (hqU_pc.comp hinvU_c (by
            rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
            rw [N6_6Branch.inverse_at hqU hycl]; exact hycl))]
        have hrep := N17_2Chart.ofRaw_rep M
        conv_rhs => rw [← hrep]
        congr 1; ext t
        obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
        change qU.chart (InverseOn qU.chart (closure half) (M.rep t)) = M.rep t
        rw [← hy, N6_6Branch.inverse_at hqU hycl]
      obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK_qU hMsub hinvU_c hinvU_i hMs
      have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
      have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
      have hc₀_in : halfChord c₀ :=
        ⟨by rw [hst, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
         by rw [hfn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, hc₀_tr⟩
      unfold pocketPullback
      cases s with
      | left => exact readRight_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
      | right => exact N3_2.readLeft_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
    rw [← hM₁_eq] at hdil_eq
    obtain ⟨hdesc, hv1, hbot, htop, hle, hze⟩ := physRemaining_props_of_good hu hMs hMh hMfree ha hg hdil_eq
    exact ⟨hsafe, hUs, hUh, hUfree, hdesc, hv1, hbot, htop, hle, hze⟩
  -- Push `hgood_P` forward to `bufferedWalks k s u M` via `ae_map_of_ae_on`? Wait: check `SafeWalks` / `physDescribes`:
  -- Instead of proving `MeasurableSet SafeWalks`, `ae_of_ae_map` goes backwards, while forwards `ae` under `P.map f` holds
  -- for ANY `Q : WalkPair → Prop`? NO, `∀ᵐ y ∂P.map f, Q y` means `P.map f {y | ¬ Q y} = 0`, which is `P (f ⁻¹' {y | ¬ Q y}) = 0`
  -- ONLY if `{y | ¬ Q y}` is measurable (or using `Measure.map_apply_le` — WAIT: `μ.map f S ≤ μ (f ⁻¹' S)` holds for ALL `S`
  -- by outer-measure monotonicity of `Measure.map` (`Measure.le_map_apply` goes the OTHER way: `μ (f ⁻¹' S) ≤ μ.map f S`!)!).
  -- So to prove `∀ᵐ W ∂P.map f, Q W` we pass a `MeasurableSet` subset of `{W | Q W}` — OR notice:
  -- For `SafeWalks s M (U, V)`: EVERY conjunct of `SafeWalks s M` IS MEASURABLE!
  --   * `halfChord`, `Simple`, `Disjoint trace M.openTrace`, `trace ⊆ closure dom` are ALL measurable!
  -- And for `physDescribes s u U (physRemaining s u U)`: we ONLY need `U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧ ...`
  -- Wait: for `physDescribes` we already know `remCode s (u, U) = physRemaining s u U`!
  -- Even simpler: prove `hSafe_ae` via `MeasurableSet {W | SafeWalks s M W}` and prove `hGiven_V` directly on `P`!
  have hSafe_m : MeasurableSet {W : WalkPair | SafeWalks s M W} := by
    have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
      (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
        ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
    have hm_dom : MeasurableSet {c : Curve | c.trace ⊆ closure (onSphere (incident M s.sign).dom)} :=
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have hm_disjM : MeasurableSet {c : Curve | Disjoint c.trace M.openTrace} := by
      have hrep : M.openTrace = (fun u : unitInterval => M.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
        have hr := N17_2Chart.ofRaw_rep M
        conv_lhs => rw [← hr]
        exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hMs)
      rw [hrep]
      exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
    have heq : {W : WalkPair | SafeWalks s M W} =
        {W | halfChord W.1} ∩ {W | halfChord W.2.rev} ∩ {W | W.1.Simple} ∩ {W | W.2.Simple} ∩
        ({W | Disjoint W.1.trace M.openTrace} ∩ {W | Disjoint W.2.trace M.openTrace}) ∩
        {W | W.1.trace ⊆ closure (onSphere (incident M s.sign).dom)} ∩
        {W | W.2.trace ⊆ closure (onSphere (incident M s.sign).dom)} := by
      ext ⟨W1, W2⟩; simp [SafeWalks, Set.disjoint_union_left, and_assoc]
    rw [heq]
    exact ((((((hm_hc.preimage measurable_fst).inter ((measurable_rev.comp measurable_snd) hm_hc)).inter
      (N4_5I.measurableSet_simple.preimage measurable_fst)).inter
      (N4_5I.measurableSet_simple.preimage measurable_snd)).inter
      ((hm_disjM.preimage measurable_fst).inter (hm_disjM.preimage measurable_snd))).inter
      (hm_dom.preimage measurable_fst)).inter (hm_dom.preimage measurable_snd)
  have hSafe_ae : ∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W := by
    rw [hμ_eq, Measure.ae_map_iff hPhi_aem hSafe_m]
    exact hgood_P.mono fun _ h => h.1
  -- Now prove the `Given` for `V' = downPullbackEx s U V` given `U` under `bufferedWalks k s u M`!
  have hGiven_fV : Given (bufferedWalks k s u M) Prod.fst
      (fun uv => downPullbackEx s uv.1 uv.2)
      (fun U => upWalkCode k hk.1 s.opp (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))) := by
    -- Push `hfresh.2` (`Given P ((), endHistory, s, remaining) noise (passWord.field)`) through `turnedMap k s`
    -- and then through the jointly measurable map `Ψ`!
    let Z : HField → (ℕ → Curve × Word × Bool × SphereMap) × Wall := fun h => ((A h).endHistory, (A h).remaining)
    have hZ_aem : AEMeasurable Z P :=
      ((measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1).prodMk hrem_aem
    have hG_tf : Given P Z (fun h => (A h).turnedField) (fun z => (passWord k s.opp z.2.flip).field k) := by
      -- Push `hfresh.2` through `turnedMap k s` using `turnedField_law_eq_passWord`!
      have hG1 := given_map_snd htf_m hfresh.2
      have hK_aem : AEMeasurable (fun z : (ℕ → Curve × Word × Bool × SphereMap) × Wall =>
          (passWord k s.opp z.2.flip).field k) (P.map Z) := by
        let L := (N5_3.exists_word_field_kernel k hk.1).choose
        have hLm := (N5_3.exists_word_field_kernel k hk.1).choose_spec.1
        have h_m : Measurable (fun z : (ℕ → Curve × Word × Bool × SphereMap) × Wall =>
            L (passWordCode k s.opp (flipCode z.2))) :=
          hLm.comp ((measurable_passWordCode k s.opp).comp (measurable_flipCode.comp measurable_snd))
        refine h_m.aemeasurable.congr ?_
        -- `z.2` is `A.remaining`, which is valid for `P`-a.e. `h`!
        have hv_m : MeasurableSet {w : Wall | w.valid} := by
          -- Countable union over `w.steps.length = n` of strict monotonicity & positivity!
          have he : {w : Wall | w.valid} =
              ⋃ n : ℕ, {w | w.steps.length = n} ∩
                (⋂ i : Fin n, {w | 0 < (w.steps.getD i.1 (0, 0)).1}) ∩
                (⋂ i : Fin n, ⋂ j : Fin n, {w | i.1 < j.1 → (w.steps.getD i.1 (0, 0)).1 < (w.steps.getD j.1 (0, 0)).1}) := by
            ext w; simp only [Wall.valid, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
            constructor
            · rintro ⟨hsm, hpos⟩
              refine ⟨w.steps.length, ⟨rfl, fun i => ?_⟩, fun i j hij => ?_⟩
              · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hpos i
              · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm hij
            · rintro ⟨n, ⟨rfl, hpos⟩, hsm⟩
              refine ⟨fun i j hij => ?_, fun i => ?_⟩
              · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm i j hij
              · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hpos i
          rw [he]
          refine MeasurableSet.iUnion fun n => ?_
          have hlen := (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n)
          have h1 := MeasurableSet.iInter fun i : Fin n =>
            measurableSet_lt measurable_const (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))
          have h2 := MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun j : Fin n => by
            by_cases hij : i.1 < j.1
            · simp only [hij, true_implies]
              exact measurableSet_lt
                (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))
                (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp measurable_wall_steps))
            · simp only [hij, false_implies]; exact MeasurableSet.univ
          exact (hlen.inter h1).inter h2
        have hv_ae : ∀ᵐ z ∂P.map Z, z.2.valid := by
          rw [Measure.ae_map_iff hZ_aem (hv_m.preimage measurable_snd)]
          exact hgood_ae.mono fun _ hg => hg.1.2.2.2.2.2.2.1.1
        filter_upwards [hv_ae] with z hz
        rw [flipCode_eq hz, passWordCode_eq k s.opp (Wall.valid_flip hz)]
        exact (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ (passWord_ordered (Wall.valid_flip hz) k s.opp)
      have hK_prob : ∀ᵐ z ∂P.map Z, IsProbabilityMeasure ((passWord k s.opp z.2.flip).field k) :=
        Filter.Eventually.of_forall fun z => N7_1F.isProb_word k _
      refine ⟨hZ_aem, htf_m.comp_aemeasurable hnoise_aem, hK_aem, hK_prob, fun S B hS hB => ?_⟩
      let S' : Set (Unit × (ℕ → Curve × Word × Bool × SphereMap) × Side × Wall) :=
        {q | (q.2.1, q.2.2.2) ∈ S}
      have hS' : MeasurableSet S' :=
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))) hS
      have hpre : {h : HField | Z h ∈ S ∧ (A h).turnedField ∈ B} =
          {h : HField | ((), (A h).endHistory, (A h).side, (A h).remaining) ∈ S' ∧ (A h).turnedField ∈ B} := rfl
      rw [hpre, hG1.2.2.2.2 S' B hS' hB]
      refine setLIntegral_congr_fun_ae (by exact hZ_aem.nullMeasurable hS) ?_
      -- Use `turnedField_law_eq_passWord` on `A.remaining.valid`!
      filter_upwards [hgood_ae] with h ⟨hg, -, -⟩ _
      exact congrFun (congrArg (fun ν : Measure HField => ν B) (turnedField_law_eq_passWord hk.1 hg.2.2.2.2.2.2.1.1))
    -- Now push `hG_tf` forward through the jointly measurable map `Ψ (z, h')`!
    let arcOf : (ℕ → Curve × Word × Bool × SphereMap) → Curve := fun hist =>
      (hist (sInf {m : ℕ | (hist m).2.2.1 = true})).1
    have harcOf_m : Measurable arcOf := by
      let D : ℕ → Set (ℕ → Curve × Word × Bool × SphereMap) := fun n =>
        {hist | sInf {m : ℕ | (hist m).2.2.1 = true} = n}
      have hdone_m : ∀ m : ℕ, MeasurableSet {hist : ℕ → Curve × Word × Bool × SphereMap | (hist m).2.2.1 = true} := fun m =>
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply m)) (MeasurableSet.singleton true)
      have hDm : ∀ n : ℕ, MeasurableSet (D n) := fun n => by
        by_cases hn0 : n = 0
        · subst hn0
          have heq : D 0 = {hist | (hist 0).2.2.1 = true} ∪ ⋂ m : ℕ, {hist | (hist m).2.2.1 = true}ᶜ := by
            ext hist; simp only [D, mem_setOf_eq, mem_union, mem_iInter, mem_compl_iff]
            by_cases hne : {m : ℕ | (hist m).2.2.1 = true}.Nonempty
            · constructor
              · intro h0; left; have := Nat.sInf_mem hne; rwa [h0] at this
              · rintro (h0 | hall)
                · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
                · obtain ⟨m, hm⟩ := hne; exact absurd hm (hall m)
            · have hemp := Set.not_nonempty_iff_eq_empty.1 hne
              rw [hemp, Nat.sInf_empty]
              exact ⟨fun _ => Or.inr fun m hm => by have : m ∈ (∅ : Set ℕ) := hemp ▸ hm; exact this, fun _ => rfl⟩
          rw [heq]; exact (hdone_m 0).union (MeasurableSet.iInter fun m => (hdone_m m).compl)
        · have heq : D n = {hist | (hist n).2.2.1 = true} ∩ ⋂ m ∈ Finset.range n, {hist | (hist m).2.2.1 = true}ᶜ := by
            ext hist; simp only [D, mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
            constructor
            · intro hsn
              have hne : {m : ℕ | (hist m).2.2.1 = true}.Nonempty := by
                by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty] at hsn; exact hn0 hsn.symm
              refine ⟨hsn ▸ Nat.sInf_mem hne, fun m hm hmt => by have := Nat.sInf_le hmt; omega⟩
            · rintro ⟨hnt, hprev⟩
              refine le_antisymm (Nat.sInf_le hnt) (le_csInf ⟨n, hnt⟩ fun m hm => ?_)
              by_contra hlt; push_neg at hlt; exact hprev m hlt hm
          rw [heq]; exact (hdone_m n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun m _ => (hdone_m m).compl)
      refine measurable_of_measurable_union_cover D hDm (by ext hist; simp [D]) fun n => ?_
      have heq : (D n).restrict arcOf = (D n).restrict (fun hist => (hist n).1) := by
        funext ⟨hist, hp⟩; simp only [restrict_apply, D, mem_setOf_eq, arcOf] at hp ⊢; rw [hp]
      rw [heq]; exact (measurable_fst.comp (measurable_pi_apply n)).restrict
    let UOf : (ℕ → Curve × Word × Bool × SphereMap) → Curve := fun hist =>
      N42_1RecordOperations.mapCurve (wallChart s M) (arcOf hist)
    have hUOf_m : Measurable UOf :=
      N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk harcOf_m)
    let Ψ : ((ℕ → Curve × Word × Bool × SphereMap) × Wall) × HField → Curve := fun q =>
      let U := UOf q.1.1
      let dn_raw := upArcCode k s.opp (flipCode q.1.2, q.2)
      let dn_arc := N42_1RecordOperations.mapCurve (wallChart s.opp (arcOf q.1.1)) (dn_raw.map exchange)
      let V := N42_1RecordOperations.mapCurve (wallChart s M) dn_arc
      downPullbackEx s U V
    have hΨ_m : Measurable Ψ := by
      have hm_U : Measurable (fun q : ((ℕ → Curve × Word × Bool × SphereMap) × Wall) × HField => UOf q.1.1) :=
        hUOf_m.comp (measurable_fst.comp measurable_fst)
      have hm_dn : Measurable (fun q : ((ℕ → Curve × Word × Bool × SphereMap) × Wall) × HField =>
          upArcCode k s.opp (flipCode q.1.2, q.2)) :=
        (measurable_upArcCode s.opp hsamp).comp
          ((measurable_flipCode.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have hm_dnArc : Measurable (fun q : ((ℕ → Curve × Word × Bool × SphereMap) × Wall) × HField =>
          N42_1RecordOperations.mapCurve (wallChart s.opp (arcOf q.1.1)) ((upArcCode k s.opp (flipCode q.1.2, q.2)).map exchange)) :=
        N42_1RecordOperations.measurable_mapCurve.comp
          (((measurable_wallChart s.opp).comp (harcOf_m.comp (measurable_fst.comp measurable_fst))).prodMk
            (measurable_map_exchange.comp hm_dn))
      have hm_V : Measurable (fun q : ((ℕ → Curve × Word × Bool × SphereMap) × Wall) × HField =>
          N42_1RecordOperations.mapCurve (wallChart s M)
            (N42_1RecordOperations.mapCurve (wallChart s.opp (arcOf q.1.1)) ((upArcCode k s.opp (flipCode q.1.2, q.2)).map exchange))) :=
        N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk hm_dnArc)
      exact (measurable_downPullbackEx s).comp (hm_U.prodMk hm_V)
    -- Disintegrate `hG_tf` via `N1_1.map_pair_eq_compProd` and push through `Ψ`!
    obtain ⟨κ_tf, hκM, hκae, hpair_eq⟩ := N1_1.map_pair_eq_compProd hG_tf
    haveI : IsMarkovKernel κ_tf := hκM
    -- Check that for `P`-a.e. `h`, `Ψ (Z h, (A h).turnedField) = downPullbackEx s U V`
    -- AND pushing `(passWord k s.opp (A h).remaining.flip).field k` through `Ψ (Z h, ·)` equals `upWalkCode ...`!
    have hΨ_pt : ∀ᵐ h ∂P,
        Ψ (Z h, (A h).turnedField) =
          downPullbackEx s (((A h).arc).map qM.chart) (((A h).downArc).map qM.chart) ∧
        UOf (Z h).1 = ((A h).arc).map qM.chart ∧
        ((passWord k s.opp (Z h).2.flip).field k).map (fun h' => Ψ (Z h, h')) =
          upWalkCode k hk.1 s.opp (flipCode (remCode s (u, ((A h).arc).map qM.chart)),
            revEx (pocketPullback s (((A h).arc).map qM.chart) M)) := by
      filter_upwards [hgood_ae, hdn_ae] with h ⟨hg, hgd, -⟩ hdn_eq
      have harc_eq : arcOf (Z h).1 = (A h).arc := rfl
      have hU_eq : UOf (Z h).1 = ((A h).arc).map qM.chart := by
        dsimp only [UOf]; rw [harc_eq]
        exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq hg.2.1.2.2
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hret_spec := (incident_side_of_free hg.2.2.1 hg.2.1 (disjoint_left.2 fun x hx hxr =>
        disjoint_left.1 hg.2.2.2.1 hx ⟨x, hxr, rfl⟩)).1
      have hret_c := hg.2.2.2.2.1.2.2.2.2.1.1.1.2
      have hret_eq : ∀ z : N42_1ChartRead.K, wallChart s.opp (A h).arc z = (A h).retained.chart z := fun z => by
        have := N3_2.wallChart_spec hret_spec z.2; rwa [N3_2.fill_at _ z.2] at this
      have hret_cl : MapsTo (A h).retained.chart (closure half) (closure half) := fun z hz => by
        have := N6_6Branch.closed_image hg.2.2.2.2.1
        have hsub : closure (onSphere (A h).retained.dom) ⊆ closure half :=
          closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1
        exact hsub (this ▸ mem_image_of_mem _ hz)
      have hV_eq : ∀ c : Curve, c.trace ⊆ closure half →
          N42_1RecordOperations.mapCurve (wallChart s M)
            (N42_1RecordOperations.mapCurve (wallChart s.opp (A h).arc) (c.map exchange)) =
            (c.map ((A h).retained.chart ∘ exchange)).map qM.chart := fun c hctr => by
        have hex_tr : (c.map exchange).trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK hctr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hctr (N17_2Chart.rep_mem_trace _ t))
        have hdn_tr : (c.map ((A h).retained.chart ∘ exchange)).trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK hctr (hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange),
            N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact hret_cl (N3_2.mapsTo_exchange (hctr (N17_2Chart.rep_mem_trace _ t)))
        rw [N42_1RecordOperations.mapCurve_eq hret_c hret_eq hex_tr,
          N17_2Chart.map_map hK hK hctr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange hret_c,
          N42_1RecordOperations.mapCurve_eq hch_c hch_eq hdn_tr]
      have hpt1 : Ψ (Z h, (A h).turnedField) =
          downPullbackEx s (((A h).arc).map qM.chart) (((A h).downArc).map qM.chart) := by
        dsimp only [Ψ]
        rw [hU_eq, harc_eq, flipCode_eq hg.2.2.2.2.2.2.1.1, hdn_eq, hV_eq _ hgd.2.1.2.2]
        rfl
      -- Now identify `((passWord k s.opp (Z h).2.flip).field k).map (fun h' => Ψ (Z h, h'))`!
      set U := ((A h).arc).map qM.chart
      set qU := incident U s.opp.sign
      set M₁' := revEx (pocketPullback s U M)
      set q' := incident M₁' s.opp.sign
      obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree rfl hg
      obtain ⟨hWsub, hMsub⟩ := retained_dom_and_M_subset hMs hMh hMfree rfl hg
      obtain ⟨a, ha, hdil_eq0⟩ := retained_stripChart_eq_incident_dil hMs hMh hMfree rfl hg hMsub hWsub
      obtain ⟨hU_spec, hqU, _, hqU_f, hqU_l, _, _, _, _⟩ := incident_side_of_free hUs hUh hUfree
      have hqU_cl : qU.chart '' closure half = closure (onSphere qU.dom) := N6_6Branch.closed_image hqU
      have hqU_pc := hqU.2.2.2.2.1.1.1.2
      have hqU_pi := hqU.2.2.2.2.1.2
      have hK_qU : IsCompact (closure (onSphere qU.dom)) := isClosed_closure.isCompact
      have hinvU_c : ContinuousOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        rw [← hqU_cl]; exact N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
      have hinvU_i : InjOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        intro x hx y hy hxy
        rw [← hqU_cl] at hx hy; obtain ⟨u₁, hu₁, rfl⟩ := hx; obtain ⟨u₂, hu₂, rfl⟩ := hy
        rw [N6_6Branch.inverse_at hqU hu₁, N6_6Branch.inverse_at hqU hu₂] at hxy; rw [hxy]
      have hM₁_eq : pocketPullback s U M = M.map (InverseOn qU.chart (closure half)) := by
        set c₀ := M.map (InverseOn qU.chart (closure half))
        have hc₀_tr : c₀.trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK_qU hMsub hinvU_c, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩
          obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
          change InverseOn qU.chart (closure half) (M.rep t) ∈ closure half
          rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl
        have hc₀_map : c₀.map qU.chart = M := by
          rw [N17_2Chart.map_map hK_qU hK hMsub hinvU_c (by
              rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
              rw [N6_6Branch.inverse_at hqU hycl]; exact hycl) hqU_pc]
          rw [N17_2Chart.map_eq hK_qU hMsub (hqU_pc.comp hinvU_c (by
              rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
              rw [N6_6Branch.inverse_at hqU hycl]; exact hycl))]
          have hrep := N17_2Chart.ofRaw_rep M
          conv_rhs => rw [← hrep]
          congr 1; ext t
          obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
          change qU.chart (InverseOn qU.chart (closure half) (M.rep t)) = M.rep t
          rw [← hy, N6_6Branch.inverse_at hqU hycl]
        obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK_qU hMsub hinvU_c hinvU_i hMs
        have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
        have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
        have hc₀_in : halfChord c₀ :=
          ⟨by rw [hst, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
           by rw [hfn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, hc₀_tr⟩
        unfold pocketPullback
        cases s with
        | left => exact readRight_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
        | right => exact N3_2.readLeft_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
      have hdil_eq : EqOn (exchange ∘ InverseOn qU.chart (closure half) ∘ qM.chart ∘ (A h).retained.chart ∘ exchange)
          (q'.chart ∘ dilation a) (closure half) := by
        simpa only [← hM₁_eq] using hdil_eq0
      obtain ⟨hdesc, halg⟩ := remaining_flip_eq_physRemaining_inSide_dil hu hMs hMh hMfree ha hg hdil_eq
      have hrem_code : remCode s (u, U) = physRemaining s u U := remCode_eq_physRemaining hUs hUh hUfree hdesc
      have hrem_flip_v : (Z h).2.flip.valid := Wall.valid_flip hg.2.2.2.2.2.2.1.1
      obtain ⟨_, hP'_prob, hgood'_ae, hfresh', _, _⟩ := h73 s.opp (Z h).2.flip hrem_flip_v
      haveI : IsProbabilityMeasure ((passWord k s.opp (Z h).2.flip).field k) := hP'_prob
      have harc'_ae := upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
        (Filter.Eventually.of_forall fun _ => hrem_flip_v) hfresh'
      -- Obtain `M₁'` simplicity/freedom for `q'.chart` continuity and `upWalkCode_eq`!
      have hM₁'_free : M₁'.Simple ∧ halfChord M₁' ∧ Disjoint M₁'.realTrace s.opp.ray := by
        obtain ⟨hM₁s, hM₁st, hM₁fn, hM₁op⟩ := map_ends_and_openTrace hK_qU hMsub hinvU_c hinvU_i hMs
        rw [← hM₁_eq] at hM₁s hM₁st hM₁fn hM₁op
        have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
        have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
        have hM₁h : halfChord (pocketPullback s U M) :=
          ⟨by rw [hM₁st, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
           by rw [hM₁fn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, by
             rw [hM₁_eq, N17_2Chart.map_eq hK_qU hMsub hinvU_c, N4_1.trace_ofRaw]
             rintro _ ⟨t, rfl⟩
             obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
             change InverseOn qU.chart (closure half) (M.rep t) ∈ closure half
             rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl⟩
        have hex_inj : InjOn exchange (closure half) := fun x _ y _ hxy => by
          have := congrArg exchange hxy; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
        have hM₁r_tr := N3_2.trace_rev_subset isClosed_closure hM₁h.2.2
        obtain ⟨hM₁'s, hM₁'st, hM₁'fn, hM₁'op⟩ := map_ends_and_openTrace hK hM₁r_tr
          N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hM₁s)
        have hM₁'h : halfChord M₁' :=
          ⟨by rw [hM₁'st, start_rev_curve, hM₁h.2.1, exchange_pole],
           by rw [hM₁'fn, finish_rev_curve, hM₁h.1, exchange_pt_zero], by
             rw [show M₁' = (pocketPullback s U M).rev.map exchange from rfl,
               N17_2Chart.map_eq hK hM₁r_tr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
             rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hM₁r_tr (N17_2Chart.rep_mem_trace _ t))⟩
        refine ⟨hM₁'s, hM₁'h, disjoint_left.2 fun x hx hxr => ?_⟩
        change realPt x ∈ M₁'.trace at hx
        have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
          have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
        have hx_open : realPt x ∈ M₁'.openTrace := by
          rw [trace_eq_ends_union_openTrace, hM₁'h.1, hM₁'h.2.1] at hx
          rcases hx with (h0 | h1) | ho
          · exact absurd h0 hx_ne0
          · exact absurd h1 (OnePoint.coe_ne_infty _)
          · exact ho
        rw [hM₁'op, openTrace_rev_curve hM₁s] at hx_open
        obtain ⟨w, hwM₁, hwx⟩ := hx_open
        have hw_eq : w = exchange (realPt x) := by rw [← hwx, N3_2.exchange_exchange]
        have hsopp : s.opp.opp = s := by cases s <;> rfl
        have hw_s : w ∈ s.physicalRay := by
          rw [hw_eq]; have : exchange '' s.opp.physicalRay = s.physicalRay := by rw [exchange_physicalRay s.opp, hsopp]
          rw [← this]; exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
        obtain ⟨-, -, -, -, -, -, -, -, hqU_bank⟩ := incident_side_of_free hUs hUh hUfree
        have hqUw_U : qU.chart w ∈ U.openTrace := by
          have hb := hqU_bank; rw [hsopp] at hb; rw [← hb]; exact mem_image_of_mem _ hw_s
        obtain ⟨m, hmM, hwm⟩ := hM₁op ▸ hwM₁
        obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hMsub (openTrace_subset_trace M hmM)
        rw [N6_6Branch.inverse_at hqU hycl] at hwm
        have hm_in_U : qU.chart y ∈ U.openTrace := hwm ▸ hqUw_U
        obtain ⟨-, -, -, hqM_f, hqM_l, -, -, -, hqM_bank⟩ := incident_side_of_free hMs hMh hMfree
        have hqM_sc : StripChart qM.chart (onSphere qM.dom) (pt 0) pole := by
          have := hqM.2.2.2.2.1; rwa [hqM_f, hqM_l, hMh.1, hMh.2.1] at this
        have hUop_eq : U.openTrace = qM.chart '' (A h).arc.openTrace :=
          (map_ends_and_openTrace hK hg.2.1.2.2 hqM_sc.1.1.1.1.2 hqM_sc.2 hg.2.2.1).2.2.2
        rw [hUop_eq] at hm_in_U
        obtain ⟨z, hzA, hzm⟩ := hm_in_U
        rw [← hqM_bank] at hmM
        obtain ⟨z', hz'opp, hz'm⟩ := hmM
        have hzz' : z = z' := hqM_sc.2 (hg.2.1.2.2 (openTrace_subset_trace (A h).arc hzA))
          (by obtain ⟨t, -, rfl⟩ := hz'opp; exact N9_8.realPt_mem_closure_half t) (hzm.trans hz'm.symm)
        exact disjoint_left.1 hg.2.2.2.1 (openTrace_subset_trace (A h).arc hzA) (hzz' ▸ hz'opp)
      obtain ⟨-, hq', -, -, -, -, -, -, -⟩ := incident_side_of_free hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2
      have hq'_pc := hq'.2.2.2.2.1.1.1.2
      -- For `P'`-a.e. `h'`, `Ψ (Z h, h') = (((upPass k s.opp (Z h).2.flip h').arc).map (dilation a)).map q'.chart`!
      have hΨ_dil : ∀ᵐ h' ∂(passWord k s.opp (Z h).2.flip).field k,
          Ψ (Z h, h') = (((upPass k s.opp (Z h).2.flip h').arc).map (dilation a)).map q'.chart := by
        have hret_dom_sub : qM.chart '' closure (onSphere (A h).retained.dom) ⊆ closure (onSphere qU.dom) := by
          have hsub_cl : closure (onSphere (A h).retained.dom) ⊆ closure half :=
            closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1
          rintro _ ⟨x, hx, rfl⟩
          exact (closure_mono hWsub) ((image_closure_subset_closure_image hch_c) ⟨x, hx, hsub_cl hx, rfl⟩)
        have hcomp_maps : MapsTo (qM.chart ∘ (A h).retained.chart ∘ exchange) (closure half) (closure (onSphere qU.dom)) :=
          fun z hz => hret_dom_sub ⟨(A h).retained.chart (exchange z),
            N6_6Branch.closed_image hg.2.2.2.2.1 ▸ mem_image_of_mem _ (N3_2.mapsTo_exchange hz), rfl⟩
        have hcomp_c : ContinuousOn (qM.chart ∘ (A h).retained.chart ∘ exchange) (closure half) :=
          hch_c.comp (hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
            (fun z hz => hret_cl (N3_2.mapsTo_exchange hz))
        have hcomp_i : InjOn (qM.chart ∘ (A h).retained.chart ∘ exchange) (closure half) := by
          have hqM_pi := hqM.2.2.2.2.1.2
          have hret_pi := hg.2.2.2.2.1.2.2.2.2.1.2
          have hex_i : InjOn exchange (closure half) := fun x _ y _ hxy => by
            have := congrArg exchange hxy; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
          intro x hx y hy hxy
          exact hex_i hx hy (hret_pi (N3_2.mapsTo_exchange hx) (N3_2.mapsTo_exchange hy)
            (hqM_pi (hret_cl (N3_2.mapsTo_exchange hx)) (hret_cl (N3_2.mapsTo_exchange hy)) hxy))
        filter_upwards [hgood'_ae, harc'_ae] with h' ⟨hg', -, -⟩ ha'
        set c := (upPass k s.opp (Z h).2.flip h').arc
        have hc_tr : c.trace ⊆ closure half := hg'.2.1.2.2
        have hc_V : (c.map ((A h).retained.chart ∘ exchange)).map qM.chart =
            c.map (qM.chart ∘ (A h).retained.chart ∘ exchange) :=
          N17_2Chart.map_map hK hK hc_tr (hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
            (fun z hz => hret_cl (N3_2.mapsTo_exchange hz)) hch_c
        have hV_simp : (c.map (qM.chart ∘ (A h).retained.chart ∘ exchange)).Simple :=
          (map_ends_and_openTrace hK hc_tr hcomp_c hcomp_i hg'.2.2.1).1
        have hV_sub : (c.map (qM.chart ∘ (A h).retained.chart ∘ exchange)).trace ⊆ closure (onSphere qU.dom) := by
          rw [N17_2Chart.map_eq hK hc_tr hcomp_c, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact hcomp_maps (hc_tr (N17_2Chart.rep_mem_trace c t))
        -- Identify `downPullbackEx s U (c.map (qM.chart ∘ A.retained.chart ∘ exchange)) = c_pb.map exchange`!
        set c_pb := c.map (InverseOn qU.chart (closure half) ∘ qM.chart ∘ (A h).retained.chart ∘ exchange)
        have hpb_eq : (pocketPullback s U (c.map (qM.chart ∘ (A h).retained.chart ∘ exchange)).rev).rev = c_pb := by
          have hpb_c : ContinuousOn (InverseOn qU.chart (closure half) ∘ qM.chart ∘ (A h).retained.chart ∘ exchange) (closure half) :=
            hinvU_c.comp hcomp_c hcomp_maps
          have hpb_tr : c_pb.trace ⊆ closure half := by
            rw [N17_2Chart.map_eq hK hc_tr hpb_c, N4_1.trace_ofRaw]
            rintro _ ⟨t, rfl⟩
            obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hcomp_maps (hc_tr (N17_2Chart.rep_mem_trace c t))
            change InverseOn qU.chart (closure half) _ ∈ closure half
            rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl
          have hpb_map : c_pb.map qU.chart = c.map (qM.chart ∘ (A h).retained.chart ∘ exchange) := by
            rw [N17_2Chart.map_map hK hK hc_tr hpb_c (fun z hz => by
              obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hcomp_maps hz
              change InverseOn qU.chart (closure half) _ ∈ closure half
              rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl) hqU_pc]
            rw [N17_2Chart.map_eq hK hc_tr (hqU_pc.comp hpb_c (fun z hz => by
              obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hcomp_maps hz
              change InverseOn qU.chart (closure half) _ ∈ closure half
              rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl)),
              N17_2Chart.map_eq hK hc_tr hcomp_c]
            congr 1; ext t
            obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hcomp_maps (hc_tr (N17_2Chart.rep_mem_trace c t))
            change qU.chart (InverseOn qU.chart (closure half) _) = _
            rw [← hy, N6_6Branch.inverse_at hqU hycl]
          have hpb_st : c_pb.start = pole := by
            have h1 := hdil_eq N6_6.pt_zero_mem_closure_half
            have h2 := congrArg exchange h1
            rw [Function.comp_apply, Function.comp_apply, N3_2.exchange_exchange] at h2
            have hq'0 : q'.chart (pt 0) = pt 0 := by
              obtain ⟨-, -, -, hq'_f, -, -, -, -, -⟩ := incident_side_of_free hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2
              have := hq'.2.2.2.2.1.1.2.1; rwa [hq'_f, hM₁'_free.2.1.1] at this
            have hd0 : dilation a (pt 0) = pt 0 := by simp [dilation, atInfinity, pt, OnePoint.map]
            rw [hd0, hq'0, exchange_pt_zero] at h2
            rw [N17_2Chart.map_eq hK hc_tr hpb_c, N4_3Rep.start_ofRaw]
            have hrep0 : c.rep 0 = pt 0 := by
              have : c.rep 0 = c.start := by simp [Curve.start, Curve.run]
              rw [this, hg'.2.1.1]
            change (InverseOn qU.chart (closure half) ∘ qM.chart ∘ (A h).retained.chart ∘ exchange) (c.rep 0) = pole
            rw [hrep0]; exact h2
          have hpb_fn : c_pb.finish = pt 0 := by
            have h1 := hdil_eq N17_2Chart.pole_mem
            have h2 := congrArg exchange h1
            rw [Function.comp_apply, Function.comp_apply, N3_2.exchange_exchange] at h2
            have hq'1 : q'.chart pole = pole := by
              obtain ⟨-, -, -, -, hq'_l, -, -, -, -⟩ := incident_side_of_free hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2
              have := hq'.2.2.2.2.1.1.2.2; rwa [hq'_l, hM₁'_free.2.1.2.1] at this
            have hd1 : dilation a pole = pole := rfl
            rw [hd1, hq'1, exchange_pole] at h2
            rw [N17_2Chart.map_eq hK hc_tr hpb_c, N4_3Rep.finish_ofRaw]
            have hrep1 : c.rep 1 = pole := by
              have : c.rep 1 = c.finish := by simp [Curve.finish, Curve.run]
              rw [this, hg'.2.1.2.1]
            change (InverseOn qU.chart (closure half) ∘ qM.chart ∘ (A h).retained.chart ∘ exchange) (c.rep 1) = pt 0
            rw [hrep1]; exact h2
          have hV_rev_s : (c.map (qM.chart ∘ (A h).retained.chart ∘ exchange)).rev.Simple := simple_rev_curve hV_simp
          have hpb_rev_tr : c_pb.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hpb_tr
          have hpb_rev_map : c_pb.rev.map qU.chart = (c.map (qM.chart ∘ (A h).retained.chart ∘ exchange)).rev := by
            rw [← N3_2.rev_map hK hpb_tr hqU_pc, hpb_map]
          have hpb_rev_eq : pocketPullback s U (c.map (qM.chart ∘ (A h).retained.chart ∘ exchange)).rev = c_pb.rev := by
            unfold pocketPullback
            cases s with
            | left => exact readRight_eq hU_spec hV_rev_s ⟨by rw [start_rev_curve, hpb_fn], by rw [finish_rev_curve, hpb_st], hpb_rev_tr, hpb_rev_map⟩
            | right => exact N3_2.readLeft_eq hU_spec hV_rev_s ⟨by rw [start_rev_curve, hpb_fn], by rw [finish_rev_curve, hpb_st], hpb_rev_tr, hpb_rev_map⟩
          rw [hpb_rev_eq, rev_rev_curve]
        dsimp only [Ψ, downPullbackEx, revEx]
        rw [hU_eq, harc_eq, flipCode_eq hg.2.2.2.2.2.2.1.1, ha', hV_eq _ hc_tr, hc_V, hpb_eq]
        have hpb_c : ContinuousOn (InverseOn qU.chart (closure half) ∘ qM.chart ∘ (A h).retained.chart ∘ exchange) (closure half) :=
          hinvU_c.comp hcomp_c hcomp_maps
        have hpb_maps : MapsTo (InverseOn qU.chart (closure half) ∘ qM.chart ∘ (A h).retained.chart ∘ exchange) (closure half) (closure half) :=
          fun z hz => by
            obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hcomp_maps hz
            change InverseOn qU.chart (closure half) _ ∈ closure half
            rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl
        have hmaps_a : MapsTo (dilation a) (closure half) (closure half) := by
          rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff ha 0
        rw [N17_2Chart.map_map hK hK hc_tr hpb_c hpb_maps N17_2Rev.continuous_exchange.continuousOn,
          N17_2Chart.map_map hK hK hc_tr (N61_1.continuous_dilation ha.ne').continuousOn hmaps_a hq'_pc]
        rw [N17_2Chart.map_eq hK hc_tr (N17_2Rev.continuous_exchange.continuousOn.comp hpb_c hpb_maps),
          N17_2Chart.map_eq hK hc_tr (hq'_pc.comp (N61_1.continuous_dilation ha.ne').continuousOn hmaps_a)]
        congr 1; ext t
        exact hdil_eq (hc_tr (N17_2Chart.rep_mem_trace c t))
      -- Conclude by `upPass_arc_dil_law` + `upWalkCode_eq`!
      have hlaw_eq : ((passWord k s.opp (Z h).2.flip).field k).map (fun h' => Ψ (Z h, h')) =
          upWalkCode k hk.1 s.opp (flipCode (remCode s (u, U)), M₁') := by
        rw [Measure.map_congr hΨ_dil, hrem_code, flipCode_eq hdesc.1,
          upWalkCode_eq hk (Wall.valid_flip hdesc.1) h73 hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2]
        -- Let `w_base := (physRemaining s u U).flip.inSide q'`; by `halg`, `(Z h).2.flip = w_base.dil a⁻¹`!
        set w_base := (physRemaining s u U).flip.inSide q'
        have hw_base_v : w_base.valid := (inSide_valid_and_val (Wall.valid_flip hdesc.1) hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2).1
        obtain ⟨_, hPbase_prob, hgood_base, hfresh_base, _, _⟩ := h73 s.opp w_base hw_base_v
        have hdil_law := upPass_arc_dil_law hk hw_base_v (inv_pos.2 ha) hsamp
          (hgood_base.mono fun _ g => g.1) hfresh_base
        have hm_da : Measurable (fun c : Curve => c.map (dilation a)) :=
          (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation ha.ne')).measurable
        have hm_dai : Measurable (fun c : Curve => c.map (dilation a⁻¹)) :=
          (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation (inv_ne_zero ha.ne'))).measurable
        have hstep1 : ((passWord k s.opp (w_base.dil a⁻¹)).field k).map
            (fun h' => ((upPass k s.opp (w_base.dil a⁻¹) h').arc).map (dilation a)) =
            ((passWord k s.opp w_base).field k).map (fun h' => (upPass k s.opp w_base h').arc) := by
          have hae_dil : AEMeasurable (fun h' => (upPass k s.opp (w_base.dil a⁻¹) h').arc)
              ((passWord k s.opp (w_base.dil a⁻¹)).field k) := by
            have := upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
              (Filter.Eventually.of_forall fun _ => Wall.valid_dil (inv_pos.2 ha) hw_base_v)
              (h73 s.opp (w_base.dil a⁻¹) (Wall.valid_dil (inv_pos.2 ha) hw_base_v)).2.2.2.1
            exact ((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr this
          have hae_base : AEMeasurable (fun h' => (upPass k s.opp w_base h').arc)
              ((passWord k s.opp w_base).field k) := by
            have := upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
              (Filter.Eventually.of_forall fun _ => hw_base_v) hfresh_base
            exact ((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr this
          rw [← AEMeasurable.map_map_of_aemeasurable hm_da.aemeasurable hae_dil, hdil_law,
            AEMeasurable.map_map_of_aemeasurable hm_da.aemeasurable (hm_dai.comp_aemeasurable hae_base)]
          refine Measure.map_congr (Filter.Eventually.of_forall fun h' => ?_)
          have := N61_1.map_map_dil (inv_pos.2 ha) ((upPass k s.opp w_base h').arc)
          simpa [inv_inv] using this
        have hq'_map_eq : ∀ (ν : Measure Curve), (∀ᵐ c ∂ν, c.trace ⊆ closure half) →
            AEMeasurable (fun c : Curve => c.map q'.chart) ν := fun ν htr => by
          obtain ⟨hspec', _, _, _, _, _, _, _, _⟩ := incident_side_of_free hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2
          have h_m : Measurable (fun c : Curve => N42_1RecordOperations.mapCurve (wallChart s.opp M₁') c) :=
            N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id)
          refine h_m.aemeasurable.congr (htr.mono fun c hc => N42_1RecordOperations.mapCurve_eq hq'_pc (fun z => by
            have := N3_2.wallChart_spec hspec' z.2; rwa [N3_2.fill_at _ z.2] at this) hc)
        -- Push `hstep1` forward by `c ↦ c.map q'.chart` and rewrite `halg`!
        have htr_base : ∀ᵐ c ∂((passWord k s.opp w_base).field k).map (fun h' => (upPass k s.opp w_base h').arc),
            c.trace ⊆ closure half := by
          have hae_b : AEMeasurable (fun h' => (upPass k s.opp w_base h').arc) ((passWord k s.opp w_base).field k) := by
            have := upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
              (Filter.Eventually.of_forall fun _ => hw_base_v) hfresh_base
            exact ((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr this
          rw [Measure.ae_map_iff hae_b (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet]
          exact hgood_base.mono fun _ g => g.1.2.1.2.2
        have htr_dil : ∀ᵐ c ∂((passWord k s.opp (w_base.dil a⁻¹)).field k).map
            (fun h' => ((upPass k s.opp (w_base.dil a⁻¹) h').arc).map (dilation a)), c.trace ⊆ closure half := by
          rw [hstep1]; exact htr_base
        have hae_dil2 : AEMeasurable (fun h' => ((upPass k s.opp (w_base.dil a⁻¹) h').arc).map (dilation a))
            ((passWord k s.opp (w_base.dil a⁻¹)).field k) := by
          have := upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
            (Filter.Eventually.of_forall fun _ => Wall.valid_dil (inv_pos.2 ha) hw_base_v)
            (h73 s.opp (w_base.dil a⁻¹) (Wall.valid_dil (inv_pos.2 ha) hw_base_v)).2.2.2.1
          exact hm_da.comp_aemeasurable (((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr this
        have hLHS_push : ((passWord k s.opp (Z h).2.flip).field k).map
            (fun h' => (((upPass k s.opp (Z h).2.flip h').arc).map (dilation a)).map q'.chart) =
            (((passWord k s.opp (w_base.dil a⁻¹)).field k).map
              (fun h' => ((upPass k s.opp (w_base.dil a⁻¹) h').arc).map (dilation a))).map (fun c => c.map q'.chart) := by
          have heq_w : (Z h).2.flip = w_base.dil a⁻¹ := halg
          rw [heq_w, AEMeasurable.map_map_of_aemeasurable (hq'_map_eq _ htr_dil) hae_dil2]
        rw [hLHS_push, hstep1]
        -- RHS `(bufferedWalks k s.opp (physRemaining s u U).flip M₁').map Prod.fst` equals `(((passWord k s.opp w_base).field k).map arc).map (·.map q'.chart)`!
        rw [← upWalkCode_eq hk (Wall.valid_flip hdesc.1) h73 hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2]
        unfold upWalkCode
        have hL_b : (N5_3.exists_word_field_kernel k hk.1).choose (passWordCode k s.opp (inSideCode s.opp ((physRemaining s u U).flip, M₁'))) =
            (passWord k s.opp w_base).field k := by
          rw [inSideCode_eq (Wall.valid_flip hdesc.1) hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2,
            passWordCode_eq k s.opp hw_base_v]
          exact (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ (passWord_ordered hw_base_v k s.opp)
        rw [hL_b, if_pos hPbase_prob]
        have hae_b : AEMeasurable (fun h' => (upPass k s.opp w_base h').arc) ((passWord k s.opp w_base).field k) := by
          have := upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
            (Filter.Eventually.of_forall fun _ => hw_base_v) hfresh_base
          exact ((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr this
        rw [AEMeasurable.map_map_of_aemeasurable (hq'_map_eq _ htr_base) hae_b]
        refine Measure.map_congr ?_
        obtain ⟨hspec', _, _, _, _, _, _, _, _⟩ := incident_side_of_free hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2
        have harc_b := upArcCode_eq_of_fresh hk hsamp (fun _ => rfl) (fun _ => rfl)
          (Filter.Eventually.of_forall fun _ => hw_base_v) hfresh_base
        filter_upwards [hgood_base, harc_b] with h' ⟨hg_b, -, -⟩ ha_b
        rw [inSideCode_eq (Wall.valid_flip hdesc.1) hM₁'_free.1 hM₁'_free.2.1 hM₁'_free.2.2, ha_b]
        exact (N42_1RecordOperations.mapCurve_eq hq'_pc (fun z => by
          have := N3_2.wallChart_spec hspec' z.2; rwa [N3_2.fill_at _ z.2] at this) hg_b.2.1.2.2).symm
      exact ⟨hpt1, hU_eq, hlaw_eq⟩
    -- Assemble `Given (bufferedWalks k s u M) Prod.fst fV upWalkCode` from `hpair_eq` and `hΨ_pt`!
    have hK_m : Measurable (fun U : Curve =>
        upWalkCode k hk.1 s.opp (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))) :=
      (measurable_upWalkCode hk.1 s.opp hsamp).comp
        ((measurable_flipCode.comp ((measurable_remCode s).comp (measurable_const.prodMk measurable_id))).prodMk
          (measurable_revEx.comp ((measurable_pocketPullback s).comp (measurable_id.prodMk measurable_const))))
    have hK_p : ∀ U : Curve, IsProbabilityMeasure
        (upWalkCode k hk.1 s.opp (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))) := fun U => by
      unfold upWalkCode
      set L := (N5_3.exists_word_field_kernel k hk.1).choose
      set p := (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))
      set v' := inSideCode s.opp p
      set P_v := L (passWordCode k s.opp v')
      haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
        split_ifs with h <;> [exact h; infer_instance]
      have hm : Measurable (fun h : HField =>
          N42_1RecordOperations.mapCurve (wallChart s.opp p.2) (upArcCode k s.opp (v', h))) :=
        N42_1RecordOperations.measurable_mapCurve.comp
          (measurable_const.prodMk ((measurable_upArcCode s.opp hsamp).comp (measurable_const.prodMk measurable_id)))
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have hfV_m : Measurable (fun uv : WalkPair => downPullbackEx s uv.1 uv.2) :=
      measurable_downPullbackEx s
    refine ⟨measurable_fst.aemeasurable, hfV_m.aemeasurable, hK_m.aemeasurable,
      Filter.Eventually.of_forall hK_p, fun S B hS hB => ?_⟩
    rw [hμ_eq, Measure.map_apply_of_aemeasurable hPhi_aem ((measurable_fst hS).inter (hfV_m hB))]
    have hLHS_congr : P (fun h => (((A h).arc).map qM.chart, ((A h).downArc).map qM.chart) ∈
          {uv : WalkPair | uv.1 ∈ S ∧ downPullbackEx s uv.1 uv.2 ∈ B}) =
        P {h | UOf (Z h).1 ∈ S ∧ Ψ (Z h, (A h).turnedField) ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hΨ_pt] with h ⟨h1, h2, -⟩
      simp only [mem_preimage, mem_setOf_eq, h1, h2]
    rw [hLHS_congr]
    have hE_pair : MeasurableSet {q : ((ℕ → Curve × Word × Bool × SphereMap) × Wall) × HField |
        UOf q.1.1 ∈ S ∧ Ψ q ∈ B} :=
      ((hUOf_m.comp (measurable_fst.comp measurable_fst)) hS).inter (hΨ_m hB)
    have hpair_apply : P {h | UOf (Z h).1 ∈ S ∧ Ψ (Z h, (A h).turnedField) ∈ B} =
        ((P.map Z) ⊗ₘ κ_tf) {q | UOf q.1.1 ∈ S ∧ Ψ q ∈ B} := by
      rw [← hpair_eq, Measure.map_apply_of_aemeasurable (hZ_aem.prodMk (htf_m.comp_aemeasurable hnoise_aem)) hE_pair]
      rfl
    rw [hpair_apply, Measure.compProd_apply hE_pair]
    have hcomp_int : ∫⁻ z, κ_tf z (Prod.mk z ⁻¹' {q | UOf q.1.1 ∈ S ∧ Ψ q ∈ B}) ∂P.map Z =
        ∫⁻ z in {z | UOf z.1 ∈ S}, (κ_tf z).map (fun h' => Ψ (z, h')) B ∂P.map Z := by
      rw [← lintegral_indicator ((hUOf_m.comp measurable_fst) hS)]
      refine lintegral_congr fun z => ?_
      by_cases hz : UOf z.1 ∈ S
      · rw [indicator_of_mem hz, Measure.map_apply (hΨ_m.comp (measurable_const.prodMk measurable_id)) hB]
        congr 1; ext h'; simp [hz]
      · rw [indicator_of_notMem hz]
        have hemp : Prod.mk z ⁻¹' {q | UOf q.1.1 ∈ S ∧ Ψ q ∈ B} = ∅ := by ext h'; simp [hz]
        rw [hemp, measure_empty]
    rw [hcomp_int]
    have hRHS_m : Measurable (fun z : (ℕ → Curve × Word × Bool × SphereMap) × Wall =>
        upWalkCode k hk.1 s.opp (flipCode (remCode s (u, UOf z.1)), revEx (pocketPullback s (UOf z.1) M)) B) :=
      (Measure.measurable_coe hB).comp (hK_m.comp (hUOf_m.comp measurable_fst))
    have hint_eq : ∫⁻ z in {z | UOf z.1 ∈ S}, (κ_tf z).map (fun h' => Ψ (z, h')) B ∂P.map Z =
        ∫⁻ h in {h | UOf (Z h).1 ∈ S},
          upWalkCode k hk.1 s.opp (flipCode (remCode s (u, UOf (Z h).1)), revEx (pocketPullback s (UOf (Z h).1) M)) B ∂P := by
      have hκ_congr : ∀ᵐ z ∂P.map Z,
          (κ_tf z).map (fun h' => Ψ (z, h')) B =
            ((passWord k s.opp z.2.flip).field k).map (fun h' => Ψ (z, h')) B :=
        hκae.mono fun z hz => by rw [hz]
      rw [setLIntegral_congr_fun_ae ((hUOf_m.comp measurable_fst) hS) (hκ_congr.mono fun z hz _ => hz)]
      have hmid_m : Measurable (fun z : (ℕ → Curve × Word × Bool × SphereMap) × Wall =>
          (κ_tf z).map (fun h' => Ψ (z, h')) B) := by
        have h1 : (fun z => (κ_tf z).map (fun h' => Ψ (z, h')) B) =
            fun z => ∫⁻ h', (hΨ_m hB).indicator (fun _ => (1 : ℝ≥0∞)) (z, h') ∂κ_tf z := funext fun z => by
          rw [Measure.map_apply (hΨ_m.comp (measurable_const.prodMk measurable_id)) hB]
          have : (fun h' => (hΨ_m hB).indicator (fun _ : ((ℕ → Curve × Word × Bool × SphereMap) × Wall) × HField => (1 : ℝ≥0∞)) (z, h')) =
              ((fun h' => Ψ (z, h')) ⁻¹' B).indicator 1 := by
            funext h'; by_cases hm : Ψ (z, h') ∈ B <;> simp [hm]
          rw [this, lintegral_indicator_one ((hΨ_m.comp (measurable_const.prodMk measurable_id)) hB)]
        rw [h1]; exact (measurable_const.indicator (hΨ_m hB)).lintegral_kernel_prod_right
      have hmid_aem : AEMeasurable (fun z => ((passWord k s.opp z.2.flip).field k).map (fun h' => Ψ (z, h')) B) (P.map Z) :=
        hmid_m.aemeasurable.congr hκ_congr
      rw [setLIntegral_map_aem ((hUOf_m.comp measurable_fst) hS) hmid_aem hZ_aem]
      refine setLIntegral_congr_fun_ae (hZ_aem.nullMeasurable ((hUOf_m.comp measurable_fst) hS)) ?_
      filter_upwards [hΨ_pt] with h ⟨-, hU, hlaw⟩ _
      rw [hU, hlaw]
    rw [hint_eq]
    have hRHS_P : ∫⁻ h in {h | UOf (Z h).1 ∈ S},
          upWalkCode k hk.1 s.opp (flipCode (remCode s (u, UOf (Z h).1)), revEx (pocketPullback s (UOf (Z h).1) M)) B ∂P =
        ∫⁻ h in (fun h => (((A h).arc).map qM.chart, ((A h).downArc).map qM.chart)) ⁻¹' (Prod.fst ⁻¹' S),
          upWalkCode k hk.1 s.opp (flipCode (remCode s (u, ((A h).arc).map qM.chart)),
            revEx (pocketPullback s (((A h).arc).map qM.chart) M)) B ∂P := by
      have hnull_eq : ({h | UOf (Z h).1 ∈ S} : Set HField) =ᵐ[P]
          (fun h => (((A h).arc).map qM.chart, ((A h).downArc).map qM.chart)) ⁻¹' (Prod.fst ⁻¹' S) := by
        filter_upwards [hΨ_pt] with h ⟨-, hU, -⟩
        simp [hU]
      rw [setLIntegral_congr hnull_eq]
      refine setLIntegral_congr_fun_ae (hPhi_aem.nullMeasurable (measurable_fst hS)) ?_
      filter_upwards [hΨ_pt] with h ⟨-, hU, -⟩ _
      rw [hU]
    rw [hRHS_P, ← setLIntegral_map_aem (measurable_fst hS) ((Measure.measurable_coe hB).comp (hK_m.comp measurable_fst)).aemeasurable hPhi_aem]
    rfl
  -- Now derive ALL remaining conclusions directly from `hGiven_fV`, `upWalkCode_eq`, and `hgood_P`!
  -- 1. Build the exact measurable set `E_U : Set Curve` capturing all `physRemaining` properties via `remCode` + Tonelli!
  let rC : Curve → Wall := fun U => remCode s (u, U)
  have hrC_m : Measurable rC := (measurable_remCode s).comp (measurable_const.prodMk measurable_id)
  have hm_hc_U : MeasurableSet {U : Curve | halfChord U} :=
    (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
      ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
  have hm_disj_U : MeasurableSet {U : Curve | Disjoint U.realTrace s.opp.ray} := by
    have he : {U : Curve | Disjoint U.realTrace s.opp.ray} = {U | Disjoint U.trace s.opp.physicalRay} := by
      ext U; simp only [mem_setOf_eq, Set.disjoint_left]
      exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
    rw [he]; exact measurableSet_disjoint_ray s.opp
  have hm_wall_valid : MeasurableSet {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
      (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧ ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} := by
      have hm_v : MeasurableSet {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} := by
        have he : {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} =
            ⋃ n : ℕ, {w | w.steps.length = n} ∩
              (⋂ i : Fin n, {w | 0 < (w.steps.getD i.1 (0, 0)).1 ∧ (w.steps.getD i.1 (0, 0)).2 ≠ 0}) ∩
              (⋂ i : Fin n, ⋂ j : Fin n, {w | i.1 < j.1 → (w.steps.getD i.1 (0, 0)).1 < (w.steps.getD j.1 (0, 0)).1}) := by
          ext w; simp only [Wall.valid, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
          constructor
          · rintro ⟨⟨hsm, hpos⟩, hdne⟩
            refine ⟨w.steps.length, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, fun i j hij => ?_⟩
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hpos i
            · simpa [Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hdne i
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm hij
          · rintro ⟨n, ⟨rfl, h1⟩, hsm⟩
            refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i => ?_⟩
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm i j hij
            · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using (h1 i).1
            · simpa [Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using (h1 i).2
        rw [he]
        refine MeasurableSet.iUnion fun n => ?_
        have hlen := (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n)
        have h1 := MeasurableSet.iInter fun i : Fin n =>
          (measurableSet_lt measurable_const (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))).inter
            (((measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps)) (MeasurableSet.singleton 0)).compl)
        have h2 := MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun j : Fin n => by
          by_cases hij : i.1 < j.1
          · simp only [hij, true_implies]
            exact measurableSet_lt
              (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))
              (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp measurable_wall_steps))
          · simp only [hij, false_implies]; exact MeasurableSet.univ
        exact (hlen.inter h1).inter h2
      have hm_val_q : ∀ q : ℚ, Measurable (fun w : Wall => w.val q) := fun q => by
        have hsum : Measurable (fun w : Wall => ∑ i : w.Idx, if w.pos i ≤ (q : ℝ) then w.diff i else 0) := by
          refine measurable_of_measurable_union_cover (fun n : ℕ => {w : Wall | w.steps.length = n})
            (fun n => (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n))
            (by ext w; simp) fun n => ?_
          have heq : ({w : Wall | w.steps.length = n}).restrict (fun w => ∑ i : w.Idx, if w.pos i ≤ (q : ℝ) then w.diff i else 0) =
              ({w : Wall | w.steps.length = n}).restrict (fun w =>
                ∑ i : Fin n, if (w.steps.getD i.1 (0, 0)).1 ≤ (q : ℝ) then (w.steps.getD i.1 (0, 0)).2 else 0) := by
            funext ⟨w, hw⟩; simp only [restrict_apply, mem_setOf_eq] at hw ⊢; subst hw
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2]
          rw [heq]
          refine (Finset.measurable_sum Finset.univ fun i _ => ?_).restrict
          have hm_i := (N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps
          exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_i) measurable_const)
            (measurable_snd.comp hm_i) measurable_const
        exact measurable_wall_bottom.add hsum
      have he : {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
          (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧ ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} =
          {w | w.valid ∧ ∀ i, w.diff i ≠ 0} ∩ {w | w.bottom = 0} ∩ {w | w.top = 0} ∩
          (⋂ q : ℚ, {w | 0 ≤ (q : ℝ) → w.val q ≤ 0}) ∩
          {w | (∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0} := by
        ext w; simp [and_assoc]
      rw [he]
      refine (((hm_v.inter (measurable_wall_bottom (MeasurableSet.singleton 0))).inter
        (measurable_wall_top (MeasurableSet.singleton 0))).inter
        (MeasurableSet.iInter fun q : ℚ => by
          by_cases hq : 0 ≤ (q : ℝ)
          · simp only [hq, true_implies]; exact (hm_val_q q) measurableSet_Iic
          · simp only [hq, false_implies]; exact MeasurableSet.univ)).inter ?_
      by_cases hu_ge : ∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x
      · simp only [hu_ge, true_implies]
        exact MeasurableSet.iInter fun q : ℚ => by
          by_cases hq : 0 ≤ (q : ℝ)
          · simp only [hq, true_implies]; exact (hm_val_q q) (MeasurableSet.singleton 0)
          · simp only [hq, false_implies]; exact MeasurableSet.univ
      · simp only [hu_ge, false_implies]; exact MeasurableSet.univ
    -- Also check a.e. equality `rC U.val = exposedCode s (u, U)` on `Ioi 0` via Tonelli `lintegral = 0`!
  let errInt : Curve → ℝ≥0∞ := fun U =>
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |(rC U).val r - exposedCode s (u, U) r| ∂volume
  have herr_m : Measurable errInt := by
      have hm_exp_Ur : Measurable (fun q : Curve × ℝ => exposedCode s (u, q.1) q.2) := by
        -- Reuse measurability of `exposedCode` from `measurable_remCode`!
        have hm_val_re : Measurable (fun p : Sph => (value p).re) := by
          refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
          · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).re) = fun _ => (value pole).re := by
              funext ⟨p, hp⟩; simp at hp; subst hp; rfl
            rw [this]; exact measurable_const
          · have hcont : ContinuousOn (fun p : Sph => (value p).re) ({pole} : Set Sph)ᶜ := fun p hp => by
              rw [← N17_2Chart.pt_value hp]
              exact (Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
            exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
        have hm_val_im : Measurable (fun p : Sph => (value p).im) := by
          refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
          · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).im) = fun _ => (value pole).im := by
              funext ⟨p, hp⟩; simp at hp; subst hp; rfl
            rw [this]; exact measurable_const
          · have hcont : ContinuousOn (fun p : Sph => (value p).im) ({pole} : Set Sph)ᶜ := fun p hp => by
              rw [← N17_2Chart.pt_value hp]
              exact (Complex.continuous_im.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
            exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
        have hm_eval : Measurable (fun q : Curve × ℝ =>
            wallChart s.opp q.1 ⟨realPt (s.sign * q.2), N9_8.realPt_mem_closure_half _⟩) := by
          have hpt : Measurable (fun r : ℝ => (⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩ : N42_1ChartRead.K)) :=
            ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _).measurable
          exact continuous_eval.measurable.comp (((measurable_wallChart s.opp).comp measurable_fst).prodMk (hpt.comp measurable_snd))
        have hm_orig : MeasurableSet {q : Curve × ℝ | origCode s q.1 q.2} := by
          have heq : {q : Curve × ℝ | origCode s q.1 q.2} =
              ⋃ m : ℕ, ⋂ q : ℚ,
                {x : Curve × ℝ | |x.2 - (q : ℝ)| < 1 / ((m : ℝ) + 1)}ᶜ ∪
                {x : Curve × ℝ | 0 < (q : ℝ)}ᶜ ∪
                {x : Curve × ℝ |
                  let p := wallChart s.opp x.1 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
                  p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re} := by
            ext x; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]; tauto
          rw [heq]
          refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
          have h1 := measurableSet_lt (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const
          have h2 : MeasurableSet {x : Curve × ℝ | (0 : ℝ) < (q : ℝ)} := MeasurableSet.const _
          have hm_pq := hm_eval.comp (measurable_fst.prodMk measurable_const)
          have h3 := ((hm_pq (MeasurableSet.singleton pole)).compl).inter
            (((hm_val_im.comp hm_pq) (MeasurableSet.singleton 0)).inter
              ((measurable_const.mul (hm_val_re.comp hm_pq)) measurableSet_Ioi))
          exact (h1.compl.union h2.compl).union h3
        have hm_uval : Measurable (fun x : ℝ => u.val x) := by
          unfold Wall.val
          exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
            Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)
        unfold exposedCode
        exact Measurable.ite hm_orig (hm_uval.comp (continuous_abs.measurable.comp (hm_val_re.comp hm_eval))) measurable_const
      have hm_rC_val : Measurable (fun q : Curve × ℝ => (rC q.1).val q.2) := by
        have hsum : Measurable (fun q : Curve × ℝ => ∑ i : (rC q.1).Idx, if (rC q.1).pos i ≤ q.2 then (rC q.1).diff i else 0) := by
          refine measurable_of_measurable_union_cover (fun n : ℕ => {q : Curve × ℝ | (rC q.1).steps.length = n})
            (fun n => (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp (hrC_m.comp measurable_fst))) (MeasurableSet.singleton n))
            (by ext q; simp) fun n => ?_
          have heq : ({q : Curve × ℝ | (rC q.1).steps.length = n}).restrict (fun q => ∑ i : (rC q.1).Idx, if (rC q.1).pos i ≤ q.2 then (rC q.1).diff i else 0) =
              ({q : Curve × ℝ | (rC q.1).steps.length = n}).restrict (fun q =>
                ∑ i : Fin n, if ((rC q.1).steps.getD i.1 (0, 0)).1 ≤ q.2 then ((rC q.1).steps.getD i.1 (0, 0)).2 else 0) := by
            funext ⟨⟨U, r⟩, hlen⟩; simp only [restrict_apply, mem_setOf_eq] at hlen ⊢
            let w := rC U; change ∑ i : w.Idx, _ = _; change w.steps.length = n at hlen; subst hlen
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2]
          rw [heq]
          refine (Finset.measurable_sum Finset.univ fun i _ => ?_).restrict
          have hm_i := (N42_1ListCode.measurable_getD (0, 0) i.1).comp (measurable_wall_steps.comp (hrC_m.comp measurable_fst))
          exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_i) measurable_snd) (measurable_snd.comp hm_i) measurable_const
        exact (measurable_wall_bottom.comp (hrC_m.comp measurable_fst)).add hsum
      have hf : Measurable (fun q : Curve × ℝ => ENNReal.ofReal |(rC q.1).val q.2 - exposedCode s (u, q.1) q.2|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hm_rC_val.sub hm_exp_Ur))
      exact hf.lintegral_prod_right'
  let E_U : Set Curve :=
    {U | U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      (rC U).valid ∧ (∀ i, (rC U).diff i ≠ 0) ∧ (rC U).bottom = 0 ∧ (rC U).top = 0 ∧
      (∀ q : ℚ, 0 ≤ (q : ℝ) → (rC U).val q ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → (rC U).val q = 0) ∧
      errInt U = 0}
  have hEU_m : MeasurableSet E_U :=
    (N4_5I.measurableSet_simple.inter (hm_hc_U.inter hm_disj_U)).inter
      ((hrC_m hm_wall_valid).inter (herr_m (MeasurableSet.singleton 0)))
  have hEU_ae : ∀ᵐ W ∂bufferedWalks k s u M, W.1 ∈ E_U := by
      rw [hμ_eq, Measure.ae_map_iff hPhi_aem (hEU_m.preimage measurable_fst)]
      filter_upwards [hgood_P] with h ⟨-, hUs, hUh, hUfree, hdesc, hv1, hbot, htop, hle, hze⟩
      set U := (A h).arc.map qM.chart
      have hrc : rC U = physRemaining s u U := remCode_eq_physRemaining hUs hUh hUfree hdesc
      refine ⟨hUs, hUh, hUfree, hrc ▸ hv1, hrc ▸ hdesc.2.1, hrc ▸ hbot, hrc ▸ htop,
        fun q hq => hrc ▸ hle q hq, fun huge q hq => hrc ▸ hze huge q hq, ?_⟩
      -- `errInt U = 0` because `(rC U).val r = exposedCode s (u, U) r` for a.e. `r > 0`!
      dsimp only [errInt]
      have hae0 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ENNReal.ofReal |(rC U).val r - exposedCode s (u, U) r| = 0 := by
        rw [hrc]
        have hr_pos := ae_restrict_mem measurableSet_Ioi
        filter_upwards [hdesc.2.2, hr_pos] with r hr hpos
        rw [exposedCode_eq_physExposed hUs hUh hUfree hpos, hr, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact (lintegral_eq_zero_iff' (by
        have hm_f : Measurable (fun r : ℝ => ENNReal.ofReal |(rC U).val r - exposedCode s (u, U) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((by unfold Wall.val; exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
                Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)).sub
              (by
                -- `r ↦ exposedCode s (u, U) r` is measurable as a slice of `hm_exp_Ur`!
                have hm_val_re : Measurable (fun p : Sph => (value p).re) := by
                  refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
                  · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).re) = fun _ => (value pole).re := by
                      funext ⟨p, hp⟩; simp at hp; subst hp; rfl
                    rw [this]; exact measurable_const
                  · have hcont : ContinuousOn (fun p : Sph => (value p).re) ({pole} : Set Sph)ᶜ := fun p hp => by
                      rw [← N17_2Chart.pt_value hp]
                      exact (Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
                    exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
                have hm_val_im : Measurable (fun p : Sph => (value p).im) := by
                  refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
                  · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).im) = fun _ => (value pole).im := by
                      funext ⟨p, hp⟩; simp at hp; subst hp; rfl
                    rw [this]; exact measurable_const
                  · have hcont : ContinuousOn (fun p : Sph => (value p).im) ({pole} : Set Sph)ᶜ := fun p hp => by
                      rw [← N17_2Chart.pt_value hp]
                      exact (Complex.continuous_im.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
                    exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
                have hm_eval : Measurable (fun r : ℝ =>
                    wallChart s.opp U ⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩) :=
                  (wallChart s.opp U).continuous.measurable.comp
                    ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _).measurable
                have hm_orig_r : MeasurableSet {r : ℝ | origCode s U r} := by
                  have he : {r : ℝ | origCode s U r} =
                      ⋃ m : ℕ, ⋂ q : ℚ, {r : ℝ | |r - (q : ℝ)| < 1 / ((m : ℝ) + 1)}ᶜ ∪
                        {r : ℝ | ¬ (0 < (q : ℝ) →
                          let p := wallChart s.opp U ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
                          p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re)} := by
                    ext r; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]; tauto
                  rw [he]
                  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
                    (measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const).compl.union
                      (MeasurableSet.const _)
                have hm_uval : Measurable (fun x : ℝ => u.val x) := by
                  unfold Wall.val
                  exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
                    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)
                unfold exposedCode
                exact Measurable.ite hm_orig_r (hm_uval.comp (continuous_abs.measurable.comp (hm_val_re.comp hm_eval))) measurable_const)))
        exact hm_f.aemeasurable)).2 hae0
  have hEU_implies : ∀ U ∈ E_U,
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      physDescribes s u U (physRemaining s u U) ∧
      (physRemaining s u U).valid ∧ (physRemaining s u U).bottom = 0 ∧
      (physRemaining s u U).top = 0 ∧
      (∀ x : ℝ, 0 ≤ x → (physRemaining s u U).val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → (physRemaining s u U).val x = 0) := by
    rintro U ⟨hUs, hUh, hUfree, hv, hdne, hbot, htop, hle_q, hze_q, herr0⟩
    -- Deduce `physDescribes s u U (rC U)`, hence `physRemaining s u U = rC U`, and extend `≤ 0`/`= 0` from `ℚ≥0` to `ℝ≥0` by right-continuity!
    have hdesc_rC : physDescribes s u U (rC U) := by
      refine ⟨hv, hdne, ?_⟩
      have hm_f : Measurable (fun r : ℝ => ENNReal.ofReal |(rC U).val r - exposedCode s (u, U) r|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((by unfold Wall.val; exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
              Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)).sub
            (by
              have hm_val_re : Measurable (fun p : Sph => (value p).re) := by
                refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
                · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).re) = fun _ => (value pole).re := by
                    funext ⟨p, hp⟩; simp at hp; subst hp; rfl
                  rw [this]; exact measurable_const
                · have hcont : ContinuousOn (fun p : Sph => (value p).re) ({pole} : Set Sph)ᶜ := fun p hp => by
                    rw [← N17_2Chart.pt_value hp]
                    exact (Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
                  exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
              have hm_eval : Measurable (fun r : ℝ =>
                  wallChart s.opp U ⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩) :=
                (wallChart s.opp U).continuous.measurable.comp
                  ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _).measurable
              have hm_orig_r : MeasurableSet {r : ℝ | origCode s U r} := by
                have he : {r : ℝ | origCode s U r} =
                    ⋃ m : ℕ, ⋂ q : ℚ, {r : ℝ | |r - (q : ℝ)| < 1 / ((m : ℝ) + 1)}ᶜ ∪
                      {r : ℝ | ¬ (0 < (q : ℝ) →
                        let p := wallChart s.opp U ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
                        p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re)} := by
                  ext r; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]; tauto
                rw [he]
                exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
                  (measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const).compl.union
                    (MeasurableSet.const _)
              have hm_uval : Measurable (fun x : ℝ => u.val x) := by
                unfold Wall.val
                exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
                  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)
              unfold exposedCode
              exact Measurable.ite hm_orig_r (hm_uval.comp (continuous_abs.measurable.comp (hm_val_re.comp hm_eval))) measurable_const)))
      have hae_diff : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ENNReal.ofReal |(rC U).val r - exposedCode s (u, U) r| = 0 :=
        (lintegral_eq_zero_iff' hm_f.aemeasurable).1 herr0
      have hr_pos := ae_restrict_mem measurableSet_Ioi
      filter_upwards [hae_diff, hr_pos] with r hr hpos
      have habs0 : |(rC U).val r - exposedCode s (u, U) r| = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.1 hr) (abs_nonneg _)
      rw [sub_eq_zero.1 (abs_eq_zero.1 habs0), exposedCode_eq_physExposed hUs hUh hUfree hpos]
    have hdesc_eps : physDescribes s u U (physRemaining s u U) := Classical.epsilon_spec ⟨rC U, hdesc_rC⟩
    have heq_phys : physRemaining s u U = rC U :=
      wall_eq_of_ae_val hdesc_eps.1 hv hdesc_eps.2.1 hdne
        (hdesc_eps.2.2.and hdesc_rC.2.2 |>.mono fun _ ⟨h1, h2⟩ => h1.trans h2.symm)
    rw [heq_phys]
    refine ⟨hUs, hUh, hUfree, heq_phys ▸ hdesc_eps, hv, hbot, htop, fun x hx => ?_, fun huge x hx => ?_⟩
    · have hev := wall_val_eventually_eq_right hv x
      rw [Metric.eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδ_eq⟩ := hev
      obtain ⟨q, hqx, hqlt⟩ := exists_rat_btwn (show x < x + δ by linarith)
      rw [← hδ_eq (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hqx)]; linarith) hqx.le]
      exact hle_q q (hx.trans hqx.le)
    · have hev := wall_val_eventually_eq_right hv x
      rw [Metric.eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδ_eq⟩ := hev
      obtain ⟨q, hqx, hqlt⟩ := exists_rat_btwn (show x < x + δ by linarith)
      rw [← hδ_eq (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hqx)]; linarith) hqx.le]
      exact hze_q huge q (hx.trans hqx.le)
  have hU_props_ae : ∀ᵐ W ∂bufferedWalks k s u M,
      W.1.Simple ∧ halfChord W.1 ∧ Disjoint W.1.realTrace s.opp.ray ∧
      physDescribes s u W.1 (physRemaining s u W.1) ∧
      (physRemaining s u W.1).valid ∧ (physRemaining s u W.1).bottom = 0 ∧
      (physRemaining s u W.1).top = 0 ∧
      (∀ x : ℝ, 0 ≤ x → (physRemaining s u W.1).val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → (physRemaining s u W.1).val x = 0) :=
    hEU_ae.mono fun W hW => hEU_implies W.1 hW
  -- 2. Upgrade `hGiven_fV` from `upWalkCode` to `(bufferedWalks k s.opp (physRemaining s u U).flip (revEx (pocketPullback s U M))).map Prod.fst`!
  have hGiven_buf : Given (bufferedWalks k s u M) Prod.fst
      (fun uv => downPullbackEx s uv.1 uv.2)
      (fun U => (bufferedWalks k s.opp (physRemaining s u U).flip (revEx (pocketPullback s U M))).map Prod.fst) := by
    refine N20_0.given_kernel_congr hGiven_fV ?_
    -- Show for `(bufferedWalks k s u M).map Prod.fst`-a.e. `U`, `upWalkCode ... = (bufferedWalks ...).map Prod.fst`!
    -- Notice `{U | U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧ M₁'(U).Simple ∧ halfChord M₁'(U) ∧ Disjoint M₁'(U).realTrace s.opp.ray ∧ U ∈ E_U}` is measurable!
    have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
      (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
        ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
    have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace s.opp.ray} := by
      have he : {c : Curve | Disjoint c.realTrace s.opp.ray} = {c | Disjoint c.trace s.opp.physicalRay} := by
        ext c; simp only [mem_setOf_eq, Set.disjoint_left]
        exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
      rw [he]; exact measurableSet_disjoint_ray s.opp
    have hM1'_map_m : Measurable (fun U : Curve => revEx (pocketPullback s U M)) :=
      measurable_revEx.comp ((measurable_pocketPullback s).comp (measurable_id.prodMk measurable_const))
    have hM1'_free_ae : ∀ᵐ U ∂(bufferedWalks k s u M).map Prod.fst,
        (revEx (pocketPullback s U M)).Simple ∧ halfChord (revEx (pocketPullback s U M)) ∧
          Disjoint (revEx (pocketPullback s U M)).realTrace s.opp.ray := by
      have hm_set : MeasurableSet {U : Curve |
          (revEx (pocketPullback s U M)).Simple ∧ halfChord (revEx (pocketPullback s U M)) ∧
            Disjoint (revEx (pocketPullback s U M)).realTrace s.opp.ray} :=
        hM1'_map_m (N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disj))
      rw [hμ_eq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hPhi_aem,
        Measure.ae_map_iff (measurable_fst.comp_aemeasurable hPhi_aem) hm_set]
      filter_upwards [hgood_ae] with h ⟨hg, -, -⟩
      obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree rfl hg
      obtain ⟨hWsub, hMsub⟩ := retained_dom_and_M_subset hMs hMh hMfree rfl hg
      obtain ⟨hU_spec, hqU, _, hqU_f, hqU_l, _, _, _, hqU_bank⟩ := incident_side_of_free hUs hUh hUfree
      set U := (A h).arc.map qM.chart
      set qU := incident U s.opp.sign
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hK_qU : IsCompact (closure (onSphere qU.dom)) := isClosed_closure.isCompact
      have hqU_cl : qU.chart '' closure half = closure (onSphere qU.dom) := N6_6Branch.closed_image hqU
      have hqU_pc := hqU.2.2.2.2.1.1.1.2
      have hqU_pi := hqU.2.2.2.2.1.2
      have hinvU_c : ContinuousOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        rw [← hqU_cl]; exact N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
      have hinvU_i : InjOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        intro x hx y hy hxy
        rw [← hqU_cl] at hx hy; obtain ⟨u₁, hu₁, rfl⟩ := hx; obtain ⟨u₂, hu₂, rfl⟩ := hy
        rw [N6_6Branch.inverse_at hqU hu₁, N6_6Branch.inverse_at hqU hu₂] at hxy; rw [hxy]
      have hM₁_eq : pocketPullback s U M = M.map (InverseOn qU.chart (closure half)) := by
        set c₀ := M.map (InverseOn qU.chart (closure half))
        have hc₀_tr : c₀.trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK_qU hMsub hinvU_c, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩
          obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
          change InverseOn qU.chart (closure half) (M.rep t) ∈ closure half
          rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl
        have hc₀_map : c₀.map qU.chart = M := by
          rw [N17_2Chart.map_map hK_qU hK hMsub hinvU_c (by
              rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
              rw [N6_6Branch.inverse_at hqU hycl]; exact hycl) hqU_pc]
          rw [N17_2Chart.map_eq hK_qU hMsub (hqU_pc.comp hinvU_c (by
              rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
              rw [N6_6Branch.inverse_at hqU hycl]; exact hycl))]
          have hrep := N17_2Chart.ofRaw_rep M
          conv_rhs => rw [← hrep]
          congr 1; ext t
          obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
          change qU.chart (InverseOn qU.chart (closure half) (M.rep t)) = M.rep t
          rw [← hy, N6_6Branch.inverse_at hqU hycl]
        obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK_qU hMsub hinvU_c hinvU_i hMs
        have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
        have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
        have hc₀_in : halfChord c₀ :=
          ⟨by rw [hst, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
           by rw [hfn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, hc₀_tr⟩
        unfold pocketPullback
        cases s with
        | left => exact readRight_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
        | right => exact N3_2.readLeft_eq hU_spec hMs ⟨hc₀_in.1, hc₀_in.2.1, hc₀_tr, hc₀_map⟩
      obtain ⟨hM₁s, hM₁st, hM₁fn, hM₁op⟩ := map_ends_and_openTrace hK_qU hMsub hinvU_c hinvU_i hMs
      rw [← hM₁_eq] at hM₁s hM₁st hM₁fn hM₁op
      have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
      have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
      have hM₁h : halfChord (pocketPullback s U M) :=
        ⟨by rw [hM₁st, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
         by rw [hM₁fn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, by
           rw [hM₁_eq, N17_2Chart.map_eq hK_qU hMsub hinvU_c, N4_1.trace_ofRaw]
           rintro _ ⟨t, rfl⟩
           obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hMsub (N17_2Chart.rep_mem_trace M t)
           change InverseOn qU.chart (closure half) (M.rep t) ∈ closure half
           rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl⟩
      have hex_inj : InjOn exchange (closure half) := fun x _ y _ hxy => by
        have := congrArg exchange hxy; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
      have hM₁r_tr := N3_2.trace_rev_subset isClosed_closure hM₁h.2.2
      obtain ⟨hM₁'s, hM₁'st, hM₁'fn, hM₁'op⟩ := map_ends_and_openTrace hK hM₁r_tr
        N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hM₁s)
      have hM₁'h : halfChord (revEx (pocketPullback s U M)) :=
        ⟨by rw [hM₁'st, start_rev_curve, hM₁h.2.1, exchange_pole],
         by rw [hM₁'fn, finish_rev_curve, hM₁h.1, exchange_pt_zero], by
           rw [revEx, N17_2Chart.map_eq hK hM₁r_tr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
           rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hM₁r_tr (N17_2Chart.rep_mem_trace _ t))⟩
      refine ⟨hM₁'s, hM₁'h, disjoint_left.2 fun x hx hxr => ?_⟩
      change realPt x ∈ (revEx (pocketPullback s U M)).trace at hx
      have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
        have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
      have hx_open : realPt x ∈ (revEx (pocketPullback s U M)).openTrace := by
        rw [trace_eq_ends_union_openTrace, hM₁'h.1, hM₁'h.2.1] at hx
        rcases hx with (h0 | h1) | ho
        · exact absurd h0 hx_ne0
        · exact absurd h1 (OnePoint.coe_ne_infty _)
        · exact ho
      rw [hM₁'op, openTrace_rev_curve hM₁s] at hx_open
      obtain ⟨w, hwM₁, hwx⟩ := hx_open
      have hw_eq : w = exchange (realPt x) := by rw [← hwx, N3_2.exchange_exchange]
      have hsopp : s.opp.opp = s := by cases s <;> rfl
      have hw_s : w ∈ s.physicalRay := by
        rw [hw_eq]; have : exchange '' s.opp.physicalRay = s.physicalRay := by rw [exchange_physicalRay s.opp, hsopp]
        rw [← this]; exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
      have hqUw_U : qU.chart w ∈ U.openTrace := by
        have hb := hqU_bank; rw [hsopp] at hb; rw [← hb]; exact mem_image_of_mem _ hw_s
      obtain ⟨m, hmM, hwm⟩ := hM₁op ▸ hwM₁
      obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hMsub (openTrace_subset_trace M hmM)
      rw [N6_6Branch.inverse_at hqU hycl] at hwm
      have hm_in_U : qU.chart y ∈ U.openTrace := hwm ▸ hqUw_U
      obtain ⟨-, -, -, hqM_f, hqM_l, -, -, -, hqM_bank⟩ := incident_side_of_free hMs hMh hMfree
      have hqM_sc : StripChart qM.chart (onSphere qM.dom) (pt 0) pole := by
        have := hqM.2.2.2.2.1; rwa [hqM_f, hqM_l, hMh.1, hMh.2.1] at this
      have hUop_eq : U.openTrace = qM.chart '' (A h).arc.openTrace :=
        (map_ends_and_openTrace hK hg.2.1.2.2 hqM_sc.1.1.1.1.2 hqM_sc.2 hg.2.2.1).2.2.2
      rw [hUop_eq] at hm_in_U
      obtain ⟨z, hzA, hzm⟩ := hm_in_U
      rw [← hqM_bank] at hmM
      obtain ⟨z', hz'opp, hz'm⟩ := hmM
      have hzz' : z = z' := hqM_sc.2 (hg.2.1.2.2 (openTrace_subset_trace (A h).arc hzA))
        (by obtain ⟨t, -, rfl⟩ := hz'opp; exact N9_8.realPt_mem_closure_half t) (hzm.trans hz'm.symm)
      exact disjoint_left.1 hg.2.2.2.1 (openTrace_subset_trace (A h).arc hzA) (hzz' ▸ hz'opp)
    -- Combine `hM1'_free_ae` with `hEU_ae` projected to `Prod.fst`!
    have hEU_map : ∀ᵐ U ∂(bufferedWalks k s u M).map Prod.fst, U ∈ E_U := by
      rw [Measure.ae_map_iff measurable_fst.aemeasurable hEU_m]
      exact hEU_ae
    have hU_pr_ae : ∀ᵐ U ∂(bufferedWalks k s u M).map Prod.fst,
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
          physDescribes s u U (physRemaining s u U) ∧ (physRemaining s u U).valid :=
      hEU_map.mono fun U hU =>
        let ⟨h1, h2, h3, h4, h5, _⟩ := hEU_implies U hU
        ⟨h1, h2, h3, h4, h5⟩
    filter_upwards [hM1'_free_ae, hU_pr_ae] with U ⟨hM1s, hM1h, hM1f⟩ ⟨hUs, hUh, hUfree, hdesc, hv⟩
    rw [remCode_eq_physRemaining hUs hUh hUfree hdesc, flipCode_eq hv]
    exact upWalkCode_eq hk (Wall.valid_flip hv) h73 hM1s hM1h hM1f
  -- 3. Deduce `bufferedWalks k s u M = (upWalkCode) ⊗ₘ (downWalkKernel)`!
  have hcomp_eq : bufferedWalks k s u M = (upWalkCode k hk.1 s (u, M)) ⊗ₘ
      ⟨fun U => downWalkCode k hk.1 s u M U,
        (measurable_downWalkCode hk.1 s hsamp).comp (measurable_const.prodMk measurable_id)⟩ := by
    -- First show `∀ᵐ W ∂bufferedWalks k s u M, downTransport s W.1 (downPullbackEx s W.1 W.2) = W.2`!
    have hinv_V : ∀ᵐ W ∂bufferedWalks k s u M,
        downTransport s W.1 (downPullbackEx s W.1 W.2) = W.2 := by
      have hm_eq : MeasurableSet {W : WalkPair |
          downTransport s W.1 (downPullbackEx s W.1 W.2) = W.2} :=
        measurableSet_eq_fun
          ((measurable_downTransport s).comp (measurable_fst.prodMk (measurable_downPullbackEx s)))
          measurable_snd
      rw [hμ_eq, Measure.ae_map_iff hPhi_aem hm_eq]
      filter_upwards [hgood_ae] with h ⟨hg, hgd, -⟩
      set U := (A h).arc.map qM.chart
      set V := (A h).downArc.map qM.chart
      set qU := incident U s.opp.sign
      obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree rfl hg
      obtain ⟨hWsub, hMsub⟩ := retained_dom_and_M_subset hMs hMh hMfree rfl hg
      obtain ⟨hU_spec, hqU, _, hqU_f, hqU_l, _, _, _, _⟩ := incident_side_of_free hUs hUh hUfree
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hK_qU : IsCompact (closure (onSphere qU.dom)) := isClosed_closure.isCompact
      have hqU_cl : qU.chart '' closure half = closure (onSphere qU.dom) := N6_6Branch.closed_image hqU
      have hqU_pc := hqU.2.2.2.2.1.1.1.2
      have hqU_pi := hqU.2.2.2.2.1.2
      have hinvU_c : ContinuousOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        rw [← hqU_cl]; exact N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
      have hinvU_i : InjOn (InverseOn qU.chart (closure half)) (closure (onSphere qU.dom)) := by
        intro x hx y hy hxy
        rw [← hqU_cl] at hx hy; obtain ⟨u₁, hu₁, rfl⟩ := hx; obtain ⟨u₂, hu₂, rfl⟩ := hy
        rw [N6_6Branch.inverse_at hqU hu₁, N6_6Branch.inverse_at hqU hu₂] at hxy; rw [hxy]
      have hret_cl : MapsTo (A h).retained.chart (closure half) (closure half) := fun z hz => by
        have := N6_6Branch.closed_image hg.2.2.2.2.1
        have hsub : closure (onSphere (A h).retained.dom) ⊆ closure half :=
          closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1
        exact hsub (this ▸ mem_image_of_mem _ hz)
      have hret_dom_sub : qM.chart '' closure (onSphere (A h).retained.dom) ⊆ closure (onSphere qU.dom) := by
        have hsub_cl : closure (onSphere (A h).retained.dom) ⊆ closure half :=
          closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1
        rintro _ ⟨x, hx, rfl⟩
        exact (closure_mono hWsub) ((image_closure_subset_closure_image hch_c) ⟨x, hx, hsub_cl hx, rfl⟩)
      have hV_sub : V.trace ⊆ closure (onSphere qU.dom) := by
        have hret_c := hg.2.2.2.2.1.2.2.2.2.1.1.1.2
        have hdn_tr : (A h).downArc.trace ⊆ closure (onSphere (A h).retained.dom) := by
          rw [Pass.downArc, N17_2Chart.map_eq hK hgd.2.1.2.2 (hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange),
            N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩
          exact N6_6Branch.closed_image hg.2.2.2.2.1 ▸ mem_image_of_mem _ (N3_2.mapsTo_exchange (hgd.2.1.2.2 (N17_2Chart.rep_mem_trace _ t)))
        have hdn_cl : (A h).downArc.trace ⊆ closure half := fun z hz =>
          (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1) (hdn_tr hz)
        rw [show V = (A h).downArc.map qM.chart from rfl, N17_2Chart.map_eq hK hdn_cl hch_c, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩
        exact hret_dom_sub ⟨(A h).downArc.rep t, hdn_tr (N17_2Chart.rep_mem_trace _ t), rfl⟩
      have hsafe := SafeWalks_of_good hMs hMh hMfree hg hgd
      have hVr_s : V.rev.Simple := simple_rev_curve hsafe.2.2.2.1
      have hVr_h : halfChord V.rev := hsafe.2.1
      have hVr_sub : V.rev.trace ⊆ closure (onSphere qU.dom) := N3_2.trace_rev_subset isClosed_closure hV_sub
      set c₀ := V.rev.map (InverseOn qU.chart (closure half))
      have hc₀_tr : c₀.trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK_qU hVr_sub hinvU_c, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩
        obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hVr_sub (N17_2Chart.rep_mem_trace _ t)
        change InverseOn qU.chart (closure half) (V.rev.rep t) ∈ closure half
        rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl
      have hc₀_map : c₀.map qU.chart = V.rev := by
        rw [N17_2Chart.map_map hK_qU hK hVr_sub hinvU_c (by
            rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
            rw [N6_6Branch.inverse_at hqU hycl]; exact hycl) hqU_pc]
        rw [N17_2Chart.map_eq hK_qU hVr_sub (hqU_pc.comp hinvU_c (by
            rintro x hx; obtain ⟨y, hycl, rfl⟩ := hqU_cl.symm ▸ hx
            rw [N6_6Branch.inverse_at hqU hycl]; exact hycl))]
        have hrep := N17_2Chart.ofRaw_rep V.rev
        conv_rhs => rw [← hrep]
        congr 1; ext t
        obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hVr_sub (N17_2Chart.rep_mem_trace _ t)
        change qU.chart (InverseOn qU.chart (closure half) (V.rev.rep t)) = V.rev.rep t
        rw [← hy, N6_6Branch.inverse_at hqU hycl]
      obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK_qU hVr_sub hinvU_c hinvU_i hVr_s
      have hqU0 : qU.chart (pt 0) = pt 0 := by have := hqU.2.2.2.2.1.1.2.1; rwa [hqU_f, hUh.1] at this
      have hqU1 : qU.chart pole = pole := by have := hqU.2.2.2.2.1.1.2.2; rwa [hqU_l, hUh.2.1] at this
      have hc₀_hc : halfChord c₀ :=
        ⟨by rw [hst, hVr_h.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
         by rw [hfn, hVr_h.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, hc₀_tr⟩
      have hpb_eq : pocketPullback s U V.rev = c₀ := by
        unfold pocketPullback
        cases s with
        | left => exact readRight_eq hU_spec hVr_s ⟨hc₀_hc.1, hc₀_hc.2.1, hc₀_tr, hc₀_map⟩
        | right => exact N3_2.readLeft_eq hU_spec hVr_s ⟨hc₀_hc.1, hc₀_hc.2.1, hc₀_tr, hc₀_map⟩
      have hrevEx_invol : revEx (revEx c₀) = c₀ := by
        unfold revEx
        have htr_r := N3_2.trace_rev_subset isClosed_closure hc₀_tr
        rw [N3_2.rev_map hK htr_r N17_2Rev.continuous_exchange.continuousOn, rev_rev_curve,
          N17_2Chart.map_map hK hK hc₀_tr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
            N17_2Rev.continuous_exchange.continuousOn]
        have he : exchange ∘ exchange = id := funext N3_2.exchange_exchange
        rw [he, N61_1.map_id_curve]
      have hpt_eq : pocketTransport s U c₀ = c₀.map qU.chart := by
        unfold pocketTransport
        cases s with
        | left => exact N3_2.joinRight_eq hU_spec hc₀_hc
        | right => exact joinLeft_eq hU_spec hc₀_tr
      change (pocketTransport s U (revEx (revEx (pocketPullback s U V.rev)))).rev = V
      rw [hpb_eq, hrevEx_invol, hpt_eq, hc₀_map, rev_rev_curve]
    -- Now prove `bufferedWalks k s u M = upWalkCode ⊗ₘ downWalkKernel` by `Measure.ext_prod`!
    refine Measure.ext_prod fun {S B} hS hB => ?_
    rw [Measure.compProd_apply_prod hS hB, upWalkCode_eq hk hu h73 hMs hMh hMfree]
    let Φ_tr : Curve × Curve → Curve := fun p => downTransport s p.1 p.2
    have hΦ_tr_m : Measurable Φ_tr := measurable_downTransport s
    have hLHS : bufferedWalks k s u M (S ×ˢ B) =
        bufferedWalks k s u M {W : WalkPair | W.1 ∈ S ∧ Φ_tr (W.1, downPullbackEx s W.1 W.2) ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hinv_V] with W hW
      simp only [mem_prod, mem_setOf_eq, Φ_tr, hW]
    rw [hLHS]
    obtain ⟨κ_v, hκvM, hκvae, hpair_v⟩ := N1_1.map_pair_eq_compProd hGiven_fV
    haveI : IsMarkovKernel κ_v := hκvM
    have hE_m : MeasurableSet {q : Curve × Curve | q.1 ∈ S ∧ Φ_tr q ∈ B} :=
      (measurable_fst hS).inter (hΦ_tr_m hB)
    have h1 : bufferedWalks k s u M {W : WalkPair | W.1 ∈ S ∧ Φ_tr (W.1, downPullbackEx s W.1 W.2) ∈ B} =
        (((bufferedWalks k s u M).map Prod.fst) ⊗ₘ κ_v) {q : Curve × Curve | q.1 ∈ S ∧ Φ_tr q ∈ B} := by
      rw [← hpair_v, Measure.map_apply (measurable_fst.prodMk (measurable_downPullbackEx s)) hE_m]
      rfl
    rw [h1, Measure.compProd_apply hE_m, ← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hκvae] with U hU
    by_cases hUS : U ∈ S
    · rw [indicator_of_mem hUS, hU]
      change upWalkCode k hk.1 s.opp (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))
          (Prod.mk U ⁻¹' {q | q.1 ∈ S ∧ Φ_tr q ∈ B}) = downWalkCode k hk.1 s u M U B
      unfold downWalkCode
      rw [Measure.map_apply (hΦ_tr_m.comp (measurable_const.prodMk measurable_id)) hB]
      congr 1; ext V'; simp [hUS, Φ_tr]
    · rw [indicator_of_notMem hUS]
      have hemp : Prod.mk U ⁻¹' {q : Curve × Curve | q.1 ∈ S ∧ Φ_tr q ∈ B} = ∅ := by ext V'; simp [hUS]
      rw [hemp, measure_empty]
  exact ⟨hμ_prob, hSafe_ae, hU_props_ae, hGiven_buf, hcomp_eq⟩

/-- **Complete discharge of `UpPassExchange.sideKernel_ok` from exact `N7_2At k` and `N7_3At k` ALONE!** -/
theorem sideKernel_ok_of_n7_2_n7_3 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hs : p.required s)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    AEMeasurable (bufferedWalks k s (p.wall s)) (p.ordinaryLaw k) ∧
    ∀ᵐ M ∂p.ordinaryLaw k,
      IsProbabilityMeasure (bufferedWalks k s (p.wall s) M) ∧
      ∀ᵐ W ∂bufferedWalks k s (p.wall s) M, SafeWalks s M W := by
  have hu : (p.wall s).valid := hp.1 s
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) hu).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂p.ordinaryLaw k, M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray := by
    filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
    exact ⟨hMs, hMh, disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s hs) hx ⟨x, hxr, rfl⟩⟩
  -- Build the measurable `compProd` kernel `M ↦ (upWalkCode) ⊗ₘ (downWalkCode)`!
  let K_up : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 s (p.wall s, M),
      (measurable_upWalkCode hk.1 s hsamp).comp (measurable_const.prodMk measurable_id)⟩
  let K_dn : Kernel (Curve × Curve) Curve :=
    ⟨fun MU => downWalkCode k hk.1 s (p.wall s) MU.1 MU.2,
      (measurable_downWalkCode hk.1 s hsamp).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)⟩
  haveI : IsMarkovKernel K_up := ⟨fun M => by
    change IsProbabilityMeasure (upWalkCode k hk.1 s (p.wall s, M))
    unfold upWalkCode
    set L := (N5_3.exists_word_field_kernel k hk.1).choose
    set v := inSideCode s (p.wall s, M)
    set P_v := L (passWordCode k s v)
    haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
      split_ifs with h <;> [exact h; infer_instance]
    have hm : Measurable (fun h : HField =>
        N42_1RecordOperations.mapCurve (wallChart s M) (upArcCode k s (v, h))) :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk ((measurable_upArcCode s hsamp).comp (measurable_const.prodMk measurable_id)))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩
  haveI : IsMarkovKernel K_dn := ⟨fun MU => isProbabilityMeasure_downWalkCode hk.1 s hsamp (p.wall s) MU.1 MU.2⟩
  let K_full : Curve → Measure WalkPair := fun M =>
    (K_up M) ⊗ₘ ⟨fun U => K_dn (M, U), K_dn.measurable.comp (measurable_const.prodMk measurable_id)⟩
  have hK_full_m : Measurable K_full := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have heq : (fun M : Curve => K_full M E) =
        fun M => ∫⁻ U, K_dn (M, U) (Prod.mk U ⁻¹' E) ∂K_up M := funext fun M => by
      exact Measure.compProd_apply hE
    rw [heq]
    have hinner : Measurable (fun MU : Curve × Curve => K_dn MU (Prod.mk MU.2 ⁻¹' E)) := by
      have hE' : MeasurableSet {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E} :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hE
      have heq' : (fun MU : Curve × Curve => K_dn MU (Prod.mk MU.2 ⁻¹' E)) =
          fun MU => ∫⁻ V, ({q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E}).indicator 1 (MU, V) ∂K_dn MU := funext fun MU => by
        have h1 : (fun V => ({q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E}).indicator (1 : (Curve × Curve) × Curve → ℝ≥0∞) (MU, V)) =
            (Prod.mk MU.2 ⁻¹' E).indicator 1 := by
          funext V; by_cases hm : (MU.2, V) ∈ E <;> simp [hm]
        rw [h1, lintegral_indicator_one (measurable_prodMk_left hE)]
      rw [heq']
      exact (measurable_const.indicator hE').lintegral_kernel_prod_right
    exact hinner.lintegral_kernel_prod_right
  refine ⟨hK_full_m.aemeasurable.congr ?_, ?_⟩
  · filter_upwards [hM_good] with M ⟨hMs, hMh, hMfree⟩
    exact (bufferedWalks_characterization hk hu h73 hMs hMh hMfree).2.2.2.2.symm
  · filter_upwards [hM_good] with M ⟨hMs, hMh, hMfree⟩
    have hc := bufferedWalks_characterization hk hu h73 hMs hMh hMfree
    exact ⟨hc.1, hc.2.1⟩

end IGBlueprint.Lib.N7_4