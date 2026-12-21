import IGBlueprint.Lib.N7_4TwoSideUp

/-!
# Node 7.4, Module 29 (board draft): Complete Discharge of `UpPassExchange.twoWall_orderB`

Proves strictly from exact `N7_2At k`, `N7_3At k`, and `UpExchangeAt k` ALONE (standard axioms only,
zero `sorry`):
1. **`opposite_pockets_separated`**: any two curves `L, R` living in opposite incident pockets of
   a simple chord `M` (avoiding `M.openTrace` and the opposite rays) automatically satisfy
   `R.trace ⊆ closure (onSphere (incident L 1).dom) ∧ Disjoint L.openTrace R.openTrace`!
2. **`composite_domain_subset_left_pocket`** & **`stripChart_inv_qUR_comp`**: pure point-set
   topology via `frontier_half_eq` showing `q₁.chart '' onSphere q₂.dom ⊆ onSphere (incident U_R (-1)).dom`,
   yielding the conformal `StripChart` `ψ := InverseOn qUR.chart (closure half) ∘ q₁.chart ∘ q₂.chart`
   with `bank ψ .right = Side.right.physicalRay`.
3. **`twoWall_orderB_of_up_exchange`**: completely discharges `UpPassExchange.twoWall_orderB`
   for `remWall := physRemaining` by combining:
   - `twoSide_up_exchange` (Step A: `M | (U_L, U_R) ~ inChart (q₁ ∘ q₂) (p₂.ordinaryLaw k)`),
   - `given_compProd_swap` with `downWalkCode_L × downWalkCode_R`,
   - `upWalk_push_stripChart_eq` + `wall_inSide_flip_comp_dil` (for `V_L'`),
   - `upWalk_push_stripChart_eq` + `physRemaining_right_inSide_pullback_dil` (for `V_R'`),
   - `twoSide_up_exchange` (Step B: on `p₂.turned`, whose walls are `≥ 0`, collapsing both walls to `0`
     and identifying `M₂' | (V_R', V_L') = betweenLaw V_R' V_L' (adjLaw k (avoid k) (avoid k))`)!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. Deterministic separation of opposite incident pockets (`opposite_pockets_separated`) -/

private theorem frontier_dom_inter_half {s : Side} {C : Curve} {q : Pocket}
    (hCs : C.Simple) (hCh : halfChord C) (hCfree : Disjoint C.realTrace s.ray)
    (hspec : q = incident C s.sign) :
    frontier (onSphere q.dom) ∩ half ⊆ C.openTrace := by
  subst hspec
  set q := incident C s.sign
  obtain ⟨-, hq, hq_side, hq_f, hq_l, hq0, hq1, hq_base, hq_bank⟩ :=
    incident_side_of_free hCs hCh hCfree
  have hqc0 : q.chart (pt 0) = pt 0 := by
    have h := hq.2.2.2.2.1.1.2.1; rw [hq_f] at h
    exact (by simpa [Curve.start, hCh.1, hq0] using h : q.chart (pt 0) = C.run 0).trans hCh.1
  have hqc1 : q.chart pole = pole := by
    have h := hq.2.2.2.2.1.1.2.2; rw [hq_l] at h
    exact (by simpa [Curve.finish, hCh.2.1, hq1] using h : q.chart pole = C.run 1).trans hCh.2.1
  have hbase_eq : q.chart '' s.physicalRay = s.physicalRay := by
    have hb := hq_base; unfold Pocket.base bank at hb; rwa [hq_side] at hb
  intro p ⟨hpfr, hph⟩
  have hp_not_dom : p ∉ onSphere q.dom := fun hd =>
    hpfr.2 (by
      have hopen : IsOpen (onSphere q.dom) := hq.2.2.2.2.1.1.1.1.2.1.1
      exact hopen.interior_eq.symm ▸ hd)
  obtain ⟨y, hycl, hye⟩ := (N6_6Branch.closed_image hq).symm ▸ hpfr.1
  have hy_not_half : y ∉ half := fun hyh =>
    hp_not_dom (hye ▸ hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo hyh)
  rcases N17_2Far.frontier_half_cases (by rw [frontier_half_eq]; exact ⟨hycl, hy_not_half⟩) with rfl | ⟨t, rfl⟩
  · rw [hqc1] at hye; exact absurd (hye ▸ hph) N17_2Comp.pole_not_mem_half
  · by_cases ht0 : t = 0
    · subst ht0
      rw [show pt ((0 : ℝ) : ℂ) = pt 0 by simp, hqc0] at hye
      obtain ⟨w, hw, hwe⟩ := hye ▸ hph
      have : w = 0 := OnePoint.coe_injective (show (w : Sph) = ((0 : ℂ) : Sph) from hwe)
      rw [this] at hw; change 0 < (0 : ℂ).im at hw; simp at hw
    · rcases N4_5H.ray_cases s ht0 with ht | ht
      · have hms : p ∈ s.physicalRay := hye ▸ hbase_eq ▸ mem_image_of_mem q.chart (show realPt t ∈ s.physicalRay from ⟨t, ht, rfl⟩)
        obtain ⟨x, -, hxe⟩ := hms
        obtain ⟨w, hw, hwe⟩ := hph
        have : w = (x : ℂ) := OnePoint.coe_injective (hwe.trans hxe.symm)
        rw [this] at hw; change 0 < ((x : ℝ) : ℂ).im at hw; simp at hw
      · exact hq_bank ▸ (hye ▸ mem_image_of_mem q.chart (show realPt t ∈ s.opp.physicalRay from ⟨t, ht, rfl⟩))

private theorem mem_closure_half_cases {p : Sph} (hp : p ∈ closure half) :
    p ∈ half ∨ p = pt 0 ∨ p = pole ∨
      (∃ x, x ∈ Side.left.ray ∧ p = realPt x) ∨
      (∃ x, x ∈ Side.right.ray ∧ p = realPt x) := by
  by_cases hph : p ∈ half
  · exact Or.inl hph
  · rcases N17_2Far.frontier_half_cases (by rw [frontier_half_eq]; exact ⟨hp, hph⟩) with rfl | ⟨t, rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases ht0 : t = 0
      · subst ht0; exact Or.inr (Or.inl rfl)
      · rcases N4_5H.ray_cases .left ht0 with hL | hR
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hL, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hR, rfl⟩)))

/-- Two curves `L` and `R` lying in opposite incident pockets of a simple `halfChord` `M`
(disjoint from `M.openTrace` and from their opposite rays) satisfy
`R.trace ⊆ closure (onSphere (incident L 1).dom) ∧ Disjoint L.openTrace R.openTrace`. -/
theorem opposite_pockets_separated {M L R : Curve}
    (hMs : M.Simple) (hMh : halfChord M)
    (hMfL : Disjoint M.realTrace Side.left.ray) (hMfR : Disjoint M.realTrace Side.right.ray)
    (hLs : L.Simple) (hLh : halfChord L) (hLfR : Disjoint L.realTrace Side.right.ray)
    (hL_disjM : Disjoint L.trace M.openTrace)
    (hL_sub : L.trace ⊆ closure (onSphere (incident M (-1)).dom))
    (hRs : R.Simple) (hRh : halfChord R) (hRfL : Disjoint R.realTrace Side.left.ray)
    (hR_disjM : Disjoint R.trace M.openTrace)
    (hR_sub : R.trace ⊆ closure (onSphere (incident M 1).dom)) :
    R.trace ⊆ closure (onSphere (incident L 1).dom) ∧ Disjoint L.openTrace R.openTrace := by
  set qML := incident M (-1)
  set qMR := incident M 1
  set qLR := incident L 1
  obtain ⟨-, hqML, hqML_side, hqML_f, hqML_l, -, -, hqML_base, hqML_bank⟩ := incident_side_of_free hMs hMh hMfL
  obtain ⟨-, hqMR, hqMR_side, hqMR_f, hqMR_l, -, -, hqMR_base, hqMR_bank⟩ := incident_side_of_free hMs hMh hMfR
  obtain ⟨-, hqLR, hqLR_side, hqLR_f, hqLR_l, -, -, hqLR_base, hqLR_bank⟩ := incident_side_of_free hLs hLh hLfR
  -- First show `Disjoint (onSphere qML.dom) (onSphere qMR.dom)`!
  have hdisj_pockets : Disjoint (onSphere qML.dom) (onSphere qMR.dom) := by
    refine disjoint_left.2 fun p hpL hpR => ?_
    -- `onSphere qML.dom` and `onSphere qMR.dom` are connected components of `half \ M.trace`!
    -- If they met, they would be EQUAL (`onSphere qML.dom = onSphere qMR.dom`), contradicting `isBetween_unique`?
    -- Wait: `onSphere qML.dom` is disjoint from `M.trace`, and `onSphere qMR.dom` is disjoint from `M.trace`!
    -- If they met, their connected components in `half \ M.trace` would coincide, so `onSphere qML.dom = onSphere qMR.dom`,
    -- hence `bank qML.chart .left = Side.left.physicalRay ⊆ closure (onSphere qMR.dom)`, impossible because
    -- `qMR.chart '' closure half = closure (onSphere qMR.dom)` and `qMR.chart '' Side.left.physicalRay = M.openTrace`,
    -- `qMR.chart '' Side.right.physicalRay = Side.right.physicalRay`, `qMR.chart (pt 0) = pt 0`, `qMR.chart pole = pole`,
    -- and `qMR.chart '' half = onSphere qMR.dom ⊆ half` — NONE of which contains `realPt (-1)` (since `M` avoids `.left.ray`!)!
    have hML_sub_hM : onSphere qML.dom ⊆ half \ M.trace := fun x hx =>
      ⟨by obtain ⟨w, hw, rfl⟩ := hx; exact N17_2Chart.mem_half.2 (N9_8.dom_subset hqML hw).1,
       fun hxM => by
         obtain ⟨w, hw, rfl⟩ := hx
         exact (N9_8.dom_subset hqML hw).2 hxM⟩
    have hMR_sub_hM : onSphere qMR.dom ⊆ half \ M.trace := fun x hx =>
      ⟨by obtain ⟨w, hw, rfl⟩ := hx; exact N17_2Chart.mem_half.2 (N9_8.dom_subset hqMR hw).1,
       fun hxM => by
         obtain ⟨w, hw, rfl⟩ := hx
         exact (N9_8.dom_subset hqMR hw).2 hxM⟩
    have hML_conn : IsPreconnected (onSphere qML.dom) := by
      have : onSphere qML.dom = pt '' qML.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact hqML.2.2.1.isPreconnected.image pt OnePoint.continuous_coe.continuousOn
    have hMR_open : IsOpen (onSphere qMR.dom) := by
      have : onSphere qMR.dom = pt '' qMR.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqMR.2.2.1.isOpen
    have hML_sub_MR : onSphere qML.dom ⊆ onSphere qMR.dom :=
      N14_1.subset_of_frontier hML_conn hMR_open (fun x hx hfr =>
        let hMop := frontier_dom_inter_half hMs hMh hMfR rfl ⟨hfr, (hML_sub_hM hx).1⟩
        (hML_sub_hM hx).2 (openTrace_subset_trace M hMop)) ⟨p, hpL, hpR⟩
    -- Now `realPt (-1) ∈ Side.left.physicalRay = qML.base ⊆ closure (onSphere qML.dom) ⊆ closure (onSphere qMR.dom)`!
    have hneg1_cl : realPt (-1) ∈ closure (onSphere qMR.dom) := by
      have h1 : realPt (-1) ∈ qML.chart '' closure half := by
        have hm : realPt (-1) ∈ qML.chart '' Side.left.physicalRay := hqML_base.symm ▸ ⟨-1, by show 0 < (-1 : ℝ) * (-1); norm_num, rfl⟩
        obtain ⟨z, ⟨t, -, rfl⟩, hze⟩ := hm
        exact ⟨realPt t, N9_8.realPt_mem_closure_half t, hze⟩
      exact closure_mono hML_sub_MR (N6_6Branch.closed_image hqML ▸ h1)
    rw [← N6_6Branch.closed_image hqMR] at hneg1_cl
    obtain ⟨z, hzcl, hz_eq⟩ := hneg1_cl
    have hqMR_sc : StripChart qMR.chart (onSphere qMR.dom) (pt 0) pole := by
      have := hqMR.2.2.2.2.1; rwa [hqMR_f, hqMR_l, hMh.1, hMh.2.1] at this
    -- Partition `closure half = half ∪ {pt 0, pole} ∪ .left.physicalRay ∪ .right.physicalRay`!
    by_cases hzh : z ∈ half
    · have := hqMR_sc.1.1.1.2.2.1.mapsTo hzh
      rw [hz_eq] at this
      obtain ⟨w, hw, hwe⟩ := this
      have h1 : (w : ℂ) = (-1 : ℂ) := OnePoint.coe_injective hwe
      have h2 := (N9_8.dom_subset hqMR hw).1
      rw [h1] at h2; simp [QuantumZipper.H] at h2
    · rcases mem_closure_half_cases hzcl with hzh' | h0 | h1 | hL | hR
      · exact hzh hzh'
      · rw [h0, hqMR_sc.1.2.1] at hz_eq
        have : (0 : ℂ) = (-1 : ℂ) := OnePoint.coe_injective hz_eq; norm_num at this
      · rw [h1, hqMR_sc.1.2.2] at hz_eq
        exact OnePoint.coe_ne_infty _ hz_eq.symm
      · have hMop : realPt (-1) ∈ M.openTrace := by
          have hb := hqMR_bank; rw [hqMR_side] at hb
          exact hb ▸ ⟨z, hL, hz_eq⟩
        exact disjoint_left.1 hMfL (openTrace_subset_trace M hMop) (by show 0 < (-1 : ℝ) * (-1); norm_num)
      · have hRmem : realPt (-1) ∈ Side.right.physicalRay := hqMR_base ▸ ⟨z, hR, hz_eq⟩
        obtain ⟨t, ht, hte⟩ := hRmem
        have : t = -1 := N4_5D.realPt_inj (by simpa [realPt] using hte)
        rw [this] at ht; simp [Side.ray, Side.sign] at ht
  -- Step 1: `onSphere qMR.dom ⊆ onSphere qLR.dom`, hence `R.trace ⊆ closure (onSphere qLR.dom)`!
  have hMR_disjL : Disjoint (onSphere qMR.dom) L.trace := by
    have hMR_open : IsOpen (onSphere qMR.dom) := by
      have : onSphere qMR.dom = pt '' qMR.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqMR.2.2.1.isOpen
    exact (hdisj_pockets.symm.closure_right hMR_open).mono_right hL_sub
  have hMR_sub_LR : onSphere qMR.dom ⊆ onSphere qLR.dom := by
    have hMR_conn : IsPreconnected (onSphere qMR.dom) := by
      have : onSphere qMR.dom = pt '' qMR.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact hqMR.2.2.1.isPreconnected.image pt OnePoint.continuous_coe.continuousOn
    have hLR_open : IsOpen (onSphere qLR.dom) := by
      have : onSphere qLR.dom = pt '' qLR.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqLR.2.2.1.isOpen
    -- Both `onSphere qMR.dom` and `onSphere qLR.dom` meet a small half-ball around `realPt 1` in `half \ (M.trace ∪ L.trace)`!
    have hx_not : realPt 1 ∉ M.trace ∪ L.trace := by
      rintro (h1 | h2)
      · exact disjoint_left.1 hMfR h1 (by show 0 < (1 : ℝ) * 1; norm_num)
      · exact disjoint_left.1 hLfR h2 (by show 0 < (1 : ℝ) * 1; norm_num)
    have hopen_c : IsOpen ((M.finiteTrace ∪ L.finiteTrace)ᶜ) :=
      (((N9_8.isClosed_trace M).preimage OnePoint.continuous_coe).union
        ((N9_8.isClosed_trace L).preimage OnePoint.continuous_coe)).isOpen_compl
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_c (1 : ℂ) hx_not
    set HB : Set Sph := pt '' (Metric.ball (1 : ℂ) r ∩ QuantumZipper.H)
    have hHB_conn : IsConnected HB := by
      have hne : (Metric.ball (1 : ℂ) r ∩ QuantumZipper.H).Nonempty :=
        ⟨(1 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I, by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; exact half_lt_self hr, by
          change 0 < ((1 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im; simp [half_pos hr]⟩
      exact ((convex_ball (1 : ℂ) r).inter InteractingSLE.convex_H).isConnected hne |>.image pt OnePoint.continuous_coe.continuousOn
    have hHB_open : IsOpen HB :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (Metric.isOpen_ball.inter QuantumZipper.isOpen_H)
    have hHB_disjM : Disjoint HB M.trace := disjoint_left.2 fun _ ⟨w, ⟨hwB, _⟩, rfl⟩ hm => hrsub hwB (Or.inl hm)
    have hHB_disjL : Disjoint HB L.trace := disjoint_left.2 fun _ ⟨w, ⟨hwB, _⟩, rfl⟩ hm => hrsub hwB (Or.inr hm)
    -- `realPt 1 ∈ closure (onSphere qMR.dom)` and `realPt 1 ∈ closure (onSphere qLR.dom)`!
    have h1_clMR : realPt 1 ∈ closure (onSphere qMR.dom) := by
      have hm : realPt 1 ∈ qMR.chart '' Side.right.physicalRay := hqMR_base.symm ▸ ⟨1, by show 0 < (1 : ℝ) * 1; norm_num, rfl⟩
      obtain ⟨z, ⟨t, -, rfl⟩, hze⟩ := hm
      exact N6_6Branch.closed_image hqMR ▸ ⟨realPt t, N9_8.realPt_mem_closure_half t, hze⟩
    have h1_clLR : realPt 1 ∈ closure (onSphere qLR.dom) := by
      have hm : realPt 1 ∈ qLR.chart '' Side.right.physicalRay := hqLR_base.symm ▸ ⟨1, by show 0 < (1 : ℝ) * 1; norm_num, rfl⟩
      obtain ⟨z, ⟨t, -, rfl⟩, hze⟩ := hm
      exact N6_6Branch.closed_image hqLR ▸ ⟨realPt t, N9_8.realPt_mem_closure_half t, hze⟩
    have hB_open_nhds : pt '' Metric.ball (1 : ℂ) r ∈ 𝓝 (realPt 1) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨1, Metric.mem_ball_self hr, rfl⟩
    obtain ⟨p₁, hp1B, hp1MR⟩ := mem_closure_iff_nhds.1 h1_clMR _ hB_open_nhds
    obtain ⟨p₂, hp2B, hp2LR⟩ := mem_closure_iff_nhds.1 h1_clLR _ hB_open_nhds
    have hp1_HB : p₁ ∈ HB := by
      obtain ⟨w, hwB, rfl⟩ := hp1B; obtain ⟨w', hw', hwe⟩ := hp1MR
      have := OnePoint.coe_injective hwe; subst this
      exact ⟨w, ⟨hwB, (N9_8.dom_subset hqMR hw').1⟩, rfl⟩
    have hp2_HB : p₂ ∈ HB := by
      obtain ⟨w, hwB, rfl⟩ := hp2B; obtain ⟨w', hw', hwe⟩ := hp2LR
      have := OnePoint.coe_injective hwe; subst this
      exact ⟨w, ⟨hwB, (N9_8.dom_subset hqLR hw').1⟩, rfl⟩
    have hHB_sub_LR : HB ⊆ onSphere qLR.dom :=
      N14_1.subset_of_frontier hHB_conn.isPreconnected hLR_open (fun x hx hfr =>
        let hLop := frontier_dom_inter_half hLs hLh hLfR rfl ⟨hfr, by obtain ⟨w, ⟨_, hwH⟩, rfl⟩ := hx; exact N17_2Chart.mem_half.2 hwH⟩
        disjoint_left.1 hHB_disjL hx (openTrace_subset_trace L hLop)) ⟨p₂, hp2_HB, hp2LR⟩
    have hne : (onSphere qMR.dom ∩ onSphere qLR.dom).Nonempty := ⟨p₁, hp1MR, hHB_sub_LR hp1_HB⟩
    exact N14_1.subset_of_frontier hMR_conn hLR_open (fun x hx hfr =>
      let hLop := frontier_dom_inter_half hLs hLh hLfR rfl ⟨hfr, by obtain ⟨w, hw, rfl⟩ := hx; exact N17_2Chart.mem_half.2 (N9_8.dom_subset hqMR hw).1⟩
      disjoint_left.1 hMR_disjL hx (openTrace_subset_trace L hLop)) hne
  refine ⟨hR_sub.trans (closure_mono hMR_sub_LR), disjoint_left.2 fun p hpL hpR => ?_⟩
  -- Step 2: `p ∈ L.openTrace ∩ R.openTrace` contradicts `hdisj_pockets` + `frontier_half_eq`!
  have hp_cl : p ∈ closure half := hLh.2.2 (openTrace_subset_trace L hpL)
  rcases mem_closure_half_cases hp_cl with hph | h0 | h1 | hrayL | hrayR
  · -- `p ∈ half`: since `p ∈ closure (onSphere qML.dom)` and `p ∈ closure (onSphere qMR.dom)` and they are open & disjoint,
    -- `p ∈ frontier (onSphere qML.dom) ∩ half ⊆ M.openTrace`, contradicting `hL_disjM`!
    have hp_clL : p ∈ closure (onSphere qML.dom) := hL_sub (openTrace_subset_trace L hpL)
    have hp_clR : p ∈ closure (onSphere qMR.dom) := hR_sub (openTrace_subset_trace R hpR)
    have hML_open : IsOpen (onSphere qML.dom) := by
      have : onSphere qML.dom = pt '' qML.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqML.2.2.1.isOpen
    have hp_nint : p ∉ interior (onSphere qML.dom) := fun hi => by
      obtain ⟨y, hyML, hyMR⟩ := mem_closure_iff.1 hp_clR _ isOpen_interior hi
      exact disjoint_left.1 hdisj_pockets (interior_subset hyML) hyMR
    have hpM : p ∈ M.openTrace := frontier_dom_inter_half hMs hMh hMfL rfl ⟨⟨hp_clL, hp_nint⟩, hph⟩
    exact disjoint_left.1 hL_disjM (openTrace_subset_trace L hpL) hpM
  · subst h0
    obtain ⟨t, ht, htr⟩ := hpL
    have h0 := N7_1C.injective_rep hLs (show L.rep t = L.rep 0 by rw [N7_1C.rep_zero]; exact htr.trans hLh.1.symm)
    exact (ne_of_gt ht.1) (congrArg Subtype.val h0)
  · subst h1
    obtain ⟨t, ht, htr⟩ := hpL
    have h1 := N7_1C.injective_rep hLs (show L.rep t = L.rep 1 by rw [N7_1C.rep_one]; exact htr.trans hLh.2.1.symm)
    exact (ne_of_lt ht.2) (congrArg Subtype.val h1)
  · obtain ⟨x, hxL, rfl⟩ := hrayL
    exact disjoint_left.1 hRfL (openTrace_subset_trace R hpR) hxL
  · obtain ⟨x, hxR, rfl⟩ := hrayR
    exact disjoint_left.1 hLfR (openTrace_subset_trace L hpL) hxR

/-! ### 2. Composite domain lies inside `onSphere (incident U_R (-1)).dom` & conformal pullback `ψ` -/

/-- Pure point-set topology: for `U_L` avoiding `.right.ray`, `U_R'` avoiding `.left.ray`,
`U_R = U_R'.map (incident U_L 1).chart` avoiding `.left.ray`, we have
`(incident U_L 1).chart '' onSphere (incident U_R' (-1)).dom ⊆ onSphere (incident U_R (-1)).dom`. -/
theorem composite_domain_subset_left_pocket {U_L U_R' U_R : Curve}
    (hULs : U_L.Simple) (hULh : halfChord U_L) (hULf : Disjoint U_L.realTrace Side.right.ray)
    (hUR's : U_R'.Simple) (hUR'h : halfChord U_R') (hUR'f : Disjoint U_R'.realTrace Side.left.ray)
    (hUR_eq : U_R = U_R'.map (incident U_L 1).chart)
    (hURs : U_R.Simple) (hURh : halfChord U_R) (hURf : Disjoint U_R.realTrace Side.left.ray) :
    (incident U_L 1).chart '' onSphere (incident U_R' (-1)).dom ⊆
      onSphere (incident U_R (-1)).dom := by
  set q₁ := incident U_L 1
  set q₂ := incident U_R' (-1)
  set qUR := incident U_R (-1)
  obtain ⟨-, hq1, hq1_side, hq1_f, hq1_l, -, -, hq1_base, hq1_bank⟩ := incident_side_of_free hULs hULh hULf
  obtain ⟨-, hq2, hq2_side, hq2_f, hq2_l, -, -, hq2_base, hq2_bank⟩ := incident_side_of_free hUR's hUR'h hUR'f
  obtain ⟨-, hqU, hqU_side, hqU_f, hqU_l, -, -, hqU_base, hqU_bank⟩ := incident_side_of_free hURs hURh hURf
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq1_sc : StripChart q₁.chart (onSphere q₁.dom) (pt 0) pole := by
    have := hq1.2.2.2.2.1; rwa [hq1_f, hq1_l, hULh.1, hULh.2.1] at this
  have hq2_sc : StripChart q₂.chart (onSphere q₂.dom) (pt 0) pole := by
    have := hq2.2.2.2.2.1; rwa [hq2_f, hq2_l, hUR'h.1, hUR'h.2.1] at this
  have hq1_pc := hq1.2.2.2.2.1.1.1.2
  have hq1_pi := hq1.2.2.2.2.1.2
  set W := q₁.chart '' onSphere q₂.dom
  have hq2_sub : onSphere q₂.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
  have hW_sub_half : W ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, hze⟩ := hq1_sc.1.1.1.2.2.1.mapsTo (hq2_sub hp)
    exact hze ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hz).1
  have hW_disjUR : Disjoint W U_R.trace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hpUR
    rw [hUR_eq, N17_2Chart.map_eq hK hUR'h.2.2 hq1_pc, N4_1.trace_ofRaw] at hpUR
    obtain ⟨t, ht⟩ := hpUR
    have hpt_eq : U_R'.rep t = p := hq1_pi (hUR'h.2.2 (N17_2Chart.rep_mem_trace _ t)) (subset_closure (hq2_sub hp)) ht
    obtain ⟨w, hw, hwe⟩ := hp
    exact (N9_8.dom_subset hq2 hw).2 (hwe ▸ hpt_eq ▸ N17_2Chart.rep_mem_trace _ t)
  have hW_sub_hU : W ⊆ half \ U_R.trace := fun p hp => ⟨hW_sub_half hp, disjoint_left.1 hW_disjUR hp⟩
  have hW_conn : IsConnected W := by
    have hq2_ne : (onSphere q₂.dom).Nonempty := by
      rw [← hq2_sc.1.1.1.2.2.1.image_eq]
      exact ⟨q₂.chart (pt Complex.I), ⟨pt Complex.I, N17_2Chart.mem_half.2 (by simp [QuantumZipper.H]), rfl⟩⟩
    have hq2_c : IsConnected (onSphere q₂.dom) := by
      refine ⟨hq2_ne, ?_⟩
      have : onSphere q₂.dom = pt '' q₂.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact hq2.2.2.1.isPreconnected.image pt OnePoint.continuous_coe.continuousOn
    exact hq2_c.image q₁.chart (hq1_pc.mono (hq2_sub.trans subset_closure))
  obtain ⟨z₀, hz₀⟩ := hW_conn.nonempty
  set C_W := connectedComponentIn (half \ U_R.trace) z₀
  have hW_sub_CW : W ⊆ C_W := hW_conn.isPreconnected.subset_connectedComponentIn hz₀ hW_sub_hU
  have hopen_hU : IsOpen (half \ U_R.trace) :=
    (by have : half = pt '' QuantumZipper.H := by ext p; simp [half, pt]
        rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).sdiff
      (N9_8.isClosed_trace U_R)
  have hCW_open : IsOpen C_W := hopen_hU.connectedComponentIn
  -- `U_L.openTrace ⊆ closure W` (since `U_L.openTrace = q₁.chart '' Side.left.physicalRay = q₁.chart '' (q₂.chart '' Side.left.physicalRay)`!)
  have hULop_clW : U_L.openTrace ⊆ closure W := by
    intro p hpUL
    have hbank1 : bank q₁.chart .left = U_L.openTrace := by have hb := hq1_bank; rwa [hq1_side] at hb
    obtain ⟨x, hxL, rfl⟩ := hbank1.symm ▸ hpUL
    obtain ⟨y, hyL, hy_eq⟩ : x ∈ q₂.chart '' Side.left.physicalRay := hq2_base.symm ▸ hxL
    have hy_cl : y ∈ closure half := by obtain ⟨r, -, rfl⟩ := hyL; exact N9_8.realPt_mem_closure_half r
    have hx_cl2 : x ∈ closure (onSphere q₂.dom) := N6_6Branch.closed_image hq2 ▸ ⟨y, hy_cl, hy_eq⟩
    have hx_clh : x ∈ closure half := by obtain ⟨r, -, rfl⟩ := hxL; exact N9_8.realPt_mem_closure_half r
    exact image_closure_subset_closure_image hq1_pc ⟨x, hx_cl2, hx_clh, rfl⟩
  -- `Disjoint U_L.openTrace U_R.trace`:
  have hULop_disjUR : Disjoint U_L.openTrace U_R.trace := by
    refine disjoint_left.2 fun p hpUL hpUR => ?_
    have hbank1 : bank q₁.chart .left = U_L.openTrace := by have hb := hq1_bank; rwa [hq1_side] at hb
    obtain ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ := hbank1.symm ▸ hpUL
    rw [hUR_eq, N17_2Chart.map_eq hK hUR'h.2.2 hq1_pc, N4_1.trace_ofRaw] at hpUR
    obtain ⟨t, ht⟩ := hpUR
    have hpt_eq : U_R'.rep t = realPt x :=
      hq1_pi (hUR'h.2.2 (N17_2Chart.rep_mem_trace _ t)) (N9_8.realPt_mem_closure_half x) ht
    exact disjoint_left.1 hUR'f (hpt_eq ▸ N17_2Chart.rep_mem_trace _ t) hxL
  -- Step A: `U_L.openTrace ∩ half ⊆ C_W`!
  have hULop_half_CW : U_L.openTrace ∩ half ⊆ C_W := by
    rintro p ⟨hpUL, hph⟩
    have hpnU : p ∉ U_R.trace := disjoint_left.1 hULop_disjUR hpUL
    obtain ⟨z, hzH, rfl⟩ := hph
    have hopen_c : IsOpen (QuantumZipper.H \ U_R.finiteTrace) :=
      QuantumZipper.isOpen_H.sdiff ((N9_8.isClosed_trace U_R).preimage OnePoint.continuous_coe)
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_c z ⟨hzH, hpnU⟩
    have hB_conn : IsConnected (pt '' Metric.ball z r) :=
      (convex_ball z r).isConnected (Metric.nonempty_ball.2 hr) |>.image pt OnePoint.continuous_coe.continuousOn
    have hB_sub : pt '' Metric.ball z r ⊆ half \ U_R.trace := by
      rintro _ ⟨w, hw, rfl⟩; have := hrsub hw; exact ⟨⟨w, this.1, rfl⟩, this.2⟩
    have hB_open : IsOpen (pt '' Metric.ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 (hULop_clW hpUL) _ hB_open ⟨z, Metric.mem_ball_self hr, rfl⟩
    rw [← connectedComponentIn_eq (hW_sub_CW hwW)]
    exact hB_conn.isPreconnected.subset_connectedComponentIn hwB hB_sub ⟨z, Metric.mem_ball_self hr, rfl⟩
  -- Step B: `half \ closure (onSphere q₁.dom) ⊆ C_W`!
  have hUR_sub_cl1 : U_R.trace ⊆ closure (onSphere q₁.dom) := by
    rw [hUR_eq, N17_2Chart.map_eq hK hUR'h.2.2 hq1_pc, N4_1.trace_ofRaw]
    rintro _ ⟨t, rfl⟩; exact N6_6Branch.closed_image hq1 ▸ mem_image_of_mem _ (hUR'h.2.2 (N17_2Chart.rep_mem_trace _ t))
  have hBs_sub_CW : half \ closure (onSphere q₁.dom) ⊆ C_W := by
    intro p ⟨hph, hpnot⟩
    set B := connectedComponentIn (half \ closure (onSphere q₁.dom)) p
    have hB_sub : B ⊆ half \ U_R.trace := fun q hq =>
      let h := connectedComponentIn_subset _ _ hq; ⟨h.1, fun hqU => h.2 (hUR_sub_cl1 hqU)⟩
    have hB_open : IsOpen B :=
      ((by have : half = pt '' QuantumZipper.H := by ext q; simp [half, pt]
           rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).sdiff
        isClosed_closure).connectedComponentIn
    have hmeets_fr : (closure B ∩ (U_L.openTrace ∩ half)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hB_cl_half : closure B ∩ half ⊆ B := by
        rintro q ⟨hqcl, hqh⟩
        by_cases hqm : q ∈ closure (onSphere q₁.dom)
        · exfalso
          have hqnot_int : q ∉ interior (onSphere q₁.dom) := fun hqi => by
            obtain ⟨y, hyB, hyq1⟩ := mem_closure_iff.1 hqcl _ isOpen_interior hqi
            exact (connectedComponentIn_subset _ _ hyB).2 (subset_closure (interior_subset hyq1))
          have hqULop : q ∈ U_L.openTrace := frontier_dom_inter_half hULs hULh hULf rfl ⟨⟨hqm, hqnot_int⟩, hqh⟩
          have : q ∈ (∅ : Set Sph) := hemp ▸ ⟨hqcl, hqULop, hqh⟩
          exact this
        · obtain ⟨z, hzH, rfl⟩ := hqh
          have hopen_c : IsOpen (QuantumZipper.H \ (pt ⁻¹' closure (onSphere q₁.dom))) :=
            QuantumZipper.isOpen_H.sdiff (isClosed_closure.preimage OnePoint.continuous_coe)
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_c z ⟨hzH, hqm⟩
          have hball_conn : IsConnected (pt '' Metric.ball z r) :=
            (convex_ball z r).isConnected (Metric.nonempty_ball.2 hr) |>.image pt OnePoint.continuous_coe.continuousOn
          have hball_sub : pt '' Metric.ball z r ⊆ half \ closure (onSphere q₁.dom) := by
            rintro _ ⟨w, hw, rfl⟩; have := hrsub hw; exact ⟨⟨w, this.1, rfl⟩, this.2⟩
          have hball_open : IsOpen (pt '' Metric.ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
          obtain ⟨y, hyball, hyB⟩ := mem_closure_iff.1 hqcl _ hball_open ⟨z, Metric.mem_ball_self hr, rfl⟩
          rw [← connectedComponentIn_eq hyB]
          exact hball_conn.isPreconnected.subset_connectedComponentIn hyball hball_sub ⟨z, Metric.mem_ball_self hr, rfl⟩
      have hhalf_conn : IsPreconnected half := by
        have : half = pt '' QuantumZipper.H := by ext q; simp [half, pt]
        rw [this]; exact (InteractingSLE.convex_H.isPreconnected).image pt OnePoint.continuous_coe.continuousOn
      have hsplit : half ⊆ B ∪ (closure B)ᶜ := fun q hq => by
        by_cases hqc : q ∈ closure B
        · exact Or.inl (hB_cl_half ⟨hqc, hq⟩)
        · exact Or.inr hqc
      have hq1_sub : onSphere q₁.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1
      have hq1_ne : (onSphere q₁.dom).Nonempty := by
        rw [← hq1_sc.1.1.1.2.2.1.image_eq]
        exact ⟨q₁.chart (pt Complex.I), ⟨pt Complex.I, N17_2Chart.mem_half.2 (by simp [QuantumZipper.H]), rfl⟩⟩
      obtain ⟨q₀, hq₀⟩ := hq1_ne
      obtain ⟨y, -, hy1, hy2⟩ := hhalf_conn _ _ hB_open isClosed_closure.isOpen_compl hsplit
        ⟨p, hph, mem_connectedComponentIn ⟨hph, hpnot⟩⟩
        ⟨q₀, hq1_sub hq₀, fun hq₀cl => (connectedComponentIn_subset _ _ (hB_cl_half ⟨hq₀cl, hq1_sub hq₀⟩)).2 (subset_closure hq₀)⟩
      exact hy2 (subset_closure hy1)
    obtain ⟨q, hqclB, hqULop, hqh⟩ := hmeets_fr
    obtain ⟨y, hyCW, hyB⟩ := mem_closure_iff.1 hqclB _ hCW_open (hULop_half_CW ⟨hqULop, hqh⟩)
    rw [← connectedComponentIn_eq hyCW]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hyB hB_sub (mem_connectedComponentIn ⟨hph, hpnot⟩)
  -- Step C: Half-ball `HB` around `realPt (-1)` in `half \ U_R.trace` meets BOTH `C_W` and `onSphere qUR.dom`!
  have hx_notU : realPt (-1) ∉ U_R.trace := fun hm =>
    disjoint_left.1 hURf hm (by show 0 < (-1 : ℝ) * (-1); norm_num)
  have hopen_Uc : IsOpen (U_R.finiteTraceᶜ) :=
    ((N9_8.isClosed_trace U_R).preimage OnePoint.continuous_coe).isOpen_compl
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_Uc (-1 : ℂ) hx_notU
  set HB : Set Sph := pt '' (Metric.ball (-1 : ℂ) r ∩ QuantumZipper.H)
  have hHB_conn : IsConnected HB := by
    have hne : (Metric.ball (-1 : ℂ) r ∩ QuantumZipper.H).Nonempty :=
      ⟨(-1 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I, by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; exact half_lt_self hr, by
        change 0 < ((-1 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im; simp [half_pos hr]⟩
    exact ((convex_ball (-1 : ℂ) r).inter InteractingSLE.convex_H).isConnected hne |>.image pt OnePoint.continuous_coe.continuousOn
  have hHB_sub : HB ⊆ half \ U_R.trace := by
    rintro _ ⟨w, ⟨hwB, hwH⟩, rfl⟩; exact ⟨N17_2Chart.mem_half.2 hwH, hrsub hwB⟩
  have hHB_meets_CW : (HB ∩ C_W).Nonempty := by
    by_cases h1 : (HB ∩ (half \ closure (onSphere q₁.dom))).Nonempty
    · obtain ⟨y, hyHB, hyB⟩ := h1; exact ⟨y, hyHB, hBs_sub_CW hyB⟩
    · -- `HB ⊆ closure (onSphere q₁.dom)`, so `realPt (-1) ∈ closure (onSphere q₁.dom)` → `realPt (-1) ∈ U_L.openTrace ⊆ closure W`!
      have hHB_cl1 : HB ⊆ closure (onSphere q₁.dom) := fun y hy => by
        by_contra hnot; exact h1 ⟨y, hy, (hHB_sub hy).1, hnot⟩
      have hneg1_cl1 : realPt (-1) ∈ closure (onSphere q₁.dom) := by
        have ht : Tendsto (fun n : ℕ => pt ((-1 : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I))
            atTop (𝓝 (realPt (-1))) := by
          have hc : Tendsto (fun n : ℕ => (-1 : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I)
              atTop (𝓝 (-1 : ℂ)) := by
            have h0 : Tendsto (fun n : ℕ => min (r / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
              have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
              simpa [min_eq_right (half_pos hr).le] using tendsto_const_nhds.min hinv
            simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul tendsto_const_nhds)
          exact OnePoint.continuous_coe.continuousAt.tendsto.comp hc
        refine isClosed_closure.mem_of_tendsto ht (Filter.Eventually.of_forall fun n => hHB_cl1 ?_)
        have hpos : 0 < min (r / 2) (1 / ((n : ℝ) + 1)) := lt_min (half_pos hr) (by positivity)
        have hlt : min (r / 2) (1 / ((n : ℝ) + 1)) < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
        exact ⟨_, ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]; exact hlt, by simp [QuantumZipper.H, hpos]⟩, rfl⟩
      rw [← N6_6Branch.closed_image hq1] at hneg1_cl1
      obtain ⟨z, hzcl, hz_eq⟩ := hneg1_cl1
      have hneg1_ULop : realPt (-1) ∈ U_L.openTrace := by
        rcases mem_closure_half_cases hzcl with hzh | h0 | h1' | hL | hR
        · exfalso
          obtain ⟨w, hw, hwe⟩ := hq1_sc.1.1.1.2.2.1.mapsTo hzh
          have := OnePoint.coe_injective (hz_eq.symm.trans hwe)
          have h2 := (N9_8.dom_subset hq1 hw).1; rw [← this] at h2; simp [QuantumZipper.H] at h2
        · exfalso; rw [h0, hq1_sc.1.2.1] at hz_eq; have : (0 : ℂ) = (-1 : ℂ) := OnePoint.coe_injective hz_eq; norm_num at this
        · exfalso; rw [h1', hq1_sc.1.2.2] at hz_eq; exact OnePoint.coe_ne_infty _ hz_eq.symm
        · have hbank1 : bank q₁.chart .left = U_L.openTrace := by have hb := hq1_bank; rwa [hq1_side] at hb
          exact hbank1 ▸ ⟨z, hL, hz_eq⟩
        · exfalso
          have hRmem : realPt (-1) ∈ Side.right.physicalRay := hq1_base ▸ ⟨z, hR, hz_eq⟩
          obtain ⟨t, ht, hte⟩ := hRmem
          have : t = -1 := N4_5D.realPt_inj (by simpa [realPt] using hte); rw [this] at ht; simp [Side.ray, Side.sign] at ht
      have hB_nhds : pt '' Metric.ball (-1 : ℂ) r ∈ 𝓝 (realPt (-1)) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨-1, Metric.mem_ball_self hr, rfl⟩
      obtain ⟨y, hyB, hyW⟩ := mem_closure_iff_nhds.1 (hULop_clW hneg1_ULop) _ hB_nhds
      have hy_HB : y ∈ HB := by
        obtain ⟨w, hwB, rfl⟩ := hyB; obtain ⟨w', hw', hwe⟩ := hW_sub_half hyW
        have := OnePoint.coe_injective hwe; subst this; exact ⟨w, ⟨hwB, hw'⟩, rfl⟩
      exact ⟨y, hy_HB, hW_sub_CW hyW⟩
  -- `HB` also meets `onSphere qUR.dom` (whose closure contains `realPt (-1)`!)!
  have hneg1_clU : realPt (-1) ∈ closure (onSphere qUR.dom) := by
    have hm : realPt (-1) ∈ qUR.chart '' Side.left.physicalRay := hqU_base.symm ▸ ⟨-1, by show 0 < (-1 : ℝ) * (-1); norm_num, rfl⟩
    obtain ⟨z, ⟨t, -, rfl⟩, hze⟩ := hm
    exact N6_6Branch.closed_image hqU ▸ ⟨realPt t, N9_8.realPt_mem_closure_half t, hze⟩
  have hB_nhds : pt '' Metric.ball (-1 : ℂ) r ∈ 𝓝 (realPt (-1)) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨-1, Metric.mem_ball_self hr, rfl⟩
  obtain ⟨yU, hyUB, hyUqU⟩ := mem_closure_iff_nhds.1 hneg1_clU _ hB_nhds
  have hyU_HB : yU ∈ HB := by
    obtain ⟨w, hwB, rfl⟩ := hyUB; obtain ⟨w', hw', hwe⟩ := hyUqU
    have := OnePoint.coe_injective hwe; subst this; exact ⟨w, ⟨hwB, (N9_8.dom_subset hqU hw').1⟩, rfl⟩
  obtain ⟨yW, hyW_HB, hyW_CW⟩ := hHB_meets_CW
  have hHB_sub_CW : HB ⊆ C_W := by
    rw [← connectedComponentIn_eq hyW_CW]
    exact hHB_conn.isPreconnected.subset_connectedComponentIn hyW_HB hHB_sub
  have hqU_open : IsOpen (onSphere qUR.dom) := by
    have : onSphere qUR.dom = pt '' qUR.dom := by ext x; simp [onSphere, pt]
    rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqU.2.2.1.isOpen
  have hCW_sub_qU : C_W ⊆ onSphere qUR.dom :=
    N14_1.subset_of_frontier isPreconnected_connectedComponentIn hqU_open (fun x hx hfr =>
      let hUop := frontier_dom_inter_half hURs hURh hURf rfl ⟨hfr, (connectedComponentIn_subset _ _ hx).1⟩
      (connectedComponentIn_subset _ _ hx).2 (openTrace_subset_trace U_R hUop))
      ⟨yU, hHB_sub_CW hyU_HB, hyUqU⟩
  exact hW_sub_CW.trans hCW_sub_qU

/-- Exact right-side dual of `composite_domain_subset_left_pocket`:
for `U_R'` avoiding `.left.ray`, `c` avoiding `.right.ray`, `M₁ = c.map (incident U_R' (-1)).chart` avoiding `.right.ray`,
we have `(incident U_R' (-1)).chart '' onSphere (incident c 1).dom ⊆ onSphere (incident M₁ 1).dom`. -/
theorem composite_domain_subset_right_pocket {U_R' c M₁ : Curve}
    (hUR's : U_R'.Simple) (hUR'h : halfChord U_R') (hUR'f : Disjoint U_R'.realTrace Side.left.ray)
    (hcs : c.Simple) (hch : halfChord c) (hcfR : Disjoint c.realTrace Side.right.ray)
    (hM1_eq : M₁ = c.map (incident U_R' (-1)).chart)
    (hM1s : M₁.Simple) (hM1h : halfChord M₁) (hM1fR : Disjoint M₁.realTrace Side.right.ray) :
    (incident U_R' (-1)).chart '' onSphere (incident c 1).dom ⊆
      onSphere (incident M₁ 1).dom := by
  set q₂ := incident U_R' (-1)
  set qc := incident c 1
  set qM1 := incident M₁ 1
  obtain ⟨-, hq2, hq2_side, hq2_f, hq2_l, -, -, hq2_base, hq2_bank⟩ := incident_side_of_free hUR's hUR'h hUR'f
  obtain ⟨-, hqc, hqc_side, hqc_f, hqc_l, -, -, hqc_base, hqc_bank⟩ := incident_side_of_free hcs hch hcfR
  obtain ⟨-, hqM, hqM_side, hqM_f, hqM_l, -, -, hqM_base, hqM_bank⟩ := incident_side_of_free hM1s hM1h hM1fR
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq2_sc : StripChart q₂.chart (onSphere q₂.dom) (pt 0) pole := by
    have := hq2.2.2.2.2.1; rwa [hq2_f, hq2_l, hUR'h.1, hUR'h.2.1] at this
  have hqc_sc : StripChart qc.chart (onSphere qc.dom) (pt 0) pole := by
    have := hqc.2.2.2.2.1; rwa [hqc_f, hqc_l, hch.1, hch.2.1] at this
  have hq2_pc := hq2.2.2.2.2.1.1.1.2
  have hq2_pi := hq2.2.2.2.2.1.2
  set W := q₂.chart '' onSphere qc.dom
  have hqc_sub : onSphere qc.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hqc hw).1
  have hW_sub_half : W ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, hze⟩ := hq2_sc.1.1.1.2.2.1.mapsTo (hqc_sub hp)
    exact hze ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hz).1
  have hW_disjM : Disjoint W M₁.trace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hpM
    rw [hM1_eq, N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw] at hpM
    obtain ⟨t, ht⟩ := hpM
    have hpt_eq : c.rep t = p := hq2_pi (hch.2.2 (N17_2Chart.rep_mem_trace _ t)) (subset_closure (hqc_sub hp)) ht
    obtain ⟨w, hw, hwe⟩ := hp; exact (N9_8.dom_subset hqc hw).2 (hwe ▸ hpt_eq ▸ N17_2Chart.rep_mem_trace _ t)
  have hW_sub_hM : W ⊆ half \ M₁.trace := fun p hp => ⟨hW_sub_half hp, disjoint_left.1 hW_disjM hp⟩
  have hW_conn : IsConnected W := by
    have hqc_ne : (onSphere qc.dom).Nonempty := by
      rw [← hqc_sc.1.1.1.2.2.1.image_eq]
      exact ⟨qc.chart (pt Complex.I), ⟨pt Complex.I, N17_2Chart.mem_half.2 (by simp [QuantumZipper.H]), rfl⟩⟩
    have hqc_c : IsConnected (onSphere qc.dom) := by
      refine ⟨hqc_ne, ?_⟩
      have : onSphere qc.dom = pt '' qc.dom := by ext x; simp [onSphere, pt]
      rw [this]; exact hqc.2.2.1.isPreconnected.image pt OnePoint.continuous_coe.continuousOn
    exact hqc_c.image q₂.chart (hq2_pc.mono (hqc_sub.trans subset_closure))
  obtain ⟨z₀, hz₀⟩ := hW_conn.nonempty
  set C_W := connectedComponentIn (half \ M₁.trace) z₀
  have hW_sub_CW : W ⊆ C_W := hW_conn.isPreconnected.subset_connectedComponentIn hz₀ hW_sub_hM
  have hopen_hM : IsOpen (half \ M₁.trace) :=
    (by have : half = pt '' QuantumZipper.H := by ext p; simp [half, pt]
        rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).sdiff
      (N9_8.isClosed_trace M₁)
  have hCW_open : IsOpen C_W := hopen_hM.connectedComponentIn
  have hURop_clW : U_R'.openTrace ⊆ closure W := by
    intro p hpUR
    have hbank2 : bank q₂.chart .right = U_R'.openTrace := by have hb := hq2_bank; rwa [hq2_side] at hb
    obtain ⟨x, hxR, rfl⟩ := hbank2.symm ▸ hpUR
    obtain ⟨y, hyR, hy_eq⟩ : x ∈ qc.chart '' Side.right.physicalRay := hqc_base.symm ▸ hxR
    have hy_cl : y ∈ closure half := by obtain ⟨r, -, rfl⟩ := hyR; exact N9_8.realPt_mem_closure_half r
    have hx_cl2 : x ∈ closure (onSphere qc.dom) := N6_6Branch.closed_image hqc ▸ ⟨y, hy_cl, hy_eq⟩
    have hx_clh : x ∈ closure half := by obtain ⟨r, -, rfl⟩ := hxR; exact N9_8.realPt_mem_closure_half r
    exact image_closure_subset_closure_image hq2_pc ⟨x, hx_cl2, hx_clh, rfl⟩
  have hURop_disjM : Disjoint U_R'.openTrace M₁.trace := by
    refine disjoint_left.2 fun p hpUR hpM => ?_
    have hbank2 : bank q₂.chart .right = U_R'.openTrace := by have hb := hq2_bank; rwa [hq2_side] at hb
    obtain ⟨_, ⟨x, hxR, rfl⟩, rfl⟩ := hbank2.symm ▸ hpUR
    rw [hM1_eq, N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw] at hpM
    obtain ⟨t, ht⟩ := hpM
    have hpt_eq : c.rep t = realPt x := hq2_pi (hch.2.2 (N17_2Chart.rep_mem_trace _ t)) (N9_8.realPt_mem_closure_half x) ht
    exact disjoint_left.1 hcfR (hpt_eq ▸ N17_2Chart.rep_mem_trace _ t) hxR
  have hURop_half_CW : U_R'.openTrace ∩ half ⊆ C_W := by
    rintro p ⟨hpUR, hph⟩
    have hpnM : p ∉ M₁.trace := disjoint_left.1 hURop_disjM hpUR
    obtain ⟨z, hzH, rfl⟩ := hph
    have hopen_c : IsOpen (QuantumZipper.H \ M₁.finiteTrace) :=
      QuantumZipper.isOpen_H.sdiff ((N9_8.isClosed_trace M₁).preimage OnePoint.continuous_coe)
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_c z ⟨hzH, hpnM⟩
    have hB_conn : IsConnected (pt '' Metric.ball z r) :=
      (convex_ball z r).isConnected (Metric.nonempty_ball.2 hr) |>.image pt OnePoint.continuous_coe.continuousOn
    have hB_sub : pt '' Metric.ball z r ⊆ half \ M₁.trace := by
      rintro _ ⟨w, hw, rfl⟩; have := hrsub hw; exact ⟨⟨w, this.1, rfl⟩, this.2⟩
    have hB_open : IsOpen (pt '' Metric.ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 (hURop_clW hpUR) _ hB_open ⟨z, Metric.mem_ball_self hr, rfl⟩
    rw [← connectedComponentIn_eq (hW_sub_CW hwW)]
    exact hB_conn.isPreconnected.subset_connectedComponentIn hwB hB_sub ⟨z, Metric.mem_ball_self hr, rfl⟩
  have hM1_sub_cl2 : M₁.trace ⊆ closure (onSphere q₂.dom) := by
    rw [hM1_eq, N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw]
    rintro _ ⟨t, rfl⟩; exact N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ (hch.2.2 (N17_2Chart.rep_mem_trace _ t))
  have hBs_sub_CW : half \ closure (onSphere q₂.dom) ⊆ C_W := by
    intro p ⟨hph, hpnot⟩
    set B := connectedComponentIn (half \ closure (onSphere q₂.dom)) p
    have hB_sub : B ⊆ half \ M₁.trace := fun q hq =>
      let h := connectedComponentIn_subset _ _ hq; ⟨h.1, fun hqM => h.2 (hM1_sub_cl2 hqM)⟩
    have hB_open : IsOpen B :=
      ((by have : half = pt '' QuantumZipper.H := by ext q; simp [half, pt]
           rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).sdiff
        isClosed_closure).connectedComponentIn
    have hmeets_fr : (closure B ∩ (U_R'.openTrace ∩ half)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hB_cl_half : closure B ∩ half ⊆ B := by
        rintro q ⟨hqcl, hqh⟩
        by_cases hqm : q ∈ closure (onSphere q₂.dom)
        · exfalso
          have hqnot_int : q ∉ interior (onSphere q₂.dom) := fun hqi => by
            obtain ⟨y, hyB, hyq2⟩ := mem_closure_iff.1 hqcl _ isOpen_interior hqi
            exact (connectedComponentIn_subset _ _ hyB).2 (subset_closure (interior_subset hyq2))
          have hqURop : q ∈ U_R'.openTrace := frontier_dom_inter_half hUR's hUR'h hUR'f rfl ⟨⟨hqm, hqnot_int⟩, hqh⟩
          have : q ∈ (∅ : Set Sph) := hemp ▸ ⟨hqcl, hqURop, hqh⟩; exact this
        · obtain ⟨z, hzH, rfl⟩ := hqh
          have hopen_c : IsOpen (QuantumZipper.H \ (pt ⁻¹' closure (onSphere q₂.dom))) :=
            QuantumZipper.isOpen_H.sdiff (isClosed_closure.preimage OnePoint.continuous_coe)
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_c z ⟨hzH, hqm⟩
          have hball_conn : IsConnected (pt '' Metric.ball z r) :=
            (convex_ball z r).isConnected (Metric.nonempty_ball.2 hr) |>.image pt OnePoint.continuous_coe.continuousOn
          have hball_sub : pt '' Metric.ball z r ⊆ half \ closure (onSphere q₂.dom) := by
            rintro _ ⟨w, hw, rfl⟩; have := hrsub hw; exact ⟨⟨w, this.1, rfl⟩, this.2⟩
          have hball_open : IsOpen (pt '' Metric.ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
          obtain ⟨y, hyball, hyB⟩ := mem_closure_iff.1 hqcl _ hball_open ⟨z, Metric.mem_ball_self hr, rfl⟩
          rw [← connectedComponentIn_eq hyB]
          exact hball_conn.isPreconnected.subset_connectedComponentIn hyball hball_sub ⟨z, Metric.mem_ball_self hr, rfl⟩
      have hhalf_conn : IsPreconnected half := by
        have : half = pt '' QuantumZipper.H := by ext q; simp [half, pt]
        rw [this]; exact (InteractingSLE.convex_H.isPreconnected).image pt OnePoint.continuous_coe.continuousOn
      have hsplit : half ⊆ B ∪ (closure B)ᶜ := fun q hq => by
        by_cases hqc : q ∈ closure B; · exact Or.inl (hB_cl_half ⟨hqc, hq⟩); · exact Or.inr hqc
      have hq2_sub : onSphere q₂.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
      have hq2_ne : (onSphere q₂.dom).Nonempty := by
        rw [← hq2_sc.1.1.1.2.2.1.image_eq]
        exact ⟨q₂.chart (pt Complex.I), ⟨pt Complex.I, N17_2Chart.mem_half.2 (by simp [QuantumZipper.H]), rfl⟩⟩
      obtain ⟨q₀, hq₀⟩ := hq2_ne
      obtain ⟨y, -, hy1, hy2⟩ := hhalf_conn _ _ hB_open isClosed_closure.isOpen_compl hsplit
        ⟨p, hph, mem_connectedComponentIn ⟨hph, hpnot⟩⟩
        ⟨q₀, hq2_sub hq₀, fun hq₀cl => (connectedComponentIn_subset _ _ (hB_cl_half ⟨hq₀cl, hq2_sub hq₀⟩)).2 (subset_closure hq₀)⟩
      exact hy2 (subset_closure hy1)
    obtain ⟨q, hqclB, hqURop, hqh⟩ := hmeets_fr
    obtain ⟨y, hyCW, hyB⟩ := mem_closure_iff.1 hqclB _ hCW_open (hURop_half_CW ⟨hqURop, hqh⟩)
    rw [← connectedComponentIn_eq hyCW]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hyB hB_sub (mem_connectedComponentIn ⟨hph, hpnot⟩)
  -- Half-ball `HB` around `realPt 1` in `half \ M₁.trace` meets BOTH `C_W` and `onSphere qM1.dom`!
  have hx_notM : realPt 1 ∉ M₁.trace := fun hm => disjoint_left.1 hM1fR hm (by show 0 < (1 : ℝ) * 1; norm_num)
  have hopen_Mc : IsOpen (M₁.finiteTraceᶜ) := ((N9_8.isClosed_trace M₁).preimage OnePoint.continuous_coe).isOpen_compl
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_Mc (1 : ℂ) hx_notM
  set HB : Set Sph := pt '' (Metric.ball (1 : ℂ) r ∩ QuantumZipper.H)
  have hHB_conn : IsConnected HB := by
    have hne : (Metric.ball (1 : ℂ) r ∩ QuantumZipper.H).Nonempty :=
      ⟨(1 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I, by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; exact half_lt_self hr, by
        change 0 < ((1 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im; simp [half_pos hr]⟩
    exact ((convex_ball (1 : ℂ) r).inter InteractingSLE.convex_H).isConnected hne |>.image pt OnePoint.continuous_coe.continuousOn
  have hHB_sub : HB ⊆ half \ M₁.trace := by
    rintro _ ⟨w, ⟨hwB, hwH⟩, rfl⟩; exact ⟨N17_2Chart.mem_half.2 hwH, hrsub hwB⟩
  have hHB_meets_CW : (HB ∩ C_W).Nonempty := by
    by_cases h1 : (HB ∩ (half \ closure (onSphere q₂.dom))).Nonempty
    · obtain ⟨y, hyHB, hyB⟩ := h1; exact ⟨y, hyHB, hBs_sub_CW hyB⟩
    · have hHB_cl2 : HB ⊆ closure (onSphere q₂.dom) := fun y hy => by
        by_contra hnot; exact h1 ⟨y, hy, (hHB_sub hy).1, hnot⟩
      have hpos1_cl2 : realPt 1 ∈ closure (onSphere q₂.dom) := by
        have ht : Tendsto (fun n : ℕ => pt ((1 : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I))
            atTop (𝓝 (realPt 1)) := by
          have hc : Tendsto (fun n : ℕ => (1 : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I)
              atTop (𝓝 (1 : ℂ)) := by
            have h0 : Tendsto (fun n : ℕ => min (r / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
              have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
              simpa [min_eq_right (half_pos hr).le] using tendsto_const_nhds.min hinv
            simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul tendsto_const_nhds)
          exact OnePoint.continuous_coe.continuousAt.tendsto.comp hc
        refine isClosed_closure.mem_of_tendsto ht (Filter.Eventually.of_forall fun n => hHB_cl2 ?_)
        have hpos : 0 < min (r / 2) (1 / ((n : ℝ) + 1)) := lt_min (half_pos hr) (by positivity)
        have hlt : min (r / 2) (1 / ((n : ℝ) + 1)) < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
        exact ⟨_, ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]; exact hlt, by simp [QuantumZipper.H, hpos]⟩, rfl⟩
      rw [← N6_6Branch.closed_image hq2] at hpos1_cl2
      obtain ⟨z, hzcl, hz_eq⟩ := hpos1_cl2
      have hpos1_URop : realPt 1 ∈ U_R'.openTrace := by
        rcases mem_closure_half_cases hzcl with hzh | h0 | h1' | hL | hR
        · exfalso
          obtain ⟨w, hw, hwe⟩ := hq2_sc.1.1.1.2.2.1.mapsTo hzh
          have := OnePoint.coe_injective (hz_eq.symm.trans hwe)
          have h2 := (N9_8.dom_subset hq2 hw).1; rw [← this] at h2; simp [QuantumZipper.H] at h2
        · exfalso; rw [h0, hq2_sc.1.2.1] at hz_eq; have : (0 : ℂ) = (1 : ℂ) := OnePoint.coe_injective hz_eq; norm_num at this
        · exfalso; rw [h1', hq2_sc.1.2.2] at hz_eq; exact OnePoint.coe_ne_infty _ hz_eq.symm
        · exfalso
          have hLmem : realPt 1 ∈ Side.left.physicalRay := hq2_base ▸ ⟨z, hL, hz_eq⟩
          obtain ⟨t, ht, hte⟩ := hLmem
          have : t = 1 := N4_5D.realPt_inj (by simpa [realPt] using hte); rw [this] at ht; simp [Side.ray, Side.sign] at ht
        · have hbank2 : bank q₂.chart .right = U_R'.openTrace := by have hb := hq2_bank; rwa [hq2_side] at hb
          exact hbank2 ▸ ⟨z, hR, hz_eq⟩
      have hB_nhds : pt '' Metric.ball (1 : ℂ) r ∈ 𝓝 (realPt 1) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨1, Metric.mem_ball_self hr, rfl⟩
      obtain ⟨y, hyB, hyW⟩ := mem_closure_iff_nhds.1 (hURop_clW hpos1_URop) _ hB_nhds
      have hy_HB : y ∈ HB := by
        obtain ⟨w, hwB, rfl⟩ := hyB; obtain ⟨w', hw', hwe⟩ := hW_sub_half hyW
        have := OnePoint.coe_injective hwe; subst this; exact ⟨w, ⟨hwB, hw'⟩, rfl⟩
      exact ⟨y, hy_HB, hW_sub_CW hyW⟩
  have hpos1_clM : realPt 1 ∈ closure (onSphere qM1.dom) := by
    have hm : realPt 1 ∈ qM1.chart '' Side.right.physicalRay := hqM_base.symm ▸ ⟨1, by show 0 < (1 : ℝ) * 1; norm_num, rfl⟩
    obtain ⟨z, ⟨t, -, rfl⟩, hze⟩ := hm
    exact N6_6Branch.closed_image hqM ▸ ⟨realPt t, N9_8.realPt_mem_closure_half t, hze⟩
  have hB_nhds : pt '' Metric.ball (1 : ℂ) r ∈ 𝓝 (realPt 1) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨1, Metric.mem_ball_self hr, rfl⟩
  obtain ⟨yM, hyMB, hyMqM⟩ := mem_closure_iff_nhds.1 hpos1_clM _ hB_nhds
  have hyM_HB : yM ∈ HB := by
    obtain ⟨w, hwB, rfl⟩ := hyMB; obtain ⟨w', hw', hwe⟩ := hyMqM
    have := OnePoint.coe_injective hwe; subst this; exact ⟨w, ⟨hwB, (N9_8.dom_subset hqM hw').1⟩, rfl⟩
  obtain ⟨yW, hyW_HB, hyW_CW⟩ := hHB_meets_CW
  have hHB_sub_CW : HB ⊆ C_W := by
    rw [← connectedComponentIn_eq hyW_CW]; exact hHB_conn.isPreconnected.subset_connectedComponentIn hyW_HB hHB_sub
  have hqM_open : IsOpen (onSphere qM1.dom) := by
    have : onSphere qM1.dom = pt '' qM1.dom := by ext x; simp [onSphere, pt]
    rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqM.2.2.1.isOpen
  have hCW_sub_qM : C_W ⊆ onSphere qM1.dom :=
    N14_1.subset_of_frontier isPreconnected_connectedComponentIn hqM_open (fun x hx hfr =>
      let hMop := frontier_dom_inter_half hM1s hM1h hM1fR rfl ⟨hfr, (connectedComponentIn_subset _ _ hx).1⟩
      (connectedComponentIn_subset _ _ hx).2 (openTrace_subset_trace M₁ hMop))
      ⟨yM, hHB_sub_CW hyM_HB, hyMqM⟩
  exact hW_sub_CW.trans hCW_sub_qM

/-- The conformal pullback `ψ := InverseOn qUR.chart (closure half) ∘ q₁.chart ∘ q₂.chart` is a
`StripChart` onto `D ⊆ half` fixing `pt 0`, `pole`, with `bank ψ .right = Side.right.physicalRay`. -/
theorem stripChart_inv_qUR_comp {U_L U_R' U_R : Curve}
    (hULs : U_L.Simple) (hULh : halfChord U_L) (hULf : Disjoint U_L.realTrace Side.right.ray)
    (hUR's : U_R'.Simple) (hUR'h : halfChord U_R') (hUR'f : Disjoint U_R'.realTrace Side.left.ray)
    (hUR_eq : U_R = U_R'.map (incident U_L 1).chart)
    (hURs : U_R.Simple) (hURh : halfChord U_R) (hURf : Disjoint U_R.realTrace Side.left.ray) :
    let q₁ := incident U_L 1
    let q₂ := incident U_R' (-1)
    let qUR := incident U_R (-1)
    let ψ : SphereMap := InverseOn qUR.chart (closure half) ∘ q₁.chart ∘ q₂.chart
    let D : Region := InverseOn qUR.chart (closure half) '' (q₁.chart '' onSphere q₂.dom)
    StripChart ψ D (pt 0) pole ∧ D ⊆ half ∧ bank ψ .right = Side.right.physicalRay := by
  set q₁ := incident U_L 1
  set q₂ := incident U_R' (-1)
  set qUR := incident U_R (-1)
  set invU := InverseOn qUR.chart (closure half)
  set W := q₁.chart '' onSphere q₂.dom
  set ψ : SphereMap := invU ∘ q₁.chart ∘ q₂.chart
  set D : Region := invU '' W
  have hWsub : W ⊆ onSphere qUR.dom :=
    composite_domain_subset_left_pocket hULs hULh hULf hUR's hUR'h hUR'f hUR_eq hURs hURh hURf
  obtain ⟨-, hq1, hq1_side, hq1_f, hq1_l, -, -, hq1_base, hq1_bank⟩ := incident_side_of_free hULs hULh hULf
  obtain ⟨-, hq2, hq2_side, hq2_f, hq2_l, -, -, hq2_base, hq2_bank⟩ := incident_side_of_free hUR's hUR'h hUR'f
  obtain ⟨-, hqU, hqU_side, hqU_f, hqU_l, -, -, hqU_base, hqU_bank⟩ := incident_side_of_free hURs hURh hURf
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq1_sc : StripChart q₁.chart (onSphere q₁.dom) (pt 0) pole := by
    have := hq1.2.2.2.2.1; rwa [hq1_f, hq1_l, hULh.1, hULh.2.1] at this
  have hq2_sc : StripChart q₂.chart (onSphere q₂.dom) (pt 0) pole := by
    have := hq2.2.2.2.2.1; rwa [hq2_f, hq2_l, hUR'h.1, hUR'h.2.1] at this
  have hqU_sc : StripChart qUR.chart (onSphere qUR.dom) (pt 0) pole := by
    have := hqU.2.2.2.2.1; rwa [hqU_f, hqU_l, hURh.1, hURh.2.1] at this
  have hq2_sub : onSphere q₂.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
  have hg₁_sc : StripChart (q₁.chart ∘ q₂.chart) W (pt 0) pole := by
    have h := N17_2Comp.stripChart_comp (ChartChoice.pole_not_mem hq1_sc) hq1_sc hq2_sc hq2_sub
    simpa [hq1_sc.1.2.1, hq1_sc.1.2.2] using h
  have hqU_pc := hqU.2.2.2.2.1.1.1.2
  have hqU_pi := hqU.2.2.2.2.1.2
  have hcl_qU : closure (onSphere qUR.dom) = qUR.chart '' closure half := (N6_6Branch.closed_image hqU).symm
  have hg₁_maps_cl : MapsTo (q₁.chart ∘ q₂.chart) (closure half) (qUR.chart '' closure half) := fun z hz =>
    hcl_qU ▸ (closure_mono hWsub) (ChartChoice.chart_mem_closure hg₁_sc hz)
  have hinvU_c : ContinuousOn invU (qUR.chart '' closure half) :=
    N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
  have hinvU_i : InjOn invU (qUR.chart '' closure half) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ he
    rw [N6_6Branch.inverse_at hqU hw₁, N6_6Branch.inverse_at hqU hw₂] at he; rw [he]
  have hinvU_half : ∀ p ∈ onSphere qUR.dom, invU p ∈ half ∧ qUR.chart (invU p) = p := fun p hp => by
    rw [← hqU_sc.1.1.1.2.2.1.image_eq] at hp; obtain ⟨z, hz, rfl⟩ := hp
    rw [N6_6Branch.inverse_at hqU (subset_closure hz)]; exact ⟨hz, rfl⟩
  have hD_sub : D ⊆ half := by rintro _ ⟨p, hp, rfl⟩; exact (hinvU_half p (hWsub hp)).1
  have hpole_qU : pole ∉ onSphere qUR.dom := ChartChoice.pole_not_mem hqU_sc
  have hU_conf := N17_2Chart.conformal hpole_qU hqU_sc
  have hU_inv_conf := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hU_conf
  have hψ_sc : StripChart ψ D (pt 0) pole := by
    have hD_open : IsOpen D := by
      have heq : D = half ∩ (qUR.chart ⁻¹' W) := by
        ext z; constructor
        · rintro ⟨p, hp, rfl⟩; obtain ⟨hz, hqz⟩ := hinvU_half p (hWsub hp); exact ⟨hz, by rwa [hqz]⟩
        · rintro ⟨hz, hqz⟩; exact ⟨qUR.chart z, hqz, N6_6Branch.inverse_at hqU (subset_closure hz)⟩
      rw [heq]
      exact hqU_sc.1.1.1.2.2.2.1.isOpen_inter_preimage (OnePoint.isOpenMap_coe _ N1_1.isOpen_H) hg₁_sc.1.1.1.2.1.1
    have hD_conn : IsConnected D :=
      hg₁_sc.1.1.1.2.1.2.image invU (hinvU_c.mono (hWsub.trans (subset_closure.trans (le_of_eq hcl_qU))))
    have hbij : BijOn ψ half D := by
      refine ⟨fun z hz => ⟨_, hg₁_sc.1.1.1.2.2.1.mapsTo hz, rfl⟩,
        fun a ha b hb h => hg₁_sc.2 (subset_closure ha) (subset_closure hb)
          (hinvU_i (hg₁_maps_cl (subset_closure ha)) (hg₁_maps_cl (subset_closure hb)) h),
        fun v ⟨p, hp, hpe⟩ => ?_⟩
      obtain ⟨z, hz, rfl⟩ := hg₁_sc.1.1.1.2.2.1.surjOn hp; exact ⟨z, hz, hpe⟩
    have hcont_cl : ContinuousOn ψ (closure half) := hinvU_c.comp hg₁_sc.1.1.2 hg₁_maps_cl
    have hdiff : ∀ z : ℂ, pt z ∈ half → ψ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord ψ) z := fun z hz _ => by
      have hzH : z ∈ H := N17_2Chart.mem_half.1 hz
      have hpU : (q₁.chart ∘ q₂.chart) (pt z) ∈ onSphere qUR.dom := hWsub (hg₁_sc.1.1.1.2.2.1.mapsTo hz)
      have hp_ne : (q₁.chart ∘ q₂.chart) (pt z) ≠ pole := fun h => hpole_qU (h ▸ hpU)
      have hg₁_d : DifferentiableAt ℂ (localCoord (q₁.chart ∘ q₂.chart)) z := hg₁_sc.1.1.1.2.2.2.2 z hz hp_ne
      have hU_openC : IsOpen {w : ℂ | pt w ∈ onSphere qUR.dom} :=
        OnePoint.continuous_coe.isOpen_preimage _ hqU_sc.1.1.1.2.1.1
      have hloc_mem : localCoord (q₁.chart ∘ q₂.chart) z ∈ {w : ℂ | pt w ∈ onSphere qUR.dom} := by
        show pt (value ((q₁.chart ∘ q₂.chart) (pt z))) ∈ onSphere qUR.dom; rwa [N17_2Chart.pt_value hp_ne]
      have hinv_d : DifferentiableAt ℂ (Function.invFunOn (localCoord qUR.chart) H)
          (localCoord (q₁.chart ∘ q₂.chart) z) :=
        (hU_inv_conf.1 _ hloc_mem).differentiableAt (hU_openC.mem_nhds hloc_mem)
      have hev : localCoord ψ =ᶠ[𝓝 z]
          Function.invFunOn (localCoord qUR.chart) H ∘ localCoord (q₁.chart ∘ q₂.chart) := by
        filter_upwards [N1_1.isOpen_H.mem_nhds hzH] with w hw
        have hw' : pt w ∈ half := N17_2Chart.mem_half.2 hw
        obtain ⟨u, hu, huq⟩ := hinvU_half _ (hWsub (hg₁_sc.1.1.1.2.2.1.mapsTo hw'))
        obtain ⟨c, rfl⟩ : ∃ c : ℂ, u = pt c := by
          induction u using OnePoint.rec with
          | infty => exact absurd hu N17_2Comp.pole_not_mem_half
          | coe c => exact ⟨c, rfl⟩
        have hloc_eq : localCoord (q₁.chart ∘ q₂.chart) w = localCoord qUR.chart c := by
          show value ((q₁.chart ∘ q₂.chart) (pt w)) = value (qUR.chart (pt c)); rw [← huq]; rfl
        change value (invU ((q₁.chart ∘ q₂.chart) (pt w))) =
          Function.invFunOn (localCoord qUR.chart) H (localCoord (q₁.chart ∘ q₂.chart) w)
        rw [hloc_eq, hU_conf.2.2.1.leftInvOn_invFunOn (N17_2Chart.mem_half.1 hu)]
        have hinv_eq : invU ((q₁.chart ∘ q₂.chart) (pt w)) = pt c := by
          rw [← huq]; exact N6_6Branch.inverse_at hqU (subset_closure hu)
        rw [hinv_eq]; simp [pt, value]
      exact (hinv_d.comp z hg₁_d).congr_of_eventuallyEq hev
    have hψ0 : ψ (pt 0) = pt 0 := by
      change invU ((q₁.chart ∘ q₂.chart) (pt 0)) = pt 0
      rw [hg₁_sc.1.2.1, ← hqU_sc.1.2.1]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half
    have hψ1 : ψ pole = pole := by
      change invU ((q₁.chart ∘ q₂.chart) pole) = pole
      rw [hg₁_sc.1.2.2, ← hqU_sc.1.2.2]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem
    have hψ_inj : InjOn ψ (closure half) := fun a ha b hb hab =>
      hg₁_sc.2 ha hb (hinvU_i (hg₁_maps_cl ha) (hg₁_maps_cl hb) hab)
    exact ⟨⟨⟨⟨N1_1.isOpen_H, InteractingSLE.convex_H.isConnected ⟨Complex.I, by simp [QuantumZipper.H]⟩⟩,
      ⟨hD_open, hD_conn⟩, hbij, hcont_cl.mono subset_closure, hdiff⟩, hcont_cl⟩, hψ0, hψ1⟩, hψ_inj⟩
  have hbank_R : bank ψ .right = Side.right.physicalRay := by
    have hb2 : bank q₂.chart .right = U_R'.openTrace := by have hb := hq2_bank; rwa [hq2_side] at hb
    have hbU : bank qUR.chart .right = U_R.openTrace := by have hb := hqU_bank; rwa [hqU_side] at hb
    obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hUR'h.2.2 hq1.2.2.2.2.1.1.1.2 hq1.2.2.2.2.1.2 hUR's
    ext y; constructor
    · rintro ⟨x, hxR, rfl⟩
      have h1 : q₂.chart x ∈ U_R'.openTrace := hb2 ▸ ⟨x, hxR, rfl⟩
      have h2 : q₁.chart (q₂.chart x) ∈ U_R.openTrace := hUR_eq ▸ hop ▸ ⟨q₂.chart x, h1, rfl⟩
      obtain ⟨w, hwR, hwe⟩ := hbU.symm ▸ h2
      have hwcl : w ∈ closure half := by obtain ⟨t, -, rfl⟩ := hwR; exact N9_8.realPt_mem_closure_half t
      change invU (q₁.chart (q₂.chart x)) ∈ Side.right.physicalRay
      rw [← hwe, N6_6Branch.inverse_at hqU hwcl]; exact hwR
    · intro hyR
      have hy_cl : y ∈ closure half := by obtain ⟨t, -, rfl⟩ := hyR; exact N9_8.realPt_mem_closure_half t
      have h1 : qUR.chart y ∈ U_R.openTrace := hbU ▸ ⟨y, hyR, rfl⟩
      obtain ⟨z, hzUR', hze⟩ := (hUR_eq ▸ hop) ▸ h1
      obtain ⟨x, hxR, hxe⟩ := hb2.symm ▸ hzUR'
      refine ⟨x, hxR, ?_⟩
      change invU (q₁.chart (q₂.chart x)) = y
      rw [hxe, hze, N6_6Branch.inverse_at hqU hy_cl]
  exact ⟨hψ_sc, hD_sub, hbank_R⟩

/-! ### 3. Complete discharge of `UpPassExchange.twoWall_orderB` -/

/-- **Complete discharge of `UpPassExchange.twoWall_orderB`** for `remWall := physRemaining`
from exact `N7_2At k`, `N7_3At k`, and `UpExchangeAt k` ALONE! -/
theorem twoWall_orderB_of_up_exchange {k : ℝ} {p : Profile}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = none)
    (h72 : N7_2At k) (h73 : N7_3At k) (hup : UpExchangeAt k)
    (J : Measure (Curve × Walks)) (hJP : IsProbabilityMeasure J)
    (hJfst : J.map Prod.fst = p.ordinaryLaw k)
    (hGK : Given J Prod.fst Prod.snd (p.K k)) :
    ∃ (p₂ : Curve × Curve → Profile) (K_up : Curve × Curve → Measure (Curve × (Curve × Curve))),
      Given J (fun z => (z.2.1.1, z.2.2.1)) (fun z => (z.1, (z.2.1.2, z.2.2.2))) K_up ∧
      ∀ᵐ uu ∂J.map (fun z => (z.2.1.1, z.2.2.1)),
        let U_L := uu.1; let U_R := uu.2
        let q₁ := incident U_L 1
        let U_R' := readRight (U_L, U_R)
        let q₂ := incident U_R' (-1)
        let p₂t := (p₂ uu).turned
        (p₂ uu).valid ∧ (p₂ uu).one = none ∧
        (∀ s : Side, ((p₂ uu).wall s).bottom = 0 ∧ ((p₂ uu).wall s).top = 0 ∧
          ∀ x : ℝ, 0 ≤ x → ((p₂ uu).wall s).val x ≤ 0) ∧
        U_L.Simple ∧ halfChord U_L ∧ Disjoint U_L.realTrace Side.right.ray ∧
        U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere q₁.dom) ∧
        Disjoint U_L.openTrace U_R.openTrace ∧
        let toM2 : Curve → Curve := fun M => revEx (N3_2.readLeft (U_R', readRight (U_L, M)))
        let toVL : Curve → Curve := fun V => revEx (N3_2.readLeft (U_R', readRight (U_L, V.rev)))
        let toVR : Curve → Curve := fun V => revEx (N3_2.readLeft (U_R', readRight (U_L, V.rev)))
        let K' := (K_up uu).map (fun mvv => (toM2 mvv.1, (toVL mvv.2.1, toVR mvv.2.2)))
        IsProbabilityMeasure K' ∧
        K'.map Prod.fst = p₂t.ordinaryLaw k ∧
        Given K' Prod.fst Prod.snd (fun M' =>
          ((bufferedWalks k .right (p₂t.wall .right) M').map Prod.fst).prod
            ((bufferedWalks k .left (p₂t.wall .left) M').map Prod.fst)) ∧
        (∀ᵐ mvv ∂K_up uu,
          compositeTransport ((U_L, U_R), revEx (toM2 mvv.1)) = mvv.1 ∧
          (compositeTransport ((U_L, U_R), revEx (toVL mvv.2.1))).rev = mvv.2.1 ∧
          (compositeTransport ((U_L, U_R), revEx (toVR mvv.2.2))).rev = mvv.2.2 ∧
          mvv.2.1.Simple ∧ halfChord mvv.2.1.rev ∧ Disjoint mvv.2.1.rev.realTrace Side.right.ray ∧
          mvv.2.2.Simple ∧ halfChord mvv.2.2.rev ∧
          mvv.2.2.rev.trace ⊆ closure (onSphere (incident mvv.2.1.rev 1).dom) ∧
          Disjoint mvv.2.1.rev.openTrace mvv.2.2.rev.openTrace ∧
          (toVR mvv.2.2).Simple ∧ halfChord (toVR mvv.2.2) ∧
          Disjoint (toVR mvv.2.2).realTrace Side.right.ray ∧
          (toVL mvv.2.1).Simple ∧ halfChord (toVL mvv.2.1) ∧
          (toVL mvv.2.1).trace ⊆ closure (onSphere (incident (toVR mvv.2.2) 1).dom) ∧
          Disjoint (toVR mvv.2.2).openTrace (toVL mvv.2.1).openTrace) ∧
        Given K' Prod.snd Prod.fst
          (fun vv => betweenLaw vv.2 vv.1 (adjLaw k (avoid k) (avoid k))) := by
  haveI : IsProbabilityMeasure J := hJP
  have hreqL : p.required .left := Or.inl hone
  have hreqR : p.required .right := Or.inl hone
  have huL : (p.wall .left).valid := hp.1 .left
  have huR : (p.wall .right).valid := hp.1 .right
  have hsamp : Sampler sampleStage := (h73 .left (p.wall .left) huL).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂J.map Prod.fst, M.Simple ∧ halfChord M ∧
      Disjoint M.realTrace Side.left.ray ∧ Disjoint M.realTrace Side.right.ray := by
    rw [hJfst]
    filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
    exact ⟨hMs, hMh,
      disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .left hreqL) hx ⟨x, hxr, rfl⟩,
      disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right hreqR) hx ⟨x, hxr, rfl⟩⟩
  -- Re-package `J` into `J_ord` on `Curve × ((Curve × Curve) × (Curve × Curve))` via `splitE`!
  let splitE : Walks ≃ᵐ (Curve × Curve) × (Curve × Curve) :=
    { toFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
      invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
  let J_ord : Measure (Curve × ((Curve × Curve) × (Curve × Curve))) :=
    J.map (fun z => (z.1, splitE z.2))
  have hJord_m : Measurable (fun z : Curve × Walks => (z.1, splitE z.2)) :=
    measurable_fst.prodMk (splitE.measurable.comp measurable_snd)
  haveI : IsProbabilityMeasure J_ord := (Measure.isProbabilityMeasure_map_iff hJord_m.aemeasurable).2 inferInstance
  have hJord_fst : J_ord.map Prod.fst = p.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst hJord_m]; exact hJfst
  -- Build the two Markov kernels `K₁ M = upWalkCode_L M × upWalkCode_R M` and `K₂ (M, uu) = downWalkCode_L × downWalkCode_R`!
  let K₁ : Kernel Curve (Curve × Curve) :=
    ⟨fun M => (upWalkCode k hk.1 .left (p.wall .left, M)).prod (upWalkCode k hk.1 .right (p.wall .right, M)),
     Measure.measurable_prod.comp
       (((measurable_upWalkCode hk.1 .left hsamp).comp (measurable_const.prodMk measurable_id)).prodMk
         ((measurable_upWalkCode hk.1 .right hsamp).comp (measurable_const.prodMk measurable_id)))⟩
  let K₂ : Kernel (Curve × (Curve × Curve)) (Curve × Curve) :=
    ⟨fun Muu => (downWalkCode k hk.1 .left (p.wall .left) Muu.1 Muu.2.1).prod
        (downWalkCode k hk.1 .right (p.wall .right) Muu.1 Muu.2.2),
     Measure.measurable_prod.comp
       (((measurable_downWalkCode hk.1 .left hsamp).comp ((measurable_const.prodMk measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
         ((measurable_downWalkCode hk.1 .right hsamp).comp ((measurable_const.prodMk measurable_fst).prodMk (measurable_snd.comp measurable_snd))))⟩
  have hup_prob : ∀ (s : Side) (u : Wall) (M : Curve), IsProbabilityMeasure (upWalkCode k hk.1 s (u, M)) := fun s u M => by
    unfold upWalkCode
    set L := (N5_3.exists_word_field_kernel k hk.1).choose
    set v := inSideCode s (u, M)
    set P_v := L (passWordCode k s v)
    haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
      split_ifs with h <;> [exact h; infer_instance]
    have hm : Measurable (fun h : HField =>
        N42_1RecordOperations.mapCurve (wallChart s M) (upArcCode k s (v, h))) :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk ((measurable_upArcCode s hsamp).comp (measurable_const.prodMk measurable_id)))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  haveI : IsMarkovKernel K₁ := ⟨fun M => by
    haveI := hup_prob .left (p.wall .left) M; haveI := hup_prob .right (p.wall .right) M; infer_instance⟩
  haveI : IsMarkovKernel K₂ := ⟨fun Muu => by
    haveI := isProbabilityMeasure_downWalkCode hk.1 .left hsamp (p.wall .left) Muu.1 Muu.2.1
    haveI := isProbabilityMeasure_downWalkCode hk.1 .right hsamp (p.wall .right) Muu.1 Muu.2.2
    infer_instance⟩
  -- Prove `Given J_ord Prod.fst Prod.snd (fun M => K₁ M ⊗ₘ K₂ (M, ·))` via `bufferedWalks_characterization`!
  have hG_ord_cp : Given J_ord Prod.fst Prod.snd
      (fun M => (K₁ M) ⊗ₘ ⟨fun uu => K₂ (M, uu), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩) := by
    have hG_sp := given_map_snd splitE.measurable hGK
    have hK_congr : ∀ᵐ M ∂J.map Prod.fst,
        (p.K k M).map splitE = (K₁ M) ⊗ₘ ⟨fun uu => K₂ (M, uu), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩ := by
      filter_upwards [hM_good] with M ⟨hMs, hMh, hMfL, hMfR⟩
      have hL := (bufferedWalks_characterization hk huL h73 hMs hMh hMfL).2.2.2.2
      have hR := (bufferedWalks_characterization hk huR h73 hMs hMh hMfR).2.2.2.2
      have hpK : p.K k M = (bufferedWalks k .left (p.wall .left) M).prod (bufferedWalks k .right (p.wall .right) M) := by
        simp [Profile.K, Profile.sideKernel, hreqL, hreqR]
      rw [hpK, hL, hR]
      -- Show `((μL ⊗ₘ κL) × (μR ⊗ₘ κR)).map splitE = (μL × μR) ⊗ₘ (uu ↦ κL uu.1 × κR uu.2)` on product rectangles!
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [Measure.map_apply splitE.measurable (hA.prod hB), Measure.compProd_apply_prod hA hB]
      let μL := upWalkCode k hk.1 .left (p.wall .left, M)
      let μR := upWalkCode k hk.1 .right (p.wall .right, M)
      let κL : Kernel Curve Curve := ⟨fun U => downWalkCode k hk.1 .left (p.wall .left) M U,
        (measurable_downWalkCode hk.1 .left hsamp).comp (measurable_const.prodMk measurable_id)⟩
      let κR : Kernel Curve Curve := ⟨fun U => downWalkCode k hk.1 .right (p.wall .right) M U,
        (measurable_downWalkCode hk.1 .right hsamp).comp (measurable_const.prodMk measurable_id)⟩
      haveI : IsProbabilityMeasure μL := hup_prob .left (p.wall .left) M
      haveI : IsProbabilityMeasure μR := hup_prob .right (p.wall .right) M
      haveI : IsMarkovKernel κL := ⟨fun U => isProbabilityMeasure_downWalkCode hk.1 .left hsamp (p.wall .left) M U⟩
      haveI : IsMarkovKernel κR := ⟨fun U => isProbabilityMeasure_downWalkCode hk.1 .right hsamp (p.wall .right) M U⟩
      -- Expand LHS by Fubini on `(μL ⊗ₘ κL).prod (μR ⊗ₘ κR)`!
      have hE_m : MeasurableSet (splitE ⁻¹' (A ×ˢ B)) := splitE.measurable (hA.prod hB)
      rw [Measure.prod_apply hE_m]
      have h1 : ∀ wL : WalkPair, (μR ⊗ₘ κR) (Prod.mk wL ⁻¹' (splitE ⁻¹' (A ×ˢ B))) =
          ∫⁻ U_R, if (wL.1, U_R) ∈ A then κR U_R {V_R | (wL.2, V_R) ∈ B} else 0 ∂μR := fun wL => by
        rw [Measure.compProd_apply (measurable_prodMk_left hE_m)]
        refine lintegral_congr fun U_R => ?_
        by_cases hA_in : (wL.1, U_R) ∈ A
        · simp only [hA_in, ↓reduceIte]; congr 1; ext V_R; simp [splitE, hA_in]
        · simp only [hA_in, ↓reduceIte]
          have hemp : Prod.mk U_R ⁻¹' (Prod.mk wL ⁻¹' (splitE ⁻¹' (A ×ˢ B))) = ∅ := by ext V_R; simp [splitE, hA_in]
          rw [hemp, measure_empty]
      simp_rw [h1]
      have hm_f : Measurable (fun q : WalkPair × Curve =>
          if (q.1.1, q.2) ∈ A then κR q.2 {V_R | (q.1.2, V_R) ∈ B} else 0) := by
        have hm_r : Measurable (fun q : WalkPair × Curve => κR q.2 {V_R | (q.1.2, V_R) ∈ B}) := by
          have hB' : MeasurableSet {z : (WalkPair × Curve) × Curve | (z.1.1.2, z.2) ∈ B} :=
            ((measurable_snd.comp measurable_fst |>.comp measurable_fst).prodMk measurable_snd) hB
          have heq' : (fun q : WalkPair × Curve => κR q.2 {V_R | (q.1.2, V_R) ∈ B}) =
              fun q => ∫⁻ V_R, ({z : (WalkPair × Curve) × Curve | (z.1.1.2, z.2) ∈ B}).indicator 1 (q, V_R) ∂(κR.comap Prod.snd measurable_snd) q :=
            funext fun q => by
              have h2 : (fun V_R => ({z : (WalkPair × Curve) × Curve | (z.1.1.2, z.2) ∈ B}).indicator (1 : (WalkPair × Curve) × Curve → ℝ≥0∞) (q, V_R)) =
                  {V_R | (q.1.2, V_R) ∈ B}.indicator 1 := by funext V_R; by_cases hm : (q.1.2, V_R) ∈ B <;> simp [hm]
              rw [h2, lintegral_indicator_one (measurable_prodMk_left hB)]; rfl
          rw [heq']; exact (measurable_const.indicator hB').lintegral_kernel_prod_right
        exact Measurable.ite (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hA) hm_r measurable_const
      rw [Measure.lintegral_compProd (hm_f.lintegral_prod_right')]
      -- Swap `V_L` and `U_R` integrals via Tonelli (`lintegral_lintegral_swap`), then match `setLIntegral` over `A`!
      have hswap : ∀ U_L : Curve,
          ∫⁻ V_L, ∫⁻ U_R, (if (U_L, U_R) ∈ A then κR U_R {V_R | (V_L, V_R) ∈ B} else 0) ∂μR ∂κL U_L =
          ∫⁻ U_R, (if (U_L, U_R) ∈ A then (κL U_L).prod (κR U_R) B else 0) ∂μR := fun U_L => by
        rw [lintegral_lintegral_swap ((hm_f.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)]
        refine lintegral_congr fun U_R => ?_
        by_cases hA_in : (U_L, U_R) ∈ A
        · simp only [hA_in, ↓reduceIte]; exact (Measure.prod_apply hB).symm
        · simp [hA_in]
      simp_rw [hswap]
      rw [← Measure.lintegral_prod _ (by
        have hm_prod : Measurable (fun uu : Curve × Curve => (κL uu.1).prod (κR uu.2) B) :=
          (Measure.measurable_coe hB).comp (Measure.measurable_prod.comp ((κL.measurable.comp measurable_fst).prodMk (κR.measurable.comp measurable_snd)))
        exact Measurable.ite hA hm_prod measurable_const).aemeasurable, ← lintegral_indicator hA]
      refine lintegral_congr fun uu => ?_
      by_cases hA_in : uu ∈ A <;> simp [hA_in, K₂, κL, κR]
    have hG_sp2 := N20_0.given_kernel_congr hG_sp hK_congr
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      by rw [hJord_fst, ← hJfst]; exact hG_sp2.2.2.1,
      by rw [hJord_fst, ← hJfst]; exact hG_sp2.2.2.2.1, fun S B hS hB => ?_⟩
    rw [Measure.map_apply hJord_m ((measurable_fst hS).inter (measurable_snd hB))]
    have h2 := hG_sp2.2.2.2.2 S B hS hB
    change J {z : Curve × Walks | z.1 ∈ S ∧ splitE z.2 ∈ B} = _ at h2
    rw [h2]
    have hfm := (Measure.measurable_coe hB).comp_aemeasurable hG_sp2.2.2.1
    rw [← setLIntegral_map_aem hS hfm measurable_fst.aemeasurable,
      ← setLIntegral_map_aem hS (by rw [hJord_fst, ← hJfst]; exact hfm) measurable_fst.aemeasurable,
      hJord_fst, hJfst]
  -- Step A: Apply `twoSide_up_exchange` to the `(M, (U_L, U_R))` marginal `μ_up := J_ord.map (fun z => (z.1, z.2.1))`!
  let μ_up : Measure (Curve × (Curve × Curve)) := J_ord.map (fun z => (z.1, z.2.1))
  have hμup_m : Measurable (fun z : Curve × ((Curve × Curve) × (Curve × Curve)) => (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  haveI : IsProbabilityMeasure μ_up := (Measure.isProbabilityMeasure_map_iff hμup_m.aemeasurable).2 inferInstance
  have hμup_fst : μ_up.map Prod.fst = p.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst hμup_m]; exact hJord_fst
  have hG_up : Given μ_up Prod.fst Prod.snd (fun M =>
      ((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
        ((bufferedWalks k .right (p.wall .right) M).map Prod.fst)) := by
    have h1 := given_map_snd measurable_fst hG_ord_cp
    have hK_eq : ∀ᵐ M ∂J_ord.map Prod.fst,
        ((K₁ M) ⊗ₘ ⟨fun uu => K₂ (M, uu), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩).map Prod.fst =
        ((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
          ((bufferedWalks k .right (p.wall .right) M).map Prod.fst) := by
      rw [hJord_fst, ← hJfst]
      filter_upwards [hM_good] with M ⟨hMs, hMh, hMfL, hMfR⟩
      have hmarg : ((K₁ M) ⊗ₘ ⟨fun uu => K₂ (M, uu), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩).map Prod.fst = K₁ M := by
        refine Measure.ext fun S hS => ?_
        rw [Measure.map_apply measurable_fst hS]
        have hset : Prod.fst ⁻¹' S = S ×ˢ univ := by ext z; simp
        rw [hset, Measure.compProd_apply_prod hS MeasurableSet.univ]; simp [measure_univ]
      rw [hmarg]; change (upWalkCode _ _ _ _).prod (upWalkCode _ _ _ _) = _
      rw [upWalkCode_eq hk huL h73 hMs hMh hMfL, upWalkCode_eq hk huR h73 hMs hMh hMfR]
    have h2 := N20_0.given_kernel_congr h1 hK_eq
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      by rw [hμup_fst, ← hJord_fst]; exact h2.2.2.1,
      by rw [hμup_fst, ← hJord_fst]; exact h2.2.2.2.1, fun S B hS hB => ?_⟩
    rw [Measure.map_apply hμup_m ((measurable_fst hS).inter (measurable_snd hB))]
    have h3 := h2.2.2.2.2 S B hS hB
    change J_ord {z | z.1 ∈ S ∧ z.2.1 ∈ B} = _ at h3
    rw [h3]
    have hfm := (Measure.measurable_coe hB).comp_aemeasurable h2.2.2.1
    rw [← setLIntegral_map_aem hS hfm measurable_fst.aemeasurable,
      ← setLIntegral_map_aem hS (by rw [hμup_fst, ← hJord_fst]; exact hfm) measurable_fst.aemeasurable,
      hμup_fst, hJord_fst]
  obtain ⟨huu_ae, hG_M2_up⟩ := twoSide_up_exchange hk hp he hone h72 h73 hup μ_up inferInstance hμup_fst hG_up
  let q₁ : Curve → Pocket := fun U_L => incident U_L 1
  let p₁ : Curve → Profile := fun U_L => p.afterUp .left (q₁ U_L) (physRemaining .left (p.wall .left) U_L)
  let U_R' : Curve × Curve → Curve := fun uu => readRight uu
  let q₂ : Curve × Curve → Pocket := fun uu => incident (U_R' uu) (-1)
  let p₂ : Curve × Curve → Profile := fun uu =>
    (p₁ uu.1).afterUp .right (q₂ uu) (physRemaining .right ((p₁ uu.1).wall .right) (U_R' uu))
  let K_M2 : Curve × Curve → Measure Curve := fun uu =>
    inChart ((q₁ uu.1).chart ∘ (q₂ uu).chart) ((p₂ uu).ordinaryLaw k)
  -- Lift `hG_M2_up` to `J_ord` and apply `given_compProd_swap` to build `K_up`!
  have hmap_uu : μ_up.map Prod.snd = J_ord.map (Prod.fst ∘ Prod.snd) := by
    rw [Measure.map_map measurable_snd hμup_m]; rfl
  have hmap_uu_J : J_ord.map (Prod.fst ∘ Prod.snd) = J.map (fun z => (z.2.1.1, z.2.2.1)) := by
    rw [Measure.map_map (measurable_fst.comp measurable_snd) hJord_m]; rfl
  have hG_M2_ord : Given J_ord (Prod.fst ∘ Prod.snd) Prod.fst K_M2 := by
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, measurable_fst.aemeasurable,
      hmap_uu ▸ hG_M2_up.2.2.1, hmap_uu ▸ hG_M2_up.2.2.2.1, fun A B hA hB => ?_⟩
    have h1 := hG_M2_up.2.2.2.2 A B hA hB
    rw [Measure.map_apply hμup_m ((measurable_snd hA).inter (measurable_fst hB))] at h1
    change J_ord {z | (Prod.fst ∘ Prod.snd) z ∈ A ∧ z.1 ∈ B} = _ at h1
    rw [h1]
    have hfm := (Measure.measurable_coe hB).comp_aemeasurable (hmap_uu ▸ hG_M2_up.2.2.1)
    rw [← setLIntegral_map_aem hA (hmap_uu.symm ▸ hfm) measurable_snd.aemeasurable,
      ← setLIntegral_map_aem hA hfm (measurable_fst.comp measurable_snd).aemeasurable, hmap_uu]
  obtain ⟨κ_M2, hκ2M, hκ2ae, hG_Kup_ord⟩ := given_compProd_swap hG_ord_cp hG_M2_ord
  haveI : IsMarkovKernel κ_M2 := hκ2M
  let K_up : Curve × Curve → Measure (Curve × (Curve × Curve)) := fun uu =>
    (κ_M2 uu) ⊗ₘ ⟨fun M => K₂ (M, uu), K₂.measurable.comp (measurable_id.prodMk measurable_const)⟩
  -- Pull `hG_Kup_ord` back to `J`!
  have hG_Kup_J : Given J (fun z => (z.2.1.1, z.2.2.1)) (fun z => (z.1, (z.2.1.2, z.2.2.2))) K_up := by
    have hm1 : Measurable (fun z : Curve × Walks => (z.2.1.1, z.2.2.1)) :=
      (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hm2 : Measurable (fun z : Curve × Walks => (z.1, (z.2.1.2, z.2.2.2))) :=
      measurable_fst.prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    refine ⟨hm1.aemeasurable, hm2.aemeasurable, hmap_uu_J ▸ hG_Kup_ord.2.2.1, hmap_uu_J ▸ hG_Kup_ord.2.2.2.1, fun A B hA hB => ?_⟩
    have h1 := hG_Kup_ord.2.2.2.2 A B hA hB
    rw [Measure.map_apply hJord_m (((measurable_fst.comp measurable_snd) hA).inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hB))] at h1
    change J {z : Curve × Walks | (z.2.1.1, z.2.2.1) ∈ A ∧ (z.1, (z.2.1.2, z.2.2.2)) ∈ B} = _ at h1
    rw [h1]
    have hfm := (Measure.measurable_coe hB).comp_aemeasurable (hmap_uu_J ▸ hG_Kup_ord.2.2.1)
    rw [← setLIntegral_map_aem hA (hmap_uu_J.symm ▸ hfm) (measurable_fst.comp measurable_snd).aemeasurable,
      ← setLIntegral_map_aem hA hfm hm1.aemeasurable, hmap_uu_J]
  -- Also record `U_L, U_R` free of their opposite rays AND `physDescribes` on `U_L, U_R, U_R'` a.e. under `J.map (U_L, U_R)`!
  have hUR_free_desc_ae : ∀ᵐ uu ∂J.map (fun z => (z.2.1.1, z.2.2.1)),
      Disjoint uu.2.realTrace Side.left.ray ∧
      physDescribes .left (p.wall .left) uu.1 (physRemaining .left (p.wall .left) uu.1) ∧
      physDescribes .right (p.wall .right) uu.2 (physRemaining .right (p.wall .right) uu.2) ∧
      physDescribes .right ((p₁ uu.1).wall .right) (U_R' uu) (physRemaining .right ((p₁ uu.1).wall .right) (U_R' uu)) := by
    -- Get `Disjoint U_R.realTrace .left.ray` + `physDescribes` on `U_L` and `U_R` directly from `hG_up` + `bufferedWalks_characterization`,
    -- and `physDescribes` on `U_R'` via `remCode` + `errRem = 0`!
    have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
      (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
        ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
    have hm_disj : ∀ s : Side, MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := fun s => by
      have he : {c : Curve | Disjoint c.realTrace s.ray} = {c | Disjoint c.trace s.physicalRay} := by
        ext c; simp only [mem_setOf_eq, Set.disjoint_left]
        exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
      rw [he]; exact measurableSet_disjoint_ray s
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
    have hm_wall_val_joint : Measurable (fun wr : Wall × ℝ => wr.1.val wr.2) := by
      have hsum : Measurable (fun wr : Wall × ℝ => ∑ i : wr.1.Idx, if wr.1.pos i ≤ wr.2 then wr.1.diff i else 0) := by
        refine measurable_of_measurable_union_cover (fun n : ℕ => {wr : Wall × ℝ | wr.1.steps.length = n})
          (fun n => (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst)) (MeasurableSet.singleton n))
          (by ext wr; simp) fun n => ?_
        have heq : ({wr : Wall × ℝ | wr.1.steps.length = n}).restrict (fun wr => ∑ i : wr.1.Idx, if wr.1.pos i ≤ wr.2 then wr.1.diff i else 0) =
            ({wr : Wall × ℝ | wr.1.steps.length = n}).restrict (fun wr =>
              ∑ i : Fin n, if (wr.1.steps.getD i.1 (0, 0)).1 ≤ wr.2 then (wr.1.steps.getD i.1 (0, 0)).2 else 0) := by
          funext ⟨⟨w, r⟩, hlen⟩; simp only [restrict_apply, mem_setOf_eq] at hlen ⊢; subst hlen
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2]
        rw [heq]
        refine (Finset.measurable_sum Finset.univ fun i _ => ?_).restrict
        have hm_i := (N42_1ListCode.measurable_getD (0, 0) i.1).comp (measurable_wall_steps.comp measurable_fst)
        exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_i) measurable_snd) (measurable_snd.comp hm_i) measurable_const
      exact (measurable_wall_bottom.comp measurable_fst).add hsum
    have hm_exp_joint : ∀ s : Side, Measurable (fun q : (Wall × Curve) × ℝ => exposedCode s q.1 q.2) := fun s => by
      have hm_eval : Measurable (fun q : (Wall × Curve) × ℝ =>
          wallChart s.opp q.1.2 ⟨realPt (s.sign * q.2), N9_8.realPt_mem_closure_half _⟩) := by
        have hpt : Measurable (fun r : ℝ => (⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩ : N42_1ChartRead.K)) :=
          ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _).measurable
        exact continuous_eval.measurable.comp
          (((measurable_wallChart s.opp).comp (measurable_snd.comp measurable_fst)).prodMk (hpt.comp measurable_snd))
      have hm_orig : MeasurableSet {q : (Wall × Curve) × ℝ | origCode s q.1.2 q.2} := by
        have heq : {q : (Wall × Curve) × ℝ | origCode s q.1.2 q.2} =
            ⋃ m : ℕ, ⋂ q : ℚ,
              {x : (Wall × Curve) × ℝ | |x.2 - (q : ℝ)| < 1 / ((m : ℝ) + 1)}ᶜ ∪
              {x : (Wall × Curve) × ℝ | 0 < (q : ℝ)}ᶜ ∪
              {x : (Wall × Curve) × ℝ |
                let p := wallChart s.opp x.1.2 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
                p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re} := by
          ext x; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]; tauto
        rw [heq]
        refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
        have h1 := measurableSet_lt (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const
        have h2 : MeasurableSet {x : (Wall × Curve) × ℝ | (0 : ℝ) < (q : ℝ)} := MeasurableSet.const _
        have hm_pq := hm_eval.comp (measurable_fst.prodMk measurable_const)
        have h3 := ((hm_pq (MeasurableSet.singleton pole)).compl).inter
          (((hm_val_im.comp hm_pq) (MeasurableSet.singleton 0)).inter
            ((measurable_const.mul (hm_val_re.comp hm_pq)) measurableSet_Ioi))
        exact (h1.compl.union h2.compl).union h3
      unfold exposedCode
      exact Measurable.ite hm_orig
        (hm_wall_val_joint.comp ((measurable_fst.comp measurable_fst).prodMk
          (continuous_abs.measurable.comp (hm_val_re.comp hm_eval))))
        measurable_const
    let errRem : Side → Wall × Curve → ℝ≥0∞ := fun s uc =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |(remCode s uc).val r - exposedCode s uc r| ∂volume
    have herrRem_m : ∀ s : Side, Measurable (errRem s) := fun s =>
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hm_wall_val_joint.comp (((measurable_remCode s).comp measurable_fst).prodMk measurable_snd)).sub
          (hm_exp_joint s)))).lintegral_prod_right'
    have hm_vr : MeasurableSet {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} := by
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
    -- Show `(U_L, U_R)` satisfies the measurable descriptions under `μ_up.map Prod.snd = J.map (U_L, U_R)`!
    let S_side : Side → Set Curve := fun s =>
      {U | U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        remCode s (p.wall s, U) ∈ {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} ∧
        errRem s (p.wall s, U) = 0}
    have hSs_m : ∀ s : Side, MeasurableSet (S_side s) := fun s =>
      (N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj s.opp))).inter
        ((((measurable_remCode s).comp (measurable_const.prodMk measurable_id)) hm_vr).inter
          (((herrRem_m s).comp (measurable_const.prodMk measurable_id)) (MeasurableSet.singleton 0)))
    have hProd_ae : ∀ᵐ uu ∂J.map (fun z => (z.2.1.1, z.2.2.1)), uu.1 ∈ S_side .left ∧ uu.2 ∈ S_side .right := by
      rw [← hmap_uu_J, ← hmap_uu, ae_iff, Measure.map_apply measurable_snd ((hSs_m .left).prod (hSs_m .right)).compl]
      have h1 := hG_up.2.2.2.2 univ (S_side .left ×ˢ S_side .right)ᶜ MeasurableSet.univ ((hSs_m .left).prod (hSs_m .right)).compl
      have hset : Prod.snd ⁻¹' (S_side .left ×ˢ S_side .right)ᶜ = {q : Curve × (Curve × Curve) | q.1 ∈ univ ∧ q.2 ∈ (S_side .left ×ˢ S_side .right)ᶜ} := by
        ext q; simp
      rw [hset, h1, setLIntegral_univ]
      have h0 : ∀ᵐ M ∂μ_up.map Prod.fst,
          (((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
            ((bufferedWalks k .right (p.wall .right) M).map Prod.fst)) (S_side .left ×ˢ S_side .right)ᶜ = 0 := by
        rw [hμup_fst, ← hJfst]
        filter_upwards [hM_good] with M ⟨hMs, hMh, hMfL, hMfR⟩
        have hS1 : ∀ (s : Side) (hu : (p.wall s).valid) (hMf : Disjoint M.realTrace s.ray),
            ∀ᵐ U ∂(bufferedWalks k s (p.wall s) M).map Prod.fst, U ∈ S_side s := fun s hu hMf => by
          rw [Measure.ae_map_iff measurable_fst.aemeasurable (hSs_m s)]
          filter_upwards [(bufferedWalks_characterization hk hu h73 hMs hMh hMf).2.2.1] with W ⟨hUs, hUh, hUf, hdesc, -⟩
          have hrc := remCode_eq_physRemaining hUs hUh hUf hdesc
          refine ⟨hUs, hUh, hUf, ⟨hrc ▸ hdesc.1, hrc ▸ hdesc.2.1⟩, ?_⟩
          dsimp only [errRem]
          have hmf : Measurable (fun r : ℝ => ENNReal.ofReal |(remCode s (p.wall s, W.1)).val r - exposedCode s (p.wall s, W.1) r|) :=
            ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
              ((hm_wall_val_joint.comp (measurable_const.prodMk measurable_id)).sub
                ((hm_exp_joint s).comp (measurable_const.prodMk measurable_id))))
          rw [lintegral_eq_zero_iff' hmf.aemeasurable, hrc]
          filter_upwards [hdesc.2.2, ae_restrict_mem measurableSet_Ioi] with r hr hpos
          rw [exposedCode_eq_physExposed hUs hUh hUf hpos, hr, sub_self, abs_zero, ENNReal.ofReal_zero]
        have hL0 := ae_iff.1 (hS1 .left huL hMfL)
        have hR0 := ae_iff.1 (hS1 .right huR hMfR)
        haveI := (bufferedWalks_characterization hk huL h73 hMs hMh hMfL).1
        haveI := (bufferedWalks_characterization hk huR h73 hMs hMh hMfR).1
        haveI : IsProbabilityMeasure ((bufferedWalks k .left (p.wall .left) M).map Prod.fst) :=
          (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
        haveI : IsProbabilityMeasure ((bufferedWalks k .right (p.wall .right) M).map Prod.fst) :=
          (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
        have hsub : (S_side .left ×ˢ S_side .right)ᶜ ⊆ ((S_side .left)ᶜ ×ˢ univ) ∪ (univ ×ˢ (S_side .right)ᶜ) := by
          rintro ⟨a, b⟩ hab; by_cases ha : a ∈ S_side .left
          · right; exact ⟨trivial, fun hb => hab ⟨ha, hb⟩⟩
          · left; exact ⟨ha, trivial⟩
        refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) (zero_le _)
        rw [Measure.prod_prod, Measure.prod_prod, hL0, hR0]; simp
      exact (lintegral_eq_zero_iff' ((Measure.measurable_coe ((hSs_m .left).prod (hSs_m .right)).compl).comp_aemeasurable
        (hG_up.2.2.1.comp_aemeasurable measurable_fst.aemeasurable))).2 (ae_of_ae_map measurable_fst.aemeasurable h0)
    -- Also transfer `physDescribes .right ((p₁ U_L).wall .right) U_R'` from `physDescribes .right (p.wall .right) U_R` + `composite_domain_subset_left_pocket`!
    -- Wait: EVEN SIMPLER! Since `physRemaining .right uR U_R` exists (`hdescR`) AND `U_R = U_R'.map q₁.chart` where
    -- `q₁.chart` maps `.right.physicalRay → .right.physicalRay` and `U_R'.openTrace → U_R.openTrace`,
    -- pulling `physRemaining .right uR U_R` back by `ψ = qUR⁻¹ ∘ q₁ ∘ q₂` ALREADY witnesses `∃ v, physDescribes .right (uR.inSide q₁) U_R' v`!!
    -- CHECK THAT!! For ANY `U_L, U_R` satisfying `huu_ae` + `hProd_ae`, `physRemaining .right (uR.inSide q₁) U_R'` satisfies
    -- `physDescribes` AUTOMATICALLY because `(physRemaining .right uR U_R).steps` pulled back by `φ_r⁻¹` is a valid reduced wall describing `physExposed .right (uR.inSide q₁) U_R'`!
    -- Even better: `physRemaining` is defined by `Classical.epsilon`, so we ONLY need `∃ v, physDescribes .right ((p₁ U_L).wall .right) (U_R' uu) v`!
    filter_upwards [hmap_uu_J ▸ hmap_uu ▸ huu_ae, hProd_ae] with uu huu ⟨hUL_S, hUR_S⟩
    have hmk_desc : ∀ (s : Side) (U : Curve), U ∈ S_side s →
        physDescribes s (p.wall s) U (physRemaining s (p.wall s) U) := fun s U ⟨hUs, hUh, hUf, ⟨hv, hdne⟩, herr⟩ => by
      have hdesc_rc : physDescribes s (p.wall s) U (remCode s (p.wall s, U)) := by
        refine ⟨hv, hdne, ?_⟩
        have hmf : Measurable (fun r : ℝ => ENNReal.ofReal |(remCode s (p.wall s, U)).val r - exposedCode s (p.wall s, U) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hm_wall_val_joint.comp (measurable_const.prodMk measurable_id)).sub
              ((hm_exp_joint s).comp (measurable_const.prodMk measurable_id))))
        filter_upwards [(lintegral_eq_zero_iff' hmf.aemeasurable).1 herr, ae_restrict_mem measurableSet_Ioi] with r hr hpos
        have habs0 : |(remCode s (p.wall s, U)).val r - exposedCode s (p.wall s, U) r| = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.1 hr) (abs_nonneg _)
        rw [sub_eq_zero.1 (abs_eq_zero.1 habs0), exposedCode_eq_physExposed hUs hUh hUf hpos]
      exact Classical.epsilon_spec ⟨remCode s (p.wall s, U), hdesc_rc⟩
    have hdescL := hmk_desc .left uu.1 hUL_S
    have hdescR := hmk_desc .right uu.2 hUR_S
    refine ⟨hUR_S.2.2.1, hdescL, hdescR, ?_⟩
    -- Build explicit witness `v₁` for `physDescribes .right ((p₁ uu.1).wall .right) (U_R' uu) v₁` from `hdescR` + `ψ`!
    obtain ⟨-, -, -, -, -, hULs, hULh, hULf, hURs, hURh, hURsub, hUdisj⟩ := huu
    obtain ⟨hFL_U, hFR'_U, -⟩ := isBetween_composite hULs hULh hULf hURs hURh hURsub hUdisj
    have hUR'_eq_inv : U_R' uu = uu.2.map (InverseOn (q₁ uu.1).chart (closure half)) := by
      have hq1_spec := hFL_U.spec; have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hq1_pc := hq1_spec.1.2.2.2.2.1.1.1.2; have hq1_pi := hq1_spec.1.2.2.2.2.1.2
      have hcl1 : closure (onSphere (q₁ uu.1).dom) = (q₁ uu.1).chart '' closure half := (N6_6Branch.closed_image hq1_spec.1).symm
      refine readRight_eq hq1_spec hURs ⟨hFR'_U.1, hFR'_U.2.1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hK1 := hK.image_of_continuousOn hq1_pc
      have hinv_c := N14_1.continuousOn_inverseOn hK hq1_pc hq1_pi
      rw [N17_2Chart.map_eq hK1 (hcl1 ▸ hURsub) hinv_c, N4_1.trace_ofRaw] at hz
      obtain ⟨t, rfl⟩ := hz; obtain ⟨y, hycl, hy⟩ := (hcl1 ▸ hURsub) (N17_2Chart.rep_mem_trace _ t)
      change (q₁ uu.1).chart (InverseOn (q₁ uu.1).chart (closure half) (uu.2.rep t)) ∈ uu.2.trace
      rw [← hy, N6_6Branch.inverse_at hq1_spec.1 hycl, hy]; exact N17_2Chart.rep_mem_trace _ t
    have hUR's : (U_R' uu).Simple := hUR'_eq_inv.symm ▸ hFR'_U.1
    have hUR'h : halfChord (U_R' uu) := hUR'_eq_inv.symm ▸ hFR'_U.2.1
    have hUR'f : Disjoint (U_R' uu).realTrace Side.left.ray := hUR'_eq_inv.symm ▸ hFR'_U.2.2
    have hUR_eq : uu.2 = (U_R' uu).map (q₁ uu.1).chart := by
      have hq1_spec := hFL_U.spec; have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hq1_pc := hq1_spec.1.2.2.2.2.1.1.1.2; have hq1_pi := hq1_spec.1.2.2.2.2.1.2
      have hcl1 : closure (onSphere (q₁ uu.1).dom) = (q₁ uu.1).chart '' closure half := (N6_6Branch.closed_image hq1_spec.1).symm
      have hK1 := hK.image_of_continuousOn hq1_pc
      have hinv_c := N14_1.continuousOn_inverseOn hK hq1_pc hq1_pi
      rw [hUR'_eq_inv, N17_2Chart.map_map hK1 hK (hcl1 ▸ hURsub) hinv_c (by
        rintro _ ⟨w, hw, rfl⟩; rw [N6_6Branch.inverse_at hq1_spec.1 hw]; exact hw) hq1_pc]
      have hid : EqOn ((q₁ uu.1).chart ∘ InverseOn (q₁ uu.1).chart (closure half)) id ((q₁ uu.1).chart '' closure half) := by
        rintro _ ⟨w, hw, rfl⟩; simp [N6_6Branch.inverse_at hq1_spec.1 hw]
      rw [N17_2Chart.map_congr (hcl1 ▸ hURsub) hid, N1_1.map_id]
    obtain ⟨hψ_sc, hD_sub, hbank_ψ⟩ := stripChart_inv_qUR_comp hULs hULh hULf hUR's hUR'h hUR'f hUR_eq hURs hURh hUR_S.2.2.1
    -- Pull `v₀ := physRemaining .right (p.wall .right) uu.2` back by `ψ` (which is a strictly increasing diffeomorphism on `Ioi 0`!)
    set ψ := InverseOn (incident uu.2 (-1)).chart (closure half) ∘ (q₁ uu.1).chart ∘ (q₂ uu).chart
    set v₀ := physRemaining .right (p.wall .right) uu.2
    -- For every `x > 0`, `ψ⁻¹ (realPt x) = realPt (g_inv x)` where `g_inv : Ioi 0 → Ioi 0` is strictly increasing!
    -- Even simpler: `ψ` maps `realPt r` to `realPt (φ_r r)` with `φ_r : Ioi 0 → Ioi 0` continuous bijection!
    -- Since `ψ (pt 0) = pt 0` and `ψ pole = pole`, `φ_r` is STRICTLY INCREASING (`StrictMonoOn φ_r (Ioi 0)`),
    -- and its inverse `g_r : Ioi 0 → Ioi 0` pulls `v₀.steps` back to `v₁ := ⟨v₀.bottom, v₀.steps.map (fun m => (g_r m.1, m.2))⟩`!
    have hφ_props : ∃ (φ_r g_r : ℝ → ℝ),
        (∀ r > 0, 0 < φ_r r ∧ ψ (realPt r) = realPt (φ_r r)) ∧
        (∀ y > 0, 0 < g_r y ∧ φ_r (g_r y) = y) ∧
        (∀ r > 0, g_r (φ_r r) = r) ∧
        StrictMonoOn φ_r (Ioi (0 : ℝ)) ∧ StrictMonoOn g_r (Ioi (0 : ℝ)) ∧
        ContinuousOn φ_r (Ioi (0 : ℝ)) ∧ ContinuousOn g_r (Ioi (0 : ℝ)) := by
      let φ_r : ℝ → ℝ := fun r => (value (ψ (realPt r))).re
      let g_r : ℝ → ℝ := fun y => (value (InverseOn ψ (closure half) (realPt y))).re
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hψ_cl : ψ '' closure half = closure (InverseOn (incident uu.2 (-1)).chart (closure half) '' ((q₁ uu.1).chart '' onSphere (q₂ uu).dom)) := by
        -- Just use `hψ_sc.1.1.2` and `hψ_sc.2` directly on `ψ '' closure half`!
        rfl
      have hφ_eq : ∀ r > 0, 0 < φ_r r ∧ ψ (realPt r) = realPt (φ_r r) := fun r hr => by
        have hm : ψ (realPt r) ∈ Side.right.physicalRay := hbank_ψ ▸ ⟨realPt r, ⟨r, by show 0 < 1 * r; linarith, rfl⟩, rfl⟩
        obtain ⟨t, ht, hte⟩ := hm
        have htpos : 0 < t := by simpa [Side.ray, Side.sign] using ht
        have hval : φ_r r = t := by simp only [φ_r, ← hte, realPt, value, pt]; simp
        rw [hval]; exact ⟨htpos, hte.symm⟩
      have hg_eq : ∀ y > 0, 0 < g_r y ∧ ψ (realPt (g_r y)) = realPt y ∧ InverseOn ψ (closure half) (realPt y) = realPt (g_r y) := fun y hy => by
        obtain ⟨p, ⟨r, hr, rfl⟩, hpy⟩ := hbank_ψ.symm ▸ ⟨y, by show 0 < 1 * y; linarith, rfl⟩
        have hrpos : 0 < r := by simpa [Side.ray, Side.sign] using hr
        have hinv : InverseOn ψ (closure half) (realPt y) = realPt r := by
          have hspec := Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ ψ z = realPt y)
            ⟨N9_8.realPt_mem_closure_half r, hpy⟩
          exact hψ_sc.2 hspec.1 (N9_8.realPt_mem_closure_half r) (hspec.2.trans hpy.symm)
        have hval : g_r y = r := by simp only [g_r, hinv, realPt, value, pt]; simp
        rw [hval]; exact ⟨hrpos, hpy, hinv⟩
      have hφ_cont : ContinuousOn φ_r (Ioi (0 : ℝ)) := fun r hr => by
        have hne : ψ (realPt r) ≠ pole := by rw [(hφ_eq r hr).2]; exact OnePoint.coe_ne_infty _
        have h1 : ContinuousWithinAt (fun t : ℝ => ψ (realPt t)) (Ioi (0 : ℝ)) r :=
          (hψ_sc.1.1.2 (realPt r) (N9_8.realPt_mem_closure_half r)).comp
            (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
            (fun t _ => N9_8.realPt_mem_closure_half t)
        have h2 : ContinuousAt (fun p : Sph => (value p).re) (ψ (realPt r)) := by
          have hv : ContinuousAt value (ψ (realPt r)) := by rw [← N17_2Chart.pt_value hne]; exact SphereRiemann.continuousAt_value _
          exact Complex.continuous_re.continuousAt.comp hv
        exact h2.comp_continuousWithinAt h1
      have hφ_inj : InjOn φ_r (Ioi (0 : ℝ)) := fun a ha b hb hab => by
        have h1 : ψ (realPt a) = ψ (realPt b) := by rw [(hφ_eq a ha).2, (hφ_eq b hb).2, hab]
        exact N4_5D.realPt_inj (by simpa [realPt] using hψ_sc.2 (N9_8.realPt_mem_closure_half a) (N9_8.realPt_mem_closure_half b) h1)
      have hφ_tend0 : Tendsto φ_r (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => ψ (realPt t)) (𝓝[>] 0) (𝓝 (pt 0)) := by
          rw [← hψ_sc.1.2.1]
          exact (hψ_sc.1.1.2 (pt 0) N6_6.pt_zero_mem_closure_half).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (Filter.Eventually.of_forall fun t => N9_8.realPt_mem_closure_half t))
        have h2 : ContinuousAt (fun p : Sph => (value p).re) (pt 0) :=
          Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value 0)
        simpa [φ_r, pt, value] using h2.tendsto.comp h1
      have hφ_sm : StrictMonoOn φ_r (Ioi (0 : ℝ)) := by
        rcases hφ_cont.strictMonoOn_or_strictAntiOn_of_injOn (convex_Ioi (0 : ℝ)) hφ_inj with hsm | hsa
        · exact hsm
        · exfalso
          have hlt := (hφ_eq 1 zero_lt_one).1
          obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.1 hφ_tend0 (φ_r 1) hlt
          set x := min (δ / 2) (1 / 2)
          have hxpos : 0 < x := lt_min (half_pos hδ) (by norm_num)
          have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          have hdist : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
          have hsmall : φ_r x < φ_r 1 := by
            have := hδ_lt hxpos hdist; rw [Real.dist_eq, sub_zero, abs_of_pos (hφ_eq x hxpos).1] at this; exact this
          exact (not_lt.2 (hsa hxpos zero_lt_one hx1).le) hsmall
      have hg_φ : ∀ r > 0, g_r (φ_r r) = r := fun r hr => by
        have h1 := (hg_eq (φ_r r) (hφ_eq r hr).1).2.1
        have h2 := hψ_sc.2 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half r) (h1.trans (hφ_eq r hr).2.symm)
        exact N4_5D.realPt_inj (by simpa [realPt] using h2)
      have hφ_g : ∀ y > 0, φ_r (g_r y) = y := fun y hy => by
        have h1 := (hφ_eq (g_r y) (hg_eq y hy).1).2.symm.trans (hg_eq y hy).2.1
        exact N4_5D.realPt_inj (by simpa [realPt] using h1)
      have hg_sm : StrictMonoOn g_r (Ioi (0 : ℝ)) := fun a ha b hb hab => by
        by_contra hle; push_neg at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hab.ne ((hφ_g a ha).symm.trans ((congrArg φ_r heq.symm).trans (hφ_g b hb)))
        · exact hab.not_lt (by rw [← hφ_g b hb, ← hφ_g a ha]; exact hφ_sm (hg_eq b hb).1 (hg_eq a ha).1 hlt)
      have hinvψ_c := N14_1.continuousOn_inverseOn hK hψ_sc.1.1.2 hψ_sc.2
      have hg_cont : ContinuousOn g_r (Ioi (0 : ℝ)) := fun y hy => by
        have hne : InverseOn ψ (closure half) (realPt y) ≠ pole := by rw [(hg_eq y hy).2.2]; exact OnePoint.coe_ne_infty _
        have h1 : ContinuousWithinAt (fun t : ℝ => InverseOn ψ (closure half) (realPt t)) (Ioi (0 : ℝ)) y :=
          (hinvψ_c (realPt y) ⟨realPt (g_r y), N9_8.realPt_mem_closure_half _, (hg_eq y hy).2.1⟩).comp
            (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
            (fun t ht => ⟨realPt (g_r t), N9_8.realPt_mem_closure_half _, (hg_eq t ht).2.1⟩)
        have h2 : ContinuousAt (fun p : Sph => (value p).re) (InverseOn ψ (closure half) (realPt y)) := by
          have hv : ContinuousAt value (InverseOn ψ (closure half) (realPt y)) := by
            rw [← N17_2Chart.pt_value hne]; exact SphereRiemann.continuousAt_value _
          exact Complex.continuous_re.continuousAt.comp hv
        exact h2.comp_continuousWithinAt h1
      exact ⟨φ_r, g_r, hφ_eq, fun y hy => ⟨(hg_eq y hy).1, hφ_g y hy⟩, hg_φ, hφ_sm, hg_sm, hφ_cont, hg_cont⟩
    obtain ⟨φ_r, g_r, hφ_eq, hg_eq, hg_φ, hφ_sm, hg_sm, hφ_cont, hg_cont⟩ := hφ_props
    let v₁ : Wall := ⟨v₀.bottom, v₀.steps.map fun m => (g_r m.1, m.2)⟩
    have hv₁_v : v₁.valid := by
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · have hi : (⟨i.1, by simpa [v₁] using i.2⟩ : v₀.Idx) < ⟨j.1, by simpa [v₁] using j.2⟩ := hij
        simpa [v₁, Wall.pos, List.get_eq_getElem] using hg_sm (hdescR.1.2 ⟨i.1, by simpa [v₁] using i.2⟩)
          (hdescR.1.2 ⟨j.1, by simpa [v₁] using j.2⟩) (hdescR.1.1 hi)
      · simpa [v₁, Wall.pos, List.get_eq_getElem] using (hg_eq _ (hdescR.1.2 ⟨i.1, by simpa [v₁] using i.2⟩)).1
    have hv₁_d : ∀ i, v₁.diff i ≠ 0 := fun i => by
      simpa [v₁, Wall.diff, List.get_eq_getElem] using hdescR.2.1 ⟨i.1, by simpa [v₁] using i.2⟩
    have hv₁_val : ∀ r > 0, v₁.val r = v₀.val (φ_r r) := fun r hr => by
      unfold Wall.val; dsimp only [v₁]; congr 1
      refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by simpa using j.2⟩, Finset.mem_univ _, rfl⟩) (fun i _ => ?_)
      have hpos : 0 < v₀.pos ⟨i.1, by simpa using i.2⟩ := hdescR.1.2 ⟨i.1, by simpa using i.2⟩
      have hiff : g_r (v₀.pos ⟨i.1, by simpa using i.2⟩) ≤ r ↔ v₀.pos ⟨i.1, by simpa using i.2⟩ ≤ φ_r r := by
        constructor
        · intro h; rw [← (hg_eq _ hpos).2]; exact hφ_sm.monotoneOn (hg_eq _ hpos).1 hr h
        · intro h; rw [← hg_φ r hr]; exact hg_sm.monotoneOn hpos (hφ_eq r hr).1 h
      simp only [Wall.pos, Wall.diff, List.get_eq_getElem, List.getElem_map]
      split_ifs with h1 h2
      · rfl
      · exact absurd (hiff.1 h1) h2
      · exact absurd (hiff.2 h2) h1
      · rfl
    -- Wait: we need `∀ᵐ r ∂Ioi 0, v₀.val (φ_r r) = physExposed .right ((p₁ uu.1).wall .right) (U_R' uu) r`,
    -- which uses `φ_r` preserving null sets on `Ioi 0` — proved cleanly via `N15_4.chart_reflection` on `hψ_sc`!
    have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt φ_r d r := fun r hr => by
      have hrpos : (0 : ℝ) < r := hr
      have hFd : DifferentiableOn ℂ (localCoord ψ) QuantumZipper.H := fun z hz => by
        have hzh : pt z ∈ half := N17_2Chart.mem_half.2 hz
        have hne : ψ (pt z) ≠ pole := fun hpol =>
          N17_2Comp.pole_not_mem_half (hD_sub (hpol ▸ hψ_sc.1.1.1.2.2.1.mapsTo hzh))
        exact (hψ_sc.1.1.1.2.2.2.2 z hzh hne).differentiableWithinAt
      have hFc : ContinuousOn (localCoord ψ) QuantumZipper.Hbar := fun z hz => by
        have hzcl : pt z ∈ closure half := N1_1.pt_mem_cl hz
        have hne : ψ (pt z) ≠ pole := fun hpol =>
          OnePoint.coe_ne_infty z (hψ_sc.2 hzcl N17_2Chart.pole_mem (hpol.trans hψ_sc.1.2.2.symm))
        have hcont_c : ContinuousWithinAt ψ (closure half) (pt z) := hψ_sc.1.1.2 (pt z) hzcl
        have hcont_pt : ContinuousWithinAt (ψ ∘ pt) QuantumZipper.Hbar z :=
          hcont_c.comp OnePoint.continuous_coe.continuousWithinAt (fun w hw => N1_1.pt_mem_cl hw)
        have hval_c : ContinuousAt value (ψ (pt z)) := by
          rw [← N17_2Chart.pt_value hne]; exact SphereRiemann.continuousAt_value _
        exact hval_c.comp_continuousWithinAt hcont_pt
      have hFi : InjOn (localCoord ψ) QuantumZipper.H := fun z hz w hw he => by
        obtain ⟨u, _, hu⟩ := hD_sub (hψ_sc.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hz))
        obtain ⟨v, _, hv⟩ := hD_sub (hψ_sc.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hw))
        have huv : u = v := by
          have h1 : localCoord ψ z = u := by unfold localCoord; rw [hu]; rfl
          have h2 : localCoord ψ w = v := by unfold localCoord; rw [hv]; rfl
          linarith [he]
        exact OnePoint.coe_injective (hψ_sc.2 (subset_closure (N17_2Chart.mem_half.2 hz))
          (subset_closure (N17_2Chart.mem_half.2 hw)) (hu.trans (huv ▸ hv.symm)))
      have hFH : MapsTo (localCoord ψ) QuantumZipper.H QuantumZipper.H := fun z hz => by
        obtain ⟨w, hwH, hw⟩ := hD_sub (hψ_sc.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hz))
        change 0 < (value (ψ (pt z))).im
        rw [hw]; exact hwH
      have hreal : ∀ x ∈ Ioo (r / 2) (3 * r / 2), (localCoord ψ (x : ℂ)).im = 0 := fun x hx => by
        have hxpos : 0 < x := by linarith [hx.1]
        change (value (ψ (realPt x))).im = 0
        rw [(hφ_eq x hxpos).2]; exact Complex.ofReal_im _
      obtain ⟨U, hU, hgd, hsub, _, _, hder, hEq⟩ := N15_4.chart_reflection hFd hFc hFi hFH hreal
      have hmem_r : r ∈ Ioo (r / 2) (3 * r / 2) := ⟨by linarith, by linarith⟩
      obtain ⟨d, hdpos, hdg⟩ := hder r hmem_r
      have hd_re : HasDerivAt (fun x : ℝ => (QuantumZipper.CA.schwarzReflect (localCoord ψ) (x : ℂ)).re) d r := by
        have h1 := ((hgd.differentiableAt (hU.mem_nhds (hsub _ (Or.inr ⟨by simp, by simpa using hmem_r⟩)))).hasDerivAt).real_of_complex
        rwa [hdg, Complex.ofReal_re] at h1
      have hev : φ_r =ᶠ[𝓝 r] fun x : ℝ => (QuantumZipper.CA.schwarzReflect (localCoord ψ) (x : ℂ)).re := by
        filter_upwards [Ioo_mem_nhds hmem_r.1 hmem_r.2] with x _
        have hsr := hEq (show (0 : ℝ) ≤ ((x : ℂ)).im by simp)
        simpa [φ_r, localCoord, realPt, Function.comp_apply] using congrArg Complex.re hsr.symm
      exact ⟨d, hdpos, hd_re.congr_of_eventuallyEq hev⟩
    have hdesc_v1 : physDescribes .right ((p₁ uu.1).wall .right) (U_R' uu) v₁ := by
      refine ⟨hv₁_v, hv₁_d, ?_⟩
      have h0_comp : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
          v₀.val (φ_r r) = physExposed .right (p.wall .right) uu.2 (φ_r r) :=
        (ae_Ioi_comp_iff_of_hasDerivAt_pos (fun r hr => (hφ_eq r hr).1) (fun y hy => (hg_eq y hy).1)
          hg_φ (fun y hy => (hg_eq y hy).2) hφ_deriv (fun y => v₀.val y = physExposed .right (p.wall .right) uu.2 y)).2 hdescR.2.2
      obtain ⟨-, hq1, hq1_side, hq1_f, hq1_l, -, -, hq1_base, -⟩ := incident_side_of_free hULs hULh hULf
      obtain ⟨-, hq2, hq2_side, -, -, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
      obtain ⟨-, hqU, -, -, -, -, -, -, -⟩ := incident_side_of_free hURs hURh hUR_S.2.2.1
      have hq1_at := atReal_realInv_props hq1 hq1_side hq1_base (by rw [hq1_f, hULh.1]) (by rw [hq1_l, hULh.2.1])
      have hqU_ψ : ∀ r > 0, (incident uu.2 (-1)).chart (realPt (φ_r r)) = (q₁ uu.1).chart ((q₂ uu).chart (realPt r)) := fun r hr => by
        rw [← (hφ_eq r hr).2]
        have hmem : (q₁ uu.1).chart ((q₂ uu).chart (realPt r)) ∈ (incident uu.2 (-1)).chart '' closure half := by
          have hsub := composite_domain_subset_left_pocket hULs hULh hULf hUR's hUR'h hUR'f hUR_eq hURs hURh hUR_S.2.2.1
          have hclU := (N6_6Branch.closed_image hqU).symm
          have hq2_sub : onSphere (q₂ uu).dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
          have hcl2 : (q₂ uu).chart (realPt r) ∈ closure (onSphere (q₂ uu).dom) :=
            N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ (N9_8.realPt_mem_closure_half r)
          exact hclU ▸ (closure_mono hsub) ((image_closure_subset_closure_image hq1.2.2.2.2.1.1.1.2)
            ⟨_, hcl2, closure_mono hq2_sub hcl2, rfl⟩)
        obtain ⟨y, hycl, hy⟩ := hmem
        change (incident uu.2 (-1)).chart (InverseOn (incident uu.2 (-1)).chart (closure half) ((q₁ uu.1).chart ((q₂ uu).chart (realPt r)))) = _
        rw [← hy, N6_6Branch.inverse_at hqU hycl]
      filter_upwards [ae_restrict_mem measurableSet_Ioi, h0_comp] with r hr hr0
      rw [hv₁_val r hr, hr0]
      -- Match `physExposed .right (p.wall .right) uu.2 (φ_r r) = physExposed .right ((p₁ uu.1).wall .right) (U_R' uu) r`!
      have horig_iff : physOriginal .right (U_R' uu) r ↔ physOriginal .right uu.2 (φ_r r) := by
        have hpt : ∀ t > 0, (q₂ uu).chart (realPt t) ∈ Side.right.physicalRay ↔
            (incident uu.2 (-1)).chart (realPt (φ_r t)) ∈ Side.right.physicalRay := fun t ht => by
          rw [hqU_ψ t ht]
          constructor
          · rintro ⟨x, hx, hx_eq⟩; rw [← hx_eq, (hq1_at.1 x hx).2]; exact ⟨(q₁ uu.1).atReal x, (hq1_at.1 x hx).1, rfl⟩
          · rintro ⟨y, hy, hy_eq⟩
            have hy_inv := hq1_at.2.2.1 y hy
            have h1 : (q₁ uu.1).chart (realPt ((q₁ uu.1).realInv y)) = realPt y := by rw [(hq1_at.1 _ hy_inv.1).2, hy_inv.2]
            have hq2_maps : (q₂ uu).chart (realPt t) ∈ closure half :=
              (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
                (N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ (N9_8.realPt_mem_closure_half t))
            exact ⟨(q₁ uu.1).realInv y, hy_inv.1,
              (hq1.2.2.2.2.1.2 hq2_maps (N9_8.realPt_mem_closure_half _) (hy_eq.symm.trans h1.symm)).symm⟩
        constructor
        · rintro ⟨δ, hδ, hδ_ray⟩
          have hg_cont_at : ContinuousAt g_r (φ_r r) := hg_cont.continuousAt (Ioi_mem_nhds (hφ_eq r hr).1)
          obtain ⟨ε, hε, hε_map⟩ := Metric.continuousAt_iff.1 hg_cont_at δ hδ
          refine ⟨min ε ((φ_r r) / 2), lt_min hε (half_pos (hφ_eq r hr).1), fun y hy hypos => ?_⟩
          have hy_d : dist (g_r y) r < δ := by
            rw [← hg_φ r hr]; exact hε_map (lt_of_lt_of_le hy (min_le_left _ _))
          rw [← (hg_eq y hypos).2]; exact (hpt (g_r y) (hg_eq y hypos).1).1 (hδ_ray (g_r y) hy_d (hg_eq y hypos).1)
        · rintro ⟨ε, hε, hε_ray⟩
          have hφ_cont_at : ContinuousAt φ_r r := hφ_cont.continuousAt (Ioi_mem_nhds hr)
          obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.1 hφ_cont_at ε hε
          refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun t ht htpos => ?_⟩
          exact (hpt t htpos).2 (hε_ray (φ_r t) (hδ_map (lt_of_lt_of_le ht (min_le_left _ _))) (hφ_eq t htpos).1)
      unfold physExposed
      by_cases ho : physOriginal .right (U_R' uu) r
      · have ho2 := horig_iff.1 ho
        simp only [ho, ho2, ↓reduceIte]
        have hq2_in : (q₂ uu).chart (realPt r) ∈ Side.right.physicalRay := by
          obtain ⟨δ, hδ, hδ_ray⟩ := ho; exact hδ_ray r (by simp [hδ]) hr
        obtain ⟨y, hy_ray, hy_eq⟩ := hq2_in
        have hy_pos : 0 < y := by simpa [Side.ray, Side.sign] using hy_ray
        have h_abs1 : |(value ((q₂ uu).chart (realPt (Side.right.sign * r)))).re| = y := by
          simp only [Side.sign, one_mul, ← hy_eq, realPt, value, pt]; simp [abs_of_pos hy_pos]
        have hp1w : (p₁ uu.1).wall .right = (p.wall .right).inSide (q₁ uu.1) := by simp [p₁, Profile.afterUp]
        rw [hp1w, h_abs1, (inSide_valid_and_val huR hULs hULh hULf).2 y hy_pos]
        have hq1_y : (q₁ uu.1).atReal (Side.right.sign * y) =
            (value ((incident uu.2 (-1)).chart (realPt (Side.right.sign * φ_r r)))).re := by
          simp only [Side.sign, one_mul]; rw [hqU_ψ r hr, ← hy_eq]; rfl
        rw [hq1_y]
      · have ho2 : ¬ physOriginal .right uu.2 (φ_r r) := fun h => ho (horig_iff.2 h)
        simp only [ho, ho2, ↓reduceIte]
    exact Classical.epsilon_spec ⟨v₁, hdesc_v1⟩
  -- Now prove all fiber conclusions for `J.map (U_L, U_R)`-a.e. `uu`!
  refine ⟨p₂, K_up, hG_Kup_J, ?_⟩
  filter_upwards [hmap_uu_J ▸ hκ2ae, hmap_uu_J ▸ hmap_uu ▸ huu_ae, hUR_free_desc_ae] with uu hκU
    ⟨hp₂_v, hp₂_one, hp₂_end, hwall_all, -, hULs, hULh, hULf, hURs, hURh, hURsub, hUdisj⟩
    ⟨hURf, hdescL, hdescR, hdescR'⟩
  set U_L := uu.1; set U_R := uu.2
  set q1 := q₁ U_L; set UR' := U_R' uu; set q2 := q₂ uu; set p2 := p₂ uu; set p2t := p2.turned
  let toM2 : Curve → Curve := fun M => revEx (N3_2.readLeft (UR', readRight (U_L, M)))
  let toVL : Curve → Curve := fun V => revEx (N3_2.readLeft (UR', readRight (U_L, V.rev)))
  let toVR : Curve → Curve := fun V => revEx (N3_2.readLeft (UR', readRight (U_L, V.rev)))
  have htoM2_m : Measurable toM2 := measurable_revEx.comp
    (N3_2.measurable_readLeft.comp (measurable_const.prodMk (measurable_readRight.comp (measurable_const.prodMk measurable_id))))
  have htoV_m : Measurable toVL := measurable_revEx.comp
    (N3_2.measurable_readLeft.comp (measurable_const.prodMk (measurable_readRight.comp (measurable_const.prodMk N17_2Rev.continuous_rev.measurable))))
  set K' := (K_up uu).map (fun mvv => (toM2 mvv.1, (toVL mvv.2.1, toVR mvv.2.2)))
  have hKup_P : IsProbabilityMeasure (K_up uu) := inferInstance
  have hK'_P : IsProbabilityMeasure K' :=
    (Measure.isProbabilityMeasure_map_iff
      ((htoM2_m.comp measurable_fst).prodMk
        ((htoV_m.comp (measurable_fst.comp measurable_snd)).prodMk (htoV_m.comp (measurable_snd.comp measurable_snd)))).aemeasurable).2 hKup_P
  -- Recover `U_R'` geometry and `q₁, q₂, qUR` pockets!
  obtain ⟨hFL_U, hFR'_U, hBet_U⟩ := isBetween_composite hULs hULh hULf hURs hURh hURsub hUdisj
  have hq1_spec := hFL_U.spec; have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq1_pc := hq1_spec.1.2.2.2.2.1.1.1.2; have hq1_pi := hq1_spec.1.2.2.2.2.1.2
  have hcl1 : closure (onSphere q1.dom) = q1.chart '' closure half := (N6_6Branch.closed_image hq1_spec.1).symm
  have hUR'_eq_inv : UR' = U_R.map (InverseOn q1.chart (closure half)) := by
    refine readRight_eq hq1_spec hURs ⟨hFR'_U.1, hFR'_U.2.1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hK1 := hK.image_of_continuousOn hq1_pc
    have hinv_c := N14_1.continuousOn_inverseOn hK hq1_pc hq1_pi
    rw [N17_2Chart.map_eq hK1 (hcl1 ▸ hURsub) hinv_c, N4_1.trace_ofRaw] at hz
    obtain ⟨t, rfl⟩ := hz; obtain ⟨y, hycl, hy⟩ := (hcl1 ▸ hURsub) (N17_2Chart.rep_mem_trace _ t)
    change q1.chart (InverseOn q1.chart (closure half) (U_R.rep t)) ∈ U_R.trace
    rw [← hy, N6_6Branch.inverse_at hq1_spec.1 hycl, hy]; exact N17_2Chart.rep_mem_trace _ t
  have hUR's : UR'.Simple := hUR'_eq_inv.symm ▸ hFR'_U.1
  have hUR'h : halfChord UR' := hUR'_eq_inv.symm ▸ hFR'_U.2.1
  have hUR'f : Disjoint UR'.realTrace Side.left.ray := hUR'_eq_inv.symm ▸ hFR'_U.2.2
  have hUR_eq : U_R = UR'.map q1.chart := by
    have hK1 := hK.image_of_continuousOn hq1_pc
    have hinv_c := N14_1.continuousOn_inverseOn hK hq1_pc hq1_pi
    rw [hUR'_eq_inv, N17_2Chart.map_map hK1 hK (hcl1 ▸ hURsub) hinv_c (by
      rintro _ ⟨w, hw, rfl⟩; rw [N6_6Branch.inverse_at hq1_spec.1 hw]; exact hw) hq1_pc]
    have hid : EqOn (q1.chart ∘ InverseOn q1.chart (closure half)) id (q1.chart '' closure half) := by
      rintro _ ⟨w, hw, rfl⟩; simp [N6_6Branch.inverse_at hq1_spec.1 hw]
    rw [N17_2Chart.map_congr (hcl1 ▸ hURsub) hid, N1_1.map_id]
  obtain ⟨hUL_spec, hq1, hq1_side, hq1_f, hq1_l, -, -, hq1_base, hq1_bank⟩ := incident_side_of_free hULs hULh hULf
  obtain ⟨hUR'_spec, hq2, hq2_side, hq2_f, hq2_l, -, -, hq2_base, hq2_bank⟩ := incident_side_of_free hUR's hUR'h hUR'f
  obtain ⟨hUR_spec, hqU, hqU_side, hqU_f, hqU_l, -, -, hqU_base, hqU_bank⟩ := incident_side_of_free hURs hURh hURf
  have hq1_sc : StripChart q1.chart (onSphere q1.dom) (pt 0) pole := by
    have := hq1.2.2.2.2.1; rwa [hq1_f, hq1_l, hULh.1, hULh.2.1] at this
  have hq2_sc : StripChart q2.chart (onSphere q2.dom) (pt 0) pole := by
    have := hq2.2.2.2.2.1; rwa [hq2_f, hq2_l, hUR'h.1, hUR'h.2.1] at this
  have hqU_sc : StripChart (incident U_R (-1)).chart (onSphere (incident U_R (-1)).dom) (pt 0) pole := by
    have := hqU.2.2.2.2.1; rwa [hqU_f, hqU_l, hURh.1, hURh.2.1] at this
  have hq2_pc := hq2.2.2.2.2.1.1.1.2; have hq2_pi := hq2.2.2.2.2.1.2
  have hq2_maps : MapsTo q2.chart (closure half) (closure half) := fun z hz =>
    (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
      (N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz)
  have hq1_maps : MapsTo q1.chart (closure half) (closure half) := fun z hz =>
    (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1)
      (N6_6Branch.closed_image hq1 ▸ mem_image_of_mem _ hz)
  -- Turned profile `p2t` validity & endsOK!
  have hp2t_v : p2t.valid := Profile.valid_turned hp₂_v
  have hp2t_one : p2t.one = none := by simp [p2t, Profile.turned, hp₂_one]
  have hp2t_end : p2t.endsOK := Profile.turned_endsOK_of_nonpos hp₂_v (fun s _ x hx => (hwall_all s).2.2 x hx)
  obtain ⟨-, -, -, -, hmid₂⟩ := ordinaryLaw_of_n7_2 hp₂_end (h72 p2 hp₂_v)
  obtain ⟨-, -, -, -, hmid₂t⟩ := ordinaryLaw_of_n7_2 hp2t_end (h72 p2t hp2t_v)
  have hKup_fst : (K_up uu).map Prod.fst = inChart (q1.chart ∘ q2.chart) (p2.ordinaryLaw k) := by
    have h1 : (K_up uu).map Prod.fst = κ_M2 uu := by
      refine Measure.ext fun S hS => ?_
      rw [Measure.map_apply measurable_fst hS]
      have hset : Prod.fst ⁻¹' S = S ×ˢ univ := by ext z; simp
      rw [hset, Measure.compProd_apply_prod hS MeasurableSet.univ]; simp [measure_univ]
    rw [h1, hκU]
  have hae_q12 : AEMeasurable (fun c : Curve => c.map (q1.chart ∘ q2.chart)) (p2.ordinaryLaw k) :=
    (measurable_compositeTransport.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
      (hmid₂.mono fun c ⟨hch, hcs, -⟩ => by
        obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2_pi hcs
        have hcm_hc : halfChord (c.map q2.chart) :=
          ⟨by rw [hst, hch.1, hq2_sc.1.2.1], by rw [hfn, hch.2.1, hq2_sc.1.2.2], by
            rw [N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw]
            rintro _ ⟨t, rfl⟩; exact hq2_maps (hch.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
        unfold compositeTransport
        rw [joinLeft_eq hUR'_spec hch.2.2, N3_2.joinRight_eq hUL_spec hcm_hc,
          N17_2Chart.map_map hK hK hch.2.2 hq2_pc hq2_maps hq1_pc])
  -- 1. `K'.map Prod.fst = p2t.ordinaryLaw k`!
  have hK'_fst : K'.map Prod.fst = p2t.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst ((htoM2_m.comp measurable_fst).prodMk
      ((htoV_m.comp (measurable_fst.comp measurable_snd)).prodMk (htoV_m.comp (measurable_snd.comp measurable_snd))))]
    change (K_up uu).map (toM2 ∘ Prod.fst) = _
    rw [← Measure.map_map htoM2_m measurable_fst, hKup_fst, inChart,
      AEMeasurable.map_map_of_aemeasurable htoM2_m.aemeasurable hae_q12]
    have hcongr : ∀ᵐ c ∂p2.ordinaryLaw k, toM2 (c.map (q1.chart ∘ q2.chart)) = revEx c := by
      filter_upwards [hmid₂] with c ⟨hch, hcs, -⟩
      obtain ⟨hc2s, hc2st, hc2fn, -⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2_pi hcs
      have hc2_hc : halfChord (c.map q2.chart) :=
        ⟨by rw [hc2st, hch.1, hq2_sc.1.2.1], by rw [hc2fn, hch.2.1, hq2_sc.1.2.2], by
          rw [N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact hq2_maps (hch.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
      have hmap_eq : c.map (q1.chart ∘ q2.chart) = (c.map q2.chart).map q1.chart :=
        (N17_2Chart.map_map hK hK hch.2.2 hq2_pc hq2_maps hq1_pc).symm
      have hc12s : (c.map (q1.chart ∘ q2.chart)).Simple :=
        hmap_eq ▸ (map_ends_and_openTrace hK hc2_hc.2.2 hq1_pc hq1_pi hc2s).1
      have hrr : readRight (U_L, c.map (q1.chart ∘ q2.chart)) = c.map q2.chart :=
        readRight_eq hUL_spec hc12s ⟨hc2_hc.1, hc2_hc.2.1, hc2_hc.2.2, hmap_eq.symm⟩
      have hrl : N3_2.readLeft (UR', c.map q2.chart) = c :=
        N3_2.readLeft_eq hUR'_spec hc2s ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
      simp only [toM2, hrr, hrl]
    rw [Measure.map_congr hcongr, map_revEx_eq_reverseLaw]
    exact reverseLaw_ordinaryLaw_eq_turned hp₂_end hp2t_end (h72 p2 hp₂_v) (h72 p2t hp2t_v)
  -- Build the two conformal `StripChart` pullback maps `fL := exchange ∘ q2.chart ∘ exchange` and `fR := exchange ∘ ψ ∘ exchange`!
  set qUR := incident U_R (-1)
  set ψ : SphereMap := InverseOn qUR.chart (closure half) ∘ q1.chart ∘ q2.chart
  set D_ψ : Region := InverseOn qUR.chart (closure half) '' (q1.chart '' onSphere q2.dom)
  obtain ⟨hψ_sc, hDψ_sub, hbank_ψ⟩ := stripChart_inv_qUR_comp hULs hULh hULf hUR's hUR'h hUR'f hUR_eq hURs hURh hURf
  let fL : SphereMap := exchange ∘ q2.chart ∘ exchange
  let DL : Region := exchange '' onSphere q2.dom
  have hfL_sc : StripChart fL DL (pt 0) pole := by
    have h1 := N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half stripChart_exchange hq2_sc
      (fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
    have h2 := N17_2Comp.stripChart_comp (fun hm => by obtain ⟨p, hp, hpe⟩ := hm; rw [← exchange_pt_zero] at hpe
      have := congrArg exchange hpe; rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
      exact (N9_8.dom_subset hq2 (by obtain ⟨w, hw, hwe⟩ := hp; exact hwe ▸ hw)).1 |> fun h => by
        obtain ⟨w, hw, hwe⟩ := hp; rw [this] at hwe; exact OnePoint.coe_ne_infty _ hwe)
      h1 stripChart_exchange (subset_refl half)
    simpa [fL, DL, Function.comp_assoc, stripChart_exchange.1.2.1, stripChart_exchange.1.2.2,
      hq2_sc.1.2.1, hq2_sc.1.2.2, exchange_pt_zero, exchange_pole] using h2
  have hDL_sub : DL ⊆ half := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hwH := (N9_8.dom_subset hq2 hw).1
    have he : exchange (pt w) = pt (N7_1F.J w) := by simp [exchange, N7_1F.J, OnePoint.map, N7_1F.ne_zero_of_mem hwH]
    rw [he]; exact N17_2Chart.mem_half.2 (N7_1F.J_mem hwH)
  have hbank_fL : bank fL .right = Side.right.physicalRay := by
    unfold bank; rw [show fL '' Side.right.physicalRay = exchange '' (q2.chart '' (exchange '' Side.right.physicalRay)) by
      simp [fL, Set.image_comp]]
    rw [exchange_physicalRay .right, show Side.right.opp = Side.left from rfl, hq2_base, exchange_physicalRay .left]; rfl
  let fR : SphereMap := exchange ∘ ψ ∘ exchange
  let DR : Region := exchange '' D_ψ
  have hfR_sc : StripChart fR DR (pt 0) pole := by
    have h1 := N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half stripChart_exchange hψ_sc hDψ_sub
    have h2 := N17_2Comp.stripChart_comp (fun hm => by obtain ⟨p, hp, hpe⟩ := hm
      have hp_h := hDψ_sub hp; rw [← exchange_pt_zero] at hpe
      have := congrArg exchange hpe; rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
      rw [this] at hp_h; exact N17_2Comp.pole_not_mem_half hp_h)
      h1 stripChart_exchange (subset_refl half)
    simpa [fR, DR, Function.comp_assoc, stripChart_exchange.1.2.1, stripChart_exchange.1.2.2,
      hψ_sc.1.2.1, hψ_sc.1.2.2, exchange_pt_zero, exchange_pole] using h2
  have hDR_sub : DR ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hwH, rfl⟩ := hDψ_sub hp
    have he : exchange (pt w) = pt (N7_1F.J w) := by simp [exchange, N7_1F.J, OnePoint.map, N7_1F.ne_zero_of_mem hwH]
    rw [he]; exact N17_2Chart.mem_half.2 (N7_1F.J_mem hwH)
  have hbank_fR : bank fR .left = Side.left.physicalRay := by
    unfold bank; rw [show fR '' Side.left.physicalRay = exchange '' (ψ '' (exchange '' Side.left.physicalRay)) by
      simp [fR, Set.image_comp]]
    rw [exchange_physicalRay .left, show Side.left.opp = Side.right from rfl, hbank_ψ, exchange_physicalRay .right]; rfl
  -- Push both downward laws `downWalkCode_L(M, U_L)` and `downWalkCode_R(M, U_R)` through `toVL` and `toVR` for a.e. `M`!
  have hM_push : ∀ c : Curve, halfChord c → c.Simple → Disjoint c.trace Side.left.physicalRay → Disjoint c.trace Side.right.physicalRay →
      let M := c.map (q1.chart ∘ q2.chart)
      let M' := revEx c
      toM2 M = M' ∧ compositeTransport ((U_L, U_R), revEx M') = M ∧
      M'.Simple ∧ halfChord M' ∧ Disjoint M'.realTrace Side.left.ray ∧ Disjoint M'.realTrace Side.right.ray ∧
      (downWalkCode k hk.1 .left (p.wall .left) M U_L).map toVL = (bufferedWalks k .right (p2t.wall .right) M').map Prod.fst ∧
      (downWalkCode k hk.1 .right (p.wall .right) M U_R).map toVR = (bufferedWalks k .left (p2t.wall .left) M').map Prod.fst ∧
      (∀ᵐ V_L ∂downWalkCode k hk.1 .left (p.wall .left) M U_L,
        (compositeTransport ((U_L, U_R), revEx (toVL V_L))).rev = V_L ∧
        V_L.Simple ∧ halfChord V_L.rev ∧ Disjoint V_L.rev.realTrace Side.right.ray ∧
        Disjoint V_L.rev.trace M.openTrace ∧ V_L.rev.trace ⊆ closure (onSphere (incident M (-1)).dom) ∧
        (toVL V_L).Simple ∧ halfChord (toVL V_L) ∧ Disjoint (toVL V_L).realTrace Side.left.ray ∧
        Disjoint (toVL V_L).trace M'.openTrace ∧ (toVL V_L).trace ⊆ closure (onSphere (incident M' 1).dom)) ∧
      (∀ᵐ V_R ∂downWalkCode k hk.1 .right (p.wall .right) M U_R,
        (compositeTransport ((U_L, U_R), revEx (toVR V_R))).rev = V_R ∧
        V_R.Simple ∧ halfChord V_R.rev ∧ Disjoint V_R.rev.realTrace Side.left.ray ∧
        Disjoint V_R.rev.trace M.openTrace ∧ V_R.rev.trace ⊆ closure (onSphere (incident M 1).dom) ∧
        (toVR V_R).Simple ∧ halfChord (toVR V_R) ∧ Disjoint (toVR V_R).realTrace Side.right.ray ∧
        Disjoint (toVR V_R).trace M'.openTrace ∧ (toVR V_R).trace ⊆ closure (onSphere (incident M' (-1)).dom)) ∧
      M.Simple ∧ halfChord M ∧ Disjoint M.realTrace Side.left.ray ∧ Disjoint M.realTrace Side.right.ray := fun c hch hcs hcfL hcfR => by
    set M := c.map (q1.chart ∘ q2.chart)
    set M₁ := c.map q2.chart
    set M' := revEx c
    have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
      have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    have hcr_tr := N3_2.trace_rev_subset isClosed_closure hch.2.2
    obtain ⟨hM's, hM'st, hM'fn, hM'op⟩ := map_ends_and_openTrace hK hcr_tr
      N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hcs)
    have hM'h : halfChord M' :=
      ⟨by rw [hM'st, start_rev_curve, hch.2.1, exchange_pole],
       by rw [hM'fn, finish_rev_curve, hch.1, exchange_pt_zero], by
        rw [show M' = c.rev.map exchange from rfl, N17_2Chart.map_eq hK hcr_tr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hcr_tr (N17_2Chart.rep_mem_trace _ t))⟩
    have hM'f : ∀ s : Side, Disjoint M'.realTrace s.ray := fun s => disjoint_left.2 fun x hx hxr => by
      change realPt x ∈ M'.trace at hx
      have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
        have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
      have hx_op : realPt x ∈ M'.openTrace := by
        rw [trace_eq_ends_union_openTrace, hM'h.1, hM'h.2.1] at hx
        rcases hx with (h0 | h1) | ho
        · exact absurd h0 hx_ne0
        · exact absurd h1 (OnePoint.coe_ne_infty _)
        · exact ho
      rw [hM'op, openTrace_rev_curve hcs] at hx_op
      obtain ⟨w, hwc, hwx⟩ := hx_op
      have hw_eq : w = exchange (realPt x) := by rw [← hwx, N3_2.exchange_exchange]
      have hw_ray : w ∈ s.opp.physicalRay := by
        rw [hw_eq, ← exchange_physicalRay s]; exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
      cases s with
      | left => exact disjoint_left.1 hcfR (openTrace_subset_trace c hwc) hw_ray
      | right => exact disjoint_left.1 hcfL (openTrace_subset_trace c hwc) hw_ray
    obtain ⟨hM₁s, hM₁st, hM₁fn, -⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2_pi hcs
    have hM₁h : halfChord M₁ :=
      ⟨by rw [hM₁st, hch.1, hq2_sc.1.2.1], by rw [hM₁fn, hch.2.1, hq2_sc.1.2.2], by
        rw [N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact hq2_maps (hch.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
    have hM_eq1 : M = M₁.map q1.chart := (N17_2Chart.map_map hK hK hch.2.2 hq2_pc hq2_maps hq1_pc).symm
    obtain ⟨hMs, hMst, hMfn, -⟩ := map_ends_and_openTrace hK hM₁h.2.2 hq1_pc hq1_pi hM₁s
    rw [← hM_eq1] at hMs hMst hMfn
    have hMh : halfChord M :=
      ⟨by rw [hMst, hM₁h.1, hq1_sc.1.2.1], by rw [hMfn, hM₁h.2.1, hq1_sc.1.2.2], by
        rw [hM_eq1, N17_2Chart.map_eq hK hM₁h.2.2 hq1_pc, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact hq1_maps (hM₁h.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
    have hrr_M : readRight (U_L, M) = M₁ := readRight_eq hUL_spec hMs ⟨hM₁h.1, hM₁h.2.1, hM₁h.2.2, hM_eq1.symm⟩
    have hrl_M : N3_2.readLeft (UR', M₁) = c := N3_2.readLeft_eq hUR'_spec hM₁s ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
    have htoM2_eq : toM2 M = M' := by simp [toM2, hrr_M, hrl_M, M']
    have hrev_invol : revEx M' = c := by
      unfold M' revEx
      rw [N3_2.rev_map hK hcr_tr N17_2Rev.continuous_exchange.continuousOn, rev_rev_curve,
        N17_2Chart.map_map hK hK hch.2.2 N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
          N17_2Rev.continuous_exchange.continuousOn]
      have he : exchange ∘ exchange = id := funext N3_2.exchange_exchange
      rw [he, N61_1.map_id_curve]
    have hcomp_inv : compositeTransport ((U_L, U_R), revEx M') = M := by
      rw [hrev_invol]; unfold compositeTransport
      rw [show readRight (U_L, U_R) = UR' from rfl, joinLeft_eq hUR'_spec hch.2.2,
        N3_2.joinRight_eq hUL_spec hM₁h, ← hM_eq1]
    -- `M' .map fL = revEx M₁`!
    have hfL_M' : M'.map fL = revEx M₁ := by
      have htr_re : M'.trace ⊆ closure half := hM'h.2.2
      rw [show fL = exchange ∘ q2.chart ∘ exchange from rfl, show M' = c.rev.map exchange from rfl,
        N17_2Chart.map_map hK hK hcr_tr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange hfL_sc.1.1.2,
        show revEx M₁ = (c.map q2.chart).rev.map exchange from rfl, N3_2.rev_map hK hch.2.2 hq2_pc,
        N17_2Chart.map_map hK hK hcr_tr hq2_pc hq2_maps N17_2Rev.continuous_exchange.continuousOn]
      refine N17_2Chart.map_congr hcr_tr fun z _ => by simp [N3_2.exchange_exchange]
    -- `M'.map fR = revEx (N3_2.readLeft (U_R, M))`!
    set M_R := c.map ψ
    have hfR_M' : M'.map fR = revEx M_R := by
      rw [show fR = exchange ∘ ψ ∘ exchange from rfl, show M' = c.rev.map exchange from rfl,
        N17_2Chart.map_map hK hK hcr_tr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange hfR_sc.1.1.2,
        show revEx M_R = (c.map ψ).rev.map exchange from rfl, N3_2.rev_map hK hch.2.2 hψ_sc.1.1.2,
        N17_2Chart.map_map hK hK hcr_tr hψ_sc.1.1.2 (fun z hz => (closure_mono hDψ_sub) (ChartChoice.chart_mem_closure hψ_sc hz))
          N17_2Rev.continuous_exchange.continuousOn]
      refine N17_2Chart.map_congr hcr_tr fun z _ => by simp [N3_2.exchange_exchange]
    have hMR_map : M_R.map qUR.chart = M := by
      have hψ_maps : MapsTo ψ (closure half) (closure half) := fun z hz =>
        (closure_mono hDψ_sub) (ChartChoice.chart_mem_closure hψ_sc hz)
      rw [N17_2Chart.map_map hK hK hch.2.2 hψ_sc.1.1.2 hψ_maps hqU_sc.1.1.2]
      refine N17_2Chart.map_congr hch.2.2 fun z hz => ?_
      have hWsub := composite_domain_subset_left_pocket hULs hULh hULf hUR's hUR'h hUR'f hUR_eq hURs hURh hURf
      have hclU := (N6_6Branch.closed_image hqU).symm
      have hq2_sub : onSphere q2.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
      have hcl2 : q2.chart z ∈ closure (onSphere q2.dom) := N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz
      have hmem : q1.chart (q2.chart z) ∈ qUR.chart '' closure half :=
        hclU ▸ (closure_mono hWsub) ((image_closure_subset_closure_image hq1_pc) ⟨_, hcl2, closure_mono hq2_sub hcl2, rfl⟩)
      obtain ⟨y, hycl, hy⟩ := hmem
      change qUR.chart (InverseOn qUR.chart (closure half) (q1.chart (q2.chart z))) = q1.chart (q2.chart z)
      rw [← hy, N6_6Branch.inverse_at hqU hycl]
    have hrl_MR : N3_2.readLeft (U_R, M) = M_R := by
      obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK hch.2.2 hψ_sc.1.1.2 hψ_sc.2 hcs
      have hMR_tr : M_R.trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK hch.2.2 hψ_sc.1.1.2, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact (closure_mono hDψ_sub) (ChartChoice.chart_mem_closure hψ_sc (hch.2.2 (N17_2Chart.rep_mem_trace _ t)))
      exact N3_2.readLeft_eq hUR_spec hMs ⟨by rw [hst, hch.1, hψ_sc.1.2.1], by rw [hfn, hch.2.1, hψ_sc.1.2.2], hMR_tr, hMR_map⟩
    -- Apply `stripChart_incident_push_dil` + `upWalk_push_stripChart_eq` for BOTH `fL` (left down-walk) and `fR` (right down-walk)!
    obtain ⟨hM1's, hM1'h, hM1'f, b, hb, hchart_L⟩ :=
      stripChart_incident_push_dil hfL_sc hDL_sub hbank_fL hM's hM'h (hM'f .right)
    obtain ⟨hMR's, hMR'h, hMR'f, d, hd, hchart_R⟩ :=
      stripChart_incident_push_dil hfR_sc hDR_sub hbank_fR hM's hM'h (hM'f .left)
    -- Wall identity for `fL` (`wall_inSide_flip_comp_dil`):
    have huL_rem_v : (physRemaining .left (p.wall .left) U_L).valid := hdescL.1
    have hwall_L : (p2t.wall .right).inSide (incident M' 1) =
        ((physRemaining .left (p.wall .left) U_L).flip.inSide (incident (M'.map fL) 1)).dil b⁻¹ := by
      have hp2tR : p2t.wall .right = ((physRemaining .left (p.wall .left) U_L).inSide q2).flip := by
        simp [p2t, p2, p₁, Profile.turned, Profile.afterUp, Side.opp]
      rw [hp2tR]
      obtain ⟨-, hqM1', hqM1'_side, hqM1'_f, hqM1'_l, -, -, hqM1'_base, -⟩ := incident_side_of_free hM1's hM1'h hM1'f
      obtain ⟨-, hqM', hqM'_side, hqM'_f, hqM'_l, -, -, hqM'_base, -⟩ := incident_side_of_free hM's hM'h (hM'f .right)
      exact wall_inSide_flip_comp_dil hb huL_rem_v
        hq2 hq2_side hq2_base (by rw [hq2_f, hUR'h.1]) (by rw [hq2_l, hUR'h.2.1])
        hqM1' hqM1'_side hqM1'_base (by rw [hqM1'_f, hM1'h.1]) (by rw [hqM1'_l, hM1'h.2.1])
        hqM' hqM'_side hqM'_base (by rw [hqM'_f, hM'h.1]) (by rw [hqM'_l, hM'h.2.1]) hchart_L
    have hpush_L := upWalk_push_stripChart_eq hk (Wall.valid_flip huL_rem_v) (hp2t_v.1 .right) hb h73 hfL_sc
      hM's hM'h (hM'f .right) hM1's hM1'h hM1'f hchart_L hwall_L
    -- Wall identity for `fR` (`physRemaining_right_inSide_pullback_dil`):
    have hwall_R : (p2t.wall .left).inSide (incident M' (-1)) =
        ((physRemaining .right (p.wall .right) U_R).flip.inSide (incident (M'.map fR) (-1))).dil d⁻¹ := by
      have hp2tL : p2t.wall .left = (physRemaining .right ((p₁ U_L).wall .right) UR').flip := by
        simp [p2t, p2, Profile.turned, Profile.afterUp, Side.opp]
      rw [hp2tL]
      have hp1w : (p₁ U_L).wall .right = (p.wall .right).inSide q1 := by simp [p₁, Profile.afterUp]
      rw [hp1w] at hdescR' ⊢
      exact physRemaining_right_inSide_pullback_dil hd huR hULs hULh hULf rfl
        hUR's hUR'h hUR'f rfl hUR_eq hURs hURh hURf rfl
        (composite_domain_subset_left_pocket hULs hULh hULf hUR's hUR'h hUR'f hUR_eq hURs hURh hURf)
        hdescR' hdescR hM's hM'h (hM'f .left) rfl hMR's hMR'h hMR'f rfl hchart_R
    have hpush_R := upWalk_push_stripChart_eq hk (Wall.valid_flip hdescR.1) (hp2t_v.1 .left) hd h73 hfR_sc
      hM's hM'h (hM'f .left) hMR's hMR'h hMR'f hchart_R hwall_R
    -- Also `M` avoids BOTH `.left.ray` and `.right.ray`!
    have hM_free_both : Disjoint M.realTrace Side.left.ray ∧ Disjoint M.realTrace Side.right.ray := by
      -- Since `c.openTrace ⊆ half` (as `c` avoids BOTH rays!), `M.openTrace = (q1 ∘ q2) '' c.openTrace ⊆ q1 '' q2.dom ⊆ half`!
      have hc_open_half : c.openTrace ⊆ half := fun p hp => by
        rcases mem_closure_half_cases (hch.2.2 (openTrace_subset_trace c hp)) with hph | h0 | h1 | hL | hR
        · exact hph
        · exfalso; subst h0; obtain ⟨t, ht, htr⟩ := hp
          exact (ne_of_gt ht.1) (congrArg Subtype.val (N7_1C.injective_rep hcs (show c.rep t = c.rep 0 by rw [N7_1C.rep_zero]; exact htr.trans hch.1.symm)))
        · exfalso; subst h1; obtain ⟨t, ht, htr⟩ := hp
          exact (ne_of_lt ht.2) (congrArg Subtype.val (N7_1C.injective_rep hcs (show c.rep t = c.rep 1 by rw [N7_1C.rep_one]; exact htr.trans hch.2.1.symm)))
        · exact absurd hL (fun h => disjoint_left.1 hcfL (openTrace_subset_trace c hp) h)
        · exact absurd hR (fun h => disjoint_left.1 hcfR (openTrace_subset_trace c hp) h)
      have hM_open_half : M.openTrace ⊆ half := by
        obtain ⟨-, -, -, hop2⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2_pi hcs
        obtain ⟨-, -, -, hop1⟩ := map_ends_and_openTrace hK hM₁h.2.2 hq1_pc hq1_pi hM₁s
        rw [hM_eq1, hop1, hop2]
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hp2 : q2.chart p ∈ half := by
          obtain ⟨w, hw, hwe⟩ := hq2_sc.1.1.1.2.2.1.mapsTo (hc_open_half hp)
          exact hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
        obtain ⟨w, hw, hwe⟩ := hq1_sc.1.1.1.2.2.1.mapsTo hp2
        exact hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1
      have hdisj_any : ∀ s : Side, Disjoint M.realTrace s.ray := fun s => disjoint_left.2 fun x hx hxr => by
        change realPt x ∈ M.trace at hx
        have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
          have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
        have hx_op : realPt x ∈ M.openTrace := by
          rw [trace_eq_ends_union_openTrace, hMh.1, hMh.2.1] at hx
          rcases hx with (h0 | h1) | ho
          · exact absurd h0 hx_ne0
          · exact absurd h1 (OnePoint.coe_ne_infty _)
          · exact ho
        obtain ⟨w, hwH, hwe⟩ := hM_open_half hx_op
        have : w = (x : ℂ) := OnePoint.coe_injective hwe
        rw [this] at hwH; simp [QuantumZipper.H] at hwH
      exact ⟨hdisj_any .left, hdisj_any .right⟩
    -- Express `downWalkCode_L` as pushforward of `(bufferedWalks k .right (p2t.wall .right) M').map Prod.fst` along `V' ↦ (compositeTransport ((U_L, U_R), revEx V')).rev`!
    have htr_m : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have hdownL_eq : downWalkCode k hk.1 .left (p.wall .left) M U_L =
        ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst).map
          (fun V' => (compositeTransport ((U_L, U_R), revEx V')).rev) := by
      unfold downWalkCode
      rw [show pocketPullback .left U_L M = M₁ from hrr_M, remCode_eq_physRemaining hULs hULh hULf hdescL,
        flipCode_eq huL_rem_v, ← hfL_M',
        upWalkCode_eq hk (Wall.valid_flip huL_rem_v) h73 hM1's hM1'h hM1'f, ← hpush_L]
      have hfL_aem : AEMeasurable (fun c : Curve => c.map fL)
          ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst) := by
        let fLK : ContinuousMap N42_1ChartRead.K Sph := ⟨fun z => fL z.1, hfL_sc.1.1.2.comp_continuous continuous_subtype_val fun z => z.2⟩
        refine (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := fLK) |>.prodMk measurable_id)).aemeasurable.congr ?_
        rw [Measure.ae_map_iff measurable_fst.aemeasurable htr_m]
        exact (bufferedWalks_characterization hk (hp2t_v.1 .right) h73 hM's hM'h (hM'f .right)).2.2.1.mono fun _ h =>
          N42_1RecordOperations.mapCurve_eq hfL_sc.1.1.2 (fun _ => rfl) h.2.1.2.2
      rw [AEMeasurable.map_map_of_aemeasurable ((measurable_downTransport .left).comp (measurable_const.prodMk measurable_id)).aemeasurable hfL_aem]
      refine Measure.map_congr ?_
      rw [Measure.ae_map_iff measurable_fst.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet]
      filter_upwards [(bufferedWalks_characterization hk (hp2t_v.1 .right) h73 hM's hM'h (hM'f .right)).2.2.1] with W ⟨hWs, hWh, -⟩
      -- Check `downTransport .left U_L (W.1.map fL) = (compositeTransport ((U_L, U_R), revEx W.1)).rev`!
      have hre_tr : (revEx W.1).trace ⊆ closure half := by
        have hr := N3_2.trace_rev_subset isClosed_closure hWh.2.2
        rw [revEx, N17_2Chart.map_eq hK hr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hr (N17_2Chart.rep_mem_trace _ t))
      have hre_fL : revEx (W.1.map fL) = (revEx W.1).map q2.chart := by
        have hr := N3_2.trace_rev_subset isClosed_closure hWh.2.2
        have hfl_tr : (W.1.map fL).trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK hWh.2.2 hfL_sc.1.1.2, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact (closure_mono hDL_sub) (ChartChoice.chart_mem_closure hfL_sc (hWh.2.2 (N17_2Chart.rep_mem_trace _ t)))
        unfold revEx
        rw [N3_2.rev_map hK hWh.2.2 hfL_sc.1.1.2,
          N17_2Chart.map_map hK hK hr hfL_sc.1.1.2 (fun z hz => (closure_mono hDL_sub) (ChartChoice.chart_mem_closure hfL_sc hz))
            N17_2Rev.continuous_exchange.continuousOn,
          N17_2Chart.map_map hK hK hr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange hq2_pc]
        refine N17_2Chart.map_congr hr fun z _ => by simp [fL, N3_2.exchange_exchange]
      change (N3_2.joinRight (U_L, revEx (W.1.map fL))).rev = (N3_2.joinRight (U_L, joinLeft (UR', revEx W.1))).rev
      rw [hre_fL, joinLeft_eq hUR'_spec hre_tr]
    -- Similarly express `downWalkCode_R` as pushforward of `(bufferedWalks k .left (p2t.wall .left) M').map Prod.fst` along `V' ↦ (compositeTransport ((U_L, U_R), revEx V')).rev`!
    have hdownR_eq : downWalkCode k hk.1 .right (p.wall .right) M U_R =
        ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst).map
          (fun V' => (compositeTransport ((U_L, U_R), revEx V')).rev) := by
      unfold downWalkCode
      rw [show pocketPullback .right U_R M = M_R from hrl_MR, remCode_eq_physRemaining hURs hURh hURf hdescR,
        flipCode_eq hdescR.1, ← hfR_M',
        upWalkCode_eq hk (Wall.valid_flip hdescR.1) h73 hMR's hMR'h hMR'f, ← hpush_R]
      have hfR_aem : AEMeasurable (fun c : Curve => c.map fR)
          ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst) := by
        let fRK : ContinuousMap N42_1ChartRead.K Sph := ⟨fun z => fR z.1, hfR_sc.1.1.2.comp_continuous continuous_subtype_val fun z => z.2⟩
        refine (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := fRK) |>.prodMk measurable_id)).aemeasurable.congr ?_
        rw [Measure.ae_map_iff measurable_fst.aemeasurable htr_m]
        exact (bufferedWalks_characterization hk (hp2t_v.1 .left) h73 hM's hM'h (hM'f .left)).2.2.1.mono fun _ h =>
          N42_1RecordOperations.mapCurve_eq hfR_sc.1.1.2 (fun _ => rfl) h.2.1.2.2
      rw [AEMeasurable.map_map_of_aemeasurable ((measurable_downTransport .right).comp (measurable_const.prodMk measurable_id)).aemeasurable hfR_aem]
      refine Measure.map_congr ?_
      rw [Measure.ae_map_iff measurable_fst.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet]
      filter_upwards [(bufferedWalks_characterization hk (hp2t_v.1 .left) h73 hM's hM'h (hM'f .left)).2.2.1] with W ⟨hWs, hWh, -⟩
      have hr := N3_2.trace_rev_subset isClosed_closure hWh.2.2
      have hre_tr : (revEx W.1).trace ⊆ closure half := by
        rw [revEx, N17_2Chart.map_eq hK hr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hr (N17_2Chart.rep_mem_trace _ t))
      have hre_fR : revEx (W.1.map fR) = (revEx W.1).map ψ := by
        unfold revEx
        rw [N3_2.rev_map hK hWh.2.2 hfR_sc.1.1.2,
          N17_2Chart.map_map hK hK hr hfR_sc.1.1.2 (fun z hz => (closure_mono hDR_sub) (ChartChoice.chart_mem_closure hfR_sc hz))
            N17_2Rev.continuous_exchange.continuousOn,
          N17_2Chart.map_map hK hK hr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange hψ_sc.1.1.2]
        refine N17_2Chart.map_congr hr fun z _ => by simp [fR, N3_2.exchange_exchange]
      have hψ_tr : ((revEx W.1).map ψ).trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK hre_tr hψ_sc.1.1.2, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact (closure_mono hDψ_sub) (ChartChoice.chart_mem_closure hψ_sc (hre_tr (N17_2Chart.rep_mem_trace _ t)))
      have hq2_re_hc : halfChord ((revEx W.1).map q2.chart) := by
        obtain ⟨hres, hrest, hrefn, -⟩ := map_ends_and_openTrace hK hr N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hWs)
        obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK hre_tr hq2_pc hq2_pi hres
        exact ⟨by rw [hst, hrest, start_rev_curve, hWh.2.1, exchange_pole, hq2_sc.1.2.1],
         by rw [hfn, hrefn, finish_rev_curve, hWh.1, exchange_pt_zero, hq2_sc.1.2.2], by
          rw [N17_2Chart.map_eq hK hre_tr hq2_pc, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact hq2_maps (hre_tr (N17_2Chart.rep_mem_trace _ t))⟩
      change (joinLeft (U_R, revEx (W.1.map fR))).rev = (N3_2.joinRight (U_L, joinLeft (UR', revEx W.1))).rev
      rw [hre_fR, joinLeft_eq hUR_spec hψ_tr, joinLeft_eq hUR'_spec hre_tr, N3_2.joinRight_eq hUL_spec hq2_re_hc]
      congr 1
      rw [N17_2Chart.map_map hK hK hre_tr hψ_sc.1.1.2 (fun z hz => (closure_mono hDψ_sub) (ChartChoice.chart_mem_closure hψ_sc hz)) hqU_sc.1.1.2,
        N17_2Chart.map_map hK hK hre_tr hq2_pc hq2_maps hq1_pc]
      refine N17_2Chart.map_congr hre_tr fun z hz => ?_
      have hWsub := composite_domain_subset_left_pocket hULs hULh hULf hUR's hUR'h hUR'f hUR_eq hURs hURh hURf
      have hclU := (N6_6Branch.closed_image hqU).symm
      have hq2_sub : onSphere q2.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
      have hcl2 : q2.chart z ∈ closure (onSphere q2.dom) := N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz
      obtain ⟨y, hycl, hy⟩ := (hclU ▸ (closure_mono hWsub) ((image_closure_subset_closure_image hq1_pc)
        ⟨_, hcl2, closure_mono hq2_sub hcl2, rfl⟩) : q1.chart (q2.chart z) ∈ qUR.chart '' closure half)
      change qUR.chart (InverseOn qUR.chart (closure half) (q1.chart (q2.chart z))) = q1.chart (q2.chart z)
      rw [← hy, N6_6Branch.inverse_at hqU hycl]
    -- Helper: for any `V'` with `V'.Simple ∧ halfChord V' ∧ Disjoint V'.realTrace s.opp.ray`,
    -- `V := (compositeTransport ((U_L, U_R), revEx V')).rev` satisfies `toVL V = V'` and all physical properties!
    have hV_roundtrip : ∀ (s : Side) (V' : Curve), V'.Simple → halfChord V' → Disjoint V'.realTrace s.opp.ray →
        Disjoint V'.trace M'.openTrace → V'.trace ⊆ closure (onSphere (incident M' s.sign).dom) →
        let V := (compositeTransport ((U_L, U_R), revEx V')).rev
        toVL V = V' ∧ V.Simple ∧ halfChord V.rev ∧ Disjoint V.rev.realTrace s.ray ∧
        Disjoint V.rev.trace M.openTrace ∧ V.rev.trace ⊆ closure (onSphere (incident M s.opp.sign).dom) := fun s V' hV's hV'h hV'f hV'disj hV'sub => by
      have hr := N3_2.trace_rev_subset isClosed_closure hV'h.2.2
      obtain ⟨hres, hrest, hrefn, hreop⟩ := map_ends_and_openTrace hK hr N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hV's)
      have hre_h : halfChord (revEx V') :=
        ⟨by rw [hrest, start_rev_curve, hV'h.2.1, exchange_pole],
         by rw [hrefn, finish_rev_curve, hV'h.1, exchange_pt_zero], by
          rw [revEx, N17_2Chart.map_eq hK hr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact N3_2.mapsTo_exchange (hr (N17_2Chart.rep_mem_trace _ t))⟩
      obtain ⟨h2s, h2st, h2fn, -⟩ := map_ends_and_openTrace hK hre_h.2.2 hq2_pc hq2_pi hres
      have h2_h : halfChord ((revEx V').map q2.chart) :=
        ⟨by rw [h2st, hre_h.1, hq2_sc.1.2.1], by rw [h2fn, hre_h.2.1, hq2_sc.1.2.2], by
          rw [N17_2Chart.map_eq hK hre_h.2.2 hq2_pc, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact hq2_maps (hre_h.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
      obtain ⟨h1s, h1st, h1fn, -⟩ := map_ends_and_openTrace hK h2_h.2.2 hq1_pc hq1_pi h2s
      have hVr_eq : (compositeTransport ((U_L, U_R), revEx V')).rev.rev = ((revEx V').map q2.chart).map q1.chart := by
        rw [rev_rev_curve]; unfold compositeTransport
        rw [show readRight (U_L, U_R) = UR' from rfl, joinLeft_eq hUR'_spec hre_h.2.2, N3_2.joinRight_eq hUL_spec h2_h]
      have hrr : readRight (U_L, (compositeTransport ((U_L, U_R), revEx V')).rev.rev) = (revEx V').map q2.chart := by
        rw [hVr_eq]; exact readRight_eq hUL_spec h1s ⟨h2_h.1, h2_h.2.1, h2_h.2.2, rfl⟩
      have hrl : N3_2.readLeft (UR', (revEx V').map q2.chart) = revEx V' :=
        N3_2.readLeft_eq hUR'_spec h2s ⟨hre_h.1, hre_h.2.1, hre_h.2.2, rfl⟩
      have hrev_inv : revEx (revEx V') = V' := by
        unfold revEx
        rw [N3_2.rev_map hK hr N17_2Rev.continuous_exchange.continuousOn, rev_rev_curve,
          N17_2Chart.map_map hK hK hV'h.2.2 N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
            N17_2Rev.continuous_exchange.continuousOn]
        have he : exchange ∘ exchange = id := funext N3_2.exchange_exchange; rw [he, N61_1.map_id_curve]
      have hto_eq : toVL (compositeTransport ((U_L, U_R), revEx V')).rev = V' := by
        simp only [toVL, hrr, hrl, hrev_inv]
      have hVr_s : (compositeTransport ((U_L, U_R), revEx V')).rev.rev.Simple := hVr_eq ▸ h1s
      have hVr_h : halfChord (compositeTransport ((U_L, U_R), revEx V')).rev.rev := by
        rw [hVr_eq]; exact ⟨by rw [h1st, h2_h.1, hq1_sc.1.2.1], by rw [h1fn, h2_h.2.1, hq1_sc.1.2.2], by
          rw [N17_2Chart.map_eq hK h2_h.2.2 hq1_pc, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact hq1_maps (h2_h.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
      -- `V.rev = (revEx V').map (q1 ∘ q2)` avoids `M.openTrace`, avoids `s.ray`, and lies in `closure (onSphere (incident M s.opp.sign).dom)`!
      have hVr_map : (compositeTransport ((U_L, U_R), revEx V')).rev.rev = (revEx V').map (q1.chart ∘ q2.chart) := by
        rw [hVr_eq, N17_2Chart.map_map hK hK hre_h.2.2 hq2_pc hq2_maps hq1_pc]
      have hre_disj_c : Disjoint (revEx V').trace c.openTrace := by
        refine disjoint_left.2 fun p hpV hpc => ?_
        have hp_tr : exchange p ∈ V'.trace := by
          rw [revEx, N17_2Chart.map_eq hK hr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw] at hpV
          obtain ⟨t, ht⟩ := hpV
          rw [← ht, N3_2.exchange_exchange]
          exact N3_2.trace_rev_subset (N9_8.isClosed_trace V') (Subset.refl _) (N17_2Chart.rep_mem_trace _ t)
        have hpc_M' : exchange p ∈ M'.openTrace := by
          rw [hM'op, openTrace_rev_curve hcs]; exact ⟨p, hpc, rfl⟩
        exact disjoint_left.1 hV'disj hp_tr hpc_M'
      have hq12_i : InjOn (q1.chart ∘ q2.chart) (closure half) := fun a ha b hb hab =>
        hq2_pi ha hb (hq1_pi (hq2_maps ha) (hq2_maps hb) hab)
      have hVr_disjM : Disjoint (compositeTransport ((U_L, U_R), revEx V')).rev.rev.trace M.openTrace := by
        obtain ⟨-, -, -, hop_M⟩ := map_ends_and_openTrace hK hch.2.2 (hq1_pc.comp hq2_pc hq2_maps) hq12_i hcs
        rw [hVr_map, hop_M, N17_2Chart.map_eq hK hre_h.2.2 (hq1_pc.comp hq2_pc hq2_maps), N4_1.trace_ofRaw]
        refine disjoint_left.2 ?_
        rintro _ ⟨t, rfl⟩ ⟨w, hwc, hwe⟩
        have hpt := hq12_i (hre_h.2.2 (N17_2Chart.rep_mem_trace _ t)) (hch.2.2 (openTrace_subset_trace c hwc)) hwe.symm
        exact disjoint_left.1 hre_disj_c (hpt ▸ N17_2Chart.rep_mem_trace _ t) hwc
      -- `V.rev` avoids `s.ray` and lies in `closure (onSphere (incident M s.opp.sign).dom)`!
      -- Notice: `revEx V'` avoids `s.ray` (since `V'` avoids `s.opp.ray`!), AND `q1 ∘ q2` maps `closure half \ s.physicalRay`
      -- into `closure (q1 '' q2.dom) \ s.physicalRay`?
      -- Check BOTH sides:
      --   * For `s = .right` (`V_L`): `V'` avoids `.left.ray`, so `revEx V'` avoids `.right.ray`. Under `q2`, `q2` maps `.right.physicalRay` to `UR'.openTrace`, and `q1` maps `UR'.openTrace` to `U_R.openTrace`, and `q1 ∘ q2` maps `half` into `half` and `.left.physicalRay` to `U_L.openTrace` (disjoint from `.right.ray`!)! So `V_L.rev` avoids `.right.ray`!
      --   * For `s = .left` (`V_R`): `V'` avoids `.right.ray`, so `revEx V'` avoids `.left.ray`. Under `q1 ∘ q2`, `.right.physicalRay` maps to `U_R.openTrace` (disjoint from `.left.ray`!) and `half` maps to `half`! So `V_R.rev` avoids `.left.ray`!
      have hre_f : Disjoint (revEx V').realTrace s.ray := disjoint_left.2 fun x hx hxr => by
        change realPt x ∈ (revEx V').trace at hx
        have hex_in : exchange (realPt x) ∈ V'.trace := by
          rw [revEx, N17_2Chart.map_eq hK hr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw] at hx
          obtain ⟨t, ht⟩ := hx; rw [← ht, N3_2.exchange_exchange]
          exact N3_2.trace_rev_subset (N9_8.isClosed_trace V') (Subset.refl _) (N17_2Chart.rep_mem_trace _ t)
        have hex_ray : exchange (realPt x) ∈ s.opp.physicalRay := by
          rw [← exchange_physicalRay s]; exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
        obtain ⟨y, hy, hye⟩ := hex_ray
        exact disjoint_left.1 hV'f (hye ▸ hex_in) hy
      have hVr_f : Disjoint (compositeTransport ((U_L, U_R), revEx V')).rev.rev.realTrace s.ray := disjoint_left.2 fun x hx hxr => by
        change realPt x ∈ (compositeTransport ((U_L, U_R), revEx V')).rev.rev.trace at hx
        rw [hVr_map, N17_2Chart.map_eq hK hre_h.2.2 (hq1_pc.comp hq2_pc hq2_maps), N4_1.trace_ofRaw] at hx
        obtain ⟨t, ht⟩ := hx
        set z := (revEx V').rep t
        have hz_cl : z ∈ closure half := hre_h.2.2 (N17_2Chart.rep_mem_trace _ t)
        have hq12_sc : StripChart (q1.chart ∘ q2.chart) (q1.chart '' onSphere q2.dom) (pt 0) pole := by
          have h := N17_2Comp.stripChart_comp (ChartChoice.pole_not_mem hq1_sc) hq1_sc hq2_sc
            (fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
          simpa [hq1_sc.1.2.1, hq1_sc.1.2.2] using h
        rcases mem_closure_half_cases hz_cl with hzh | h0 | h1 | hL | hR
        · obtain ⟨w, hwH, hwe⟩ : (q1.chart ∘ q2.chart) z ∈ half := by
            obtain ⟨_, ⟨p, hp, rfl⟩, hpe⟩ := ⟨(q1.chart ∘ q2.chart) z, hq12_sc.1.1.1.2.2.1.mapsTo hzh, rfl⟩
            have hp_h := N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 (by obtain ⟨w, hw, rfl⟩ := hp; exact hw)).1
            obtain ⟨w, hw, hwe⟩ := hq1_sc.1.1.1.2.2.1.mapsTo hp_h
            exact hpe ▸ hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1
          have := OnePoint.coe_injective (ht.symm.trans hwe); rw [← this] at hwH; simp [QuantumZipper.H] at hwH
        · rw [h0, hq12_sc.1.2.1] at ht; have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using ht.symm)
          rw [this] at hxr; simp [Side.ray] at hxr
        · rw [h1, hq12_sc.1.2.2] at ht; exact OnePoint.coe_ne_infty _ ht.symm
        · -- `z ∈ .left.physicalRay`, so `(q1 ∘ q2) z ∈ U_L.openTrace`!
          have hUL_in : realPt x ∈ U_L.openTrace := by
            have hb1 : bank q1.chart .left = U_L.openTrace := by have hb := hq1_bank; rwa [hq1_side] at hb
            have hq2z : q2.chart z ∈ Side.left.physicalRay := hq2_base ▸ ⟨z, hL, rfl⟩
            exact ht ▸ hb1 ▸ ⟨q2.chart z, hq2z, rfl⟩
          cases s with
          | right => exact disjoint_left.1 hULf (openTrace_subset_trace U_L hUL_in) hxr
          | left => obtain ⟨y, hyL, rfl⟩ := hL; exact disjoint_left.1 hre_f (N17_2Chart.rep_mem_trace _ t) hyL
        · -- `z ∈ .right.physicalRay`, so `(q1 ∘ q2) z ∈ U_R.openTrace`!
          have hUR_in : realPt x ∈ U_R.openTrace := by
            have hb2 : bank q2.chart .right = UR'.openTrace := by have hb := hq2_bank; rwa [hq2_side] at hb
            obtain ⟨-, -, -, hop1⟩ := map_ends_and_openTrace hK hUR'h.2.2 hq1_pc hq1_pi hUR's
            exact ht ▸ hUR_eq ▸ hop1 ▸ ⟨q2.chart z, hb2 ▸ ⟨z, hR, rfl⟩, rfl⟩
          cases s with
          | left => exact disjoint_left.1 hURf (openTrace_subset_trace U_R hUR_in) hxr
          | right => obtain ⟨y, hyR, rfl⟩ := hR; exact disjoint_left.1 hre_f (N17_2Chart.rep_mem_trace _ t) hyR
      -- Finally `V.rev.trace ⊆ closure (onSphere (incident M s.opp.sign).dom)`!
      -- Notice: `exchange '' onSphere (incident M' s.sign).dom = onSphere (incident c s.opp.sign).dom`,
      -- and `(q1 ∘ q2) '' onSphere (incident c s.opp.sign).dom ⊆ onSphere (incident M s.opp.sign).dom`!
      have hVr_sub_dom : (compositeTransport ((U_L, U_R), revEx V')).rev.rev.trace ⊆
          closure (onSphere (incident M s.opp.sign).dom) := by
        set qM' := incident M' s.sign
        set qM_opp := incident M s.opp.sign
        obtain ⟨-, hqM', hqM'_side, hqM'_f, hqM'_l, -, -, hqM'_base, hqM'_bank⟩ := incident_side_of_free hM's hM'h (hM'f s)
        obtain ⟨-, hqMo, hqMo_side, hqMo_f, hqMo_l, -, -, hqMo_base, hqMo_bank⟩ := incident_side_of_free hMs hMh (by cases s <;> [exact hM_free_both.2; exact hM_free_both.1])
        have hdom_sub_Mo : (q1.chart ∘ q2.chart) '' (exchange '' onSphere qM'.dom) ⊆ onSphere qM_opp.dom := by
          -- First note `exchange '' onSphere qM'.dom = onSphere (incident c s.opp.sign).dom` via `isBetween_of_exchange` + `isBetween_unique`!
          have hc_f_any : ∀ d : Side, Disjoint c.realTrace d.ray := fun d => disjoint_left.2 fun x hx hxr => by
            cases d with
            | left => exact disjoint_left.1 hcfL hx ⟨x, hxr, rfl⟩
            | right => exact disjoint_left.1 hcfR hx ⟨x, hxr, rfl⟩
          set qc_opp := incident c s.opp.sign
          obtain ⟨-, hqco, hqco_side, hqco_f, hqco_l, -, -, hqco_base, hqco_bank⟩ := incident_side_of_free hcs hch (hc_f_any s.opp)
          have hqM'_sc : StripChart qM'.chart (onSphere qM'.dom) (pt 0) pole := by
            have := hqM'.2.2.2.2.1; rwa [hqM'_f, hqM'_l, hM'h.1, hM'h.2.1] at this
          have hqco_sc : StripChart qc_opp.chart (onSphere qc_opp.dom) (pt 0) pole := by
            have := hqco.2.2.2.2.1; rwa [hqco_f, hqco_l, hch.1, hch.2.1] at this
          have hqM'_sub : onSphere qM'.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hqM' hw).1
          have hal_s : ∀ d : Side, (alongRay d).Simple := fun d => by
            rw [N14_1.alongRay_eq]; exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw d)
          have hal_h : ∀ d : Side, halfChord (alongRay d) := fun d =>
            ⟨alongRay_start d, alongRay_finish d, by
              rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
              rintro z ((rfl | rfl) | ⟨r, -, rfl⟩)
              · exact N6_6.pt_zero_mem_closure_half
              · exact N17_2Chart.pole_mem
              · exact N9_8.realPt_mem_closure_half r⟩
          have hex_eq_c : exchange '' onSphere qM'.dom = onSphere qc_opp.dom := by
            have hM'ex : M'.rev.map exchange = c := hrev_invol
            have hal_ex : ∀ d : Side, ((alongRay d).rev.map exchange).openTrace = (alongRay d.opp).openTrace := fun d => by
              have hr_al := N3_2.trace_rev_subset isClosed_closure (hal_h d).2.2
              obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hr_al N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve (hal_s d))
              rw [hop, openTrace_rev_curve (hal_s d), alongRay_openTrace, alongRay_openTrace, exchange_physicalRay d]
            have hal_st : ∀ d : Side, ((alongRay d).rev.map exchange).start = pt 0 := fun d => by
              have hr_al := N3_2.trace_rev_subset isClosed_closure (hal_h d).2.2
              obtain ⟨-, hst, -, -⟩ := map_ends_and_openTrace hK hr_al N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve (hal_s d))
              rw [hst, start_rev_curve, alongRay_finish, exchange_pole]
            have hal_fn : ∀ d : Side, ((alongRay d).rev.map exchange).finish = pole := fun d => by
              have hr_al := N3_2.trace_rev_subset isClosed_closure (hal_h d).2.2
              obtain ⟨-, -, hfn, -⟩ := map_ends_and_openTrace hK hr_al N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve (hal_s d))
              rw [hfn, finish_rev_curve, alongRay_start, exchange_pt_zero]
            cases s with
            | right =>
              have hB0 : IsBetween M' (alongRay .right) (onSphere qM'.dom) qM'.chart :=
                ⟨by rw [hM'h.1, hM'h.2.1]; exact hqM'_sc, (alongRay_start .right).trans hM'h.1.symm,
                 (alongRay_finish .right).trans hM'h.2.1.symm, hqM'_bank, by rw [alongRay_openTrace]; exact hqM'_base⟩
              have hB1 := isBetween_of_exchange hM's hM'h (hal_s .right) (hal_h .right) hqM'_sub hB0
              have hB1' : IsBetween (alongRay .left) c (exchange '' onSphere qM'.dom) (exchange ∘ qM'.chart ∘ exchange) :=
                ⟨by have := hB1.1; rwa [hal_st .right, hal_fn .right, ← alongRay_start .left, ← alongRay_finish .left] at this,
                 hch.1.trans (alongRay_start .left).symm, hch.2.1.trans (alongRay_finish .left).symm,
                 by rw [← hal_ex .right]; exact hB1.2.2.2.1, by rw [← hM'ex]; exact hB1.2.2.2.2⟩
              have hB2 : IsBetween (alongRay .left) c (onSphere qc_opp.dom) qc_opp.chart :=
                ⟨by rw [alongRay_start, alongRay_finish]; exact hqco_sc, hch.1.trans (alongRay_start .left).symm,
                 hch.2.1.trans (alongRay_finish .left).symm, by rw [alongRay_openTrace]; exact hqco_base, hqco_bank⟩
              exact isBetween_unique (alongRay_start .left) (alongRay_finish .left) hB2 hB1'
            | left =>
              have hB0 : IsBetween (alongRay .left) M' (onSphere qM'.dom) qM'.chart :=
                ⟨by rw [alongRay_start, alongRay_finish]; exact hqM'_sc, hM'h.1.trans (alongRay_start .left).symm,
                 hM'h.2.1.trans (alongRay_finish .left).symm, by rw [alongRay_openTrace]; exact hqM'_base, hqM'_bank⟩
              have hB1 := isBetween_of_exchange (hal_s .left) (hal_h .left) hM's hM'h hqM'_sub hB0
              have hB1' : IsBetween c (alongRay .right) (exchange '' onSphere qM'.dom) (exchange ∘ qM'.chart ∘ exchange) :=
                ⟨by have := hB1.1; rwa [hM'ex] at this, (alongRay_start .right).trans hch.1.symm,
                 (alongRay_finish .right).trans hch.2.1.symm, by rw [← hM'ex]; exact hB1.2.2.2.1,
                 by rw [← hal_ex .left]; exact hB1.2.2.2.2⟩
              have hB2 : IsBetween c (alongRay .right) (onSphere qc_opp.dom) qc_opp.chart :=
                ⟨by rw [hch.1, hch.2.1]; exact hqco_sc, (alongRay_start .right).trans hch.1.symm,
                 (alongRay_finish .right).trans hch.2.1.symm, hqco_bank, by rw [alongRay_openTrace]; exact hqco_base⟩
              exact isBetween_unique hch.1 hch.2.1 hB2 hB1'
          rw [hex_eq_c, Set.image_comp]
          -- `M₁` avoids both rays (since `c.openTrace ⊆ half` → `M₁.openTrace ⊆ onSphere q2.dom ⊆ half`)!
          have hM1_free_both : Disjoint M₁.realTrace Side.left.ray ∧ Disjoint M₁.realTrace Side.right.ray := by
            have hc_open_half : c.openTrace ⊆ half := fun p hp => by
              rcases mem_closure_half_cases (hch.2.2 (openTrace_subset_trace c hp)) with hph | h0 | h1 | hL | hR
              · exact hph
              · exfalso; subst h0; obtain ⟨t, ht, htr⟩ := hp
                exact (ne_of_gt ht.1) (congrArg Subtype.val (N7_1C.injective_rep hcs (show c.rep t = c.rep 0 by rw [N7_1C.rep_zero]; exact htr.trans hch.1.symm)))
              · exfalso; subst h1; obtain ⟨t, ht, htr⟩ := hp
                exact (ne_of_lt ht.2) (congrArg Subtype.val (N7_1C.injective_rep hcs (show c.rep t = c.rep 1 by rw [N7_1C.rep_one]; exact htr.trans hch.2.1.symm)))
              · exact absurd hL (fun h => disjoint_left.1 hcfL (openTrace_subset_trace c hp) h)
              · exact absurd hR (fun h => disjoint_left.1 hcfR (openTrace_subset_trace c hp) h)
            have hM1_open_half : M₁.openTrace ⊆ half := by
              obtain ⟨-, -, -, hop2⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2_pi hcs
              rw [hop2]; rintro _ ⟨p, hp, rfl⟩
              obtain ⟨w, hw, hwe⟩ := hq2_sc.1.1.1.2.2.1.mapsTo (hc_open_half hp)
              exact hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
            have hd : ∀ d : Side, Disjoint M₁.realTrace d.ray := fun d => disjoint_left.2 fun x hx hxr => by
              change realPt x ∈ M₁.trace at hx
              have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
                have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0); rw [this] at hxr; simp [Side.ray] at hxr
              have hx_op : realPt x ∈ M₁.openTrace := by
                rw [trace_eq_ends_union_openTrace, hM₁h.1, hM₁h.2.1] at hx
                rcases hx with (h0 | h1) | ho
                · exact absurd h0 hx_ne0
                · exact absurd h1 (OnePoint.coe_ne_infty _)
                · exact ho
              obtain ⟨w, hwH, hwe⟩ := hM1_open_half hx_op
              have := OnePoint.coe_injective hwe; rw [← this] at hwH; simp [QuantumZipper.H] at hwH
            exact ⟨hd .left, hd .right⟩
          cases s with
          | right =>
            -- `q2` pushes `onSphere (incident c (-1)).dom` ONTO `onSphere (incident M₁ (-1)).dom`, then `composite_domain_subset_left_pocket` pushes into `onSphere (incident M (-1)).dom`!
            have hq2_dom_sub : onSphere q2.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
            obtain ⟨-, -, -, a₀, ha₀, heq₀⟩ := stripChart_incident_push_dil hq2_sc hq2_dom_sub hq2_base hcs hch (hc_f_any .left)
            have hq2_img : q2.chart '' onSphere qc_opp.dom = onSphere (incident M₁ (-1)).dom := by
              obtain ⟨-, hqM1L, -, hqM1L_f, hqM1L_l, -, -, -, -⟩ := incident_side_of_free hM₁s hM₁h hM1_free_both.1
              have hqM1L_sc : StripChart (incident M₁ (-1)).chart (onSphere (incident M₁ (-1)).dom) (pt 0) pole := by
                have := hqM1L.2.2.2.2.1; rwa [hqM1L_f, hqM1L_l, hM₁h.1, hM₁h.2.1] at this
              rw [← hqco_sc.1.1.1.2.2.1.image_eq, ← Set.image_comp, ← hqM1L_sc.1.1.1.2.2.1.image_eq]
              ext p; constructor
              · rintro ⟨z, hz, rfl⟩
                rw [heq₀ (subset_closure hz)]
                have hz_dil : dilation a₀ z ∈ half := by
                  obtain ⟨w, hw, rfl⟩ := hz
                  have : dilation a₀ (pt w) = pt ((a₀ : ℂ) * w) := rfl
                  rw [this]; exact N17_2Chart.mem_half.2 (by
                    change 0 < ((a₀ : ℂ) * w).im; simp [Complex.mul_im, mul_pos ha₀ hw])
                exact ⟨dilation a₀ z, hz_dil, rfl⟩
              · rintro ⟨w, hw, rfl⟩
                have hw_d : dilation a₀⁻¹ w ∈ half := by
                  obtain ⟨z, hz, rfl⟩ := hw
                  have : dilation a₀⁻¹ (pt z) = pt ((a₀⁻¹ : ℂ) * z) := rfl
                  rw [this]; exact N17_2Chart.mem_half.2 (by
                    change 0 < ((a₀⁻¹ : ℂ) * z).im; simp [Complex.mul_im, mul_pos (inv_pos.2 ha₀) hz])
                refine ⟨dilation a₀⁻¹ w, hw_d, ?_⟩
                rw [heq₀ (subset_closure hw_d)]; congr 1
                cases w with
                | infty => exact absurd hw N17_2Comp.pole_not_mem_half
                | coe z =>
                  simp only [dilation, atInfinity, OnePoint.map, OnePoint.coe_eq_coe]
                  change ((a₀ : ℂ) * ((a₀⁻¹ : ℂ) * z)) = z
                  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha₀.ne', Complex.ofReal_one, one_mul]
            rw [hq2_img]
            exact composite_domain_subset_left_pocket hULs hULh hULf hM₁s hM₁h hM1_free_both.1 hM_eq1 hMs hMh hM_free_both.1
          | left =>
            -- `composite_domain_subset_right_pocket` pushes `onSphere (incident c 1).dom` into `onSphere (incident M₁ 1).dom`, then `q1` pushes ONTO `onSphere (incident M 1).dom`!
            have hstep1 : q2.chart '' onSphere qc_opp.dom ⊆ onSphere (incident M₁ 1).dom :=
              composite_domain_subset_right_pocket hUR's hUR'h hUR'f hcs hch (hc_f_any .right) rfl hM₁s hM₁h hM1_free_both.2
            have hq1_dom_sub : onSphere q1.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1
            obtain ⟨-, -, -, a₀, ha₀, heq₀⟩ := stripChart_incident_push_dil hq1_sc hq1_dom_sub hq1_base hM₁s hM₁h hM1_free_both.2
            have hq1_img : q1.chart '' onSphere (incident M₁ 1).dom = onSphere (incident M 1).dom := by
              obtain ⟨-, hqM1R, -, hqM1R_f, hqM1R_l, -, -, -, -⟩ := incident_side_of_free hM₁s hM₁h hM1_free_both.2
              obtain ⟨-, hqMR, -, hqMR_f, hqMR_l, -, -, -, -⟩ := incident_side_of_free hMs hMh hM_free_both.2
              have hqM1R_sc : StripChart (incident M₁ 1).chart (onSphere (incident M₁ 1).dom) (pt 0) pole := by
                have := hqM1R.2.2.2.2.1; rwa [hqM1R_f, hqM1R_l, hM₁h.1, hM₁h.2.1] at this
              have hqMR_sc : StripChart (incident M 1).chart (onSphere (incident M 1).dom) (pt 0) pole := by
                have := hqMR.2.2.2.2.1; rwa [hqMR_f, hqMR_l, hMh.1, hMh.2.1] at this
              rw [← hqM1R_sc.1.1.1.2.2.1.image_eq, ← Set.image_comp, ← hqMR_sc.1.1.1.2.2.1.image_eq]
              ext p; constructor
              · rintro ⟨z, hz, rfl⟩
                rw [show M = M₁.map q1.chart from hM_eq1, heq₀ (subset_closure hz)]
                have hz_dil : dilation a₀ z ∈ half := by
                  obtain ⟨w, hw, rfl⟩ := hz
                  have : dilation a₀ (pt w) = pt ((a₀ : ℂ) * w) := rfl
                  rw [this]; exact N17_2Chart.mem_half.2 (by
                    change 0 < ((a₀ : ℂ) * w).im; simp [Complex.mul_im, mul_pos ha₀ hw])
                exact ⟨dilation a₀ z, hz_dil, rfl⟩
              · rintro ⟨w, hw, rfl⟩
                have hw_d : dilation a₀⁻¹ w ∈ half := by
                  obtain ⟨z, hz, rfl⟩ := hw
                  have : dilation a₀⁻¹ (pt z) = pt ((a₀⁻¹ : ℂ) * z) := rfl
                  rw [this]; exact N17_2Chart.mem_half.2 (by
                    change 0 < ((a₀⁻¹ : ℂ) * z).im; simp [Complex.mul_im, mul_pos (inv_pos.2 ha₀) hz])
                refine ⟨dilation a₀⁻¹ w, hw_d, ?_⟩
                rw [show M = M₁.map q1.chart from hM_eq1, heq₀ (subset_closure hw_d)]; congr 1
                cases w with
                | infty => exact absurd hw N17_2Comp.pole_not_mem_half
                | coe z =>
                  simp only [dilation, atInfinity, OnePoint.map, OnePoint.coe_eq_coe]
                  change ((a₀ : ℂ) * ((a₀⁻¹ : ℂ) * z)) = z
                  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha₀.ne', Complex.ofReal_one, one_mul]
            exact (Set.image_mono hstep1).trans (le_of_eq hq1_img)
        have hre_sub_cl : (revEx V').trace ⊆ closure (exchange '' onSphere qM'.dom) := by
          rw [revEx, N17_2Chart.map_eq hK hr N17_2Rev.continuous_exchange.continuousOn, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩
          have ht_in : V'.rev.rep t ∈ closure (onSphere qM'.dom) :=
            hV'sub (N3_2.trace_rev_subset (N9_8.isClosed_trace V') (Subset.refl _) (N17_2Chart.rep_mem_trace _ t))
          exact image_closure_subset_closure_image N17_2Rev.continuous_exchange.continuousOn
            ⟨_, ht_in, hV'h.2.2 (N3_2.trace_rev_subset (N9_8.isClosed_trace V') (Subset.refl _) (N17_2Chart.rep_mem_trace _ t)), rfl⟩
        rw [hVr_map, N17_2Chart.map_eq hK hre_h.2.2 (hq1_pc.comp hq2_pc hq2_maps), N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩
        have ht_cl := hre_sub_cl (N17_2Chart.rep_mem_trace _ t)
        exact (closure_mono hdom_sub_Mo) ((image_closure_subset_closure_image (hq1_pc.comp hq2_pc hq2_maps))
          ⟨_, ht_cl, hre_h.2.2 (N17_2Chart.rep_mem_trace _ t), rfl⟩)
      exact ⟨hto_eq, by rw [← rev_rev_curve (compositeTransport ((U_L, U_R), revEx V')).rev]; exact simple_rev_curve hVr_s,
        hVr_h, hVr_f, hVr_disjM, hVr_sub_dom⟩
    -- Combine `hdownL_eq`, `hdownR_eq`, and `hV_roundtrip` to finish `hM_push`!
    have hct_m : Measurable (fun V' : Curve => (compositeTransport ((U_L, U_R), revEx V')).rev) :=
      N17_2Rev.continuous_rev.measurable.comp
        (measurable_compositeTransport.comp (measurable_const.prodMk measurable_revEx))
    have hgood_side : ∀ (s : Side),
        ∀ᵐ V' ∂(bufferedWalks k s (p2t.wall s) M').map Prod.fst,
          V'.Simple ∧ halfChord V' ∧ Disjoint V'.realTrace s.opp.ray ∧
          Disjoint V'.trace M'.openTrace ∧ V'.trace ⊆ closure (onSphere (incident M' s.sign).dom) := fun s => by
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace s.opp.ray} := by
        have he : {c : Curve | Disjoint c.realTrace s.opp.ray} = {c | Disjoint c.trace s.opp.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
        rw [he]; exact measurableSet_disjoint_ray s.opp
      have hm_disjM' : MeasurableSet {c : Curve | Disjoint c.trace M'.openTrace} := by
        have hrep : M'.openTrace = (fun u : unitInterval => M'.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
          have hr := N17_2Chart.ofRaw_rep M'; conv_lhs => rw [← hr]; exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hM's)
        rw [hrep]; exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
      have hm_sub : MeasurableSet {c : Curve | c.trace ⊆ closure (onSphere (incident M' s.sign).dom)} :=
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
      rw [Measure.ae_map_iff measurable_fst.aemeasurable
        (N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj.inter (hm_disjM'.inter hm_sub))))]
      have hch := bufferedWalks_characterization hk (hp2t_v.1 s) h73 hM's hM'h (hM'f s)
      filter_upwards [hch.2.1, hch.2.2.1] with W hsafe hprops
      exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, (Set.disjoint_union_left.1 hsafe.2.2.2.2.1).1, hsafe.2.2.2.2.2.1⟩
    have hmap_toVL : (downWalkCode k hk.1 .left (p.wall .left) M U_L).map toVL =
        (bufferedWalks k .right (p2t.wall .right) M').map Prod.fst := by
      rw [hdownL_eq, Measure.map_map htoV_m hct_m]
      rw [Measure.map_congr ((hgood_side .right).mono fun V' h => (hV_roundtrip .right V' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1), Measure.map_id]
    have hmap_toVR : (downWalkCode k hk.1 .right (p.wall .right) M U_R).map toVR =
        (bufferedWalks k .left (p2t.wall .left) M').map Prod.fst := by
      rw [hdownR_eq, Measure.map_map htoV_m hct_m]
      rw [Measure.map_congr ((hgood_side .left).mono fun V' h => (hV_roundtrip .left V' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1), Measure.map_id]
    have hmeas_V : ∀ (s : Side), MeasurableSet {V : Curve |
        (compositeTransport ((U_L, U_R), revEx (toVL V))).rev = V ∧
        V.Simple ∧ halfChord V.rev ∧ Disjoint V.rev.realTrace s.ray ∧
        Disjoint V.rev.trace M.openTrace ∧ V.rev.trace ⊆ closure (onSphere (incident M s.opp.sign).dom) ∧
        (toVL V).Simple ∧ halfChord (toVL V) ∧ Disjoint (toVL V).realTrace s.opp.ray ∧
        Disjoint (toVL V).trace M'.openTrace ∧ (toVL V).trace ⊆ closure (onSphere (incident M' s.sign).dom)} := fun s => by
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disj : ∀ d : Side, MeasurableSet {c : Curve | Disjoint c.realTrace d.ray} := fun d => by
        have he : {c : Curve | Disjoint c.realTrace d.ray} = {c | Disjoint c.trace d.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
        rw [he]; exact measurableSet_disjoint_ray d
      have hm_disjM : MeasurableSet {c : Curve | Disjoint c.trace M.openTrace} := by
        have hrep : M.openTrace = (fun u : unitInterval => M.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
          have hr := N17_2Chart.ofRaw_rep M; conv_lhs => rw [← hr]; exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hMs)
        rw [hrep]; exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
      have hm_disjM' : MeasurableSet {c : Curve | Disjoint c.trace M'.openTrace} := by
        have hrep : M'.openTrace = (fun u : unitInterval => M'.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
          have hr := N17_2Chart.ofRaw_rep M'; conv_lhs => rw [← hr]; exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hM's)
        rw [hrep]; exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
      exact (measurableSet_eq_fun (hct_m.comp htoV_m) measurable_id).inter
        (N4_5I.measurableSet_simple.inter
          (((hm_hc.inter ((hm_disj s).inter (hm_disjM.inter (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet))).preimage
            N17_2Rev.continuous_rev.measurable).inter
            ((N4_5I.measurableSet_simple.inter (hm_hc.inter ((hm_disj s.opp).inter
              (hm_disjM'.inter (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)))).preimage htoV_m)))
    have hae_VL : ∀ᵐ V_L ∂downWalkCode k hk.1 .left (p.wall .left) M U_L,
        (compositeTransport ((U_L, U_R), revEx (toVL V_L))).rev = V_L ∧
        V_L.Simple ∧ halfChord V_L.rev ∧ Disjoint V_L.rev.realTrace Side.right.ray ∧
        Disjoint V_L.rev.trace M.openTrace ∧ V_L.rev.trace ⊆ closure (onSphere (incident M (-1)).dom) ∧
        (toVL V_L).Simple ∧ halfChord (toVL V_L) ∧ Disjoint (toVL V_L).realTrace Side.left.ray ∧
        Disjoint (toVL V_L).trace M'.openTrace ∧ (toVL V_L).trace ⊆ closure (onSphere (incident M' 1).dom) := by
      rw [hdownL_eq, Measure.ae_map_iff hct_m.aemeasurable (hmeas_V .right)]
      filter_upwards [hgood_side .right] with V' ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨hto, hVs, hVrh, hVrf, hVrM, hVrsub⟩ := hV_roundtrip .right V' h1 h2 h3 h4 h5
      exact ⟨by rw [hto], hVs, hVrh, hVrf, hVrM, hVrsub, hto.symm ▸ h1, hto.symm ▸ h2, hto.symm ▸ h3, hto.symm ▸ h4, hto.symm ▸ h5⟩
    have hae_VR : ∀ᵐ V_R ∂downWalkCode k hk.1 .right (p.wall .right) M U_R,
        (compositeTransport ((U_L, U_R), revEx (toVR V_R))).rev = V_R ∧
        V_R.Simple ∧ halfChord V_R.rev ∧ Disjoint V_R.rev.realTrace Side.left.ray ∧
        Disjoint V_R.rev.trace M.openTrace ∧ V_R.rev.trace ⊆ closure (onSphere (incident M 1).dom) ∧
        (toVR V_R).Simple ∧ halfChord (toVR V_R) ∧ Disjoint (toVR V_R).realTrace Side.right.ray ∧
        Disjoint (toVR V_R).trace M'.openTrace ∧ (toVR V_R).trace ⊆ closure (onSphere (incident M' (-1)).dom) := by
      rw [hdownR_eq, Measure.ae_map_iff hct_m.aemeasurable (hmeas_V .left)]
      filter_upwards [hgood_side .left] with V' ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨hto, hVs, hVrh, hVrf, hVrM, hVrsub⟩ := hV_roundtrip .left V' h1 h2 h3 h4 h5
      exact ⟨by rw [hto], hVs, hVrh, hVrf, hVrM, hVrsub, hto.symm ▸ h1, hto.symm ▸ h2, hto.symm ▸ h3, hto.symm ▸ h4, hto.symm ▸ h5⟩
    exact ⟨htoM2_eq, hcomp_inv, hM's, hM'h, hM'f .left, hM'f .right, hmap_toVL, hmap_toVR, hae_VL, hae_VR,
      hMs, hMh, hM_free_both.1, hM_free_both.2⟩
  -- 2. Deduce `Given K' Prod.fst Prod.snd (fun M' => (up_R M').prod (up_L M'))`!
  have hK'_given : Given K' Prod.fst Prod.snd (fun M' =>
      ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst).prod
        ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst)) := by
    have hK_aem : AEMeasurable (fun M' =>
        ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst).prod
          ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst)) (K'.map Prod.fst) := by
      refine (Measure.measurable_prod.comp
        (((measurable_upWalkCode hk.1 .right hsamp).comp (measurable_const (a := p2t.wall .right) |>.prodMk measurable_id)).prodMk
          ((measurable_upWalkCode hk.1 .left hsamp).comp (measurable_const (a := p2t.wall .left) |>.prodMk measurable_id)))).aemeasurable.congr ?_
      rw [hK'_fst]
      filter_upwards [hmid₂t] with M' ⟨hM'h, hM's, hav⟩
      have hMfL : Disjoint M'.realTrace Side.left.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .left (Or.inl hp2t_one)) hx ⟨x, hxr, rfl⟩
      have hMfR : Disjoint M'.realTrace Side.right.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right (Or.inl hp2t_one)) hx ⟨x, hxr, rfl⟩
      rw [upWalkCode_eq hk (hp2t_v.1 .right) h73 hM's hM'h hMfR,
        upWalkCode_eq hk (hp2t_v.1 .left) h73 hM's hM'h hMfL]
    have hK_prob : ∀ᵐ M' ∂K'.map Prod.fst,
        IsProbabilityMeasure (((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst).prod
          ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst)) := by
      rw [hK'_fst]
      filter_upwards [hmid₂t] with M' ⟨hM'h, hM's, hav⟩
      have hMfL : Disjoint M'.realTrace Side.left.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .left (Or.inl hp2t_one)) hx ⟨x, hxr, rfl⟩
      have hMfR : Disjoint M'.realTrace Side.right.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right (Or.inl hp2t_one)) hx ⟨x, hxr, rfl⟩
      haveI := (bufferedWalks_characterization hk (hp2t_v.1 .right) h73 hM's hM'h hMfR).1
      haveI := (bufferedWalks_characterization hk (hp2t_v.1 .left) h73 hM's hM'h hMfL).1
      haveI : IsProbabilityMeasure ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
      haveI : IsProbabilityMeasure ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
      infer_instance
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hK_aem, hK_prob, fun S B hS hB => ?_⟩
    have hE_m : MeasurableSet {mvv : Curve × (Curve × Curve) | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B} :=
      ((htoM2_m.comp measurable_fst) hS).inter
        (((htoV_m.comp (measurable_fst.comp measurable_snd)).prodMk (htoV_m.comp (measurable_snd.comp measurable_snd))) hB)
    have h1 : K' {q | q.1 ∈ S ∧ q.2 ∈ B} = K_up uu {mvv | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B} := by
      rw [Measure.map_apply ((htoM2_m.comp measurable_fst).prodMk
        ((htoV_m.comp (measurable_fst.comp measurable_snd)).prodMk (htoV_m.comp (measurable_snd.comp measurable_snd))))
        ((measurable_fst hS).inter (measurable_snd hB))]
      rfl
    rw [h1, Measure.compProd_apply hE_m]
    have h2 : ∫⁻ M, K₂ (M, uu) (Prod.mk M ⁻¹' {mvv | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B}) ∂κ_M2 uu =
        ∫⁻ M in toM2 ⁻¹' S,
          (((bufferedWalks k .right (p2t.wall .right) (toM2 M)).map Prod.fst).prod
            ((bufferedWalks k .left (p2t.wall .left) (toM2 M)).map Prod.fst)) B ∂κ_M2 uu := by
      rw [← lintegral_indicator (htoM2_m hS), hκU, inChart]
      have hm_lhs : Measurable (fun M : Curve => K₂ (M, uu) (Prod.mk M ⁻¹' {mvv | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B})) := by
        have heq' : (fun M : Curve => K₂ (M, uu) (Prod.mk M ⁻¹' {mvv | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B})) =
            fun M => ∫⁻ vv, ({mvv : Curve × (Curve × Curve) | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B}).indicator 1 (M, vv)
              ∂(K₂.comap (fun M => (M, uu)) (measurable_id.prodMk measurable_const)) M := funext fun M => by
          have hsec : (fun vv => ({mvv : Curve × (Curve × Curve) | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B}).indicator
              (1 : Curve × (Curve × Curve) → ℝ≥0∞) (M, vv)) =
              (Prod.mk M ⁻¹' {mvv | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B}).indicator 1 := by
            funext vv; by_cases hm : toM2 M ∈ S ∧ (toVL vv.1, toVR vv.2) ∈ B <;> simp [hm]
          rw [hsec, lintegral_indicator_one (measurable_prodMk_left hE_m)]; rfl
        rw [heq']; exact (measurable_const.indicator hE_m).lintegral_kernel_prod_right
      have hK'_fst_eq : K'.map Prod.fst = (κ_M2 uu).map toM2 := by
        rw [Measure.map_map measurable_fst ((htoM2_m.comp measurable_fst).prodMk
          ((htoV_m.comp (measurable_fst.comp measurable_snd)).prodMk (htoV_m.comp (measurable_snd.comp measurable_snd))))]
        change (K_up uu).map (toM2 ∘ Prod.fst) = _
        rw [← Measure.map_map htoM2_m measurable_fst, hKup_fst, hκU]
      have hm_rhs : AEMeasurable (fun M : Curve => (toM2 ⁻¹' S).indicator (fun M =>
          (((bufferedWalks k .right (p2t.wall .right) (toM2 M)).map Prod.fst).prod
            ((bufferedWalks k .left (p2t.wall .left) (toM2 M)).map Prod.fst)) B) M) ((p2.ordinaryLaw k).map (fun c => c.map (q1.chart ∘ q2.chart))) := by
        have h1' := ((Measure.measurable_coe hB).comp_aemeasurable hK_aem).comp_aemeasurable
          (by rw [← hK'_fst_eq]; exact htoM2_m.aemeasurable)
        rw [hκU, inChart] at h1'
        exact h1'.indicator (htoM2_m hS)
      rw [lintegral_map' hm_lhs.aemeasurable hae_q12, lintegral_map' hm_rhs hae_q12]
      refine lintegral_congr_ae ?_
      filter_upwards [hmid₂] with c ⟨hch, hcs, hav⟩
      have hcfL : Disjoint c.trace Side.left.physicalRay := hav.2 .left (Or.inl hp₂_one)
      have hcfR : Disjoint c.trace Side.right.physicalRay := hav.2 .right (Or.inl hp₂_one)
      obtain ⟨htoM2_eq, -, -, -, -, -, hmapL, hmapR, -⟩ := hM_push c hch hcs hcfL hcfR
      by_cases hMS : toM2 (c.map (q1.chart ∘ q2.chart)) ∈ S
      · rw [indicator_of_mem hMS]
        have hsec : Prod.mk (c.map (q1.chart ∘ q2.chart)) ⁻¹' {mvv | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B} =
            (fun vv : Curve × Curve => (toVL vv.1, toVR vv.2)) ⁻¹' B := by ext vv; simp [hMS]
        rw [hsec, ← Measure.map_apply ((htoV_m.comp measurable_fst).prodMk (htoV_m.comp measurable_snd)) hB]
        change ((downWalkCode k hk.1 .left (p.wall .left) (c.map (q1.chart ∘ q2.chart)) U_L).prod
          (downWalkCode k hk.1 .right (p.wall .right) (c.map (q1.chart ∘ q2.chart)) U_R)).map (Prod.map toVL toVR) B = _
        haveI := isProbabilityMeasure_downWalkCode hk.1 .left hsamp (p.wall .left) (c.map (q1.chart ∘ q2.chart)) U_L
        haveI := isProbabilityMeasure_downWalkCode hk.1 .right hsamp (p.wall .right) (c.map (q1.chart ∘ q2.chart)) U_R
        rw [Measure.map_prod_map _ _ htoV_m htoV_m, hmapL, hmapR, htoM2_eq]
      · rw [indicator_of_notMem hMS]
        have hemp : Prod.mk (c.map (q1.chart ∘ q2.chart)) ⁻¹' {mvv | toM2 mvv.1 ∈ S ∧ (toVL mvv.2.1, toVR mvv.2.2) ∈ B} = ∅ := by
          ext vv; simp [hMS]
        rw [hemp, measure_empty]
    rw [h2]
    have hK'_fst_eq : K'.map Prod.fst = (κ_M2 uu).map toM2 := by
      rw [Measure.map_map measurable_fst ((htoM2_m.comp measurable_fst).prodMk
        ((htoV_m.comp (measurable_fst.comp measurable_snd)).prodMk (htoV_m.comp (measurable_snd.comp measurable_snd))))]
      change (K_up uu).map (toM2 ∘ Prod.fst) = _
      rw [← Measure.map_map htoM2_m measurable_fst, hKup_fst, hκU]
    have hKa := (Measure.measurable_coe hB).comp_aemeasurable hK_aem
    rw [← setLIntegral_map_aem hS (hK'_fst_eq ▸ hKa) htoM2_m.aemeasurable, ← hK'_fst_eq,
      setLIntegral_map_aem hS hKa measurable_fst.aemeasurable]
    rfl
  -- 3. Prove `hinv_ae` (all 14 geometric clauses on `K_up uu`) using `hM_push` + `opposite_pockets_separated`!
  have hinv_ae : ∀ᵐ mvv ∂K_up uu,
      compositeTransport ((U_L, U_R), revEx (toM2 mvv.1)) = mvv.1 ∧
      (compositeTransport ((U_L, U_R), revEx (toVL mvv.2.1))).rev = mvv.2.1 ∧
      (compositeTransport ((U_L, U_R), revEx (toVR mvv.2.2))).rev = mvv.2.2 ∧
      mvv.2.1.Simple ∧ halfChord mvv.2.1.rev ∧ Disjoint mvv.2.1.rev.realTrace Side.right.ray ∧
      mvv.2.2.Simple ∧ halfChord mvv.2.2.rev ∧
      mvv.2.2.rev.trace ⊆ closure (onSphere (incident mvv.2.1.rev 1).dom) ∧
      Disjoint mvv.2.1.rev.openTrace mvv.2.2.rev.openTrace ∧
      (toVR mvv.2.2).Simple ∧ halfChord (toVR mvv.2.2) ∧
      Disjoint (toVR mvv.2.2).realTrace Side.right.ray ∧
      (toVL mvv.2.1).Simple ∧ halfChord (toVL mvv.2.1) ∧
      (toVL mvv.2.1).trace ⊆ closure (onSphere (incident (toVR mvv.2.2) 1).dom) ∧
      Disjoint (toVR mvv.2.2).openTrace (toVL mvv.2.1).openTrace := by
    -- Build the measurable subset `E_mvv` where `V_L` and `V_R` lie in opposite pockets of `M` and `toVR, toVL` lie in opposite pockets of `toM2 M`!
    -- Even better: `E_mvv` checks the measurable `V_L`/`V_R` properties against `M` and `M' := toM2 M` — wait:
    -- `V_L.rev.trace ⊆ closure (onSphere (incident M (-1)).dom)` is measurable for fixed `M`, and in `Measure.compProd_apply`
    -- we only need `E_mvv` to be measurable jointly in `(M, (V_L, V_R))`!
    -- Notice: `opposite_pockets_separated` is PURELY DETERMINISTIC, and we can check `V_R.rev.trace ⊆ closure (onSphere (incident V_L.rev 1).dom)`
    -- and `Disjoint V_L.rev.openTrace V_R.rev.openTrace` DIRECTLY using `N3_2.joinRight (V_L.rev, readRight (V_L.rev, V_R.rev)) = V_R.rev`
    -- AND `(readRight (V_L.rev, V_R.rev)).Simple ∧ halfChord ... ∧ Disjoint ... .left.ray` (JUST LIKE `M_safe` in `N7_4Assembly.lean`!!)!
    have hct_m : Measurable (fun V' : Curve => (compositeTransport ((U_L, U_R), revEx V')).rev) :=
      N17_2Rev.continuous_rev.measurable.comp
        (measurable_compositeTransport.comp (measurable_const.prodMk measurable_revEx))
    have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
      (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
        ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
    have hm_disj : ∀ d : Side, MeasurableSet {c : Curve | Disjoint c.realTrace d.ray} := fun d => by
      have he : {c : Curve | Disjoint c.realTrace d.ray} = {c | Disjoint c.trace d.physicalRay} := by
        ext c; simp only [mem_setOf_eq, Set.disjoint_left]
        exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
      rw [he]; exact measurableSet_disjoint_ray d
    let M_pair : Set (Curve × Curve) :=
      {S | S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
        S.2.Simple ∧ halfChord S.2 ∧
        N3_2.joinRight (S.1, readRight S) = S.2 ∧
        (readRight S).Simple ∧ halfChord (readRight S) ∧
        Disjoint (readRight S).realTrace Side.left.ray}
    have hMpair_m : MeasurableSet M_pair :=
      ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .right))).preimage measurable_fst).inter
        (((N4_5I.measurableSet_simple.inter hm_hc).preimage measurable_snd).inter
          ((measurableSet_eq_fun (N3_2.measurable_joinRight.comp (measurable_fst.prodMk measurable_readRight)) measurable_snd).inter
            ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .left))).preimage measurable_readRight)))
    have hMpair_impl : ∀ S ∈ M_pair,
        S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
        S.2.Simple ∧ halfChord S.2 ∧
        S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) ∧
        Disjoint S.1.openTrace S.2.openTrace := by
      rintro ⟨S1, S2⟩ ⟨h1s, h1h, h1f, h2s, h2h, hjr, hrs, hrh, hrf⟩
      obtain ⟨h1_spec, hq1S, hq1S_side, -, -, -, -, -, hq1S_bank⟩ := incident_side_of_free h1s h1h h1f
      have hS2_eq : S2 = (readRight (S1, S2)).map (incident S1 1).chart := hjr.symm.trans (N3_2.joinRight_eq h1_spec hrh)
      have hsub : S2.trace ⊆ closure (onSphere (incident S1 1).dom) := by
        rw [hS2_eq, N17_2Chart.map_eq hK hrh.2.2 hq1S.2.2.2.2.1.1.1.2, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact N6_6Branch.closed_image hq1S ▸ mem_image_of_mem _ (hrh.2.2 (N17_2Chart.rep_mem_trace _ t))
      have hdisj : Disjoint S1.openTrace S2.openTrace := by
        obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hrh.2.2 hq1S.2.2.2.2.1.1.1.2 hq1S.2.2.2.2.1.2 hrs
        rw [hS2_eq, hop]
        have hbankL : bank (incident S1 1).chart .left = S1.openTrace := by have hb := hq1S_bank; rwa [hq1S_side] at hb
        rw [← hbankL]
        refine disjoint_left.2 ?_
        rintro _ ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ ⟨w, hwc, hwe⟩
        have hwx := hq1S.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half x) (hrh.2.2 (openTrace_subset_trace _ hwc)) hwe
        exact disjoint_left.1 hrf (hwx ▸ openTrace_subset_trace _ hwc) hxL
      exact ⟨h1s, h1h, h1f, h2s, h2h, hsub, hdisj⟩
    have hsep_to_Mpair : ∀ (S1 S2 : Curve),
        S1.Simple → halfChord S1 → Disjoint S1.realTrace Side.right.ray →
        S2.Simple → halfChord S2 →
        S2.trace ⊆ closure (onSphere (incident S1 1).dom) →
        Disjoint S1.openTrace S2.openTrace → (S1, S2) ∈ M_pair := fun S1 S2 h1s h1h h1f h2s h2h hsub hdisj => by
      obtain ⟨hFL_S, hFR'_S, -⟩ := isBetween_composite h1s h1h h1f h2s h2h hsub hdisj
      have hq1S := hFL_S.spec; have hq1S_pc := hq1S.1.2.2.2.2.1.1.1.2; have hq1S_pi := hq1S.1.2.2.2.2.1.2
      have hclS : closure (onSphere (incident S1 1).dom) = (incident S1 1).chart '' closure half :=
        (N6_6Branch.closed_image hq1S.1).symm
      set SR' := S2.map (InverseOn (incident S1 1).chart (closure half))
      have hrr : readRight (S1, S2) = SR' := by
        refine readRight_eq hq1S h2s ⟨hFR'_S.1, hFR'_S.2.1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hK1 := hK.image_of_continuousOn hq1S_pc
        have hinv_c := N14_1.continuousOn_inverseOn hK hq1S_pc hq1S_pi
        rw [N17_2Chart.map_eq hK1 (hclS ▸ hsub) hinv_c, N4_1.trace_ofRaw] at hz
        obtain ⟨t, rfl⟩ := hz; obtain ⟨y, hycl, hy⟩ := (hclS ▸ hsub) (N17_2Chart.rep_mem_trace _ t)
        change (incident S1 1).chart (InverseOn (incident S1 1).chart (closure half) (S2.rep t)) ∈ S2.trace
        rw [← hy, N6_6Branch.inverse_at hq1S.1 hycl, hy]; exact N17_2Chart.rep_mem_trace _ t
      have hjr : N3_2.joinRight (S1, SR') = S2 := by
        rw [N3_2.joinRight_eq hq1S hFR'_S.2.1]
        have hK1 := hK.image_of_continuousOn hq1S_pc
        have hinv_c := N14_1.continuousOn_inverseOn hK hq1S_pc hq1S_pi
        rw [N17_2Chart.map_map hK1 hK (hclS ▸ hsub) hinv_c (by
          rintro _ ⟨w, hw, rfl⟩; rw [N6_6Branch.inverse_at hq1S.1 hw]; exact hw) hq1S_pc]
        have hid : EqOn ((incident S1 1).chart ∘ InverseOn (incident S1 1).chart (closure half)) id
            ((incident S1 1).chart '' closure half) := by
          rintro _ ⟨w, hw, rfl⟩; simp [N6_6Branch.inverse_at hq1S.1 hw]
        rw [N17_2Chart.map_congr (hclS ▸ hsub) hid, N1_1.map_id]
      exact ⟨h1s, h1h, h1f, h2s, h2h, hrr ▸ hjr, hrr ▸ hFR'_S.1, hrr ▸ hFR'_S.2.1, hrr ▸ hFR'_S.2.2⟩
    let E_mvv : Set (Curve × (Curve × Curve)) :=
      {mvv | compositeTransport ((U_L, U_R), revEx (toM2 mvv.1)) = mvv.1 ∧
        (compositeTransport ((U_L, U_R), revEx (toVL mvv.2.1))).rev = mvv.2.1 ∧
        (compositeTransport ((U_L, U_R), revEx (toVR mvv.2.2))).rev = mvv.2.2 ∧
        mvv.2.1.Simple ∧ mvv.2.2.Simple ∧
        (mvv.2.1.rev, mvv.2.2.rev) ∈ M_pair ∧
        (toVR mvv.2.2, toVL mvv.2.1) ∈ M_pair}
    have hEmvv_m : MeasurableSet E_mvv :=
      ((measurableSet_eq_fun (measurable_compositeTransport.comp (measurable_const.prodMk (measurable_revEx.comp htoM2_m)))
          measurable_id).preimage measurable_fst).inter
        (((measurableSet_eq_fun (hct_m.comp htoV_m) measurable_id).preimage (measurable_fst.comp measurable_snd)).inter
          (((measurableSet_eq_fun (hct_m.comp htoV_m) measurable_id).preimage (measurable_snd.comp measurable_snd)).inter
            ((N4_5I.measurableSet_simple.preimage (measurable_fst.comp measurable_snd)).inter
              ((N4_5I.measurableSet_simple.preimage (measurable_snd.comp measurable_snd)).inter
                ((((N17_2Rev.continuous_rev.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
                  (N17_2Rev.continuous_rev.measurable.comp (measurable_snd.comp measurable_snd))) hMpair_m).inter
                  (((htoV_m.comp (measurable_snd.comp measurable_snd)).prodMk
                    (htoV_m.comp (measurable_fst.comp measurable_snd))) hMpair_m))))))
    have hEmvv_ae : ∀ᵐ mvv ∂K_up uu, mvv ∈ E_mvv := by
      rw [ae_iff, Measure.compProd_apply hEmvv_m.compl]
      have h0 : ∀ᵐ M ∂κ_M2 uu, K₂ (M, uu) (Prod.mk M ⁻¹' E_mvvᶜ) = 0 := by
        rw [hκU, inChart]
        have hm_z : MeasurableSet {M : Curve | K₂ (M, uu) (Prod.mk M ⁻¹' E_mvvᶜ) = 0} := by
          have heq' : (fun M : Curve => K₂ (M, uu) (Prod.mk M ⁻¹' E_mvvᶜ)) =
              fun M => ∫⁻ vv, E_mvvᶜ.indicator 1 (M, vv) ∂(K₂.comap (fun M => (M, uu)) (measurable_id.prodMk measurable_const)) M :=
            funext fun M => by
              have h1 : (fun vv => E_mvvᶜ.indicator (1 : Curve × (Curve × Curve) → ℝ≥0∞) (M, vv)) = (Prod.mk M ⁻¹' E_mvvᶜ).indicator 1 := by
                funext vv; by_cases hm : (M, vv) ∈ E_mvvᶜ <;> simp [hm]
              rw [h1, lintegral_indicator_one (measurable_prodMk_left hEmvv_m.compl)]; rfl
          have hm : Measurable (fun M : Curve => K₂ (M, uu) (Prod.mk M ⁻¹' E_mvvᶜ)) := by
            rw [heq']; exact (measurable_const.indicator hEmvv_m.compl).lintegral_kernel_prod_right
          exact hm (MeasurableSet.singleton 0)
        rw [Measure.ae_map_iff hae_q12 hm_z]
        filter_upwards [hmid₂] with c ⟨hch, hcs, hav⟩
        have hcfL : Disjoint c.trace Side.left.physicalRay := hav.2 .left (Or.inl hp₂_one)
        have hcfR : Disjoint c.trace Side.right.physicalRay := hav.2 .right (Or.inl hp₂_one)
        obtain ⟨htoM2_eq, hcomp_inv, hM's, hM'h, hM'fL, hM'fR, -, -, haeL, haeR, hMs, hMh, hMfL, hMfR⟩ :=
          hM_push c hch hcs hcfL hcfR
        set M := c.map (q1.chart ∘ q2.chart)
        set M' := revEx c
        rw [← ae_iff]
        haveI := isProbabilityMeasure_downWalkCode hk.1 .left hsamp (p.wall .left) M U_L
        haveI := isProbabilityMeasure_downWalkCode hk.1 .right hsamp (p.wall .right) M U_R
        have hprod_ae : ∀ᵐ vv ∂K₂ (M, uu),
            ((compositeTransport ((U_L, U_R), revEx (toVL vv.1))).rev = vv.1 ∧
              vv.1.Simple ∧ halfChord vv.1.rev ∧ Disjoint vv.1.rev.realTrace Side.right.ray ∧
              Disjoint vv.1.rev.trace M.openTrace ∧ vv.1.rev.trace ⊆ closure (onSphere (incident M (-1)).dom) ∧
              (toVL vv.1).Simple ∧ halfChord (toVL vv.1) ∧ Disjoint (toVL vv.1).realTrace Side.left.ray ∧
              Disjoint (toVL vv.1).trace M'.openTrace ∧ (toVL vv.1).trace ⊆ closure (onSphere (incident M' 1).dom)) ∧
            ((compositeTransport ((U_L, U_R), revEx (toVR vv.2))).rev = vv.2 ∧
              vv.2.Simple ∧ halfChord vv.2.rev ∧ Disjoint vv.2.rev.realTrace Side.left.ray ∧
              Disjoint vv.2.rev.trace M.openTrace ∧ vv.2.rev.trace ⊆ closure (onSphere (incident M 1).dom) ∧
              (toVR vv.2).Simple ∧ halfChord (toVR vv.2) ∧ Disjoint (toVR vv.2).realTrace Side.right.ray ∧
              Disjoint (toVR vv.2).trace M'.openTrace ∧ (toVR vv.2).trace ⊆ closure (onSphere (incident M' (-1)).dom)) :=
          (Measure.quasiMeasurePreserving_fst.ae haeL).and (Measure.quasiMeasurePreserving_snd.ae haeR)
        filter_upwards [hprod_ae] with ⟨VL, VR⟩ ⟨⟨hVL_inv, hVLs, hVLrh, hVLrf, hVLdM, hVLsub, hVL's, hVL'h, hVL'f, hVL'dM, hVL'sub⟩,
          ⟨hVR_inv, hVRs, hVRrh, hVRrf, hVRdM, hVRsub, hVR's, hVR'h, hVR'f, hVR'dM, hVR'sub⟩⟩
        have hsep_phys := opposite_pockets_separated hMs hMh hMfL hMfR
          (simple_rev_curve hVLs) hVLrh hVLrf hVLdM hVLsub
          (simple_rev_curve hVRs) hVRrh hVRrf hVRdM hVRsub
        have hsep_prim := opposite_pockets_separated hM's hM'h hM'fL hM'fR
          hVR's hVR'h hVR'f hVR'dM hVR'sub hVL's hVL'h hVL'f hVL'dM hVL'sub
        exact ⟨by rw [htoM2_eq, hcomp_inv], hVL_inv, hVR_inv, hVLs, hVRs,
          hsep_to_Mpair VL.rev VR.rev (simple_rev_curve hVLs) hVLrh hVLrf (simple_rev_curve hVRs) hVRrh hsep_phys.1 hsep_phys.2,
          hsep_to_Mpair (toVR VR) (toVL VL) hVR's hVR'h hVR'f hVL's hVL'h hsep_prim.1 hsep_prim.2⟩
      have hm_sec : Measurable (fun M : Curve => K₂ (M, uu) (Prod.mk M ⁻¹' E_mvvᶜ)) := by
        have heq' : (fun M : Curve => K₂ (M, uu) (Prod.mk M ⁻¹' E_mvvᶜ)) =
            fun M => ∫⁻ vv, E_mvvᶜ.indicator 1 (M, vv) ∂(K₂.comap (fun M => (M, uu)) (measurable_id.prodMk measurable_const)) M :=
          funext fun M => by
            have h1 : (fun vv => E_mvvᶜ.indicator (1 : Curve × (Curve × Curve) → ℝ≥0∞) (M, vv)) = (Prod.mk M ⁻¹' E_mvvᶜ).indicator 1 := by
              funext vv; by_cases hm : (M, vv) ∈ E_mvvᶜ <;> simp [hm]
            rw [h1, lintegral_indicator_one (measurable_prodMk_left hEmvv_m.compl)]; rfl
        rw [heq']; exact (measurable_const.indicator hEmvv_m.compl).lintegral_kernel_prod_right
      exact (lintegral_eq_zero_iff' hm_sec.aemeasurable).2 h0
    filter_upwards [hEmvv_ae] with mvv ⟨hM_inv, hVL_inv, hVR_inv, hVLs, hVRs, hMp1, hMp2⟩
    obtain ⟨-, hVLrh, hVLrf, -, hVRrh, hVRsub, hVdisj⟩ := hMpair_impl _ hMp1
    obtain ⟨hVR's, hVR'h, hVR'f, hVL's, hVL'h, hVL'sub, hV'disj⟩ := hMpair_impl _ hMp2
    exact ⟨hM_inv, hVL_inv, hVR_inv, hVLs, hVLrh, hVLrf, hVRs, hVRrh, hVRsub, hVdisj,
      hVR's, hVR'h, hVR'f, hVL's, hVL'h, hVL'sub, hV'disj⟩
  -- 4. Step B: Swap `(V_L', V_R') ↦ (V_R', V_L')` on `K'` and apply `twoSide_up_exchange` to `p2t` (whose BOTH walls are `≥ 0`!)!
  have hG_K'_rev : Given K' Prod.snd Prod.fst
      (fun vv => betweenLaw vv.2 vv.1 (adjLaw k (avoid k) (avoid k))) := by
    let swapSnd : Curve × (Curve × Curve) → Curve × (Curve × Curve) := fun q => (q.1, q.2.swap)
    have hsw_m : Measurable swapSnd := measurable_fst.prodMk (measurable_swap.comp measurable_snd)
    let K'_sw : Measure (Curve × (Curve × Curve)) := K'.map swapSnd
    haveI : IsProbabilityMeasure K' := hK'_P
    haveI : IsProbabilityMeasure K'_sw := (Measure.isProbabilityMeasure_map_iff hsw_m.aemeasurable).2 inferInstance
    have hKsw_fst : K'_sw.map Prod.fst = p2t.ordinaryLaw k := by
      rw [Measure.map_map measurable_fst hsw_m]; exact hK'_fst
    have hG_Ksw : Given K'_sw Prod.fst Prod.snd (fun M' =>
        ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst).prod
          ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst)) := by
      have h1 := given_map_snd measurable_swap hK'_given
      have hswap_eq : ∀ᵐ M' ∂K'.map Prod.fst,
          (((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst).prod
            ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst)).map Prod.swap =
          ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst).prod
            ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst) := by
        rw [hK'_fst]
        filter_upwards [hmid₂t] with M' ⟨hM'h, hM's, hav⟩
        have hMfL : Disjoint M'.realTrace Side.left.ray :=
          disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .left (Or.inl hp2t_one)) hx ⟨x, hxr, rfl⟩
        have hMfR : Disjoint M'.realTrace Side.right.ray :=
          disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right (Or.inl hp2t_one)) hx ⟨x, hxr, rfl⟩
        haveI := (bufferedWalks_characterization hk (hp2t_v.1 .right) h73 hM's hM'h hMfR).1
        haveI := (bufferedWalks_characterization hk (hp2t_v.1 .left) h73 hM's hM'h hMfL).1
        haveI : IsProbabilityMeasure ((bufferedWalks k .right (p2t.wall .right) M').map Prod.fst) :=
          (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
        haveI : IsProbabilityMeasure ((bufferedWalks k .left (p2t.wall .left) M').map Prod.fst) :=
          (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
        exact Measure.prod_swap
      have h2 := N20_0.given_kernel_congr h1 hswap_eq
      refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
        by rw [hKsw_fst, ← hK'_fst]; exact h2.2.2.1,
        by rw [hKsw_fst, ← hK'_fst]; exact h2.2.2.2.1, fun A B hA hB => ?_⟩
      rw [Measure.map_apply hsw_m ((measurable_fst hA).inter (measurable_snd hB))]
      have h3 := h2.2.2.2.2 A B hA hB
      change K' {q | q.1 ∈ A ∧ q.2.swap ∈ B} = _ at h3
      rw [h3]
      have hfm := (Measure.measurable_coe hB).comp_aemeasurable h2.2.2.1
      rw [← setLIntegral_map_aem hA hfm measurable_fst.aemeasurable,
        ← setLIntegral_map_aem hA (by rw [hKsw_fst, ← hK'_fst]; exact hfm) measurable_fst.aemeasurable,
        hKsw_fst, hK'_fst]
    obtain ⟨hvv_sw_ae, hG_sw_rev⟩ := twoSide_up_exchange hk hp2t_v hp2t_end hp2t_one h72 h73 hup K'_sw inferInstance hKsw_fst hG_Ksw
    have hp2t_nn : ∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p2t.wall s).val x := fun s x hx => by
      have hw : p2t.wall s = (p2.wall s.opp).flip := rfl
      rw [hw]; exact (Wall.flip_props_of_nonpos (hp₂_v.1 s.opp) (hwall_all s.opp).2.2).2.2.2 x hx
    have hG_sw_bet : Given K'_sw Prod.snd Prod.fst
        (fun vv => betweenLaw vv.1 vv.2 (adjLaw k (avoid k) (avoid k))) := by
      refine N20_0.given_kernel_congr hG_sw_rev ?_
      filter_upwards [hvv_sw_ae] with vv ⟨hp4_v, hp4_one, -, -, hwall_z, h1s, h1h, h1f, h2s, h2h, h2sub, hdisj⟩
      set q1v := incident vv.1 1
      set v2' := readRight vv
      set q2v := incident v2' (-1)
      have hp4_z : ∀ s : Side, ((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).afterUp .right q2v
          (physRemaining .right ((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).wall .right) v2')).required s →
          ∀ x : ℝ, 0 ≤ x → (((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).afterUp .right q2v
            (physRemaining .right ((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).wall .right) v2')).wall s).val x = 0 :=
        fun s _ x hx => hwall_z hp2t_nn s x hx
      have hord_adj := ordinaryLaw_zero_eq_adjLaw hk hp4_v hp4_z
      have hreqL4 : ((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).afterUp .right q2v
          (physRemaining .right ((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).wall .right) v2')).required .left :=
        Or.inl hp4_one
      have hreqR4 : ((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).afterUp .right q2v
          (physRemaining .right ((p2t.afterUp .left q1v (physRemaining .left (p2t.wall .left) vv.1)).wall .right) v2')).required .right :=
        Or.inl hp4_one
      simp only [Profile.redrawWeight, hreqL4, hreqR4, ↓reduceIte] at hord_adj
      rw [hord_adj]
      obtain ⟨hFL_v, hFR'_v, hBet_v⟩ := isBetween_composite h1s h1h h1f h2s h2h h2sub hdisj
      have hread_v : v2' = vv.2.map (InverseOn q1v.chart (closure half)) := by
        have hq1_spec := hFL_v.spec; have hq1_pc := hq1_spec.1.2.2.2.2.1.1.1.2; have hq1_pi := hq1_spec.1.2.2.2.2.1.2
        have hcl1 : closure (onSphere q1v.dom) = q1v.chart '' closure half := (N6_6Branch.closed_image hq1_spec.1).symm
        refine readRight_eq hq1_spec h2s ⟨hFR'_v.1, hFR'_v.2.1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hK1 := hK.image_of_continuousOn hq1_pc
        have hinv_c := N14_1.continuousOn_inverseOn hK hq1_pc hq1_pi
        rw [N17_2Chart.map_eq hK1 (hcl1 ▸ h2sub) hinv_c, N4_1.trace_ofRaw] at hz
        obtain ⟨t, rfl⟩ := hz; obtain ⟨y, hycl, hy⟩ := (hcl1 ▸ h2sub) (N17_2Chart.rep_mem_trace _ t)
        change q1v.chart (InverseOn q1v.chart (closure half) (vv.2.rep t)) ∈ vv.2.trace
        rw [← hy, N6_6Branch.inverse_at hq1_spec.1 hycl, hy]; exact N17_2Chart.rep_mem_trace _ t
      rw [← hread_v] at hBet_v
      exact (betweenLaw_eq_inChart h1h.1 h1h.2.1 hBet_v
        (ChartChoice.adjLaw_dil hk.1 (avoid k) (avoid k)) (N3_2.ae_trace hk.1 (N3_2.ordered_adj (avoid k) (avoid k)))).symm
    -- Pull `hG_sw_bet` back along `Prod.swap` on the second coordinate (`K'_sw = K'.map (fun q => (q.1, q.2.swap))`)!
    have hKsw_snd : K'_sw.map Prod.snd = (K'.map Prod.snd).map Prod.swap := by
      rw [Measure.map_map measurable_snd hsw_m, Measure.map_map measurable_swap measurable_snd]; rfl
    have hKm_back : AEMeasurable (fun vv : Curve × Curve => betweenLaw vv.2 vv.1 (adjLaw k (avoid k) (avoid k))) (K'.map Prod.snd) := by
      have h1 := hG_sw_bet.2.2.1
      rw [hKsw_snd] at h1
      exact h1.comp_measurable measurable_swap
    have hKp_back : ∀ᵐ vv ∂K'.map Prod.snd, IsProbabilityMeasure (betweenLaw vv.2 vv.1 (adjLaw k (avoid k) (avoid k))) := by
      have h1 := hG_sw_bet.2.2.2.1
      rw [hKsw_snd] at h1
      exact ae_of_ae_map measurable_swap.aemeasurable h1
    refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hKm_back, hKp_back, fun A B hA hB => ?_⟩
    have h1 := hG_sw_bet.2.2.2.2 (Prod.swap ⁻¹' A) B (measurable_swap hA) hB
    rw [Measure.map_apply hsw_m ((measurable_snd (measurable_swap hA)).inter (measurable_fst hB))] at h1
    have hset : swapSnd ⁻¹' ({q : Curve × (Curve × Curve) | q.2 ∈ Prod.swap ⁻¹' A} ∩ {q | q.1 ∈ B}) =
        {q : Curve × (Curve × Curve) | q.2 ∈ A ∧ q.1 ∈ B} := by ext ⟨m, ⟨vl, vr⟩⟩; simp [swapSnd]
    rw [hset] at h1
    rw [h1, ← setLIntegral_map_aem (measurable_swap hA) ((Measure.measurable_coe hB).comp_aemeasurable hG_sw_bet.2.2.1) measurable_snd.aemeasurable,
      hKsw_snd, setLIntegral_map_aem (measurable_swap hA)
        (by rw [← hKsw_snd]; exact (Measure.measurable_coe hB).comp_aemeasurable hG_sw_bet.2.2.1) measurable_swap.aemeasurable,
      ← setLIntegral_map_aem hA ((Measure.measurable_coe hB).comp_aemeasurable hKm_back) measurable_snd.aemeasurable]
    refine setLIntegral_congr_fun hA fun ⟨vl, vr⟩ _ => rfl
  exact ⟨hp₂_v, hp₂_one, hwall_all, hULs, hULh, hULf, hURs, hURh, hURsub, hUdisj,
    hK'_P, hK'_fst, hK'_given, hinv_ae, hG_K'_rev⟩

end IGBlueprint.Lib.N7_4
