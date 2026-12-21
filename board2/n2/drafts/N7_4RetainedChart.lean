import IGBlueprint.Lib.N7_4SinglePassCore

/-!
# Node 7.4, Module 15 (board draft): Conformal identification of `A.retained` with `incident M₁' s.opp.sign`

Proves strictly (standard axioms only, zero `sorry`) the exact conformal-chart bridge connecting
a good upward pass `A` inside `qM = incident M s.sign` to the turned upward pass of `M₁' = revEx M₁`:
1. **`upArc_free_opp`**: for any simple half-plane chord `M` avoiding `s.ray` and any good pass
   `A` with `A.side = s`, the physical upward curve `U := A.arc.map (incident M s.sign).chart`
   satisfies `U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray` (EVEN when `M` touches
   `s.opp.ray` in a one-wall profile with `p.r < avoid k`!).
2. **`retained_stripChart_eq_incident_dil`**: whenever `M.trace ⊆ closure (onSphere qU.dom)` and
   `W_dom := qM.chart '' onSphere A.retained.dom ⊆ onSphere qU.dom` (with `qU := incident U s.opp.sign`,
   `M₁ := M.map (InverseOn qU.chart (closure half))`, `M₁' := revEx M₁`), the conjugated retained chart
   `φ := exchange ∘ InverseOn qU.chart (closure half) ∘ qM.chart ∘ A.retained.chart ∘ exchange`
   satisfies `IsBetween` against `M₁'` and `alongRay s.opp`, hence by `N7_4ShieldUniq.isBetween_unique`
   and `N17_2Chart.stripChart_unique` there exists `a > 0` such that
   `EqOn φ ((incident M₁' s.opp.sign).chart ∘ dilation a) (closure half)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. Upward arc `U = A.arc.map qM.chart` is always simple, halfChord, and avoids `s.opp.ray` -/

theorem upArc_free_opp {s : Side} {M : Curve} {A : Pass}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hAs : A.side = s) (hAg : A.good) :
    let U := A.arc.map (incident M s.sign).chart
    U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray := by
  intro U
  set qM := incident M s.sign
  obtain ⟨-, hqM, hqM_side, -, -, hqM0, hqM1, hqM_base, hqM_bank⟩ :=
    incident_side_of_free hMs hMh hMfree
  obtain ⟨-, hAh, hAsimp, hAdisj, -, -, -, -⟩ := hAg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqM_pc := hqM.2.2.2.2.1.1.1.2
  have hqM_pi := hqM.2.2.2.2.1.2
  have hqM_maps : MapsTo qM.chart (closure half) (closure half) := fun z hz =>
    closure_mono (fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hqM hw).1, rfl⟩)
      (ChartChoice.chart_mem_closure hqM.2.2.2.2.1 hz)
  obtain ⟨hUs, hUst, hUfn, -⟩ := map_ends_and_openTrace hK hAh.2.2 hqM_pc hqM_pi hAsimp
  have hUtr : U.trace = qM.chart '' A.arc.trace := by
    rw [N17_2Chart.map_eq hK hAh.2.2 hqM_pc, N19_2.trace_ofRaw]
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨A.arc.rep u, N17_2Chart.rep_mem_trace _ u, rfl⟩
    · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩
  have hUh : halfChord U :=
    ⟨by rw [hUst, hAh.1]; exact hqM0, by rw [hUfn, hAh.2.1]; exact hqM1, by
      rw [hUtr]; rintro _ ⟨w, hw, rfl⟩; exact hqM_maps (hAh.2.2 hw)⟩
  have hUfree : Disjoint U.realTrace s.opp.ray := by
    refine disjoint_left.2 fun x hx hxr => ?_
    change realPt x ∈ U.trace at hx
    rw [hUtr] at hx
    obtain ⟨w, hwA, hwe⟩ := hx
    have hwcl := hAh.2.2 hwA
    have hw_nh : w ∉ half := fun hwh => by
      obtain ⟨z, hz, hze⟩ := hqM.2.2.2.2.1.1.1.1.2.2.1.mapsTo hwh
      have hzx : z = (x : ℂ) := OnePoint.coe_injective (hze.trans hwe)
      have hzim : 0 < z.im := (N9_8.dom_subset hqM hz).1
      rw [hzx] at hzim; simp at hzim
    rcases N17_2Far.frontier_half_cases (by rw [frontier_half_eq]; exact ⟨hwcl, hw_nh⟩) with rfl | ⟨t, rfl⟩
    · exact OnePoint.coe_ne_infty _ (hwe.symm.trans hqM1)
    · by_cases ht0 : t = 0
      · subst ht0
        have hx0 : x = 0 := N4_5D.realPt_inj (hwe.symm.trans (by simpa [realPt] using hqM0))
        rw [hx0] at hxr; simp [Side.ray] at hxr
      · rcases N4_5H.ray_cases s ht0 with ht | ht
        · have hbase_s : qM.chart '' s.physicalRay = s.physicalRay := by
            have hb := hqM_base; unfold Pocket.base bank at hb; rwa [hqM_side] at hb
          have hm : realPt x ∈ s.physicalRay := hwe ▸ hbase_s ▸ mem_image_of_mem qM.chart ⟨t, ht, rfl⟩
          obtain ⟨y, hy, hye⟩ := hm
          have hxy : x = y := N4_5D.realPt_inj hye.symm
          rw [hxy] at hxr
          have h1 : 0 < s.sign * y := hy
          have h2 : 0 < s.opp.sign * y := hxr
          rw [N6_6.opp_sign] at h2; linarith
        · exact disjoint_left.1 (hAs ▸ hAdisj) hwA ⟨t, ht, rfl⟩
  exact ⟨hUs, hUh, hUfree⟩

/-- Point-set topological inclusion: for any good pass `A` in the `s`-side pocket `qM` of `M`,
both `qM.chart '' onSphere A.retained.dom ⊆ onSphere qU.dom` and `M.trace ⊆ closure (onSphere qU.dom)`
hold unconditionally (even when `M` touches `s.opp.ray`). -/
theorem retained_dom_and_M_subset {s : Side} {M : Curve} {A : Pass}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hAs : A.side = s) (hAg : A.good) :
    let qM := incident M s.sign
    let U := A.arc.map qM.chart
    let qU := incident U s.opp.sign
    qM.chart '' onSphere A.retained.dom ⊆ onSphere qU.dom ∧
      M.trace ⊆ closure (onSphere qU.dom) := by
  intro qM U qU
  obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree hAs hAg
  obtain ⟨-, hqM, hqM_side, hqM_f, hqM_l, hqM0, hqM1, hqM_base, hqM_bank⟩ :=
    incident_side_of_free hMs hMh hMfree
  obtain ⟨-, hqU, hqU_side, hqU_f, hqU_l, hqU0, hqU1, hqU_base, hqU_bank⟩ :=
    incident_side_of_free hUs hUh hUfree
  obtain ⟨-, hAh, hAsimp, hAdisj, hret_of, hret_base, -, -⟩ := hAg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqM_pc := hqM.2.2.2.2.1.1.1.2
  have hqM_pi := hqM.2.2.2.2.1.2
  have hqM_sc : StripChart qM.chart (onSphere qM.dom) (pt 0) pole := by
    have h := hqM.2.2.2.2.1; rwa [hqM_f, hqM_l, hMh.1, hMh.2.1] at h
  have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole := by
    have h := hqU.2.2.2.2.1; rwa [hqU_f, hqU_l, hUh.1, hUh.2.1] at h
  have hret_side : A.retained.side = s.opp := by
    have hsub := hret_of.2.2.2.2.2.1; rw [hret_base, hAs] at hsub
    have hmem := hsub ⟨s.opp.sign, by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num, rfl⟩
    obtain ⟨t, ht, hte⟩ := hmem
    have : t = s.opp.sign := N4_5D.realPt_inj hte.symm
    subst this
    cases hs : s <;> cases hr : A.retained.side <;> rw [hs, hr] at ht <;>
      simp [Side.opp, Side.ray, Side.sign] at ht ⊢
  have hAdisj_r : Disjoint A.arc.realTrace s.opp.ray :=
    disjoint_left.2 fun x hx hxr => disjoint_left.1 (hAs ▸ hAdisj) hx ⟨x, hxr, rfl⟩
  have hret_fl := N14_1.first_last hAsimp hAh.1 hAh.2.1 hret_of (hret_side ▸ hAdisj_r)
  have hret_sc : StripChart A.retained.chart (onSphere A.retained.dom) (pt 0) pole := by
    have h := hret_of.2.2.2.2.1; rwa [hret_fl.1, hret_fl.2, hAh.1, hAh.2.1] at h
  set W_dom : Set Sph := qM.chart '' onSphere A.retained.dom
  have hret_sub : onSphere A.retained.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hret_of hw).1
  have hqM_sub : onSphere qM.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hqM hw).1
  have hqU_sub : onSphere qU.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hqU hw).1
  have hU_tr_eq : U.trace = qM.chart '' A.arc.trace := by
    rw [N17_2Chart.map_eq hK hAh.2.2 hqM_pc, N19_2.trace_ofRaw]
    ext p; simp only [mem_range, mem_image, N7_1C.trace_eq_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨A.arc.rep t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  -- `W_dom` is nonempty, connected, and contained in `half \ U.trace`!
  have hW_sub_halfU : W_dom ⊆ half \ U.trace := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hqM_sub (hqM_sc.1.1.1.2.2.1.mapsTo (hret_sub hz)), ?_⟩
    rw [hU_tr_eq]; rintro ⟨w, hwA, hwe⟩
    have hzw : z = w := hqM_pi (subset_closure (hret_sub hz)) (hAh.2.2 hwA) hwe.symm
    subst hzw
    obtain ⟨w₀, hw₀, hpt⟩ := hz
    have hnot : w₀ ∉ A.arc.finiteTrace := (N9_8.dom_subset hret_of hw₀).2
    exact hnot (hpt ▸ hwA)
  have hW_conn : IsConnected W_dom := by
    have hhalf_conn : IsConnected half := by
      have : half = pt '' QuantumZipper.H := by ext p; simp [half, pt]
      rw [this]; exact InteractingSLE.convex_H.isConnected ⟨Complex.I, by simp [QuantumZipper.H]⟩ |>.image pt OnePoint.continuous_coe.continuousOn
    have hret_conn : IsConnected (onSphere A.retained.dom) := by
      rw [← hret_sc.1.1.1.2.2.1.image_eq]
      exact hhalf_conn.image A.retained.chart (hret_sc.1.1.1.2.continuousOn)
    exact hret_conn.image qM.chart (hqM_sc.1.1.1.2.continuousOn.mono hret_sub)
  -- `M.openTrace ⊆ closure W_dom` and `Disjoint M.openTrace U.trace`!
  have hMop_clW : M.openTrace ⊆ closure W_dom := by
    have hret_base_eq : A.retained.chart '' s.opp.physicalRay = s.opp.physicalRay := by
      have hb := hret_base; unfold Pocket.base bank at hb; rwa [hret_side, hAs] at hb
    rw [← hqM_bank, ← hret_base_eq]
    rintro _ ⟨_, ⟨z, ⟨x, _, rfl⟩, rfl⟩, rfl⟩
    have hcl_ret : A.retained.chart (realPt x) ∈ closure (onSphere A.retained.dom) :=
      ChartChoice.chart_mem_closure hret_sc (N9_8.realPt_mem_closure_half x)
    have hcl_sub : closure (onSphere A.retained.dom) ⊆ closure half := closure_mono hret_sub
    exact (image_closure_subset_closure_image hqM_pc) ⟨A.retained.chart (realPt x), ⟨hcl_ret, hcl_sub hcl_ret⟩, rfl⟩
  have hMop_disjU : Disjoint M.openTrace U.trace := by
    rw [← hqM_bank, hU_tr_eq]
    refine disjoint_left.2 fun p hpM hpU => ?_
    obtain ⟨z₁, hz₁, rfl⟩ := hpM
    obtain ⟨z₂, hz₂, hze⟩ := hpU
    have hz₁_cl : z₁ ∈ closure half := by obtain ⟨x, -, rfl⟩ := hz₁; exact N9_8.realPt_mem_closure_half x
    have h12 : z₁ = z₂ := hqM_pi hz₁_cl (hAh.2.2 hz₂) hze.symm
    exact disjoint_left.1 (hAs ▸ hAdisj) (h12 ▸ hz₂) hz₁
  -- Every point of `onSphere qU.dom` is the connected component of `half \ U.trace` incident to `s.opp.physicalRay`:
  -- Show `W_dom ⊆ onSphere qU.dom`!
  have hqU_comp : ∀ z ∈ onSphere qU.dom, connectedComponentIn (half \ U.trace) z = onSphere qU.dom := fun z hz => by
    have hdom_open : IsOpen (onSphere qU.dom) := by
      have : onSphere qU.dom = pt '' qU.dom := by ext p; simp [onSphere, pt]
      rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqU.2.2.1.isOpen
    have hdom_sub : onSphere qU.dom ⊆ half \ U.trace := fun p hp =>
      ⟨hqU_sub hp, fun hpU => by
        obtain ⟨w, hw, rfl⟩ := hp
        exact (N9_8.dom_subset hqU hw).2 hpU⟩
    have hdom_conn : IsConnected (onSphere qU.dom) := by
      rw [← hqU_sc.1.1.1.2.2.1.image_eq]
      have hhalf_conn : IsConnected half := by
        have : half = pt '' QuantumZipper.H := by ext p; simp [half, pt]
        rw [this]; exact InteractingSLE.convex_H.isConnected ⟨Complex.I, by simp [QuantumZipper.H]⟩ |>.image pt OnePoint.continuous_coe.continuousOn
      exact hhalf_conn.image qU.chart hqU_sc.1.1.1.2.continuousOn
    refine subset_antisymm ?_ (hdom_conn.isPreconnected.subset_connectedComponentIn hz hdom_sub)
    -- `onSphere qU.dom` is clopen in `half \ U.trace` because `frontier (onSphere qU.dom) ∩ half ⊆ U.trace`!
    have hfr := frontier_half_eq hqU
    have hcl_in : closure (onSphere qU.dom) ∩ (half \ U.trace) ⊆ onSphere qU.dom := by
      rintro p ⟨hpcl, hph, hpnU⟩
      by_contra hnot
      have hpfr : p ∈ frontier (onSphere qU.dom) := ⟨hpcl, fun hpint => hnot (interior_subset hpint)⟩
      have hpmem : p ∈ U.trace := by
        have := hfr ⟨hpfr, hph⟩
        exact openTrace_subset_trace U this
      exact hpnU hpmem
    have hcomp_conn : IsPreconnected (connectedComponentIn (half \ U.trace) z) := isPreconnected_connectedComponentIn
    have hcomp_sub : connectedComponentIn (half \ U.trace) z ⊆ half \ U.trace := connectedComponentIn_subset _ _
    -- A connected set meeting `onSphere qU.dom` (open, with `closure ∩ (half \ U.trace) ⊆ onSphere qU.dom`) stays in `onSphere qU.dom`!
    by_contra hnot_sub
    rw [not_subset] at hnot_sub
    obtain ⟨w, hw_c, hw_not⟩ := hnot_sub
    have hsplit : connectedComponentIn (half \ U.trace) z ⊆ onSphere qU.dom ∪ (closure (onSphere qU.dom))ᶜ := by
      intro p hp
      by_cases hpcl : p ∈ closure (onSphere qU.dom)
      · exact Or.inl (hcl_in ⟨hpcl, hcomp_sub hp⟩)
      · exact Or.inr hpcl
    have hdisj_op : Disjoint (connectedComponentIn (half \ U.trace) z ∩ onSphere qU.dom)
        (connectedComponentIn (half \ U.trace) z ∩ (closure (onSphere qU.dom))ᶜ) :=
      disjoint_left.2 fun p h1 h2 => h2.2 (subset_closure h1.2)
    have hne1 : (connectedComponentIn (half \ U.trace) z ∩ onSphere qU.dom).Nonempty :=
      ⟨z, mem_connectedComponentIn (hdom_sub hz), hz⟩
    have hne2 : (connectedComponentIn (half \ U.trace) z ∩ (closure (onSphere qU.dom))ᶜ).Nonempty :=
      ⟨w, hw_c, fun hwcl => hw_not (hcl_in ⟨hwcl, hcomp_sub hw_c⟩)⟩
    have hne_inter := hcomp_conn _ _ hdom_open isClosed_closure.isOpen_compl hsplit hne1 hne2
    obtain ⟨p, hpc, hp1, hp2⟩ := hne_inter
    exact hp2 (subset_closure hp1)
  obtain ⟨z₀, hz₀⟩ := hW_conn.nonempty
  set C_W := connectedComponentIn (half \ U.trace) z₀
  have hW_sub_CW : W_dom ⊆ C_W := hW_conn.isPreconnected.subset_connectedComponentIn hz₀ hW_sub_halfU
  have hCW_open : IsOpen C_W := by
    have hopen_hU : IsOpen (half \ U.trace) :=
      (by have : half = pt '' QuantumZipper.H := by ext p; simp [half, pt]
          rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).sdiff
        (N9_8.isClosed_trace U)
    exact hopen_hU.connectedComponentIn
  -- Step A: `M.openTrace ∩ half ⊆ C_W`!
  have hMop_half_CW : M.openTrace ∩ half ⊆ C_W := by
    intro p ⟨hpM, hph⟩
    have hpnU : p ∉ U.trace := disjoint_left.1 hMop_disjU hpM
    obtain ⟨ε, hε, hball⟩ : ∃ ε : ℝ, 0 < ε ∧ Metric.ball p ε ⊆ half \ U.trace := by
      have hopen_hU : IsOpen (half \ U.trace) :=
        (by have : half = pt '' QuantumZipper.H := by ext p; simp [half, pt]
            rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).sdiff
          (N9_8.isClosed_trace U)
      letI := CurveBorel.sphMetric
      exact Metric.isOpen_iff.1 hopen_hU p ⟨hph, hpnU⟩
    -- Actually work in `ℂ` directly: `p = pt z` with `z ∈ H`, so an open Euclidean ball `pt '' Metric.ball z r ⊆ half \ U.trace` is connected!
    obtain ⟨z, hzH, rfl⟩ := hph
    have hopen_c : IsOpen (QuantumZipper.H \ U.finiteTrace) :=
      QuantumZipper.isOpen_H.sdiff ((N9_8.isClosed_trace U).preimage OnePoint.continuous_coe)
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_c z ⟨hzH, hpnU⟩
    have hB_conn : IsConnected (pt '' Metric.ball z r) :=
      (convex_ball z r).isConnected (Metric.nonempty_ball.2 hr) |>.image pt OnePoint.continuous_coe.continuousOn
    have hB_sub : pt '' Metric.ball z r ⊆ half \ U.trace := by
      rintro _ ⟨w, hw, rfl⟩
      have := hrsub hw
      exact ⟨⟨w, this.1, rfl⟩, this.2⟩
    have hB_open : IsOpen (pt '' Metric.ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have hB_mem : pt z ∈ pt '' Metric.ball z r := ⟨z, Metric.mem_ball_self hr, rfl⟩
    have hB_meets : (pt '' Metric.ball z r ∩ W_dom).Nonempty :=
      mem_closure_iff.1 (hMop_clW hpM) _ hB_open hB_mem
    obtain ⟨w, hwB, hwW⟩ := hB_meets
    have hCeq : connectedComponentIn (half \ U.trace) w = C_W :=
      connectedComponentIn_eq (hW_sub_CW hwW)
    rw [← hCeq]
    exact hB_conn.isPreconnected.subset_connectedComponentIn hwB hB_sub hB_mem
  -- Step B: `half \ closure (onSphere qM.dom) ⊆ C_W`!
  have hBs_sub_CW : half \ closure (onSphere qM.dom) ⊆ C_W := by
    intro p ⟨hph, hpnot⟩
    have hU_sub_clqM : U.trace ⊆ closure (onSphere qM.dom) := by
      rw [hU_tr_eq]
      rintro _ ⟨z, hzA, rfl⟩
      exact ChartChoice.chart_mem_closure hqM_sc (hAh.2.2 hzA)
    have hp_hU : p ∈ half \ U.trace := ⟨hph, fun hpU => hpnot (hU_sub_clqM hpU)⟩
    set B := connectedComponentIn (half \ closure (onSphere qM.dom)) p
    have hB_sub : B ⊆ half \ U.trace := fun q hq =>
      let h := connectedComponentIn_subset _ _ hq
      ⟨h.1, fun hqU => h.2 (hU_sub_clqM hqU)⟩
    -- Show `closure B ∩ (M.openTrace ∩ half)` is nonempty (else `B` is clopen in connected `half`, contradicting `onSphere qM.dom ⊆ half`!)
    have hB_open : IsOpen B :=
      ((by have : half = pt '' QuantumZipper.H := by ext q; simp [half, pt]
           rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).sdiff
        isClosed_closure).connectedComponentIn
    have hmeets_fr : (closure B ∩ (M.openTrace ∩ half)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hB_cl_half : closure B ∩ half ⊆ B := by
        rintro q ⟨hqcl, hqh⟩
        by_cases hqm : q ∈ closure (onSphere qM.dom)
        · exfalso
          have hqnot_int : q ∉ interior (onSphere qM.dom) := by
            intro hqi
            have hopen_qM : IsOpen (onSphere qM.dom) := by
              have : onSphere qM.dom = pt '' qM.dom := by ext x; simp [onSphere, pt]
              rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hqM.2.2.1.isOpen
            obtain ⟨y, hyB, hyqM⟩ := mem_closure_iff.1 hqcl _ isOpen_interior hqi
            exact (connectedComponentIn_subset _ _ hyB).2 (subset_closure (interior_subset hyqM))
          have hqfr : q ∈ frontier (onSphere qM.dom) := ⟨hqm, hqnot_int⟩
          have hqMop : q ∈ M.openTrace := frontier_half_eq hqM ⟨hqfr, hqh⟩
          have : q ∈ (∅ : Set Sph) := hemp ▸ ⟨hqcl, hqMop, hqh⟩
          exact this
        · -- `q ∈ half \ closure (onSphere qM.dom)` and `q ∈ closure B`, so an open connected ball around `q` in `half \ closure qM.dom` meets `B`, hence `q ∈ B`!
          obtain ⟨z, hzH, rfl⟩ := hqh
          have hopen_c : IsOpen (QuantumZipper.H \ (pt ⁻¹' closure (onSphere qM.dom))) :=
            QuantumZipper.isOpen_H.sdiff (isClosed_closure.preimage OnePoint.continuous_coe)
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_c z ⟨hzH, hqm⟩
          have hball_conn : IsConnected (pt '' Metric.ball z r) :=
            (convex_ball z r).isConnected (Metric.nonempty_ball.2 hr) |>.image pt OnePoint.continuous_coe.continuousOn
          have hball_sub : pt '' Metric.ball z r ⊆ half \ closure (onSphere qM.dom) := by
            rintro _ ⟨w, hw, rfl⟩; have := hrsub hw; exact ⟨⟨w, this.1, rfl⟩, this.2⟩
          have hball_open : IsOpen (pt '' Metric.ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
          obtain ⟨y, hyball, hyB⟩ := mem_closure_iff.1 hqcl _ hball_open ⟨z, Metric.mem_ball_self hr, rfl⟩
          have heq : connectedComponentIn (half \ closure (onSphere qM.dom)) y = B :=
            connectedComponentIn_eq hyB
          rw [← heq]
          exact hball_conn.isPreconnected.subset_connectedComponentIn hyball hball_sub ⟨z, Metric.mem_ball_self hr, rfl⟩
      -- Now `B` is clopen in connected `half`, nonempty (`p ∈ B`), so `half ⊆ B`, contradicting `onSphere qM.dom` nonempty!
      have hhalf_conn : IsPreconnected half := by
        have : half = pt '' QuantumZipper.H := by ext q; simp [half, pt]
        rw [this]; exact (InteractingSLE.convex_H.isPreconnected).image pt OnePoint.continuous_coe.continuousOn
      have hsplit : half ⊆ B ∪ (closure B)ᶜ := fun q hq => by
        by_cases hqc : q ∈ closure B
        · exact Or.inl (hB_cl_half ⟨hqc, hq⟩)
        · exact Or.inr hqc
      have hne1 : (half ∩ B).Nonempty := ⟨p, hph, mem_connectedComponentIn ⟨hph, hpnot⟩⟩
      have hqM_ne : (onSphere qM.dom).Nonempty := by
        rw [← hqM_sc.1.1.1.2.2.1.image_eq]
        exact ⟨qM.chart (pt Complex.I), ⟨pt Complex.I, ⟨Complex.I, by simp [QuantumZipper.H], rfl⟩, rfl⟩⟩
      obtain ⟨q₀, hq₀⟩ := hqM_ne
      have hne2 : (half ∩ (closure B)ᶜ).Nonempty :=
        ⟨q₀, hqM_sub hq₀, fun hq₀cl => (connectedComponentIn_subset _ _ (hB_cl_half ⟨hq₀cl, hqM_sub hq₀⟩)).2 (subset_closure hq₀)⟩
      obtain ⟨y, -, hy1, hy2⟩ := hhalf_conn _ _ hB_open isClosed_closure.isOpen_compl hsplit hne1 hne2
      exact hy2 (subset_closure hy1)
    obtain ⟨q, hqclB, hqMop, hqh⟩ := hmeets_fr
    have hqCW : q ∈ C_W := hMop_half_CW ⟨hqMop, hqh⟩
    obtain ⟨y, hyCW, hyB⟩ := mem_closure_iff.1 hqclB _ hCW_open hqCW
    have hCy : connectedComponentIn (half \ U.trace) y = C_W := connectedComponentIn_eq hyCW
    rw [← hCy]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hyB hB_sub (mem_connectedComponentIn ⟨hph, hpnot⟩)
  -- Step C: Show `C_W = onSphere qU.dom` by looking at a half-ball around `realPt s.opp.sign`!
  have hCW_eq_qU : C_W = onSphere qU.dom := by
    have hx_notU : realPt s.opp.sign ∉ U.trace := fun hm =>
      disjoint_left.1 hUfree hm (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)
    have hopen_Uc : IsOpen (U.finiteTraceᶜ) :=
      ((N9_8.isClosed_trace U).preimage OnePoint.continuous_coe).isOpen_compl
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_Uc (s.opp.sign : ℂ) hx_notU
    set HB : Set Sph := pt '' (Metric.ball (s.opp.sign : ℂ) r ∩ QuantumZipper.H)
    have hHB_conn : IsConnected HB := by
      have hne : (Metric.ball (s.opp.sign : ℂ) r ∩ QuantumZipper.H).Nonempty :=
        ⟨(s.opp.sign : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I, by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; exact half_lt_self hr, by
          change 0 < ((s.opp.sign : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im
          simp [half_pos hr]⟩
      exact ((convex_ball _ _).inter InteractingSLE.convex_H).isConnected hne |>.image pt OnePoint.continuous_coe.continuousOn
    have hHB_sub : HB ⊆ half \ U.trace := by
      rintro _ ⟨w, ⟨hwb, hwH⟩, rfl⟩
      exact ⟨⟨w, hwH, rfl⟩, hrsub hwb⟩
    -- `HB` meets `onSphere qU.dom` because `realPt s.opp.sign ∈ s.opp.physicalRay = qU.base ⊆ closure (onSphere qU.dom)`!
    have hHB_meets_qU : (HB ∩ onSphere qU.dom).Nonempty := by
      have hbase_eq : qU.chart '' s.opp.physicalRay = s.opp.physicalRay := by
        have hb := hqU_base; unfold Pocket.base bank at hb; rwa [hqU_side] at hb
      have hcl_x : realPt s.opp.sign ∈ closure (onSphere qU.dom) := by
        have hm : realPt s.opp.sign ∈ qU.chart '' s.opp.physicalRay :=
          hbase_eq.symm ▸ ⟨s.opp.sign, by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num, rfl⟩
        obtain ⟨y, ⟨t, -, rfl⟩, rfl⟩ := hm
        exact ChartChoice.chart_mem_closure hqU_sc (N9_8.realPt_mem_closure_half t)
      have hB_open : IsOpen (pt '' Metric.ball (s.opp.sign : ℂ) r) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      obtain ⟨p, hpB, hpqU⟩ := mem_closure_iff.1 hcl_x _ hB_open ⟨(s.opp.sign : ℂ), Metric.mem_ball_self hr, rfl⟩
      obtain ⟨w, hwb, rfl⟩ := hpB
      obtain ⟨w', hw', hww⟩ := hqU_sub hpqU
      have : w = w' := OnePoint.coe_injective hww.symm
      exact ⟨pt w, ⟨⟨w, ⟨hwb, this ▸ hw'⟩, rfl⟩, hpqU⟩⟩
    -- `HB` ALSO meets `C_W`: either some point of `HB` lies in `half \ closure (onSphere qM.dom) ⊆ C_W`,
    -- or `HB ⊆ closure (onSphere qM.dom)` so `realPt s.opp.sign ∈ closure (onSphere qM.dom)`, forcing `realPt s.opp.sign ∈ M.openTrace ⊆ closure W_dom`!
    have hHB_meets_CW : (HB ∩ C_W).Nonempty := by
      by_cases hex : ∃ p ∈ HB, p ∉ closure (onSphere qM.dom)
      · obtain ⟨p, hpHB, hpnot⟩ := hex
        exact ⟨p, hpHB, hBs_sub_CW ⟨(hHB_sub hpHB).1, hpnot⟩⟩
      · push_neg at hex
        have hx_clqM : realPt s.opp.sign ∈ closure (onSphere qM.dom) := by
          have hlim : Tendsto (fun n : ℕ => pt ((s.opp.sign : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I))
              atTop (𝓝 (realPt s.opp.sign)) := by
            have h0 : Tendsto (fun n : ℕ => min (r / 2) (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
              refine squeeze_zero (fun n => le_min (half_pos hr).le (by positivity)) (fun n => min_le_right _ _) ?_
              have := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
              refine this.congr fun n => ?_; push_cast; ring
            have hc : Tendsto (fun n : ℕ => (s.opp.sign : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)
                atTop (𝓝 (s.opp.sign : ℂ)) := by
              simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds)
            exact (OnePoint.continuous_coe.tendsto _).comp hc
          refine isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => hex _ ?_)
          refine ⟨(s.opp.sign : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, rfl⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr) (by positivity))]
            exact (min_le_left _ _).trans_lt (half_lt_self hr)
          · change 0 < ((s.opp.sign : ℂ) + ((min (r / 2) (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I).im
            simp [lt_min (half_pos hr) (by positivity)]
        -- Since `qM.chart '' closure half = closure (onSphere qM.dom)` and `realPt s.opp.sign ∉ s.physicalRay ∪ {pt 0, pole}`,
        -- we get `realPt s.opp.sign ∈ M.openTrace ⊆ closure W_dom`!
        have hx_Mop : realPt s.opp.sign ∈ M.openTrace := by
          obtain ⟨y, hycl, hye⟩ := (N6_6Branch.closed_image hqM).symm ▸ hx_clqM
          have hy_not_half : y ∉ half := fun hyh => by
            have := hqM_sub (hqM_sc.1.1.1.2.2.1.mapsTo hyh)
            rw [hye] at this; obtain ⟨w, hw, hwe⟩ := this
            have : w = (s.opp.sign : ℂ) := OnePoint.coe_injective hwe
            rw [this] at hw; simp [QuantumZipper.H] at hw
          have hy_ne0 : y ≠ pt 0 := fun h0 => by
            rw [h0, hqM0] at hye
            exact N4_5G.sign_ne s.opp (N4_5D.realPt_inj (by simpa [realPt] using hye.symm))
          have hy_ne1 : y ≠ pole := fun h1 => by rw [h1, hqM1] at hye; exact OnePoint.coe_ne_infty _ hye.symm
          have hy_not_s : y ∉ s.physicalRay := fun hys => by
            have hbase_eq : qM.chart '' s.physicalRay = s.physicalRay := by
              have hb := hqM_base; unfold Pocket.base bank at hb; rwa [hqM_side] at hb
            have hms : realPt s.opp.sign ∈ s.physicalRay := hye ▸ hbase_eq ▸ mem_image_of_mem _ hys
            obtain ⟨t, ht, hte⟩ := hms
            have : t = s.opp.sign := N4_5D.realPt_inj hte
            rw [this] at ht; have h1 : 0 < s.sign * s.opp.sign := ht
            rw [N6_6.opp_sign, mul_neg, N4_5G.sign_sq] at h1; linarith
          rcases N1_1.mem_cl_cases hycl with rfl | ⟨w, hw, rfl⟩
          · exact absurd rfl hy_ne1
          · have hw_im : w.im = 0 := le_antisymm (not_lt.1 fun h => hy_not_half ⟨w, h, rfl⟩) hw
            have hw_re : w.re ≠ 0 := fun h0 => hy_ne0 (congrArg pt (Complex.ext h0 hw_im))
            have hw_opp : w.re ∈ s.opp.ray := by
              have hns : ¬ 0 < s.sign * w.re := fun hs => hy_not_s ⟨w.re, hs, congrArg pt (Complex.ext rfl hw_im.symm)⟩
              show 0 < s.opp.sign * w.re
              rw [N6_6.opp_sign]; nlinarith [mul_ne_zero (N4_5G.sign_ne s) hw_re]
            rw [← hqM_bank, ← hye]
            exact mem_image_of_mem _ ⟨w.re, hw_opp, congrArg pt (Complex.ext rfl hw_im.symm)⟩
        have hB_open : IsOpen (pt '' Metric.ball (s.opp.sign : ℂ) r) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
        obtain ⟨p, hpB, hpW⟩ := mem_closure_iff.1 (hMop_clW hx_Mop) _ hB_open ⟨(s.opp.sign : ℂ), Metric.mem_ball_self hr, rfl⟩
        obtain ⟨w, hwb, rfl⟩ := hpB
        obtain ⟨w', hw', hww⟩ := (hW_sub_halfU hpW).1
        have : w = w' := OnePoint.coe_injective hww.symm
        exact ⟨pt w, ⟨⟨w, ⟨hwb, this ▸ hw'⟩, rfl⟩, hW_sub_CW hpW⟩⟩
    obtain ⟨p₁, hp₁HB, hp₁qU⟩ := hHB_meets_qU
    obtain ⟨p₂, hp₂HB, hp₂CW⟩ := hHB_meets_CW
    have h1 : connectedComponentIn (half \ U.trace) p₁ = onSphere qU.dom := hqU_comp p₁ hp₁qU
    have h2 : connectedComponentIn (half \ U.trace) p₂ = C_W := connectedComponentIn_eq hp₂CW
    have h12 : p₂ ∈ connectedComponentIn (half \ U.trace) p₁ :=
      hHB_conn.isPreconnected.subset_connectedComponentIn hp₁HB hHB_sub hp₂HB
    rw [← h2, connectedComponentIn_eq h12, h1]
  have hWsub : W_dom ⊆ onSphere qU.dom := hCW_eq_qU ▸ hW_sub_CW
  refine ⟨hWsub, ?_⟩
  rw [trace_eq_ends_union_openTrace, hMh.1, hMh.2.1]
  rintro p ((rfl | rfl) | hpM)
  · exact hqU0 ▸ ChartChoice.chart_mem_closure hqU_sc N6_6.pt_zero_mem_closure_half
  · exact hqU1 ▸ ChartChoice.chart_mem_closure hqU_sc N17_2Chart.pole_mem
  · exact (closure_mono hWsub) (hMop_clW hpM)

/-! ### 2. Conjugated `A.retained.chart` equals `(incident M₁' s.opp.sign).chart ∘ dilation a` -/

/-- The strip chart `φ := exchange ∘ InverseOn qU.chart (closure half) ∘ qM.chart ∘ A.retained.chart ∘ exchange`
is a strip chart of `onSphere (incident M₁' s.opp.sign).dom` from `pt 0` to `pole`, and hence
differs from `(incident M₁' s.opp.sign).chart` on `closure half` by a positive dilation `a > 0`. -/
theorem retained_stripChart_eq_incident_dil {s : Side} {M : Curve} {A : Pass}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hAs : A.side = s) (hAg : A.good)
    (hMsub : M.trace ⊆ closure (onSphere (incident (A.arc.map (incident M s.sign).chart) s.opp.sign).dom))
    (hWsub : (incident M s.sign).chart '' onSphere A.retained.dom ⊆
      onSphere (incident (A.arc.map (incident M s.sign).chart) s.opp.sign).dom) :
    let qM := incident M s.sign
    let U := A.arc.map qM.chart
    let qU := incident U s.opp.sign
    let M₁ := M.map (InverseOn qU.chart (closure half))
    let M₁' := revEx M₁
    let φ : SphereMap := exchange ∘ InverseOn qU.chart (closure half) ∘ qM.chart ∘ A.retained.chart ∘ exchange
    ∃ a : ℝ, 0 < a ∧ EqOn φ ((incident M₁' s.opp.sign).chart ∘ dilation a) (closure half) := by
  intro qM U qU M₁ M₁' φ
  obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree hAs hAg
  obtain ⟨-, hqM, hqM_side, hqM_f, hqM_l, hqM0, hqM1, -, hqM_bank⟩ :=
    incident_side_of_free hMs hMh hMfree
  obtain ⟨-, hqU, hqU_side, hqU_f, hqU_l, hqU0, hqU1, -, hqU_bank⟩ :=
    incident_side_of_free hUs hUh hUfree
  obtain ⟨-, hAh, hAsimp, hAdisj, hret_of, hret_base, -, -⟩ := hAg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqM_pc := hqM.2.2.2.2.1.1.1.2
  have hqM_pi := hqM.2.2.2.2.1.2
  have hqU_pc := hqU.2.2.2.2.1.1.1.2
  have hqU_pi := hqU.2.2.2.2.1.2
  have hqM_sc : StripChart qM.chart (onSphere qM.dom) (pt 0) pole := by
    have h := hqM.2.2.2.2.1; rwa [hqM_f, hqM_l, hMh.1, hMh.2.1] at h
  have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole := by
    have h := hqU.2.2.2.2.1; rwa [hqU_f, hqU_l, hUh.1, hUh.2.1] at h
  have hret_side : A.retained.side = s.opp := by
    have hsub := hret_of.2.2.2.2.2.1; rw [hret_base, hAs] at hsub
    have hmem := hsub ⟨s.opp.sign, by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num, rfl⟩
    obtain ⟨t, ht, hte⟩ := hmem
    have : t = s.opp.sign := N4_5D.realPt_inj hte.symm
    subst this
    cases hs : s <;> cases hr : A.retained.side <;> rw [hs, hr] at ht <;>
      simp [Side.opp, Side.ray, Side.sign] at ht ⊢
  have hAdisj_r : Disjoint A.arc.realTrace s.opp.ray :=
    disjoint_left.2 fun x hx hxr => disjoint_left.1 (hAs ▸ hAdisj) hx ⟨x, hxr, rfl⟩
  have hret_fl := N14_1.first_last hAsimp hAh.1 hAh.2.1 hret_of (hret_side ▸ hAdisj_r)
  have hret_sc : StripChart A.retained.chart (onSphere A.retained.dom) (pt 0) pole := by
    have h := hret_of.2.2.2.2.1; rwa [hret_fl.1, hret_fl.2, hAh.1, hAh.2.1] at h
  -- Step 1: `g₁ := qM.chart ∘ A.retained.chart` is a `StripChart` of `W_dom := qM.chart '' onSphere A.retained.dom`
  set W_dom : Region := qM.chart '' onSphere A.retained.dom
  have hret_sub : onSphere A.retained.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hret_of hw).1
  have hpole_qM : pole ∉ onSphere qM.dom := ChartChoice.pole_not_mem hqM_sc
  have hg₁_sc : StripChart (qM.chart ∘ A.retained.chart) W_dom (pt 0) pole := by
    have h := N17_2Comp.stripChart_comp hpole_qM hqM_sc hret_sc hret_sub
    simpa [hqM0, hqM1] using h
  -- Step 2: Pull `g₁` back through `InverseOn qU.chart (closure half)` onto `V₀ := InverseOn qU.chart (closure half) '' W_dom ⊆ half`!
  set invU : SphereMap := InverseOn qU.chart (closure half)
  have hcl_qU : closure (onSphere qU.dom) = qU.chart '' closure half :=
    (N6_6Branch.closed_image hqU).symm
  have hW_cl : closure W_dom ⊆ qU.chart '' closure half :=
    (closure_mono hWsub).trans (le_of_eq hcl_qU)
  have hg₁_maps_cl : MapsTo (qM.chart ∘ A.retained.chart) (closure half) (qU.chart '' closure half) :=
    fun z hz => hW_cl (ChartChoice.chart_mem_closure hg₁_sc hz)
  have hK_qU : IsCompact (qU.chart '' closure half) := hK.image_of_continuousOn hqU_pc
  have hinvU_c : ContinuousOn invU (qU.chart '' closure half) :=
    N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
  have hinvU_i : InjOn invU (qU.chart '' closure half) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ he
    rw [N6_6Branch.inverse_at hqU hw₁, N6_6Branch.inverse_at hqU hw₂] at he; rw [he]
  have hinvU_half : ∀ p ∈ onSphere qU.dom, invU p ∈ half ∧ qU.chart (invU p) = p := fun p hp => by
    rw [← hqU_sc.1.1.1.2.2.1.image_eq] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rw [N6_6Branch.inverse_at hqU (subset_closure hz)]
    exact ⟨hz, rfl⟩
  set g₂ : SphereMap := invU ∘ qM.chart ∘ A.retained.chart
  set V₀ : Region := invU '' W_dom
  have hV₀_sub : V₀ ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩; exact (hinvU_half p (hWsub hp)).1
  have hpole_qU : pole ∉ onSphere qU.dom := ChartChoice.pole_not_mem hqU_sc
  have hU_conf := N17_2Chart.conformal hpole_qU hqU_sc
  have hU_inv_conf := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hU_conf
  have hg₂_sc : StripChart g₂ V₀ (pt 0) pole := by
    have hV₀_open : IsOpen V₀ := by
      have heq : V₀ = half ∩ (qU.chart ⁻¹' W_dom) := by
        ext z; constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hz, hqz⟩ := hinvU_half p (hWsub hp)
          exact ⟨hz, by change qU.chart (invU p) ∈ W_dom; rwa [hqz]⟩
        · rintro ⟨hz, hqz⟩
          refine ⟨qU.chart z, hqz, ?_⟩
          exact N6_6Branch.inverse_at hqU (subset_closure hz)
      rw [heq]
      have hW_open : IsOpen W_dom := hg₁_sc.1.1.1.2.1.1
      exact hqU_sc.1.1.1.2.2.2.1.isOpen_inter_preimage (OnePoint.isOpenMap_coe _ N1_1.isOpen_H) hW_open
    have hV₀_conn : IsConnected V₀ :=
      hg₁_sc.1.1.1.2.1.2.image invU (hinvU_c.mono (hWsub.trans (subset_closure.trans (le_of_eq hcl_qU))))
    have hbij : BijOn g₂ half V₀ := by
      refine ⟨fun z hz => ⟨_, hg₁_sc.1.1.1.2.2.1.mapsTo hz, rfl⟩,
        fun a ha b hb h => hg₁_sc.1.2 (subset_closure ha) (subset_closure hb)
          (hinvU_i (hg₁_maps_cl (subset_closure ha)) (hg₁_maps_cl (subset_closure hb)) h),
        fun v ⟨p, hp, hpe⟩ => ?_⟩
      obtain ⟨z, hz, rfl⟩ := hg₁_sc.1.1.1.2.2.1.surjOn hp
      exact ⟨z, hz, hpe⟩
    have hcont_cl : ContinuousOn g₂ (closure half) :=
      hinvU_c.comp hg₁_sc.1.1.2 hg₁_maps_cl
    have hdiff : ∀ z : ℂ, pt z ∈ half → g₂ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord g₂) z := by
      intro z hz _
      have hzH : z ∈ H := N17_2Chart.mem_half.1 hz
      have hpW : (qM.chart ∘ A.retained.chart) (pt z) ∈ W_dom := hg₁_sc.1.1.1.2.2.1.mapsTo hz
      have hpU : (qM.chart ∘ A.retained.chart) (pt z) ∈ onSphere qU.dom := hWsub hpW
      have hp_ne : (qM.chart ∘ A.retained.chart) (pt z) ≠ pole := fun h => hpole_qU (h ▸ hpU)
      have hW_ne : pole ∉ W_dom := fun h => hpole_qU (hWsub h)
      have hg₁_d : DifferentiableAt ℂ (localCoord (qM.chart ∘ A.retained.chart)) z :=
        hg₁_sc.1.1.1.2.2.2.2 z hz hp_ne
      have hU_openC : IsOpen {w : ℂ | pt w ∈ onSphere qU.dom} :=
        OnePoint.continuous_coe.isOpen_preimage _ hqU_sc.1.1.1.2.1.1
      have hloc_mem : localCoord (qM.chart ∘ A.retained.chart) z ∈ {w : ℂ | pt w ∈ onSphere qU.dom} := by
        show pt (value ((qM.chart ∘ A.retained.chart) (pt z))) ∈ onSphere qU.dom
        rwa [N17_2Chart.pt_value hp_ne]
      have hinv_d : DifferentiableAt ℂ (Function.invFunOn (localCoord qU.chart) H)
          (localCoord (qM.chart ∘ A.retained.chart) z) :=
        (hU_inv_conf.1 _ hloc_mem).differentiableAt (hU_openC.mem_nhds hloc_mem)
      have hev : localCoord g₂ =ᶠ[𝓝 z]
          Function.invFunOn (localCoord qU.chart) H ∘ localCoord (qM.chart ∘ A.retained.chart) := by
        filter_upwards [N1_1.isOpen_H.mem_nhds hzH] with w hw
        have hw' : pt w ∈ half := N17_2Chart.mem_half.2 hw
        have hpw : (qM.chart ∘ A.retained.chart) (pt w) ∈ onSphere qU.dom :=
          hWsub (hg₁_sc.1.1.1.2.2.1.mapsTo hw')
        obtain ⟨u, hu, huq⟩ := hinvU_half _ hpw
        have huH : u ∈ H := by
          induction u using OnePoint.rec with
          | infty => exact absurd hu N17_2Comp.pole_not_mem_half
          | coe c => exact N17_2Chart.mem_half.1 hu
        obtain ⟨c, rfl⟩ : ∃ c : ℂ, u = pt c := by
          induction u using OnePoint.rec with
          | infty => exact absurd hu N17_2Comp.pole_not_mem_half
          | coe c => exact ⟨c, rfl⟩
        have hloc_eq : localCoord (qM.chart ∘ A.retained.chart) w = localCoord qU.chart c := by
          show value ((qM.chart ∘ A.retained.chart) (pt w)) = value (qU.chart (pt c))
          rw [← huq]
          rfl
        change value (invU ((qM.chart ∘ A.retained.chart) (pt w))) =
          Function.invFunOn (localCoord qU.chart) H (localCoord (qM.chart ∘ A.retained.chart) w)
        rw [hloc_eq, hU_conf.2.leftInvOn_invFunOn (N17_2Chart.mem_half.1 hu)]
        -- `invU (qU.chart (pt c)) = pt c`
        have hinv_eq : invU ((qM.chart ∘ A.retained.chart) (pt w)) = pt c := by
          rw [← huq]; exact N6_6Branch.inverse_at hqU (subset_closure hu)
        rw [hinv_eq]; rfl
      exact (hinv_d.comp z hg₁_d).congr_of_eventuallyEq hev
    have h0 : g₂ (pt 0) = pt 0 := by
      change invU (qM.chart (A.retained.chart (pt 0))) = pt 0
      rw [hret_sc.1.2.1, hqM0, ← hqU0]
      exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half
    have h1 : g₂ pole = pole := by
      change invU (qM.chart (A.retained.chart pole)) = pole
      rw [hret_sc.1.2.2, hqM1, ← hqU1]
      exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem
    have hinj : InjOn g₂ (closure half) := fun a ha b hb h =>
      hg₁_sc.2 ha hb (hinvU_i (hg₁_maps_cl ha) (hg₁_maps_cl hb) h)
    exact ⟨⟨⟨⟨hg₁_sc.1.1.1.1, ⟨hV₀_open, hV₀_conn⟩, hbij, hcont_cl.mono subset_closure, hdiff⟩,
      hcont_cl⟩, h0, h1⟩, hinj⟩
  -- Step 3: Conjugate `g₂` by `exchange` on both sides to obtain `StripChart φ (exchange '' V₀) (pt 0) pole`!
  have hpole_half : pole ∉ half := N17_2Comp.pole_not_mem_half
  have hpole_V₀ : pole ∉ V₀ := fun h => hpole_half (hV₀_sub h)
  have hφ₁ : StripChart (g₂ ∘ exchange) V₀ pole (pt 0) := by
    have h := N17_2Comp.stripChart_comp hpole_V₀ hg₂_sc stripChart_exchange subset_rfl
    rw [hg₂_sc.1.1.1.2.2.1.image_eq, hg₂_sc.1.2.1, hg₂_sc.1.2.2] at h
    exact h
  have hφ_sc : StripChart φ (exchange '' V₀) (pt 0) pole := by
    have h := N17_2Comp.stripChart_comp hpole_half stripChart_exchange hφ₁ hV₀_sub
    simpa [exchange_pole, exchange_pt_zero, φ, g₂, Function.comp_assoc] using h
  -- Step 4: Identify the two banks of `φ` (`s.opp.physicalRay` and `M₁'.openTrace`) and apply `isBetween_unique` + `stripChart_unique`!
  have hMsub' : M.trace ⊆ qU.chart '' closure half := hcl_qU ▸ hMsub
  obtain ⟨hM₁s, hM₁st, hM₁fn, hM₁op⟩ := map_ends_and_openTrace hK_qU hMsub' hinvU_c hinvU_i hMs
  have hM₁h : halfChord M₁ :=
    ⟨by rw [hM₁st, hMh.1, ← hqU0]; exact N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half,
     by rw [hM₁fn, hMh.2.1, ← hqU1]; exact N6_6Branch.inverse_at hqU N17_2Chart.pole_mem, by
       rw [N17_2Chart.map_eq hK_qU hMsub' hinvU_c, N19_2.trace_ofRaw]
       rintro _ ⟨u, rfl⟩
       obtain ⟨y, hycl, hy⟩ := hMsub' (N17_2Chart.rep_mem_trace M u)
       change invU (M.rep u) ∈ closure half
       rw [← hy, N6_6Branch.inverse_at hqU hycl]; exact hycl⟩
  have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
    have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
  have hM₁r_tr := N3_2.trace_rev_subset isClosed_closure hM₁h.2.2
  obtain ⟨hM₁'s, hM₁'st, hM₁'fn, hM₁'op⟩ := map_ends_and_openTrace hK hM₁r_tr
    N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hM₁s)
  have hM₁'h : halfChord M₁' :=
    ⟨by rw [hM₁'st, start_rev_curve, hM₁h.2.1, exchange_pole],
     by rw [hM₁'fn, finish_rev_curve, hM₁h.1, exchange_pt_zero], by
       rw [revEx, N17_2Chart.map_eq hK hM₁r_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
       rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (hM₁r_tr (N17_2Chart.rep_mem_trace _ u))⟩
  have hM₁_op_rev : M₁.rev.openTrace = M₁.openTrace := openTrace_rev_curve hM₁s
  have hsopp_opp : s.opp.opp = s := by cases s <;> rfl
  have hbank_opp : bank φ s.opp = s.opp.physicalRay := by
    unfold bank
    have h1 : φ '' s.opp.physicalRay = exchange '' (invU '' (qM.chart '' (A.retained.chart '' (exchange '' s.opp.physicalRay)))) := by
      simp [φ, Set.image_comp]
    rw [h1, exchange_physicalRay s.opp, hsopp_opp]
    have hret_bank : A.retained.chart '' s.physicalRay = A.arc.openTrace := by
      have hb := hret_of.2.2.2.2.2.2.2.1; rw [hret_side, hsopp_opp] at hb
      simpa [Pocket.arc, hret_fl.1, hret_fl.2, N1_1.part_zero_one] using hb
    obtain ⟨-, -, -, hUop⟩ := map_ends_and_openTrace hK hAh.2.2 hqM_pc hqM_pi hAsimp
    have hqU_bank_s : qU.chart '' s.physicalRay = U.openTrace := by
      have hb := hqU_bank; rwa [hsopp_opp] at hb
    rw [hret_bank, ← hUop, ← hqU_bank_s]
    have hinv_s : invU '' (qU.chart '' s.physicalRay) = s.physicalRay := by
      ext z; simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hycl : y ∈ closure half := by obtain ⟨x, -, rfl⟩ := hy; exact N9_8.realPt_mem_closure_half x
        rwa [N6_6Branch.inverse_at hqU hycl]
      · intro hz
        have hzcl : z ∈ closure half := by obtain ⟨x, -, rfl⟩ := hz; exact N9_8.realPt_mem_closure_half x
        exact ⟨qU.chart z, ⟨z, hz, rfl⟩, N6_6Branch.inverse_at hqU hzcl⟩
    rw [hinv_s, exchange_physicalRay s]
  have hbank_s : bank φ s = M₁'.openTrace := by
    unfold bank
    have h1 : φ '' s.physicalRay = exchange '' (invU '' (qM.chart '' (A.retained.chart '' (exchange '' s.physicalRay)))) := by
      simp [φ, Set.image_comp]
    rw [h1, exchange_physicalRay s]
    have hret_base_eq : A.retained.chart '' s.opp.physicalRay = s.opp.physicalRay := by
      have hb := hret_base; unfold Pocket.base bank at hb; rwa [hret_side, hAs] at hb
    rw [hret_base_eq, hqM_bank, ← hM₁op, ← hM₁_op_rev, ← hM₁'op]
  -- Check `Disjoint M₁'.realTrace s.opp.ray` (since `M₁'` misses `U.openTrace`? Wait: `bank φ s.opp = s.opp.physicalRay`
  -- and `bank φ s = M₁'.openTrace`, and `φ` is injective on `closure half`, so `Disjoint M₁'.openTrace s.opp.physicalRay`!)
  have hM₁'_free : Disjoint M₁'.realTrace s.opp.ray := by
    refine disjoint_left.2 fun x hx hxr => ?_
    change realPt x ∈ M₁'.trace at hx
    have hx_ne0 : realPt x ≠ pt 0 := fun h => by
      have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h)
      rw [this] at hxr; simp [Side.ray] at hxr
    have hx_ne1 : realPt x ≠ pole := OnePoint.coe_ne_infty _
    have hx_open : realPt x ∈ M₁'.openTrace := by
      rw [trace_eq_ends_union_openTrace, hM₁'h.1, hM₁'h.2.1] at hx
      rcases hx with (h | h) | h
      · exact absurd h hx_ne0
      · exact absurd h hx_ne1
      · exact h
    rw [← hbank_s] at hx_open
    have hx_opp : realPt x ∈ bank φ s.opp := hbank_opp.symm ▸ ⟨x, hxr, rfl⟩
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, he₁⟩ := hx_open
    obtain ⟨_, ⟨t₂, ht₂, rfl⟩, he₂⟩ := hx_opp
    have h12 : t₁ = t₂ := N4_5D.realPt_inj (hφ_sc.2 (N9_8.realPt_mem_closure_half t₁)
      (N9_8.realPt_mem_closure_half t₂) (he₁.trans he₂.symm))
    rw [h12] at ht₁
    have h1 : 0 < s.sign * t₂ := ht₁
    have h2 : 0 < s.opp.sign * t₂ := ht₂
    rw [N6_6.opp_sign] at h2; linarith
  -- Build `q' := incident M₁' s.opp.sign` and compare `exchange '' V₀` with `onSphere q'.dom` via `isBetween_unique`!
  set q' := incident M₁' s.opp.sign
  obtain ⟨-, hq', hq'_side, hq'_f, hq'_l, -, -, hq'_base, hq'_bank⟩ :=
    incident_side_of_free hM₁'s hM₁'h hM₁'_free
  have hq'_sc : StripChart q'.chart (onSphere q'.dom) (pt 0) pole := by
    have h := hq'.2.2.2.2.1; rwa [hq'_f, hq'_l, hM₁'h.1, hM₁'h.2.1] at h
  have hq'_base_eq : bank q'.chart s.opp = s.opp.physicalRay := by
    have hb := hq'_base; unfold Pocket.base at hb; rwa [hq'_side] at hb
  have hq'_bank_s : bank q'.chart s = M₁'.openTrace := by
    have hb := hq'_bank; rwa [hsopp_opp] at hb
  have hreg_eq : exchange '' V₀ = onSphere q'.dom := by
    cases s with
    | left =>
      have hB1 : IsBetween M₁' (alongRay .right) (exchange '' V₀) φ :=
        ⟨by rw [hM₁'h.1, hM₁'h.2.1]; exact hφ_sc,
         (alongRay_start .right).trans hM₁'h.1.symm, (alongRay_finish .right).trans hM₁'h.2.1.symm,
         hbank_s, by rw [alongRay_openTrace]; exact hbank_opp⟩
      have hB2 : IsBetween M₁' (alongRay .right) (onSphere q'.dom) q'.chart :=
        ⟨by rw [hM₁'h.1, hM₁'h.2.1]; exact hq'_sc,
         (alongRay_start .right).trans hM₁'h.1.symm, (alongRay_finish .right).trans hM₁'h.2.1.symm,
         hq'_bank_s, by rw [alongRay_openTrace]; exact hq'_base_eq⟩
      exact isBetween_unique hM₁'h.1 hM₁'h.2.1 hB2 hB1
    | right =>
      have hB1 : IsBetween (alongRay .left) M₁' (exchange '' V₀) φ :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hφ_sc,
         hM₁'h.1.trans (alongRay_start .left).symm, hM₁'h.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hbank_opp, hbank_s⟩
      have hB2 : IsBetween (alongRay .left) M₁' (onSphere q'.dom) q'.chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hq'_sc,
         hM₁'h.1.trans (alongRay_start .left).symm, hM₁'h.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hq'_base_eq, hq'_bank_s⟩
      exact isBetween_unique (alongRay_start .left) (alongRay_finish .left) hB2 hB1
  rw [hreg_eq] at hφ_sc
  exact N17_2Chart.stripChart_unique (ChartChoice.pole_not_mem hq'_sc) hφ_sc hq'_sc

end IGBlueprint.Lib.N7_4
