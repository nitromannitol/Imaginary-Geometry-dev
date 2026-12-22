import IGBlueprint.Lib.N17_1FinPair
import IGBlueprint.Lib.N16_1FinMatch
import IGBlueprint.Lib.N16_1FinLeft
import InteractingSLE.Spec.Supplement.WalkTchTrans

/-!
# Node 17.1: the domain left of the first arm

`dom_off`: the pocket of the arm over `-1` misses the past. `future_chart`: after the first visit of `-1` the
chart of the remaining domain, read through `z ↦ -1/z - 1`, is the chart of this pocket up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture
open IGBlueprint.Lib.N16_1Fin (bext seg_real good_trace attain continuous_bext mid_bank Mob mob_turn mob_mob mob_dilation
  mob_zero mob_pole mob_real mob_blow turn_pole turn_zero turn_real First mob)
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv fwdHull)

/-! ### Boundary values without a live right axis -/

section Bank

variable {a : Stage} {t : ℝ≥0}

/-- The end of the image of the hull. -/
local notation "ell" => N16_1Fin.ell

theorem bext_alive (ha : a ∈ GoodSt) {y : ℝ} (hy : Alive a.toDrive.realDriver y t) :
    bext a t ((gImg a.toDrive.realDriver y t - a.toDrive.realDriver t : ℝ) : ℂ) = y := by
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  have hB := (good_trace ha).hasBdryLimits hW hW0 (NNReal.coe_nonneg t)
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hW hW0 (NNReal.coe_nonneg t)
    (by simp [Hbar] : (y : ℂ) ∈ Hbar) (WangWu.isForwardSol_of_alive hW hy)
  have : gImg a.toDrive.realDriver y t - a.toDrive.realDriver t = cflow a.toDrive.realDriver y t := by
    unfold gImg; ring
  rw [this]
  exact he

/-- **The right bank is free.** -/
theorem right_free (ha : a ∈ GoodSt) (ht : 0 < t) (hf : ∀ y > 0, a.η t ≠ ((y : ℝ) : ℂ)) {v : ℝ}
    (hv : ell a t < v) :
    ∃ y > 0, segChart (a.segment t) (realPt v) = realPt y ∧ realPt y ∉ (a.segment t).trace := by
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  obtain ⟨y, hy, hal, hyg⟩ := attain hW (NNReal.coe_nonneg t) (x := 0) (c := v + a.toDrive.realDriver t)
    (by unfold N16_1Fin.ell at hv; linarith)
  refine ⟨y, hy, ?_, ?_⟩
  · have h := bext_alive ha hal
    rw [hyg, add_sub_cancel_right] at h
    rw [seg_real ha ht, h]
    rfl
  · rw [trace_segment ha ht]
    rintro ⟨_, ⟨s, hs, rfl⟩, he⟩
    have he' : a.η s = (y : ℂ) := OnePoint.coe_injective he
    rcases hs.2.lt_or_eq with h1 | rfl
    · exact Theorem14.WalkTch.not_isForwardSol_of_trace (good_trace ha) hW hW0 (s := (s : ℝ)) (NNReal.coe_nonneg s)
        (NNReal.coe_lt_coe.2 h1) (by rw [Real.toNNReal_coe]; exact he') ⟨_, WangWu.isForwardSol_of_alive hW hal⟩
    · exact hf y hy he'

/-- **The points between are not free.** -/
theorem mid_free (ha : a ∈ GoodSt) (ht : 0 < t) {U : Region}
    (hc : ChordChart (segChart (a.segment t)) U (a.segment t).finish pole) {v : ℝ} (hv : v ∈ Ioo 0 (ell a t))
    {y : ℝ} (hy : y ≠ 0) (h : segChart (a.segment t) (realPt v) = realPt y) {N : Set Sph} (hN : IsOpen N)
    (hvN : realPt y ∈ N) : ¬ N ∩ half ⊆ U := by
  intro hNU
  have hbd : ∀ p ∈ U, ∃ z ∈ H, p = segChart (a.segment t) (pt z) := by
    intro p hp
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hc.1.1.2.2.1.surjOn hp
    exact ⟨z, hz, rfl⟩
  have h1 := mid_bank ha ht hv hy h
  have hN' : IsOpen (pt ⁻¹' N) := hN.preimage OnePoint.continuous_coe
  obtain ⟨w, hwN, hwK⟩ := mem_closure_iff.1 h1 _ hN' hvN
  have hwH : w ∈ H := hwK.1
  obtain ⟨z, hz, e⟩ := hbd _ (hNU ⟨hwN, w, hwH, rfl⟩)
  rw [segChart_spec ha ht (subset_closure ⟨z, hz, rfl⟩), (zipChart_spec ha ht).2 z hz] at e
  have h2 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (realDriver_cont ha.2.2.1.1)
    (realDriver_zero' ha.2.2.2) (NNReal.coe_nonneg t) hz
  have e' : w = fwdMapInv a.toDrive.realDriver t z := OnePoint.coe_injective e
  rw [e'] at hwK
  exact h2.2 hwK

end Bank

/-! ### The pocket of the arm misses the past -/

theorem dom_off {A R p : Curve} {q : Pocket} (h : Inc A q) (hl : landed A) (hF : Front (escaping A) R p) :
    Disjoint (onSphere q.dom) p.trace := by
  obtain ⟨y, hy, hf, hL⟩ := land_of hl
  have hs := h.spec.1
  have hLH : ∀ z ∈ H, z ∈ (escaping A).finiteTrace → z ∈ A.finiteTrace := by
    intro z hz hm
    have h1 : pt z ∈ (escaping A).trace := hm
    rw [esc_trace hL] at h1
    rcases h1 with h1 | h1 | ⟨x, -, h1⟩
    · exact h1
    · exact absurd h1 (OnePoint.coe_ne_infty _)
    · have h2 : (0 : ℝ) < z.im := hz
      rw [← OnePoint.coe_injective h1] at h2
      simp at h2
  have hAL : A.finiteTrace ⊆ (escaping A).finiteTrace := fun z hz => by
    show pt z ∈ (escaping A).trace
    rw [esc_trace hL]; exact Or.inl hz
  have hE : H \ A.finiteTrace = H \ (escaping A).finiteTrace := by
    ext z
    exact ⟨fun h => ⟨h.1, fun hm => h.2 (hLH z h.1 hm)⟩, fun h => ⟨h.1, fun hm => h.2 (hAL hm)⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hm
  have hz0 := N9_8.dom_subset hs hz
  obtain ⟨z1, hz1, he⟩ := hs.2.2.2.1
  have h1 : z ∈ leftSideOf (escaping A).finiteTrace := by
    refine ⟨hE ▸ hz0, -1, by norm_num, fun hm => ?_, ?_⟩
    · have h1 : realPt (-1) ∈ (escaping A).trace := hm
      rw [esc_trace hL] at h1
      rcases h1 with h1 | h1 | ⟨x, hx, h1⟩
      · exact h.off (by norm_num) le_rfl h1
      · exact absurd h1 (OnePoint.coe_ne_infty _)
      · rw [N9_8.realPt_injective h1] at hx
        linarith [show (-1 : ℝ) ≤ y from hx]
    · have h2 : connectedComponentIn (QuantumZipper.H \ (escaping A).finiteTrace) z = points q.dom := by
        have h3 : z ∈ connectedComponentIn (H \ A.finiteTrace) z1 := he ▸ hz
        rw [he, connectedComponentIn_eq h3]
        exact congrArg (fun S => connectedComponentIn S z) hE.symm
      rw [h2]
      have h3 := N6_6Region.base_closure hs h.spec.2.1
      have h4 := (OnePoint.isOpenMap_coe.preimage_closure_eq_closure_preimage
        OnePoint.continuous_coe (onSphere q.dom)).subset (show ((-1 : ℝ) : ℂ) ∈ _ from h3)
      rwa [show ((↑) : ℂ → Sph) ⁻¹' onSphere q.dom = points q.dom from
        preimage_image_eq _ OnePoint.coe_injective] at h4
  rw [← hF.sideL] at h1
  exact h1.1.2 hm

/-! ### The chart of the future -/

theorem dilation_real (a t : ℝ) : dilation a (realPt t) = realPt (a * t) := by
  show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
  push_cast; rfl

/-- **The chart of the future is the chart of the pocket of the arm.** -/
theorem future_chart {A : Curve} {q : Pocket} (h : Inc A q) {a : Stage} {t : ℝ≥0} (hf : First a t 1)
    (hin : A.trace ⊆ ((a.segment t).map (N16_1Fin.turn 1)).trace)
    (hoff : Disjoint (onSphere q.dom) ((a.segment t).map (N16_1Fin.turn 1)).trace)
    (hgap : ∀ x : ℝ, -1 ≤ x → x < 0 → realPt x ∉ ((a.segment t).map (N16_1Fin.turn 1)).trace) :
    EqOn ((N16_1Fin.turn 1 ∘ (segChart (a.segment t) ∘ mob (N16_1Fin.ell a t)⁻¹)) ∘ dilation (N16_1Fin.ell a t))
      q.chart (closure half) := by
  set ℓ := N16_1Fin.ell a t with hℓd
  have hℓ : 0 < ℓ := hf.ell_pos
  set ψ := segChart (a.segment t) with hψ
  set T := N16_1Fin.turn 1 with hTd
  set P := (a.segment t).map T with hP
  have hT : Mob T := mob_turn 1
  have hs := h.spec.1
  have hPt : P.trace = T '' (a.segment t).trace := N6_3Fin.map_trace_of hT.cont _
  obtain ⟨U, hU, hc⟩ := segChart_chord hf.good hf.pos
  have hfin : (a.segment t).finish = realPt (-1) := by
    rw [N6_4Fin.finish_segment hf.good hf.pos, hf.at_]; rfl
  have hc' := hc
  rw [hfin, ← hψ] at hc
  obtain ⟨hU1, hU2⟩ := comp_closed hU
  have hE₁ : Extended (T ∘ (ψ ∘ mob ℓ⁻¹)) half (T '' U) :=
    hT.post (hU1.trans sdiff_subset) ((mob_mob ℓ⁻¹).pre hc.1)
  have hE := (mob_dilation hℓ).pre hE₁
  have hdh : onSphere q.dom ⊆ half := (N6_6Region.dom_in hs).trans sdiff_subset
  have hψcl : ∀ w ∈ closure half, ψ w ∈ closure U := fun w hw => by
    have := hc.1.2.image_closure (mem_image_of_mem ψ hw)
    rwa [hc.1.1.2.2.1.image_eq] at this
  have hTcl : ∀ w ∈ closure U, T w ∈ closure (T '' U) := fun w hw =>
    hT.cont.continuousOn.image_closure (mem_image_of_mem T hw)
  have hTpole : T pole = realPt (-1) := by rw [hTd, N16_1Fin.turn_pole, inv_one]
  have hm1 : realPt (-1) ∉ P.trace := hgap (-1) le_rfl (by norm_num)
  -- the domains agree
  have hD : T '' U = onSphere q.dom := by
    refine N6_6Region.region_at (C := P) (x := -1) hE₁.1.2.1 (N6_6Region.dom_region hs) ?_
      (fun z hz => ⟨hdh hz, Set.disjoint_left.1 hoff hz⟩) ?_ ?_ hm1 ?_ (N6_6Region.base_closure hs h.spec.2.1)
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨hT.half.mapsTo (hU1 hu).1, ?_⟩
      rw [hPt]
      rintro ⟨u', hu', he⟩
      exact (hU1 hu).2 (hT.bij.1 he ▸ hu')
    · rintro z ⟨hz, hzh, hzP⟩
      obtain ⟨u, rfl⟩ := hT.bij.2 z
      have h1 : u ∈ closure U := by
        have h2 : hT.homeo '' closure U = closure (T '' U) := hT.homeo.image_closure U
        rw [← h2] at hz
        obtain ⟨u', hu', he⟩ := hz
        exact hT.bij.1 he ▸ hu'
      refine mem_image_of_mem T (hU2 ⟨h1, ?_, fun h => hzP (hPt ▸ mem_image_of_mem T h)⟩)
      obtain ⟨u', hu', hu''⟩ := hT.half.surjOn hzh
      exact hT.bij.1 hu'' ▸ hu'
    · exact fun z hz => N6_6Region.dom_closed hs ⟨hz.1, hz.2.1, fun h => hz.2.2 (hin h)⟩
    · have h1 := hTcl _ (hψcl pole N17_2Chart.pole_mem)
      rwa [hc.2.2, hTpole] at h1
  rw [hD] at hE
  -- values
  have key : ∀ t : ℝ, 1 + ℓ⁻¹ * (ℓ * t) = 1 + t := fun t => by field_simp
  have hval : ∀ t : ℝ, 1 + t ≠ 0 → ((T ∘ (ψ ∘ mob ℓ⁻¹)) ∘ dilation ℓ) (realPt t) =
      T (ψ (realPt (ℓ * t / (1 + t)))) := fun t ht => by
    show T (ψ (mob ℓ⁻¹ (dilation ℓ (realPt t)))) = _
    rw [dilation_real, mob_real (by rw [key]; exact ht), key]
  have hmk : ((T ∘ (ψ ∘ mob ℓ⁻¹)) ∘ dilation ℓ) (realPt (-1)) = realPt (-1) := by
    show T (ψ (mob ℓ⁻¹ (dilation ℓ (realPt (-1))))) = _
    rw [dilation_real, mob_blow (by linarith) (by rw [key]; norm_num), hc.2.2, hTpole]
  refine N6_6.eqOn_of_signs (T := A.trace) (σ := -1) (by norm_num) hE hs.2.2.2.2.1.1.1 hs.2.2.2.2.1.2
    (fun _ hu h => N17_2Comp.pole_not_mem_half (h ▸ hdh hu)) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) (fun t ht => ?_) ?_ (hmk.trans h.mark.symm)
  · have ht' : t < 0 := by linarith
    refine fun hm => ?_
    have hm := hin hm
    rcases lt_trichotomy t (-1) with h1 | rfl | h1
    · rw [hval t (by linarith)] at hm
      obtain ⟨y, -, h2, h3⟩ := right_free hf.good hf.pos (fun y hy he => by
        rw [hf.at_] at he
        have := Complex.ofReal_injective he
        linarith) (v := ℓ * t / (1 + t)) (by
          rw [lt_div_iff_of_neg (by linarith)]; nlinarith)
      rw [← hψ] at h2
      rw [h2, hPt] at hm
      obtain ⟨u, hu, he⟩ := hm
      exact h3 (hT.bij.1 he ▸ hu)
    · rw [hmk] at hm; exact hm1 hm
    · rw [hval t (by linarith)] at hm
      obtain ⟨y, hy, h2⟩ := N16_1Fin.left_bank hf.good hf.pos one_pos hf.at_ hf.first
        (v := ℓ * t / (1 + t)) (div_neg_of_neg_of_pos (by nlinarith) (by linarith))
      rw [← hψ] at h2
      rw [h2, hTd, turn_real 1 (by linarith), inv_one] at hm
      have h3 : y⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      have h4 : -1 < y⁻¹ := by
        have h6 : (-y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        rw [inv_neg] at h6; linarith
      exact hgap (-y⁻¹ - 1) (by linarith) (by linarith) hm
  · have ht' : 0 < t := by linarith
    have hv : ℓ * t / (1 + t) ∈ Ioo 0 ℓ := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    rw [hval t (by linarith)]
    set v := ℓ * t / (1 + t) with hvd
    have hsm : realPt v ∈ closure half := N9_8.realPt_mem_closure_half v
    have hcl : T (ψ (realPt v)) ∈ closure (onSphere q.dom) := hD ▸ hTcl _ (hψcl _ hsm)
    rcases N6_6Region.closed_cases hs hcl with h1 | h1 | ⟨r, -, h1⟩
    · exfalso
      rw [← hD] at h1
      obtain ⟨u, hu, he⟩ := h1
      have hu' : ψ (realPt v) ∈ U := hT.bij.1 he ▸ hu
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hc.1.1.2.2.1.surjOn hu'
      rw [hψ, segChart_spec hf.good hf.pos hsm, segChart_spec hf.good hf.pos (subset_closure ⟨z, hz, rfl⟩)] at e
      exact zipChart_ne hf.good hf.pos hsm (N7_3Fin.realPt_not_half v) hz e.symm
    · exfalso
      have hnA := Set.disjoint_left.1 hs.2.2.2.2.2.2.1 h1
      have hbc := N6_6Region.base_closure hs h1
      obtain ⟨s, -, hse⟩ := hs.2.2.2.2.2.1 h1
      rw [← hse] at hnA hbc
      obtain ⟨N, hNo, hsN, hNd⟩ := N6_6Region.half_near (N6_6Region.dom_region hs).1 (N6_6Region.dom_closed hs)
        hnA hbc hdh
      have hpole : ψ (realPt v) ≠ pole := by
        rw [hψ, seg_real hf.good hf.pos]; exact OnePoint.coe_ne_infty _
      have hch : ψ (realPt v) ∈ closure half := closure_mono (hU1.trans sdiff_subset) (hψcl _ hsm)
      rcases N5_2Fin.closure_half_cases' hch with h2 | h2 | ⟨y, h2⟩
      · have := hT.half.mapsTo h2
        rw [← hse] at this
        exact N7_3Fin.realPt_not_half s this
      · exact hpole h2
      · have hy : y ≠ 0 := by
          rintro rfl
          rw [h2, show realPt 0 = pt 0 from N7_3Fin.realPt_zero, hTd, N16_1Fin.turn_zero] at hse
          exact OnePoint.coe_ne_infty _ hse
        refine mid_free hf.good hf.pos hc' hv hy h2 (hNo.preimage hT.cont) ?_ ?_
        · show T (realPt y) ∈ N
          rw [← h2, ← hse]; exact hsN
        · rintro u ⟨hu, huh⟩
          have h3 := hNd ⟨hu, hT.half.mapsTo huh⟩
          rw [← hD] at h3
          obtain ⟨u', hu', he⟩ := h3
          exact hT.bij.1 he ▸ hu'
    · rw [← h1]; exact N9_8.run_mem_trace A r
  · exact Set.disjoint_left.1 hs.2.2.2.2.2.2.1 ⟨_, ⟨t, h.ray (by linarith), rfl⟩, rfl⟩
  · have h1 : q.chart (realPt t) ∈ bank q.chart q.side.opp := by
      refine ⟨_, ⟨t, ?_, rfl⟩, rfl⟩
      rw [h.side]
      show (0 : ℝ) < 1 * t
      linarith
    rw [hs.2.2.2.2.2.2.2.1] at h1
    have h2 := image_mono Ioo_subset_Icc_self h1
    have h3 : (A.part q.first q.last).trace = A.run '' Icc q.first q.last :=
      N15_1.trace_part A hs.1 hs.2.1.le hs.2.2.1
    have h4 : q.chart (realPt t) ∈ (A.part q.first q.last).trace := h2
    rw [h3] at h4
    obtain ⟨r, -, hr⟩ := h4
    rw [← hr]; exact N9_8.run_mem_trace A r
  · rw [N5_3Fin.chart_zero hs]; exact N9_8.run_mem_trace A _

end IGBlueprint.Lib.N17_1Fin
