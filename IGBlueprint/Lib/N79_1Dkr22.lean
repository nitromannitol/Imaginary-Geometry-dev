import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr18
import IGBlueprint.Lib.N79_1Dkr21

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 20773 to 21409. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_P31_rayAnalytic

section Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.RadSew IGBlueprint.Lib.N20_0
open Set Filter Topology Metric
open scoped NNReal Real
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.PieceRay

theorem norm_mobInv_sub_pole {A C : ℝ} (hA : 0 < A) {p z : ℂ} (hp : ‖p‖ = 1) (hz : 0 < z.im)
    {B : ℝ} (hB : ‖z‖ ≤ B) : 2 / ((B + |C|) / A + 1) ≤ ‖mobInv A C p z - p‖ := by
  set q : ℂ := (z - C) / A with hq
  have hne : q + Complex.I ≠ 0 := q_add_I_ne hA hz
  have he : mobInv A C p z - p = p * (-(2 * Complex.I) / (q + Complex.I)) := by
    have : (q - Complex.I) / (q + Complex.I) - 1 = -(2 * Complex.I) / (q + Complex.I) := by
      field_simp
      ring
    rw [mobInv, ← hq, ← this]
    ring
  have hn : ‖mobInv A C p z - p‖ = 2 / ‖q + Complex.I‖ := by
    rw [he, norm_mul, hp, one_mul, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_two]
  rw [hn]
  refine div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.2 hne) ?_
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_I]
  refine add_le_add ?_ le_rfl
  rw [hq, norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
  refine div_le_div_of_nonneg_right ?_ hA.le
  refine (norm_sub_le _ _).trans (add_le_add hB ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem tracedFromGen : TracedFromGen := by
  intro W T hW hT hTπ hcl hg
  have hT0 : 0 ≤ T := hT.le
  have hW' : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hT0 hW' hk (W 0 - π)
  have hθb : ∀ r ∈ Icc (0 : ℝ) T, |θ r - (W 0 - π)| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) T, 1 / 2 ≤ Real.sin ((W r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := abs_lt.1 (hcl r hr)
    have h2 := abs_le.1 (hθb r hr)
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
  have hpole := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) T, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hw, hA0, hC0⟩ :=
    exists_window hT0 hW' hpole hsep (A₀ := 1) one_pos (-(zc θ W 0))
  have hc0 : chordDriver A C θ W u T 0 = 0 := by
    rw [hw.chordDriver_zero, wch, hA0, hC0]; ring
  have hz : shiftW W 0 = W := funext fun r => by simp [shiftW]
  unfold TracedShortWindow
  rw [hz]
  refine ⟨θ, A, C, u, hw, hc0, ?_⟩
  have hUc : Continuous (chordDriver A C θ W u T) := hw.continuous_chordDriver
  have hA : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT0⟩
  have hm : StrictMonoOn u (Icc 0 T) := hw.strictMonoOn_u
  have huc := hw.continuousOn_u
  have hu0 := hw.u_zero
  set p : ℂ := cis (θ 0) with hp
  have hpn : ‖p‖ = 1 := by rw [hp, cis, Complex.norm_exp_ofReal_mul_I]
  have hp0 : p ≠ 0 := by
    intro h; rw [h, norm_zero] at hpn; exact zero_ne_one hpn
  set M0 : ℂ → ℂ := mob (A 0) (C 0) p with hM0
  set M : ℂ → ℂ := mobInv (A 0) (C 0) p with hM
  set τ : ℝ → ℝ := invClock u T with hτ
  have hcont : ∀ t : ℝ≥0, ContinuousOn (radialInv W t) (closure D) := fun t => (hg.2 t).1
  have htipD : ∀ t : ℝ≥0, radialTip W t ∈ closure D := by
    intro t
    have h := ((hcont t) _ (mem_closure_D_cis (W t))).mono subset_closure
    have hmaps : MapsTo (radialInv W t) D D := fun w hw' => radialInv_mem_D hW hw'
    exact h.mem_closure (mem_closure_D_cis (W t)) hmaps
  have hne : ∀ t : ℝ≥0, (t : ℝ) ≤ T → radialTip W t ≠ p := by
    intro t ht heq
    have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
    set v := cis (W t) with hv
    have hvD : v ∈ closure D := mem_closure_D_cis _
    have hval : Tendsto (radialInv W t) (𝓝[D] v) (𝓝 p) := by
      rw [← heq]; exact ((hcont t) v hvD).mono subset_closure
    set G : ℂ → ℂ := mob (A t) (C t - wch A C θ W t) (cis (θ t)) with hG
    have hsept : Real.sin ((θ t - W (t : ℝ).toNNReal) / 2) ≠ 0 := hw.sep t htm
    have hGv : G v = 0 := by
      have hc := cay_cis hsept
      simp only [Real.toNNReal_coe] at hc
      simp only [G, mob_eq, v, hc, wch, zc, Real.toNNReal_coe]
      push_cast; ring
    have hpv : cis (θ t) - v ≠ 0 := by
      have := cis_sub_ne hsept
      simpa only [Real.toNNReal_coe] using this
    have hGc : ContinuousAt G v := continuousAt_mob _ _ hpv
    have hsmall : ∀ᶠ w in 𝓝[D] v, ‖G w‖ ≤ 1 := by
      have h := hGc.norm.tendsto
      rw [hGv, norm_zero] at h
      exact nhdsWithin_le_nhds (h.eventually (eventually_le_nhds one_pos))
    obtain ⟨K, hK⟩ := exists_norm_fwdMapInv_sub_le hUc hc0 (t := u t) (hw.u_mem htm).1
    have : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hvD
    have hev : ∀ᶠ w in 𝓝[D] v, 2 / ((1 + K + |C 0|) / A 0 + 1) ≤ dist (radialInv W t w) p := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with w hsw hwD
      have hGH : G w ∈ QuantumZipper.H := im_mob_pos (hw.A_pos t htm) (norm_cis _)
        (by simpa [D, Metric.mem_ball, dist_zero_right] using hwD)
      have hFH := QuantumZipper.RS.fwdMapInv_mem_H hUc hc0 (hw.u_mem htm).1 hGH
      rw [hw.radialInv_eq hc0 ht hwD, dist_eq_norm]
      refine norm_mobInv_sub_pole hA hpn hFH ?_
      have h1 := hK (G w) hGH
      have h2 := norm_le_norm_add_norm_sub' (QuantumZipper.fwdMapInv (chordDriver A C θ W u T) (u t) (G w))
        (G w)
      linarith
    have hK0 : 0 ≤ K := by
      have h1 := hK Complex.I (show (0 : ℝ) < Complex.I.im by simp)
      exact (norm_nonneg _).trans h1
    have hδ : (0 : ℝ) < 2 / ((1 + K + |C 0|) / A 0 + 1) := by
      have : 0 ≤ (1 + K + |C 0|) / A 0 :=
        div_nonneg (by linarith [abs_nonneg (C 0)]) hA.le
      exact div_pos two_pos (by linarith)
    have hlim := hval.dist (tendsto_const_nhds (x := p))
    rw [dist_self] at hlim
    exact absurd (ge_of_tendsto hlim hev) (not_le.2 hδ)
  have hτ0 : τ 0 = 0 := by
    have h := invClock_clock hT0 huc hm hu0 (s := 0) ⟨le_rfl, hT0⟩
    rwa [hu0] at h
  have hτc : Continuous τ := continuous_invClock hT0 huc hm hu0
  have hτm : Monotone τ := (strictMono_invClock hT0 huc hm hu0).monotone
  have hτs : ∀ s ∈ Icc 0 (u T), τ s ∈ Icc 0 T ∧ u (τ s) = s := fun s hs =>
    invClock_spec hT0 huc hu0 hs
  have hτn : ∀ s ∈ Icc 0 (u T), ((τ s).toNNReal : ℝ) = τ s := fun s hs =>
    Real.coe_toNNReal _ (hτs s hs).1.1
  set η : ℝ → ℂ := fun s => M0 (radialTip W (τ s).toNNReal) with hη
  have hηc : ContinuousOn η (Icc 0 (u T)) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Continuous fun s => radialTip W (τ s).toNNReal :=
      hg.1.comp (continuous_real_toNNReal.comp hτc)
    refine (continuousAt_mob _ _ ?_).comp h1.continuousAt
    refine sub_ne_zero.2 (Ne.symm (hne _ ?_))
    rw [hτn s hs]; exact (hτs s hs).1.2
  refine ⟨η, ?_, hηc.mono Ico_subset_Icc_self, fun s hs0 hsT => ?_⟩
  · have h0 : (τ 0).toNNReal = 0 := by rw [hτ0, Real.toNNReal_zero]
    have hs0 : Real.sin ((θ 0 - W (0 : ℝ).toNNReal) / 2) ≠ 0 := hsep 0 ⟨le_rfl, hT0⟩
    have hc := cay_cis hs0
    rw [Real.toNNReal_zero] at hc
    change M0 (radialTip W (τ 0).toNNReal) = 0
    rw [h0, N20_2.radialTip_time_zero (hg.2 0), hM0, mob_eq, hp, hc, hA0, hC0, zc,
      Real.toNNReal_zero]
    push_cast; ring
  have hsm : s ∈ Icc 0 (u T) := ⟨hs0, hsT.le⟩
  obtain ⟨hτsm, huτ⟩ := hτs s hsm
  set t : ℝ≥0 := (τ s).toNNReal with ht
  have htc : (t : ℝ) = τ s := hτn s hsm
  have htT : (t : ℝ) ≤ T := htc ▸ hτsm.2
  have hut : u t = s := by rw [htc, huτ]
  set K : Set ℂ := η '' Icc 0 s with hK
  have hsub : Icc 0 s ⊆ Icc 0 (u T) := Icc_subset_Icc_right hsT.le
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hηc.mono hsub)
  have htipK : ∀ a : ℝ≥0, a ≤ t → M0 (radialTip W a) ∈ K := by
    intro a ha
    have haT : (a : ℝ) ∈ Icc 0 T := ⟨a.coe_nonneg, (NNReal.coe_le_coe.2 ha).trans htT⟩
    refine ⟨u a, ⟨?_, ?_⟩, ?_⟩
    · have := hm.monotoneOn (left_mem_Icc.2 hT0) haT a.coe_nonneg
      rwa [hu0] at this
    · rw [← hut]
      exact hm.monotoneOn haT ⟨t.coe_nonneg, htT⟩ (NNReal.coe_le_coe.2 ha)
    · change M0 (radialTip W (τ (u a)).toNNReal) = _
      rw [hτ, invClock_clock hT0 huc hm hu0 haT, Real.toNNReal_coe]
  have hKtip : ∀ w ∈ K, ∃ a : ℝ≥0, a ≤ t ∧ M0 (radialTip W a) = w := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(τ r).toNNReal, ?_, rfl⟩
    exact Real.toNNReal_le_toNNReal (hτm hr.2)
  have hMM0 : ∀ x : ℂ, p - x ≠ 0 → M (M0 x) = x := fun x hx =>
    mobInv_mob hA.ne' hp0 hx
  have hDp : ∀ x ∈ D, p - x ≠ 0 := fun x hx => hw.mem_D_ne hx _
  have hM0H : ∀ x ∈ D, M0 x ∈ QuantumZipper.H := fun x hx => hw.im_mob0_pos hx
  have hMD : ∀ w ∈ QuantumZipper.H, M w ∈ D := by
    intro w hw'
    have := norm_mobInv_lt (C := C 0) hA hpn hw'
    simpa [hM, D, Metric.mem_ball, dist_zero_right] using this
  have hM0M : ∀ w ∈ QuantumZipper.H, M0 (M w) = w := by
    intro w hw'
    exact mob_mobInv hA.ne' hp0 (q_add_I_ne hA hw')
  have htpne : ∀ a : ℝ≥0, a ≤ t → p - radialTip W a ≠ 0 := fun a ha =>
    sub_ne_zero.2 (Ne.symm (hne a ((NNReal.coe_le_coe.2 ha).trans htT)))
  set S : Set ℂ := D \ radialTip W '' Icc 0 t with hS
  have hfS : M0 '' S = QuantumZipper.H \ K := by
    ext w
    constructor
    · rintro ⟨x, ⟨hxD, hxt⟩, rfl⟩
      refine ⟨hM0H x hxD, fun hk => hxt ?_⟩
      obtain ⟨a, ha, he⟩ := hKtip _ hk
      refine ⟨a, ⟨bot_le, ha⟩, ?_⟩
      rw [← hMM0 _ (htpne a ha), he, hMM0 x (hDp x hxD)]
    · rintro ⟨hwH, hwK⟩
      refine ⟨M w, ⟨hMD w hwH, ?_⟩, hM0M w hwH⟩
      rintro ⟨a, ha, he⟩
      refine hwK ?_
      rw [← hM0M w hwH, ← he]
      exact htipK a ha.2
  have hdom : radialDomain W t = connectedComponentIn S 0 := (hg.2 t).2.2.2.2.2
  have h0S : (0 : ℂ) ∈ S := connectedComponentIn_nonempty_iff.1
    ⟨0, hdom ▸ RadGen.zero_mem_radialDomain (RadSew.contW hW t)⟩
  have hcomp : M0 '' radialDomain W t = connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    have h := component_image (f := M0) (g := M) (S := S) (a := 0) h0S
      (fun x hx => (continuousAt_mob _ _ (hDp x hx.1)).continuousWithinAt)
      (by rw [hfS]; exact (continuousOn_mobInv hA p).mono fun w hw' =>
        QuantumZipper.H_subset_Hbar hw'.1)
      (fun x hx => hMM0 x (hDp x hx.1))
    rw [hdom, h, hfS, image_image]
    conv_rhs => rw [← image_id (connectedComponentIn (QuantumZipper.H \ K) (M0 0))]
    exact image_congr fun w hw' => hM0M w (connectedComponentIn_subset _ _ hw').1
  have hhull : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      M0 '' radialDomain W t := by
    ext w
    constructor
    · rintro ⟨hwH, hwn⟩
      refine ⟨M w, ?_, hM0M w hwH⟩
      refine (hw.mem_radialDomain_iff htT (hMD w hwH)).2 ?_
      rw [hut]
      change M0 (M w) ∉ _
      rwa [hM0M w hwH]
    · rintro ⟨x, hx, rfl⟩
      have hxD : x ∈ D := by
        rw [hdom] at hx
        exact (connectedComponentIn_subset _ _ hx).1
      refine ⟨hM0H x hxD, ?_⟩
      have := (hw.mem_radialDomain_iff htT hxD).1 hx
      rwa [hut] at this
  obtain ⟨R, hR, hKR⟩ := hKc.isBounded.subset_ball_lt 0 0
  obtain ⟨B, hB⟩ := (InteractingSLE.isBounded_fwdHull hUc s).subset_closedBall 0
  have hfill := H_diff_fillH (A := K) hR (by rwa [hKc.isClosed.closure_eq])
  rw [hKc.isClosed.closure_eq] at hfill
  set Y : ℝ := max R B + 1 with hY
  have hY0 : 0 < Y := by
    have := le_max_left R B
    linarith
  set z0 : ℂ := (Y : ℂ) * Complex.I with hz0
  have hz0H : z0 ∈ QuantumZipper.H := by
    change 0 < z0.im
    simpa [hz0] using hY0
  have hz0n : ‖z0‖ = Y := by
    rw [hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  have h1 := mem_connectedComponentIn_of_le_norm hR hKR hz0H
    (by rw [hz0n]; linarith [le_max_left R B])
  have h2 : z0 ∈ connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    rw [← hcomp, ← hhull]
    refine ⟨hz0H, fun h => ?_⟩
    have := hB h
    rw [mem_closedBall, dist_zero_right, hz0n] at this
    linarith [le_max_right R B]
  have hE : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      QuantumZipper.H \ fillH K := by
    rw [hhull, hcomp, hfill, connectedComponentIn_eq h2, connectedComponentIn_eq h1]
  have hsubH : QuantumZipper.fwdHull (chordDriver A C θ W u T) s ⊆ QuantumZipper.H :=
    fun z hz' => hz'.1
  calc QuantumZipper.fwdHull (chordDriver A C θ W u T) s
      = QuantumZipper.H \ (QuantumZipper.H \
          QuantumZipper.fwdHull (chordDriver A C θ W u T) s) := (sdiff_sdiff_cancel_left hsubH).symm
    _ = QuantumZipper.H \ (QuantumZipper.H \ fillH K) := by rw [hE]
    _ = fillH K := sdiff_sdiff_cancel_left (fillH_subset_H K)

end IGBlueprint.PieceRay

end Piece

section Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped NNReal Real
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.PieceRay

theorem meas_fst_diff' {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    [PseudoMetrizableSpace (X × Y)] {A B : Set (X × Y)} (hA : IsOpen A)
    (hB : IsOpen B) : MeasurableSet (Prod.fst '' (A ∩ Bᶜ)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have heq : Prod.fst '' (A ∩ Bᶜ) =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [← hFU, mem_iUnion] at hpA
      obtain ⟨n, hn⟩ := hpA
      have : p.2 ∈ ⋃ k, compactCovering Y k := by rw [iUnion_compactCovering]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨n, k, p, ⟨⟨hn, hpB⟩, trivial, hk⟩, rfl⟩
    · rintro ⟨n, k, p, ⟨⟨hn, hpB⟩, -⟩, rfl⟩
      exact ⟨p, ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hpB⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering Y k) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y k)
  have : Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) =
      Prod.fst '' ((fun p : X × compactCovering Y k => (p.1, (p.2 : Y))) ⁻¹' (F n ∩ Bᶜ)) := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, -, h2⟩, rfl⟩
      exact ⟨(a, ⟨b, h2⟩), h1, rfl⟩
    · rintro ⟨⟨a, b⟩, h1, rfl⟩
      exact ⟨(a, b.1), ⟨h1, trivial, b.2⟩, rfl⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ (((hFc n).inter hB.isClosed_compl).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### The sphere -/
theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem value_pole : value pole = 0 := rfl

theorem isOpenEmbedding_pt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem exists_pt {p : Sph} (hp : p ≠ pole) : ∃ z, pt z = p := OnePoint.ne_infty_iff_exists.1 hp

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  rfl

theorem continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem measurable_value : Measurable value :=
  measurable_of_continuousOn_compl_singleton pole fun _ hp =>
    (continuousAt_value hp).continuousWithinAt

theorem far_nhds (R : ℝ) : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
  (((isCompact_closedBall _ _).image isOpenEmbedding_pt.continuous).isClosed.isOpen_compl).mem_nhds
    (by rintro ⟨z, -, hz⟩; exact pt_ne_pole z hz)

theorem continuousAt_invValue {p : Sph} (hp : p ≠ pt 0) :
    ContinuousAt (fun y => (value y)⁻¹) p := by
  by_cases h : p = pole
  · subst h
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [far_nhds (2 / δ)] with y hy
    rw [value_pole, inv_zero, dist_zero_right, norm_inv]
    by_cases hy' : y = pole
    · rw [hy', value_pole, norm_zero, inv_zero]; exact hδ
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      rw [value_pt]
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      exact inv_lt_of_inv_lt₀ hδ h2
  · obtain ⟨w, rfl⟩ := exists_pt h
    have hw : w ≠ 0 := fun h0 => hp (by rw [h0])
    exact (continuousAt_value h).inv₀ (by rwa [value_pt])

/-! ### Holomorphic maps into the sphere -/
def Hol (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, g z ≠ pole → DifferentiableAt ℂ (fun x => value (g x)) z

def qc (c : ℚ × ℚ) : ℂ := ⟨c.1, c.2⟩

theorem exists_rat_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ c : ℚ × ℚ, ∃ r : ℚ, 0 < (r : ℝ) ∧ z ∈ ball (qc c) r ∧ closedBall (qc c) r ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist z (qc (a, b)) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(z - qc (a, b)).re| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_re]; constructor <;> linarith
    have h2 : |(z - qc (a, b)).im| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_im]; constructor <;> linarith
    linarith
  refine ⟨(a, b), r, by linarith, mem_ball.2 (lt_of_le_of_lt hd hr1), fun x hx => hsub ?_⟩
  rw [mem_ball]
  have := dist_triangle x (qc (a, b)) z
  rw [dist_comm (qc (a, b)) z] at this
  linarith [mem_closedBall.1 hx]

def CauchyAt (g : ℂ → Sph) (c : ℂ) (r : ℝ) (w : ℂ) : Prop :=
  (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(c, r), (z - w)⁻¹ • value (g z)) = value (g w)

def CauchyCond (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → closedBall (qc c) r ⊆ V →
    (∀ z ∈ closedBall (qc c) (r : ℝ), g z ≠ pole) →
    ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) → CauchyAt g (qc c) r (denseSeq ℂ n)

theorem hol_iff {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V) :
    Hol g V ↔ CauchyCond g V := by
  constructor
  · intro h c r hr hsub hne n hn
    have d : DifferentiableOn ℂ (fun x => value (g x)) (closedBall (qc c) r) := fun z hz =>
      (h z (hsub hz) (hne z hz)).differentiableWithinAt
    exact (d.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hn
  · intro h z hz hp
    have hW : IsOpen (V ∩ g ⁻¹' {pole}ᶜ) :=
      hg.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
    obtain ⟨c, r, hr, hzb, hsub⟩ := exists_rat_disc hW ⟨hz, hp⟩
    set f : ℂ → ℂ := fun x => value (g x) with hf
    have hfc : ContinuousOn f (closedBall (qc c) r) := fun x hx =>
      (continuousAt_value (hsub hx).2).comp_continuousWithinAt
        ((hg x (hsub hx).1).mono fun y hy => (hsub hy).1)
    set R : ℝ≥0 := ⟨r, hr.le⟩ with hR
    have hRr : (R : ℝ) = r := rfl
    have hci : CircleIntegrable f (qc c) R :=
      (hfc.mono sphere_subset_closedBall).circleIntegrable hr.le
    set F : ℂ → ℂ := fun w => (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(qc c, R), (z - w)⁻¹ • f z
      with hF
    have hps := hasFPowerSeriesOn_cauchy_integral hci (show 0 < R from hr)
    have hFd : ∀ w ∈ ball (qc c) (r : ℝ), DifferentiableAt ℂ F w := by
      intro w hw
      refine (hps.analyticAt_of_mem ?_).differentiableAt
      rw [Metric.eball_coe]
      exact hw
    have heq : EqOn F f (ball (qc c) r) := by
      refine EqOn.of_subset_closure (s := ball (qc c) r ∩ range (denseSeq ℂ)) ?_
        (fun w hw => (hFd w hw).continuousAt.continuousWithinAt)
        (hfc.mono ball_subset_closedBall) inter_subset_left
        ((denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball)
      rintro w ⟨hw, n, rfl⟩
      exact h c r hr (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2) n hw
    exact (hFd z hzb).congr_of_eventuallyEq
      (heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzb))

/-- An injective holomorphic map into the sphere is open. -/
theorem image_nhds {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V)
    (hi : InjOn g V) (hh : Hol g V) {a : ℂ} (ha : a ∈ V) {W : Set ℂ} (hW : W ∈ 𝓝 a) :
    g '' (V ∩ W) ∈ 𝓝 (g a) := by
  have hga : ContinuousAt g a := hg.continuousAt (hV.mem_nhds ha)
  by_cases hp : g a = pole
  · have h0 : g a ≠ pt 0 := by rw [hp]; exact (pt_ne_pole 0).symm
    have hN : V ∩ W ∩ g ⁻¹' {pt 0}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds h0))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have haB : a ∈ ball a ε := mem_ball_self hε
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set k : ℂ → ℂ := fun x => (value (g x))⁻¹ with hk
    have hka : k a = 0 := by simp only [hk, hp, value_pole, inv_zero]
    have hne : ∀ x ∈ ball a ε, x ≠ a → g x ≠ pole := fun x hx hxa h =>
      hxa (hi (hBV hx) ha (h.trans hp.symm))
    have hk0 : ∀ x ∈ ball a ε, x ≠ a → value (g x) ≠ 0 := by
      intro x hx hxa h
      have := pt_value (hne x hx hxa)
      rw [h] at this
      exact (hsub hx).2 this.symm
    have hkd : DifferentiableOn ℂ k (ball a ε) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (isOpen_ball.mem_nhds haB)).1 ⟨fun x hx => ?_, ?_⟩
      · have hxa : x ≠ a := hx.2
        exact ((hh x (hBV hx.1) (hne x hx.1 hxa)).inv (hk0 x hx.1 hxa)).differentiableWithinAt
      · exact (continuousAt_invValue h0).comp hga
    have hki : InjOn k (ball a ε) := by
      intro x hx y hy h
      by_cases hxa : x = a
      · by_contra hxy
        have hya : y ≠ a := fun h' => hxy (hxa.trans h'.symm)
        rw [hxa, hka] at h
        exact inv_ne_zero (hk0 y hy hya) h.symm
      · have hya : y ≠ a := by
          intro h'
          rw [h', hka] at h
          exact inv_ne_zero (hk0 x hx hxa) h
        refine hi (hBV hx) (hBV hy) ?_
        rw [← pt_value (hne x hx hxa), ← pt_value (hne y hy hya), inv_injective h]
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hkd hki isOpen_ball
      subset_rfl
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hopen 0 ⟨a, haB, hka⟩
    rw [hp]
    refine mem_of_superset (far_nhds (2 / δ)) fun y hy => ?_
    by_cases hy' : y = pole
    · exact ⟨a, ⟨ha, mem_of_mem_nhds hW⟩, hp.trans hy'.symm⟩
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hδ).trans h2)
      obtain ⟨x, hx, hxw⟩ := hδs (show w⁻¹ ∈ ball (0 : ℂ) δ by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hδ h2)
      have hxa : x ≠ a := by
        intro h
        rw [h, hka] at hxw
        exact inv_ne_zero hw0 hxw.symm
      refine ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, ?_⟩
      rw [← pt_value (hne x hx hxa), inv_injective hxw]
  · have hN : V ∩ W ∩ g ⁻¹' {pole}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set h : ℂ → ℂ := fun x => value (g x) with hh'
    have hd : DifferentiableOn ℂ h (ball a ε) := fun x hx =>
      (hh x (hBV hx) (hsub hx).2).differentiableWithinAt
    have hinj : InjOn h (ball a ε) := fun x hx y hy e => by
      refine hi (hBV hx) (hBV hy) ?_
      have e' : value (g x) = value (g y) := e
      rw [← pt_value (hsub hx).2, ← pt_value (hsub hy).2, e']
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hinj isOpen_ball
      subset_rfl
    have h2 : pt '' (h '' ball a ε) ∈ 𝓝 (g a) :=
      (isOpenEmbedding_pt.isOpenMap _ hopen).mem_nhds
        ⟨h a, mem_image_of_mem h (mem_ball_self hε), pt_value hp⟩
    refine mem_of_superset h2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, (pt_value (hsub hx).2).symm⟩

theorem closure_image_pt {V : Set ℂ} (hb : closure V ⊆ closedBall 0 1) :
    closure (pt '' V) = pt '' closure V := by
  have hc : IsCompact (closure V) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
  exact Subset.antisymm
    (closure_minimal (image_mono subset_closure)
      (hc.image isOpenEmbedding_pt.continuous).isClosed)
    (image_closure_subset_closure_image isOpenEmbedding_pt.continuous)

/-- What an extended uniformization says about the map of the plane set. -/
theorem ext_facts {V : Set ℂ} {U : Set Sph} {f : SphereMap} (hV : IsOpen V)
    (hb : closure V ⊆ closedBall 0 1) (hf : Extended f (pt '' V) U) :
    ContinuousOn (fun z => f (pt z)) (closure V) ∧ BijOn (fun z => f (pt z)) V U ∧
      Hol (fun z => f (pt z)) V ∧ (∀ x ∈ closure V, x ∉ V → f (pt x) ∉ U) := by
  have hc : ContinuousOn (fun z => f (pt z)) (closure V) := by
    refine hf.2.comp isOpenEmbedding_pt.continuous.continuousOn fun z hz => ?_
    rw [closure_image_pt hb]
    exact mem_image_of_mem pt hz
  have hbij : BijOn (fun z => f (pt z)) V U :=
    hf.1.2.2.1.comp (InjOn.bijOn_image fun _ _ _ _ h => pt_inj h)
  have hh : Hol (fun z => f (pt z)) V := fun z hz hp =>
    hf.1.2.2.2.2 z (mem_image_of_mem pt hz) hp
  refine ⟨hc, hbij, hh, fun x hx hxV hU => ?_⟩
  obtain ⟨a, ha, hax⟩ := hbij.surjOn hU
  have hax' : a ≠ x := fun h => hxV (h ▸ ha)
  set δ : ℝ := dist a x / 2 with hδ
  have hδ0 : 0 < δ := half_pos (dist_pos.2 hax')
  have hW : (closedBall x δ)ᶜ ∈ 𝓝 a := by
    refine isClosed_closedBall.isOpen_compl.mem_nhds fun h => ?_
    rw [mem_closedBall] at h
    linarith
  have hN := image_nhds hV (hc.mono subset_closure) hbij.injOn hh ha hW
  change _ ∈ 𝓝 (f (pt a)) at hN
  rw [show f (pt a) = f (pt x) from hax] at hN
  have h1 : ∀ᶠ y in 𝓝[closure V] x, f (pt y) ∈ (fun z => f (pt z)) '' (V ∩ (closedBall x δ)ᶜ) :=
    (hc x hx).eventually_mem hN
  have h2 : ∀ᶠ y in 𝓝[closure V] x, y ∈ ball x δ :=
    nhdsWithin_le_nhds (ball_mem_nhds x hδ0)
  have : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, ⟨hy1, hy2⟩, hyV⟩ := (((h1.and h2).filter_mono
    (nhdsWithin_mono x subset_closure)).and self_mem_nhdsWithin).exists
  obtain ⟨y', ⟨hy'V, hy'W⟩, hy'⟩ := hy1
  have := hbij.injOn hy'V hyV hy'
  rw [this] at hy'W
  exact hy'W (ball_subset_closedBall hy2)

open Classical in
/-- The sphere map given by a plane map on a plane set, `pole` elsewhere. -/
noncomputable def extS (g : ℂ → Sph) (S : Set ℂ) : SphereMap := fun y =>
  y.elim pole (fun z => if z ∈ S then g z else pole)

theorem extS_pt {g : ℂ → Sph} {S : Set ℂ} {z : ℂ} (h : z ∈ S) : extS g S (pt z) = g z := if_pos h

theorem extS_off {g : ℂ → Sph} {S : Set ℂ} {y : Sph} (h : y ∉ pt '' S) : extS g S y = pole := by
  by_cases hy : y = pole
  · rw [hy]; rfl
  · obtain ⟨w, rfl⟩ := exists_pt hy
    exact if_neg fun hw => h (mem_image_of_mem pt hw)

theorem extS_extended {V : Set ℂ} {U : Set Sph} {g : ℂ → Sph} (hV : IsOpen V)
    (hVc : IsConnected V) (hb : closure V ⊆ closedBall 0 1) (hU : IsRegion U)
    (hc : ContinuousOn g (closure V)) (hm : MapsTo g V U) (hbd : ∀ x ∈ closure V, x ∉ V → g x ∉ U)
    (hi : InjOn g V) (hh : Hol g V) : Extended (extS g (closure V)) (pt '' V) U := by
  have hcV : ContinuousOn g V := hc.mono subset_closure
  have hsurj : SurjOn g V U := by
    have hopen : IsOpen (g '' V) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have := image_nhds hV hcV hi hh ha (W := univ) univ_mem
      rwa [inter_univ] at this
    have hK : IsCompact (closure V) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
    obtain ⟨a, ha⟩ := hVc.nonempty
    refine IsPreconnected.subset_left_of_subset_union hopen
      (hK.image_of_continuousOn hc).isClosed.isOpen_compl ?_ ?_ ⟨g a, hm ha, a, ha, rfl⟩
      hU.2.isPreconnected
    · exact disjoint_compl_right.mono_left (image_mono subset_closure)
    · intro y hy
      by_cases h : y ∈ g '' closure V
      · obtain ⟨x, hx, rfl⟩ := h
        by_cases hxV : x ∈ V
        · exact Or.inl ⟨x, hxV, rfl⟩
        · exact absurd hy (hbd x hx hxV)
      · exact Or.inr h
  have he : ∀ z ∈ closure V, extS g (closure V) (pt z) = g z := fun z hz => extS_pt hz
  have hco : ContinuousOn (extS g (closure V)) (pt '' closure V) := by
    have h1 : ContinuousOn (fun y => g (value y)) (pt '' closure V) := by
      refine hc.comp (fun y hy => ?_) ?_
      · obtain ⟨z, -, rfl⟩ := hy
        exact (continuousAt_value (pt_ne_pole z)).continuousWithinAt
      · rintro _ ⟨z, hz, rfl⟩
        exact hz
    refine h1.congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact he z hz
  refine ⟨⟨⟨isOpenEmbedding_pt.isOpenMap _ hV,
    hVc.image _ isOpenEmbedding_pt.continuous.continuousOn⟩, hU, ⟨?_, ?_, ?_⟩,
    hco.mono (image_mono subset_closure), ?_⟩, by rwa [closure_image_pt hb]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [he z (subset_closure hz)]
    exact hm hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [he z (subset_closure hz), he w (subset_closure hw)] at h
    rw [hi hz hw h]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsurj hy
    exact ⟨pt z, mem_image_of_mem pt hz, he z (subset_closure hz)⟩
  · rintro z ⟨w, hw, hwz⟩ hp
    have hz : z ∈ V := pt_inj hwz ▸ hw
    rw [he z (subset_closure hz)] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    change value (extS g (closure V) (pt x)) = value (g x)
    rw [he x (subset_closure hx)]

end IGBlueprint.PieceRay

end Piece

end Part_P31_rayAnalytic

end
