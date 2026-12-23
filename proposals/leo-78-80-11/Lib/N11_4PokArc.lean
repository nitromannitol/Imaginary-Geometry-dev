import IGBlueprint.Lib.N7_3FinExt
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N79_1PosLanRib
import IGBlueprint.Lib.S2_N11_4GateMarkov
import InteractingSLE.WangWu.SeedTailLandingClosure
import InteractingSLE.Spec.Supplement.SB2CfHull

/-!
# Node 11.4, `pastOk`: a simple path into the half plane is the beginning of a stage

`exists_stage`: a simple path from `0` which is in the open half plane afterwards is the segment, up to a positive time,
of a stage of infinite life which carries a given word. No law enters.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Pok

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.StrongMarkov
open QuantumZipper (H Hbar fwdHull)

/-- The inverse of a strictly increasing continuous function on `[0, 1]`. -/
theorem inv_clock {σ : ℝ → ℝ} (h0 : σ 0 = 0) (hm : StrictMonoOn σ (Icc 0 1)) (hc : ContinuousOn σ (Icc 0 1)) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 (σ 1)) ∧ MapsTo τ (Icc 0 (σ 1)) (Icc 0 1) ∧ StrictMonoOn τ (Icc 0 (σ 1)) ∧
      (∀ x ∈ Icc 0 (σ 1), σ (τ x) = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, τ (σ u) = u) := by
  have hs : ∀ x ∈ Icc 0 (σ 1), ∃ u ∈ Icc (0 : ℝ) 1, σ u = x := fun x hx => by
    have := intermediate_value_Icc zero_le_one hc
    rw [h0] at this
    exact this hx
  choose! τ g1 g2 using hs
  have h1 : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ Icc 0 (σ 1) := fun u hu =>
    ⟨h0 ▸ hm.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1, hm.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
  have h2 : ∀ u ∈ Icc (0 : ℝ) 1, τ (σ u) = u := fun u hu => hm.injOn (g1 _ (h1 u hu)) hu (g2 _ (h1 u hu))
  have h3 : StrictMonoOn τ (Icc 0 (σ 1)) := fun x hx y hy hxy =>
    (hm.lt_iff_lt (g1 x hx) (g1 y hy)).1 (by rwa [g2 x hx, g2 y hy])
  refine ⟨τ, ?_, g1, h3, g2, h2⟩
  have him : Icc 0 (σ 1) = σ '' Icc 0 1 := by
    ext x
    exact ⟨fun hx => ⟨τ x, g1 x hx, g2 x hx⟩, fun ⟨u, hu, e⟩ => e ▸ h1 u hu⟩
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨σ '' (t ∩ Icc 0 1),
    ((isCompact_Icc.inter_left ht).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hx⟩
    exact ⟨⟨τ y, ⟨hy, g1 y hx⟩, g2 y hx⟩, hx⟩
  · rintro ⟨⟨u, ⟨hut, hu⟩, rfl⟩, hx⟩
    exact ⟨by rwa [mem_preimage, h2 u hu], hx⟩

/-- **A simple path into the half plane is the beginning of a stage** which carries the word `w`. -/
theorem exists_stage (w : Word) {P : Curve} (hs : P.Simple) (h0 : P.start = pt 0)
    (hin : ∀ u ∈ Ioc (0 : ℝ) 1, P.run u ∈ half) :
    ∃ (c : Stage) (t : ℝ≥0), c ∈ GoodSt ∧ c ∈ wordM w ∧ 0 < t ∧ P = c.segment t := by
  set γ : ℝ → ℂ := fun u => value (P.run u) with hγ
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, P.run u ≠ pole := by
    intro u hu e
    rcases hu.1.eq_or_lt with rfl | hu0
    · have : pt 0 = pole := h0.symm.trans e
      exact OnePoint.coe_ne_infty _ this
    · exact N15_1.pole_notMem_half (e ▸ hin u ⟨hu0, hu.2⟩)
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, pt (γ u) = P.run u := by
    intro u hu
    have := hne u hu
    show pt (value (P.run u)) = P.run u
    induction h : P.run u using OnePoint.rec with
    | infty => exact absurd h this
    | coe z => rfl
  have hc : ContinuousOn γ (Icc 0 1) := fun u hu =>
    ((N4_5.continuousAt_value (hne u hu)).comp (N17_2Window.continuous_run P).continuousAt).continuousWithinAt
  have hi : InjOn γ (Icc 0 1) := fun a ha b hb e => hs ha hb (by rw [← hpt a ha, ← hpt b hb, e])
  have hγ0 : γ 0 = 0 := by
    show value P.start = 0
    rw [h0]; rfl
  have hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H := by
    intro u hu
    obtain ⟨z, hz, e⟩ := hin u hu
    show value (P.run u) ∈ H
    rw [← e]; exact hz
  have hHb : MapsTo γ (Icc 0 1) Hbar := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [hγ0]; exact (le_refl (0 : ℝ))
    · exact (show 0 < (γ u).im from hH u ⟨hu0, hu.2⟩).le
  obtain ⟨U, hU, hU0, σ, hσ0, hσm, hσc, hσ⟩ := _root_.InteractingSLE.WangWu.SeedTail.exists_driver_of_open_simple one_pos hc hi hγ0
    (fun u hu => hH u ⟨hu.1, hu.2.le⟩) hHb
  obtain ⟨τ, τc, τI, τm, στ, τσ⟩ := inv_clock hσ0 hσm hσc
  have hT : 0 < σ 1 := hσ0 ▸ hσm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
  set T : ℝ≥0 := ⟨σ 1, hT.le⟩ with hTd
  have T0 : 0 < T := hT
  have τ0 : τ 0 = 0 := by
    have := τσ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hσ0] at this
  have τ1 : τ (σ 1) = 1 := τσ 1 ⟨zero_le_one, le_rfl⟩
  -- the stage which stops at the end of the path
  set a : Stage := ⟨⟨fun t => U (min (t : ℝ) T), fun _ _ _ => 0, T⟩, fun t => γ (τ (min (t : ℝ) T))⟩ with ha
  have hminI : ∀ t : ℝ≥0, min (t : ℝ) T ∈ Icc 0 (σ 1) := fun t => ⟨le_min t.coe_nonneg hT.le, min_le_right _ _⟩
  have hηc : Continuous a.η := by
    have h1 : ContinuousOn (fun x : ℝ => γ (τ x)) (Icc 0 (σ 1)) := hc.comp τc τI
    have h2 : Continuous fun t : ℝ≥0 => min (t : ℝ) T := NNReal.continuous_coe.min continuous_const
    exact h1.comp_continuous h2 hminI
  have hWc : Continuous a.W := hU.comp (NNReal.continuous_coe.min continuous_const)
  have hη0 : a.η 0 = 0 := by
    show γ (τ (min ((0 : ℝ≥0) : ℝ) T)) = 0
    rw [NNReal.coe_zero, min_eq_left (show (0 : ℝ) ≤ T from hT.le), τ0, hγ0]
  have hW0 : a.W 0 = 0 := by
    show U (min ((0 : ℝ≥0) : ℝ) T) = 0
    rw [NNReal.coe_zero, min_eq_left (show (0 : ℝ) ≤ T from hT.le), hU0]
  have himg : ∀ t : ℝ≥0, t ≤ T → a.η '' Icc 0 t = γ '' Icc 0 (τ t) := by
    intro t ht
    have htI : (t : ℝ) ∈ Icc 0 (σ 1) := ⟨t.coe_nonneg, ht⟩
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.2 hs.2).trans ht
      refine ⟨τ s, ⟨(τI ⟨s.coe_nonneg, hsT⟩).1, τm.monotoneOn ⟨s.coe_nonneg, hsT⟩ htI hs.2⟩, ?_⟩
      show γ (τ s) = γ (τ (min (s : ℝ) T))
      rw [min_eq_left hsT]
    · rintro ⟨u, hu, rfl⟩
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (τI htI).2⟩
      have hσu : 0 ≤ σ u := (hσ u huI).1
      have hle : σ u ≤ t := by
        rw [← στ t htI]
        exact hσm.monotoneOn huI (τI htI) hu.2
      refine ⟨⟨σ u, hσu⟩, ⟨bot_le, hle⟩, ?_⟩
      show γ (τ (min (σ u) T)) = γ u
      rw [min_eq_left (show σ u ≤ (T : ℝ) from hle.trans ht), τσ u huI]
  have hgen : a.generated := by
    refine ⟨⟨hη0, hηc.continuousOn, fun t ht => ?_⟩, fun t _ => ?_, fun t ht => ?_, fun h => ?_⟩
    · have htT : t < T := ENNReal.coe_lt_coe.1 ht
      have htI : (t : ℝ) ∈ Icc 0 (σ 1) := ⟨t.coe_nonneg, htT.le⟩
      have e1 : fwdHull (fun s : ℝ => a.W s.toNNReal) t = fwdHull U t := by
        refine _root_.InteractingSLE.Theorem14.SB.Cf.fwdHull_congr t.coe_nonneg (NNReal.coe_lt_coe.2 htT) fun s hs => ?_
        show U (min ((s.toNNReal : ℝ≥0) : ℝ) T) = U s
        rw [Real.coe_toNNReal s hs.1, min_eq_left hs.2]
      rw [e1, himg t htT.le]
      have e2 := (hσ (τ t) (τI htI)).2.1
      rw [στ t htI] at e2
      rw [e2]
      exact isFilling_fillH (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right (τI htI).2)))
    · exact hHb (τI (hminI t))
    · have h1 : T ≤ t := ENNReal.coe_le_coe.1 ht
      show γ (τ (min (t : ℝ) T)) = γ (τ (min ((((T : ℝ≥0∞).toNNReal : ℝ≥0)) : ℝ) T))
      rw [ENNReal.toNNReal_coe, min_self, min_eq_right (NNReal.coe_le_coe.2 h1)]
    · exact absurd h ENNReal.coe_ne_top
  obtain ⟨η, hη, hF⟩ := N7_3Fin.exists_ext w hWc hW0 hgen (T := T) rfl fun t ht => by
    show U (min (t : ℝ) T) = U (min (T : ℝ) T)
    rw [min_self, min_eq_right (NNReal.coe_le_coe.2 ht)]
  refine ⟨_, T, hF.good, N11_3Fin.wordM_of_fine hF, T0, ?_⟩
  -- the segment is the path
  set F : ℝ → Sph := fun u => pt (γ (τ ((T : ℝ) * u))) with hFd
  have hseg : (N7_3Fin.longer w a η).segment T = Curve.ofFun F := by
    unfold Stage.segment
    refine N6_3.ofFun_congr fun u hu => ?_
    have h1 : (T : ℝ) * u ≤ T := mul_le_of_le_one_right T.coe_nonneg hu.2
    show pt (η ((T : ℝ) * u).toNNReal) = pt (γ (τ ((T : ℝ) * u)))
    rw [hη _ (Real.toNNReal_le_iff_le_coe.2 h1)]
    show pt (γ (τ (min ((((T : ℝ) * u).toNNReal : ℝ≥0) : ℝ) T))) = _
    rw [Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg hu.1), min_eq_left h1]
  have hmaps : MapsTo (fun u : ℝ => (T : ℝ) * u) (Icc 0 1) (Icc 0 (σ 1)) := fun u hu =>
    ⟨mul_nonneg T.coe_nonneg hu.1, mul_le_of_le_one_right T.coe_nonneg hu.2⟩
  have hFc : ContinuousOn F (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      ((hc.comp τc τI).comp (continuous_const.mul continuous_id).continuousOn hmaps)
  have hFi : InjOn F (Icc 0 1) := by
    intro x hx y hy e
    have e1 := hi (τI (hmaps hx)) (τI (hmaps hy)) (OnePoint.coe_injective e)
    exact mul_left_cancel₀ hT.ne' (τm.injOn (hmaps hx) (hmaps hy) e1)
  rw [hseg]
  refine N11_4Gate.eq_of_trace hs (_root_.IGBlueprint.Lib.N79_1PosLan.simple_ofFun hFc hFi) ?_ ?_
  · rw [h0, (_root_.IGBlueprint.Lib.N79_1PosLan.run_of hFc).1]
    show pt 0 = pt (γ (τ ((T : ℝ) * 0)))
    rw [mul_zero, τ0, hγ0]
  · rw [N5_2.trace_ofFun hFc]
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hσu : σ u ∈ Icc 0 (σ 1) := ⟨(hσ u hu).1, hσm.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
      refine ⟨σ u / σ 1, ⟨div_nonneg hσu.1 hT.le, (div_le_one hT).2 hσu.2⟩, ?_⟩
      show pt (γ (τ (σ 1 * (σ u / σ 1)))) = P.run u
      rw [mul_div_cancel₀ _ hT.ne', τσ u hu, hpt u hu]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨τ ((T : ℝ) * u), τI (hmaps hu), (hpt _ (τI (hmaps hu))).symm⟩

/-- The word after such a path, read from the path alone, is the word of the stage at that time. -/
theorem segment_word (w : Word) {c : Stage} {t : ℝ≥0} (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (ht : 0 < t) :
    segWord w (c.segment t) = c.reword w t := (reword_eq_segWord w hc hm ht).symm

end IGBlueprint.Lib.N11_4Pok

end
