import IGBlueprint.Lib.N11_4PokArc
import IGBlueprint.Lib.N11_1FinDefs
import IGBlueprint.Lib.N1_1StageMap
import InteractingSLE.Spec.Sec6.DrivingUnconditional

/-!
# Node 11.4, `RunStep`: a simple path which may touch the line is the path of a stage

`exists_fine`: a simple path from `0` in the closed half plane, which never enters what its past has cut off (criterion (a)) and is on the line
only at a thin set of times (criterion (b)), is the path of a `Fine` stage of a given word up to the end of its life. No law enters.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqc

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N7_3Fin (points' continuous_points')
open QuantumZipper (H Hbar fwdHull)

/-- The image of a mark on the left. -/
theorem left_image {w : ℝ≥0 → ℝ} (hw : Continuous w) (h0 : w 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    IsLeftForceImage w x (fun t : ℝ≥0 => -MartChar.RealFlow.rightImg (fun s : ℝ => -w s.toNNReal) (-x) t) := by
  have := N1_1.leftImage_of_right (N1_1.isRightForceImage_rightImg (w := fun t => -w t) hw.neg (by simp [h0]) (neg_nonneg.2 hx))
  simpa using this

/-- The path in the plane. -/
def pth (P : Curve) (u : ℝ) : ℂ := value (P.run u)

theorem pt_pth {P : Curve} (hp : pole ∉ P.trace) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : pt (pth P u) = P.run u := by
  have : P.run u ≠ pole := fun e => hp ⟨u, hu, e⟩
  unfold pth
  induction h : P.run u using OnePoint.rec with
  | infty => exact absurd h this
  | coe z => rfl

theorem pth_cont {P : Curve} (hp : pole ∉ P.trace) : ContinuousOn (pth P) (Icc 0 1) := fun u hu =>
  ((N4_5.continuousAt_value fun e => hp ⟨u, hu, e⟩).comp (N17_2Window.continuous_run P).continuousAt).continuousWithinAt

theorem pth_inj {P : Curve} (hs : P.Simple) (hp : pole ∉ P.trace) : InjOn (pth P) (Icc 0 1) := fun a ha b hb e =>
  hs ha hb (by rw [← pt_pth hp ha, ← pt_pth hp hb, e])

/-- **A simple path with (a) and (b) is the path of a stage** which carries the word `w` and dies at its end. -/
theorem exists_fine {w : Word} (hw : w.ordered) {P : Curve} (hs : P.Simple) (h0 : P.start = pt 0) (hp : pole ∉ P.trace)
    (hcl : MapsTo (pth P) (Icc 0 1) Hbar) (hA : Sec6.DrivingCriterionA (pth P) 1) (hB : Sec6.DrivingCriterionB (pth P) 1) :
    ∃ (b : Stage) (T : ℝ≥0), N11_1FinDefs.Fine w b ∧ 0 < T ∧ b.life = T ∧ P = b.segment T := by
  set γ : ℝ → ℂ := pth P with hγ
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, pt (γ u) = P.run u := fun u hu => pt_pth hp hu
  have hc : ContinuousOn γ (Icc 0 1) := pth_cont hp
  have hi : InjOn γ (Icc 0 1) := pth_inj hs hp
  have hγ0 : γ 0 = 0 := by
    show value P.start = 0
    rw [h0]; rfl
  obtain ⟨U, hU, hU0, σ, hσ0, hσm, hσc, hσ⟩ := Sec6.exists_driver_of_drivingCriteria one_pos hc hγ0
    (Sec6.hasSimpleApproxOn_of_injOn one_pos hc hi hγ0 hcl) hA hB
  obtain ⟨τ, τc, τI, τm, στ, τσ⟩ := N11_4Pok.inv_clock hσ0 hσm hσc
  have hT : 0 < σ 1 := hσ0 ▸ hσm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
  set T : ℝ≥0 := ⟨σ 1, hT.le⟩ with hTd
  have T0 : 0 < T := hT
  have τ0 : τ 0 = 0 := by
    have := τσ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hσ0] at this
  set W : ℝ≥0 → ℝ := fun t => U (min (t : ℝ) T) with hW
  have hWc : Continuous W := hU.comp (NNReal.continuous_coe.min continuous_const)
  have hW0 : W 0 = 0 := by
    show U (min ((0 : ℝ≥0) : ℝ) T) = 0
    rw [NNReal.coe_zero, min_eq_left (show (0 : ℝ) ≤ T from hT.le), hU0]
  set a : Stage := ⟨⟨W, fun s i t => points' w W s i (min t T), T⟩, fun t => γ (τ (min (t : ℝ) T))⟩ with ha
  have hminI : ∀ t : ℝ≥0, min (t : ℝ) T ∈ Icc 0 (σ 1) := fun t => ⟨le_min t.coe_nonneg hT.le, min_le_right _ _⟩
  have hηc : Continuous a.η := by
    have h1 : ContinuousOn (fun x : ℝ => γ (τ x)) (Icc 0 (σ 1)) := hc.comp τc τI
    have h2 : Continuous fun t : ℝ≥0 => min (t : ℝ) T := NNReal.continuous_coe.min continuous_const
    exact h1.comp_continuous h2 hminI
  have hη0 : a.η 0 = 0 := by
    show γ (τ (min ((0 : ℝ≥0) : ℝ) T)) = 0
    rw [NNReal.coe_zero, min_eq_left (show (0 : ℝ) ≤ T from hT.le), τ0, hγ0]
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
    · exact hcl (τI (hminI t))
    · have h1 : T ≤ t := ENNReal.coe_le_coe.1 ht
      show γ (τ (min (t : ℝ) T)) = γ (τ (min ((((T : ℝ≥0∞).toNNReal : ℝ≥0)) : ℝ) T))
      rw [ENNReal.toNNReal_coe, min_self, min_eq_right (NNReal.coe_le_coe.2 h1)]
    · exact absurd h ENNReal.coe_ne_top
  have hinj : InjOn a.η {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life} := by
    intro x hx y hy e
    have hx' : (x : ℝ) ≤ T := ENNReal.coe_le_coe.1 hx
    have hy' : (y : ℝ) ≤ T := ENNReal.coe_le_coe.1 hy
    have e1 : γ (τ (min (x : ℝ) T)) = γ (τ (min (y : ℝ) T)) := e
    rw [min_eq_left hx', min_eq_left hy'] at e1
    exact NNReal.coe_injective (τm.injOn ⟨x.coe_nonneg, hx'⟩ ⟨y.coe_nonneg, hy'⟩
      (hi (τI ⟨x.coe_nonneg, hx'⟩) (τI ⟨y.coe_nonneg, hy'⟩) e1))
  -- the marks
  have hfr : a.toDrive.frozen w := by
    refine ⟨hWc, fun s i => (continuous_points' w hWc s i).comp (continuous_id.min continuous_const), fun s i hl => ?_, fun t ht => ?_⟩
    · funext t
      show points' w W s i (min t T) = 0
      cases s
      · exact dite_eq_right (not_lt.2 hl)
      · exact dite_eq_right (not_lt.2 hl)
    · have h1 : T ≤ t := ENNReal.coe_le_coe.1 ht
      refine ⟨?_, fun s i => ?_⟩
      · show U (min (t : ℝ) T) = U (min ((((T : ℝ≥0∞).toNNReal : ℝ≥0)) : ℝ) T)
        rw [ENNReal.toNNReal_coe, min_self, min_eq_right (NNReal.coe_le_coe.2 h1)]
      · show points' w W s i (min t T) = points' w W s i (min (T : ℝ≥0∞).toNNReal T)
        rw [ENNReal.toNNReal_coe, min_self, min_eq_right h1]
  have hvL : ∀ i (t : ℝ≥0), t ≤ T → a.toDrive.left w i t = -MartChar.RealFlow.rightImg (fun s : ℝ => -W s.toNNReal) (-w.xL i) t := fun i t ht => by
    show points' w W .left i (min t T) = _
    rw [min_eq_left ht]; exact dite_eq_left i.2
  have hvR : ∀ i (t : ℝ≥0), t ≤ T → a.toDrive.right w i t = MartChar.RealFlow.rightImg (fun s : ℝ => W s.toNNReal) (w.xR i) t := fun i t ht => by
    show points' w W .right i (min t T) = _
    rw [min_eq_left ht]; exact dite_eq_left i.2
  have hL0 : ∀ i, a.toDrive.left w i 0 = w.xL i := fun i => by
    rw [hvL i 0 T0.le]
    exact Certify2426.IsLeftForceImage.apply_zero (left_image hWc hW0 (hw.2.1 i))
  have hR0 : ∀ i, a.toDrive.right w i 0 = w.xR i := fun i => by
    rw [hvR i 0 T0.le]
    exact Certify2426.IsRightForceImage.apply_zero (N1_1.isRightForceImage_rightImg hWc hW0 (hw.2.2.2 i))
  have htr : a.toDrive.transports w := by
    intro t ht
    have htT : t ≤ T := (ENNReal.coe_lt_coe.1 ht).le
    have hsc : Continuous (a.toDrive.stopW t) := hWc.comp (continuous_const.min continuous_id)
    have hs0 : a.toDrive.stopW t 0 = 0 := by
      show W (min t 0) = 0
      rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le), hW0]
    have heq : ∀ u : ℝ≥0, u ≤ t → ∀ r ∈ Icc (0 : ℝ) u, W r.toNNReal = a.toDrive.stopW t r.toNNReal := fun u hu r hr => by
      show W r.toNNReal = W (min t r.toNNReal)
      rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hu)]
    refine ⟨fun i => ⟨_, left_image hsc hs0 (hw.2.1 i), fun u hu => ?_⟩, fun i => ⟨_, N1_1.isRightForceImage_rightImg hsc hs0 (hw.2.2.2 i), fun u hu => ?_⟩⟩
    · rw [hvL i u (hu.2.trans htT)]
      exact congrArg Neg.neg (Sec7.Lemma71B.rightImg_congr (hWc.comp continuous_real_toNNReal).neg u.coe_nonneg
        (fun r hr => congrArg Neg.neg (heq u hu.2 r hr).symm) _).symm
    · rw [hvR i u (hu.2.trans htT)]
      exact (Sec7.Lemma71B.rightImg_congr (hWc.comp continuous_real_toNNReal) u.coe_nonneg (fun r hr => (heq u hu.2 r hr).symm) _).symm
  have hreg : N2_3.Regular w a := ⟨hfr, hgen, hW0, hL0, hR0⟩
  refine ⟨a, T, ⟨⟨hfr, hgen, hW0, hL0, hR0, htr⟩, ⟨N4_6Gen.mem_gen_of_regular hreg, ENNReal.coe_pos.2 T0⟩,
    N2_8.simpleStage_of hgen.1 hWc hW0 hinj⟩, T0, rfl, ?_⟩
  -- the segment is the path
  set F : ℝ → Sph := fun u => pt (γ (τ ((T : ℝ) * u))) with hFd
  have hseg : a.segment T = Curve.ofFun F := by
    unfold Stage.segment
    refine N6_3.ofFun_congr fun u hu => ?_
    have h1 : (T : ℝ) * u ≤ T := mul_le_of_le_one_right T.coe_nonneg hu.2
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

end IGBlueprint.Lib.N11_4Sqc

end
