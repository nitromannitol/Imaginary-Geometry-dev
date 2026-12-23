import IGBlueprint.Lib.N51_2FinRun
import IGBlueprint.Lib.N10_1MarkedTail

/-!
# Node 51.2: the one-point estimate for `4 < κ < 8`

`cap_narrow`: for `4 < κ < 8` and a bound `B` on the left cumulatives there are `a, C > 0` such that
for every ready word whose right cumulatives are nonnegative, the chord comes within `h x` of the
point `x > 0` with probability at most `C h ^ a`. This is `N9_2.CapPower κ B 0 0 a C`; node 10.1
has it for `0 < κ ≤ 4` (`N10_1.uniform_cap_estimate`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N51_2Fin

open ProbabilityTheory InteractingSLE.Zhan IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N10_1
  QuantumZipper.CA.Koebe
open scoped Classical

section Exhaust

variable {nL nR : ℕ} {K : CapObs nL nR} {Ω : Type*} {S : Proc Ω nL nR} {G : Set Ω}
  {T : ℕ → Ω → ℝ≥0} {M : ℝ} {n : ℕ} {x : ℝ} {ω : Ω} {t : ℝ≥0}

namespace NarData
variable (D : NarData K S x)
include D

theorem eventually_pack_eq (hG : ∀ ω ∈ G, S.Good T ω) (hω : ω ∈ G)
    (ht : (t : ℝ≥0∞) < S.ζ ω) (hH : 0 < runWidth K S t ω)
    (hT : ∀ᶠ n in atTop, t ≤ T n ω) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, packedX K S G T M n s ω = truePoint K S s ω := by
  have hp := (hG ω hω).1
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < runWidth K S t ω :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hH)
  filter_upwards [hT,hsmall] with n hn hε s hs
  rw [packedX_eq hω (hs.2.trans hn)]
  suffices he : (pack K S G T M n s ω).2 = trueLog K S s ω by
    rw [he]; rfl
  unfold trueLog
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le s.coe_nonneg]
  intro v hv
  have hvt := (Real.toNNReal_le_iff_le_coe.mpr hv.2).trans hs.2
  have hg := (D.stage_bounds hp ((ENNReal.coe_le_coe.mpr hvt).trans_lt ht)).1
  have hcut : floorAt K M n ≤ S.VR K.i1 v.toNNReal ω - S.W v.toNNReal ω := by
    refine (floorAt_spec K M n).2.1.trans (hε.le.trans
      ((D.anti hp ht ⟨bot_le,hvt⟩ ⟨bot_le,le_rfl⟩ hvt).trans ?_))
    exact sub_le_sub_left hg _
  simp only [logRate,Proc.Lam_of_le (S := S) hω (hvt.trans hn),Proc.Bg,ite_eq_left hω,
    Proc.cof,D.q_eq,sub_add_cancel,max_eq_left hcut,neg_div]

theorem eventually_cross (hG : ∀ ω ∈ G, S.Good T ω) (hω : ω ∈ G)
    (ht : (t : ℝ≥0∞) < S.ζ ω) (hH : 0 < runWidth K S t ω)
    (hT : ∀ᶠ n in atTop, t ≤ T n ω) (hM : M ≤ ratioQ K (truePoint K S t ω)) :
    ∀ᶠ n in atTop, M ≤ ratioQ K (terminalPoint K S G T M n ω) := by
  have h0 := D.start
  by_cases hsmall : M ≤ ratioQ K (startPt S)
  · exact Eventually.of_forall fun n => by
      have hi : startPt S ∈ exitSet (liveRegion K) (ratioQ K) M n :=
        Or.inr (Or.inr ⟨h0.1,hsmall⟩)
      rwa [terminalPoint,ite_eq_left hi]
  have hinit := eventually_notMem_exitSet (isOpen_liveRegion K) (liveRegion_compl K) h0.1
    (lt_of_not_ge hsmall)
  have he := D.eventually_pack_eq (M := M) hG hω ht hH hT
  have hc : ContinuousOn (truePoint K S · ω) (Icc 0 t) := by
    obtain ⟨j,hj⟩ := he.exists
    exact (continuous_packedX (K := K) (M := M) (n := j) hG ω).continuousOn.congr
      (fun s hs => (hj s hs).symm)
  have hu (s) (hs : s ∈ Icc 0 t) : truePoint K S s ω ∈ liveRegion K := by
    have hp := (hG ω hω).1
    exact D.live_of_width hp ((ENNReal.coe_le_coe.mpr hs.2).trans_lt ht)
      (hH.trans_le (D.anti hp ht hs ⟨bot_le,le_rfl⟩ hs.2)) _
  obtain ⟨j,hj⟩ := exists_level_of_continuousOn (liveRegion_compl K) (isOpen_liveRegion K) hc hu
  filter_upwards [hT,hinit,he,eventually_ge_atTop j] with n htT hi heq hn
  obtain ⟨htn,hkeep⟩ := hj n hn
  let X := packedX K S G T M n
  have hu' : X t ω ∈ liveRegion K := by
    unfold X
    rw [heq t ⟨bot_le,le_rfl⟩]
    exact hu t ⟨bot_le,le_rfl⟩
  have hm : M ≤ ratioQ K (X t ω) := by
    unfold X
    rwa [heq t ⟨bot_le,le_rfl⟩]
  have hhit : hittingBtwn X (exitSet (liveRegion K) (ratioQ K) M n) 0 n ω ≤ t :=
    hittingBtwn_le_of_mem bot_le (by exact_mod_cast htn) (Or.inr (Or.inr ⟨hu',hm⟩))
  rw [terminalPoint,ite_eq_right hi,capExit,locStop,ite_eq_left hω]
  erw [min_eq_left (hhit.trans htT)]
  refine le_Φ_hittingBtwn (X := X) (continuous_packedX hG ω) (continuousOn_ratioQ K)
    hu' hm htn ?_
  intro s hs
  unfold X
  rw [heq s hs]
  exact hkeep s hs

/-- `Q ^ a / 4` is below the observable. -/
theorem ratio_le {z : Pt nL nR} (hz : z ∈ liveRegion K) {u : ℝ} (hu : 0 ≤ u)
    (hQ : u ≤ ratioQ K z) : u ^ K.a / 4 ≤ wPhi K x z := by
  have h1 : 0 ≤ cY K z ^ K.α := Real.rpow_nonneg (cY_pos hz).le _
  have h2 : 0 ≤ K.b * (cH K z / psi x (c1 K z - cL K z)) ^ K.α :=
    mul_nonneg D.hb0 (Real.rpow_nonneg (div_pos hz.1 (psi_pos D.hx _)).le _)
  have h := phi_ge (α := 1) D.ha.le hu hQ (add_nonneg h1 h2)
  rw [Real.rpow_one] at h
  unfold wPhi
  rw [cE_eq, add_assoc]
  exact h

end NarData
end Exhaust

section Flow

variable {Ω : Type*} {q x M : ℝ} {w : Word} {X : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {K : CapObs w.left.length w.right.length}

theorem NarData.of_flow (D : NarData K (procOf q w X B) x) {ω : Ω} (hW : Continuous (X ω).W)
    (h0 : (X ω).W 0 = 0)
    (htr : (X ω).toDrive.transports w) (hM : 0 < M) (hQ : QExceeds x M (X ω)) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life ∧
      0 < runWidth K (procOf q w X B) t ω ∧
      M ≤ ratioQ K (truePoint K (procOf q w X B) t ω) := by
  obtain ⟨t,ht,⟨v,hv⟩,h⟩ := hQ
  have hW' : Continuous (X ω).realDriver := hW.comp continuous_real_toNNReal
  have h0' : (X ω).realDriver 0 = 0 := by
    change (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero,h0]
  have h1 : w.xR K.i1 = x := D.h1
  have hr : w.xR K.iR = 0 := D.hR
  have he := driver_at_mark hW htr ht h1 hv (u := (t : ℝ)) ⟨t.2,le_rfl⟩
  rw [Real.toNNReal_coe] at he
  have he0 := driver_at_zero htr ht hr
  have hw : runWidth K (procOf q w X B) t ω =
      (v t).re - sInf (N61_1.bmap (X ω).realDriver t ''
        (Ioi 0 ∩ N61_1.alive (X ω).realDriver t)) := by
    rw [← he,← he0,sub_sub_sub_cancel_right]
    rfl
  let L := -(∫ s in (0 : ℝ)..t, 2 / ((v s).re)^2)
  have hl : trueLog K (procOf q w X B) t ω = L := by
    apply congrArg Neg.neg
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le t.coe_nonneg]
    intro s hs
    change 2 / ((X ω).right w K.i1 s.toNNReal - (X ω).W s.toNNReal)^2 = _
    rw [driver_at_mark hW htr ht h1 hv hs]
  obtain ⟨hp,hb⟩ := opening_bound hW' h0' D.hx hM hv (Real.exp_pos L)
    (fun y u hy hyx hu => h y v u hy hyx hv hu)
  rw [← hw] at hp hb
  refine ⟨t,ht,hp,?_⟩
  change M ≤ Real.exp (trueLog K (procOf q w X B) t ω -
    Real.log (runWidth K (procOf q w X B) t ω))
  rwa [hl,Real.exp_sub,Real.exp_log hp]

theorem NarData.cap_hits (D : NarData K (procOf q w X B) x) {G : Set Ω} {T : ℕ → Ω → ℝ≥0}
    (hG : ∀ ω ∈ G, (procOf q w X B).Good T ω)
    {ω : Ω} (hω : ω ∈ G)
    (hex : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∃ n, t ≤ T n ω)
    (hTm : Monotone (fun n => T n ω)) (hW : Continuous (X ω).W)
    (h0 : (X ω).W 0 = 0) (htr : (X ω).toDrive.transports w)
    (hM : 0 < M) (hQ : QExceeds x M (X ω)) :
    ∀ᶠ n in atTop, M ^ K.a / 4 ≤
      wPhi K x (terminalPoint K (procOf q w X B) G T M n ω) := by
  obtain ⟨t,ht,hH,hb⟩ := D.of_flow hW h0 htr hM hQ
  obtain ⟨j,hj⟩ := hex t ht
  have he : ∀ᶠ n in atTop, t ≤ T n ω :=
    eventually_atTop.mpr ⟨j,fun _ h => hj.trans (hTm h)⟩
  filter_upwards [D.eventually_cross hG hω ht hH he hb] with n hn
  exact D.ratio_le (D.terminal_live hG ω) hM.le hn

end Flow

/-! ### The tail -/

/-- Markov's inequality for the stopped observables. -/
theorem tail_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a c m : ℝ} (hm : 0 < m) (hc : c = a * m) {E : Set Ω}
    (F : ℕ → Ω → ℝ) (hpos : ∀ n ω, 0 ≤ F n ω) (hint : ∀ n, Integrable (F n) P)
    (hbound : ∀ n, ∫ ω, F n ω ∂P ≤ c)
    (hhit : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop, m ≤ F n ω) :
    P E ≤ ENNReal.ofReal a := by
  let A (N : ℕ) := {ω | ∀ n ≥ N, m ≤ F n ω}
  have hmon : Monotone A := fun _ _ hij _ h n hn => h n (hij.trans hn)
  have hsub : P E ≤ P (⋃ n, A n) := by
    refine measure_mono_ae ?_
    filter_upwards [hhit] with ω hω hE
    exact mem_iUnion.mpr (eventually_atTop.mp (hω hE))
  refine hsub.trans ?_
  rw [hmon.measure_iUnion]
  refine iSup_le fun n => ?_
  have h := N9_2Run.real_le_of_integral_le (hpos n) (hint n) hm
    (E := A n) (fun _ h => h n le_rfl) (hbound n)
  rw [hc, mul_div_cancel_right₀ _ hm.ne'] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top P (A n))).symm.trans_le
    (ENNReal.ofReal_le_ofReal h)

/-- The constant of the tail. -/
def narFactor (B a : ℝ) : ℝ := 4 * (1 / (4 * koebeCovConst)) ^ a * (5 / 4 + B / 2)

theorem narFactor_pos {B a : ℝ} (hB : 0 ≤ B) : 0 < narFactor B a := by
  have h := koebeCovConst_pos
  unfold narFactor
  positivity

theorem nar_cancel {B a x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    x ^ (-a) * (5 / 4 + B / 2) =
      narFactor B a * u ^ (-a) * ((koebeCovConst / (1 / (4 * u) * x)) ^ a / 4) := by
  have hc := koebeCovConst_pos
  have e1 : koebeCovConst / (1 / (4 * u) * x) = 4 * koebeCovConst * u / x := by
    field_simp
  have h4 : (0 : ℝ) < 4 * koebeCovConst := by positivity
  have e2 : (1 / (4 * koebeCovConst)) ^ a * (4 * koebeCovConst) ^ a = 1 := by
    rw [← Real.mul_rpow (by positivity) h4.le, one_div, inv_mul_cancel₀ h4.ne', Real.one_rpow]
  have e3 : u ^ (-a) * u ^ a = 1 := by
    rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
  rw [e1, Real.div_rpow (by positivity) hx.le, Real.mul_rpow h4.le hu.le, narFactor,
    Real.rpow_neg hx.le]
  field_simp
  linear_combination -(5 * 2 + 4 * B) * e2 * (u ^ (-a) * u ^ a) - (5 * 2 + 4 * B) * e3

theorem marked_estimate {q x u : ℝ} (hq : 0 < q) {w : Word}
    {e : Experiment} {X : e.space → Stage} (hw : w.ordered) (hR : Runs q w e.law X)
    (hu : 0 < u) (K : CapObs w.left.length w.right.length)
    (hD : ∀ B : ℝ≥0 → e.space → ℝ, NarData K (procOf q w X B) x) :
    e.law {ω | QExceeds x (koebeCovConst / (1 / (4 * u) * x)) (X ω)} ≤
      ENNReal.ofReal (narFactor K.B K.a * u ^ (-K.a)) := by
  obtain ⟨-,⟨F,B,hEv⟩,hfg⟩ := hR
  have htr := N2_1.ae_reciprocal_transports hEv
  obtain ⟨hPm,hE⟩ := hEv
  have := hPm
  by_cases hready : w.ready
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hE.2.2.2.2] with ω hp hQ
    exact false_of_threshold (a := X ω) (β := fun t => B t ω) (q := q) hready hw hp hQ
  have D := hD B
  have hx := D.hx
  let M := koebeCovConst / (1 / (4 * u) * x)
  have hM : 0 < M := div_pos koebeCovConst_pos (by positivity)
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hready.2 hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F e.law)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂e.law, (procOf q w X B).Good T ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∃ k, t ≤ T k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, (procOf q w X B).Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : e.law Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F e.law 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F e.law)
      ((procOf q w X B).Bg G) e.law := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F e.law
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ (procOf q w X B).W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ ((procOf q w X B).VL j) := fun j =>
    InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ ((procOf q w X B).VR i) := fun i =>
    InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F e.law t]
      ((procOf q w X B).B t) := fun t => hBA.2.1 t
  let S := procOf q w X B
  have hpack (n : ℕ) (t : ℝ≥0) :
      Measurable[InteractingSLE.usualAugmentation F e.law t] (pack K S G T M n t) :=
    measurable_augment K (floorAt_spec K M n).1 (Proc.continuous_Lam hG n)
      (Proc.continuous_Bg hG) (Proc.measurable_Lam hWA hVLA hVRA hBm hGm0 hG (hTG n))
      hBg.2.1 t
  have hmoment (n : ℕ) := D.moment hG (hpack n) hBg hGm0 (hTG n)
  refine tail_of_moment (m := M ^ K.a / 4) (by positivity) (nar_cancel hx hu)
    (fun n ω => wPhi K x (terminalPoint K S G T M n ω))
    (fun n ω => (wPhi_pos hx (D.terminal_live hG ω) D.hb0).le) (fun n => (hmoment n).1)
    (fun n => (hmoment n).2) ?_
  filter_upwards [hGae,hfg,htr] with ω hω hf htr' hQ
  exact D.cap_hits hG hω (hGgood ω hω).2 (hTm ω) hf.1.1 (hG ω hω).1.1 htr'.2 hM hQ

/-- **The one-point estimate for `4 < κ < 8`.** -/
theorem cap_narrow (k B : ℝ) (hk : narrow k) (hB : 0 ≤ B) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ N9_2.CapPower k B 0 0 a C := by
  have hk0 : (0 : ℝ) < k := by linarith [hk.1]
  let α : ℝ := (8 / k - 1) / 2
  have h8 : 1 < 8 / k := by rw [lt_div_iff₀ hk0]; linarith [hk.2]
  have h2 : 8 / k < 2 := by rw [div_lt_iff₀ hk0]; linarith [hk.1]
  have hα : 0 < α := by simp only [α]; linarith
  have hα1 : α ≤ 1 := by simp only [α]; linarith
  have hαk : 2 - (1 + α) * (k / 4) = 1 - k / 8 := by
    simp only [α]
    field_simp
    ring
  have hc : 0 < 1 - k / 8 := by linarith [hk.2]
  let a : ℝ := α * (1 - k / 8) / (5 / 4 + B / 2)
  have ha : 0 < a := by positivity
  have hF := narFactor_pos (a := a) hB
  refine ⟨a, narFactor B a * 4 ^ a, ha, by positivity, N9_2Tail.capPower_of_tail ha hF
    fun w hw hL x hx hr hm u hu => ?_⟩
  obtain ⟨w1, o1, c1, s1, m1, pR1, -⟩ := step_R hk0 w hw.1 (le_refl (0 : ℝ))
  obtain ⟨w2, o2, c2, s2, m2, pR2, -⟩ := step_R hk0 w1 o1 hx.le
  obtain ⟨w3, o3, c3, s3, m3, pR3, -⟩ := step_R hk0 w2 o2 (by linarith : (0 : ℝ) ≤ 2 * x)
  obtain ⟨w4, o4, c4, s4, m4, pR4, -⟩ := step_L hk0 w3 o3 (le_refl (0 : ℝ))
  have hcum : ∀ s r, w4.cum s r = w.cum s r := fun s r => by rw [s4, s3, s2, s1]
  have hch : chordal k w4 = chordal k w := by rw [c4, c3, c2, c1]
  rw [← hch]
  obtain ⟨iR, hR⟩ := pR4 0 (pR3 0 (pR2 0 m1))
  obtain ⟨i1, h1⟩ := pR4 x (pR3 x m2)
  obtain ⟨i2, h2'⟩ := pR4 _ m3
  obtain ⟨jL, hL'⟩ := m4
  refine real_approaches_le_ord hk0 o4 hx hu
    (mul_nonneg hF.le (Real.rpow_nonneg (by linarith) _)) fun e X hrun => ?_
  let K : CapObs w4.left.length w4.right.length :=
    ⟨k, a, α, B, B / 2, w4.ρL, w4.ρR, iR, i1, i2, jL⟩
  refine marked_estimate hk0 o4 hrun (by linarith : 0 < u) K fun β => ?_
  refine ⟨hx, rfl, rfl, rfl, o4, hR, hL', h1, h2', hk.1.le, ha, hα, hα1, hB, rfl, ?_, ?_, ?_⟩
  · show a * (5 / 4 + B / 2) ≤ α * (2 - (1 + α) * (k / 4))
    rw [hαk]
    exact (div_mul_cancel₀ _ (by positivity)).le
  · intro z hz
    have h := hL z hz
    rw [← hcum, cum_left_eq w4 o4] at h
    exact h
  · intro z hz
    have h : 0 ≤ w.cum .right z := by
      rcases lt_or_ge z (2 * x) with h | h
      · exact hr z ⟨hz, h⟩
      · exact hm z h
    rw [← hcum, cum_right_eq w4 o4] at h
    exact h

end IGBlueprint.Lib.N51_2Fin
