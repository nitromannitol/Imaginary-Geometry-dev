import IGBlueprint.Lib.ExtZhanDisc
import IGBlueprint.Lib.FwdMeas
import IGBlueprint.Lib.SemimartExit
import InteractingSLE.Spec.Ito.Localize

/-! # The Itô formula for functions of finitely many points of the flow -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open InteractingSLE (IsFilteredBrownianReal)
open InteractingSLE.Ito (itoGen partialFst partialSndSnd)
open scoped NNReal

namespace IGBlueprint.Lib.ExtZhan

/-- A filtered Brownian motion all of whose paths keep every positive point alive. -/
structure Frame {Ω : Type*} {mΩ : MeasurableSpace Ω} (κ : ℝ) (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) : Prop where
  bm : IsFilteredBrownianReal 𝓕 B P
  cont : ∀ ω, Continuous (B · ω)
  alive : ∀ ω, Alive (drive κ B ω)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

theorem measurable_X_of {α : Type*} [MeasurableSpace α] {W : α → ℝ → ℝ} (hal : ∀ a, Alive (W a))
    {T : ℝ} (hT : 0 ≤ T) (hm : ∀ r ∈ Icc (0 : ℝ) T, Measurable fun a => W a r) {x : ℝ}
    (hx : 0 < x) : Measurable fun a => X (W a) x T := by
  have hcut : ∀ a, Continuous fun r : Icc (0 : ℝ) T => W a r := fun a =>
    (hal a).cont.comp continuous_subtype_val
  set c : α → C(Icc (0 : ℝ) T, ℝ) := fun a => ⟨fun r => W a r, hcut a⟩ with hc
  have hcm : Measurable c := ContinuousMap.measurable_iff_eval.2 fun r => hm r r.2
  have hfc : ∀ a z, fwdMap (W a) T z = fwdMap (QuantumZipper.extIccPath hT (c a)) T z :=
    fun a z => InteractingSLE.Ito.fwdMap_congr_of_eqOn fun r hr => by
      rw [QuantumZipper.extIccPath_of_mem _ _ hr]; rfl
  have hn : ∀ n : ℕ, Measurable fun a => (fwdMap (W a) T (FwdMeas.zn x n)).re := by
    intro n
    have h1 := (FwdMeas.measurable_fz (FwdMeas.zn_im x n) hT).comp hcm
    simp only [hfc]
    exact Complex.measurable_re.comp h1
  refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun a => ?_)
  have h1 := InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive (hal a).cont
    hT ((hal a).isSol hx hT)
  exact (Complex.continuous_re.tendsto _).comp (h1.tendsto.comp (FwdMeas.tendsto_zn x))

theorem Frame.measurable_drive (fr : Frame κ P 𝓕 B) {t : ℝ≥0} {r : ℝ} (hr : r ≤ t) :
    Measurable[𝓕 t] fun ω => drive κ B ω r :=
  (((fr.bm.2.1 _).mono (𝓕.mono (Real.toNNReal_le_iff_le_coe.2 hr)) le_rfl).const_mul _ :
    Measurable[𝓕 t] _)

theorem Frame.measurable_X (fr : Frame κ P 𝓕 B) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => X (drive κ B ω) x t :=
  @measurable_X_of Ω (𝓕 t) _ fr.alive t t.coe_nonneg (fun _ hr => fr.measurable_drive hr.2) x hx

variable {ι : Type} [Fintype ι]

/-- The generator of the centred flow of several points. -/
def gen (κ : ℝ) (F : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  fderiv ℝ F y (fun i => 2 / y i) + κ / 2 * fderiv ℝ (fderiv ℝ F) y (fun _ => 1) (fun _ => 1)

/-- The positions of the points `x i` at time `t`. -/
def Xv (W : ℝ → ℝ) (x : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => X W (x i) t

/-- The linear map from Itô coordinates to positions. -/
def pos (ι : Type) [Fintype ι] (κ : ℝ) : (((ι → ℝ) × ℝ) × ℝ) →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ) -
    ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ((ι → ℝ) × ℝ) ℝ)
      (fun _ : ι => √κ)

theorem pos_apply (κ : ℝ) (p : ((ι → ℝ) × ℝ) × ℝ) (i : ι) : pos ι κ p i = p.1.1 i - √κ * p.2 := by
  simp [pos, mul_comm]

/-- The discounted observable in Itô coordinates. -/
def obs (κ : ℝ) (F : (ι → ℝ) → ℝ) (p : ((ι → ℝ) × ℝ) × ℝ) : ℝ :=
  Real.exp (-p.1.2) * F (pos ι κ p)

theorem itoGen_obs (hκ : 0 ≤ κ) {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 3 F U) {p : ((ι → ℝ) × ℝ) × ℝ} (hp : pos ι κ p ∈ U) (v : (ι → ℝ) × ℝ) :
    itoGen (obs κ F) p v = Real.exp (-p.1.2) * (fderiv ℝ F (pos ι κ p) v.1 - v.2 * F (pos ι κ p) +
      κ / 2 * fderiv ℝ (fderiv ℝ F) (pos ι κ p) (fun _ => 1) (fun _ => 1)) := by
  set L := pos ι κ
  have hdF : ∀ y ∈ U, HasFDerivAt F (fderiv ℝ F y) y := fun y hy =>
    ((hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hddF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (L p)) (L p) :=
    (((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  let S : (((ι → ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  have hE : ∀ q : ((ι → ℝ) × ℝ) × ℝ, HasFDerivAt (fun q : ((ι → ℝ) × ℝ) × ℝ => Real.exp (-q.1.2))
      (Real.exp (-q.1.2) • (-S)) q := fun q => (S.hasFDerivAt.neg).exp
  have hO : ∀ q, L q ∈ U → HasFDerivAt (obs κ F)
      (Real.exp (-q.1.2) • ((fderiv ℝ F (L q)).comp L) + F (L q) • (Real.exp (-q.1.2) • (-S))) q :=
    fun q hq => (hE q).mul ((hdF _ hq).comp q L.hasFDerivAt)
  have hLo : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hsq : √κ * √κ = κ := Real.mul_self_sqrt hκ
  have hL1 : L ((0 : (ι → ℝ) × ℝ), (1 : ℝ)) = (-√κ) • (fun _ : ι => (1 : ℝ)) := by
    funext i; rw [pos_apply]; simp
  have hS1 : S ((0 : (ι → ℝ) × ℝ), (1 : ℝ)) = 0 := by simp [S]
  have h1 : ∀ q, L q ∈ U → fderiv ℝ (obs κ F) q ((0 : (ι → ℝ) × ℝ), (1 : ℝ)) =
      Real.exp (-q.1.2) * (-√κ * fderiv ℝ F (L q) (fun _ => 1)) := by
    intro q hq
    rw [(hO q hq).fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, neg_apply, hS1, hL1, map_smul, smul_eq_mul]
    ring
  have hobs2 : ContDiffAt ℝ 3 (obs κ F) p := by
    refine ContDiffAt.mul (by fun_prop) ?_
    exact (hF.contDiffAt (hU.mem_nhds hp)).comp p L.contDiff.contDiffAt
  have hd2 : HasFDerivAt (fderiv ℝ (obs κ F)) (fderiv ℝ (fderiv ℝ (obs κ F)) p) p :=
    ((hobs2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : partialSndSnd (obs κ F) p = Real.exp (-p.1.2) *
      (κ * fderiv ℝ (fderiv ℝ F) (L p) (fun _ => 1) (fun _ => 1)) := by
    have ha : HasFDerivAt (fun q => fderiv ℝ (obs κ F) q ((0 : (ι → ℝ) × ℝ), (1 : ℝ)))
        ((fderiv ℝ (fderiv ℝ (obs κ F)) p).flip ((0 : (ι → ℝ) × ℝ), (1 : ℝ))) p := by
      have := hd2.clm_apply (hasFDerivAt_const ((0 : (ι → ℝ) × ℝ), (1 : ℝ)) p)
      simpa using this
    have hb0 : HasFDerivAt (fun q => fderiv ℝ F (L q) (fun _ : ι => (1 : ℝ)))
        (((fderiv ℝ (fderiv ℝ F) (L p)).comp L).flip (fun _ => 1)) p := by
      have := (hddF.comp p L.hasFDerivAt).clm_apply (hasFDerivAt_const (fun _ : ι => (1 : ℝ)) p)
      simpa using this
    have hb := (hE p).mul (hb0.const_mul (-√κ))
    have hc := (hb.congr_of_eventuallyEq
      (by filter_upwards [hLo.mem_nhds hp] with q hq using h1 q hq)).unique ha
    have hd := congrArg (fun T => T ((0 : (ι → ℝ) × ℝ), (1 : ℝ))) hc
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, neg_apply, hS1, hL1, map_smul,
      smul_eq_mul, ContinuousLinearMap.flip_apply] at hd
    unfold partialSndSnd
    rw [← hd]
    linear_combination (Real.exp (-p.1.2) *
      fderiv ℝ (fderiv ℝ F) (L p) (fun _ => 1) (fun _ => 1)) * hsq
  have hLv : L (v, (0 : ℝ)) = v.1 := by funext i; rw [pos_apply]; simp
  have hSv : S (v, (0 : ℝ)) = v.2 := by simp [S]
  unfold itoGen
  rw [h2, InteractingSLE.Ito.partialFst_apply, (hO p hp).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply, hSv, hLv, smul_eq_mul]
  ring

end IGBlueprint.Lib.ExtZhan
