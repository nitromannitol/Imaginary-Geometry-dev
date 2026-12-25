/-
The one point estimate for a driving function with force points and the drift of a singularity:
the probability that the conformal radius at `w` gets below `e` is at most a constant times
`(e / Im w) ^ d`.
-/
import IGBlueprint.Lib.PrintedP4AreaFlow
import IGBlueprint.Lib.PrintedP4AreaPhi
import InteractingSLE.Spec.Ito.Localize
import InteractingSLE.Spec.Restart.FlowStopIdentCMIConvXExit
import InteractingSLE.Spec.Exist.StagedLaw2Flow

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.AreaRate

open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Ito

/-- The driving function, the force points and the lifetime, with the singularity at `z`. -/
structure Sys (Ω : Type) where
  κ : ℝ
  α : ℝ
  β : ℝ
  z : ℂ
  nL : ℕ
  nR : ℕ
  xL : Fin nL → ℝ
  xR : Fin nR → ℝ
  ρL : Fin nL → ℝ
  ρR : Fin nR → ℝ
  B : ℝ≥0 → Ω → ℝ
  W : ℝ≥0 → Ω → ℝ
  VL : Fin nL → ℝ≥0 → Ω → ℝ
  VR : Fin nR → ℝ≥0 → Ω → ℝ
  ζ : Ω → ℝ≥0∞

variable {Ω : Type} (S : Sys Ω)

/-- The driving function of one sample. -/
def Sys.path (ω : Ω) : ℝ → ℝ := fun s => S.W s.toNNReal ω

/-- The path properties at a time before the lifetime. -/
structure Sys.At (ω : Ω) (t : ℝ≥0) : Prop where
  contW : ContinuousOn (fun s => S.W s ω) (Iic t)
  contL : ∀ i, ContinuousOn (fun s => S.VL i s ω) (Iic t)
  contR : ∀ i, ContinuousOn (fun s => S.VR i s ω) (Iic t)
  zero : S.W 0 ω = 0
  zeroL : ∀ i, S.VL i 0 ω = S.xL i
  zeroR : ∀ i, S.VR i 0 ω = S.xR i
  le : ∀ i, S.VL i t ω ≤ S.W t ω
  ge : ∀ i, S.W t ω ≤ S.VR i t ω
  eqL : ∀ i, IntervalIntegrable (fun s : ℝ => (S.W s.toNNReal ω - S.VL i s.toNNReal ω)⁻¹)
      volume 0 t ∧
    S.VL i t ω = S.xL i + ∫ s in (0 : ℝ)..t, 2 / (S.VL i s.toNNReal ω - S.W s.toNNReal ω)
  eqR : ∀ i, IntervalIntegrable (fun s : ℝ => (S.W s.toNNReal ω - S.VR i s.toNNReal ω)⁻¹)
      volume 0 t ∧
    S.VR i t ω = S.xR i + ∫ s in (0 : ℝ)..t, 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)
  hz : S.z ∉ fwdHull (S.path ω) t
  nullL : ∀ i, volume {s : ℝ | s ∈ Icc (0 : ℝ) t ∧ S.W s.toNNReal ω = S.VL i s.toNNReal ω} = 0
  nullR : ∀ i, volume {s : ℝ | s ∈ Icc (0 : ℝ) t ∧ S.W s.toNNReal ω = S.VR i s.toNNReal ω} = 0
  drift : IntervalIntegrable
    (fun s => IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β (S.path ω) s S.z) volume 0 t
  eq : S.W t ω = Real.sqrt S.κ * S.B t ω
    + (∑ i, ∫ s in (0 : ℝ)..t, S.ρL i / (S.W s.toNNReal ω - S.VL i s.toNNReal ω))
    + (∑ i, ∫ s in (0 : ℝ)..t, S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω))
    + ∫ s in (0 : ℝ)..t, IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β (S.path ω) s S.z

/-- The hypotheses on the system. -/
structure Sys.Good [MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (P : Measure Ω) : Prop where
  κ0 : 0 < S.κ
  κ4 : S.κ < 4
  z0 : 0 < S.z.im
  bm : IsFilteredBrownianReal 𝓕 S.B P
  Bc : ∀ ω, Continuous (S.B · ω)
  B0 : ∀ ω, S.B 0 ω = 0
  adW : AdaptedBefore 𝓕 S.ζ S.W
  adL : ∀ i, AdaptedBefore 𝓕 S.ζ (S.VL i)
  adR : ∀ i, AdaptedBefore 𝓕 S.ζ (S.VR i)
  at_ : ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < S.ζ ω → S.At ω t

/-- The sizes of the Brownian motion, the driving function and the force points. -/
def Sys.size (t : ℝ≥0) (ω : Ω) : ℝ :=
  |S.W t ω| + |S.B t ω| + (∑ i, |S.VL i t ω|) + ∑ i, |S.VR i t ω|

/-- The margin: nonnegative as long as the flow stays within the bounds and the conformal radius
at `w` is at least `e`. -/
def Sys.margin (w : ℂ) (c δ m e : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (min ((fwdMap (S.path ω) t S.z).im - c)
      (min ((fwdMap (S.path ω) t w).im - δ)
        (max ((fwdMap (S.path ω) t w).im
            * Real.exp (-(logDerivFwd (S.path ω) t w).re) - e)
          (δ / 2 - (fwdMap (S.path ω) t w).im))))
    (m - S.size t ω)

variable {S}

/-- The driving function stopped at `T`. -/
def Sys.stop (S : Sys Ω) (ω : Ω) (T : ℝ≥0) : ℝ → ℝ := fun s => S.W (min s.toNNReal T) ω

theorem stop_cont {ω : Ω} {T : ℝ≥0} (h : S.At ω T) : Continuous (S.stop ω T) :=
  h.contW.comp_continuous (continuous_real_toNNReal.min continuous_const)
    fun _ => mem_Iic.2 (min_le_right _ _)

theorem stop_eq (ω : Ω) {T : ℝ≥0} {s : ℝ} (hs : s ≤ (T : ℝ)) :
    S.stop ω T s = S.path ω s := by
  have : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs
  simp only [Sys.stop, Sys.path, min_eq_left this]

theorem stop_flow (ω : Ω) {T : ℝ≥0} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (T : ℝ)) (z : ℂ) :
    fwdMap (S.path ω) s z = fwdMap (S.stop ω T) s z ∧
      logDerivFwd (S.path ω) s z = logDerivFwd (S.stop ω T) s z := by
  have h := flow_congr (V := S.path ω) (V' := S.stop ω T) hs0
    (fun r hr => (stop_eq ω (hr.2.trans hs)).symm) z
  exact ⟨h.1 s ⟨hs0, le_rfl⟩, h.2⟩

theorem stop_zero {ω : Ω} {T : ℝ≥0} (h : S.At ω T) : S.stop ω T 0 = 0 := by
  have : (min (Real.toNNReal 0) T) = 0 := by simp
  simp only [Sys.stop, this, h.zero]

/-- The singularity is not swallowed. -/
theorem alive_z {ω : Ω} {T : ℝ≥0} (h : S.At ω T) (hz0 : 0 < S.z.im) :
    S.z ∈ H \ fwdHull (S.stop ω T) T := by
  have h1 : ENNReal.ofReal (T : ℝ) < swallowTime (S.path ω) S.z := by
    by_contra hc
    exact h.hz ⟨hz0, not_lt.1 hc⟩
  obtain ⟨_, ⟨T', ⟨-, u, hu⟩, rfl⟩, hlt⟩ := lt_sSup_iff.1 h1
  have hTT' : (T : ℝ) ≤ T' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le
  have hu' : IsForwardSol (S.stop ω T) S.z T u :=
    ⟨hu.1.mono (Icc_subset_Icc_right hTT'), fun r hr => by
      rw [stop_eq ω hr.2]
      exact hu.2 r ⟨hr.1, hr.2.trans hTT'⟩⟩
  exact ⟨hz0, fun hK => absurd hK.2 (not_le.2
    (Thm11Asm.ofReal_lt_swallowTime_of_sol (stop_cont h) hz0 (NNReal.coe_nonneg T) ⟨u, hu'⟩))⟩

/-! ### Measurability before the lifetime -/

section Meas

variable [mΩ : MeasurableSpace Ω]

theorem meas_sub {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (ha : AdaptedBefore 𝓕 ζ X) {r q : ℝ≥0} (h : r ≤ q) :
    Measurable[(𝓕 q).comap (Subtype.val : {ω // (q : ℝ≥0∞) < ζ ω} → Ω)]
      (fun a => X r a.1) := by
  intro A hA
  refine ⟨_, 𝓕.mono h _ (ha r A hA), ?_⟩
  ext a
  have : (r : ℝ≥0∞) < ζ a.1 := lt_of_le_of_lt (ENNReal.coe_le_coe.2 h) a.2
  simp [this]

/-- The flow of one point is measurable in a measurable family of driving functions. -/
theorem flow_meas {α : Type*} [MeasurableSpace α] (V : α → ℝ → ℝ) (hVc : ∀ a, Continuous (V a))
    (hVm : ∀ s, Measurable fun a => V a s) (hV0 : ∀ a, V a 0 = 0) {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    Measurable (fun a => fwdMap (V a) t w) ∧
      Measurable (fun a => (logDerivFwd (V a) t w).re) := by
  refine ⟨(Exist.StagedLaw.measurable_fwdMap_param hVc hVm hV0 (τ := fun _ => t)
    measurable_const (fun _ => ht) (y := fun _ => w) measurable_const).1, ?_⟩
  have hj : Measurable fun p : α × ℝ => fwdMap (V p.1) (max p.2 0) w :=
    (Exist.StagedLaw.measurable_fwdMap_param (α := α × ℝ) (W := fun p => V p.1)
      (fun p => hVc p.1) (fun s => (hVm s).comp measurable_fst) (fun p => hV0 p.1)
      (τ := fun p => max p.2 0) (measurable_snd.max measurable_const)
      (fun p => le_max_right _ _) (y := fun _ => w) measurable_const).1
  have hf : Measurable fun p : α × ℝ => 2 / fwdMap (V p.1) (max p.2 0) w ^ 2 :=
    measurable_const.div (hj.pow_const 2)
  have hi : StronglyMeasurable fun a =>
      ∫ s in Ioc (0 : ℝ) t, 2 / fwdMap (V a) (max s 0) w ^ 2 :=
    hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
  have e : (fun a => (logDerivFwd (V a) t w).re)
      = fun a => (-∫ s in Ioc (0 : ℝ) t, 2 / fwdMap (V a) (max s 0) w ^ 2).re := by
    funext a
    rw [logDerivFwd, intervalIntegral.integral_of_le ht]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    show 2 / fwdMap (V a) s w ^ 2 = 2 / fwdMap (V a) (max s 0) w ^ 2
    rw [max_eq_left hs.1.le]
  rw [e]
  exact Complex.measurable_re.comp hi.measurable.neg

end Meas

/-! ### The bound -/

/-- The state at a time before the lifetime. -/
def Sys.val (S : Sys Ω) (w : ℂ) (t : ℝ≥0) (ω : Ω) : St S.nL S.nR :=
  (fwdMap (S.path ω) t w + (S.W t ω : ℂ), (logDerivFwd (S.path ω) t w).re,
    fun i => S.VL i t ω, fun i => S.VR i t ω, S.W t ω - Real.sqrt S.κ * S.B t ω)

/-- The state at time zero. -/
def Sys.init (S : Sys Ω) (w : ℂ) : St S.nL S.nR := (w, 0, S.xL, S.xR, 0)

/-- The time derivative of the state. -/
def Sys.vel (S : Sys Ω) (w : ℂ) (r : ℝ) (ω : Ω) : St S.nL S.nR :=
  (2 / fwdMap (S.path ω) r w, -(2 / fwdMap (S.path ω) r w ^ 2).re,
    fun i => 2 / (S.VL i r.toNNReal ω - S.W r.toNNReal ω),
    fun i => 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω),
    (∑ i, S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω))
      + (∑ i, S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω))
      + IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β (S.path ω) r S.z)

/-- The constant of the drift of the singularity. -/
def Sys.Mc (S : Sys Ω) (c : ℝ) : ℝ := 2 * Real.sqrt S.κ * (|S.α| + |S.β|) / c

theorem abs_drift_le {c : ℝ} (hc : 0 < c) (V : ℝ → ℝ) (r : ℝ) (z : ℂ)
    (h : c ≤ (fwdMap V r z).im) :
    |IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β V r z| ≤ S.Mc c := by
  set f := fwdMap V r z with hf
  have hn : c ≤ ‖f‖ := h.trans ((le_abs_self _).trans (Complex.abs_im_le_norm f))
  have hi : ‖f⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hc hn
  have h1 : |(f⁻¹).im| ≤ c⁻¹ := (Complex.abs_im_le_norm _).trans hi
  have h2 : |(f⁻¹).re| ≤ c⁻¹ := (Complex.abs_re_le_norm _).trans hi
  have h3 : |S.β * (f⁻¹).im - S.α * (f⁻¹).re| ≤ (|S.α| + |S.β|) * c⁻¹ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, add_comm (|S.α| * c⁻¹)]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  unfold IGBlueprint.PrintedIV.singularDrift Sys.Mc
  rw [← hf, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt S.κ),
    div_eq_mul_inv, mul_assoc (2 * Real.sqrt S.κ)]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- A force point integral: integrable, with a bound from the value of the force point. -/
theorem force_bound {t : ℝ} (ht : 0 ≤ t) {V U : ℝ → ℝ} {x y ρ : ℝ}
    (hsign : (∀ r ∈ Icc (0 : ℝ) t, V r ≤ U r) ∨ (∀ r ∈ Icc (0 : ℝ) t, U r ≤ V r))
    (hint : IntervalIntegrable (fun r => (U r - V r)⁻¹) volume 0 t)
    (heq : y = x + ∫ r in (0 : ℝ)..t, 2 / (V r - U r)) :
    IntervalIntegrable (fun r => 2 / (V r - U r)) volume 0 t ∧
      IntervalIntegrable (fun r => ρ / (U r - V r)) volume 0 t ∧
      ∫ r in (0 : ℝ)..t, |2 / (V r - U r)| ≤ |y| + |x| ∧
      ∫ r in (0 : ℝ)..t, |ρ / (U r - V r)| ≤ |ρ| / 2 * (|y| + |x|) := by
  have e1 : (fun r => 2 / (V r - U r)) = fun r => -2 * (U r - V r)⁻¹ := by
    funext r
    rw [← neg_sub (U r), div_neg, div_eq_mul_inv, neg_mul]
  have h1 : IntervalIntegrable (fun r => 2 / (V r - U r)) volume 0 t := by
    rw [e1]
    exact hint.const_mul _
  have h2 : IntervalIntegrable (fun r => ρ / (U r - V r)) volume 0 t := by
    simp only [div_eq_mul_inv]
    exact hint.const_mul _
  have h3 : ∫ r in (0 : ℝ)..t, |2 / (V r - U r)| ≤ |y| + |x| := by
    have hi : ∫ r in (0 : ℝ)..t, 2 / (V r - U r) = y - x := by linarith
    have hyx : |y - x| ≤ |y| + |x| := abs_sub _ _
    rcases hsign with h | h
    · have e2 : ∫ r in (0 : ℝ)..t, |2 / (V r - U r)|
          = ∫ r in (0 : ℝ)..t, -(2 / (V r - U r)) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le ht] at hr
        exact abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_two
          (sub_nonpos.2 (h r hr)))
      rw [e2, intervalIntegral.integral_neg, hi]
      exact (neg_le_abs _).trans hyx
    · have e2 : ∫ r in (0 : ℝ)..t, |2 / (V r - U r)|
          = ∫ r in (0 : ℝ)..t, 2 / (V r - U r) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le ht] at hr
        exact abs_of_nonneg (div_nonneg zero_le_two (sub_nonneg.2 (h r hr)))
      rw [e2, hi]
      exact (le_abs_self _).trans hyx
  refine ⟨h1, h2, h3, ?_⟩
  have e3 : (fun r => |ρ / (U r - V r)|) = fun r => |ρ| / 2 * |2 / (V r - U r)| := by
    funext r
    rw [abs_div, abs_div, abs_sub_comm (U r), abs_two]
    ring
  rw [e3, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

variable [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- The margin is continuous before the lifetime. -/
theorem continuousOn_margin (hS : S.Good 𝓕 P) {w : ℂ} (hw : 0 < w.im) (c : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (m e : ℝ) (ω : Ω) :
    ContinuousOn (fun t => S.margin w c δ m e t ω) {t | (t : ℝ≥0∞) < S.ζ ω} := by
  intro t0 ht0
  obtain ⟨T, h0T, hTζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (show (t0 : ℝ≥0∞) < S.ζ ω from ht0)
  have h0T' : t0 < T := ENNReal.coe_lt_coe.1 h0T
  have hA := hS.at_ ω T hTζ
  set V := S.stop ω T with hVdef
  have hV : Continuous V := stop_cont hA
  have hIic : Iic T ∈ 𝓝 t0 := Iic_mem_nhds h0T'
  have hcoe : ∀ (f : ℝ → ℝ), ContinuousOn f (Ici 0) → ContinuousAt (fun t : ℝ≥0 => f t) t0 := by
    intro f hf
    have h : Continuous fun t : ℝ≥0 => f t :=
      hf.comp_continuous NNReal.continuous_coe fun t => (NNReal.coe_nonneg t)
    exact h.continuousAt
  have hhz : ContinuousAt (fun t : ℝ≥0 => (fwdMap V t S.z).im) t0 :=
    hcoe _ (continuousOn_height hV hS.z0)
  have hhw : ContinuousAt (fun t : ℝ≥0 => (fwdMap V t w).im) t0 :=
    hcoe _ (continuousOn_height hV hw)
  have hat : ∀ (f : ℝ≥0 → ℝ), ContinuousOn f (Iic T) → ContinuousAt f t0 :=
    fun f hf => hf.continuousAt hIic
  have hsize : ContinuousAt (fun t => S.size t ω) t0 := by
    unfold Sys.size
    exact (((hat _ hA.contW).abs.add (hS.Bc ω).continuousAt.abs).add
      (tendsto_finset_sum _ fun i _ => (hat _ (hA.contL i)).abs)).add
      (tendsto_finset_sum _ fun i _ => (hat _ (hA.contR i)).abs)
  set h : ℝ≥0 → ℝ := fun t => (fwdMap V t w).im with hh
  set g : ℝ≥0 → ℝ := fun t => min (h t - δ)
    (max (h t * Real.exp (-(logDerivFwd V t w).re) - e) (δ / 2 - h t)) with hg
  have hgc : ContinuousAt g t0 := by
    have hnonneg : ∀ t : ℝ≥0, 0 ≤ h t := by
      intro t
      simp only [hh]
      by_cases hex : ∃ u, IsForwardSol V w t u
      · obtain ⟨u, hu⟩ := hex
        rw [fwdMap_eq hV hw hu ⟨(NNReal.coe_nonneg t), le_rfl⟩]
        exact ((im_isForwardSol_le hV hw hu).2 t ⟨(NNReal.coe_nonneg t), le_rfl⟩).le
      · rw [fwdMap, dif_neg hex]
        simp
    rcases (hnonneg t0).eq_or_lt with h0 | h0
    · have hsmall : ∀ᶠ t in 𝓝 t0, h t < δ / 4 :=
        hhw.eventually_lt_const (show h t0 < δ / 4 by rw [← h0]; linarith)
      have e1 : g =ᶠ[𝓝 t0] fun t => h t - δ := by
        filter_upwards [hsmall] with t ht
        refine min_eq_left (le_trans ?_ (le_max_right _ _))
        linarith [hnonneg t]
      exact (hhw.sub continuousAt_const).congr e1.symm
    · have halive : w ∈ H \ fwdHull V t0 := mem_of_im_pos (NNReal.coe_nonneg t0) hw hV h0
      obtain ⟨t', htt', halive'⟩ := exists_later hV (NNReal.coe_nonneg t0) halive
      have ht'0 : (0 : ℝ) ≤ t' := (NNReal.coe_nonneg t0).trans htt'.le
      have hLr : ContinuousAt (fun t : ℝ≥0 => (logDerivFwd V t w).re) t0 := by
        obtain ⟨hc, hpos, -⟩ := flow_data hV ht'0 halive'
        set F : ℝ → ℝ := fun r => -(2 / fwdMap V r w ^ 2).re with hF
        have hFc : ContinuousOn F (Icc 0 t') := by
          refine (Complex.continuous_re.comp_continuousOn
            (continuousOn_const.div (hc.pow 2) fun r hr => pow_ne_zero _ fun hz => ?_)).neg
          have := hpos r hr
          change fwdMap V r w = 0 at hz
          rw [hz] at this
          simp at this
        have hFi : IntervalIntegrable F volume 0 t' := by
          refine ContinuousOn.intervalIntegrable ?_
          rwa [uIcc_of_le ht'0]
        have hprim : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, F r) (uIcc 0 t') :=
          intervalIntegral.continuousOn_primitive_interval' hFi left_mem_uIcc
        rw [uIcc_of_le ht'0] at hprim
        have hev : ∀ᶠ t : ℝ≥0 in 𝓝 t0, (t : ℝ) < t' :=
          NNReal.continuous_coe.continuousAt.eventually_lt_const htt'
        have e1 : (fun t : ℝ≥0 => (logDerivFwd V t w).re)
            =ᶠ[𝓝 t0] fun t : ℝ≥0 => ∫ r in (0 : ℝ)..t, F r := by
          filter_upwards [hev] with t ht
          have hal : w ∈ H \ fwdHull V t := by
            refine ⟨hw, fun hK => halive'.2 ⟨hw, hK.2.trans (ENNReal.ofReal_le_ofReal ht.le)⟩⟩
          exact re_logDerivFwd hV (NNReal.coe_nonneg t) hal
        refine ContinuousAt.congr ?_ e1.symm
        have hmaps : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝 t0) (𝓝[Icc 0 t'] (t0 : ℝ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousAt, ?_⟩
          filter_upwards [hev] with t ht
          exact ⟨(NNReal.coe_nonneg t), ht.le⟩
        exact (hprim (t0 : ℝ) ⟨(NNReal.coe_nonneg t0), htt'.le⟩).tendsto.comp hmaps
      exact (hhw.sub continuousAt_const).min
        (((hhw.mul (Real.continuous_exp.continuousAt.comp hLr.neg)).sub
          continuousAt_const).max (continuousAt_const.sub hhw))
  have hmin : ContinuousAt (fun t : ℝ≥0 =>
      min (min ((fwdMap V t S.z).im - c) (g t)) (m - S.size t ω)) t0 :=
    ((hhz.sub continuousAt_const).min hgc).min (continuousAt_const.sub hsize)
  have e2 : (fun t => S.margin w c δ m e t ω)
      =ᶠ[𝓝 t0] fun t : ℝ≥0 =>
        min (min ((fwdMap V t S.z).im - c) (g t)) (m - S.size t ω) := by
    filter_upwards [hIic] with t ht
    have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
    have h1 := stop_flow (S := S) ω (NNReal.coe_nonneg t) htT S.z
    have h2 := stop_flow (S := S) ω (NNReal.coe_nonneg t) htT w
    simp only [Sys.margin, hg, hh]
    rw [h1.1, h2.1, h2.2]
  exact (hmin.congr e2.symm).continuousWithinAt

/-- The flow at time `q`, on the event that the lifetime is larger than `q`. -/
theorem meas_data (hS : S.Good 𝓕 P) (q : ℝ≥0) (w : ℂ) :
    let α := {ω // (q : ℝ≥0∞) < S.ζ ω}
    let m : MeasurableSpace α := (𝓕 q).comap Subtype.val
    Measurable[m] (fun a => fwdMap (S.path a.1) q w) ∧
      Measurable[m] (fun a => (logDerivFwd (S.path a.1) q w).re) ∧
      Measurable[m] (fun a => S.W q a.1) ∧ Measurable[m] (fun a => S.B q a.1) ∧
      (∀ i, Measurable[m] fun a => S.VL i q a.1) ∧ ∀ i, Measurable[m] fun a => S.VR i q a.1 := by
  intro α m
  have hV := flow_meas (α := α) (fun a => S.stop a.1 q)
    (fun a => stop_cont (hS.at_ a.1 q a.2))
    (fun s => meas_sub hS.adW (min_le_right _ _))
    (fun a => stop_zero (hS.at_ a.1 q a.2)) (t := (q : ℝ)) (NNReal.coe_nonneg q) w
  refine ⟨?_, ?_, meas_sub hS.adW le_rfl, ?_, fun i => meas_sub (hS.adL i) le_rfl,
    fun i => meas_sub (hS.adR i) le_rfl⟩
  · have e : (fun a : α => fwdMap (S.path a.1) q w) = fun a => fwdMap (S.stop a.1 q) q w :=
      funext fun a => (stop_flow (S := S) a.1 (NNReal.coe_nonneg q) le_rfl w).1
    rw [e]
    exact hV.1
  · have e : (fun a : α => (logDerivFwd (S.path a.1) q w).re)
        = fun a => (logDerivFwd (S.stop a.1 q) q w).re :=
      funext fun a => congrArg Complex.re
        (stop_flow (S := S) a.1 (NNReal.coe_nonneg q) le_rfl w).2
    rw [e]
    exact hV.2
  · exact (hS.bm.2.1 q).comp (comap_measurable Subtype.val)

theorem adapted_margin (hS : S.Good 𝓕 P) (w : ℂ) (c δ m e : ℝ) :
    AdaptedBefore 𝓕 S.ζ (S.margin w c δ m e) := by
  intro q A hA
  let α := {ω // (q : ℝ≥0∞) < S.ζ ω}
  let mα : MeasurableSpace α := (𝓕 q).comap Subtype.val
  have hz := (meas_data hS q S.z).1
  obtain ⟨h1, h2, hW, hB, hL, hR⟩ := meas_data hS q w
  have hm : Measurable[mα] (fun a : α => S.margin w c δ m e q a.1) := by
    have hzi : Measurable[mα] fun a : α => (fwdMap (S.path a.1) q S.z).im :=
      Complex.measurable_im.comp hz
    have hwi : Measurable[mα] fun a : α => (fwdMap (S.path a.1) q w).im :=
      Complex.measurable_im.comp h1
    have hsize : Measurable[mα] fun a : α => S.size q a.1 := by
      unfold Sys.size
      exact (((hW.norm).add hB.norm).add
        (Finset.measurable_sum _ fun i _ => (hL i).norm)).add
        (Finset.measurable_sum _ fun i _ => (hR i).norm)
    unfold Sys.margin
    exact ((hzi.sub measurable_const).min ((hwi.sub measurable_const).min
      (((hwi.mul (Real.measurable_exp.comp h2.neg)).sub measurable_const).max
        (measurable_const.sub hwi)))).min (measurable_const.sub hsize)
  obtain ⟨C, hC, hCe⟩ := hm hA
  have hζ : MeasurableSet[𝓕 q] {ω | (q : ℝ≥0∞) < S.ζ ω} := by
    simpa using hS.adW q univ MeasurableSet.univ
  have e1 : {ω | (q : ℝ≥0∞) < S.ζ ω ∧ S.margin w c δ m e q ω ∈ A}
      = {ω | (q : ℝ≥0∞) < S.ζ ω} ∩ C := by
    ext ω
    refine and_congr_right fun hω => ?_
    have := Set.ext_iff.1 hCe ⟨ω, hω⟩
    exact this.symm
  rw [e1]
  exact hζ.inter hC

/-- The state before the lifetime, extended by the initial state, is adapted. -/
theorem meas_val (hS : S.Good 𝓕 P) (w : ℂ) (q : ℝ≥0) [DecidablePred fun ω => (q : ℝ≥0∞) < S.ζ ω] :
    Measurable[𝓕 q] (fun ω => if (q : ℝ≥0∞) < S.ζ ω then S.val w q ω else S.init w) := by
  obtain ⟨h1, h2, hW, hB, hL, hR⟩ := meas_data hS q w
  have hζ : MeasurableSet[𝓕 q] {ω | (q : ℝ≥0∞) < S.ζ ω} := by
    simpa using hS.adW q univ MeasurableSet.univ
  letI : MeasurableSpace Ω := 𝓕 q
  haveI : DecidablePred (· ∈ {ω | (q : ℝ≥0∞) < S.ζ ω}) :=
    ‹DecidablePred fun ω => (q : ℝ≥0∞) < S.ζ ω›
  suffices h : Measurable fun a : {ω | (q : ℝ≥0∞) < S.ζ ω} => S.val w q a.1 by
    have := Measurable.dite (s := {ω | (q : ℝ≥0∞) < S.ζ ω})
      (f := fun a => S.val w q a.1) (g := fun _ => S.init w) h measurable_const hζ
    simpa only [mem_ofPred_eq, dite_eq_ite] using this
  unfold Sys.val
  exact (h1.add (Complex.measurable_ofReal.comp hW)).prodMk
    (h2.prodMk ((measurable_pi_iff.2 hL).prodMk
      ((measurable_pi_iff.2 hR).prodMk (hW.sub (hB.const_mul _)))))

/-- **The state is the integral of its velocity**, with the bounds which the margin gives. -/
theorem state_eq (hS : S.Good 𝓕 P) {w : ℂ} (hw : 0 < w.im) {t : ℝ≥0} {ω : Ω}
    (ht : (t : ℝ≥0∞) < S.ζ ω) (halive : w ∈ H \ fwdHull (S.stop ω t) t) :
    IntervalIntegrable (S.vel w · ω) volume 0 t ∧
      S.val w t ω = S.init w + ∫ r in (0 : ℝ)..t, S.vel w r ω := by
  have hA := hS.at_ ω t ht
  set V := S.stop ω t with hVdef
  have hV : Continuous V := stop_cont hA
  have ht0 : (0 : ℝ) ≤ t := (NNReal.coe_nonneg t)
  obtain ⟨hc, hpos, heq⟩ := flow_data hV ht0 halive
  have hfl : ∀ r ∈ Icc (0 : ℝ) t, fwdMap (S.path ω) r w = fwdMap V r w := fun r hr =>
    (stop_flow (S := S) ω hr.1 hr.2 w).1
  have hne : ∀ r ∈ Icc (0 : ℝ) t, fwdMap V r w ≠ 0 := fun r hr h0 => by
    have := hpos r hr
    rw [h0] at this
    simp at this
  have hIoc : ∀ r ∈ uIoc (0 : ℝ) t, r ∈ Icc (0 : ℝ) t := by
    intro r hr
    rw [uIoc_of_le ht0] at hr
    exact Ioc_subset_Icc_self hr
  -- the flow of `w`
  have i1 : IntervalIntegrable (fun r => 2 / fwdMap (S.path ω) r w) volume 0 t := by
    have : IntervalIntegrable (fun r => 2 / fwdMap V r w) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht0]
      exact continuousOn_const.div hc hne
    exact this.congr fun r hr => by simp only [hfl r (hIoc r hr)]
  have i2 : IntervalIntegrable (fun r => -(2 / fwdMap (S.path ω) r w ^ 2).re) volume 0 t := by
    have : IntervalIntegrable (fun r => -(2 / fwdMap V r w ^ 2).re) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht0]
      exact (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.div (hc.pow 2) fun r hr => pow_ne_zero _ (hne r hr))).neg
    exact this.congr fun r hr => by simp only [hfl r (hIoc r hr)]
  have hsL : ∀ i, IntervalIntegrable
        (fun r : ℝ => 2 / (S.VL i r.toNNReal ω - S.W r.toNNReal ω)) volume 0 t ∧
      IntervalIntegrable
        (fun r : ℝ => S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω)) volume 0 t := by
    intro i
    have h := force_bound ht0 (V := fun r : ℝ => S.VL i r.toNNReal ω)
      (U := fun r : ℝ => S.W r.toNNReal ω) (ρ := S.ρL i) (Or.inl fun r hr => by
        have hr' : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
        exact (hS.at_ ω _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr') ht)).le i)
      (hA.eqL i).1 (hA.eqL i).2
    exact ⟨h.1, h.2.1⟩
  have hsR : ∀ i, IntervalIntegrable
        (fun r : ℝ => 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω)) volume 0 t ∧
      IntervalIntegrable
        (fun r : ℝ => S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω)) volume 0 t := by
    intro i
    have h := force_bound ht0 (V := fun r : ℝ => S.VR i r.toNNReal ω)
      (U := fun r : ℝ => S.W r.toNNReal ω) (ρ := S.ρR i) (Or.inr fun r hr => by
        have hr' : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
        exact (hS.at_ ω _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr') ht)).ge i)
      (hA.eqR i).1 (hA.eqR i).2
    exact ⟨h.1, h.2.1⟩
  have sL : IntervalIntegrable
      (fun r : ℝ => ∑ i, S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω)) volume 0 t := by
    have := IntervalIntegrable.sum (Finset.univ) fun i _ => (hsL i).2
    simpa only [Finset.sum_fn] using this
  have sR : IntervalIntegrable
      (fun r : ℝ => ∑ i, S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω)) volume 0 t := by
    have := IntervalIntegrable.sum (Finset.univ) fun i _ => (hsR i).2
    simpa only [Finset.sum_fn] using this
  have i3 : IntervalIntegrable
      (fun r : ℝ => fun i => 2 / (S.VL i r.toNNReal ω - S.W r.toNNReal ω)) volume 0 t :=
    ⟨Integrable.of_eval fun i => (hsL i).1.1, Integrable.of_eval fun i => (hsL i).1.2⟩
  have i4 : IntervalIntegrable
      (fun r : ℝ => fun i => 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω)) volume 0 t :=
    ⟨Integrable.of_eval fun i => (hsR i).1.1, Integrable.of_eval fun i => (hsR i).1.2⟩
  have i5 := (sL.add sR).add hA.drift
  have i45 : IntervalIntegrable (fun r : ℝ =>
      (fun i => 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω),
        (∑ i, S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω))
          + (∑ i, S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω))
          + IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β (S.path ω) r S.z)) volume 0 t :=
    ⟨i4.1.prodMk i5.1, i4.2.prodMk i5.2⟩
  have i345 := (⟨i3.1.prodMk i45.1, i3.2.prodMk i45.2⟩ :
    IntervalIntegrable (fun r : ℝ => (_, _)) volume 0 t)
  have i2345 := (⟨i2.1.prodMk i345.1, i2.2.prodMk i345.2⟩ :
    IntervalIntegrable (fun r : ℝ => (_, _)) volume 0 t)
  have iv : IntervalIntegrable (S.vel w · ω) volume 0 t :=
    ⟨i1.1.prodMk i2345.1, i1.2.prodMk i2345.2⟩
  refine ⟨iv, ?_⟩
  have pr : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (L : St S.nL S.nR →L[ℝ] F),
      L (∫ r in (0 : ℝ)..t, S.vel w r ω) = ∫ r in (0 : ℝ)..t, L (S.vel w r ω) :=
    fun L => (L.intervalIntegral_comp_comm iv).symm
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · have h := pr (ContinuousLinearMap.fst ℝ ℂ _)
    simp only [ContinuousLinearMap.coe_fst'] at h
    simp only [Prod.fst_add, h]
    have e1 : ∫ r in (0 : ℝ)..t, (S.vel w r ω).1 = ∫ r in (0 : ℝ)..t, 2 / fwdMap V r w := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht0] at hr
      simp only [Sys.vel, hfl r hr]
    rw [e1]
    have h2 := heq t ⟨ht0, le_rfl⟩
    have e2 : V t = S.W t ω := by
      rw [hVdef, stop_eq ω le_rfl]
      simp [Sys.path]
    rw [e2] at h2
    show fwdMap (S.path ω) t w + (S.W t ω : ℂ) = _
    rw [hfl t ⟨ht0, le_rfl⟩, h2]
    rfl
  · have h := pr ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℂ _))
    simp only [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply] at h
    simp only [Prod.snd_add, Prod.fst_add, h]
    have e1 : ∫ r in (0 : ℝ)..t, (S.vel w r ω).2.1
        = ∫ r in (0 : ℝ)..t, -(2 / fwdMap V r w ^ 2).re := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht0] at hr
      simp only [Sys.vel, hfl r hr]
    rw [e1, ← re_logDerivFwd hV ht0 halive]
    show (logDerivFwd (S.path ω) t w).re = 0 + _
    rw [(stop_flow (S := S) ω ht0 le_rfl w).2, zero_add]
  · funext i
    have h := pr ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℂ _))))
    simp only [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, ContinuousLinearMap.proj_apply] at h
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, h]
    exact (hA.eqL i).2
  · funext i
    have h := pr ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℂ _)))))
    simp only [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, ContinuousLinearMap.proj_apply] at h
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, h]
    exact (hA.eqR i).2
  · have h := pr ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℂ _))))
    simp only [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_snd',
      Function.comp_apply] at h
    simp only [Prod.snd_add, h]
    show S.W t ω - Real.sqrt S.κ * S.B t ω = 0 + ∫ r in (0 : ℝ)..t, (S.vel w r ω).2.2.2.2
    have e1 : ∫ r in (0 : ℝ)..t, (S.vel w r ω).2.2.2.2
        = (∑ i, ∫ r in (0 : ℝ)..t, S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω))
          + (∑ i, ∫ r in (0 : ℝ)..t, S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω))
          + ∫ r in (0 : ℝ)..t,
              IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β (S.path ω) r S.z := by
      simp only [Sys.vel]
      rw [intervalIntegral.integral_add (sL.add sR) hA.drift, intervalIntegral.integral_add sL sR,
        intervalIntegral.integral_finset_sum (fun i _ => (hsL i).2),
        intervalIntegral.integral_finset_sum (fun i _ => (hsR i).2)]
    rw [e1, hA.eq]
    ring

/-- The flow at time zero. -/
theorem alive_zero {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {w : ℂ} (hw : 0 < w.im) :
    w ∈ H \ fwdHull V 0 := by
  have hu : IsForwardSol V w 0 (fun _ => w) := by
    refine ⟨continuousOn_const, fun r hr => ?_⟩
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    subst hr0
    refine ⟨fun h => ?_, by simp [hV0]⟩
    change w = 0 at h
    rw [h] at hw
    simp at hw
  exact ⟨hw, fun hK => absurd hK.2 (not_le.2
    (Thm11Asm.ofReal_lt_swallowTime_of_sol hV hw le_rfl ⟨_, hu⟩))⟩

set_option maxHeartbeats 1000000 in
/-- **The one point estimate.** The conformal radius at `w` gets below `e` with probability at
most a constant times `(e / Im w) ^ d`, while the singularity stays at height `2c` and the other
quantities stay bounded by `m`. -/
theorem one_point (hS : S.Good 𝓕 P) [𝓕.IsRightContinuous] {w : ℂ} {c δ m e : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hδw : δ ≤ w.im) (hm : 0 ≤ m) (he : 0 < e) (N : ℝ≥0) :
    P.real {ω | ∃ s : ℝ≥0, s ≤ N ∧ (s : ℝ≥0∞) < S.ζ ω ∧ (∀ r ≤ s, S.size r ω ≤ m) ∧
        2 * c ≤ (fwdMap (S.path ω) s S.z).im ∧ 2 * δ ≤ (fwdMap (S.path ω) s w).im ∧
        (fwdMap (S.path ω) s w).im * Real.exp (-(logDerivFwd (S.path ω) s w).re) < e}
      ≤ 2 * Real.exp (Real.pi / 2 * ((∑ i, |S.ρL i|) + ∑ i, |S.ρR i|))
          * Real.exp (S.Mc c * w.im / 2) * (e / w.im) ^ (min (4 - S.κ) (S.κ / 2) / 8) := by
  classical
  have hw : 0 < w.im := hδ.trans_le hδw
  have hP : IsProbabilityMeasure P := hS.bm.isProbabilityMeasure'
  set d := min (4 - S.κ) (S.κ / 2) / 8 with hd
  have hd0 : 0 < d :=
    div_pos (lt_min (by linarith [hS.κ4]) (by linarith [hS.κ0])) (by norm_num)
  set M := S.Mc c with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    unfold Sys.Mc
    positivity
  set X : ℝ≥0 → Ω → ℝ := S.margin w c δ (m + 1) e with hX
  have hXa : AdaptedBefore 𝓕 S.ζ X := adapted_margin hS w c δ (m + 1) e
  have hXc : ∀ ω, ContinuousOn (X · ω) {t | (t : ℝ≥0∞) < S.ζ ω} :=
    continuousOn_margin hS hw c hδ (m + 1) e
  -- the stopping time
  set σ0 : Ω → WithTop ℝ≥0 := fun ω =>
    min (min (Coupling.hitBelow (X · ω) (S.ζ ω) 0) (S.ζ ω : WithTop ℝ≥0)) (N : WithTop ℝ≥0)
    with hσ0def
  set σ : Ω → ℝ≥0 := fun ω => ENNReal.toNNReal (σ0 ω) with hσdef
  have hσc : ∀ ω, (σ ω : WithTop ℝ≥0) = σ0 ω := fun ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := N))
      (min_le_right _ _))
  have hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) := by
    have hζst : IsStoppingTime 𝓕 (fun ω => (S.ζ ω : WithTop ℝ≥0)) := by
      intro t
      have h : MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < S.ζ ω} := by
        simpa using hS.adW t univ MeasurableSet.univ
      have e1 : {ω | (S.ζ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
          = {ω | (t : ℝ≥0∞) < S.ζ ω}ᶜ := by
        ext ω
        exact (not_lt (α := ℝ≥0∞)).symm
      change MeasurableSet[𝓕 t] {ω | (S.ζ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
      rw [e1]
      exact h.compl
    have e1 : (fun ω => (σ ω : WithTop ℝ≥0)) = σ0 := funext hσc
    rw [e1]
    exact ((Restart.FlowStopIdentCMI.isStoppingTime_scalar_hitBelow hXa hXc 0).min hζst).min
      (isStoppingTime_const 𝓕 N)
  have hσN : ∀ ω, σ ω ≤ N := fun ω =>
    WithTop.coe_le_coe.1 ((hσc ω).le.trans (min_le_right _ _))
  have hσζ : ∀ ω, (σ ω : ℝ≥0∞) ≤ S.ζ ω := fun ω =>
    (hσc ω).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hbefore : ∀ ω (t : ℝ≥0), t < σ ω → (t : ℝ≥0∞) < S.ζ ω ∧
      c ≤ (fwdMap (S.path ω) t S.z).im ∧ δ ≤ (fwdMap (S.path ω) t w).im ∧
      S.size t ω ≤ m + 1 := by
    intro ω t ht
    have htζ : (t : ℝ≥0∞) < S.ζ ω := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ht) (hσζ ω)
    have h0 : 0 ≤ X t ω := by
      by_contra hn
      have h1 : Coupling.hitBelow (X · ω) (S.ζ ω) 0 ≤ (t : WithTop ℝ≥0) :=
        Coupling.hitBelow_le htζ (not_le.1 hn)
      have h2 : (σ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
        (hσc ω).le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans h1))
      exact absurd (WithTop.coe_le_coe.1 h2) (not_le.2 ht)
    simp only [hX, Sys.margin, le_min_iff] at h0
    exact ⟨htζ, by linarith [h0.1.1], by linarith [h0.1.2.1], by linarith [h0.2]⟩
  have halive : ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < S.ζ ω → 0 < (fwdMap (S.path ω) t w).im →
      w ∈ H \ fwdHull (S.stop ω t) t := by
    intro ω t ht h
    refine mem_of_im_pos (NNReal.coe_nonneg t) hw (stop_cont (hS.at_ ω t ht)) ?_
    rwa [← (stop_flow (S := S) ω (NNReal.coe_nonneg t) le_rfl w).1]
  have h0ζ : ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < S.ζ ω → ((0 : ℝ≥0) : ℝ≥0∞) < S.ζ ω := fun ω t ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 zero_le) ht
  -- the state
  set lam : ℝ → Ω → St S.nL S.nR := fun r ω =>
    if r.toNNReal < σ ω then S.vel w r ω else 0 with hlamdef
  set Λ : ℝ≥0 → Ω → St S.nL S.nR := fun t ω => S.init w + ∫ r in (0 : ℝ)..t, lam r ω with hΛdef
  have hΛ0 : ∀ ω, Λ 0 ω = S.init w := fun ω => by simp [hΛdef]
  have hae : ∀ ω (t : ℝ), 0 ≤ t → t ≤ σ ω → ∀ᵐ r : ℝ ∂volume, r ∈ uIoc 0 t →
      lam r ω = S.vel w r ω := by
    intro ω t ht0 ht
    filter_upwards [Measure.ae_ne volume t] with r hr hmem
    rw [uIoc_of_le ht0] at hmem
    have h1 : r.toNNReal < σ ω :=
      (Real.toNNReal_lt_iff_lt_coe hmem.1.le).2 ((lt_of_le_of_ne hmem.2 hr).trans_le ht)
    simp only [hlamdef, h1, if_true]
  have hid : ∀ ω (t : ℝ≥0), t ≤ σ ω → (t : ℝ≥0∞) < S.ζ ω → w ∈ H \ fwdHull (S.stop ω t) t →
      Λ t ω = S.val w t ω := by
    intro ω t ht htζ hal
    rw [(state_eq hS hw htζ hal).2]
    simp only [hΛdef]
    rw [intervalIntegral.integral_congr_ae (hae ω t (NNReal.coe_nonneg t) (NNReal.coe_le_coe.2 ht))]
  have hidlt : ∀ ω (t : ℝ≥0), t < σ ω → Λ t ω = S.val w t ω := by
    intro ω t ht
    obtain ⟨h1, -, h3, -⟩ := hbefore ω t ht
    exact hid ω t ht.le h1 (halive ω t h1 (hδ.trans_le h3))
  -- the bound on the velocity
  set Cg : ℝ := N * (2 / δ + 2 / δ ^ 2 + M)
    + (∑ i, (1 + |S.ρL i| / 2) * (m + 1 + |S.xL i|))
    + ∑ i, (1 + |S.ρR i| / 2) * (m + 1 + |S.xR i|) with hCg
  have hCg0 : 0 ≤ Cg := by
    have h1 : 0 ≤ ∑ i, (1 + |S.ρL i| / 2) * (m + 1 + |S.xL i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ ∑ i, (1 + |S.ρR i| / 2) * (m + 1 + |S.xR i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h3 : 0 ≤ (N : ℝ) * (2 / δ + 2 / δ ^ 2 + M) := by positivity
    rw [hCg]
    linarith
  have hsmall : ∀ ω (t : ℝ), 0 ≤ t → t < σ ω →
      IntervalIntegrable (lam · ω) volume 0 t ∧ ∫ r in (0 : ℝ)..t, ‖lam r ω‖ ≤ Cg := by
    intro ω t ht0 ht
    have hq : t.toNNReal < σ ω := (Real.toNNReal_lt_iff_lt_coe ht0).2 ht
    have hqe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
    obtain ⟨h1, -, h3, h4⟩ := hbefore ω _ hq
    have hal := halive ω _ h1 (hδ.trans_le h3)
    have hA := hS.at_ ω _ h1
    have hst := state_eq hS hw h1 hal
    have hcongr := hae ω t ht0 ht.le
    have hint : IntervalIntegrable (lam · ω) volume 0 t := by
      have h := hst.1
      rw [hqe] at h
      refine h.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hcongr] with r hr hmem using (hr hmem).symm
    refine ⟨hint, ?_⟩
    -- the flow of `w` stays at height `δ`
    have hheight : ∀ r ∈ Icc (0 : ℝ) t, δ ≤ (fwdMap (S.path ω) r w).im := by
      intro r hr
      have hV : Continuous (S.stop ω t.toNNReal) := stop_cont hA
      have h5 := (im_fwdMap_le_of_le hV hr.1 (hqe.symm ▸ hr.2) hal).1
      rw [← (stop_flow (S := S) ω (NNReal.coe_nonneg t.toNNReal) le_rfl w).1,
        ← (stop_flow (S := S) ω hr.1 (hqe.symm ▸ hr.2) w).1] at h5
      exact h3.trans h5
    have hfL : ∀ i, IntervalIntegrable
          (fun r : ℝ => 2 / (S.VL i r.toNNReal ω - S.W r.toNNReal ω)) volume 0 t ∧
        IntervalIntegrable
          (fun r : ℝ => S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω)) volume 0 t ∧
        ∫ r in (0 : ℝ)..t, |2 / (S.VL i r.toNNReal ω - S.W r.toNNReal ω)|
          ≤ m + 1 + |S.xL i| ∧
        ∫ r in (0 : ℝ)..t, |S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω)|
          ≤ |S.ρL i| / 2 * (m + 1 + |S.xL i|) := by
      intro i
      have hy : |S.VL i t.toNNReal ω| ≤ m + 1 := by
        refine le_trans ?_ h4
        unfold Sys.size
        have a1 := Finset.single_le_sum (f := fun j => |S.VL j t.toNNReal ω|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        have a2 : 0 ≤ ∑ j, |S.VR j t.toNNReal ω| := Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith [abs_nonneg (S.W t.toNNReal ω), abs_nonneg (S.B t.toNNReal ω)]
      have e1 := hA.eqL i
      rw [hqe] at e1
      have h := force_bound ht0 (V := fun r : ℝ => S.VL i r.toNNReal ω)
        (U := fun r : ℝ => S.W r.toNNReal ω) (ρ := S.ρL i) (Or.inl fun r hr => by
          have hr' : r.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hr.2
          exact (hS.at_ ω _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr') h1)).le i)
        e1.1 e1.2
      refine ⟨h.1, h.2.1, h.2.2.1.trans (add_le_add hy le_rfl), h.2.2.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) (by positivity)
    have hfR : ∀ i, IntervalIntegrable
          (fun r : ℝ => 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω)) volume 0 t ∧
        IntervalIntegrable
          (fun r : ℝ => S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω)) volume 0 t ∧
        ∫ r in (0 : ℝ)..t, |2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω)|
          ≤ m + 1 + |S.xR i| ∧
        ∫ r in (0 : ℝ)..t, |S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω)|
          ≤ |S.ρR i| / 2 * (m + 1 + |S.xR i|) := by
      intro i
      have hy : |S.VR i t.toNNReal ω| ≤ m + 1 := by
        refine le_trans ?_ h4
        unfold Sys.size
        have a1 := Finset.single_le_sum (f := fun j => |S.VR j t.toNNReal ω|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        have a2 : 0 ≤ ∑ j, |S.VL j t.toNNReal ω| := Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith [abs_nonneg (S.W t.toNNReal ω), abs_nonneg (S.B t.toNNReal ω)]
      have e1 := hA.eqR i
      rw [hqe] at e1
      have h := force_bound ht0 (V := fun r : ℝ => S.VR i r.toNNReal ω)
        (U := fun r : ℝ => S.W r.toNNReal ω) (ρ := S.ρR i) (Or.inr fun r hr => by
          have hr' : r.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hr.2
          exact (hS.at_ ω _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr') h1)).ge i)
        e1.1 e1.2
      refine ⟨h.1, h.2.1, h.2.2.1.trans (add_le_add hy le_rfl), h.2.2.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) (by positivity)
    set gL : ℝ → ℝ := fun r => ∑ i, (|2 / (S.VL i r.toNNReal ω - S.W r.toNNReal ω)|
      + |S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω)|) with hgL
    set gR : ℝ → ℝ := fun r => ∑ i, (|2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω)|
      + |S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω)|) with hgR
    have hgLi : IntervalIntegrable gL volume 0 t := by
      have h := IntervalIntegrable.sum (Finset.univ) fun i _ =>
        ((hfL i).1.abs.add (hfL i).2.1.abs)
      simpa only [hgL, Finset.sum_fn] using h
    have hgRi : IntervalIntegrable gR volume 0 t := by
      have h := IntervalIntegrable.sum (Finset.univ) fun i _ =>
        ((hfR i).1.abs.add (hfR i).2.1.abs)
      simpa only [hgR, Finset.sum_fn] using h
    have hgLb : ∫ r in (0 : ℝ)..t, gL r ≤ ∑ i, (1 + |S.ρL i| / 2) * (m + 1 + |S.xL i|) := by
      simp only [hgL]
      rw [intervalIntegral.integral_finset_sum
        (fun i _ => (hfL i).1.abs.add (hfL i).2.1.abs)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [intervalIntegral.integral_add (hfL i).1.abs (hfL i).2.1.abs, add_mul, one_mul]
      exact add_le_add (hfL i).2.2.1 (hfL i).2.2.2
    have hgRb : ∫ r in (0 : ℝ)..t, gR r ≤ ∑ i, (1 + |S.ρR i| / 2) * (m + 1 + |S.xR i|) := by
      simp only [hgR]
      rw [intervalIntegral.integral_finset_sum
        (fun i _ => (hfR i).1.abs.add (hfR i).2.1.abs)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [intervalIntegral.integral_add (hfR i).1.abs (hfR i).2.1.abs, add_mul, one_mul]
      exact add_le_add (hfR i).2.2.1 (hfR i).2.2.2
    set K0 : ℝ := 2 / δ + 2 / δ ^ 2 + M with hK0
    have hpt : ∀ r ∈ Icc (0 : ℝ) t, ‖S.vel w r ω‖ ≤ K0 + gL r + gR r := by
      intro r hr
      set f := fwdMap (S.path ω) r w with hf
      have hfn : δ ≤ ‖f‖ :=
        (hheight r hr).trans ((le_abs_self _).trans (Complex.abs_im_le_norm f))
      have hgL0 : 0 ≤ gL r := Finset.sum_nonneg fun i _ => by positivity
      have hgR0 : 0 ≤ gR r := Finset.sum_nonneg fun i _ => by positivity
      have hδ1 : 0 ≤ 2 / δ := by positivity
      have hδ2 : 0 ≤ 2 / δ ^ 2 := by positivity
      have hz : c ≤ (fwdMap (S.path ω) r S.z).im := by
        have hV : Continuous (S.stop ω t.toNNReal) := stop_cont hA
        have hrt : r ≤ (t.toNNReal : ℝ) := hqe.symm ▸ hr.2
        have h5 := (im_fwdMap_le_of_le hV hr.1 hrt (alive_z hA hS.z0)).1
        rw [← (stop_flow (S := S) ω (NNReal.coe_nonneg t.toNNReal) le_rfl S.z).1,
          ← (stop_flow (S := S) ω hr.1 hrt S.z).1] at h5
        exact (hbefore ω _ hq).2.1.trans h5
      have hdr := abs_drift_le (S := S) hc (S.path ω) r S.z hz
      rw [← hM] at hdr
      have a1 : ‖(S.vel w r ω).1‖ ≤ 2 / δ := by
        show ‖2 / f‖ ≤ 2 / δ
        rw [norm_div, RCLike.norm_ofNat]
        exact div_le_div_of_nonneg_left zero_le_two hδ hfn
      have a2 : ‖(S.vel w r ω).2.1‖ ≤ 2 / δ ^ 2 := by
        show ‖-(2 / f ^ 2).re‖ ≤ 2 / δ ^ 2
        rw [norm_neg, Real.norm_eq_abs]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_div, RCLike.norm_ofNat, norm_pow]
        exact div_le_div_of_nonneg_left zero_le_two (by positivity)
          (pow_le_pow_left₀ hδ.le hfn 2)
      have a3 : ‖(S.vel w r ω).2.2.1‖ ≤ gL r := by
        refine (pi_norm_le_iff_of_nonneg hgL0).2 fun i => ?_
        refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
          |2 / (S.VL j r.toNNReal ω - S.W r.toNNReal ω)|
            + |S.ρL j / (S.W r.toNNReal ω - S.VL j r.toNNReal ω)|)
          (fun j _ => by positivity) (Finset.mem_univ i))
        exact le_add_of_nonneg_right (abs_nonneg _)
      have a4 : ‖(S.vel w r ω).2.2.2.1‖ ≤ gR r := by
        refine (pi_norm_le_iff_of_nonneg hgR0).2 fun i => ?_
        refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
          |2 / (S.VR j r.toNNReal ω - S.W r.toNNReal ω)|
            + |S.ρR j / (S.W r.toNNReal ω - S.VR j r.toNNReal ω)|)
          (fun j _ => by positivity) (Finset.mem_univ i))
        exact le_add_of_nonneg_right (abs_nonneg _)
      have a5 : ‖(S.vel w r ω).2.2.2.2‖ ≤ gL r + gR r + M := by
        show |(∑ i, S.ρL i / (S.W r.toNNReal ω - S.VL i r.toNNReal ω))
          + (∑ i, S.ρR i / (S.W r.toNNReal ω - S.VR i r.toNNReal ω))
          + IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β (S.path ω) r S.z| ≤ _
        refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) hdr)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact le_add_of_nonneg_left (abs_nonneg _)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact le_add_of_nonneg_left (abs_nonneg _)
      refine norm_prod_le_iff.2 ⟨a1.trans (by linarith), norm_prod_le_iff.2 ⟨a2.trans (by linarith),
        norm_prod_le_iff.2 ⟨a3.trans (by linarith), norm_prod_le_iff.2 ⟨a4.trans (by linarith),
        a5.trans (by linarith)⟩⟩⟩⟩
    have hmono : ∫ r in (0 : ℝ)..t, ‖lam r ω‖ ≤ ∫ r in (0 : ℝ)..t, (K0 + gL r + gR r) := by
      have h1 : ∫ r in (0 : ℝ)..t, ‖lam r ω‖ = ∫ r in (0 : ℝ)..t, ‖S.vel w r ω‖ := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hcongr] with r hr hmem
        rw [hr hmem]
      rw [h1]
      have hv : IntervalIntegrable (fun r => S.vel w r ω) volume 0 t := by
        have h := hst.1
        rwa [hqe] at h
      exact intervalIntegral.integral_mono_on ht0 hv.norm
        ((intervalIntegrable_const.add hgLi).add hgRi) hpt
    refine hmono.trans ?_
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hgLi) hgRi,
      intervalIntegral.integral_add intervalIntegrable_const hgLi, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, hCg]
    have htN : t ≤ N := ht.le.trans (NNReal.coe_le_coe.2 (hσN ω))
    have hK00 : 0 ≤ K0 := by positivity
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right htN hK00) hgLb) hgRb
  have hbig : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω) ∧
      ∫ r in (0 : ℝ)..(σ ω), ‖lam r ω‖ ≤ Cg := fun ω =>
    integrable_of_bound (NNReal.coe_nonneg (σ ω)) hCg0 (hsmall ω)
  have hΛc : ∀ ω, ContinuousOn (Λ · ω) (Iic (σ ω)) := by
    intro ω
    have h : ContinuousOn (fun s => S.init w + ∫ r in (0 : ℝ)..s, lam r ω) (uIcc 0 (σ ω : ℝ)) :=
      continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval' (hbig ω).1 left_mem_uIcc)
    rw [uIcc_of_le (NNReal.coe_nonneg (σ ω))] at h
    exact h.comp NNReal.continuous_coe.continuousOn fun t ht => ⟨(NNReal.coe_nonneg t),
        NNReal.coe_le_coe.2 ht⟩
  -- the compact set
  set Kc : Set (St S.nL S.nR × ℝ) :=
    Metric.closedBall (S.init w, (0 : ℝ)) (max Cg (m + 1)) ∩ {p | δ ≤ p.1.1.im} with hKcdef
  have hKcc : IsClosed Kc := Metric.isClosed_closedBall.inter
    (isClosed_le continuous_const
      (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)))
  have hKc : IsCompact Kc := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const
      (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)))
  have hKU : Kc ⊆ dom S.nL S.nR := fun p hp => hδ.trans_le hp.2
  have hK0mem : (S.init w, (0 : ℝ)) ∈ Kc :=
    ⟨Metric.mem_closedBall_self (le_trans hCg0 (le_max_left _ _)), hδw⟩
  have hKlt : ∀ ω (t : ℝ≥0), t < σ ω → (Λ t ω, S.B t ω) ∈ Kc := by
    intro ω t ht
    obtain ⟨h1, -, h3, h4⟩ := hbefore ω t ht
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, Prod.dist_eq]
      refine max_le_max ?_ ?_
      · have e1 : Λ t ω - S.init w = ∫ r in (0 : ℝ)..t, lam r ω := add_sub_cancel_left _ _
        rw [dist_eq_norm, e1]
        have htσ : (t : ℝ) ≤ σ ω := NNReal.coe_le_coe.2 ht.le
        refine (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg t)).trans
            (le_trans ?_ (hbig ω).2)
        exact intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg t) htσ
          (Eventually.of_forall fun r => norm_nonneg _) (hbig ω).1.norm
      · rw [Real.dist_eq, sub_zero]
        refine le_trans ?_ h4
        unfold Sys.size
        have a1 : 0 ≤ ∑ j, |S.VL j t ω| := Finset.sum_nonneg fun j _ => abs_nonneg _
        have a2 : 0 ≤ ∑ j, |S.VR j t ω| := Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith [abs_nonneg (S.W t ω)]
    · show δ ≤ (Λ t ω).1.im
      rw [hidlt ω t ht]
      show δ ≤ (fwdMap (S.path ω) t w + (S.W t ω : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact h3
  have hK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, S.B t ω) ∈ Kc := by
    intro ω t ht
    by_cases h0 : σ ω = 0
    · have ht0 : t = 0 := le_antisymm (h0 ▸ ht) (zero_le)
      rw [ht0, hΛ0, hS.B0]
      exact hK0mem
    have hne : (Iio (σ ω)).Nonempty := ⟨0, pos_iff_ne_zero.2 h0⟩
    have hmaps : MapsTo (fun t => (Λ t ω, S.B t ω)) (Iio (σ ω)) Kc := fun t ht => hKlt ω t ht
    have hcont : ContinuousOn (fun t => (Λ t ω, S.B t ω)) (closure (Iio (σ ω))) := by
      rw [closure_Iio' hne]
      exact (hΛc ω).prodMk (hS.Bc ω).continuousOn
    have h := hmaps.closure_of_continuousOn hcont
    rw [hKcc.closure_eq, closure_Iio' hne] at h
    exact h ht
  -- adaptedness of the state
  have hΛm : ∀ t, Measurable[𝓕 t] fun ω => Λ (min t (σ ω)) ω := by
    intro t
    have hτm : Measurable[𝓕 t] fun ω => min t (σ ω) := by
      letI : MeasurableSpace Ω := 𝓕 t
      refine measurable_of_Iic fun s => ?_
      by_cases hs : t ≤ s
      · have e1 : (fun ω => min t (σ ω)) ⁻¹' Iic s = univ :=
          eq_univ_of_forall fun ω => (min_le_left t (σ ω)).trans hs
        rw [e1]
        exact MeasurableSet.univ
      · have e1 : (fun ω => min t (σ ω)) ⁻¹' Iic s
            = {ω | (σ ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
          ext ω
          simp only [mem_preimage, mem_Iic, mem_ofPred_eq, min_le_iff, hs, false_or,
            WithTop.coe_le_coe]
        rw [e1]
        exact 𝓕.mono (le_of_not_ge hs) _ (hσ s)
    set q : ℕ → Ω → ℝ≥0 := fun n ω =>
      ((⌈min t (σ ω) * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n with hq
    set v : ℝ≥0 → Ω → St S.nL S.nR := fun q ω =>
      if (q : ℝ≥0∞) < S.ζ ω then S.val w q ω else S.init w with hv
    have hv0 : ∀ ω, v 0 ω = S.init w := by
      intro ω
      simp only [hv]
      split_ifs with h
      · have hal := alive_zero (stop_cont (hS.at_ ω 0 h)) (stop_zero (hS.at_ ω 0 h)) hw
        have h1 := hid ω 0 (zero_le) h (by simpa using hal)
        rw [← h1, hΛ0]
      · rfl
    have hum : ∀ n, Measurable[𝓕 t] fun ω => v (min (q n ω) t) ω := by
      intro n
      have hmv : ∀ k : ℕ, Measurable[𝓕 (min ((k : ℝ≥0) / 2 ^ n) t)]
          fun ω => v (min ((k : ℝ≥0) / 2 ^ n) t) ω := fun k => meas_val hS w _
      letI : MeasurableSpace Ω := 𝓕 t
      have hk : Measurable fun ω => ⌈min t (σ ω) * 2 ^ n⌉₊ - 1 :=
        (measurable_from_top (f := fun k : ℕ => k - 1)).comp
          (Nat.measurable_ceil.comp (hτm.mul_const _))
      have hf : Measurable fun p : ℕ × Ω => v (min ((p.1 : ℝ≥0) / 2 ^ n) t) p.2 :=
        measurable_from_prod_countable_right fun k =>
          (hmv k).mono (𝓕.mono (min_le_right _ _)) le_rfl
      have e : (fun ω => v (min (q n ω) t) ω)
          = (fun p : ℕ × Ω => v (min ((p.1 : ℝ≥0) / 2 ^ n) t) p.2)
              ∘ fun ω => (⌈min t (σ ω) * 2 ^ n⌉₊ - 1, ω) :=
        funext fun ω => by simp only [hq, Function.comp_apply]
      rw [e]
      exact hf.comp (hk.prodMk measurable_id)
    have hlim : ∀ ω, Tendsto (fun n => v (min (q n ω) t) ω) atTop (𝓝 (Λ (min t (σ ω)) ω)) := by
      intro ω
      set τ := min t (σ ω) with hτ
      have hτt : τ ≤ t := min_le_left _ _
      have hτσ : τ ≤ σ ω := min_le_right _ _
      rcases eq_or_ne τ 0 with h0 | h0
      · have e1 : ∀ n, min (q n ω) t = 0 := by
          intro n
          have : q n ω = 0 := by
            simp only [hq, ← hτ, h0, zero_mul, Nat.ceil_zero, zero_tsub, Nat.cast_zero, zero_div]
          rw [this]
          exact min_eq_left (zero_le)
        simp only [e1, hv0, h0, hΛ0]
        exact tendsto_const_nhds
      have hτ0 : 0 < τ := pos_iff_ne_zero.2 h0
      have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
      have hceil : ∀ n : ℕ, 1 ≤ ⌈τ * 2 ^ n⌉₊ := fun n =>
        Nat.one_le_ceil_iff.2 (mul_pos hτ0 (h2 n))
      have hqe : ∀ n, (q n ω : ℝ) = ((⌈τ * 2 ^ n⌉₊ : ℝ) - 1) / 2 ^ n := by
        intro n
        simp only [hq, ← hτ, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
        rw [Nat.cast_sub (hceil n), Nat.cast_one]
      have hqlt : ∀ n, q n ω < τ := by
        intro n
        rw [← NNReal.coe_lt_coe, hqe, div_lt_iff₀ (by positivity)]
        have := Nat.ceil_lt_add_one (R := ℝ≥0) (zero_le (a := τ * 2 ^ n))
        have h3 : (⌈τ * 2 ^ n⌉₊ : ℝ) < (τ : ℝ) * 2 ^ n + 1 := by exact_mod_cast this
        linarith
      have hqge : ∀ n, (τ : ℝ) - (1 / 2) ^ n ≤ q n ω := by
        intro n
        have h3 : (τ : ℝ) * 2 ^ n ≤ (⌈τ * 2 ^ n⌉₊ : ℝ) := by
          exact_mod_cast Nat.le_ceil (τ * 2 ^ n)
        rw [hqe, le_div_iff₀ (by positivity), sub_mul, div_pow, one_pow,
          one_div_mul_cancel (by positivity)]
        linarith
      have hqt : Tendsto (fun n => q n ω) atTop (𝓝 τ) := by
        rw [← NNReal.tendsto_coe]
        have h3 : Tendsto (fun n : ℕ => (τ : ℝ) - (1 / 2) ^ n) atTop (𝓝 (τ : ℝ)) := by
          simpa using tendsto_const_nhds.sub
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds hqge
          fun n => NNReal.coe_le_coe.2 (hqlt n).le
      have e1 : ∀ n, v (min (q n ω) t) ω = Λ (q n ω) ω := by
        intro n
        have h3 : q n ω < σ ω := (hqlt n).trans_le hτσ
        have h4 := (hbefore ω _ h3).1
        rw [min_eq_left ((hqlt n).le.trans hτt), hidlt ω _ h3]
        simp only [hv, h4, if_true]
      simp only [e1]
      refine ((hΛc ω) τ hτσ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hqt, ?_⟩)
      exact Eventually.of_forall fun n => (hqlt n).le.trans hτσ
    letI : MeasurableSpace Ω := 𝓕 t
    exact measurable_of_tendsto_metrizable (f := fun n ω => v (min (q n ω) t) ω)
      (g := fun ω => Λ (min t (σ ω)) ω) hum (tendsto_pi_nhds.2 hlim)
  -- Itô
  set Φ := phi S.κ S.ρL S.ρR d M with hΦ
  have hΛi : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω := by
    intro ω t _
    rw [hΛ0]
  have hmart := Ito.martingale_itoLocalized (E := St S.nL S.nR) hS.bm hS.Bc isOpen_dom
    (contDiffOn_phi S.κ S.ρL S.ρR d M) hKc hKU hσ hΛm (fun ω => (hbig ω).1) hΛi
    (fun ω => (hbig ω).2) hK
  rw [← hΦ] at hmart
  set Mt : ℝ≥0 → Ω → ℝ := fun t ω => Φ (Λ (min t (σ ω)) ω, S.B (min t (σ ω)) ω) -
    ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0),
      itoGen Φ (Λ s.toNNReal ω, S.B s.toNNReal ω) (lam s ω) with hMt
  have hE : ∫ ω, Mt 0 ω ∂P = ∫ ω, Mt N ω ∂P := by
    have h := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ N) (s := univ) MeasurableSet.univ
    simpa only [setIntegral_univ] using h
  have hM00 : ∀ ω, Mt 0 ω = Φ (S.init w, 0) := by
    intro ω
    have e1 : min 0 (σ ω) = 0 := min_eq_left (zero_le)
    simp only [hMt, e1, hΛ0, hS.B0, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
  have hΦ0 : ∀ p ∈ dom S.nL S.nR, env S.ρL S.ρR d M p.1 ≤ Φ p := by
    intro p hp
    rw [hΦ]
    refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
    have hp' : 0 < p.1.1.im := hp
    have := div_nonneg hp'.le (Real.sqrt_nonneg (xof S.κ p ^ 2 + p.1.1.im ^ 2))
    linarith
  -- the generator
  have hgen : ∀ ω, ∫ s in (0 : ℝ)..(σ ω),
      itoGen Φ (Λ s.toNNReal ω, S.B s.toNNReal ω) (lam s ω) ≤ 0 := by
    intro ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg (σ ω))]
    refine integral_nonpos_of_ae ?_
    have hnull : volume {s : ℝ | s ∈ Ioo (0 : ℝ) (σ ω) ∧
        ∃ i, S.W s.toNNReal ω = S.VL i s.toNNReal ω} = 0 ∧
        volume {s : ℝ | s ∈ Ioo (0 : ℝ) (σ ω) ∧
          ∃ i, S.W s.toNNReal ω = S.VR i s.toNNReal ω} = 0 := by
      have key : ∀ U : ℝ → Prop, (∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω →
          volume {s : ℝ | s ∈ Icc (0 : ℝ) t ∧ U s} = 0) →
          volume {s : ℝ | s ∈ Ioo (0 : ℝ) (σ ω) ∧ U s} = 0 := by
        intro U hU
        have hsub : {s : ℝ | s ∈ Ioo (0 : ℝ) (σ ω) ∧ U s} ⊆
            ⋃ a : {a : ℚ // (a : ℝ) < σ ω ∧ (0 : ℝ) ≤ a},
              {s : ℝ | s ∈ Icc (0 : ℝ) ((a.1 : ℝ).toNNReal) ∧ U s} := by
          rintro s ⟨hs, hUs⟩
          obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hs.2
          have ha0 : (0 : ℝ) ≤ a := hs.1.le.trans ha1.le
          refine mem_iUnion.2 ⟨⟨a, ha2, ha0⟩, ⟨hs.1.le, ?_⟩, hUs⟩
          rw [Real.coe_toNNReal _ ha0]
          exact ha1.le
        refine measure_mono_null hsub (measure_iUnion_null fun a => hU _ ?_)
        exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2
          ((Real.toNNReal_lt_iff_lt_coe a.2.2).2 a.2.1)) (hσζ ω)
      constructor
      · refine key _ fun t ht => ?_
        have h := (hS.at_ ω t ht).nullL
        refine measure_mono_null (fun s hs => ?_) (measure_iUnion_null h)
        obtain ⟨hs1, i, hi⟩ := hs
        exact mem_iUnion.2 ⟨i, hs1, hi⟩
      · refine key _ fun t ht => ?_
        have h := (hS.at_ ω t ht).nullR
        refine measure_mono_null (fun s hs => ?_) (measure_iUnion_null h)
        obtain ⟨hs1, i, hi⟩ := hs
        exact mem_iUnion.2 ⟨i, hs1, hi⟩
    have n1 := measure_eq_zero_iff_ae_notMem.1 hnull.1
    have n2 := measure_eq_zero_iff_ae_notMem.1 hnull.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae n1,
      ae_restrict_of_ae n2, ae_restrict_of_ae (Measure.ae_ne volume (σ ω : ℝ))]
      with s hs hs1 hs2 hne
    have hsσ : s < σ ω := lt_of_le_of_ne hs.2 hne
    have hmem : s ∈ Ioo (0 : ℝ) (σ ω) := ⟨hs.1, hsσ⟩
    set q := s.toNNReal with hqdef
    have hqs : (q : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hq : q < σ ω := (Real.toNNReal_lt_iff_lt_coe hs.1.le).2 hsσ
    obtain ⟨h1, h2, h3, -⟩ := hbefore ω q hq
    have hA := hS.at_ ω q h1
    have hlame : lam s ω = S.vel w s ω := by simp only [hlamdef, ← hqdef, hq, if_true]
    rw [hidlt ω q hq, hlame]
    set f := fwdMap (S.path ω) s w with hf
    have hG : (S.val w q ω).1 = f + (S.W q ω : ℂ) := by
      simp only [Sys.val, hqs, ← hf]
    have hGZ : (S.val w q ω).1 - f = (S.W q ω : ℂ) := by rw [hG]; ring
    have hZ : f = (S.val w q ω, S.B q ω).1.1
        - ((Real.sqrt S.κ * (S.val w q ω, S.B q ω).2
          + (S.val w q ω, S.B q ω).1.2.2.2.2 : ℝ) : ℂ) := by
      have e1 : Real.sqrt S.κ * S.B q ω + (S.val w q ω).2.2.2.2 = S.W q ω := by
        show Real.sqrt S.κ * S.B q ω + (S.W q ω - Real.sqrt S.κ * S.B q ω) = S.W q ω
        ring
      rw [e1, hG]
      ring
    have hre : ((S.val w q ω, S.B q ω).1.1 - f).re = S.W q ω := by
      show ((S.val w q ω).1 - f).re = S.W q ω
      rw [hGZ, Complex.ofReal_re]
    have hneL : ∀ i, S.W q ω ≠ S.VL i q ω := fun i h => hs1 ⟨hmem, i, h⟩
    have hneR : ∀ i, S.W q ω ≠ S.VR i q ω := fun i h => hs2 ⟨hmem, i, h⟩
    refine gen_nonpos (M := M) (d := d) hS.κ0 hS.κ4 hd hM0 (p := (S.val w q ω, S.B q ω))
      ?_ hZ ?_ ?_ rfl rfl ?_ ?_ ?_
    · show 0 < (S.val w q ω).1.im
      rw [hG, Complex.add_im, Complex.ofReal_im, add_zero]
      have h4 : δ ≤ f.im := by rwa [hqs] at h3
      exact hδ.trans_le h4
    · intro i
      rw [hre]
      exact sub_neg.2 (lt_of_le_of_ne (hA.le i) (hneL i).symm)
    · intro i
      rw [hre]
      exact sub_pos.2 (lt_of_le_of_ne (hA.ge i) (hneR i))
    · intro i
      rw [hre]
      rfl
    · intro i
      rw [hre]
      rfl
    · rw [hre]
      have h4 : c ≤ (fwdMap (S.path ω) s S.z).im := by rwa [hqs] at h2
      have hdr := abs_drift_le (S := S) hc (S.path ω) s S.z h4
      rw [← hM] at hdr
      show |(∑ i, S.ρL i / (S.W q ω - S.VL i q ω)) + (∑ i, S.ρR i / (S.W q ω - S.VR i q ω))
          + IGBlueprint.PrintedIV.singularDrift S.κ S.α S.β (S.path ω) s S.z|
        ≤ (∑ i, |S.ρL i / (S.VL i q ω - S.W q ω)|)
          + (∑ i, |S.ρR i / (S.VR i q ω - S.W q ω)|) + M
      refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) hdr)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [abs_div, abs_div, abs_sub_comm (S.W q ω)]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [abs_div, abs_div, abs_sub_comm (S.W q ω)]
  have hΦpos : ∀ ω, 0 ≤ Φ (Λ (σ ω) ω, S.B (σ ω) ω) := fun ω =>
    (Real.exp_pos _).le.trans (hΦ0 _ (hKU (hK ω _ le_rfl)))
  have hMN : ∀ ω, Φ (Λ (σ ω) ω, S.B (σ ω) ω) ≤ Mt N ω := by
    intro ω
    have e1 : min N (σ ω) = σ ω := min_eq_right (hσN ω)
    simp only [hMt, e1]
    linarith [hgen ω]
  -- the event
  set Kl : ℝ := Real.exp (-d * Real.log e - Real.pi / 2 * ∑ i, |S.ρR i|) with hKl
  set A := {ω | ∃ s : ℝ≥0, s ≤ N ∧ (s : ℝ≥0∞) < S.ζ ω ∧ (∀ r ≤ s, S.size r ω ≤ m) ∧
      2 * c ≤ (fwdMap (S.path ω) s S.z).im ∧ 2 * δ ≤ (fwdMap (S.path ω) s w).im ∧
      (fwdMap (S.path ω) s w).im * Real.exp (-(logDerivFwd (S.path ω) s w).re) < e} with hAdef
  have hA : A ⊆ {ω | Kl ≤ Mt N ω} := by
    rintro ω ⟨s, hsN, hsζ, hsize, hzs, hws, hrad⟩
    refine le_trans ?_ (hMN ω)
    have hXs : X s ω < 0 := by
      have h1 : max ((fwdMap (S.path ω) s w).im
          * Real.exp (-(logDerivFwd (S.path ω) s w).re) - e)
          (δ / 2 - (fwdMap (S.path ω) s w).im) < 0 :=
        max_lt (by linarith) (by linarith)
      simp only [hX, Sys.margin]
      exact lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))) h1
    set T : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ≥0∞) < S.ζ ω ∧ X t ω < 0} with hT
    have hTne : T.Nonempty := ⟨s, hsζ, hXs⟩
    have hhit : Coupling.hitBelow (X · ω) (S.ζ ω) 0 = ((sInf T : ℝ≥0) : WithTop ℝ≥0) :=
      Coupling.hitBelow_of_nonempty hTne
    have hInf : sInf T ≤ s := csInf_le (OrderBot.bddBelow _) ⟨hsζ, hXs⟩
    have hInfζ : ((sInf T : ℝ≥0) : ℝ≥0∞) < S.ζ ω :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hInf) hsζ
    have hσe : σ ω = sInf T := by
      have h1 : σ0 ω = ((sInf T : ℝ≥0) : WithTop ℝ≥0) := by
        simp only [hσ0def, hhit]
        rw [min_eq_left (show ((sInf T : ℝ≥0) : WithTop ℝ≥0) ≤ (S.ζ ω : WithTop ℝ≥0) from
          hInfζ.le), min_eq_left (WithTop.coe_le_coe.2 (hInf.trans hsN))]
      simp only [hσdef, h1]
      rfl
    have hσs : σ ω ≤ s := hσe ▸ hInf
    have hσz : (σ ω : ℝ≥0∞) < S.ζ ω := hσe ▸ hInfζ
    have hXσ : X (σ ω) ω ≤ 0 := by
      have h1 : σ ω ∈ closure T := hσe ▸ csInf_mem_closure hTne (OrderBot.bddBelow _)
      obtain ⟨U, h0U, hUζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hσz
      have h0U' : σ ω < U := ENNReal.coe_lt_coe.1 h0U
      have h2 : ContinuousAt (X · ω) (σ ω) := by
        refine (hXc ω).continuousAt (mem_of_superset (Iio_mem_nhds h0U') fun t ht => ?_)
        exact lt_trans (ENNReal.coe_lt_coe.2 ht) hUζ
      have h3 := h2.continuousWithinAt.mem_closure_image (s := T) h1
      have h4 : (fun t => X t ω) '' T ⊆ Iic 0 := by
        rintro _ ⟨t, ht, rfl⟩
        exact ht.2.le
      exact closure_minimal h4 isClosed_Iic h3
    have hAs := hS.at_ ω s hsζ
    have hV : Continuous (S.stop ω s) := stop_cont hAs
    have hσs' : (σ ω : ℝ) ≤ s := NNReal.coe_le_coe.2 hσs
    have hals := halive ω s hsζ (lt_of_lt_of_le (by linarith) hws)
    have hzσ : 2 * c ≤ (fwdMap (S.path ω) (σ ω) S.z).im := by
      have h5 := (im_fwdMap_le_of_le hV (NNReal.coe_nonneg (σ ω)) hσs' (alive_z hAs hS.z0)).1
      rw [← (stop_flow (S := S) ω (NNReal.coe_nonneg s) le_rfl S.z).1,
        ← (stop_flow (S := S) ω (NNReal.coe_nonneg (σ ω)) hσs' S.z).1] at h5
      exact hzs.trans h5
    have hwσ : 2 * δ ≤ (fwdMap (S.path ω) (σ ω) w).im := by
      have h5 := (im_fwdMap_le_of_le hV (NNReal.coe_nonneg (σ ω)) hσs' hals).1
      rw [← (stop_flow (S := S) ω (NNReal.coe_nonneg s) le_rfl w).1,
        ← (stop_flow (S := S) ω (NNReal.coe_nonneg (σ ω)) hσs' w).1] at h5
      exact hws.trans h5
    have hradσ : (fwdMap (S.path ω) (σ ω) w).im
        * Real.exp (-(logDerivFwd (S.path ω) (σ ω) w).re) ≤ e := by
      by_contra hcon
      have hsz := hsize _ hσs
      have : 0 < X (σ ω) ω := by
        simp only [hX, Sys.margin]
        refine lt_min (lt_min (by linarith) (lt_min (by linarith) ?_)) (by linarith)
        exact lt_max_of_lt_left (by linarith [not_le.1 hcon])
      exact absurd hXσ (not_le.2 this)
    have hval : Λ (σ ω) ω = S.val w (σ ω) ω :=
      hid ω _ le_rfl hσz (halive ω _ hσz (lt_of_lt_of_le (by linarith) hwσ))
    have hdom : (S.val w (σ ω) ω, S.B (σ ω) ω) ∈ dom S.nL S.nR := by
      rw [← hval]
      exact hKU (hK ω _ le_rfl)
    rw [hval]
    refine le_trans ?_ (hΦ0 _ hdom)
    rw [hKl, env]
    refine Real.exp_le_exp.2 ?_
    set h := (fwdMap (S.path ω) (σ ω) w).im with hh
    set Lr := (logDerivFwd (S.path ω) (σ ω) w).re with hLr
    have hh0 : 0 < h := lt_of_lt_of_le (by linarith) hwσ
    have hG : (S.val w (σ ω) ω).1.im = h := by
      show (fwdMap (S.path ω) (σ ω) w + (S.W (σ ω) ω : ℂ)).im = h
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
    have hL2 : (S.val w (σ ω) ω).2.1 = Lr := rfl
    have hlog : Real.log h - Lr ≤ Real.log e := by
      have h1 := Real.log_le_log (mul_pos hh0 (Real.exp_pos _)) hradσ
      rw [Real.log_mul hh0.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have harg : ∀ a : ℝ, 0 ≤ (Complex.log ((S.val w (σ ω) ω).1 - (a : ℂ))).im ∧
        (Complex.log ((S.val w (σ ω) ω).1 - (a : ℂ))).im ≤ Real.pi := by
      intro a
      rw [Complex.log_im]
      refine ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_le_pi _⟩
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, hG]
      exact hh0.le
    have h1 : 0 ≤ ∑ i, |S.ρL i| / 2
        * (Complex.log ((S.val w (σ ω) ω).1 - ((S.val w (σ ω) ω).2.2.1 i : ℂ))).im :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (harg _).1
    have h2 : ∑ i, |S.ρR i| / 2
          * (Complex.log ((S.val w (σ ω) ω).1 - ((S.val w (σ ω) ω).2.2.2.1 i : ℂ))).im
        ≤ Real.pi / 2 * ∑ i, |S.ρR i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (mul_le_mul_of_nonneg_left (harg _).2 (by positivity)).trans (le_of_eq (by ring))
    have h3 : 0 ≤ M * h / 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hlog hd0.le
    rw [hG, hL2]
    linarith
  -- Markov
  have hMnn : ∀ ω, 0 ≤ Mt N ω := fun ω => (hΦpos ω).trans (hMN ω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (Eventually.of_forall hMnn)
    (hmart.integrable N) Kl
  have hEv : ∫ ω, Mt N ω ∂P = Φ (S.init w, 0) := by
    rw [← hE]
    simp only [hM00, integral_const, probReal_univ, one_smul]
  have hinit : Φ (S.init w, 0)
      ≤ 2 * Real.exp (-d * Real.log w.im + Real.pi / 2 * (∑ i, |S.ρL i|) + M * w.im / 2) := by
    rw [hΦ, phi, mul_comm (2 : ℝ)]
    refine mul_le_mul ?_ ?_ ?_ (Real.exp_pos _).le
    · rw [env]
      refine Real.exp_le_exp.2 ?_
      have harg : ∀ a : ℝ, 0 ≤ (Complex.log (w - (a : ℂ))).im ∧
          (Complex.log (w - (a : ℂ))).im ≤ Real.pi := by
        intro a
        rw [Complex.log_im]
        refine ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_le_pi _⟩
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hw.le
      have h1 : ∑ i, |S.ρL i| / 2 * (Complex.log (w - (S.xL i : ℂ))).im
          ≤ Real.pi / 2 * ∑ i, |S.ρL i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        refine (mul_le_mul_of_nonneg_left (harg _).2 (by positivity)).trans (le_of_eq (by ring))
      have h2 : 0 ≤ ∑ i, |S.ρR i| / 2 * (Complex.log (w - (S.xR i : ℂ))).im :=
        Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (harg _).1
      show -d * Real.log w.im + d * 0
          + (∑ i, |S.ρL i| / 2 * (Complex.log (w - (S.xL i : ℂ))).im)
          - (∑ i, |S.ρR i| / 2 * (Complex.log (w - (S.xR i : ℂ))).im) + M * w.im / 2 ≤ _
      linarith
    · show 1 + w.im / Real.sqrt (xof S.κ (S.init w, 0) ^ 2 + w.im ^ 2) ≤ 2
      have h1 : w.im ≤ Real.sqrt (xof S.κ (S.init w, 0) ^ 2 + w.im ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      have h2 := div_le_one_of_le₀ h1 (Real.sqrt_nonneg _)
      linarith
    · show 0 ≤ 1 + w.im / Real.sqrt (xof S.κ (S.init w, 0) ^ 2 + w.im ^ 2)
      have := div_nonneg hw.le (Real.sqrt_nonneg (xof S.κ (S.init w, 0) ^ 2 + w.im ^ 2))
      linarith
  have hKl0 : 0 < Kl := Real.exp_pos _
  have hfin : P.real A ≤ Φ (S.init w, 0) / Kl := by
    rw [le_div_iff₀ hKl0, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hA) hKl0.le).trans (hEv ▸ hmarkov)
  refine hfin.trans ((div_le_div_of_nonneg_right hinit hKl0.le).trans (le_of_eq ?_))
  rw [Real.rpow_def_of_pos (div_pos he hw), Real.log_div he.ne' hw.ne', hKl, mul_div_assoc,
    ← Real.exp_sub, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end IGBlueprint.PrintedIV.AreaRate
