import IGBlueprint.Lib.P17ManyProg
import IGBlueprint.Lib.P17ManyStop
import IGBlueprint.Lib.P17ManyFlow
import IGBlueprint.Lib.P17ManyMart
import IGBlueprint.Lib.P17ManyReg

/-!
# The stopped martingale of the estimate

For given bounds `c` and `n` there is a nonnegative function with mean `y ^ p` which is at least `(y - x) ^ (- a)` times a
constant at every sample on which, within the bounds, the force points below `y` meet the driver and `y` is near.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.ExtMillerWu
open scoped NNReal ENNReal

variable {nL nR : ℕ}

/-- The sample path `w` meets the point within the bounds `c`, `n` and `N`, at some time `τ`. -/
def ManyGood (xR : Fin nR → ℝ) (y x c : ℝ) (n N : ℕ) (w : ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) (b : ℝ≥0 → ℝ) (ζ : ℝ≥0∞) : Prop :=
  ∃ (τ : ℝ≥0) (Z : ℝ → ℝ), (τ : ℝ≥0∞) < ζ ∧ IsPosSol (fun u : ℝ => w u.toNNReal) y τ Z ∧ (∀ r ∈ Icc (0 : ℝ) τ, c < Z r) ∧
    (∀ r ≤ τ, (r : ℝ) < n ∧ |w r| < n ∧ |b r| < n) ∧ (∀ i, xR i < y → vR i τ = w τ) ∧
    Z τ ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..τ, 2 / Z s ^ 2) ∧
    ∀ r ≤ τ, (r : ℝ) ≤ N ∧ |w r| ≤ N ∧ ∀ i, y < xR i → (N : ℝ)⁻¹ ≤ vR i r - w r - Z r

theorem exists_step {κ y x c K : ℝ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (hκ : 0 < κ) (hc : 0 < c) (hcy : c ≤ y) (n N : ℕ)
    (hK : ∀ {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞},
      IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ → ∀ T : ℝ≥0, (T : ℝ≥0∞) < ζ → ∀ Z : ℝ → ℝ,
      IsPosSol (fun u : ℝ => w u.toNNReal) y T Z → (T : ℝ) ≤ N → (∀ r ≤ T, |w r| ≤ N) →
      (∀ i, y < xR i → (N : ℝ)⁻¹ ≤ vR i T - w T - Z T) → (∀ i, xR i < y → vR i T = w T) →
      Z T ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..T, 2 / Z s ^ 2) →
      (y - x) ^ (-exponent κ (∑ i with xR i < y, ρR i) ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i)) * Real.exp (-K) ≤
        Real.exp (∫ s in (0 : ℝ)..T,
          (-2 * exponent κ (∑ i with xR i < y, ρR i) ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i) * (Z s)⁻¹ ^ 2 -
            powerY κ (∑ i with xR i ≤ y, ρR i) * ((Z s)⁻¹ *
              further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal)))) *
        Z T ^ powerY κ (∑ i with xR i ≤ y, ρR i))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (hB : IsFilteredBrownianReal 𝓕 B P) (hW : AdaptedBefore 𝓕 ζ W) (hVL : ∀ i, AdaptedBefore 𝓕 ζ (VL i))
    (hVR : ∀ i, AdaptedBefore 𝓕 ζ (VR i))
    (hpath : ∀ ω, Continuous (B · ω) ∧ B 0 ω = 0 ∧
      IsIntegratedSLEPath κ xL xR ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (B · ω) (ζ ω)) :
    ∃ M : Ω → ℝ, (∀ ω, 0 ≤ M ω) ∧ Integrable M P ∧ ∫ ω, M ω ∂P = y ^ powerY κ (∑ i with xR i ≤ y, ρR i) ∧
      ∀ ω, ManyGood xR y x c n N (W · ω) (fun i t => VR i t ω) (B · ω) (ζ ω) →
        (y - x) ^ (-exponent κ (∑ i with xR i < y, ρR i) ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i)) *
          Real.exp (-K) ≤ M ω := by
  classical
  set r1 : ℝ := ∑ i with xR i < y, ρR i with hr1
  set r2 : ℝ := ∑ i with xR i ≤ y, ρR i with hr2
  set α : ℝ := exponent κ r1 (r2 - r1) with hα
  set p : ℝ := powerY κ r2 with hp
  have h1 : -2 * α + p * (2 + (r2 - r1)) + κ * p * (p - 1) / 2 = 0 := by
    rw [hp, hα, powerY, exponent]
    field_simp
    ring
  have hbef : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => by
    simpa using hW t univ MeasurableSet.univ
  have hWc : ∀ ω, ContinuousOn (W · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun ω => (hpath ω).2.2.2.2.2.1
  have hVLc : ∀ i ω, ContinuousOn (VL i · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun i ω => (hpath ω).2.2.2.2.2.2.1 i
  have hVRc : ∀ i ω, ContinuousOn (VR i · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun i ω => (hpath ω).2.2.2.2.2.2.2.1 i
  have hwR : ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < ζ ω → ∀ i, W t ω ≤ VR i t ω := fun ω => (hpath ω).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Z, hZa, hZc, hZe, hZu⟩ := exists_flow hW hWc hc y
  -- the processes, set to zero from the lifetime on
  set mW := manyMask ζ W with hmW
  set mZ := manyMask ζ Z with hmZ
  set mL : Fin nL → ℝ≥0 → Ω → ℝ := fun i => manyMask ζ (VL i) with hmL
  set mR : Fin nR → ℝ≥0 → Ω → ℝ := fun i => manyMask ζ (VR i) with hmR
  have on : ∀ (X : ℝ≥0 → Ω → ℝ) {ω} {t : ℝ≥0}, (t : ℝ≥0∞) < ζ ω → manyMask ζ X t ω = X t ω := fun X {ω t} h => if_pos h
  have pW : IsStronglyProgressive 𝓕 mW := progressive_manyMask hbef hW hWc
  have pZ : IsStronglyProgressive 𝓕 mZ := progressive_manyMask hbef hZa hZc
  have pL : ∀ i, IsStronglyProgressive 𝓕 (mL i) := fun i => progressive_manyMask hbef (hVL i) (hVLc i)
  have pR : ∀ i, IsStronglyProgressive 𝓕 (mR i) := fun i => progressive_manyMask hbef (hVR i) (hVRc i)
  have aW : ∀ t, Measurable[𝓕 t] (mW t) := measurable_manyMask hbef hW
  have aZ : ∀ t, Measurable[𝓕 t] (mZ t) := measurable_manyMask hbef hZa
  have aR : ∀ i t, Measurable[𝓕 t] (mR i t) := fun i => measurable_manyMask hbef (hVR i)
  -- the exponent in the gap bound
  set g : ℝ≥0 → Ω → ℝ := fun t ω => 2 / max (mZ t ω) c ^ 2 with hg
  have pg : IsStronglyProgressive 𝓕 g := by
    intro i
    have hz : Measurable[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)] fun q : Iic i × Ω => mZ q.1 q.2 := (pZ i).measurable
    have hh : Measurable fun v : ℝ => 2 / max v c ^ 2 := by fun_prop
    exact (hh.comp hz).stronglyMeasurable
  set A : ℝ≥0 → Ω → ℝ := fun t ω => ∫ s in (0 : ℝ)..t, g s.toNNReal ω with hA
  have aA : ∀ t, Measurable[𝓕 t] (A t) := fun t => Sys.int_adapted pg (fun ω r => by simp only [Real.toNNReal_coe]) t
  have cA : ∀ ω, Continuous (A · ω) := by
    intro ω
    have hi : ∀ a b, IntervalIntegrable (fun s : ℝ => g s.toNNReal ω) volume a b := by
      intro a b
      refine IntervalIntegrable.mono_fun' (g := fun _ => 2 / c ^ 2) intervalIntegrable_const
        ((manyPath pg ω).comp measurable_real_toNNReal).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      have h3 : c ≤ max (mZ s.toNNReal ω) c := le_max_right _ _
      show ‖2 / max (mZ s.toNNReal ω) c ^ 2‖ ≤ 2 / c ^ 2
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    exact (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  -- the function whose first zero is the stopping time
  set G : ℝ≥0 → Ω → ℝ := fun t ω => (∑ i with xR i < y, (mR i t ω - mW t ω)) +
    max 0 (mZ t ω - (y - x) * Real.exp (-A t ω)) with hG
  set F : ℝ≥0 → Ω → ℝ := fun t ω =>
    min (G t ω) (min (mZ t ω - c) (min ((n : ℝ) - t) (min ((n : ℝ) - |mW t ω|) ((n : ℝ) - |B t ω|)))) with hF
  have aF : ∀ t, Measurable[𝓕 t] (F t) := by
    intro t
    have e1 : Measurable[𝓕 t] (G t) :=
      (Finset.measurable_sum _ fun i _ => (aR i t).sub (aW t)).add
        (measurable_const.max ((aZ t).sub (measurable_const.mul (Real.measurable_exp.comp (aA t).neg))))
    exact e1.min (((aZ t).sub measurable_const).min (measurable_const.min
      ((measurable_const.sub (measurable_abs.comp (aW t))).min
        (measurable_const.sub (measurable_abs.comp (hB.2.1 t))))))
  have dF : AdaptedBefore 𝓕 ζ F := fun t S hS => (hbef t).inter (aF t hS)
  have cF : ∀ ω, ContinuousOn (F · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := by
    intro ω
    have c1 : ContinuousOn (mW · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := (hWc ω).congr fun t ht => on W ht
    have c2 : ContinuousOn (mZ · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := (hZc ω).congr fun t ht => on Z ht
    have c3 : ∀ i, ContinuousOn (mR i · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun i => (hVRc i ω).congr fun t ht => on (VR i) ht
    have c4 : ContinuousOn (G · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} :=
      (continuousOn_finset_sum _ fun i _ => (c3 i).sub c1).add
        (ContinuousOn.sup continuousOn_const (c2.sub (continuousOn_const.mul (Real.continuous_exp.comp (cA ω).neg).continuousOn)))
    exact ContinuousOn.inf c4 (ContinuousOn.inf (c2.sub continuousOn_const)
      (ContinuousOn.inf (continuousOn_const.sub NNReal.continuous_coe.continuousOn)
        (ContinuousOn.inf (continuousOn_const.sub c1.abs) (continuousOn_const.sub (hpath ω).1.abs.continuousOn))))
  obtain ⟨σ, hσ, hσp⟩ := exists_stop dF cF n fun ω t _ => (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbf : ∀ ω (s : ℝ≥0), s < σ ω → (s : ℝ≥0∞) < ζ ω ∧ c < Z s ω ∧ |W s ω| < n ∧ |B s ω| < n := by
    intro ω s hs
    obtain ⟨h2, h3⟩ := (hσp ω).2.2.1 s hs
    simp only [hF, lt_min_iff] at h3
    rw [show mZ s ω = Z s ω from on Z h2, show mW s ω = W s ω from on W h2] at h3
    exact ⟨h2, by linarith [h3.2.1], by linarith [h3.2.2.2.1], by linarith [h3.2.2.2.2]⟩
  have hsol : ∀ ω (T : ℝ≥0), T < σ ω → IsPosSol (fun u : ℝ => W u.toNNReal ω) y T (fun u : ℝ => Z u.toNNReal ω) := by
    intro ω T hT
    have hto : ∀ {r : ℝ}, r ≤ T → r.toNNReal < σ ω := fun hr => (Real.toNNReal_le_iff_le_coe.2 hr).trans_lt hT
    refine ⟨?_, fun s hs => ⟨hc.trans (hbf ω _ (hto hs.2)).2.1, ?_⟩⟩
    · exact (hZc ω).comp continuous_real_toNNReal.continuousOn fun r hr => (hbf ω _ (hto hr.2)).1
    · have h3 := hZe ω s.toNNReal (hbf ω _ (hto hs.2)).1
      rw [Real.coe_toNNReal s hs.1] at h3
      show Z s.toNNReal ω = _
      rw [h3]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      show 2 / max (Z r.toNNReal ω) c = 2 / Z r.toNNReal ω
      rw [max_eq_left (hbf ω _ (hto (hr.2.trans hs.2))).2.1.le]
  -- the two processes in the drift
  set I : ℝ≥0 → Ω → ℝ := fun t ω => (max (mZ t ω) c)⁻¹ with hI
  set S : ℝ≥0 → Ω → ℝ := fun t ω => further xR y ρL ρR (mW t ω) (fun i => mL i t ω) (fun i => mR i t ω) with hS
  have pI : IsStronglyProgressive 𝓕 I := by
    intro i
    have hz : Measurable[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)] fun q : Iic i × Ω => mZ q.1 q.2 := (pZ i).measurable
    have hh : Measurable fun v : ℝ => (max v c)⁻¹ := by fun_prop
    exact (hh.comp hz).stronglyMeasurable
  have pS : IsStronglyProgressive 𝓕 S := by
    intro i
    have h2 := (pW i).measurable
    have h3 := fun j => (pL j i).measurable
    have h4 := fun j => (pR j i).measurable
    exact ((Finset.measurable_sum _ fun j _ => measurable_const.mul ((h3 j).sub h2).inv).add
      (Finset.measurable_sum _ fun j _ => measurable_const.mul ((h4 j).sub h2).inv)).stronglyMeasurable
  have hSe : ∀ ω (s : ℝ≥0), s < σ ω → S s ω = further xR y ρL ρR (W s ω) (fun i => VL i s ω) (fun i => VR i s ω) := by
    intro ω s hs
    have h2 := (hbf ω s hs).1
    simp only [hS, hmW, hmL, hmR, on _ h2]
  have hIe : ∀ ω (s : ℝ≥0), s < σ ω → I s ω = (Z s ω)⁻¹ := by
    intro ω s hs
    have h2 := hbf ω s hs
    simp only [hI]
    rw [show mZ s ω = Z s ω from on Z h2.1, max_eq_left h2.2.1.le]
  have hae : ∀ ω (f h : ℝ → ℝ) (T : ℝ≥0), T ≤ σ ω → (∀ s : ℝ, 0 ≤ s → s.toNNReal < σ ω → f s = h s) →
      f =ᵐ[volume.restrict (uIoc (0 : ℝ) T)] h := by
    intro ω f h T hT he
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with s hne hs
    rw [uIoc_of_le T.coe_nonneg] at hs
    exact he s hs.1.le ((Real.toNNReal_lt_iff_lt_coe hs.1.le).2
      (lt_of_le_of_ne (hs.2.trans (NNReal.coe_le_coe.2 hT)) hne))
  have hie : ∀ ω (f h : ℝ → ℝ) (T : ℝ≥0), T ≤ σ ω → (∀ s : ℝ, 0 ≤ s → s.toNNReal < σ ω → f s = h s) →
      ∫ s in (0 : ℝ)..T, f s = ∫ s in (0 : ℝ)..T, h s := fun ω f h T hT he =>
    intervalIntegral.integral_congr_ae_restrict (hae ω f h T hT he)
  obtain ⟨R, hR⟩ := exists_region (κ := κ) (y := y) xL xR ρL ρR n
  have hreg := fun ω => hR (hpath ω).2.2 (σ ω) (Z · ω) (hσp ω).1 fun s hs =>
    ⟨(hbf ω s hs).1, (hbf ω s hs).2.2.1.le, hsol ω s hs⟩
  have hSi : ∀ ω, IntervalIntegrable (fun s : ℝ => S s.toNNReal ω) volume 0 (σ ω) := fun ω =>
    (hreg ω).1.congr_ae (hae ω _ _ _ le_rfl fun s _ hs => (hSe ω _ hs).symm)
  have hSR : ∀ ω, ∫ s in (0 : ℝ)..σ ω, |S s.toNNReal ω| ≤ R := fun ω =>
    (hie ω _ _ _ le_rfl fun s _ hs => by rw [hSe ω _ hs]).trans_le (hreg ω).2.1
  have hIc : ∀ ω t, |I t ω| ≤ c⁻¹ := fun ω t => by
    have h2 : 0 < max (mZ t ω) c := hc.trans_le (le_max_right _ _)
    simp only [hI]
    rw [abs_of_pos (inv_pos.2 h2)]
    exact inv_anti₀ hc (le_max_right _ _)
  have hline : ∀ ω (T : ℝ≥0), T < σ ω → lineY κ y (2 + (r2 - r1)) I S B T ω = Z T ω := by
    intro ω T hT
    rw [(hreg ω).2.2 T hT, lineY]
    rw [hie ω _ _ T hT.le fun s _ hs => by rw [hSe ω _ hs, hIe ω _ hs]]
  have hlc : ∀ ω, ContinuousOn (fun s : ℝ => lineY κ y (2 + (r2 - r1)) I S B s.toNNReal ω) (Icc 0 (σ ω)) := by
    intro ω
    have hs0 := (σ ω).coe_nonneg
    have hii : IntervalIntegrable (fun s : ℝ => I s.toNNReal ω) volume 0 (σ ω) :=
      IntervalIntegrable.mono_fun' (g := fun _ => c⁻¹) intervalIntegrable_const
        ((manyPath pI ω).comp measurable_real_toNNReal).aestronglyMeasurable (Eventually.of_forall fun s => hIc ω _)
    have hcon := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s : ℝ => (2 + (r2 - r1)) * I s.toNNReal ω + S s.toNNReal ω) (a := 0) (b := (σ ω : ℝ))
      ((intervalIntegrable_iff' (by simp)).1 ((hii.const_mul _).add (hSi ω)))
    rw [uIcc_of_le hs0] at hcon
    have hc2 : ContinuousOn (fun s : ℝ => y + (∫ r in (0 : ℝ)..s, ((2 + (r2 - r1)) * I r.toNNReal ω + S r.toNNReal ω)) -
        √κ * B s.toNNReal ω) (Icc 0 (σ ω)) :=
      ((continuousOn_const (c := y)).add hcon).sub ((continuousOn_const (c := √κ)).mul
        ((hpath ω).1.comp continuous_real_toNNReal).continuousOn)
    exact hc2.congr fun s hs => congrArg (fun v : ℝ => y + (∫ r in (0 : ℝ)..v,
      ((2 + (r2 - r1)) * I r.toNNReal ω + S r.toNNReal ω)) - √κ * B s.toNNReal ω) (Real.coe_toNNReal s hs.1)
  have hl0 : ∀ ω, lineY κ y (2 + (r2 - r1)) I S B 0 ω = y := fun ω => by
    simp only [lineY, NNReal.coe_zero, intervalIntegral.integral_same, (hpath ω).2.1, mul_zero, sub_zero, add_zero]
  have hY : ∀ ω, ∀ t ≤ σ ω, c ≤ lineY κ y (2 + (r2 - r1)) I S B t ω := by
    intro ω t ht
    have := manyLeIcc (f := fun _ => c) continuousOn_const (hlc ω) (by simpa only [Real.toNNReal_zero, hl0 ω] using hcy)
      (fun s hs => by
        have hs' : s.toNNReal < σ ω := (Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2
        simp only [hline ω _ hs']
        exact (hbf ω _ hs').2.1.le) t ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
    simpa only [Real.toNNReal_coe] using this
  have hBn : ∀ ω, ∀ t ≤ σ ω, |B t ω| ≤ n := by
    intro ω t ht
    have := manyLeIcc (f := fun s : ℝ => |B s.toNNReal ω|) (g := fun _ => (n : ℝ))
      ((hpath ω).1.comp continuous_real_toNNReal).abs.continuousOn continuousOn_const
      (by simp only [Real.toNNReal_zero, (hpath ω).2.1, abs_zero]; exact n.cast_nonneg)
      (fun s hs => (hbf ω _ ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2)).2.2.2.le) t ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
    simpa only [Real.toNNReal_coe] using this
  obtain ⟨m1, m2⟩ := expect_line hB (fun ω => (hpath ω).1) (fun ω => (hpath ω).2.1) hκ hc h1 n hσ (fun ω => (hσp ω).1) pI pS hIc
    hSi hSR hBn hY fun ω t ht => by rw [hline ω t ht, hIe ω t ht]
  refine ⟨_, fun ω => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hc.le.trans (hY ω _ le_rfl)) _), m1, m2, ?_⟩
  -- the lower bound
  rintro ω ⟨τ, X, hτζ, hX, hXc, hτn, hnear, hXτ, hband⟩
  have hZX := hZu ω τ hτζ X hX fun s hs => (hXc s hs).le
  have hAX : ∀ T ≤ τ, A T ω = ∫ s in (0 : ℝ)..T, 2 / X s ^ 2 := by
    intro T hT
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le T.coe_nonneg] at hs
    have hs' : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.2 hT)⟩
    have h2 : (s.toNNReal : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs'.2)).trans_lt hτζ
    show 2 / max (mZ s.toNNReal ω) c ^ 2 = 2 / X s ^ 2
    rw [show mZ s.toNNReal ω = Z s.toNNReal ω from on Z h2, hZX s hs', max_eq_left (hXc s hs').le]
  have hZX' : ∀ T ≤ τ, Z T ω = X T := fun T hT => by
    simpa only [Real.toNNReal_coe] using hZX T ⟨T.coe_nonneg, NNReal.coe_le_coe.2 hT⟩
  have hστ : σ ω ≤ τ := by
    refine (hσp ω).2.2.2.2 τ hτζ ((min_le_left _ _).trans (le_of_eq ?_))
    simp only [hG]
    rw [Finset.sum_eq_zero fun i hi => ?_, zero_add, max_eq_left]
    · rw [show mZ τ ω = Z τ ω from on Z hτζ, hZX' τ le_rfl, hAX τ le_rfl]
      linarith
    · rw [show mR i τ ω = VR i τ ω from on (VR i) hτζ, show mW τ ω = W τ ω from on W hτζ]
      exact sub_eq_zero.2 (hnear i (Finset.mem_filter.1 hi).2)
  have hσζ : (σ ω : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 hστ).trans_lt hτζ
  have hG0 : G (σ ω) ω ≤ 0 := by
    have h2 := (hσp ω).2.2.2.1 hσζ
    by_contra h3
    refine absurd h2 (not_le.2 (lt_min (not_le.1 h3) ?_))
    rw [show mZ (σ ω) ω = Z (σ ω) ω from on Z hσζ, show mW (σ ω) ω = W (σ ω) ω from on W hσζ, hZX' _ hστ]
    obtain ⟨q1, q2, q3⟩ := hτn _ hστ
    exact lt_min (sub_pos.2 (hXc _ ⟨(σ ω).coe_nonneg, NNReal.coe_le_coe.2 hστ⟩))
      (lt_min (sub_pos.2 q1) (lt_min (sub_pos.2 q2) (sub_pos.2 q3)))
  have hterm : ∀ i ∈ Finset.univ.filter fun i => xR i < y, 0 ≤ mR i (σ ω) ω - mW (σ ω) ω := fun i _ => by
    rw [show mR i (σ ω) ω = VR i (σ ω) ω from on (VR i) hσζ, show mW (σ ω) ω = W (σ ω) ω from on W hσζ]
    exact sub_nonneg.2 (hwR ω _ hσζ i)
  have hsum0 := Finset.sum_nonneg hterm
  have hmax := le_max_left (0 : ℝ) (mZ (σ ω) ω - (y - x) * Real.exp (-A (σ ω) ω))
  have hmax' := le_max_right (0 : ℝ) (mZ (σ ω) ω - (y - x) * Real.exp (-A (σ ω) ω))
  simp only [hG] at hG0
  have hmet : ∀ i, xR i < y → VR i (σ ω) ω = W (σ ω) ω := by
    intro i hi
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (le_antisymm (by linarith) hsum0) i
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    rw [show mR i (σ ω) ω = VR i (σ ω) ω from on (VR i) hσζ, show mW (σ ω) ω = W (σ ω) ω from on W hσζ] at h2
    exact sub_eq_zero.1 h2
  have hnear' : X (σ ω) ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..σ ω, 2 / X s ^ 2) := by
    have h2 : mZ (σ ω) ω - (y - x) * Real.exp (-A (σ ω) ω) ≤ 0 := by linarith
    rw [show mZ (σ ω) ω = Z (σ ω) ω from on Z hσζ, hZX' _ hστ, hAX _ hστ] at h2
    linarith
  have hfin := hK (hpath ω).2.2 (σ ω) hσζ X (hX.mono (NNReal.coe_le_coe.2 hστ)) (hband _ hστ).1
    (fun r hr => (hband r (hr.trans hστ)).2.1) (hband _ hστ).2.2 hmet hnear'
  refine hfin.trans (le_of_eq ?_)
  -- the end value of the line
  have hend : lineY κ y (2 + (r2 - r1)) I S B (σ ω) ω = X (σ ω) := by
    have cX : ContinuousOn X (Icc (0 : ℝ) (σ ω)) := hX.1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hστ))
    have hX0 : X 0 = y := by
      have := (hX.2 0 ⟨le_rfl, τ.coe_nonneg⟩).2
      simpa [(hpath ω).2.2.1] using this
    have h00 : lineY κ y (2 + (r2 - r1)) I S B (0 : ℝ).toNNReal ω = X 0 := by rw [Real.toNNReal_zero, hl0 ω, hX0]
    have hin : ∀ s ∈ Ico (0 : ℝ) (σ ω), lineY κ y (2 + (r2 - r1)) I S B s.toNNReal ω = X s := fun s hs => by
      rw [hline ω _ ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2)]
      exact hZX s ⟨hs.1, hs.2.le.trans (NNReal.coe_le_coe.2 hστ)⟩
    have hmem : (σ ω : ℝ) ∈ Icc (0 : ℝ) (σ ω) := ⟨(σ ω).coe_nonneg, le_rfl⟩
    have q1 := manyLeIcc (hlc ω) cX h00.le (fun s hs => (hin s hs).le) _ hmem
    have q2 := manyLeIcc cX (hlc ω) h00.ge (fun s hs => (hin s hs).ge) _ hmem
    simp only [Real.toNNReal_coe] at q1 q2
    exact le_antisymm q1 q2
  rw [hend]
  congr 2
  refine (hie ω _ _ _ le_rfl fun s hs0 hs => ?_).symm
  have hs' : s ∈ Icc (0 : ℝ) τ := ⟨hs0, ((Real.toNNReal_lt_iff_lt_coe hs0).1 hs).le.trans (NNReal.coe_le_coe.2 hστ)⟩
  rw [hSe ω _ hs, hIe ω _ hs, hZX s hs']

end IGBlueprint.Lib.BoundaryPoint.Many
