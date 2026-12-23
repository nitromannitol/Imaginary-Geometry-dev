import IGBlueprint.Lib.N78_MthDat
import QuantumZipper.Proofs.RS.LocalDynkinSuper

/-!
# Node 78.1, thin seed lines: the estimate for the tamed state

`Dat.bound`: the probability that the radius of the tamed state falls to `ε` before the height falls to `η` is at most `ε^α G(z₀)`. The force of the
mark is replaced by a bounded one, the process is stopped also when the integral of the size of the bounded force reaches `N`, and first the bound of the
force, then `N` go to infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth

open InteractingSLE
open IGBlueprint.Lib.ExtAlbertsKozdronLawler

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The state is stopped at the hitting time. -/
def S0 (η ε : ℝ) (U : ℝ≥0 → Ω → St) (T : ℝ≥0) (ω : Ω) : ℝ≥0 := hittingBtwn U (Cc η ε) 0 T ω

/-- The size of the bounded force. -/
def In (W V : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ r in (0 : ℝ)..t, |ct n (V r.toNNReal ω - W r.toNNReal ω)|

/-- The second stopping time. -/
def Tn (W V : ℝ≥0 → Ω → ℝ) (n : ℕ) (N : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 := hittingBtwn (In W V n) (Ici N) 0 T ω

def Sn (η ε : ℝ) (W V : ℝ≥0 → Ω → ℝ) (U : ℝ≥0 → Ω → St) (n : ℕ) (N : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 := min (S0 η ε U T ω) (Tn W V n N T ω)

namespace Dat

variable {κ x₀ d η ε : ℝ} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B W V : ℝ≥0 → Ω → ℝ} {u : St} {U : ℝ≥0 → Ω → St}

theorem forceC (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (ω : Ω) : Continuous fun r : ℝ≥0 => |ct n (V r ω - W r ω)| :=
  ((continuous_ct n).comp ((H.hVc ω).sub (H.hWc ω))).abs

theorem InC (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (ω : Ω) : Continuous (In W V n · ω) := by
  have h1 : Continuous fun r : ℝ => |ct n (V r.toNNReal ω - W r.toNNReal ω)| := (H.forceC n ω).comp continuous_real_toNNReal
  exact (continuous_iff_continuousAt.2 fun t => (h1.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt).comp NNReal.continuous_coe

theorem Inm (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (In W V n t) := by
  have h1 := measurable_Zf (m := 𝓕 t) (0 : ℝ) (b := fun r ω => |ct n (V r ω - W r ω)|) (H.forceC n) (t := t) fun r hr =>
    (continuous_ct n).abs.measurable.comp (((H.hVm r).mono (𝓕.mono hr) le_rfl).sub ((H.hWm r).mono (𝓕.mono hr) le_rfl))
  have h2 : Zf (0 : ℝ) (fun r ω => |ct n (V r ω - W r ω)|) t = In W V n t := by funext ω; simp [Zf, In]
  rwa [h2] at h1

theorem S0_stop (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (T r : ℝ≥0) : MeasurableSet[𝓕 r] {ω | S0 η ε U T ω ≤ r} := by
  have h := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed H.Um H.Uc (isClosed_Cc η ε) T r
  simp only [WithTop.coe_le_coe] at h
  exact h

theorem Sn_stop (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (N : ℝ) (T r : ℝ≥0) : MeasurableSet[𝓕 r] {ω | Sn η ε W V U n N T ω ≤ r} := by
  have h := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (H.Inm n) (H.InC n) (isClosed_Ici (a := N)) T r
  simp only [WithTop.coe_le_coe] at h
  have e : {ω | Sn η ε W V U n N T ω ≤ r} = {ω | S0 η ε U T ω ≤ r} ∪ {ω | Tn W V n N T ω ≤ r} := by
    ext ω; simp [Sn, min_le_iff]
  rw [e]
  exact (H.S0_stop T r).union h

theorem S0_le (T : ℝ≥0) (ω : Ω) : S0 η ε U T ω ≤ T := hittingBtwn_le ω

theorem Sn_le (n : ℕ) (N : ℝ) (T : ℝ≥0) (ω : Ω) : Sn η ε W V U n N T ω ≤ T := (min_le_left _ _).trans (S0_le T ω)

theorem before (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) {T : ℝ≥0} {ω : Ω} {t : ℝ≥0} (ht : t ≤ S0 η ε U T ω) :
    Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω ∈ Kz (2 * η) (Real.log ε) :=
  H.Z_K n fun _ hs => notMem_of_lt_hittingBtwn (hs.trans_le ht) zero_le

/-- The integral of the force stays below `N`. -/
theorem In_le (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) {N : ℝ} (hN : 0 < N) (T : ℝ≥0) (ω : Ω) : In W V n (Sn η ε W V U n N T ω) ω ≤ N := by
  set t := Sn η ε W V U n N T ω
  have h1 : ∀ s < t, In W V n s ω ≤ N := fun s hs => by
    have := notMem_of_lt_hittingBtwn (hs.trans_le (min_le_right _ _)) zero_le
    exact (not_le.1 this).le
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0]; simp [In, hN.le]
  · have h6 : Iic t ⊆ (In W V n · ω) ⁻¹' Iic N := by
      rw [← closure_Iio' (a := t) ⟨0, pos_iff_ne_zero.2 h0⟩]
      exact closure_minimal h1 (isClosed_Iic.preimage (H.InC n ω))
    exact h6 self_mem_Iic

/-- The compensator. -/
def Jn (κ x₀ d η ε α : ℝ) (B W V : ℝ≥0 → Ω → ℝ) (u : St) (U : ℝ≥0 → Ω → St) (n : ℕ) (N : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..Sn η ε W V U n N T ω, gen (Gk κ α) (nz κ) (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B r.toNNReal ω) (bb κ d W V U n r.toNNReal ω)

theorem ito (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (α : ℝ) (n : ℕ) (N : ℝ) (T : ℝ≥0) :
    Integrable (fun ω => Gk κ α (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B (Sn η ε W V U n N T ω) ω)) P ∧
    Integrable (Jn κ x₀ d η ε α B W V u U n N T) P ∧
    ∫ ω, Gk κ α (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B (Sn η ε W V U n N T ω) ω) ∂P = Gk κ α (zs x₀ u) + ∫ ω, Jn κ x₀ d η ε α B W V u U n N T ω ∂P := by
  have h2η : 0 < 2 * η := by linarith [H.hη]
  obtain ⟨M, -, hM⟩ := H.bM
  obtain ⟨C, c0, c1, c2, c3, c4⟩ := bounds_Gk κ α (l := Real.log ε) h2η
  exact ito_adapted H.hB H.hBc H.hB0 (H.bm n) (H.bc n) (M := M + (n + 1)) (fun t ω => (hM n t ω).trans (by linarith [abs_ct_bdd n (V t ω - W t ω)]))
    (measurable_Gk κ α) isOpen_Oz (Kz_sub h2η) (contDiffOn_Gk κ α) (fun z hz x => by simpa [Kz, nz] using hz) c0 c1 c2 c3 c4 (H.Sn_stop n N T)
    (Sn_le n N T) fun ω t ht => H.before n (ht.trans (min_le_left _ _))

/-- A bound of the generator along the path. -/
theorem gen_bound (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (α : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n T ω, ∀ t ≤ S0 η ε U T ω,
    |gen (Gk κ α) (nz κ) (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω) (bb κ d W V U n t ω)| ≤ C * (1 + |ct n (V t ω - W t ω)|) := by
  have h2η : 0 < 2 * η := by linarith [H.hη]
  obtain ⟨M, hM0, hM⟩ := H.bM
  obtain ⟨C, -, c1, -, c3, -⟩ := bounds_Gk κ α (l := Real.log ε) h2η
  refine ⟨|C| * (M + 1), by positivity, fun n T ω t ht => ?_⟩
  have hK := H.before n ht
  have hC := le_abs_self C
  have k0 := abs_nonneg C
  have k1 : ‖fderiv ℝ (Gk κ α) (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω) (bb κ d W V U n t ω)‖ ≤ |C| * (M + |ct n (V t ω - W t ω)|) :=
    ((fderiv ℝ (Gk κ α) _).le_of_opNorm_le ((c1 _ hK).trans hC) _).trans (mul_le_mul_of_nonneg_left (hM n t ω) k0)
  have k2 := (c3 _ hK).trans hC
  rw [Real.norm_eq_abs] at k1
  have h3 := abs_nonneg (ct n (V t ω - W t ω))
  unfold gen
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h4 := mul_nonneg (mul_nonneg k0 hM0) h3
  nlinarith

/-- On a good path the compensator is asymptotically nonpositive. -/
theorem J_lim (H : Dat κ x₀ d η ε P 𝓕 B W V u U) {α : ℝ}
    (hα : ∀ z ∈ Oz, z.2.2.1 ≤ 2 → Real.sin ((z.1 - z.2.1) / 2) ≠ 0 → gen (Gk κ α) (nz κ) z (dz κ z (Real.cot ((z.1 - z.2.1) / 2))) ≤ 0)
    (N : ℝ) (T : ℝ≥0) {ω : Ω} (hG : Gd κ x₀ B W V ω) :
    Tendsto (fun n => max (Jn κ x₀ d η ε α B W V u U n N T ω) 0) atTop (𝓝 0) := by
  have h2η : 0 < 2 * η := by linarith [H.hη]
  obtain ⟨C, hC0, hC⟩ := H.gen_bound α
  let D : ℕ → ℝ → ℝ := fun n r => gen (Gk κ α) (nz κ) (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B r.toNNReal ω) (bb κ d W V U n r.toNNReal ω)
  set s := S0 η ε U T ω with hs
  have hg := contDiffOn_Gk κ α (n := 3)
  have hfd : ContinuousOn (fderiv ℝ (Gk κ α)) Oz := hg.continuousOn_fderiv_of_isOpen isOpen_Oz (by norm_num)
  have hdd : ContinuousOn (De (nz κ) (De (nz κ) (Gk κ α))) Oz :=
    (De_contDiffOn (n := 1) isOpen_Oz (De_contDiffOn (n := 2) isOpen_Oz hg (nz κ)) (nz κ)).continuousOn
  have hZc : ∀ n, Continuous fun r : ℝ => Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B r.toNNReal ω := fun n =>
    (continuous_Zp (H.bc n ω) (H.hBc ω)).comp continuous_real_toNNReal
  have hbc : ∀ n, Continuous fun r : ℝ => bb κ d W V U n r.toNNReal ω := fun n => (H.bc n ω).comp continuous_real_toNNReal
  have hle : ∀ {r : ℝ}, r ≤ s → r.toNNReal ≤ s := fun hr => Real.toNNReal_le_iff_le_coe.2 hr
  have hDc : ∀ n, ContinuousOn (D n) (Icc 0 (s : ℝ)) := fun n => by
    have hm : MapsTo (fun r : ℝ => Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B r.toNNReal ω) (Icc 0 (s : ℝ)) Oz := fun r hr =>
      Kz_sub h2η (H.before n (hle hr.2))
    exact ((hfd.comp (hZc n).continuousOn hm).clm_apply (hbc n).continuousOn).add (continuousOn_const.mul (hdd.comp (hZc n).continuousOn hm))
  have hDi : ∀ n (t : ℝ≥0), t ≤ s → IntervalIntegrable (D n) volume 0 t := fun n t ht =>
    ((hDc n).mono (Icc_subset_Icc le_rfl (NNReal.coe_le_coe.2 ht))).intervalIntegrable_of_Icc t.coe_nonneg
  have hDi' : ∀ n (t : ℝ≥0), t ≤ s → IntervalIntegrable (fun r => max (D n r) 0) volume 0 t := fun n t ht =>
    (((hDc n).sup continuousOn_const).mono (Icc_subset_Icc le_rfl (NNReal.coe_le_coe.2 ht))).intervalIntegrable_of_Icc t.coe_nonneg
  -- the upper bound
  have hup : ∀ n, max (Jn κ x₀ d η ε α B W V u U n N T ω) 0 ≤ ∫ r in (0 : ℝ)..s, max (D n r) 0 := fun n => by
    have h1 : Sn η ε W V U n N T ω ≤ s := min_le_left _ _
    have h2 : Jn κ x₀ d η ε α B W V u U n N T ω ≤ ∫ r in (0 : ℝ)..Sn η ε W V U n N T ω, max (D n r) 0 :=
      intervalIntegral.integral_mono_on (NNReal.coe_nonneg _) (hDi n _ h1) (hDi' n _ h1) fun r _ => le_max_left _ _
    have h3 : ∫ r in (0 : ℝ)..Sn η ε W V U n N T ω, max (D n r) 0 ≤ ∫ r in (0 : ℝ)..s, max (D n r) 0 :=
      intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 h1) (.of_forall fun r => le_max_right _ _) (hDi' n _ le_rfl)
    exact max_le (h2.trans h3) (intervalIntegral.integral_nonneg s.coe_nonneg fun r _ => le_max_right _ _)
  -- the limit of the upper bound
  have hlim : Tendsto (fun n => ∫ r in (0 : ℝ)..s, max (D n r) 0) atTop (𝓝 (∫ _ in (0 : ℝ)..s, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun r => C * (1 + |Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2)|))
      (.of_forall fun n => (intervalIntegrable_iff.1 (hDi' n s le_rfl)).aestronglyMeasurable) (.of_forall fun n => .of_forall fun r hr => ?_)
      ((intervalIntegrable_const.add (hG.1 s).abs).const_mul C) ?_
    · rw [uIoc_of_le s.coe_nonneg] at hr
      have h1 := hC n T ω r.toNNReal (hle hr.2)
      have h2 := abs_ct_le n (V r.toNNReal ω - W r.toNNReal ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ((le_abs_self _).trans (h1.trans ?_)) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hC0
    · filter_upwards [hG.2.1] with r hr hrt
      rw [uIoc_of_le s.coe_nonneg] at hrt
      have hrs := hle hrt.2
      have hsin := hr hrt.1
      set t := r.toNNReal
      have hZ := H.Z_lim hG t
      have hct := ct_lim hsin
      obtain ⟨hDt, hy, hL⟩ := H.in_K (ω := ω) (t := t) fun v hv => notMem_of_lt_hittingBtwn (hv.trans_le hrs) zero_le
      have hη := H.hη
      have hO : Zt W V U t ω ∈ Oz := by show 0 < 2 * (U t ω).2.1; linarith [hy.1]
      have hang : (Zt W V U t ω).1 - (Zt W V U t ω).2.1 = V t ω - W t ω := by simp only [Zt]; ring
      have hneg := hα _ hO (by show 2 * (U t ω).2.1 ≤ 2; linarith [hy.2]) (by rw [hang]; exact hsin)
      rw [hang] at hneg
      -- the drift converges to the true one
      have hbl : Tendsto (fun n => bb κ d W V U n t ω) atTop (𝓝 (dz κ (Zt W V U t ω) (Real.cot ((V t ω - W t ω) / 2)))) := by
        have e : dz κ (Zt W V U t ω) (Real.cot ((V t ω - W t ω) / 2)) = (2 * (drift d (U t ω)).1 + (2 - κ) / 2 * Real.cot ((V t ω - W t ω) / 2),
            2 * (drift d (U t ω)).1 - Real.cot ((V t ω - W t ω) / 2), 2 * (drift d (U t ω)).2.1, (drift d (U t ω)).2.2.1) := by
          rw [drift_eq (by linarith [hy.1]) hy.2 hDt]
          have e1 : pp (Zt W V U t ω) = Dt (U t ω) := rfl
          simp only [dz, e1]
          simp only [Zt]
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
        rw [e]
        exact ((hct.const_mul _).const_add _).prodMk_nhds ((hct.const_sub _).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
      have hDl : Tendsto (fun n => D n r) atTop (𝓝 (gen (Gk κ α) (nz κ) (Zt W V U t ω) (dz κ (Zt W V U t ω) (Real.cot ((V t ω - W t ω) / 2))))) := by
        have h1 : Tendsto (fun n => fderiv ℝ (Gk κ α) (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω)) atTop (𝓝 (fderiv ℝ (Gk κ α) (Zt W V U t ω))) :=
          (hfd.continuousAt (isOpen_Oz.mem_nhds hO)).tendsto.comp hZ
        have h2 := (hdd.continuousAt (isOpen_Oz.mem_nhds hO)).tendsto.comp hZ
        exact (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Sz) (F := ℝ)).continuous.tendsto _).comp (h1.prodMk_nhds hbl)).add (h2.const_mul _)
      have h3 := hDl.max (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [max_eq_right hneg] at h3
  rw [intervalIntegral.integral_zero] at hlim
  exact squeeze_zero (fun n => le_max_right _ _) hup hlim

/-- The expectation of the positive part of the compensator vanishes in the limit. -/
theorem EJ_lim (H : Dat κ x₀ d η ε P 𝓕 B W V u U) {α : ℝ}
    (hα : ∀ z ∈ Oz, z.2.2.1 ≤ 2 → Real.sin ((z.1 - z.2.1) / 2) ≠ 0 → gen (Gk κ α) (nz κ) z (dz κ z (Real.cot ((z.1 - z.2.1) / 2))) ≤ 0)
    {N : ℝ} (hN : 0 < N) (T : ℝ≥0) (hG : ∀ᵐ ω ∂P, Gd κ x₀ B W V ω) :
    Tendsto (fun n => ∫ ω, max (Jn κ x₀ d η ε α B W V u U n N T ω) 0 ∂P) atTop (𝓝 0) := by
  have hP := H.hB.isProbabilityMeasure'
  obtain ⟨C, hC0, hC⟩ := H.gen_bound α
  have h1 : Tendsto (fun n => ∫ ω, max (Jn κ x₀ d η ε α B W V u U n N T ω) 0 ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C * (T + N)) (fun n => ?_) (integrable_const _) (fun n => .of_forall fun ω => ?_)
      (hG.mono fun ω h => H.J_lim hα N T h)
    · exact ((H.ito α n N T).2.1.sup (integrable_const (0 : ℝ))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ((le_abs_self _).trans ?_) (by positivity)
      set s := Sn η ε W V U n N T ω
      have hcont : Continuous fun r : ℝ => |ct n (V r.toNNReal ω - W r.toNNReal ω)| := (H.forceC n ω).comp continuous_real_toNNReal
      have h2 : |Jn κ x₀ d η ε α B W V u U n N T ω| ≤ ∫ r in (0 : ℝ)..s, C * (1 + |ct n (V r.toNNReal ω - W r.toNNReal ω)|) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le s.coe_nonneg (.of_forall fun r hr => ?_)
          ((continuous_const.mul (continuous_const.add hcont)).intervalIntegrable _ _)
        exact hC n T ω r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans (min_le_left _ _))
      refine h2.trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      have h3 := H.In_le n hN T ω
      have h4 : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 (Sn_le n N T ω)
      exact mul_le_mul_of_nonneg_left (add_le_add h4 h3) hC0
  simpa using h1

theorem Gk_ge {α : ℝ} (hα : 0 < α) (hε : 0 < ε) {z : Sz} (hz : z ∈ Oz) (hL : z.2.2.2 ≤ Real.log ε) : ε ^ (-α) ≤ Gk κ α z := by
  have h1 : Real.exp (-α * Real.log ε) = ε ^ (-α) := by rw [Real.rpow_def_of_pos hε, mul_comm]
  have h2 : Real.exp (-α * Real.log ε) ≤ Real.exp (-α * z.2.2.2) := Real.exp_le_exp.2 (by nlinarith)
  have h3 := (Fk_pos (κ := κ) hz).le
  unfold Gk
  rw [← h1]
  nlinarith [Real.exp_pos (-α * z.2.2.2)]

theorem Gk_nonneg {α : ℝ} {z : Sz} (hz : z ∈ Oz) : 0 ≤ Gk κ α z :=
  mul_nonneg (Real.exp_pos _).le (by linarith [Fk_pos (κ := κ) hz])

/-- **The estimate for the tamed state.** -/
theorem bound (H : Dat κ x₀ d η ε P 𝓕 B W V u U) {α : ℝ} (hα0 : 0 < α)
    (hα : ∀ z ∈ Oz, z.2.2.1 ≤ 2 → Real.sin ((z.1 - z.2.1) / 2) ≠ 0 → gen (Gk κ α) (nz κ) z (dz κ z (Real.cot ((z.1 - z.2.1) / 2))) ≤ 0)
    (T : ℝ≥0) (hG : ∀ᵐ ω ∂P, Gd κ x₀ B W V ω) :
    P {ω | (U (S0 η ε U T ω) ω).2.2.1 ≤ Real.log ε} ≤ ENNReal.ofReal (Gk κ α (zs x₀ u) * ε ^ α) := by
  have hP := H.hB.isProbabilityMeasure'
  have h2η : 0 < 2 * η := by linarith [H.hη]
  set Ev : Set Ω := {ω | (U (S0 η ε U T ω) ω).2.2.1 ≤ Real.log ε}
  let A : ℕ → Set Ω := fun N => {ω | ∀ n, In W V n T ω < N}
  have hAm : ∀ N, MeasurableSet (A N) := fun N => by
    have : A N = ⋂ n, {ω | In W V n T ω < N} := by ext ω; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_lt ((H.Inm n T).mono (𝓕.le T) le_rfl) measurable_const
  have hS0m : Measurable (S0 η ε U T) := measurable_of_Iic fun r => 𝓕.le r _ (H.S0_stop T r)
  have hEm : MeasurableSet Ev := by
    have h2 : Measurable (Function.uncurry U) := measurable_uncurry_of_continuous_of_measurable H.Uc fun t => (H.Um t).mono (𝓕.le t) le_rfl
    have h3 : Measurable fun ω => U (S0 η ε U T ω) ω := h2.comp (hS0m.prodMk measurable_id)
    exact measurableSet_le h3.snd.snd.fst measurable_const
  have hstep : ∀ N : ℕ, 0 < N → P (Ev ∩ A N) ≤ ENNReal.ofReal (Gk κ α (zs x₀ u) * ε ^ α) := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hεα : 0 < ε ^ (-α) := Real.rpow_pos_of_pos H.hε _
    have h1 : ∀ n, ε ^ (-α) * P.real (Ev ∩ A N) ≤ Gk κ α (zs x₀ u) + ∫ ω, max (Jn κ x₀ d η ε α B W V u U n N T ω) 0 ∂P := by
      intro n
      obtain ⟨i1, i2, i3⟩ := H.ito α n N T
      have h2 : ε ^ (-α) * P.real (Ev ∩ A N) ≤ ∫ ω, Gk κ α (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B (Sn η ε W V U n N T ω) ω) ∂P := by
        rw [← smul_eq_mul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (hEm.inter (hAm N))]
        refine integral_mono ((integrable_const _).indicator (hEm.inter (hAm N))) i1 fun ω => ?_
        have hO := Kz_sub h2η (H.before (ε := ε) n (T := T) (ω := ω) (min_le_left _ (Tn W V n N T ω)))
        by_cases hω : ω ∈ Ev ∩ A N
        · rw [indicator_of_mem hω]
          have h3 : Tn W V n N T ω = T := by
            unfold Tn hittingBtwn
            refine ite_eq_right ?_
            rintro ⟨r, hr, hr2⟩
            have h4 : In W V n r ω ≤ In W V n T ω := by
              have hcont : Continuous fun r : ℝ => |ct n (V r.toNNReal ω - W r.toNNReal ω)| := (H.forceC n ω).comp continuous_real_toNNReal
              exact intervalIntegral.integral_mono_interval le_rfl r.coe_nonneg (NNReal.coe_le_coe.2 hr.2) (.of_forall fun r => abs_nonneg _)
                (hcont.intervalIntegrable _ _)
            exact absurd (le_trans hr2 h4) (not_le.2 (hω.2 n))
          have h4 : Sn η ε W V U n N T ω = S0 η ε U T ω := by unfold Sn; rw [h3]; exact min_eq_left (S0_le T ω)
          refine Gk_ge hα0 H.hε hO ?_
          show (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B (Sn η ε W V U n N T ω) ω).2.2.2 ≤ _
          rw [H.Z_L, h4]
          exact hω.1
        · rw [indicator_of_notMem hω]
          exact Gk_nonneg hO
      rw [i3] at h2
      have h5 := integral_mono i2 (i2.sup (integrable_const (0 : ℝ))) fun ω => (le_max_left (Jn κ x₀ d η ε α B W V u U n N T ω) 0)
      exact h2.trans (add_le_add le_rfl h5)
    have h2 := ge_of_tendsto' ((H.EJ_lim hα hN' T hG).const_add (Gk κ α (zs x₀ u))) h1
    rw [add_zero] at h2
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ε ^ α * ε ^ (-α) = 1 := by rw [← Real.rpow_add H.hε]; simp
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg H.hε.le α)
    rw [← mul_assoc, h3, one_mul] at h4
    linarith
  have hmono : Monotone fun N => Ev ∩ A N := fun N M hNM ω hω => ⟨hω.1, fun n => (hω.2 n).trans_le (by exact_mod_cast hNM)⟩
  have hcov : P Ev ≤ P (⋃ N, Ev ∩ A N) := by
    refine measure_mono_ae ?_
    filter_upwards [hG] with ω hg hω
    obtain ⟨N, hN⟩ := exists_nat_gt (∫ r in (0 : ℝ)..T, |Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2)|)
    refine mem_iUnion.2 ⟨N, hω, fun n => lt_of_le_of_lt ?_ hN⟩
    have hcont : Continuous fun r : ℝ => |ct n (V r.toNNReal ω - W r.toNNReal ω)| := (H.forceC n ω).comp continuous_real_toNNReal
    exact intervalIntegral.integral_mono_on T.coe_nonneg (hcont.intervalIntegrable _ _) (hg.1 T).abs fun r _ => abs_ct_le n _
  refine hcov.trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun N => (measure_mono (hmono (Nat.le_succ N))).trans (hstep (N + 1) N.succ_pos)

end Dat

end IGBlueprint.Lib.N78_Mth
