import IGBlueprint.Lib.N2_2Ito
import IGBlueprint.Lib.N4_1ItoCube
import IGBlueprint.Lib.N4_1ItoGrid
import IGBlueprint.Lib.N4_1ItoRepresent
import IGBlueprint.Lib.N4_1ItoStoppedChart
import IGBlueprint.Lib.N4_1ItoTrade
import IGBlueprint.Lib.SemimartItoC
import MathFin.Probability.Martingales.MartingaleSetIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Predictable trades against a bounded martingale have uniformly bounded
second moments, even when pathwise Taylor estimates have random constants. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open Semimart N2_2Ito
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M D : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

set_option maxHeartbeats 500000 in
theorem integral_trade_sq_le {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hm : Martingale M F P) (hM : ∀ u ω, |M u ω| ≤ K)
    (hd : StronglyAdapted F D) (hD : ∀ u ω, |D u ω| ≤ L)
    (n : ℕ) : ∫ ω, trade M D s t n ω ^ 2 ∂P ≤ L^2*K^2 := by
  let A := fun u ω => M u ω ^ 2
  have hA (u : ℝ≥0) : Integrable (A u) P :=
    integrable_of_abs_le (((hm.stronglyAdapted u).mono (F.le u)).measurable.pow_const 2) (B := K^2) (fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq.2 (by simpa [abs_of_nonneg hK] using hM u ω))
  have hsq : IsSqMart F P M A := ⟨hm,by simp only [A,sub_self]; exact martingale_const F P (0 : ℝ),fun u =>
    MemLp.of_bound ((hm.stronglyAdapted u).mono (F.le u)).aestronglyMeasurable K (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hM u ω)⟩
  let u := grid s t n
  let Y (i : ℕ) (ω : Ω) := D (u i) ω * (M (u (i+1)) ω - M (u i) ω)
  have hY (i : ℕ) : MemLp (Y i) 2 P := memLp_bdd_mul (hd _) (hD _) ((hsq.memLp _).sub (hsq.memLp _))
  have hi (i j : ℕ) : Integrable (fun ω => Y i ω*Y j ω) P := (hY i).integrable_mul (hY j)
  have horth (i j : ℕ) (hij : i ≠ j) : ∫ ω, Y i ω*Y j ω ∂P = 0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · have hle : u (i+1) ≤ u j := grid_mono n h
      have he := hsq.integral_pair_of_le hA (grid_mono n (Nat.le_succ i)) (grid_mono n (Nat.le_succ j)) (grid_mono n h.le)
        (hd (u i)) (hd (u j)) (hD (u i)) (hD (u j))
      rw [max_eq_left ((min_le_left _ _).trans hle)] at he
      simp only [u,sub_self,mul_zero,integral_zero] at he
      have eq : (fun ω => Y i ω*Y j ω) = fun ω => D (u i) ω*D (u j) ω*(M (u (i+1)) ω-M (u i) ω)*(M (u (j+1)) ω-M (u j) ω) := by
        funext ω; dsimp [Y]; ring
      rw [eq,he]
    · have hle : u (j+1) ≤ u i := grid_mono n h
      have he := hsq.integral_pair_of_le hA (grid_mono n (Nat.le_succ j)) (grid_mono n (Nat.le_succ i)) (grid_mono n h.le)
        (hd (u j)) (hd (u i)) (hD (u j)) (hD (u i))
      rw [max_eq_left ((min_le_left _ _).trans hle)] at he
      simp only [u,sub_self,mul_zero,integral_zero] at he
      have eq : (fun ω => Y i ω*Y j ω) = fun ω => D (u j) ω*D (u i) ω*(M (u (j+1)) ω-M (u j) ω)*(M (u (i+1)) ω-M (u i) ω) := by
        funext ω; dsimp [Y]; ring
      rw [eq,he]
  have hdiag (i : ℕ) : ∫ ω, Y i ω*Y i ω ∂P ≤ L^2*((∫ ω, A (u (i+1)) ω ∂P) - ∫ ω, A (u i) ω ∂P) := by
    have hs := hsq.integral_mul_sq_incr hA (s := u i) (t := u (i+1)) (grid_mono n (Nat.le_succ i)) (Y := fun _ => 1) stronglyMeasurable_const
      (C := 1) (by simp)
    simp only [one_mul] at hs
    have hInc : Integrable (fun ω => (M (u (i+1)) ω-M (u i) ω)^2) P := ((hsq.memLp (u (i+1))).sub (hsq.memLp (u i))).integrable_sq
    have hAdiff : Integrable (fun ω => A (u (i+1)) ω-A (u i) ω) P := (hA _).sub (hA _)
    rw [integral_sub hInc hAdiff,sub_eq_zero,integral_sub (hA _) (hA _)] at hs
    rw [← hs,← integral_const_mul]
    apply integral_mono (hi i i) (hInc.const_mul _)
    intro ω
    simp only [Y,← sq, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (by simpa [abs_of_nonneg hL] using hD (u i) ω)) (sq_nonneg _)
  have hdiagSum : ∫ ω, trade M D s t n ω ^ 2 ∂P = ∑ i ∈ range n, ∫ ω, Y i ω*Y i ω ∂P := by
    change ∫ ω, (∑ i ∈ range n, Y i ω)^2 ∂P = _
    simp only [sq,sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine sum_congr rfl fun i hii => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact sum_eq_single_of_mem i hii fun j _ hji => horth i j hji.symm
  rw [hdiagSum]
  refine (sum_le_sum fun i _ => hdiag i).trans ?_
  rw [← mul_sum, sum_range_sub (fun i => ∫ ω, A (u i) ω ∂P) n]
  have hAt : ∫ ω, A (u n) ω ∂P ≤ K^2 := by
    calc
      _ ≤ ∫ _ : Ω, K^2 ∂P := integral_mono (hA _) (integrable_const _) fun ω => sq_le_sq.2 (by simpa [abs_of_nonneg hK] using hM (u n) ω)
      _ = _ := by simp
  have hAs : 0 ≤ ∫ ω, A (u 0) ω ∂P := integral_nonneg fun ω => sq_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.integral_trade_sq_le

/-! The Taylor remainder converges in probability even when the cubic
coefficient and total-variation bounds depend on the sample. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M Q D H G : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

theorem trade_measurable (hm : StronglyAdapted 𝓕 M) (hd : StronglyAdapted 𝓕 D) (n : ℕ) :
    Measurable (trade M D s t n) := by
  have hM (u) := ((hm u).mono (𝓕.le u)).measurable
  have hD (u) := ((hd u).mono (𝓕.le u)).measurable
  unfold trade
  exact Finset.measurable_sum _ fun i _ => (hD _).mul ((hM _).sub (hM _))

theorem trade_error_in_measure {α : ℝ → Ω → ℝ} {K : ℝ}
    (hm : Martingale M 𝓕 P) (hk : ∀ t ω, |M t ω| ≤ K) (hc : ∀ ω, Continuous (M · ω))
    (hQ : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω)
    (hq : Martingale Q 𝓕 P) (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω)) (hd : StronglyAdapted 𝓕 D)
    (hh : StronglyAdapted 𝓕 H) (hg : StronglyAdapted 𝓕 G) (hst : s ≤ t)
    (h : ∀ᵐ ω ∂P, ∃ C B, 0 ≤ C ∧ 0 ≤ B ∧ ControlledTrades M Q D H G C B ω) :
    TendstoInMeasure P (fun n ω => G t ω-G s ω-(trade M D s t n ω+trade Q H s t n ω))
      atTop (fun _ => 0) := by
  let E := fun n ω => G t ω-G s ω-(trade M D s t n ω+trade Q H s t n ω)
  let U := cubeSum (fun _ : Unit => M) s t ()
  have hUn (n ω) : 0 ≤ U n ω := Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) _
  obtain ⟨hi,hl⟩ := scalar_cube hm hk hc (hQ ▸ hq) hα0 hαK hαm hst 1
  simp only [one_mul] at hi hl
  have hu : TendstoInMeasure P U atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (fun n => (hi n).aestronglyMeasurable)
      aestronglyMeasurable_const ?_
    have ht := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr fun n => ?_
    rw [show (fun _ : Ω => (0:ℝ)) = 0 from rfl,sub_zero,eLpNorm_one_eq_lintegral_enorm,ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hUn n))]
    congr 1
    funext ω
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hUn n ω)]
  have he (n) : Measurable (E n) :=
    (((hg t).mono (𝓕.le t)).measurable.sub ((hg s).mono (𝓕.le s)).measurable).sub
      ((trade_measurable hm.stronglyAdapted hd n).add (trade_measurable hq.stronglyAdapted hh n))
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => (he n).aestronglyMeasurable)).2 ?_
  intro ns hns
  obtain ⟨r,hr,hr'⟩ := (hu.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r,hr,?_⟩
  filter_upwards [hr',h] with ω hw hω
  obtain ⟨C,B,hC,hB,hω⟩ := hω
  have hp := grid_trade_limit hB hst hω
  have hlim := hw.const_mul C
  rw [mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine tendsto_order.2 ⟨fun y hy => Eventually.of_forall fun i => hy.trans_le (norm_nonneg _),?_⟩
  intro e he
  filter_upwards [(hns.tendsto_atTop.comp hr.tendsto_atTop).eventually (hp (e/2) (half_pos he)),
    hlim.eventually (gt_mem_nhds (half_pos he))] with i hi' hj
  rw [Real.norm_eq_abs]
  change |E (ns (r i)) ω| < e
  dsimp [E] at hi' ⊢
  change C * U (ns (r i)) ω < e/2 at hj
  change |G t ω-G s ω-(trade M D s t (ns (r i)) ω+trade Q H s t (ns (r i)) ω)| ≤ C * U (ns (r i)) ω + e/2 at hi'
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.trade_error_in_measure

/-! A uniformly square-integrable error which converges to zero in
probability has vanishing expected absolute error. The estimate uses
an explicit bounded region and quadratic tail bound. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_abs_tendsto_zero_of_sq_bound {f : ℕ → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) P)
    (hsq : ∀ n, Integrable (fun ω => f n ω ^ 2) P)
    (hb : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ K)
    (hconv : TendstoInMeasure P f atTop (fun _ => 0)) :
    Tendsto (fun n => ∫ ω, |f n ω| ∂P) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall (fun n => hx.trans_le (integral_nonneg (fun ω => abs_nonneg _))),?_⟩
  intro δ hδ
  let e := δ/3
  let M := 3*(K+1)/δ
  have he : 0 < e := by dsimp [e]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let S (n : ℕ) := {ω | e ≤ |f n ω|}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const (continuous_abs.measurable.comp (hm n))
  have hμ : Tendsto (fun n => P.real (S n)) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_measureReal_norm.1 hconv) e he
    simpa only [Pi.sub_apply,sub_zero,Real.norm_eq_abs,S] using h
  have hμM := hμ.const_mul M
  rw [mul_zero] at hμM
  filter_upwards [hμM.eventually (gt_mem_nhds he)] with n hn
  have hp (ω : Ω) : |f n ω| ≤ e+(S n).indicator (fun _ => M) ω+f n ω^2/M := by
    by_cases h : ω ∈ S n
    · rw [indicator_of_mem h]
      by_cases h' : |f n ω| ≤ M
      · exact h'.trans (by linarith [div_nonneg (sq_nonneg (f n ω)) hM.le])
      · have hh : M ≤ |f n ω| := (lt_of_not_ge h').le
        have hle : |f n ω| ≤ f n ω^2/M := (le_div_iff₀ hM).2 (by
          rw [← sq_abs]; nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (f n ω))])
        linarith
    · rw [indicator_of_notMem h]
      have he' : |f n ω| < e := lt_of_not_ge h
      linarith [div_nonneg (sq_nonneg (f n ω)) hM.le]
  have hI₁ : Integrable (fun _ : Ω => e) P := integrable_const e
  have hI₂ : Integrable ((S n).indicator (fun _ : Ω => M)) P := (integrable_const M).indicator (hS n)
  have hI := hI₁.add hI₂
  have hle : (∫ ω, |f n ω| ∂P) ≤ e+M*P.real (S n)+(∫ ω, f n ω^2 ∂P)/M := by
    calc
      _ ≤ ∫ ω, e+(S n).indicator (fun _ => M: Ω → ℝ) ω+f n ω^2/M ∂P :=
        integral_mono (hi n).abs (hI.add ((hsq n).div_const M)) hp
      _ = (∫ ω, e+(S n).indicator (fun _ => M: Ω → ℝ) ω ∂P)+∫ ω, f n ω^2/M ∂P :=
        integral_add hI ((hsq n).div_const M)
      _ = ((∫ _ : Ω, e ∂P)+∫ ω, (S n).indicator (fun _ => M) ω ∂P)+(∫ ω, f n ω^2 ∂P)/M := by
        rw [integral_add hI₁ hI₂]
        simp only [integral_div]
      _ = _ := by
        rw [integral_indicator (hS n),setIntegral_const,integral_const]
        simp [smul_eq_mul,mul_comm]
  have hKM : K/M < e := by
    apply (div_lt_iff₀ hM).2
    have hME : e*M = K+1 := by dsimp [e,M]; field_simp
    linarith
  have h := div_le_div_of_nonneg_right (hb n) hM.le
  dsimp [e] at he hKM hn hle
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.integral_abs_tendsto_zero_of_sq_bound

/-! Bounded stopped observables admit random pathwise Taylor constants.
Predictable trades have uniform second moments, which turns the
pathwise identification in probability into martingale identities. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open Semimart N2_2Ito
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M Q D H G : ℝ≥0 → Ω → ℝ}

theorem trade_memLp {s t : ℝ≥0} {K L : ℝ} (hm : Martingale M 𝓕 P)
    (hM : ∀ u ω, |M u ω| ≤ K) (hd : StronglyAdapted 𝓕 D) (hD : ∀ u ω, |D u ω| ≤ L)
    (n : ℕ) : MemLp (trade M D s t n) 2 P := by
  let u := grid s t n
  have hm' (r) : MemLp (M r) 2 P :=
    MemLp.of_bound ((hm.stronglyAdapted r).mono (𝓕.le r)).aestronglyMeasurable K
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hM r ω)
  exact memLp_finsetSum _ fun i _ => memLp_bdd_mul (hd (u i)) (hD (u i))
    ((hm' (u (i+1))).sub (hm' (u i)))

set_option maxHeartbeats 500000 in
theorem martingale_of_pathwise_trades {α : ℝ → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hm : Martingale M 𝓕 P) (hk : ∀ t ω, |M t ω| ≤ K)
    (hc : ∀ ω, Continuous (M · ω))
    (hQ : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω)
    (hq : Martingale Q 𝓕 P) (hqK : ∀ t ω, |Q t ω| ≤ K)
    (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω)) (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hg : StronglyAdapted 𝓕 G) (hgK : ∀ t ω, |G t ω| ≤ K)
    (h : ∀ᵐ ω ∂P, ∃ C B, 0 ≤ C ∧ 0 ≤ B ∧ ControlledTrades M Q D H G C B ω) :
    Martingale G 𝓕 P := by
  have hgLp (u) : MemLp (G u) 2 P := MemLp.of_bound ((hg u).mono (𝓕.le u)).aestronglyMeasurable K
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hgK u ω)
  have hi (u) : Integrable (G u) P := (hgLp u).integrable (by norm_num)
  refine martingale_iff_setIntegral_eq.2 ⟨hg,hi,?_⟩
  intro s t hst A hA
  let U := trade M D s t
  let V := trade Q H s t
  let Z := fun ω => G t ω-G s ω
  let E := fun n ω => Z ω-(U n ω+V n ω)
  have hU (n) : MemLp (U n) 2 P := trade_memLp hm hk hd hdK n
  have hV (n) : MemLp (V n) 2 P := trade_memLp hq hqK hh hhK n
  have hZ : MemLp Z 2 P := (hgLp t).sub (hgLp s)
  have hE (n) : MemLp (E n) 2 P := hZ.sub ((hU n).add (hV n))
  have he (n) : Measurable (E n) :=
    (((hg t).mono (𝓕.le t)).measurable.sub ((hg s).mono (𝓕.le s)).measurable).sub
      ((trade_measurable hm.stronglyAdapted hd n).add (trade_measurable hq.stronglyAdapted hh n))
  have hsq (n) : Integrable (fun ω => E n ω^2) P := (hE n).integrable_sq
  have hb (n) : ∫ ω, E n ω^2 ∂P ≤ 3*((2*K)^2+2*K^2*K^2) := by
    have h₁ : ∫ ω, Z ω^2 ∂P ≤ (2*K)^2 := by
      calc
        _ ≤ ∫ _ : Ω, (2*K)^2 ∂P := integral_mono hZ.integrable_sq (integrable_const _) fun ω =>
          sq_le_sq.2 (by rw [abs_of_nonneg (by positivity : 0 ≤ 2*K),two_mul]; exact (abs_sub _ _).trans (add_le_add (hgK t ω) (hgK s ω)))
        _ = _ := by simp
    have h₂ : ∫ ω, U n ω^2 ∂P ≤ K^2*K^2 := integral_trade_sq_le (s := s) (t := t) hK hK hm hk hd hdK n
    have h₃ : ∫ ω, V n ω^2 ∂P ≤ K^2*K^2 := integral_trade_sq_le (s := s) (t := t) hK hK hq hqK hh hhK n
    have hI := hZ.integrable_sq.add ((hU n).integrable_sq.add (hV n).integrable_sq)
    calc
      _ ≤ ∫ ω, 3*(Z ω^2+(U n ω^2+V n ω^2)) ∂P := integral_mono (hsq n) (hI.const_mul _) (fun ω => by
        dsimp [E]
        nlinarith [sq_nonneg (Z ω+U n ω),sq_nonneg (Z ω+V n ω),sq_nonneg (U n ω-V n ω)])
      _ = 3*((∫ ω, Z ω^2 ∂P)+((∫ ω, U n ω^2 ∂P)+∫ ω, V n ω^2 ∂P)) := by
        rw [integral_const_mul]
        congr 1
        calc
          _ = (∫ ω, Z ω^2 ∂P)+∫ ω, U n ω^2+V n ω^2 ∂P :=
            integral_add hZ.integrable_sq ((hU n).integrable_sq.add (hV n).integrable_sq)
          _ = _ := by rw [integral_add (hU n).integrable_sq (hV n).integrable_sq]
      _ ≤ _ := by linarith
  have hconv := trade_error_in_measure hm hk hc hQ hq hα0 hαK hαm hd hh hg hst h
  have hl := integral_abs_tendsto_zero_of_sq_bound (K := 3*((2*K)^2+2*K^2*K^2))
    (by positivity) he (fun n => (hE n).integrable (by norm_num)) hsq hb hconv
  let ξ := A.indicator (fun _ => (1:ℝ))
  have hξ : StronglyMeasurable[𝓕 s] ξ := (measurable_const.indicator hA).stronglyMeasurable
  have hξb : ∀ ω, |ξ ω| ≤ 1 := by
    intro ω
    by_cases h : ω ∈ A <;> simp [ξ,h]
  have hu (n) := trade_zero hm hd hdK hst hξ hξb n
  have hv (n) := trade_zero hq hh hhK hst hξ hξb n
  let F := fun ω => ξ ω*Z ω
  have hf : Integrable F P :=
    ((hi t).sub (hi s)).bdd_mul (hξ.mono (𝓕.le s)).aestronglyMeasurable (.of_forall hξb)
  have hz : |∫ ω, F ω ∂P| ≤ 0 := by
    apply ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    have hEq : (∫ ω, F ω ∂P) = ∫ ω, F ω-(ξ ω*U n ω+ξ ω*V n ω) ∂P := by
      symm
      calc
        _ = (∫ ω, F ω ∂P)-∫ ω, ξ ω*U n ω+ξ ω*V n ω ∂P :=
          integral_sub hf ((hu n).1.add (hv n).1)
        _ = (∫ ω, F ω ∂P)-((∫ ω, ξ ω*U n ω ∂P)+∫ ω, ξ ω*V n ω ∂P) := by
          rw [integral_add (hu n).1 (hv n).1]
        _ = _ := by
          change _ - ((∫ ω, ξ ω*trade M D s t n ω ∂P)+(∫ ω, ξ ω*trade Q H s t n ω ∂P)) = _
          rw [(hu n).2,(hv n).2,zero_add,sub_zero]
    rw [hEq]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hf.sub ((hu n).1.add (hv n).1)).abs ((hE n).integrable (by norm_num)).abs fun ω => ?_)
    dsimp [F,E]
    rw [← mul_add,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hξb ω)
  have hz' := abs_nonpos_iff.mp hz
  have heq : F = A.indicator Z := by
    funext ω
    by_cases h : ω ∈ A <;> simp [F,ξ,h]
  rw [heq,integral_indicator (𝓕.le s A hA)] at hz'
  change (∫ ω in A, G t ω-G s ω ∂P) = 0 at hz'
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn,sub_eq_zero] at hz'
  exact hz'.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.martingale_of_pathwise_trades

/-! The image martingale and its bracket require only local Taylor
bounds with finite sample-dependent constants on the stopped chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B G D H I : ℝ≥0 → Ω → ℝ} {K : ℝ} {σ : Ω → ℝ≥0}

set_option maxHeartbeats 500000 in
theorem stopped_local_chart_pair (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hk : 1 ≤ K) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (hb : ∀ t ω, |B (min t (σ ω)) ω| ≤ K)
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hg : StronglyAdapted 𝓕 G) (hi : StronglyAdapted 𝓕 I)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hgK : ∀ t ω, |G t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hgc : ∀ ω, Continuous (G · ω)) (hdc : ∀ ω, Continuous (D · ω))
    (hgσ : ∀ t ω, G (min t (σ ω)) ω = G t ω)
    (hdσ : ∀ t ω, D (min t (σ ω)) ω = D t ω)
    (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hI : ∀ ω, ∀ t ≤ σ ω, I t ω = ∫ u in (0 : ℝ)..t, D u.toNNReal ω ^ 2)
    (hp : ∀ᵐ ω ∂P, ∃ C J, 0 ≤ C ∧ 0 ≤ J ∧
      ControlledTrades (fun t ω => B (min t (σ ω)) ω)
        (fun t ω => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω)))
        (fun t ω => D t ω - 2*H t ω*B (min t (σ ω)) ω) H G C J ω) :
    Martingale G 𝓕 P ∧ Martingale (fun t ω => G t ω ^ 2 - I t ω) 𝓕 P := by
  haveI := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let M := fun t ω => B (min t (σ ω)) ω
  let Q := fun t ω => M t ω ^ 2 - ↑(min t (σ ω))
  let α := fun u ω => cut (σ ω) (fun _ => 1) u
  let F := fun t ω => D t ω - 2*H t ω*M t ω
  have hm : Martingale M 𝓕 P := (stopped_driver_pair hB hBc hσ).1
  have hq : Martingale Q 𝓕 P := (stopped_driver_pair hB hBc hσ).2
  have hmc : ∀ ω, Continuous (M · ω) := fun ω =>
    (hBc ω).comp (continuous_id.min continuous_const)
  have he : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω := by
    funext t ω
    simp only [Q, α, integral_stopped_unit]
  have hα0 : ∀ u ω, 0 ≤ α u ω := by
    intro u ω
    unfold α cut
    split <;> norm_num
  have hαK : ∀ u ω, α u ω ≤ K := by
    intro u ω
    unfold α cut
    split
    · exact hk
    · exact zero_le_one.trans hk
  have hαm : ∀ ω, Measurable (α · ω) := fun ω => measurable_cut measurable_const
  have hK := zero_le_one.trans hk
  have hqK (t ω) : |Q t ω| ≤ K^2+K := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb t ω) _
    · rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact (NNReal.coe_le_coe.2 (min_le_right _ _)).trans (hσK ω)
  have hf : StronglyAdapted 𝓕 F := fun t =>
    (hd t).sub ((stronglyMeasurable_const.mul (hh t)).mul (hm.stronglyAdapted t))
  have hfK (t ω) : |F t ω| ≤ K+2*K*K := by
    refine (abs_sub _ _).trans (add_le_add (hdK t ω) ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hhK t ω) (by norm_num)) (hb t ω)
      (abs_nonneg _) (by positivity)
  obtain ⟨ha₁,ha₂,ha₃⟩ := square_adapted hm.stronglyAdapted hd hg hh hi
  obtain ⟨b₁,b₂,b₃⟩ := square_bounds hK hb hdK hgK hhK hiK
  let L := K+(K^2+K)+(K+2*K*K)+(2*K*(K+2*K*K)+2*K*K^2)+(2*K*K+K^2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hKL : K ≤ L := by dsimp [L]; nlinarith
  have hqL : K^2+K ≤ L := by dsimp [L]; nlinarith
  have hfL : K+2*K*K ≤ L := by dsimp [L]; nlinarith
  have hb₁ : 2*K*(K+2*K*K)+2*K*K^2 ≤ L := by dsimp [L]; nlinarith
  have hb₂ : 2*K*K+K^2 ≤ L := by dsimp [L]; nlinarith
  refine ⟨martingale_of_pathwise_trades hL hm (fun t ω => (hb t ω).trans hKL) hmc
    he hq (fun t ω => (hqK t ω).trans hqL) hα0 (fun u ω => (hαK u ω).trans hKL)
    hαm hf hh (fun t ω => (hfK t ω).trans hfL) (fun t ω => (hhK t ω).trans hKL)
    hg (fun t ω => (hgK t ω).trans hKL) hp,?_⟩
  refine martingale_of_pathwise_trades hL hm (fun t ω => (hb t ω).trans hKL) hmc
    he hq (fun t ω => (hqK t ω).trans hqL) hα0 (fun u ω => (hαK u ω).trans hKL)
    hαm ha₁ ha₂ (fun t ω => (b₁ t ω).trans hb₁) (fun t ω => (b₂ t ω).trans hb₂)
    ha₃ (fun t ω => (b₃ t ω).trans hqL) ?_
  filter_upwards [hp] with ω hω
  obtain ⟨C,J,hC,hJ,htr⟩ := hω
  have hM := uniform_of_frozen (r := σ ω) (hmc ω) (fun t => by simp [M,min_assoc])
  have hG := uniform_of_frozen (hgc ω) (hgσ · ω)
  have hD := uniform_of_frozen ((hdc ω).pow 2) (fun t => congrArg (fun x : ℝ => x^2) (hdσ t ω))
  have hI' := square_clock_stopped (hσK ω) (hdc ω) (hdK · ω) (hiσ · ω) (hI ω)
  let E := 2*K*C+K+J
  exact ⟨2*K*C+E*(2*K+2*K*E),squareCost K E (J+2*K+2*K^2),
    by dsimp [E]; positivity,by unfold squareCost E; positivity,
    square_trades hK hC hJ (hb · ω) (hgK · ω) (hdK · ω) (hhK · ω)
      hM hG hD (fun t => congrFun (congrFun he t) ω) hI' htr⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.stopped_local_chart_pair

/-! The image driver is Brownian after the chart capacity change
when finite local pathwise Taylor estimates hold. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B G D H I : ℝ≥0 → Ω → ℝ} {K c : ℝ} {σ : Ω → ℝ≥0}

theorem moving_local_chart_representation (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hk : 1 ≤ K) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (hb : ∀ t ω, |B (min t (σ ω)) ω| ≤ K)
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hg : StronglyAdapted 𝓕 G) (hi : StronglyAdapted 𝓕 I)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hgK : ∀ t ω, |G t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hgc : ∀ ω, Continuous (G · ω)) (hdc : ∀ ω, Continuous (D · ω))
    (hgσ : ∀ t ω, G (min t (σ ω)) ω = G t ω)
    (hdσ : ∀ t ω, D (min t (σ ω)) ω = D t ω)
    (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hI : ∀ ω, ∀ t ≤ σ ω, I t ω = ∫ u in (0 : ℝ)..t, D u.toNNReal ω ^ 2)
    (hp : ∀ᵐ ω ∂P, ∃ C J, 0 ≤ C ∧ 0 ≤ J ∧
      ControlledTrades (fun t ω => B (min t (σ ω)) ω)
        (fun t ω => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω)))
        (fun t ω => D t ω - 2*H t ω*B (min t (σ ω)) ω) H G C J ω)
    (hg0 : ∀ ω, G 0 ω = 0) (hic : ∀ ω, Continuous (I · ω))
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hs : ∀ ω, ∀ t ≤ σ ω, c ≤ D t ω ^ 2 ∧ D t ω ^ 2 ≤ K) :
    let C := fun ω (t : ℝ≥0) => I t ω + ((t : ℝ) - ↑(min t (σ ω)))
    ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock C u))
      (hmono : ∀ u v, u ≤ v → ∀ ω, invClock C u ω ≤ invClock C v ω)
      (W : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) W P ∧
      (∀ ω, Continuous (W · ω)) ∧ (∀ ω, ∀ t ≤ σ ω, W (I t ω).toNNReal ω = G t ω) := by
  have hm := stopped_local_chart_pair hB hBc hσ hk hσK hb hd hh hg hi hdK hhK hgK hiK
    hgc hdc hgσ hdσ hiσ hI hp
  have hspeed (ω : Ω) := live_clock_speeds (hdc ω) (hI ω) (hs ω)
  have hi0 (ω : Ω) : I 0 ω = 0 := by rw [hI ω 0 (bot_le)];simp
  exact stopped_chart_brownian hB hBc hσ hm.1 hm.2 hgc hic hi hgσ hiσ hgK hiK hb hσK
    hg0 hi0 hc0 hc1 (zero_le_one.trans hk)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).1)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).2)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.moving_local_chart_representation
