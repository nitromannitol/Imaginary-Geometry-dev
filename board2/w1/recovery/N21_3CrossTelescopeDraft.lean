import IGBlueprint.Lib.N21_3Mixed
import IGBlueprint.Lib.N21_1PairTelescope
import IGBlueprint.Lib.N2_2Ito

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito Semimart

theorem setIntegral_mul_martingale_incr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {X C : ℝ≥0→Ω→ℝ}
    (hX : IsSqMart F P X C) {s t : ℝ≥0} (hst : s≤t) {A : Set Ω} (hA : MeasurableSet[F s] A)
    {Y : Ω→ℝ} (hYm : StronglyMeasurable[F s] Y) (hY : MemLp Y 2 P) :
    (∫ x in A,Y x*(X t x-X s x)∂P)=0 := by
  have h := hX.integral_mul_incr hst (hYm.indicator hA) (hY.indicator (F.le s A hA))
  rw [show (fun x=>A.indicator Y x*(X t x-X s x))=A.indicator (fun x=>Y x*(X t x-X s x)) from
    funext fun x=>by by_cases hx:x∈A <;> simp [hx],integral_indicator (F.le s A hA)] at h
  exact h

theorem mixed_product_increment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {M B U V : ℝ≥0→Ω→ℝ}
    (hM : IsSqMart F P M U) (hB : IsSqMart F P B V) {s t : ℝ≥0} (hst : s≤t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ x in A,M t x*B t x∂P)-(∫ x in A,M s x*B s x∂P)=
      ∫ x in A,(M t x-M s x)*(B t x-B s x)∂P := by
  have h1 := setIntegral_mul_martingale_incr hM hst hA (hB.mart.1 s) (hB.memLp s)
  have h2 := setIntegral_mul_martingale_incr hB hst hA (hM.mart.1 s) (hM.memLp s)
  have hMt := hM.memLp t
  have hMs := hM.memLp s
  have hBt := hB.memLp t
  have hBs := hB.memLp s
  have hi (u : ℝ≥0) : Integrable (fun x=>M u x*B u x) P := (hM.memLp u).integrable_mul (hB.memLp u)
  rw [← integral_sub (hi t).restrict (hi s).restrict]
  change (∫ x in A,M t x*B t x-M s x*B s x∂P)=_
  have he : (fun x=>M t x*B t x-M s x*B s x)=fun x=>
    (M t x-M s x)*(B t x-B s x)+B s x*(M t x-M s x)+M s x*(B t x-B s x) := funext fun x=>by ring
  have hi1 : Integrable (fun x=>(M t x-M s x)*(B t x-B s x)) P := (hMt.sub hMs).integrable_mul (hBt.sub hBs)
  have hi2 : Integrable (fun x=>B s x*(M t x-M s x)) P := hBs.integrable_mul (hMt.sub hMs)
  have hi3 : Integrable (fun x=>M s x*(B t x-B s x)) P := hMs.integrable_mul (hBt.sub hBs)
  have hi12 : Integrable (fun x=>(M t x-M s x)*(B t x-B s x)+B s x*(M t x-M s x)) P := hi1.add hi2
  rw [he,integral_add hi12.restrict hi3.restrict,integral_add hi1.restrict hi2.restrict]
  rw [h1,h2,add_zero,add_zero]

theorem martingale_of_cross_mesh {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {M B U V C : ℝ≥0→Ω→ℝ}
    (hM : IsSqMart F P M U) (hB : IsSqMart F P B V)
    (hC : StronglyAdapted F C) (hCi : ∀ t,Integrable (C t) P)
    {K : ℝ} (hK : 0≤K)
    (hStep : ∀ s t : ℝ≥0,s≤t → ∀ A : Set Ω,MeasurableSet[F s] A →
      |(∫ x in A,(M t x-M s x)*(B t x-B s x)∂P)-(∫ x in A,C t x-C s x∂P)|≤
      K*(Real.sqrt ((t:ℝ)-s))^3) :
    Martingale (fun t x=>M t x*B t x-C t x) F P := by
  refine martingale_iff_setIntegral_eq.2 ⟨fun t=>( (hM.mart.1 t).mul (hB.mart.1 t)).sub (hC t),
    fun t=>((hM.memLp t).integrable_mul (hB.memLp t)).sub (hCi t),?_⟩
  intro s t hst A hA
  let v (u : ℝ≥0) := ∫ x in A,M u x*B u x-C u x∂P
  have hDiff (a b : ℝ≥0) (hab : a≤b) (hsa : s≤a) :
      |v b-v a|≤K*(Real.sqrt ((b:ℝ)-a))^3 := by
    have hA' := F.mono hsa A hA
    dsimp [v]
    have hi (u : ℝ≥0) : Integrable (fun x=>M u x*B u x) P := (hM.memLp u).integrable_mul (hB.memLp u)
    rw [integral_sub (hi b).restrict (hCi b).restrict,integral_sub (hi a).restrict (hCi a).restrict]
    rw [show (∫ x in A,M b x*B b x∂P)-(∫ x in A,C b x∂P)-((∫ x in A,M a x*B a x∂P)-(∫ x in A,C a x∂P)) =
      ((∫ x in A,M b x*B b x∂P)-(∫ x in A,M a x*B a x∂P))-((∫ x in A,C b x∂P)-(∫ x in A,C a x∂P)) by ring,
      mixed_product_increment hM hB hab hA',← integral_sub (hCi b).restrict (hCi a).restrict]
    exact hStep _ _ hab _ hA'
  have hBound (n : ℕ) (hn : n≠0) : |v t-v s|≤ (n:ℝ)*(K*(Real.sqrt (((t:ℝ)-s)/n))^3) := by
    have h := N21_1Pair.abs_telescope_le (fun k=>v (grid s t n k)) n
    rw [grid_self hst hn,grid_zero] at h
    refine h.trans (?_ : _≤_)
    calc
      (∑ j ∈ Finset.range n,|v (grid s t n (j+1))-v (grid s t n j)|)
        ≤ ∑ j ∈ Finset.range n,K*(Real.sqrt (((t:ℝ)-s)/n))^3 := by
        refine Finset.sum_le_sum fun j hj=>?_
        have h' := hDiff _ _ (grid_mono n (Nat.le_succ _)) (grid_mem hst (Finset.mem_range.1 hj).le).1
        rwa [grid_sub hst] at h'
      _ = _ := by simp
  have hT : Tendsto (fun n : ℕ=>(n:ℝ)*(K*(Real.sqrt (((t:ℝ)-s)/n))^3)) atTop (𝓝 0) := by
    have hst' : (s:ℝ)≤t := NNReal.coe_le_coe.2 hst
    have h' : Tendsto (fun n : ℕ=>K*((t:ℝ)-s)*Real.sqrt (((t:ℝ)-s)/n)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat ((t:ℝ)-s))
      simpa [Function.comp_def] using h.const_mul (K*((t:ℝ)-s))
    apply h'.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [pow_succ,Real.sq_sqrt (div_nonneg (sub_nonneg.2 hst') (Nat.cast_nonneg n))]
    field_simp
  have h0 : |v t-v s|≤0 := ge_of_tendsto hT (by filter_upwards [eventually_ne_atTop 0] with n hn;exact hBound n hn)
  exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))).symm

end IGBlueprint.Lib.N21_3
