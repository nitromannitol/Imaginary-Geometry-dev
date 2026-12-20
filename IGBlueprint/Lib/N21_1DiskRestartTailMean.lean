import IGBlueprint.Lib.N21_1RestartTailBound
import IGBlueprint.Lib.N21_1DiskRestartRandomIntegrand
import IGBlueprint.Lib.N21_1RestartProbabilityLimit
import IGBlueprint.Lib.N21_1DiskMeanVersion
import IGBlueprint.Lib.N21_1DiskRestartTestBound

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- A signed disk Green energy satisfies the elementary square bound. -/
theorem disk_greenCov_sub_bound (x y : DiskTest) :
    greenCov D (x-y : DiskTest) (x-y : DiskTest) ≤ 2*greenCov D x x+2*greenCov D y y := by
  have hx := disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl (x+y : DiskTest)
  rw [disk_greenCov_add_left RadGen.isOpen_D subset_rfl] at hx
  simp only [disk_greenCov_add_right RadGen.isOpen_D subset_rfl] at hx
  rw [show (x-y:DiskTest)=x+(-1:ℝ) • y by simp [sub_eq_add_neg]]
  rw [disk_greenCov_add_left RadGen.isOpen_D subset_rfl,disk_greenCov_smul_left RadGen.isOpen_D subset_rfl]
  simp only [disk_greenCov_add_right RadGen.isOpen_D subset_rfl,disk_greenCov_smul_right RadGen.isOpen_D subset_rfl]
  linarith

/-- The stochastic sum retaining only increments after the record stop. -/
def diskRestartTail {Ω : Type} (N : ℕ) (X : Ω → Radial) (Y : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0)
    (ψ : Ω → DiskTest) (n : ℕ) (ω : Ω) : ℝ :=
  predSum Y (fun ω => diskIntegrand N X (ψ ω) ω) n ω-
    predSum (fun t ω => Y (min t (T ω)) ω) (fun ω => diskIntegrand N X (ψ ω) ω) n ω

/-- The difference of two random-test tail sums equals the tail sum of
their difference, using the actual tested Poisson linearity. -/
theorem diskRestartTail_sub {Ω : Type} [MeasurableSpace Ω] {N : ℕ} {X : Ω → Radial}
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (Y : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) (ψ χ : Ω → DiskTest) (n : ℕ) (ω : Ω) :
    diskRestartTail N X Y T ψ n ω-diskRestartTail N X Y T χ n ω=
      diskRestartTail N X Y T (fun ω => ψ ω-χ ω) n ω := by
  have he (Z : ℝ≥0 → Ω → ℝ) : predSum Z (fun ω => diskIntegrand N X (ψ ω) ω) n ω=
      predSum Z (fun ω => diskIntegrand N X (ψ ω-χ ω) ω) n ω+predSum Z (fun ω => diskIntegrand N X (χ ω) ω) n ω := by
    have h := congrFun (disk_predSum_add hc hInt Z (ψ ω-χ ω) (χ ω) n) ω
    rw [sub_add_cancel] at h
    exact h
  unfold diskRestartTail
  rw [he Y,he (fun t ω => Y (min t (T ω)) ω)]
  ring

theorem diskRestartTail_energy_le {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Radial} (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (hG : MeasurableSet[F 0] {ω | radialValidityEvent a.data.length (X ω)})
    {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hY : IsSqMart F P Y (clockA τ)) (hτ : Measurable τ)
    (hYc : ∀ ω,Continuous (Y · ω)) {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    (hInt : ∀ ω φ,MemLp (diskIntegrand a.data.length X φ ω) 2 (volume.restrict (Ioi 0)))
    (hE : ∀ ω φ,∫ u in Ioi 0,diskIntegrand a.data.length X φ ω u^2 ≤ greenCov D φ φ)
    {χ : Ω → DiskTest} (hχ : ∀ z,Measurable[hT.measurableSpace] (fun ω => χ ω z))
    {K : ℝ} (hχK : ∀ ω,greenCov D (χ ω) (χ ω) ≤ K) {H : Ω → ℝ} (hHi : Integrable H P)
    (hχH : ∀ᵐ ω ∂P,greenCov D (χ ω) (χ ω) ≤ H ω) (n : ℕ) :
    MemLp (diskRestartTail a.data.length X Y T χ n) 2 P ∧
      (∫ ω,(diskRestartTail a.data.length X Y T χ n ω)^2 ∂P) ≤ ∫ ω,H ω ∂P := by
  exact restartTailSum_energy_le hY hτ hYc hT hHi (fun ω => hInt ω (χ ω)) (fun ω => (hE ω _).trans (hχK ω))
    (measurable_restartIntegrand_coef had hc a hG hT hχ) (hχH.mono fun ω h => (hE ω _).trans h) n

/-- A random smooth test chosen at the record stop reads the difference
of the terminal and stopped distribution means. The result follows from
countable approximants and the uniform stopped-tail energy bound. -/
theorem ae_diskRestartTail_mean {Ω ι : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Radial} (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (hG : MeasurableSet[F 0] {ω | radialValidityEvent a.data.length (X ω)})
    {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hY : IsSqMart F P Y (clockA τ)) (hτ : Measurable τ)
    (hYc : ∀ ω,Continuous (Y · ω)) {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    (hInt : ∀ ω φ,MemLp (diskIntegrand a.data.length X φ ω) 2 (volume.restrict (Ioi 0)))
    (hE : ∀ ω φ,∫ u in Ioi 0,diskIntegrand a.data.length X φ ω u^2 ≤ greenCov D φ φ)
    {ψ : Ω → DiskTest} (hψ : ∀ z,Measurable[hT.measurableSpace] (fun ω => ψ ω z)) {K : ℝ} (hK : 0 ≤ K)
    (hψK : ∀ ω,greenCov D (ψ ω) (ψ ω) ≤ K)
    (d : ι → DiskTest) (A : ℕ → Ω → ι) (hA : ∀ m,Measurable[hT.measurableSpace] (A m))
    (hAK : ∀ m ω,greenCov D (d (A m ω)) (d (A m ω)) ≤ K)
    (hApprox : ∀ ω,Tendsto (fun m => d (A m ω)) atTop (𝓝 (ψ ω)))
    {R : Ω → DiskField} {L : Ω → ℝ}
    (hLim : TendstoInMeasure P (diskRestartTail a.data.length X Y T ψ) atTop L)
    (hFixed : ∀ φ,TendstoInMeasure P (diskRestartTail a.data.length X Y T (fun _ => φ)) atTop (fun ω => R ω φ)) :
    L=ᵐ[P] fun ω => R ω (ψ ω) := by
  let N := a.data.length
  let ψm (m : ℕ) (ω : Ω) := d (A m ω)
  let V (m : ℕ) (ω : Ω) := greenCov D (ψ ω-ψm m ω : DiskTest) (ψ ω-ψm m ω : DiskTest)
  have hAm (m : ℕ) : Measurable (A m) := (hA m).mono hT.measurableSpace_le le_rfl
  have hψm (m : ℕ) (z : ℂ) : Measurable[hT.measurableSpace] (fun ω => ψm m ω z) :=
    (measurable_of_countable (fun i => d i z)).comp (hA m)
  have hV (m : ℕ) : Measurable (V m) := by
    refine measurable_diskTestEnergy (ψ := fun ω => ψ ω-ψm m ω) ?_
    intro z
    exact ((hψ z).mono hT.measurableSpace_le le_rfl).sub ((hψm m z).mono hT.measurableSpace_le le_rfl)
  have hV0 (m : ℕ) (ω : Ω) : 0 ≤ V m ω := disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl _
  have hVK (m : ℕ) (ω : Ω) : V m ω ≤ 4*K := by
    exact (disk_greenCov_sub_bound (ψ ω) (ψm m ω)).trans (by linarith [hψK ω,hAK m ω])
  have hVi (m : ℕ) : Integrable (V m) P := integrable_const (4*K) |>.mono' (hV m).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hV0 m ω)]; exact hVK m ω)
  have hVl : Tendsto (fun m => ∫ ω,V m ω ∂P) atTop (𝓝 0) := by
    have hzero : greenCov D (0:DiskTest) (0:DiskTest)=0 := by
      simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0:DiskTest) (0:DiskTest)
    have hh : ∀ᵐ ω ∂P,Tendsto (fun m => V m ω) atTop (𝓝 (0:ℝ)) := ae_of_all _ fun ω => by
      have h := tendsto_disk_greenCov ((tendsto_const_nhds (x := ψ ω)).sub (hApprox ω))
      simpa only [V,ψm,sub_self,hzero] using h
    simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω => 4*K) (fun n => (hV n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hV0 n ω)];exact hVK n ω) hh
  have hTail {χ : Ω → DiskTest} (hχ : ∀ z,Measurable[hT.measurableSpace] (fun ω => χ ω z))
      {K' : ℝ} (hχK : ∀ ω,greenCov D (χ ω) (χ ω) ≤ K') {H : Ω → ℝ} (hHi : Integrable H P)
      (hχH : ∀ᵐ ω ∂P,greenCov D (χ ω) (χ ω) ≤ H ω) (n : ℕ) : MemLp (diskRestartTail N X Y T χ n) 2 P ∧
        (∫ ω,(diskRestartTail N X Y T χ n ω)^2 ∂P) ≤ ∫ ω,H ω ∂P :=
    diskRestartTail_energy_le had hc a hG hY hτ hYc hT hInt hE hχ hχK hHi hχH n
  have hF (n : ℕ) : MemLp (diskRestartTail N X Y T ψ n) 2 P :=
    (hTail hψ hψK (integrable_const K) (ae_of_all _ hψK) n).1
  have hG' (m n : ℕ) : MemLp (diskRestartTail N X Y T (ψm m) n) 2 P :=
    (hTail (hψm m) (hAK m) (integrable_const K) (ae_of_all _ (hAK m)) n).1
  have hLim' (m : ℕ) : TendstoInMeasure P (diskRestartTail N X Y T (ψm m)) atTop (fun ω => R ω (ψm m ω)) :=
    restart_tendstoInMeasure_select (P := P) (f := fun i => diskRestartTail N X Y T (fun _ => d i))
      (g := fun i ω => R ω (d i)) (hAm m) (fun i => hFixed (d i))
  refine restart_limit_eq_of_approx (P := P) (f := diskRestartTail N X Y T ψ) (g := fun m => diskRestartTail N X Y T (ψm m))
    (F := L) (M := fun ω => R ω (ψ ω)) (G := fun m ω => R ω (ψm m ω))
    (fun n => (hF n).aestronglyMeasurable) (fun m n => (hG' m n).aestronglyMeasurable) hLim hLim'
    (C := fun m => ENNReal.ofReal (Real.sqrt (∫ ω,V m ω ∂P))) ?_ ?_ ?_
  · simpa only [Function.comp_def,Real.sqrt_zero,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp hVl.sqrt
  · intro m n
    let χ (ω : Ω) := ψ ω-ψm m ω
    have hχ (z : ℂ) : Measurable[hT.measurableSpace] (fun ω => χ ω z) := (hψ z).sub (hψm m z)
    have hh := hTail hχ (hVK m) (hVi m) (ae_of_all _ fun ω => le_rfl) n
    have heq : diskRestartTail N X Y T ψ n-diskRestartTail N X Y T (ψm m) n=diskRestartTail N X Y T χ n :=
      funext (diskRestartTail_sub hc hInt Y T ψ (ψm m) n)
    rw [heq,eLpNorm_two_eq_sqrt hh.1]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hh.2)
  · exact ae_of_all _ fun ω => ((R ω).continuous.tendsto (ψ ω)).comp (hApprox ω)

end IGBlueprint.Lib.N21_1Pair
