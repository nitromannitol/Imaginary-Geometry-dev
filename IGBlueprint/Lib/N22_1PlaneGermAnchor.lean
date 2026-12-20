import IGBlueprint.Lib.N22_1PinnedPlaneSplit
import LQGMetric.Field.MarkovGermVer3F

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.MarkovGerm LQGMetric.MarkovExt LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField}

/-- The logarithmic truncation germ argument works with a unit-mass
test anywhere in the observed collar. Compare its mean to the ring
mean used in the existing uniform truncation estimate. -/
theorem plane_germ_range_anchor (hh : IsNormalizedWPGFF h P) {V : Window} {ε : ℝ}
    (hε : 0<ε) (α : PlaneTest) (hα : mass α=1)
    (hαO : tsupport α⊆(nbhdO ε (points V)ᶜ : Set ℂ))
    (v : gradClosure (⊤ : Window) (zeroSpace (⊤ : Window)))
    (hv : ∀ u∈germSpan hh.1 (nbhdO ε (points V)ᶜ),⟪u,cmIso hh.1 ⊤ v⟫=0) :
    cmIso hh.1 ⊤ v∈Set.range (cmIso hh.1 V) := by
  let δ : ℝ := 1/4
  have hδ : 0<δ := by norm_num [δ]
  have hδ4 : δ≤1/4 := le_rfl
  obtain ⟨ζ, hζs, hζ01, hζsupp, hζ1, hζne⟩ := exists_ring_bump hδ hδ4
  have hζR : ∀ x, 2 < ‖x‖ → ζ x = 0 := fun x hx => by
    by_contra hne; have := (hζsupp x hne).2; dsimp [δ] at this; linarith
  have hζc := hasCompactSupport_of_ball2 hζR
  -- the density `ρ`
  set A := ∫ x, ζ x * ζ x with hA
  have hζ2i : Integrable fun x => ζ x * ζ x :=
    integrable_of_cs (hζs.continuous.mul hζs.continuous) hζc.mul_right
  have hApos : 0 < A := by
    refine (integral_pos_iff_support_of_nonneg (fun x => mul_self_nonneg (ζ x)) hζ2i).2 ?_
    have hopen : IsOpen (Function.support fun x => ζ x * ζ x) :=
      (hζs.continuous.mul hζs.continuous).isOpen_support
    exact hopen.measure_pos _ ⟨1, by simpa using hζne⟩
  set ρ : ℂ → ℝ := fun x => ζ x * ζ x / A with hρ
  have hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := (hζs.mul hζs).div_const A
  have hρc : HasCompactSupport ρ := hcs_of_vanish hζc fun x hx => by simp [ρ, hx]
  have hρ1 : ∫ x, ρ x = 1 := by
    simp only [ρ]; rw [integral_div]; exact div_self hApos.ne'
  have hcρ : ∀ g : ℂ → ℝ, ∫ y, g y * ρ y = zmean ζ g := fun g => by
    simp only [ρ, zmean]
    rw [← integral_div]; congr 1; funext y; ring
  -- the cutoffs
  set lam : ℕ → ℂ → ℝ := fun n => logInf ((n : ℝ) + 4) (((n : ℝ) + 4) ^ 2) with hlamdef
  have hr4 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 4 := fun n => by positivity
  have h2r : ∀ n : ℕ, 2 * ((n : ℝ) + 4) < ((n : ℝ) + 4) ^ 2 := fun n => by
    have : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hlam : ∀ n, lam n ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ) := fun n =>
    logInf_mem_zeroSpace (hr4 n) (h2r n)
  have hlam1 : ∀ (n : ℕ) (x : ℂ), ‖x‖ ≤ (n : ℝ) → lam n x = 1 := fun n x hx =>
    logInf_eq_one (hr4 n) (h2r n) (by linarith)
  have hlamE : Tendsto (fun n => gradEnergy (lam n)) atTop (𝓝 0) := by
    have hup : ∀ n : ℕ, gradEnergy (lam n) ≤
        logCutoffConst ^ 2 * (Real.log (((n : ℝ) + 4) / 2))⁻¹ := fun n => by
      have hb := integral_norm_fderiv_logInf_sq_le (hr4 n) (h2r n)
      have e : ((n : ℝ) + 4) ^ 2 / (2 * ((n : ℝ) + 4)) = ((n : ℝ) + 4) / 2 := by
        have := (hr4 n).ne'; field_simp
      rw [e] at hb
      unfold gradEnergy
      have hpi := Real.pi_pos
      calc (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ (lam n) z‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * logCutoffConst ^ 2 /
            Real.log (((n : ℝ) + 4) / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by field_simp
    have hlog : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 4) / 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const two_pos
        (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop))
    have h0 : Tendsto (fun n : ℕ => logCutoffConst ^ 2 * (Real.log (((n : ℝ) + 4) / 2))⁻¹)
        atTop (𝓝 0) := by
      simpa using hlog.inv_tendsto_atTop.const_mul (logCutoffConst ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => by
        show (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ (lam n) z‖ ^ 2
        exact mul_nonneg (by positivity) (integral_nonneg fun z => sq_nonneg _)) hup
  have hα1 : ∫ x,α x=1 := hα
  let χf := fun x : ℂ=>ρ x-α x
  have hχs := hρs.sub α.contDiff
  have hχc := hρc.sub α.hasCompactSupport
  have hχ0 : ∫ x,χf x=0 := by
    rw [integral_sub (hρs.continuous.integrable_of_hasCompactSupport hρc)
      (α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport),hρ1,hα1,sub_self]
  let χ : TestC0 := ⟨tC hχs hχc,hχ0⟩
  let B := ‖(memLp_pair hh.1 χ).toLp (pairProc h χ)‖
  let C := logCutoffConst ^ 2 / Real.log 2
  have hC : 0≤C := by dsimp [C]; positivity
  have hE (n : ℕ) : gradEnergy (lam n)≤C := by
    have hb := integral_norm_fderiv_logInf_sq_le (hr4 n) (h2r n)
    have e : ((n : ℝ) + 4) ^ 2 / (2 * ((n : ℝ) + 4)) = ((n : ℝ) + 4) / 2 := by
      have := (hr4 n).ne'; field_simp
    rw [e] at hb
    have hl : Real.log 2≤Real.log (((n:ℝ)+4)/2) :=
      Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    unfold gradEnergy C
    calc
      (2 * Real.pi)⁻¹ * ∫ z,‖fderiv ℝ (lam n) z‖^2 ≤
          (2 * Real.pi)⁻¹ * (2 * Real.pi * logCutoffConst^2 / Real.log (((n:ℝ)+4)/2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = logCutoffConst^2 / Real.log (((n:ℝ)+4)/2) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (Real.log_pos (by norm_num)) hl
  have hM : ∀ n,∀ g∈zeroSpace ((⊤ : Window):Set ℂ),
      gradEnergy (fun x=>lam n x*(g x-∫ y,g y*α y)) ≤
        (2*truncM δ+2*B^2*C)*gradEnergy g := by
    intro n g hg
    let G : zsSub ((⊤ : Window):Set ℂ) := ⟨g,hg⟩
    let d := (∫ y,g y*ρ y) - (∫ y,g y*α y)
    have hd : d=⟪cmLin hh.1 ⊤ G,(memLp_pair hh.1 χ).toLp (pairProc h χ)⟫ := by
      rw [inner_cmLin_pair]
      change d=∫ z,(ρ z-α z)*g z
      rw [show (fun z=>(ρ z-α z)*g z)=(fun z=>g z*ρ z-g z*α z) from funext fun z=>by ring]
      exact (integral_sub (f:=fun z=>g z*ρ z) (g:=fun z=>g z*α z)
        ((hg.1.continuous.mul hρs.continuous).integrable_of_hasCompactSupport hρc.mul_left)
        ((hg.1.continuous.mul α.continuous).integrable_of_hasCompactSupport α.hasCompactSupport.mul_left)).symm
    have hdB : d^2≤gradEnergy g*B^2 := by
      rw [hd,←norm_cmLin_sq hh.1 ⊤ G]
      rw [←mul_pow]
      rw [sq_le_sq,abs_of_nonneg (by positivity : 0≤‖cmLin hh.1 ⊤ G‖*B)]
      exact abs_real_inner_le_norm _ _
    let f := fun x=>lam n x*(g x-∫ y,g y*ρ y)
    have hf : f∈zeroSpace ((⊤ : Window):Set ℂ) :=
      ⟨(hlam n).1.mul (hg.1.sub contDiff_const),(hlam n).2.1.mul_right,subset_univ _⟩
    have htr : gradEnergy f≤truncM δ*gradEnergy g := by
      change gradEnergy (fun x=>lam n x*(g x-∫ y,g y*ρ y))≤_
      rw [hcρ]
      exact trunc_energy_le hh.1 hζs hζ01 hζR hδ (by norm_num [δ]) hζ1
        (by linarith [Nat.cast_nonneg (α:=ℝ) n]) G
    let F : zsSub ((⊤ : Window):Set ℂ) := ⟨f,hf⟩
    let L : zsSub ((⊤ : Window):Set ℂ) := ⟨lam n,hlam n⟩
    have he : (F+d • L : zsSub ((⊤ : Window):Set ℂ)).1 =
        (fun x=>lam n x*(g x-∫ y,g y*α y)) := by
      funext x
      change f x+d*lam n x=_
      dsimp [f,d]
      ring
    rw [←he,←norm_cmLin_sq hh.1 ⊤ (F+d • L),map_add,map_smul]
    have hnorm := norm_add_le (cmLin hh.1 ⊤ F) (d • cmLin hh.1 ⊤ L)
    rw [norm_smul,Real.norm_eq_abs] at hnorm
    have hbound : ‖cmLin hh.1 ⊤ F+d • cmLin hh.1 ⊤ L‖^2≤
        2*‖cmLin hh.1 ⊤ F‖^2 + 2*(|d| * ‖cmLin hh.1 ⊤ L‖)^2 := by
      have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [sq_nonneg (‖cmLin hh.1 ⊤ F‖ - |d| * ‖cmLin hh.1 ⊤ L‖)]
    refine hbound.trans ?_
    rw [norm_cmLin_sq,mul_pow,sq_abs,norm_cmLin_sq]
    change 2*gradEnergy f+2*(d^2*gradEnergy (lam n))≤_
    have hEL : 0≤gradEnergy (lam n) := by rw [←norm_cmLin_sq hh.1 ⊤ L]; positivity
    have hg0 : 0≤gradEnergy g := by rw [←norm_cmLin_sq hh.1 ⊤ G]; positivity
    have hdEL := mul_le_mul hdB (hE n) hEL (by positivity : 0≤gradEnergy g*B^2)
    nlinarith
  exact mem_range_cmIso_of_orth_trunc hh hε v hv α.contDiff α.hasCompactSupport hαO hα1
    hlam hlam1 hlamE (by positivity [truncM_nonneg hδ]) hM

end IGBlueprint.Lib.N22_1
