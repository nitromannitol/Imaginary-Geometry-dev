import IGBlueprint.Lib.N22_1TraceHardy
import IGBlueprint.Lib.N30_2PlanarSquare
import IGBlueprint.Lib.N30_2MeanAnchor
import InteractingSLE.Spec.Sobolev.GFFRegularity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal NNReal Classical
open QuantumZipper QuantumZipper.K3 LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2MeanAnchor N30_2PlanarSquare InteractingSLE.Sobolev

/-- The derivative of a compact test vanishes off its supporting set. -/
theorem trace_energy_integral {U : Set ℂ} {f : ℂ→ℝ} (hf : f∈zeroSpace U) :
    ∫ z,‖fderiv ℝ f z‖^2=2*π*dirichletEnergyOn U f := by
  have he : ∫ z in U,‖fderiv ℝ f z‖^2=∫ z,‖fderiv ℝ f z‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h : fderiv ℝ f z=0 := by
      by_contra h
      exact hz (hf.2.2 (support_fderiv_subset (𝕜:=ℝ) h))
    simp [h]
  rw [←he,dirichletEnergyOn]
  field_simp

/-- A single interior ball with a uniform Dirichlet L² estimate gives
such an estimate on any larger finite square, by controlling its mean
through that ball and the square Poincaré inequality. -/
theorem local_L2_of_ball {U : Set ℂ} {r D : ℝ} (hr : 0<r) (hD : 0≤D)
    (hBall : ∀ f∈zeroSpace U,∫ z in ball 0 r,f z^2≤D*dirichletEnergyOn U f)
    {a c l : ℝ} (hl : 0<l) (hK : ball (0:ℂ) r⊆meshSquare a c l) :
    ∃ C : ℝ,0≤C ∧ ∀ f∈zeroSpace U,∫ z in meshSquare a c l,f z^2≤C*dirichletEnergyOn U f := by
  let K := meshSquare a c l
  let B := 4*π*l^2
  let V := π*r^2
  let C := 2*B+4*l^2*(D+B)/V
  have hV : 0<V := by unfold V;positivity
  have hB : 0≤B := by unfold B;positivity
  refine ⟨C,by unfold C;positivity,fun f hf=>?_⟩
  let m := (∫ z in K,f z)/l^2
  let g (z : ℂ) := f z-m
  let E := dirichletEnergyOn U f
  have hE : 0≤E := energy_nonneg _ _
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hg : Continuous g := hf1.continuous.sub continuous_const
  have hdK : ∫ z in K,‖fderiv ℝ f z‖^2≤2*π*E := by
    rw [←trace_energy_integral hf]
    have hK' : HasCompactSupport (fun z=>‖fderiv ℝ f z‖^2) :=
      (hf.2.1.fderiv (𝕜:=ℝ)).norm.comp_left (g:=fun x : ℝ=>x^2) (by norm_num)
    exact setIntegral_le_integral (((hf1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hK') (ae_of_all _ fun _=>sq_nonneg _)
  have hdev : ∫ z in K,g z^2≤B*E := (integral_sq_sub_mean hf1 a c hl).trans
    ((mul_le_mul_of_nonneg_left hdK (by positivity)).trans_eq (by dsimp [B];ring))
  have hfint : IntegrableOn (fun z=>f z^2) K := integrableOn_meshSquare (hf1.continuous.pow 2) a c l
  have hgint : IntegrableOn (fun z=>g z^2) K := integrableOn_meshSquare (hg.pow 2) a c l
  have hM : V*m^2≤2*(D+B)*E := by
    have hmI : ∫ z in ball (0:ℂ) r,m^2=V*m^2 := by
      rw [setIntegral_const,Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le]
      simp [V,smul_eq_mul,mul_comm,NNReal.coe_real_pi]
    rw [←hmI]
    calc
      _≤∫ z in ball (0:ℂ) r,2*f z^2+2*g z^2 := integral_mono
        (show IntegrableOn (fun _ : ℂ=>m^2) (ball (0:ℂ) r) volume from integrableOn_const (C:=m^2) measure_ball_lt_top.ne)
        (((hfint.mono_set hK).const_mul _).add ((hgint.mono_set hK).const_mul _)) (fun z=>by dsimp [g];nlinarith [sq_nonneg (f z+g z)])
      _=2*(∫ z in ball (0:ℂ) r,f z^2)+2*(∫ z in ball (0:ℂ) r,g z^2) := by
        rw [integral_add ((hfint.mono_set hK).const_mul _) ((hgint.mono_set hK).const_mul _),integral_const_mul,integral_const_mul]
      _≤2*(D+B)*E := by
        have hgB : ∫ z in ball (0:ℂ) r,g z^2≤B*E := (setIntegral_mono_set hgint (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ hK)).trans hdev
        have hfB := hBall f hf
        nlinarith
  have hm : m^2≤2*(D+B)*E/V := (le_div_iff₀ hV).2 (by simpa [mul_comm] using hM)
  have hfsq : ∫ z in K,f z^2≤2*(∫ z in K,g z^2)+2*l^2*m^2 := by
    have hconst : IntegrableOn (fun _ : ℂ=>2*m^2) K := integrableOn_meshSquare continuous_const a c l
    calc
      _≤∫ z in K,2*g z^2+2*m^2 := integral_mono hfint ((hgint.const_mul _).add hconst) (fun z=>by dsimp [g];nlinarith [sq_nonneg (f z-2*m)])
      _=2*(∫ z in K,g z^2)+2*l^2*m^2 := by
        rw [integral_add (hgint.const_mul _) hconst,integral_const_mul,setIntegral_const,Measure.real]
        have hArea := square_area a c hl.le
        rw [setIntegral_const,Measure.real,smul_eq_mul,mul_one] at hArea
        change (2*∫ z in K,g z^2)+(volume (meshSquare a c l)).toReal • (2*m^2)=_
        rw [hArea]
        simp [smul_eq_mul]
        ring
  refine hfsq.trans ?_
  unfold C
  calc
    _≤2*(B*E)+2*l^2*(2*(D+B)*E/V) := add_le_add (mul_le_mul_of_nonneg_left hdev (by norm_num)) (mul_le_mul_of_nonneg_left hm (by positivity))
    _=_ := by ring

end IGBlueprint.Lib.N22_1
