import IGBlueprint.Lib.N21_2BanksAll
import IGBlueprint.Lib.N21_3Kern
import QuantumZipper.Proofs.GFF.K3.BubbleHardy
import IGBlueprint.Lib.N30_2PlanarSquare
import IGBlueprint.Lib.N30_2MeanAnchor
import InteractingSLE.Spec.Sobolev.GFFRegularity
import IGBlueprint.Lib.N21_2PlaneCovVec
import LQGMetric.Field.MarkovExt
import InteractingSLE.GFF.Markov

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 QuantumZipper QuantumZipper.K3 InteractingSLE

/-- A generated plane trace meets all sufficiently small positive
circles about its entrance point. -/
theorem trace_meets_small_circles_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) :
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,0 < r → r < R →∃ z∈e.trace t,‖z‖=r := by
  have hf := (he.2.2.2 t le_rfl).2.1.1
  obtain ⟨z,hz,hz0⟩ := exists_ne_zero_of_reciprocalDisk hf (zero_mem_trace e t)
  obtain ⟨u,hu,rfl⟩ := (mem_insert_iff.1 hz).resolve_left hz0
  refine ⟨‖e.η u‖,norm_pos_iff.2 hz0,fun r hr hR=>?_⟩
  have hlim := ((continuous_norm.tendsto (0:ℂ)).comp he.1)
  rw [norm_zero] at hlim
  obtain ⟨v,hvr⟩ := (eventually_atBot.1 (hlim.eventually (gt_mem_nhds hr)))
  let w := min v u
  have hw : w≤u := min_le_right _ _
  have hwr : ‖e.η w‖≤r := (hvr _ (min_le_left _ _)).le
  have hcont : ContinuousOn (fun x=>‖e.η x‖) (Icc w u) :=
    (he.2.2.1.norm).mono (fun x hx=>hx.2.trans hu)
  obtain ⟨x,hx,hEq⟩ := intermediate_value_Icc hw hcont ⟨hwr,hR.le⟩
  exact ⟨e.η x,mem_insert_of_mem _ ⟨x,hx.2.trans hu,rfl⟩,hEq⟩

/-- An annulus Hardy bound controls the square integral on the entire
small interior ball for tests vanishing on the trace. -/
theorem trace_small_ball_L2_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) :
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,0 < r → r ≤ R →∀ f : ℂ→ℝ,
      f∈zeroSpace (e.outside t) →
      (∫ z in ball 0 r,f z^2)≤4*Real.pi^2*r^2*(∫ z,‖fderiv ℝ f z‖^2) := by
  obtain ⟨R,hR,hTrace⟩ := trace_meets_small_circles_to he
  refine ⟨R,hR,fun r hr hrR f hf=>?_⟩
  let a (n : ℕ) := r/((n:ℝ)+2)
  have ha (n : ℕ) : 0<a n := by unfold a;positivity
  have har (n : ℕ) : a n<r := by
    unfold a
    exact div_lt_self hr (by have h : (0:ℝ)≤n := Nat.cast_nonneg _;linarith)
  let S (n : ℕ) : Set ℂ := {z|a n<‖z‖ ∧ ‖z‖<r}
  have hSm (n : ℕ) : MeasurableSet (S n) := (measurableSet_lt measurable_const continuous_norm.measurable).inter (measurableSet_lt continuous_norm.measurable measurable_const)
  have hSmono : Monotone S := by
    intro n m hnm z hz
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)) hz.1,hz.2⟩
  have hS : ⋃ n,S n=ball 0 r\{0} := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨mem_ball_zero_iff.2 hn.2,fun hz=>by have hh := hn.1;rw [mem_singleton_iff.1 hz,norm_zero] at hh;exact (not_lt_of_ge (ha n).le) hh⟩
    · intro hz
      have hz0 : 0<‖z‖ := norm_pos_iff.2 hz.2
      obtain ⟨n,hn⟩ := exists_nat_gt (r/‖z‖)
      refine ⟨n,?_,mem_ball_zero_iff.1 hz.1⟩
      exact (div_lt_iff₀ (by positivity)).2 (by
        have h := (div_lt_iff₀ hz0).1 hn
        nlinarith)
  have hfint : Integrable (fun z=>f z^2) := (hf.1.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hf.2.1.mul_left (f:=f))
  have hDint : Integrable (fun z=>‖fderiv ℝ f z‖^2) :=
    (hf.1.continuous_fderiv (by simp)).norm.pow 2 |>.integrable_of_hasCompactSupport (by simpa [pow_two] using (hf.2.1.fderiv ℝ).norm.mul_left (f:=fun z=>‖fderiv ℝ f z‖))
  have hbound (n : ℕ) : (∫ z in S n,f z^2)≤4*Real.pi^2*r^2*(∫ z,‖fderiv ℝ f z‖^2) := by
    have hZ (ρ : ℝ) (hρ : ρ∈Ioo (a n) r) : ∃ z,‖z-0‖=ρ ∧ f z=0 := by
      obtain ⟨z,hz,hz'⟩ := hTrace ρ ((ha n).trans hρ.1) (hρ.2.trans_le hrR)
      exact ⟨z,by simpa using hz',image_eq_zero_of_notMem_tsupport (fun h=>((hf.2.2 h):z∈e.outside t) hz)⟩
    have h := hardy_annulus (hf.1.of_le (by simp)) hf.2.1 0 (ha n) (har n) hZ
    simp only [sub_zero] at h
    have hInt : IntegrableOn (fun z=>f z^2/‖z‖^2) (S n) := by
      refine Integrable.mono' ((hfint.const_mul ((a n)⁻¹^2)).integrableOn)
        ((hf.1.continuous.pow 2).measurable.div (continuous_norm.pow 2).measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hSm n)] with z hz
      change |f z^2/‖z‖^2|≤(a n)⁻¹^2*f z^2
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),mul_comm ((a n)⁻¹^2)]
      rw [div_eq_mul_inv,← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _))
        (inv_anti₀ (ha n) hz.1.le) 2) (sq_nonneg _)
    calc
      (∫ z in S n,f z^2) ≤ ∫ z in S n,r^2*(f z^2/‖z‖^2) := by
        apply integral_mono_ae hfint.integrableOn (hInt.const_mul _)
        filter_upwards [ae_restrict_mem (hSm n)] with z hz
        have hz0 := (ha n).trans hz.1
        rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hz0)]
        rw [mul_comm (r^2) (f z^2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2) (sq_nonneg _)
      _ = r^2*(∫ z in S n,f z^2/‖z‖^2) := integral_const_mul ..
      _ ≤ r^2*(4*Real.pi^2*(∫ z in S n,‖fderiv ℝ f z‖^2)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ _ := by
        have hh := setIntegral_le_integral hDint (ae_of_all _ fun z=>sq_nonneg _) (s:=S n)
        calc _≤r^2*(4*Real.pi^2*(∫ z,‖fderiv ℝ f z‖^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (sq_nonneg _)
             _=_ := by ring
  have hlim : Tendsto (fun n=>∫ z in S n,f z^2) atTop (𝓝 (∫ z in ⋃ n,S n,f z^2)) :=
    tendsto_setIntegral_of_monotone hSm hSmono hfint.integrableOn
  have h := le_of_tendsto' hlim hbound
  rw [hS,setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton (0:ℂ)))] at h
  exact h

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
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
end
section

set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal NNReal Classical
open QuantumZipper QuantumZipper.K3 LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N30_2MeanAnchor N30_2PlanarSquare

/-- The physical complement of a locally generated trace is Greenian
and admits every compact ambient test, including tests through the
entrance point and positive-area parts of the trace. Only local
geometric generation through the observation time is used. -/
theorem trace_ambient_dual_finite {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) (φ : PlaneTest) :
    dualNormSq (e.outside t) (zeroSpace (e.outside t)) (testMeasPos φ)<⊤ := by
  obtain ⟨r,hr,hL⟩ := trace_small_ball_L2_to he
  let U := e.outside t
  let D := 8*π^3*r^2
  have hD : 0≤D := by unfold D;positivity
  have hBall (f : ℂ→ℝ) (hf : f∈zeroSpace U) : ∫ z in ball 0 r,f z^2≤D*dirichletEnergyOn U f := by
    have h := hL r hr le_rfl f hf
    rw [trace_energy_integral hf] at h
    exact h.trans_eq (by unfold D;ring)
  obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0:ℂ)
  let L := max (max R r) 1
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K := meshSquare (-L) (-L) (2*L)
  have hK : ball (0:ℂ) L⊆K := by
    intro z hz
    have hzn : ‖z‖<L := mem_ball_zero_iff.1 hz
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    change z.re∈Ioc (-L) (-L+2*L) ∧ z.im∈Ioc (-L) (-L+2*L)
    exact ⟨⟨by linarith [abs_le.1 h1 |>.1],by linarith [abs_le.1 h1 |>.2]⟩,
      ⟨by linarith [abs_le.1 h2 |>.1],by linarith [abs_le.1 h2 |>.2]⟩⟩
  have hφK : tsupport φ⊆K := hR.trans ((ball_subset_ball ((le_max_left R r).trans (le_max_left _ _))).trans hK)
  have hrK : ball (0:ℂ) r⊆K := (ball_subset_ball ((le_max_right R r).trans (le_max_left _ _))).trans hK
  obtain ⟨C,hC,hCE⟩ := local_L2_of_ball hr hD hBall (by positivity : 0<2*L) hrK
  let g (z : ℂ) := max (φ z) 0
  have hg : Continuous g := φ.continuous.max continuous_const
  let B := ∫ z in K,g z^2
  have hB : 0≤B := integral_nonneg fun _=>sq_nonneg _
  have hBfin : IntegrableOn (fun z=>g z^2) K := integrableOn_meshSquare (hg.pow 2) _ _ _
  apply lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r:=B*C))
  unfold dualNormSq
  refine iSup₂_le fun f hf=>?_ 
  have hE : 0<dirichletEnergyOn U f := hf.2
  have hI : ∫ z,f z∂testMeasPos φ=∫ z in K,g z*f z := by
    rw [integral_testMeasPos_K3 φ.continuous.measurable]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [g,image_eq_zero_of_notMem_tsupport (fun h=>hz (hφK h))]
  have hμ (u : ℂ→ℝ) (hu : Continuous u) : MemLp u 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2
    exact integrableOn_meshSquare (hu.pow 2) _ _ _
  have hbound := sq_integral_mul_le (hμ g hg) (hμ f hf.1.1.continuous)
  rw [hI]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hE).2 ?_)
  exact hbound.trans ((mul_le_mul_of_nonneg_left (hCE f hf.1) hB).trans_eq (by ring))

theorem trace_positive_admissible_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) (φ : PlaneTest) :
    IsAdmissibleDual (e.outside t) (zeroSpace (e.outside t)) ((testMeasPos φ).restrict (e.outside t)) :=
  plane_positive_admissible_of_finite (isClosed_trace e t he.1 he.2.2.1).isOpen_compl φ (trace_ambient_dual_finite he φ)

theorem trace_negative_admissible_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) (φ : PlaneTest) :
    IsAdmissibleDual (e.outside t) (zeroSpace (e.outside t)) ((testMeasNeg φ).restrict (e.outside t)) :=
  trace_positive_admissible_to he (-φ)

/-- Local generation through a finite time already makes the exterior a
Greenian open domain; no all-time path extension is needed. -/
theorem trace_zbAdmissible_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) :
    ZBAdmissible ⟨e.outside t,(isClosed_trace e t he.1 he.2.2.1).isOpen_compl⟩ := by
  let V : Window := ⟨e.outside t,(isClosed_trace e t he.1 he.2.2.1).isOpen_compl⟩
  intro φ
  let ψ : PlaneTest := LQGMetric.MarkovGerm.extC V φ
  have hψ := LQGMetric.MarkovExt.indicator_extC φ
  have hp := trace_positive_admissible_to he ψ
  have hn := trace_negative_admissible_to he ψ
  change IsAdmissibleDual V (zeroSpace V) ((testMeasPos ψ).restrict V) at hp
  change IsAdmissibleDual V (zeroSpace V) ((testMeasNeg ψ).restrict V) at hn
  rw [←InteractingSLE.GFF.testMeasPos_indicator V.isOpen.measurableSet,hψ] at hp
  rw [←InteractingSLE.GFF.testMeasNeg_indicator V.isOpen.measurableSet,hψ] at hn
  exact ⟨hp,hn⟩

end IGBlueprint.Lib.N22_1
end
