import IGBlueprint.Lib.N22_1TraceLocalL2
import IGBlueprint.Lib.N21_2PlaneCovVec
import LQGMetric.Field.MarkovExt
import InteractingSLE.GFF.Markov

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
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
