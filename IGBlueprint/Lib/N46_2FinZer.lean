import IGBlueprint.Lib.N46_2FinCam
import IGBlueprint.Lib.N25_3FinVers
import IGBlueprint.Lib.N26_1FinTiltB
import IGBlueprint.Lib.N24_4FiniteLaw
import SmallGammaGeodesics.CC.UniversalLocality

/-!
# Node 46.2: the zero-boundary part of the field on a window

`wp_gff`: the section of the field modulo the period is a whole-plane field, on tests of mass zero. `exists_zero`: its
zero-boundary part on an admissible window, which follows the test functions supported in the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt LQGMetric.MarkovGerm
open QuantumZipper (zeroSpace)
open IGBlueprint.Lib.N34_5FinPrj (dz dir_cm reg_test)

variable {r : ℝ}

theorem wp_gff (hr : 0 < r) : IsWholePlaneGFF (fun g : WPField r => g.rep) (wpField r) := by
  obtain ⟨Ω, _, P, w, hP, hw⟩ := GFFExist.exists_wholePlaneGFF
  have hW := (N22_1Fin.isWPField_wpField hr)
  have hWp := hW.1
  have hrep : Measurable fun g : WPField r => g.rep := N21_2Fin.measurable_rep hr
  have m1 := GFFLaw.measurable_pairProc hrep
  have m2 := GFFLaw.measurable_pairProc hw.measurable
  have p1 := (Measure.isProbabilityMeasure_map_iff (μ := wpField r) m1.aemeasurable).2 inferInstance
  have p2 := (Measure.isProbabilityMeasure_map_iff (μ := P) m2.aemeasurable).2 inferInstance
  refine SmallGammaGeodesics.CC.isWholePlaneGFF_of_map_pairProc_eq hrep hw (N25_3Fin.pi_ext fun J q => ?_)
  let φ : PlaneTest := ∑ j : J, (q j : ℝ) • j.1.1
  have hφ : ∀ T : DistC, ∑ j : J, (q j : ℝ) * T j.1.1 = T φ := fun T => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  have hc := N25_3Fin.measurable_char J fun j => (q j : ℝ)
  rw [integral_map m1.aemeasurable hc.aestronglyMeasurable, integral_map m2.aemeasurable hc.aestronglyMeasurable]
  have h0 : mass φ = 0 := by
    have h1 := hφ (regular ⊤ fun _ => 1)
    rw [N25_2Pin.regular_const, one_mul] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : regular ⊤ (fun _ => 1) (j.1.1 : PlaneTest) = 1 * mass (j.1.1 : PlaneTest) := N25_2Pin.regular_const 1 _
    have h3 : mass (j.1.1 : PlaneTest) = 0 := j.1.2
    rw [h2, h3, mul_zero, mul_zero]
  have h1 := hW.2 φ ⟨0, by rw [h0]; simp⟩
  rw [ite_eq_left h0] at h1
  have h2 := N21_2.gff_char hw φ h0
  calc _ = ∫ g : WPField r, cis (g.rep φ) ∂wpField r := integral_congr_ae (ae_of_all _ fun g => congrArg cis (hφ g.rep))
    _ = ∫ ω, cis (w ω φ) ∂P := h1.trans h2.symm
    _ = _ := integral_congr_ae (ae_of_all _ fun ω => (congrArg cis (hφ (w ω))).symm)

/-- Dirichlet directions of a window whose pairing with the field tend to its zero-boundary part. -/
theorem exists_dirs [IsProbabilityMeasure (wpField r)] (hr : 0 < r) {O : Window} (φ : PlaneTest) :
    ∃ f : ℕ → zsSub (O : Set ℂ), Tendsto (fun n => gradLin (O : Opens ℂ) (f n)) atTop
        (𝓝 ⟨rieszFun O ((O : Set ℂ).indicator φ), rieszFun_mem O _⟩) ∧
      ∀ᵐ g ∂wpField r, Tendsto (fun n => g.rep (cmTest (zsTest (f n).2))) atTop (𝓝 (zbExt (wp_gff hr) O φ g)) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin (O : Opens ℂ)
    ⟨rieszFun O ((O : Set ℂ).indicator φ), rieszFun_mem O _⟩)
  choose f hf using hv
  have hlim' : Tendsto (fun n => gradLin (O : Opens ℂ) (f n)) atTop
      (𝓝 ⟨rieszFun O ((O : Set ℂ).indicator φ), rieszFun_mem O _⟩) := by simpa only [hf] using hlim
  have h1 : Tendsto (fun n => cmLin (wp_gff hr) (O : Opens ℂ) (f n)) atTop (𝓝 (extVec (wp_gff hr) O ((O : Set ℂ).indicator φ))) := by
    have := ((cmIso (wp_gff hr) (O : Opens ℂ)).continuous.tendsto _).comp hlim'
    simp only [Function.comp_def, cmIso_gradLin] at this
    exact this
  obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  refine ⟨fun n => f (ns n), hlim'.comp hns.tendsto_atTop, ?_⟩
  have h3 : ∀ n, (cmLin (wp_gff hr) (O : Opens ℂ) (f (ns n)) : WPField r → ℝ) =ᵐ[wpField r]
      fun g => g.rep (cmTest (zsTest (f (ns n)).2)) := fun n =>
    MemLp.coeFn_toLp (memLp_pair (wp_gff hr) (cmTest0 (zsTest (f (ns n)).2)))
  filter_upwards [h2, ae_all_iff.2 h3, zbExt_ae (wp_gff hr) O φ] with g a1 a2 a3
  rw [a3]
  exact a1.congr a2

/-- **The zero-boundary part.** -/
theorem exists_zero (hr : 0 < r) {O : Window} (hO : ZBAdmissible O) :
    ∃ X : WPField r → PlaneField, Measurable X ∧ GFF (wpField r) (fun g => restrictField O (X g)) (fun _ => 0) ∧
      (∀ᵐ g ∂wpField r, HarmonicDist (g.rep - X g) (points O)) ∧
      ∀ ψ : PlaneTest, tsupport ψ ⊆ points O → ∀ᵐ g ∂wpField r, X (add ψ g) = X g + regular ⊤ ψ := by
  have hWp := (N22_1Fin.isWPField_wpField hr).1
  have hh := wp_gff hr
  obtain ⟨X, H, hX, hXae, -, hZ, -, hH, -⟩ := SupercriticalConformalCovariance.Markov.exists_joint_markov_general hh hO
  refine ⟨X, hX, ⟨hWp, (N2_3R.measurable_restrictField le_top).comp hX, ?_⟩, ?_, fun ψ hψ => ?_⟩
  · have e : (fun g => restrictField O (X g)) = fun g => restrictTo O (X g) := funext fun g => by
      rw [N25_2.restrictField_eq le_top]; rfl
    have h1 := hZ.2
    have e' : (fun (φ : Test O) (g : WPField r) => restrictField O (X g) φ - ∫ z, (fun _ => (0 : ℝ)) z * φ z) =
        fun φ g => restrictTo O (X g) φ := by
      funext φ g
      rw [congrFun e g]; simp only [zero_mul, integral_zero, sub_zero]
    rw [e']; exact h1
  · filter_upwards [hH] with g ⟨h1, h2⟩
    refine ⟨H g, h1, fun φ hφ => ?_⟩
    let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have h3 : extC O φ' = φ := DFunLike.coe_injective (coe_extC φ')
    have h4 := h2 φ'
    have h5 : restrictTo O (g.rep - X g) φ' = (g.rep - X g) (extC O φ') := rfl
    rw [h5, h3] at h4
    exact h4
  · refine N26_1Fin.field_ae_eq fun φ => ?_
    obtain ⟨f, hf, h1⟩ := exists_dirs (O := O) hr φ
    have hlim : Tendsto (fun n => ∫ z, ψ z * cmTest (zsTest (f n).2) z) atTop (𝓝 (∫ z, ψ z * φ z)) := by
      have h2 : Tendsto (fun n => N25_1Fin.gd (N25_1Fin.up (f n))) atTop (𝓝 (N25_1Fin.rv O φ)) := by
        have := ((cmIso N25_1Fin.hgm.1 (O : Opens ℂ)).continuous.tendsto _).comp hf
        simp only [Function.comp_def, cmIso_gradLin] at this
        exact this
      let a : zsSub (O : Set ℂ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
      have h3 := (tendsto_const_nhds (x := N25_1Fin.gd (N25_1Fin.up a))).inner h2 (𝕜 := ℝ)
      rw [real_inner_comm, N25_1Fin.inner_rv_gd hO] at h3
      have e1 : ∫ z, φ z * a.1 z = ∫ z, ψ z * φ z := integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      rw [e1] at h3
      refine h3.congr fun n => ?_
      let b : PlaneTest := ⟨(f n).1, (f n).2.1, (f n).2.2.1, subset_univ _⟩
      have h4 := N34_5FinPrj.int_dir ψ b
      rw [dir_cm] at h4
      exact h4.symm
    filter_upwards [h1, ae_add hr ψ h1, hXae φ, ae_add hr ψ (hXae φ)] with g a1 a2 a3 a4
    show X (add ψ g) φ = X g φ + regular ⊤ ψ φ
    rw [a3, a4, reg_test]
    refine tendsto_nhds_unique a2 ((a1.add hlim).congr fun n => ?_)
    obtain ⟨k, hk⟩ := rep_add hr ψ g
    rw [hk, N25_2Pin.shift_apply]
    have h0 : mass (cmTest (zsTest (f n).2) : PlaneTest) = 0 := (cmTest0 (zsTest (f n).2)).2
    rw [h0, mul_zero, add_zero, ← reg_test]; rfl

end IGBlueprint.Lib.N46_2Fin
