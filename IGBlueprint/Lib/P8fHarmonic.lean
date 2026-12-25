import IGBlueprint.Lib.P8fExhaust
import InteractingSLE.GFF.Markov
import LQGMetric.Field.HarmLocA
import LQGMetric.Field.MarkovAsmA

/-!
# Harmonic distributions on a general domain

A distribution on `D` is represented by a harmonic function on an open set `A ⊆ D` if and only if it vanishes
on the Laplacians of a countable family of tests of `A` (Weyl). So the property is measurable, and it is
local: it holds on `A` if it holds near every point of `A`. Hence it is measurable also when `A` is the
complement of the closure of a random path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Laplacian
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF QuantumZipper.K3

namespace IGBlueprint.Lib.P8f

theorem tsupport_cmTest_le (ψ : TestC) :
    tsupport (cmTest ψ : ℂ → ℝ) ⊆ tsupport (ψ : ℂ → ℝ) :=
  closure_minimal (fun x hx => by_contra fun h' => hx (by
    rw [cmTest_apply, laplacian_eq_zero_of_notMem_tsupport h', mul_zero])) (isClosed_tsupport _)

theorem apply_cm_eq_zero {D B : Window} (h : Fld D) (hB : HarmonicDist h (points B)) (ψ : TestC)
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ points B) (T : Test D) (hT : (T : ℂ → ℝ) = (cmTest ψ : ℂ → ℝ)) :
    h T = 0 := by
  obtain ⟨g, hg, hr⟩ := hB
  have hs : tsupport (T : ℂ → ℝ) ⊆ points B := by
    rw [hT]; exact (tsupport_cmTest_le ψ).trans hψ
  rw [hr T hs, hT]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic B.isOpen hg ψ hψ

/-- The countable family of tests of `A` which detects harmonicity. -/
def lapT (D A : Window) (j : ℕ × ℕ) : Test D :=
  testIncl A D (cmTestOn (LQGMetric.MarkovAsm.toZs (distGen A j)))

theorem harmonicDist_of_lap {D A : Window} (h : Fld D) (hAD : A ≤ D)
    (hlap : ∀ j, h (lapT D A j) = 0) : HarmonicDist h (points A) := by
  obtain ⟨g, hg, he⟩ := exists_harmonic_of_distGen (InteractingSLE.GFF.restrictDist A h)
    (fun j => by rw [restrictDist_apply]; exact hlap j)
  refine ⟨g, hg, fun φ hφ => ?_⟩
  let φ' : TestOn A := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have e : testIncl A D φ' = φ := by
    refine DFunLike.coe_injective ?_
    rw [coe_testIncl hAD]; rfl
  have := he φ'
  rw [restrictDist_apply, e] at this
  exact this

theorem lap_of_harmonicDist {D A : Window} {h : Fld D} (hAD : A ≤ D)
    (hH : HarmonicDist h (points A)) (j : ℕ × ℕ) : h (lapT D A j) = 0 := by
  set f := LQGMetric.MarkovAsm.toZs (distGen A j) with hf
  refine apply_cm_eq_zero h hH (zsTest f.2) f.2.2.2 _ ?_
  unfold lapT
  rw [coe_testIncl hAD]
  rfl

theorem measurableSet_harmonicDist {D A : Window} (hAD : A ≤ D) :
    MeasurableSet {h : Fld D | HarmonicDist h (points A)} := by
  have e : {h : Fld D | HarmonicDist h (points A)} = ⋂ j : ℕ × ℕ, {h | h (lapT D A j) = 0} := by
    ext h
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun hH j => lap_of_harmonicDist hAD hH j, fun hl => harmonicDist_of_lap h hAD hl⟩
  rw [e]
  refine MeasurableSet.iInter fun j => measurableSet_eq_fun ?_ measurable_const
  exact (measurable_pi_apply (lapT D A j)).comp (LQGMetric.measurable_distEval _)

theorem harmonicDist_glue {D A : Window} (h : Fld D) (hAD : A ≤ D)
    (hloc : ∀ x ∈ points A, ∃ B : Window, B ≤ A ∧ x ∈ points B ∧ HarmonicDist h (points B)) :
    HarmonicDist h (points A) := by
  refine harmonicDist_of_lap h hAD fun j => ?_
  set f := LQGMetric.MarkovAsm.toZs (distGen A j) with hf
  set ψ : TestC := zsTest f.2 with hψ
  have hsupp : tsupport (ψ : ℂ → ℝ) ⊆ points A := f.2.2.2
  choose B hBA hxB hBh using fun x : tsupport (ψ : ℂ → ℝ) => hloc x (hsupp x.2)
  have hK : IsCompact (tsupport (ψ : ℂ → ℝ)) := ψ.hasCompactSupport
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => points (B x)) (fun x => (B x).isOpen)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxB ⟨y, hy⟩⟩)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ ℂ)
    (isClosed_tsupport (ψ : ℂ → ℝ)) (fun i : t => points (B i.1)) (fun i => (B i.1).isOpen) (by
      intro y hy
      obtain ⟨x, hx⟩ := mem_iUnion.1 (ht hy)
      obtain ⟨hxt, hyx⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨⟨x, hxt⟩, hyx⟩)
  have hsm (i : t) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ρ i z) :=
    contMDiff_iff_contDiff.1 (ρ i).contMDiff
  have hsup (i : t) : tsupport (fun z => ρ i z * ψ z) ⊆ points (B i.1) :=
    (tsupport_mul_subset_left).trans (hρ i)
  let ψi (i : t) : TestC :=
    ⟨fun z => ρ i z * ψ z, (hsm i).mul ψ.contDiff, ψ.hasCompactSupport.mul_left, subset_univ _⟩
  let T (i : t) : Test D :=
    ⟨cmTest (ψi i), (cmTest (ψi i)).contDiff, (cmTest (ψi i)).hasCompactSupport,
      (tsupport_cmTest_le _).trans ((hsup i).trans ((hBA i.1).trans hAD))⟩
  have hone : (ψ : ℂ → ℝ) = fun z => ∑ i : t, ρ i z * ψ z := by
    funext z
    by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
    · rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  have h2 (i : t) : ContDiff ℝ 2 (fun z => ρ i z * ψ z) :=
    ((hsm i).mul ψ.contDiff).of_le (WithTop.coe_le_coe.2 le_top)
  have hlap (s : Finset t) (z : ℂ) :
      Δ (fun w => ∑ i ∈ s, ρ i w * ψ w) z = ∑ i ∈ s, Δ (fun w => ρ i w * ψ w) z := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact laplacian_eq_zero_of_notMem_tsupport (by simp [tsupport])
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [← ih]
      exact ContDiffAt.laplacian_add (h2 a).contDiffAt
        (ContDiff.sum fun i _ => h2 i).contDiffAt
  have hco (s : Finset t) : ((∑ i ∈ s, T i : Test D) : ℂ → ℝ) = fun z => ∑ i ∈ s, T i z := by
    induction s using Finset.induction with
    | empty => funext z; simp
    | insert a s ha ih =>
      funext z
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TestFunction.coe_add, Pi.add_apply, ih]
  have e : lapT D A j = ∑ i, T i := by
    refine DFunLike.coe_injective ?_
    unfold lapT
    rw [coe_testIncl hAD, hco]
    funext z
    show cmTest ψ z = ∑ i, cmTest (ψi i) z
    simp only [cmTest_apply]
    rw [← Finset.mul_sum]
    congr 1
    conv_lhs => rw [hone]
    exact hlap Finset.univ z
  rw [e, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    apply_cm_eq_zero h (hBh i.1) (ψi i) (hsup i) (T i) rfl

/-! ## The complement of a random path -/

/-- Balls with rational centre and radius. -/
def qball (n : (ℚ × ℚ) × ℚ) : Window :=
  ⟨Metric.ball ⟨(n.1.1 : ℝ), (n.1.2 : ℝ)⟩ (n.2 : ℝ), Metric.isOpen_ball⟩

theorem exists_qball {A : Set ℂ} (hA : IsOpen A) {x : ℂ} (hx : x ∈ A) :
    ∃ n : (ℚ × ℚ) × ℚ, x ∈ points (qball n) ∧ 0 ≤ (n.2 : ℝ) ∧
      Metric.closedBall (⟨(n.1.1 : ℝ), (n.1.2 : ℝ)⟩ : ℂ) (n.2 : ℝ) ⊆ A := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hA x hx
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.re - ε / 16 < x.re + ε / 16 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.im - ε / 16 < x.im + ε / 16 by linarith)
  have hd : dist x ⟨(a : ℝ), (b : ℝ)⟩ < ε / 4 := by
    rw [Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |x.re - a| < ε / 16 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h2 : |x.im - b| < ε / 16 := abs_lt.2 ⟨by linarith, by linarith⟩
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  refine ⟨((a, b), r), ?_, ?_, ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr1)
  · show (0 : ℝ) ≤ (r : ℝ); linarith
  · intro y hy
    refine hb (Metric.mem_ball.2 ?_)
    have h1 := dist_triangle y ⟨(a : ℝ), (b : ℝ)⟩ x
    have h2 : dist y (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) ≤ (r : ℝ) := Metric.mem_closedBall.1 hy
    have h3 : dist (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) x < ε / 4 := by rwa [dist_comm]
    linarith

/-- **Harmonicity off the closure of a random path is measurable.** -/
theorem measurableSet_harmonic_lineCompl (D : Window) {M : OpenPath → Fld D} (hM : Measurable M) :
    MeasurableSet {y : OpenPath | HarmonicDist (M y) (lineCompl D y)} := by
  let K (n : (ℚ × ℚ) × ℚ) : Set ℂ :=
    Metric.closedBall (⟨(n.1.1 : ℝ), (n.1.2 : ℝ)⟩ : ℂ) (n.2 : ℝ)
  have hsub (n : (ℚ × ℚ) × ℚ) : points (qball n) ⊆ K n := Metric.ball_subset_closedBall
  have e : {y : OpenPath | HarmonicDist (M y) (lineCompl D y)} =
      ⋂ n : (ℚ × ℚ) × ℚ, {y | K n ⊆ lineCompl D y → HarmonicDist (M y) (points (qball n))} := by
    ext y
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · rintro ⟨g, hg, hr⟩ n hn
      exact ⟨g, hg.mono ((hsub n).trans hn), fun φ hφ => hr φ (hφ.trans ((hsub n).trans hn))⟩
    · intro h
      let A : Window := ⟨lineCompl D y, isOpen_lineCompl D y⟩
      have hAD : A ≤ D := fun z hz => hz.1
      refine harmonicDist_glue (A := A) (M y) hAD fun x hx => ?_
      obtain ⟨n, hxn, -, hn⟩ := exists_qball (isOpen_lineCompl D y) hx
      exact ⟨qball n, (hsub n).trans hn, hxn, h n hn⟩
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hn : K n ⊆ points D
  · exact (measurableSet_subset_lineCompl D (isCompact_closedBall _ _)).imp
      (hM (measurableSet_harmonicDist (D := D) (A := qball n) ((hsub n).trans hn)))
  · have : {y : OpenPath | K n ⊆ lineCompl D y → HarmonicDist (M y) (points (qball n))} = univ :=
      eq_univ_of_forall fun y h => absurd (h.trans sdiff_subset) hn
    rw [this]; exact MeasurableSet.univ

end IGBlueprint.Lib.P8f
