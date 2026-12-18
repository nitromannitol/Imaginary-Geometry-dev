import IGBlueprint.Lib.N25_2Markov
import InteractingSLE.Spec.Sobolev.ThinRange

/-! The original proper field's conditional means have local negative
Sobolev regularity. Equality away from a sufficiently thin relatively
closed trace then implies ambient distributional equality. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N30_2AmbientMean

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : Window}

/-- Almost sure equality on each scalar test implies almost sure
equality of distributions, using the actual countable determining family. -/
theorem ae_eq_of_tests {M N : Ω → Fld U}
    (h : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[P] fun ω => N ω φ) : M =ᵐ[P] N := by
  have hcount : ∀ᵐ ω ∂P, ∀ i : TestIdx U, M ω (testFam i) = N ω (testFam i) :=
    ae_all_iff.2 (fun i => h (testFam i))
  filter_upwards [hcount] with ω hw
  apply sub_eq_zero.1
  ext φ
  have hzero := eq_zero_off_of_testFam (T := M ω-N ω) (A := ∅) (by simp)
    (fun i _ => by change M ω (testFam i)-N ω (testFam i)=0; rw [hw i,sub_self]) φ (by simp)
  exact hzero

/-- Every distributional version of the proper harmonic-mean GFF's
conditional mean has the local H^{-epsilon} estimate. -/
theorem condMean_regular {h : Ω → Fld U} {m : ℂ → ℝ} (hh : GFF P h m)
    (hU : ZBAdmissible U) (hm : Harmonic (points U) m) {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {M : Ω → Fld U} (hM : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[P] condExp G P (fun ω => h ω φ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ζ : Test U) :
    ∀ᵐ ω ∂P, negSobolevSq ε (M ω) ζ < ⊤ := by
  letI := mΩ
  have hml : LocallyIntegrableOn m (points U) := hm.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  obtain ⟨hP,_,hh0⟩ := (N25_2.gff_iff hml).1 hh
  haveI : IsProbabilityMeasure P := hP
  have he : regular U m = Distribution.ofFun U m volume ⊤ := by
    ext φ
    rw [N25_2.regular_apply hml,Distribution.ofFun_apply hml]
    simp only [smul_eq_mul,mul_comm]
  obtain ⟨M',_,hM',hreg⟩ := aux11_condMean hU hh0 hm hG hε0 hε1
  simp only [← he,sub_add_cancel] at hM'
  have heq : M =ᵐ[P] M' := ae_eq_of_tests (fun φ => (hM φ).trans (hM' φ).symm)
  filter_upwards [heq,hreg ζ] with ω hω hregω
  rwa [hω]

/-- For the proper field, two germ conditional means that agree off a
relatively closed trace of local Hausdorff dimension below 7/4 agree as
ambient distributions. The bound is the H^{-1/8} cutoff threshold. -/
theorem condMean_eq_of_thin_trace {h : Ω → Fld U} {m : ℂ → ℝ} (hh : GFF P h m)
    (hU : ZBAdmissible U) (hm : Harmonic (points U) m) {G J : MeasurableSpace Ω} (hG : G ≤ mΩ) (hJ : J ≤ mΩ)
    {M N : Ω → Fld U} (hM : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[P] condExp G P (fun ω => h ω φ))
    (hN : ∀ φ : Test U, (fun ω => N ω φ) =ᵐ[P] condExp J P (fun ω => h ω φ))
    {K : Ω → Set ℂ} (hcl : ∀ᵐ ω ∂P, closure (K ω) ∩ U ⊆ K ω)
    (hdim : ∀ᵐ ω ∂P, ∀ C, IsCompact C → C ⊆ U → dimH (K ω ∩ C) < ENNReal.ofReal (7/4 : ℝ))
    (hoff : ∀ φ : Test U, ∀ᵐ ω ∂P, Disjoint (tsupport φ) (K ω) → M ω φ = N ω φ) : M =ᵐ[P] N := by
  letI := mΩ
  have hcut (n : ℕ) : ∃ ζ : Test U, EqOn ζ 1 (exhaustK U n) := by
    obtain ⟨ζ,_,hz⟩ := exists_cutoff_testOn (D := U) (exhaustK U n).isCompact (exhaustK_subset U n)
    exact ⟨ζ,hz⟩
  choose ζ hζ using hcut
  have hMr : ∀ᵐ ω ∂P, ∀ n, negSobolevSq (1/8) (M ω) (ζ n) < ⊤ :=
    ae_all_iff.2 (fun n => condMean_regular hh hU hm hG hM (by norm_num) (by norm_num) (ζ n))
  have hNr : ∀ᵐ ω ∂P, ∀ n, negSobolevSq (1/8) (N ω) (ζ n) < ⊤ :=
    ae_all_iff.2 (fun n => condMean_regular hh hU hm hJ hN (by norm_num) (by norm_num) (ζ n))
  exact ae_eq_of_ae_eq_off (ε := 1/8) (by norm_num) (by norm_num) hζ hMr hNr hcl
    (by convert hdim using 1 <;> norm_num) hoff

end IGBlueprint.Lib.N30_2AmbientMean
