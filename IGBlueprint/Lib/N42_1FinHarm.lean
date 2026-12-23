import IGBlueprint.Lib.N42_1FinInit
import IGBlueprint.Lib.N25_3FinHarm
import IGBlueprint.Lib.N2_2PTest3
import InteractingSLE.Spec.Coupling.WholeField9Version

/-!
# Node 42.1: the harmonic conditional mean

* `mean_zero`: let a centred Gaussian variable of variance `v` be conditionally Gaussian. Where its
  conditional variance is still `v`, its conditional mean is zero (compare exponential moments).
* `exists_mean`: let the field of a law `gffLaw H m`, with `m` harmonic, be conditionally Gaussian given `d`
  with the Green form of a random open set `A`. Then its conditional mean is a random distribution,
  measurable for `d` and harmonic on `A`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

section Moment

variable {Ω C : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
  {P : Measure Ω} [IsProbabilityMeasure P] {d : Ω → C}

omit [StandardBorelSpace Ω] in
theorem exp_moment {κ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X κ) {m v : ℝ} (hv : 0 ≤ v)
    (h : κ.map X = gaussianReal m v.toNNReal) (x : ℝ) :
    ∫ ω, Real.exp (x * X ω) ∂κ = Real.exp (m * x + v * x ^ 2 / 2) := by
  have h1 := mgf_gaussianReal ⟨hX, h⟩ x
  rw [Real.coe_toNNReal _ hv] at h1
  exact h1

theorem mean_pos (hd : Measurable d) {X : Ω → ℝ} (hX : Measurable X) {s : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hP : P.map X = gaussianReal 0 v.toNNReal) (hs : ∀ᵐ ω ∂P, 0 ≤ s ω)
    (hf : ∀ᵐ ω₀ ∂P, (fib P d ω₀).map X = gaussianReal (P[X | observed d] ω₀) (s ω₀).toNNReal)
    {ε : ℝ} (hε : 0 < ε) : P {ω | s ω = v ∧ ε ≤ P[X | observed d] ω} = 0 := by
  set E := {ω | s ω = v ∧ ε ≤ P[X | observed d] ω}
  have hb : ∀ x : ℝ, 0 < x → P.real E ≤ Real.exp (-(ε * x)) := fun x hx => by
    have h1 : Integrable (fun ω => Real.exp (x * X ω)) P := by
      by_contra h2
      have h3 := exp_moment hX.aemeasurable hv hP x
      rw [integral_undef h2] at h3
      exact (Real.exp_pos _).ne h3
    have h2 : 0 ≤ᵐ[P] P[fun ω => Real.exp (x * X ω) | observed d] :=
      condExp_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le)
    have h3 := mul_meas_ge_le_integral_of_nonneg h2 integrable_condExp (Real.exp (ε * x + v * x ^ 2 / 2))
    rw [integral_condExp (show observed d ≤ mΩ from hd.comap_le), exp_moment hX.aemeasurable hv hP x, zero_mul, zero_add] at h3
    have h4 : P.real E ≤ P.real {ω | Real.exp (ε * x + v * x ^ 2 / 2) ≤
        P[fun ω => Real.exp (x * X ω) | observed d] ω} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hf, hs, integral_fib hd h1] with ω a1 a2 a3 a4
      show Real.exp _ ≤ _
      rw [a3, exp_moment hX.aemeasurable a2 a1 x, a4.1]
      exact Real.exp_le_exp.2 (add_le_add_left (mul_le_mul_of_nonneg_right a4.2 hx.le) _)
    have h5 : Real.exp (ε * x + v * x ^ 2 / 2) * P.real E ≤ Real.exp (v * x ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans h3
    rw [Real.exp_add, mul_right_comm] at h5
    have h6 := (mul_le_iff_le_one_left (Real.exp_pos _)).1 h5
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h6
  have h1 : Tendsto (fun x : ℝ => Real.exp (-(ε * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
  have h2 : P.real E ≤ 0 := ge_of_tendsto h1 ((eventually_gt_atTop 0).mono hb)
  exact (measureReal_eq_zero_iff).1 (le_antisymm h2 measureReal_nonneg)

/-- **Where the conditional variance is the full variance, the conditional mean is zero.** -/
theorem mean_zero (hd : Measurable d) {X : Ω → ℝ} (hX : Measurable X) {s : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hP : P.map X = gaussianReal 0 v.toNNReal) (hs : ∀ᵐ ω ∂P, 0 ≤ s ω)
    (hf : ∀ᵐ ω₀ ∂P, (fib P d ω₀).map X = gaussianReal (P[X | observed d] ω₀) (s ω₀).toNNReal) :
    ∀ᵐ ω ∂P, s ω = v → P[X | observed d] ω = 0 := by
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ¬ (s ω = v ∧ ((n : ℝ) + 1)⁻¹ ≤ P[X | observed d] ω) :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1
      (mean_pos hd hX hv hP hs hf (by positivity))
  have hn : P[fun ω => -X ω | observed d] =ᵐ[P] fun ω => -P[X | observed d] ω := condExp_neg _ _
  have hP' : P.map (fun ω => -X ω) = gaussianReal 0 v.toNNReal := by
    have h2 := gaussianReal_map_neg (μ := 0) (v := v.toNNReal)
    rw [← hP, Measure.map_map measurable_neg hX, neg_zero] at h2
    rw [← hP]
    exact h2.trans hP.symm
  have hf' : ∀ᵐ ω₀ ∂P, (fib P d ω₀).map (fun ω => -X ω) =
      gaussianReal (P[fun ω => -X ω | observed d] ω₀) (s ω₀).toNNReal := by
    filter_upwards [hf, hn] with ω₀ a1 a2
    rw [a2, ← gaussianReal_map_neg, ← a1, Measure.map_map measurable_neg hX]
    rfl
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℕ, ¬ (s ω = v ∧ ((n : ℝ) + 1)⁻¹ ≤ P[fun ω => -X ω | observed d] ω) :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1
      (mean_pos hd hX.neg hv hP' hs hf' (by positivity))
  filter_upwards [h1, h2, hn] with ω a1 a2 a3 a4
  by_contra h0
  rcases lt_or_gt_of_ne h0 with h5 | h5
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 h5)
    exact a2 n ⟨a4, by rw [a3, ← one_div]; exact hn.le⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h5
    exact a1 n ⟨a4, by rw [← one_div]; exact hn.le⟩

end Moment

section Mean

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  LQGMetric.MarkovAsm

variable {C : Type} [MeasurableSpace C] {d : HField → C} {A : HField → Set ℂ} {m : ℂ → ℝ}

theorem gc_dir {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) {v : HTest}
    (hv : tsupport (v : ℂ → ℝ) ⊆ V) :
    gc V (dirTest v) (dirTest v) = gc IGBlueprint.H (dirTest v) (dirTest v) := by
  refine (InteractingSLE.LocalSets.zeroGFFTestCov_eq_inner_covVec hV hVH _ _).trans ?_
  refine Eq.trans ?_
    (InteractingSLE.LocalSets.zeroGFFTestCov_eq_inner_covVec QuantumZipper.isOpen_H subset_rfl _ _).symm
  rw [N2_2Integrand.inner_covVec_dirTest hV hVH hv hv,
    N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl (hv.trans hVH) (hv.trans hVH)]

theorem cmTestOn_eq (f : zsSub (hWin : Set ℂ)) :
    ∃ v : HTest, tsupport (v : ℂ → ℝ) = tsupport f.1 ∧ cmTestOn f = dirTest v := by
  refine ⟨⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩, rfl, ?_⟩
  rw [N2_2Integrand.dirTest_eq_lapTest (V := hWin) _ le_rfl f.2.2.2]
  refine DFunLike.ext _ _ fun z => ?_
  rw [InteractingSLE.LocalSets.coe_lapTest le_rfl]
  rfl

theorem char_gff (hm : LocallyIntegrableOn m (points hWin)) (φ : HTest) (t : ℝ) :
    ∫ h, cis (t * h φ) ∂gffLaw hWin m =
      charGaussian (t * ∫ z, m z * φ z) (t ^ 2 * gc IGBlueprint.H φ φ) := by
  have h1 := N37_3.integral_exp_gffLaw hm (t • φ)
  have h2 : ∫ z, m z * (t • φ : HTest) z = t * ∫ z, m z * φ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show m z * (t * φ z) = t * (m z * φ z)
    ring
  have h3 : QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) (t • φ : HTest) (t • φ : HTest) =
      t ^ 2 * gc IGBlueprint.H φ φ := GaussOn.gc_smul QuantumZipper.isOpen_H subset_rfl t φ
  rw [h2, h3] at h1
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun h => ?_)) (h1.trans ?_)
  · show Complex.exp _ = Complex.exp (Complex.I * ((h (t • φ) : ℝ) : ℂ))
    rw [map_smul, smul_eq_mul, mul_comm Complex.I]
  · rw [charGaussian]
    congr 1
    push_cast
    ring

/-- **The conditional mean is a random distribution, harmonic on the free set.** -/
theorem exists_mean (hm : LocallyIntegrableOn m (points hWin))
    (hmh : InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H) (hd : Measurable d)
    (hA : ∀ᵐ ω ∂gffLaw hWin m, IsOpen (A ω) ∧ A ω ⊆ IGBlueprint.H)
    (hi : ∀ φ : HTest, Integrable (fun h : HField => h φ) (gffLaw hWin m))
    (hG : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => cis (h φ) | observed d] =ᵐ[gffLaw hWin m]
      fun ω => charGaussian ((gffLaw hWin m)[fun h : HField => h φ | observed d] ω) (gc (A ω) φ φ)) :
    ∃ M : HField → HField, Measurable[observed d] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[gffLaw hWin m] (gffLaw hWin m)[fun h : HField => h φ | observed d]) ∧
      ∀ᵐ ω ∂gffLaw hWin m, InteractingSLE.IsHarmonicDistOn (M ω) (A ω) := by
  set P := gffLaw hWin m
  have hP : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm hm
  have hle : observed d ≤ (inferInstance : MeasurableSpace HField) := hd.comap_le
  have hz := N25_2.isZeroBoundaryGFF_gffLaw N37_3.hWin_adm hm
  have hcs : ∀ (ψ : HTest) (t : ℝ), P[fun h : HField => cis (t * h ψ) | observed d] =ᵐ[P]
      fun ω => charGaussian (t * P[fun h : HField => h ψ | observed d] ω) (t ^ 2 * gc (A ω) ψ ψ) := by
    intro ψ t
    have h1 := hG (t • ψ)
    have h2 : P[fun h : HField => h (t • ψ) | observed d] =ᵐ[P] fun ω => t * P[fun h : HField => h ψ | observed d] ω := by
      have h3 : (fun h : HField => h (t • ψ)) = t • fun h : HField => h ψ := funext fun h => by simp
      rw [h3]
      exact condExp_smul t _ _
    have h4 : (fun h : HField => cis (h (t • ψ))) = fun h : HField => cis (t * h ψ) := funext fun h => by simp
    rw [h4] at h1
    filter_upwards [h1, h2, hA] with ω a1 a2 a3
    rw [a1, a2, GaussOn.gc_smul a3.1 a3.2]
  have hce : ∀ ψ : HTest, P[fun h : HField => (h - regular hWin m) ψ | observed d] =ᵐ[P]
      fun ω => P[fun h : HField => h ψ | observed d] ω - regular hWin m ψ := fun ψ => by
    refine (condExp_sub (m := observed d) (hi ψ) (integrable_const (regular hWin m ψ))).trans ?_
    rw [condExp_const hle]
    exact Eventually.of_forall fun ω => rfl
  obtain ⟨h₁, hm₁, hh₁⟩ := InteractingSLE.WholeField.exists_condMean_version
    (𝒜 := observed d) hz hle (q := fun ψ ω => gc (A ω) ψ ψ) fun ψ t => by
      have h1 : (fun h : HField => Complex.exp (Complex.I * ((t * (h - regular hWin m) ψ : ℝ) : ℂ))) =
          fun h : HField => cis (-(t * regular hWin m ψ)) • cis (t * h ψ) := funext fun h => by
        rw [smul_eq_mul, cis, cis, ← Complex.exp_add]
        congr 1
        rw [sub_apply]
        push_cast
        ring
      rw [h1]
      filter_upwards [condExp_smul (m := observed d) (μ := P) (cis (-(t * regular hWin m ψ)))
        (fun h : HField => cis (t * h ψ)), hcs ψ t, hce ψ] with ω a1 a2 a3
      refine a1.trans ?_
      rw [Pi.smul_apply, a2, a3, smul_eq_mul, cis, charGaussian, ← Complex.exp_add, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hM : ∀ φ : HTest, (fun ω => (h₁ ω + regular hWin m) φ) =ᵐ[P] P[fun h : HField => h φ | observed d] := by
    intro φ
    filter_upwards [hh₁ φ, hce φ] with ω a1 a2
    rw [add_apply, a1, a2, sub_add_cancel]
  refine ⟨fun ω => h₁ ω + regular hWin m, (N25_2.measurable_add_fld _).comp hm₁, hM, ?_⟩
  have hfib := fib_gauss (P := P) hd measurable_id hA hi hG
  have key : ∀ᵐ ω ∂P, ∀ (s : Finset ℕ) (hs : N2_3.oWin s ≤ hWin) (j : ℕ × ℕ), N2_3.kSet s ⊆ A ω →
      (h₁ ω + regular hWin m) (cmTestOn (N25_3Fin.incl hs (toZs (distGen (N2_3.oWin s) j)))) = 0 := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun hs => ae_all_iff.2 fun j => ?_
    obtain ⟨v, hv, he⟩ := cmTestOn_eq (N25_3Fin.incl hs (toZs (distGen (N2_3.oWin s) j)))
    rw [he]
    have hvs : tsupport (v : ℂ → ℝ) ⊆ N2_3.kSet s := hv.trans_subset
      ((toZs (distGen (N2_3.oWin s) j)).2.2.2.trans (N2_3.oSet_subset_kSet s))
    have h0 : ∫ z, m z * dirTest v z = 0 := by
      rw [← N25_2.regular_apply hm]
      exact N2_2Integrand.dirTest_eq_zero_of_harmonic QuantumZipper.isOpen_H subset_rfl hmh v.tsupport_subset
    have h1 := mean_zero (P := P) (X := fun h : HField => h (dirTest v))
      (s := fun ω => gc (A ω) (dirTest v) (dirTest v)) hd (LQGMetric.measurable_distOn_apply _)
      (cov_nonneg QuantumZipper.isOpen_H subset_rfl (dirTest v))
      (law_of_char (LQGMetric.measurable_distOn_apply _).aemeasurable
        (cov_nonneg QuantumZipper.isOpen_H subset_rfl (dirTest v)) fun t => by
          rw [char_gff hm, h0]; rfl)
      (hA.mono fun ω h => cov_nonneg h.1 h.2 _) (by
        filter_upwards [hfib, hA, integral_fib (P := P) hd (hi (dirTest v))] with ω₀ a1 a2 a3
        rw [a3]
        exact law_of_char (LQGMetric.measurable_distOn_apply _).aemeasurable (cov_nonneg a2.1 a2.2 _)
          fun t => GaussOn.char_smul a1 a2.1 a2.2 _ t)
    filter_upwards [h1, hM (dirTest v), hA] with ω a1 a2 a3 a4
    rw [a2]
    exact a1 (gc_dir a3.1 a3.2 (hvs.trans a4))
  filter_upwards [key, hA] with ω h1 h2
  exact N25_3Fin.harmonic_of_count (V := ⟨A ω, h2.1⟩) h2.2 _ h1

end Mean

end IGBlueprint.Lib.N42_1Fin
