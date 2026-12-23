import IGBlueprint.Lib.N63_6FinRdg
import IGBlueprint.Lib.N62_4NormalizedLog

/-!
# Node 63.6: two samples in one chart

`Cht R L l`: a real symmetric chart of a disk of radius `R`, with a logarithm of its derivative. `common`: if the fields of two
samples agree in two such charts, then for every compact connected set around the seed one curve beyond this set goes to beginnings
of both paths. A small real shift and a random chart put both charts into the full sets of `Rdg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (codeO Conf imW Pair ratW ratW_basis RatIx)
open IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_4

/-- The preimage of a null set under a map with a derivative without zeros is null. -/
theorem null_pre {f f' : ℝ → ℝ} {S N : Set ℝ} (hS : MeasurableSet S) (hd : ∀ x ∈ S, HasDerivWithinAt f (f' x) S x)
    (hc : ContinuousOn f' S) (hi : InjOn f S) (hp : ∀ x ∈ S, f' x ≠ 0) (hN : volume N = 0) : ∀ᵐ t : ℝ, t ∈ S → f t ∉ N := by
  set N' := toMeasurable volume N
  have h1 : MeasurableSet N' := measurableSet_toMeasurable _ _
  have h2 : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  set T : Set ℝ := S ∩ f ⁻¹' N'
  have hT : MeasurableSet T := by
    have h3 : Continuous (S.domRestrict f) := continuousOn_iff_continuous_domRestrict.1 fun x hx => (hd x hx).continuousWithinAt
    have h4 := hS.subtype_image (h3.measurable h1)
    have h5 : ((↑) : S → ℝ) '' (S.domRestrict f ⁻¹' N') = T := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · rintro ⟨hx, hy⟩; exact ⟨⟨x, hx⟩, hy, rfl⟩
    rwa [h5] at h4
  have h6 := lintegral_image_eq_lintegral_abs_deriv_mul hT (fun x hx => (hd x hx.1).mono inter_subset_left)
    (hi.mono inter_subset_left) fun _ => 1
  have h7 : volume (f '' T) = 0 := measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) h2
  rw [lintegral_one, Measure.restrict_apply_univ, h7] at h6
  have h8 : volume T = 0 := by
    have h9 : AEMeasurable (fun x => ENNReal.ofReal |f' x| * 1) (volume.restrict T) :=
      (((hc.mono inter_subset_left).aemeasurable hT).abs.ennreal_ofReal).mul_const _
    have h10 := (lintegral_eq_zero_iff' h9).1 h6.symm
    have h11 : ∀ᵐ x ∂volume.restrict T, False := by
      filter_upwards [h10, ae_restrict_mem hT] with x x1 x2
      have x3 : ENNReal.ofReal |f' x| * 1 = 0 := x1
      rw [mul_one, ENNReal.ofReal_eq_zero] at x3
      exact hp x x2.1 (abs_nonpos_iff.1 x3)
    have h12 := Measure.restrict_apply_univ (μ := volume) T
    rw [← h12]
    exact measure_eq_zero_iff_ae_notMem.2 (h11.mono fun _ h => h.elim)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h8] with t ht hS' hN'
  exact ht ⟨hS', subset_toMeasurable _ _ hN'⟩

/-- A real symmetric chart of the disk of radius `R`. -/
structure Cht (R : ℝ) (L l : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ L (ball 0 R)
  inj : InjOn L (ball 0 R)
  up : ∀ z ∈ ball (0:ℂ) R, 0 < z.im → 0 < (L z).im
  cj : ∀ z ∈ ball (0:ℂ) R, L (conj z) = conj (L z)
  lhol : DifferentiableOn ℂ l (ball 0 R)
  lexp : ∀ z ∈ ball (0:ℂ) R, Complex.exp (l z) = deriv L z
  lcj : ∀ z ∈ ball (0:ℂ) R, l (conj z) = conj (l z)

namespace Cht

variable {R : ℝ} {L l : ℂ → ℂ}

theorem re_ball {t : ℝ} (ht : |t| < R) : (t : ℂ) ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff, Complex.norm_real]; exact ht

theorem real (C : Cht R L l) {t : ℝ} (ht : |t| < R) : L t = ((L t).re : ℂ) := by
  have h := C.cj _ (re_ball ht)
  rw [Complex.conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm

theorem hasDeriv (C : Cht R L l) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : HasDerivAt L (Complex.exp (l z)) z := by
  rw [C.lexp z hz]; exact (C.hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

/-- Almost every real shift goes to a point off a null set. -/
theorem shift_null (C : Cht R L l) {N : Set ℝ} (hN : volume N = 0) : ∀ᵐ t : ℝ, |t| < R → (L t).re ∉ N := by
  have hr : ∀ t : ℝ, |t| < R → (Complex.exp (l t)).re = Real.exp (l t).re := fun t ht => by
    have h := C.lcj _ (re_ball ht)
    rw [Complex.conj_ofReal] at h
    have h' := Complex.conj_eq_iff_re.1 h.symm
    calc (Complex.exp (l t)).re = (Complex.exp (((l t).re : ℝ) : ℂ)).re := by rw [h']
      _ = _ := by rw [← Complex.ofReal_exp]; rfl
  have h1 := null_pre (f := fun t : ℝ => (L t).re) (f' := fun t : ℝ => (Complex.exp (l t)).re) (S := {t : ℝ | |t| < R}) (N := N)
    (isOpen_lt continuous_abs continuous_const).measurableSet
    (fun t ht => (C.hasDeriv (re_ball ht)).real_of_complex.hasDerivWithinAt)
    (Complex.continuous_re.comp_continuousOn (Complex.continuous_exp.comp_continuousOn
      (C.lhol.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => re_ball ht)))
    (fun s hs t ht h => by
      have h2 : L s = L t := by rw [C.real hs, C.real ht]; exact congrArg _ h
      exact Complex.ofReal_injective (C.inj (re_ball hs) (re_ball ht) h2))
    (fun t ht => by rw [hr t ht]; exact (Real.exp_pos _).ne') hN
  exact h1

end Cht

end IGBlueprint.Lib.N63_6Fin
