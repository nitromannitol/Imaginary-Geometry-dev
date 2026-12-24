import IGBlueprint.Lib.N26_1FinTiltB
import IGBlueprint.Lib.N27_5BankDomain

/-!
The mean of a Gaussian splitting is unique, and a level ray of the line in a proper domain is read from
a canonical ray of the plane.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped NNReal Real Classical
namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib

/-- **The mean of a Green splitting is unique.** If `h - M` and `h - N` are both centred with the same
Green covariance given `G`, and `M`, `N` are read by `G`, then `M = N` almost surely. -/
theorem mean_eq_of_green {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {U : Window} {h M N : Ω → Fld U} {v : Ω → Set ℂ}
    (hh : AEMeasurable h P)
    (hMm : ∀ φ : Test U, AEStronglyMeasurable[G] (fun x => M x φ) P)
    (hNm : ∀ φ : Test U, AEStronglyMeasurable[G] (fun x => N x φ) P)
    (hM : GreenGiven P G (fun x => h x - M x) (fun _ => 0) v)
    (hN : GreenGiven P G (fun x => h x - N x) (fun _ => 0) v) : M =ᵐ[P] N := by
  have hcisc : Continuous cis := by unfold cis; fun_prop
  have hcis_add (a c : ℝ) : cis (a + c) = cis a * cis c := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn (a : ℝ) : ‖cis a‖ = 1 := by
    unfold cis
    simp [Complex.norm_exp]
  have hint (φ : Test U) : Integrable (fun x => cis (h x φ)) P :=
    (integrable_const (1 : ℝ)).mono'
      (hcisc.measurable.comp_aemeasurable
        ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh)).aestronglyMeasurable
      (ae_of_all _ fun _ => (hn _).le)
  have key : ∀ {M : Ω → Fld U}, (∀ φ : Test U, AEStronglyMeasurable[G] (fun x => M x φ) P) →
      GreenGiven P G (fun x => h x - M x) (fun _ => 0) v → ∀ φ : Test U,
      P[fun x => cis (h x φ) | G] =ᵐ[P]
        fun x => cis (M x φ) * charGaussian 0 (greenCov (v x) φ φ) := by
    intro M hMm hM φ
    have e : (fun x => cis (h x φ)) = (fun x => cis (M x φ)) * fun x => cis ((h x - M x) φ) := by
      funext x
      rw [Pi.mul_apply, ← hcis_add]
      congr 1
      show h x φ = M x φ + (h x φ - M x φ)
      ring
    have h1 : AEStronglyMeasurable[G] (fun x => cis (M x φ)) P :=
      hcisc.comp_aestronglyMeasurable (hMm φ)
    have h2 : Integrable (fun x => cis ((h x - M x) φ)) P := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ => (hn _).le)
      refine hcisc.comp_aestronglyMeasurable ?_
      exact ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh).aestronglyMeasurable.sub
        ((hMm φ).mono hG)
    have h4 : Integrable ((fun x => cis (M x φ)) * fun x => cis ((h x - M x) φ)) P := by
      rw [← e]; exact hint φ
    have h3 := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (m := G)
      (μ := P) h1 h4 h2
    rw [e]
    refine h3.trans ?_
    filter_upwards [hM.2.2 φ] with x hx
    show cis (M x φ) * P[fun x => cis ((h x - M x) φ) | G] x = _
    rw [hx]
    rfl
  refine N26_1Fin.field_ae_eq fun φ => ?_
  have hc (φ : Test U) : ∀ᵐ x ∂P, cis (M x φ) = cis (N x φ) := by
    filter_upwards [key hMm hM φ, key hNm hN φ] with x h1 h2
    have h3 := h1.symm.trans h2
    refine mul_right_cancel₀ ?_ h3
    unfold charGaussian
    exact Complex.exp_ne_zero _
  filter_upwards [hc φ, hc (Real.sqrt 2 • φ)] with x h1 h2
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have hint2 (a c : ℝ) (hac : cis a = cis c) : ∃ k : ℤ, a = c + k * (2 * π) := by
    unfold cis at hac
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hac
    refine ⟨k, ?_⟩
    have h4 := congrArg Complex.im hk
    simpa using h4
  obtain ⟨k, hk⟩ := hint2 _ _ h1
  obtain ⟨l, hl⟩ := hint2 _ _ h2
  have h5 : Real.sqrt 2 * (k : ℝ) = l := by
    have h6 : (Real.sqrt 2 * k - l) * (2 * π) = 0 := by
      rw [hk] at hl
      linear_combination hl
    rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · exact absurd h7 (by positivity)
  have hk0 : k = 0 := by
    by_contra hk0
    have h7 : Irrational (Real.sqrt 2 * (k : ℝ)) := irrational_sqrt_two.mul_intCast hk0
    exact h7.ne_int l h5
  rw [hk, hk0]
  simp

/-- A level ray of the line in a proper domain is the exit ray of a turn of a canonical ray of the
plane. -/
theorem canon_source {p : Seed} (hp : p.good) (hq : p.q < 4) {U W : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hW : exitWindow W U) :
    ∀ᵐ y ∂exitJoint p m W U, ∃ e : PlaneRay, N27_5.GoodRay e ∧ e.canonical ∧ ∃ j : ℤ,
      y.1 = (e.addIndex j).exitRay W := by
  obtain ⟨Ω, mΩ, hΩ, hne, ν, hν, hν0, Φ, g, hΦ, hg, hProb, hLaw, hAC, hRead⟩ :=
    Lib.N22_1.exitFullWitness p hp U W m hU hW
  letI := mΩ
  letI := hΩ
  letI := hne
  letI := hProb
  letI : IsProbabilityMeasure (ν.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hlaw : ∀ᵐ e ∂p.rayLaw, N27_5.GoodRay e ∧ e.canonical := by
    filter_upwards [N27_5.ae_rayGood hp hq, Lib.N21_2.rayLaw_canonical p hp] with e a b
    exact ⟨a, b⟩
  have hg' : ∀ᵐ ω ∂ν, N27_5.GoodRay (g ω) ∧ (g ω).canonical :=
    ae_of_ae_map hg.aemeasurable (hAC.ae_le hlaw)
  have hSource : ∀ᵐ ω ∂ν, ∃ e : PlaneRay, N27_5.GoodRay e ∧ e.canonical ∧ ∃ j : ℤ,
      (Φ ω).1 = (e.addIndex j).exitRay W := by
    filter_upwards [hRead, hg'] with ω h hgω
    obtain ⟨i, hi⟩ := h.2
    exact ⟨g ω, hgω.1, hgω.2, i, hi⟩
  rw [← hLaw]
  exact Lib.N22_1.ae_map_continuous_pair_sigmaFinite
    (A := fun y => ∃ e : PlaneRay, N27_5.GoodRay e ∧ e.canonical ∧ ∃ j : ℤ,
      y.1 = (e.addIndex j).exitRay W)
    hΦ.aemeasurable (hRead.mono fun _ h => h.1) hSource

end IGBlueprint.PrintedIV.P8d
