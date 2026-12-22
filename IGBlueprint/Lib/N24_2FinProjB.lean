import IGBlueprint.Lib.N24_2FinProj

/-!
# Node 24.2: the projection test from the shift law

`proj_of_shift`: over the known event that the supports of an orthonormal list survive, the shift
law factors the joint characters of the coefficients and the remainder, so the coefficients are
standard Gaussian given the record and the remainder.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin LQGMetric

theorem cis_eq' (x : ℝ) : cis x = Complex.exp ((x : ℂ) * Complex.I) := rfl

theorem cis_eq'' (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) = cis x := by rw [cis_eq', mul_comm]

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- A constant conditional value from the integrals over the rectangles. -/
theorem condExp_const_of_rect {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {R : Ω → DiskField}
    (hR : Measurable R) {S : Set Ω} (hS : MeasurableSet[G] S) {Y : Ω → ℂ} (hY : Integrable Y P) {c : ℂ}
    (h : ∀ B C, MeasurableSet[G] B → MeasurableSet C → ∫ ω in (B ∩ R ⁻¹' C) ∩ S, (Y ω - c) ∂P = 0) :
    ∀ᵐ ω ∂P, ω ∈ S → P[Y | G ⊔ observed R] ω = c := by
  have hJ : G ⊔ observed R ≤ mΩ := sup_le hG hR.comap_le
  have hint : Integrable (fun ω => Y ω - c) P := hY.sub (integrable_const _)
  have hgen : G ⊔ observed R = MeasurableSpace.generateFrom
      {E | ∃ B C, MeasurableSet[G] B ∧ MeasurableSet C ∧ E = B ∩ R ⁻¹' C} := by
    refine le_antisymm (sup_le (fun B hB => ?_) (fun E hE => ?_)) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, MeasurableSet.univ, by simp⟩
    · obtain ⟨C, hC, rfl⟩ := hE
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ, C, MeasurableSet.univ, hC, by simp⟩
    · rintro _ ⟨B, C, hB, hC, rfl⟩
      exact (le_sup_left (a := G) _ hB).inter (le_sup_right (b := observed R) _ ⟨C, hC, rfl⟩)
  have hpi : IsPiSystem {E | ∃ B C, MeasurableSet[G] B ∧ MeasurableSet C ∧ E = B ∩ R ⁻¹' C} := by
    rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    refine ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have hS0 : ∫ ω in S, (Y ω - c) ∂P = 0 := by
    have := h univ univ MeasurableSet.univ MeasurableSet.univ
    simpa using this
  have hclaim : ∀ E, MeasurableSet[G ⊔ observed R] E → ∫ ω in E ∩ S, (Y ω - c) ∂P = 0 := by
    intro E hE
    refine MeasurableSpace.induction_on_inter (m := G ⊔ observed R)
      (C := fun E _ => ∫ ω in E ∩ S, (Y ω - c) ∂P = 0) hgen hpi ?_ ?_ ?_ ?_ E hE
    · simp
    · rintro _ ⟨B, C, hB, hC, rfl⟩
      exact h B C hB hC
    · intro t ht h0
      have htm : MeasurableSet t := hJ _ ht
      have := integral_inter_add_sdiff (μ := P) (s := S) (f := fun ω => Y ω - c) htm hint.integrableOn
      rw [inter_comm S t, h0, zero_add, hS0] at this
      rw [show tᶜ ∩ S = S \ t by ext ω; simp [and_comm]]
      exact this
    · intro f hdisj hfm hf
      have hfm' : ∀ i, MeasurableSet (f i ∩ S) := fun i => (hJ _ (hfm i)).inter (hG _ hS)
      rw [iUnion_inter, integral_iUnion hfm' (fun i j hij => (hdisj hij).mono inter_subset_left
        inter_subset_left) hint.integrableOn]
      simp [hf]
  set g : Ω → ℂ := S.indicator fun ω => Y ω - c with hgdef
  have hSJ : MeasurableSet[G ⊔ observed R] S := le_sup_left (a := G) _ hS
  have hg0 : (0 : Ω → ℂ) =ᵐ[P] P[g | G ⊔ observed R] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hJ (hint.indicator (hG _ hS))
      (fun _ _ _ => integrableOn_zero) (fun E hE _ => ?_) aestronglyMeasurable_zero
    rw [hgdef, setIntegral_indicator (hG _ hS), hclaim E hE]
    simp
  have hind := condExp_indicator (m := G ⊔ observed R) hint hSJ
  have hsub := condExp_sub (m := G ⊔ observed R) hY (integrable_const (c : ℂ))
  rw [condExp_const hJ] at hsub
  filter_upwards [hg0, hind, hsub] with ω h0 hi hs hω
  rw [← hgdef] at hi
  rw [hi, indicator_of_mem hω, Pi.zero_apply] at h0
  exact sub_eq_zero.1 (h0.trans hs).symm

/-- **The projection test from the shift law.** -/
theorem proj_of_shift {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {h : Ω → DiskField}
    (hh : Measurable h) {A : Ω → Set ℂ} {m : ℂ → ℝ} (hm : Harmonic D m)
    (hkn : ∀ K : Set ℂ, IsCompact K → ∃ E, MeasurableSet[G] E ∧ ∀ᵐ ω ∂P, ω ∈ E ↔ K ⊆ A ω)
    (hS : ShiftLaw P G h A) : ProjectionTest P G h m A := by
  intro n v hv u
  dsimp only
  have hRm : Measurable (remainder v m ∘ h) := (N4_1.measurable_remainder v m).comp hh
  obtain ⟨S, hSG, hSA⟩ := hkn (⋃ i, tsupport (v i))
    (isCompact_iUnion fun i => (v i).hasCompactSupport)
  let θ : Ω → ℝ := fun ω => ∑ i, u i * coefficients v m (h ω) i
  set c : ℝ := Real.exp (-(∑ i, u i ^ 2) / 2) with hcdef
  have hcm : ∀ i, Measurable fun ω => coefficients v m (h ω) i := fun i =>
    (measurable_pi_apply i).comp ((N4_1.measurable_coefficients v m).comp hh)
  have hθm : Measurable θ := Finset.measurable_sum _ fun i _ => (hcm i).const_mul _
  have hYi : Integrable (fun ω => cis (θ ω)) P :=
    Integrable.of_bound (measurable_cis'.comp hθm).aestronglyMeasurable 1
      (ae_of_all _ fun y => (N22_1Fin.norm_cis _).le)
  -- the joint characters on known events inside the good event
  have hkey : ∀ (u' : Fin n → ℝ) (B : Set Ω), MeasurableSet[G] B → ∀ φ : DiskTest,
      ∫ ω in B ∩ S, cis (∑ i, u' i * coefficients v m (h ω) i) *
        Complex.exp (Complex.I * ((remainder v m (h ω) φ : ℝ) : ℂ)) ∂P =
      ((Real.exp (-(∑ i, u' i ^ 2) / 2) : ℝ) : ℂ) *
        ∫ ω in B ∩ S, Complex.exp (Complex.I * ((remainder v m (h ω) φ : ℝ) : ℂ)) ∂P := by
    intro u' B hB φ
    have h1 := hS (p0 v φ) (cmb v u') (B ∩ S) (hB.inter hSG) (by
      filter_upwards [hSA] with ω h2 hω
      exact tsupport_cmb v u' fun i => (subset_iUnion (fun i => tsupport (v i)) i).trans (h2.1 hω.2))
    rw [lc_cmb v hv] at h1
    simp only [cis_eq'']
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1.trans ?_)
    · show cis _ * cis _ = cis (h ω (p0 v φ + dirTest (cmb v u')))
      rw [map_add, T_p0 v hm, T_cmb v hm, ← cis_add', add_comm]
    · congr 1
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only [T_p0 v hm])
  have hrect : ∀ B C, MeasurableSet[G] B → MeasurableSet C →
      ∫ ω in (B ∩ (remainder v m ∘ h) ⁻¹' C) ∩ S, (cis (θ ω) - (c : ℂ)) ∂P = 0 := by
    intro B C hB hC
    have hp : ∀ p : RatIdx, ∫ ω, Complex.exp ((θ ω : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((remainder v m ∘ h) ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) =
        c * ∫ ω, Complex.exp (Complex.I * ((remainder v m ∘ h) ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) :=
      fun p => hkey u B hB (ratTest p)
    have hq : ∀ p : RatIdx, ∫ ω, Complex.exp ((-θ ω : ℝ) * Complex.I) *
        Complex.exp (Complex.I * ((remainder v m ∘ h) ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) =
        c * ∫ ω, Complex.exp (Complex.I * ((remainder v m ∘ h) ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) :=
      fun p => by
        have h1 := hkey (-u) B hB (ratTest p)
        simp only [Pi.neg_apply, neg_sq, neg_mul, Finset.sum_neg_distrib] at h1
        exact h1
    have key := setIntegral_cis_eq (μ := P.restrict (B ∩ S)) hRm hθm (Real.exp_nonneg _) hp hq hC
    have hset : (B ∩ (remainder v m ∘ h) ⁻¹' C) ∩ S = (remainder v m ∘ h) ⁻¹' C ∩ (B ∩ S) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage]
      tauto
    have key' : ∫ ω in (remainder v m ∘ h) ⁻¹' C, cis (θ ω) ∂P.restrict (B ∩ S) =
      c * (P.restrict (B ∩ S)).real ((remainder v m ∘ h) ⁻¹' C) := key
    rw [hset, ← Measure.restrict_restrict (hRm hC), integral_sub, key', setIntegral_const]
    · rw [Complex.real_smul]
      ring
    · exact hYi.restrict.restrict
    · exact integrable_const _
  have hfin := condExp_const_of_rect hG hRm hSG hYi hrect
  filter_upwards [hfin, hSA] with ω h1 h2 hsupp
  refine (h1 (h2.2 (iUnion_subset hsupp))).trans ?_
  simp only [charGaussian, hcdef]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N24_2Fin
