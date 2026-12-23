import IGBlueprint.Lib.N48_2FinChr
import IGBlueprint.Lib.N34_5FinPrjRec

/-!
# Node 48.2: the law of the field in the chart of a component, given the rest

`law_side`: the plane field `H` is Gaussian on `O` with the mean `M` given the record `Q`, and `D` is a union of components of `O` which is read
from the record. In a chart of `D` the field has the law with the mean `M` in this chart and the free boundary form of the half-plane
kernel, given the record and the field on the window outside `D`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open LQGMetric (ZBAdmissible measurable_distOn_apply)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (Seen Ker)
open IGBlueprint.Lib.N32_3FinSp (sig_le sig_mono seen_aem seen_fst mean_aesm Wgt wgt_field cis_neg_mul)
open IGBlueprint.Lib.N4_7Inv (fam)

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Ω → X} {H₀ M : Ω → PlaneField} {O D : Ω → Window}

/-- The record and the field outside the window `D`. -/
abbrev Rest (Q : Ω → X) (D : Ω → Window) (H₀ : Ω → PlaneField) : Ω → X × Patch := Seen Q (fun x => cls (D x)) H₀

theorem meas_cls : Measurable cls := N34_5FinPrj.meas_winA

omit [IsProbabilityMeasure P] in
theorem rest_read (hD : Recovers P Q D) : Recovers P Q fun x => cls (D x) := by
  obtain ⟨h1, f, h2, h3⟩ := hD
  exact ⟨h1, cls ∘ f, meas_cls.comp h2, h3.mono fun x hx => congrArg cls hx⟩

/-- The character of one test on the component. -/
theorem side_char (hH : AEMeasurable H₀ P) (hK : Ker P Q H₀ M O) (hD : Recovers P Q D)
    (hS : ∀ᵐ x ∂P, D x ≤ O x ∧ ∀ p ∈ points (O x), p ∈ closure (points (D x)) → p ∈ points (D x)) (φ : PlaneTest) :
    ∀ᵐ x ∂P, tsupport φ ⊆ points (D x) → P[fun x => cis (H₀ x φ) | readSigma P (Rest Q D H₀)] x =
      charGaussian (M x φ) (greenCov (points (D x)) φ φ) := by
  have h1 := side_law hH (rest_read hD) hD hK (hS.mono fun x hx => sides_cls hx.1 hx.2) φ
  have hle := sig_mono (seen_fst (rest_read hD) hH)
  have hM := (Wgt.char (mean_aesm hK.law φ)).mono hle
  have hint : Integrable (fun x => cis ((H₀ x - M x) φ)) P :=
    (Wgt.char (G := inferInstance) (((N32_3FinSp.pair_aem hH φ).sub (N32_3FinSp.pair_aem hK.law.1 φ)).aestronglyMeasurable)).int
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := readSigma P (Rest Q D H₀)) (ContinuousLinearMap.mul ℝ ℂ) hM.1
    (g := fun x => cis ((H₀ x - M x) φ)) ?_ ?_
  · filter_upwards [h1, h2] with x a b hx
    have e : (fun x => (ContinuousLinearMap.mul ℝ ℂ) (cis (M x φ)) (cis ((H₀ x - M x) φ))) = fun x => cis (H₀ x φ) := funext fun x => by
      show cis (M x φ) * cis (H₀ x φ - M x φ) = _
      rw [← N42_1Fin.cis_add, add_sub_cancel]
    rw [e] at b
    rw [b, N27_3K1.charG_eq, ← a hx]
    exact mul_comm _ _
  · exact ((hM.mono (sig_le _)).int_mul (hint)).congr (ae_of_all _ fun x => rfl)
  · exact hint

/-- **The characters in a fibre**, for all charts of the component at once. -/
theorem fib_side (hH : AEMeasurable H₀ P) (hK : Ker P Q H₀ M O) (hD : Recovers P Q D)
    (hS : ∀ᵐ x ∂P, D x ≤ O x ∧ ∀ p ∈ points (O x), p ∈ closure (points (D x)) → p ∈ points (D x))
    {K : X × Patch → Measure PlaneField} (hG : Given P (Rest Q D H₀) H₀ K) :
    ∀ᵐ x ∂P, ∀ (γ : ℂ → ℂ) (β : ℂ → ℝ), IsConformalBijection γ (hWin : Set ℂ) (D x : Set ℂ) → ContinuousOn β H → ∀ φ : HTest,
      ∫ T, cis (pullAdd hWin γ β T φ) ∂K (Rest Q D H₀ x) = charGaussian (pullAdd hWin γ β (M x) φ) (greenCov H φ φ) := by
  have h1 : ∀ᵐ x ∂P, ∀ i : ℕ, tsupport (fam i : ℂ → ℝ) ⊆ points (D x) → ∫ T, cis (T (fam i)) ∂K (Rest Q D H₀ x) =
      charGaussian (M x (fam i)) (greenCov (points (D x)) (fam i) (fam i)) := by
    rw [ae_all_iff]; intro i
    filter_upwards [N27_3K1.fib_condExp hG (meas_cis_apply (fam i)) fun x => (N27_1Fin.norm_cis_one _).le, side_char hH hK hD hS (fam i)]
      with x h2 h3 h4
    rw [← h2, h3 h4]
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (Rest Q D H₀ x)) := ae_of_ae_map hG.1 hG.2.2.2.1
  filter_upwards [h1, hK.adm, hS, hp] with x h2 h3 hs h4 γ β hγ hβ φ
  have h3' : ZBAdmissible (D x) := InteractingSLE.GFF.zbAdmissible_mono hs.1 h3
  -- the character of the push
  have key : ∫ T, cis (T (psh hγ φ)) ∂K (Rest Q D H₀ x) = charGaussian (M x (psh hγ φ)) (greenCov H φ φ) := by
    obtain ⟨i, ψ, hψ, hi⟩ := exists_seq hγ φ
    have hcont : ∀ T : PlaneField, Tendsto (fun n => T (psh hγ (ψ n))) atTop (𝓝 (T (psh hγ φ))) := fun T => by
      have h5 : Continuous fun χ : HTest => T (psh hγ χ) :=
        T.continuous.comp ((N2_3R.incl (D x) ⊤).continuous.comp (confPushTest hγ).continuous)
      exact (h5.tendsto φ).comp hψ
    have h5 := (N42_1Fin.cov_tendsto QuantumZipper.isOpen_H subset_rfl (N42_1Fin.tendsto_cov_gen hψ QuantumZipper.isOpen_H subset_rfl) φ).1
    have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
    have h7 := (hcc.tendsto _).comp ((hcont (M x)).prodMk_nhds h5)
    have h8 : Tendsto (fun n => ∫ T, cis (T (psh hγ (ψ n))) ∂K (Rest Q D H₀ x)) atTop (𝓝 (∫ T, cis (T (psh hγ φ)) ∂K (Rest Q D H₀ x))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
        (integrable_const _) (fun k => ae_of_all _ fun h => (N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
      · exact (meas_cis_apply _).aestronglyMeasurable
      · exact (N27_1Fin.cis_cont.tendsto _).comp (hcont T)
    refine tendsto_nhds_unique h8 (h7.congr fun n => ?_)
    show charGaussian (M x (psh hγ (ψ n))) (N42_1Fin.gc _ (ψ n) (ψ n)) = _
    have h9 := psh_cov hγ h3' (fun p hp _ => hp) (ψ n)
    have e : {w | w ∈ H ∧ γ w ∈ points (D x)} = H := by
      ext w; exact ⟨fun h => h.1, fun h => ⟨h, hγ.2.mapsTo h⟩⟩
    rw [e] at h9
    rw [hi n, h2 (i n) (by rw [← hi n]; exact psh_supp hγ _), ← hi n, h9]
    rfl
  rw [pull_apply hγ hβ]
  have e : ∀ T : PlaneField, cis (pullAdd hWin γ β T φ) = cis (T (psh hγ φ)) * cis (∫ z, β z * φ z) := fun T => by
    rw [pull_apply hγ hβ, N42_1Fin.cis_add]
  simp only [e]
  rw [integral_mul_const, key, N27_3K1.charG_eq, N27_3K1.charG_eq (_ + _), N42_1Fin.cis_add, mul_assoc]

/-- **The law of the field in the chart of a component, given the rest.** -/
theorem law_side (hH : AEMeasurable H₀ P) (hK : Ker P Q H₀ M O) (hD : Recovers P Q D)
    (hS : ∀ᵐ x ∂P, D x ≤ O x ∧ ∀ p ∈ points (O x), p ∈ closure (points (D x)) → p ∈ points (D x))
    {E : Set Ω} (hE : Known P (readSigma P (Rest Q D H₀)) E) (hEm : NullMeasurableSet E P) {ψ : Ω → ℂ → ℂ} {β : Ω → ℂ → ℝ}
    (h1 : ∀ᵐ x ∂P, x ∈ E → IsConformalBijection (ψ x) (hWin : Set ℂ) (D x : Set ℂ) ∧ ContinuousOn (β x) H)
    (r1 : ∀ w ∈ H, Recovers (P.restrict E) (Rest Q D H₀) fun x => ψ x w)
    (r2 : ∀ w ∈ H, Recovers (P.restrict E) (Rest Q D H₀) fun x => β x w)
    {S : Type} [MeasurableSpace S] {s : Ω → S} (hs : Recovers (P.restrict E) (Rest Q D H₀) s) {κ : S → Measure HField}
    (hκ : Measurable κ) (hκp : ∀ s, IsProbabilityMeasure (κ s))
    (hch : ∀ᵐ x ∂P, x ∈ E → ∀ φ : HTest, ∫ T, cis (T φ) ∂κ (s x) = charGaussian (pullAdd hWin (ψ x) (β x) (M x) φ) (greenCov H φ φ)) :
    Given (P.restrict E) s (fun x => pullAdd hWin (ψ x) (β x) (H₀ x)) κ := by
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : Nonempty PlaneField := ⟨0⟩
  have hG := N22_1Fin.given_condDistrib (P := P) (seen_aem (rest_read hD) hH) hH
  refine given_chart hG hE hEm (h1.mono fun x hx h => ⟨(hx h).1.1, (hx h).1.2.injOn, (hx h).2⟩) r1 r2 hs hκ hκp ?_
  filter_upwards [fib_side hH hK hD hS hG, h1, hch] with x a b c hx φ
  rw [c hx φ]
  exact a _ _ (b hx).1 (b hx).2 φ

end IGBlueprint.Lib.N48_2Fin
