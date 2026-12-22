import IGBlueprint.Lib.N25_3_EmptyMean
import IGBlueprint.Lib.N25_3_RestoreAtom
import IGBlueprint.Lib.N25_3_FullWindow

/-! 25.3: restore the deterministic mean on the full window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

open LQGMetric Complex

theorem RestoreProper {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : Measurable A) (hle : ∀ x, A x ≤ b.U) (hc : Containment b P h A)
    (hg : Greenian b.U) (ht : b.U ≠ ⊤)
    (hm : Harmonic (points b.U) b.m) (ha₀ : b.gauge = .absolute)
    {M : Ω → Fld b.U} (hs : SplitMean b P
      (readSigma P (fun x => (A x, b.gauge.pin (M x)))) h
      (fun x => (if A x = b.U then (⊥ : Window) else A x)) M) :
    LocalMean b P h A (fun x => if A x = b.U then regular b.U b.m else M x) := by
  have hp : ∀ T : Fld b.U, b.gauge.pin T = T := fun T => by rw [ha₀]; rfl
  have hR : (fun x => (A x, b.gauge.pin (M x))) = fun x => (A x, M x) := by
    funext x; rw [hp]
  rw [hR] at hs
  obtain ⟨_, hM, _, hHar, _, _, hGr⟩ := hs
  set c : Fld b.U := regular b.U b.m with hcdef
  set E : Set Ω := {x | A x = b.U} with hE
  have hEm : MeasurableSet E := ha (FullWindow b.U)
  set M' : Ω → Fld b.U := fun x => if A x = b.U then c else M x with hM'def
  have hM' : AEMeasurable M' P :=
    ⟨fun x => if A x = b.U then c else hM.mk M x,
      Measurable.ite hEm measurable_const hM.measurable_mk,
      hM.ae_eq_mk.mono fun x hx => by simp only [M', hx]⟩
  set S : Ω → Window × Fld b.U := fun x => (A x, M' x) with hSdef
  have hS : AEMeasurable S P := ha.aemeasurable.prodMk hM'
  have hpin : (fun x => (A x, b.gauge.pin (M' x))) = S := by
    funext x; rw [hp]
  have hpinM : b.gauge.pin ∘ M' = M' := funext fun x => hp _
  have hrec : ∀ (X : Type) [MeasurableSpace X] (f : Window × Fld b.U → X), Measurable f →
      AEMeasurable (f ∘ S) P → Recorded P (readSigma P S) (f ∘ S) := by
    intro X _ f hf hfm
    refine ⟨hfm, fun B hB => ?_⟩
    obtain ⟨F, hF, hae⟩ := N25_1.known_readSigma_preimage hS (hf hB)
    exact ⟨F, hF, hae.mono fun x hx => Iff.of_eq hx⟩
  obtain ⟨hHarc, hchar⟩ := EmptyMean hb hh ha hle hc hg ht hm ha₀
  change LocalMean b P h A M'
  unfold LocalMean
  rw [hpin]
  refine ⟨hrec _ Prod.fst measurable_fst ha.aemeasurable, hM', ?_, ?_, aemeasurable_const,
    fun B _ => ?_, fun φ => ?_⟩
  · rw [hpinM]
    exact hrec _ Prod.snd measurable_snd hM'
  · filter_upwards [hHar] with x hx
    by_cases hA : A x = b.U
    · simp only [M', if_pos hA, hA]
      exact hHarc
    · simp only [M', if_neg hA]
      simpa only [if_neg hA] using hx
  · refine ⟨_, ?_, Eventually.of_forall fun _ => Iff.rfl⟩
    rw [preimage_const]
    split_ifs
    exacts [@MeasurableSet.univ Ω (readSigma P S), @MeasurableSet.empty Ω (readSigma P S)]
  · set X : Ω → ℂ := fun x => cis ((h x - M x) φ) with hX
    set X' : Ω → ℂ := fun x => cis ((h x - M' x) φ) with hX'
    have hint : ∀ N : Ω → Fld b.U, AEMeasurable N P →
        Integrable (fun x => cis ((h x - N x) φ)) P := by
      intro N hN
      have h1 : AEMeasurable (fun x => h x φ - N x φ) P :=
        ((measurable_distOn_apply φ).comp_aemeasurable hh.1).sub
          ((measurable_distOn_apply φ).comp_aemeasurable hN)
      refine Integrable.of_bound
        ((show Continuous IGBlueprint.cis by unfold IGBlueprint.cis; fun_prop).measurable.comp_aemeasurable h1).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    have hin : (∫ x in E, X' x ∂P) =
        ∫ _ in E, charGaussian 0 (greenCov (points b.U) φ φ) ∂P := by
      rw [← hchar φ]
      refine setIntegral_congr_fun hEm fun x hx => ?_
      have hx' : A x = b.U := hx
      simp only [X', M', if_pos hx']
      rfl
    have hAt := RestoreAtom (R := fun x => (A x, M x)) (ha.aemeasurable.prodMk hM)
      (D := Prod.fst ⁻¹' {V : Window | V = b.U}) (measurable_fst (FullWindow b.U))
      (z := (b.U, c)) rfl (E := E) hEm rfl (X := X) (X' := X') (hint M hM) (hint M' hM')
      (fun x hx => by
        have hx' : ¬ A x = b.U := hx
        simp only [X', X, M', if_neg hx'])
      hin
    have hSeq : (fun x => if x ∈ E then ((b.U, c) : Window × Fld b.U) else (A x, M x)) = S := by
      funext x
      by_cases hx : A x = b.U
      · rw [if_pos (show x ∈ E from hx)]
        simp only [S, M', if_pos hx, hx, if_true]
      · rw [if_neg (show x ∉ E from hx)]
        simp only [S, M', if_neg hx]
    dsimp only at hAt
    rw [hSeq] at hAt
    refine hAt.trans ?_
    filter_upwards [hGr φ] with x hx
    have h0 : (0 : Fld b.U) φ = 0 := rfl
    by_cases hA : A x = b.U
    · rw [if_pos (show x ∈ E from hA), h0]
      simp only [Function.comp_apply, hA]
    · rw [if_neg (show x ∉ E from hA), hx]
      simp only [Function.comp_apply, if_neg hA]

end IGBlueprint.Lib.N25_3
