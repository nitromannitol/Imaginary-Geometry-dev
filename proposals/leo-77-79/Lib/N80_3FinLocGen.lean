import IGBlueprint.Lib.N25_3
import IGBlueprint.Lib.N26_1FinTiltB
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 80.3, `LocalStep`: a window which is known at an observation, with a Green conditional law, is local

`local_of_green`: from the conditional law of the whole field given a large record to `LocalExperiment` of 25.3.
`known_inside`: a window which is a function of the field and whose wall stays in `O` is a function of the field in `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Loc

open IGBlueprint

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Window} {m : ℂ → ℝ} {h M : Ω → Fld U} {A : Ω → Window}

omit [IsProbabilityMeasure P] in
theorem recorded_of_read {X : Type} [MeasurableSpace X] {Y : Type} [MeasurableSpace Y] {F : Ω → X} {f : X → Y} (hf : Measurable f)
    (hm : AEMeasurable (fun x => f (F x)) P) : Recorded P (readSigma P F) (fun x => f (F x)) := by
  refine ⟨hm, fun B hB => ⟨hm.mk _ ⁻¹' B, N42_1Fin.mem_readSigma.2 ⟨hm.measurable_mk hB, F ⁻¹' (f ⁻¹' B), ⟨_, hf hB, rfl⟩, ?_⟩, ?_⟩⟩
  · filter_upwards [hm.ae_eq_mk] with x hx
    rw [mem_preimage, ← hx]; rfl
  · filter_upwards [hm.ae_eq_mk] with x hx
    rw [mem_preimage, mem_preimage, ← hx]

/-- **The conditional law given a large record makes the window local.** -/
theorem local_of_green (hG : G ≤ mΩ) (hh : AEMeasurable h P) (hA : Measurable[G] A) (hM : GreenGiven P G h M (points ∘ A))
    (hH : ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x))) : LocalExperiment (.proper U m) P h A := by
  obtain ⟨M₀, hM₀, he⟩ := N26_1Fin.exists_mean_version hM
  have hA' : AEMeasurable A P := (hA.mono hG le_rfl).aemeasurable
  have hMa : AEMeasurable M P := hM.1
  let F : Ω → Window × Fld U := fun x => (A x, M x)
  let F₀ : Ω → Window × Fld U := fun x => (A x, M₀ x)
  have hF₀ : Measurable[G] F₀ := hA.prodMk hM₀
  have hF₀' : Measurable F₀ := hF₀.mono hG le_rfl
  have hσ : readSigma P F = readSigma P F₀ := N42_1Fin.readSigma_congr (he.mono fun x hx => Prod.ext rfl hx)
  have hFm : AEMeasurable F P := hA'.prodMk hMa
  have hg0 : Measurable[G] fun _ : Ω => (0 : Fld U) := @measurable_const _ _ _ G _
  have hg := N27_3K1.green_shift hG hh hM₀ he hM₀ he hM
  have hS : SplitMean (.proper U m) P (readSigma P F) h A M := by
    refine ⟨recorded_of_read (F := F) measurable_fst hA', hMa, recorded_of_read (F := F) measurable_snd hMa, hH, ?_⟩
    refine ⟨aemeasurable_const, fun B _ => ⟨{_x | (0 : Fld U) ∈ B}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩, fun φ => ?_⟩
    have hc : StronglyMeasurable[observed F₀] fun x => charGaussian 0 (greenCov (points (A x)) φ φ) := by
      have h1 : Measurable fun q : Window × Fld U => charGaussian 0 (greenCov (points q.1) φ φ) := by
        have := (N25_4Fin.measurable_gc (φ : ℂ → ℝ)).comp (measurable_fst : Measurable (Prod.fst : Window × Fld U → Window))
        have hc : Continuous fun v : ℝ => charGaussian 0 v := by unfold charGaussian; fun_prop
        exact hc.measurable.comp this
      exact (h1.comp (comap_measurable F₀)).stronglyMeasurable
    have hi : Integrable (fun x => cis ((h x - M x) φ)) P := by
      have h1 : AEMeasurable (fun x => h x φ - M x φ) P :=
        ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh).sub ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hMa)
      have hcc : Continuous cis := by unfold cis; fun_prop
      exact Integrable.of_bound (hcc.measurable.comp_aemeasurable h1).aestronglyMeasurable 1 (ae_of_all _ fun x => (by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]))
    have h1 : P[fun x => cis ((h x - M x) φ) | G] =ᵐ[P] fun x => charGaussian 0 (greenCov (points (A x)) φ φ) := by
      refine (hg.2.2 φ).trans (ae_of_all _ fun x => ?_)
      show charGaussian ((M x - M x) φ) _ = _
      rw [sub_self]; rfl
    rw [hσ]
    refine (N42_1Fin.condExp_readSigma hF₀' hi).trans ?_
    refine (condExp_condExp_of_le hF₀.comap_le hG).symm.trans ((condExp_congr_ae h1).trans ?_)
    have h2 : Integrable (fun x => charGaussian 0 (greenCov (points (A x)) φ φ)) P := integrable_condExp.congr h1
    exact (condExp_of_stronglyMeasurable hF₀'.comap_le hc h2).eventuallyEq
  exact ⟨⟨Ω, mΩ, P⟩, h, M, A, ⟨hh.prodMk hA', rfl⟩, hS⟩

/-- **A window which is a function of the field and whose wall stays in `O` is a function of the field in `O`.** -/
theorem known_inside {O : Window} (hb : (Background.proper U m).valid) (hh : HasLawOn P h (gffLaw U m)) (hO : O ≤ U)
    (hA : AEMeasurable A P) (hAU : ∀ᵐ x ∂P, A x ≤ U) {f : Fld U → Window} (hf : Measurable f) (hfA : ∀ᵐ x ∂P, A x = f (h x))
    (hl : LocalExperiment (.proper U m) P h A) (hw : ∀ᵐ x ∂P, points U \ points (A x) ⊆ points O) {B : Set Window} (hB : MeasurableSet B) :
    ∃ C : Set (Fld O), MeasurableSet C ∧ ∀ᵐ x ∂P, A x ∈ B ↔ restrictField O (h x) ∈ C := by
  have hU : U ≠ ⊤ := by
    rcases hb with h1 | h1
    · exact h1.2.1
    · exact absurd h1.2.2 id
  have hlaw : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
  have hall : ∀ᵐ x ∂P, (Background.proper U m).allowed (A x) := hAU.mono fun x hx => ⟨hx, fun h => absurd h hU⟩
  have hc := (((N25_3.n25_3 (.proper U m) P h hb inferInstance (hlaw ▸ hh)).1 A hA hall).1 hl) O hO B hB
  let E := {x | (Background.proper U m).wall (A x) ⊆ points O ∧ A x ∈ B}
  let Y : Ω → ℝ := E.indicator fun _ => 1
  have hE : ∀ᵐ x ∂P, (x ∈ E ↔ h x ∈ f ⁻¹' B) := by
    filter_upwards [hw, hfA] with x h1 h2
    show (_ ∧ A x ∈ B) ↔ f (h x) ∈ B
    rw [h2] at h1 ⊢
    exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
  -- the event is known from the field
  have h1 : P[Y | readSigma P h] =ᵐ[P] Y := by
    let S := hh.1.mk h ⁻¹' (f ⁻¹' B)
    have hSm : MeasurableSet S := hh.1.measurable_mk (hf hB)
    have hS : MeasurableSet[readSigma P h] S := N42_1Fin.mem_readSigma.2 ⟨hSm, h ⁻¹' (f ⁻¹' B), ⟨_, hf hB, rfl⟩, by
      filter_upwards [hh.1.ae_eq_mk] with x hx
      show hh.1.mk h x ∈ f ⁻¹' B ↔ h x ∈ f ⁻¹' B
      rw [← hx]⟩
    have hYS : Y =ᵐ[P] S.indicator fun _ => 1 := by
      filter_upwards [hE, hh.1.ae_eq_mk] with x h3 h4
      have : x ∈ E ↔ x ∈ S := h3.trans (by show h x ∈ f ⁻¹' B ↔ hh.1.mk h x ∈ f ⁻¹' B; rw [← h4])
      by_cases h5 : x ∈ E
      · rw [show Y x = 1 from indicator_of_mem h5 _, indicator_of_mem (this.1 h5)]
      · rw [show Y x = 0 from indicator_of_notMem h5 _, indicator_of_notMem fun h => h5 (this.2 h)]
    refine (condExp_congr_ae hYS).trans (EventuallyEq.trans ?_ hYS.symm)
    exact (condExp_of_stronglyMeasurable (N42_1Fin.readSigma_le h) (stronglyMeasurable_const.indicator hS)
      ((integrable_const 1).indicator hSm)).eventuallyEq
  let k := P[Y | readSigma P ((Background.proper U m).gauge.localize O ∘ h)]
  have h2 : Y =ᵐ[P] k := h1.symm.trans hc
  have hk : MeasurableSet[readSigma P ((Background.proper U m).gauge.localize O ∘ h)] (k ⁻¹' {1}) :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 1)
  obtain ⟨-, _, ⟨C, hC, rfl⟩, h3⟩ := N42_1Fin.mem_readSigma.1 hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [h2, h3, hw] with x h4 h5 h6
  have h7 : A x ∈ B ↔ x ∈ E := ⟨fun h => ⟨h6, h⟩, fun h => h.2⟩
  refine h7.trans (Iff.trans ?_ h5)
  show x ∈ E ↔ k x = 1
  rw [← h4]
  by_cases h8 : x ∈ E
  · exact ⟨fun _ => indicator_of_mem h8 _, fun _ => h8⟩
  · exact ⟨fun h => absurd h h8, fun h => by rw [show Y x = 0 from indicator_of_notMem h8 _] at h; exact absurd h zero_ne_one⟩

end IGBlueprint.Lib.N80_3Fin.Loc
