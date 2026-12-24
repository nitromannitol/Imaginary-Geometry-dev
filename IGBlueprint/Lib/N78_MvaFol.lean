import IGBlueprint.Lib.N78_MvaBrg
import IGBlueprint.Lib.N78_MvaRec
import IGBlueprint.Lib.N78_MseRec

/-!
# Node 78.1: `FollowStep`

`Rec.kern`: a record has a kernel, its mean is the density. `sigma_on`: on an event on which the second record is read from the first one, both records
together tell no more than the first one. `joint_on`: so the mean given both is there the mean given the first one. `followStep`: the mean given both is odd at
the banks of the smaller set (`N43_5Fin.oddStep`), and `follows_of` reads the values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- A record has the kernel whose mean is the density. -/
theorem Rec.kern {P : Measure HField} [IsProbabilityMeasure P] {K : Type} [MeasurableSpace K] {F : HField → K} {T : K → Set ℂ} {g : K → ℂ → ℝ}
    (R : Rec P F T g) : Kern P F T fun h => regular hWin (g (F h)) := by
  refine ⟨R.meas.aemeasurable, fun O hO _ => R.sets O hO, ae_of_all _ fun _ => R.opens _, ⟨R.green.1, fun B hB => ?_, fun φ => ?_⟩, ?_⟩
  · obtain ⟨A, hA, h⟩ := R.green.2.1 B hB
    exact ⟨A, N42_1Fin.observed_le_readSigma R.meas _ hA, h⟩
  · exact (N42_1Fin.condExp_readSigma R.meas (N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).trans (R.green.2.2 φ)
  · filter_upwards [R.harm, R.int] with h a b
    exact ⟨_, a, fun φ _ => N25_2.regular_apply b φ⟩

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K Y : Type} [MeasurableSpace K] [MeasurableSpace Y]

/-- On the event `F ∈ E` the records `F` and `(F, G)` tell the same. -/
theorem sigma_on {F : Ω → K} {G : Ω → Y} {E : Set K} {f : K → Y} (hE : MeasurableSet E) (hf : Measurable f)
    (h : ∀ᵐ ω ∂P, F ω ∈ E → G ω = f (F ω)) (t : Set Ω) :
    MeasurableSet[readSigma P fun ω => (F ω, G ω)] (F ⁻¹' E ∩ t) ↔ MeasurableSet[readSigma P F] (F ⁻¹' E ∩ t) := by
  constructor
  · intro ht
    obtain ⟨hm, _, ⟨B, hB, rfl⟩, hAB⟩ := N42_1Fin.mem_readSigma.1 ht
    refine N42_1Fin.mem_readSigma.2 ⟨hm, F ⁻¹' (E ∩ (fun k => (k, f k)) ⁻¹' B), ⟨_, hE.inter ((measurable_id.prodMk hf) hB), rfl⟩, ?_⟩
    filter_upwards [hAB, h] with ω h1 h2
    constructor
    · intro h3
      have h4 : (F ω, G ω) ∈ B := h1.1 h3
      exact ⟨h3.1, by show (F ω, f (F ω)) ∈ B; rwa [← h2 h3.1]⟩
    · rintro ⟨h3, h4⟩
      refine h1.2 ?_
      show (F ω, G ω) ∈ B
      rw [h2 h3]; exact h4
  · exact N42_1Fin.readSigma_mono_of (F := fun ω => (F ω, G ω)) (G := F) (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl) _

/-- **The mean given both records**, on the event on which the second one is read from the first one. -/
theorem joint_on {q : ℝ} {w : Word} {F : HField → K} {G : HField → Y} {E : Set K} {f : K → Y} (hF : Measurable F) (hE : MeasurableSet E)
    (hf : Measurable f) (h : ∀ᵐ h ∂w.field q, F h ∈ E → G h = f (F h)) {T : K → Set ℂ} {S : K × Y → Set ℂ} {M₁ M : HField → HField}
    (k₁ : Kern (w.field q) F T M₁) (k : Kern (w.field q) (fun h => (F h, G h)) S M) : ∀ᵐ h ∂w.field q, F h ∈ E → M h = M₁ h := by
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  have hs : MeasurableSet (F ⁻¹' E) := hF hE
  refine (ae_restrict_iff' hs).1 ?_
  refine N30_2AmbientMean.ae_eq_of_tests fun φ => ?_
  have h1 := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := w.field q) (f := fun h : HField => h φ) (s := F ⁻¹' E)
    (N42_1Fin.readSigma_le (P := w.field q) fun h => (F h, G h)) (N42_1Fin.readSigma_le (P := w.field q) F)
    (N42_1Fin.mem_readSigma.2 ⟨hs, _, ⟨Prod.fst ⁻¹' E, measurable_fst hE, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩) (sigma_on hE hf h)
  filter_upwards [h1, ae_restrict_of_ae (k₁.condExp_apply hgff φ), ae_restrict_of_ae (k.condExp_apply hgff φ)] with h a b c
  rw [← b, ← c, a]

/-- **`FollowStep`**, from `JoinReadStep`. -/
theorem followStep_of (hJ : JoinReadStep) : FollowStep := by
  intro q w hq K Y _ _ F G T S g' g E f hE hf R₁ R₂ hEf
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  have hm := N43_5Fin.mean_word q w
  obtain ⟨M, k⟩ := kern_pair hJ hq R₁.meas R₂.meas R₁.kern R₂.kern (by filter_upwards [R₁.thin, R₂.thin] with h a b using ⟨a, b⟩)
  have hM := joint_on R₁.meas hE hf (hEf.mono fun h a b => (a b).1) R₁.kern k
  have hodd := N43_5Fin.oddStep _ _ _ _ _ _ _ _ hm hgff R₂.kern k
    (N42_1Fin.readSigma_mono_of (f := Prod.snd) measurable_snd (ae_of_all _ fun _ => rfl))
    (R₂.thin.mono fun h a => ⟨subset_union_right, a.2⟩)
  filter_upwards [hM, hodd, hEf, R₁.harm, R₂.harm, R₁.int, R₂.int, R₂.thin] with h a b c d₁ d₂ e₁ e₂ e hE'
  obtain ⟨-, hsub⟩ := c hE'
  rw [a hE', union_eq_self_of_subset_right hsub] at b
  exact follows_of (R₂.opens _) (R₁.opens _) e.2 hsub d₂ d₁ e₂ e₁ b

end IGBlueprint.Lib.N78_Mva
