import IGBlueprint.Lib.N30_5FinDefs
import IGBlueprint.Lib.N30_4FinRel
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.N30_2FinJ
import IGBlueprint.Lib.N30_3FinNorm

/-!
# Node 30.5: the clauses about the marked kernel

`markedFull`: all clauses of `marked` from the kernel on the samples whose completed rays escape. `mixtureFull`: the
mixture over the integers, also for complete requests. `obs_of_legal`: a legal run is adapted to the full records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint N22_1Fin N25_1Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

theorem adapted_of_legal (hr : r.legal P) : Schedule.adapted d.b.U d.z P r.γ r.s .all := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hr.1
  exact hr.2.elim (fun h => N30_3Fin.all_of_geo hγ hrg h) fun h => h.1

theorem obs_of_legal (hr : r.legal P) (he : r.escapes P) : Obs P r := ⟨hr.1, adapted_of_legal hr, he⟩

theorem ae_esc (he : r.escapes P) : ∀ᵐ x ∂P, x ∈ esc r :=
  he.elim (fun h => ae_of_all _ fun _ => Or.inl h) fun h => h.mono fun _ hx => Or.inr hx

theorem known_of_recovers {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : Ω → X} {M : Ω → Y}
    (h : Recovers P R M) :
    AEMeasurable M P ∧ ∀ B : Set Y, MeasurableSet B → Known P (readSigma P R) (M ⁻¹' B) := by
  obtain ⟨hR, f, hf, hfR⟩ := h
  have hfmk : Measurable[readSigma P R] (fun x => f (hR.mk R x)) := hf.comp (N30_2Ker.measurable_mk_readSigma hR)
  have hM : M =ᵐ[P] fun x => f (hR.mk R x) := by
    filter_upwards [hfR, hR.ae_eq_mk] with x h1 h2
    rw [← h1, h2]
  exact ⟨(hf.comp hR.measurable_mk).aemeasurable.congr hM.symm, fun B hB => ⟨_, hfmk hB, by
    filter_upwards [hM] with x hx
    simp only [mem_preimage, hx]⟩⟩

/-- **All clauses of `marked`** for a run whose completed rays escape. -/
theorem markedFull : MarkedFull d m := by
  intro hK Ω _ P r ⟨hs, ha, he⟩
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  rcases seeds_or_positive ha with ⟨s₀, h0, hx⟩ | hx
  · exact ⟨_, N30_2FinJ.marked_seeds hs ha h0 hx⟩
  · obtain ⟨M, h1, h2, h3⟩ := hK P r hs ha
    obtain ⟨c1, c2, c3, c4⟩ := N30_2FinJ.recovers_marks hs ha
    have he' : ∀ᵐ x ∂P.restrict r.positive, x ∈ esc r := ae_restrict_of_ae (ae_esc he)
    obtain ⟨g1, g2⟩ := known_of_recovers h1
    refine ⟨M, c1, c2, c3, c4, h1, ?_, ⟨g1, g2, fun φ => ?_⟩, ?_⟩
    · filter_upwards [h2, he'] with x h4 h5 using h4 h5
    · filter_upwards [h3 φ, he'] with x h4 h5 using h4 h5
    · have e0 : P.restrict r.positiveᶜ = 0 := Measure.restrict_eq_zero.2 (ae_iff.1 hx)
      simp only [e0]; simp

/-- **The mixture over the integers**, also for complete requests. -/
theorem mixtureFull : MixtureFull d m := by
  intro Ω _ P r M hs hM
  obtain ⟨c1, c2, c3, c4, c5, -, c7, -⟩ := hM
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  set P₁ := P.restrict r.positive with hP₁
  have hZ : AEMeasurable r.Z P₁ := c1.restrict
  have hJ : AEMeasurable r.J P₁ := (measurable_snd.comp_aemeasurable c4.1).restrict
  obtain ⟨-, C, hC, hCe⟩ := N30_4Fin.recovers_restrict c2 r.positive
  obtain ⟨-, f, hf, hfe⟩ := N30_4Fin.recovers_restrict c3 r.positive
  obtain ⟨-, f', hf', hfe'⟩ := N30_4Fin.recovers_restrict c4 r.positive
  obtain ⟨-, N, hN, hNe⟩ := c5
  have hle : readSigma P₁ r.Z ≤ readSigma P₁ r.R :=
    N42_1Fin.readSigma_mono_of (measurable_fst.comp hf) (hfe.mono fun x hx => by
      show r.Z x = (f (r.R x)).1
      rw [hx])
  have hMN : ∀ᵐ x ∂P₁, M x = N (f' (r.Z x, r.J x)) := by
    filter_upwards [hNe, hfe'] with x h1 h2
    rw [h2, h1]
  refine ⟨condDistrib r.J r.Z P₁, N ∘ f', N30_4Fin.given_cond hZ hJ, hN.comp hf', hMN, fun φ => ?_⟩
  have hq : Measurable fun y : Reports n × Charges m =>
      charGaussian (N (f' y) φ) (greenCov (points (C y.1)) φ φ) :=
    N30_4Fin.measurable_charGaussian ((N30_2Ker.measurable_eval_fld φ).comp (hN.comp hf'))
      ((N25_4Fin.measurable_gc φ).comp (hC.comp measurable_fst))
  refine (N30_4Fin.condExp_mix hZ hJ hle hq ((c7.2.2 φ).trans ?_)).trans ?_
  · filter_upwards [hMN, hCe] with x h1 h2
    show charGaussian (M x φ) (greenCov (points (r.complement x)) φ φ) = _
    rw [h1, h2]
  · filter_upwards [hCe] with x h1
    simp only [h1]
    rfl

/-- The relative integers of a run whose completed rays escape. -/
theorem known_of_relOn (h : Obs P r) (hR : RelOn P r) : r.relativeKnown P := by
  obtain ⟨F, hF, hFe⟩ := hR
  refine ⟨(N30_2FinJ.recovers_marks h.1 h.2.1).1, F, hF, ?_⟩
  filter_upwards [hFe, ae_esc h.2.2] with x h1 h2 using h1 h2

end IGBlueprint.Lib.N30_5Fin
