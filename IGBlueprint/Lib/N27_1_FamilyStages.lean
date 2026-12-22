import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N25_6MaxGeneratedSource
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1_LabelRegular

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem FamilyStages {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) (i : ℕ) :
    ∀ᵐ x ∂P, ∀ n, logStage (exhauster (around b.U (z i)) n) (γ x i n) := by
  have hExh := (LabelRegular hf i).2.2
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := hf
  let p : Seed := .flow k 0 0
  have hp : p.good := by
    refine ⟨hk.1, ?_⟩
    simp [p, Seed.flow]
    linarith [hk.2]
  have hq : p.q < 4 := by simpa [p, Seed.flow] using hk.2
  have hSi := hSam i
  by_cases htop : b.U = ⊤
  · simp only [RaySample, htop, ↓reduceIte] at hSi
    obtain ⟨_, _, e, heLaw, hseq⟩ := hSi
    have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a ∧ Continuous a.tipLog :=
      (N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)
    have hent : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 ∧ Continuous q.1.tipLog :=
      ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog)
        measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
    have he : ∀ᵐ x ∂P, N29_1.LogProps (e x) ∧ Continuous (e x).tipLog :=
      ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hent)
    have har : around b.U (z i) = ⊤ := by simp [around, htop]
    filter_upwards [he, hseq] with x hx hs n
    obtain ⟨j, _, hγx⟩ := hs
    change γ x i = _ at hγx
    rw [hγx, har]
    exact ⟨e x, j, hx.1, hx.2, rfl⟩
  · simp only [RaySample, htop, ↓reduceIte] at hSi
    obtain ⟨hzU, _, hLaw⟩ := hSi
    set V := around b.U (z i) with hV
    set mV := fun w => b.m (w + z i) + θ * p.σ with hmV
    have hprop : properData V mV :=
      N25_1.properData_around hfits.1 hfits.2.1 htop hzU (θ * p.σ)
    have h22 := N25_1.n22_1_hyp p V mV hp hprop
    have hMax : Maximal p V mV (exhauster V) (maximal p V mV) := by
      obtain ⟨J, hJ, _⟩ := h22.2.2.1 (exhauster V) hExh
      exact Classical.epsilon_spec ⟨J, hJ⟩
    have hlev : ∀ n, ∀ᵐ y ∂maximal p V mV, logStage (exhauster V n) (y.1 n) := fun n => by
      have h := ProperStage hp hq hprop (hExh.1 n).1
      exact ae_of_ae_map (p := fun q => logStage (exhauster V n) q.1) (hMax.2.2 n).1
        ((hMax.2.2 n).2.symm ▸ h)
    have hall := ae_all_iff.2 hlev
    exact ae_of_ae_map (p := fun y => ∀ n, logStage (exhauster V n) (y.1 n)) hLaw.1
      (hLaw.2.symm ▸ hall)

end IGBlueprint.Lib.N27_1
