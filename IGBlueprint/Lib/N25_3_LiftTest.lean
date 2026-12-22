import IGBlueprint.Lib.N25_3_PinRead
import IGBlueprint.Lib.N25_3_ReadProduct
import IGBlueprint.Lib.N25_3Union
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N21_3Char

/-! 25.3: a constants-gauge containment test lifts to the unit-turn gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem LiftTest {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld ⊤} (hm : Measurable h) (O : Window) {Y : Ω → ℝ} (hy : Integrable Y P)
    (hc : condExp (readSigma P h) P Y =ᵐ[P]
      condExp (readSigma P (Gauge.constants.localize O ∘ h)) P Y) :
    let H := (fun p : Ω × ℝ => (Gauge.turns 1).pin (shift (h p.1) p.2))
    let μ := (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
    condExp (readSigma μ H) μ (Y ∘ Prod.fst) =ᵐ[μ]
      condExp (readSigma μ ((Gauge.turns 1).localize O ∘ H)) μ (Y ∘ Prod.fst) := by
  intro H μ
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := N25_2.isProb_unif
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hbc : (⟨⊤, 0, .constants⟩ : Background).valid := Or.inr ⟨rfl, rfl, trivial⟩
  have hbt : (Background.plane 1).valid := Or.inr ⟨rfl, rfl, one_pos⟩
  have hlc : Measurable (Gauge.constants.localize O : Fld ⊤ → Fld O) :=
    measurable_localize (b := ⟨⊤, 0, .constants⟩) hbc le_top
  have hlt : Measurable ((Gauge.turns 1).localize O : Fld ⊤ → Fld O) :=
    measurable_localize (b := Background.plane 1) hbt le_top
  have hstm : Measurable fun p : Fld ⊤ × ℝ => (Gauge.turns 1).pin (shift p.1 p.2) :=
    (N25_2Pin.measurable_pin_turns htop one_pos).comp N25_2.measurable_shiftMap
  have hHm : Measurable H := hstm.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  set F : Ω → Fld O := Gauge.constants.localize O ∘ h with hF
  set G : Ω × ℝ → Fld O := (Gauge.turns 1).localize O ∘ H with hG
  have hFm : Measurable F := hlc.comp hm
  have hGm : Measurable G := hlt.comp hHm
  set q : Ω → ℝ := condExp (readSigma P F) P Y with hq
  have hGF : ∀ p : Ω × ℝ, F p.1 = Gauge.constants.pin (G p) := fun p =>
    (PinRead O (h p.1) p.2).2.symm
  have hfst : Measurable[readSigma μ G, readSigma P F] (Prod.fst : Ω × ℝ → Ω) := by
    refine @measurable_generateFrom (Ω × ℝ) Ω (readSigma μ G) _ _ fun S hS => ?_
    obtain ⟨hSm, B0, ⟨B, hB, rfl⟩, hae⟩ := hS
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨(measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω)) hSm, G ⁻¹' (Gauge.constants.pin ⁻¹' B),
        ⟨_, N25_2Pin.measurable_pin_constants hB, rfl⟩, ?_⟩
    refine (Measure.quasiMeasurePreserving_fst.ae hae).mono fun p hp => ?_
    rw [mem_preimage, hp, mem_preimage, mem_preimage, mem_preimage, hGF]
  have hqG : Measurable[readSigma μ G] (q ∘ Prod.fst) :=
    (stronglyMeasurable_condExp.measurable).comp hfst
  have hGH : readSigma μ G ≤ readSigma μ H := by
    refine N21_3.readSigma_mono μ fun s hs => ?_
    obtain ⟨B, hB, rfl⟩ := hs
    exact ⟨(Gauge.turns 1).localize O ⁻¹' B, hlt hB, rfl⟩
  have hHle := N30_2ReadIndependence.readSigma_le_ambient (P := μ) H
  have hGle := N30_2ReadIndependence.readSigma_le_ambient (P := μ) G
  have h1 : condExp (readSigma μ H) μ (Y ∘ Prod.fst) =ᵐ[μ] q ∘ Prod.fst :=
    ReadProduct (F := h) hm (G := H) hHm (k := fun p => (Gauge.turns 1).pin (shift p.1 p.2))
      hstm (fun p => rfl) hy hc (hqG.mono hGH le_rfl)
  have hqi : Integrable (q ∘ Prod.fst) μ :=
    (integrable_condExp (m := readSigma P F) (μ := P) (f := Y)).comp_fst _
  have h2 : condExp (readSigma μ G) μ (Y ∘ Prod.fst) =ᵐ[μ] q ∘ Prod.fst := by
    have htow := condExp_condExp_of_le (μ := μ) (f := Y ∘ Prod.fst) hGH hHle
    refine htow.symm.trans ((condExp_congr_ae h1).trans ?_)
    rw [condExp_of_stronglyMeasurable hGle hqG.stronglyMeasurable hqi]
  exact h1.trans h2.symm

end IGBlueprint.Lib.N25_3
