import IGBlueprint.Lib.N25_3_PinRead
import IGBlueprint.Lib.N25_3_DropShift
import IGBlueprint.Lib.N25_3_DownGreen
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_3Char

/-! 25.3: forget the integer turn of the mean to return to the constants gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3
open LQGMetric

theorem DropMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h M : Ω → Fld ⊤} {A : Ω → Window} (hh : AEMeasurable h P)
    (hs : LocalMean (Background.plane 1) P h A M) :
    LocalMean (⟨⊤, 0, .constants⟩ : Background) P (Gauge.constants.pin ∘ h) A
      (fun x => shift (M x) (-h x (IGBlueprint.unitTest ⊤))) := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨hArec, hMm, hpinM, hHar, h0, h0k, hGr⟩ := hs
  set M0 : Ω → Fld ⊤ := fun x => shift (M x) (-h x (IGBlueprint.unitTest ⊤)) with hM0def
  have hM0 : AEMeasurable M0 P :=
    N25_2.measurable_shiftMap.comp_aemeasurable
      (AEMeasurable.prodMk (show AEMeasurable (fun x => (M x : Fld ⊤)) P from hMm)
        ((measurable_distOn_apply (IGBlueprint.unitTest ⊤)).comp_aemeasurable hh).neg)
  have hpin : ∀ x, Gauge.constants.pin (M0 x) =
      Gauge.constants.pin ((Gauge.turns 1).pin (M x : Fld ⊤)) := by
    intro x
    rw [(PinRead ⊤ (M x) 0).1]
    exact N25_2Pin.pin_constants_shift htop _ _
  set F : Ω → Window × Fld ⊤ := fun x => (A x, (Gauge.turns 1).pin (M x : Fld ⊤)) with hFdef
  set g : Window × Fld ⊤ → Window × Fld ⊤ := fun p => (p.1, Gauge.constants.pin p.2) with hgdef
  have hgm : Measurable g :=
    measurable_fst.prodMk (N25_2Pin.measurable_pin_constants.comp measurable_snd)
  set S : Ω → Window × Fld ⊤ := fun x => (A x, Gauge.constants.pin (M0 x)) with hSdef
  have hSg : S = g ∘ F := by
    funext x
    simp only [S, g, F, Function.comp_apply, hpin x]
  have hF : AEMeasurable F P := hArec.1.prodMk hpinM.1
  have hS : AEMeasurable S P := hSg ▸ hgm.comp_aemeasurable hF
  have hle : readSigma P S ≤ readSigma P F := by
    refine N21_3.readSigma_mono P fun s hs' => ?_
    obtain ⟨B, hB, rfl⟩ := hs'
    exact ⟨g ⁻¹' B, hgm hB, by rw [hSg]; rfl⟩
  have hrec : ∀ (X : Type) [MeasurableSpace X] (f : Window × Fld ⊤ → X), Measurable f →
      Recorded P (readSigma P S) (f ∘ S) := by
    intro X _ f hf
    refine ⟨hf.comp_aemeasurable hS, fun B hB => ?_⟩
    obtain ⟨E, hE, hae⟩ := N25_1.known_readSigma_preimage hS (hf hB)
    exact ⟨E, hE, hae.mono fun x hx => Iff.of_eq hx⟩
  have hres : (fun x => Gauge.constants.pin (h x) - M0 x) = fun x => h x - (M x : Fld ⊤) := by
    funext x
    change shift (h x) (-h x (IGBlueprint.unitTest ⊤)) -
      shift (M x : Fld ⊤) (-h x (IGBlueprint.unitTest ⊤)) = h x - (M x : Fld ⊤)
    unfold shift
    exact add_sub_add_right_eq_sub _ _ _
  have hG := DownGreen (P := P) (A := A) hArec.1 (X := fun x => h x - (M x : Fld ⊤))
    (L := fun x => Gauge.constants.pin (M0 x))
    (N25_2Pin.measurable_pin_constants.comp_aemeasurable hM0) (F := F) hle ⟨h0, h0k, hGr⟩
  rw [← hres] at hG
  refine ⟨hrec _ Prod.fst measurable_fst, hM0, hrec _ Prod.snd measurable_snd, ?_, hG⟩
  filter_upwards [hHar] with x hx
  exact DropShift hx _

end IGBlueprint.Lib.N25_3
