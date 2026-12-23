import IGBlueprint.Lib.N50_2FinHuf
import IGBlueprint.Lib.N50_2FinIdn
import IGBlueprint.Lib.N63_6FinSeg

/-!
# Node 50.2, `InnStep`: the driver at the cut is determined by the cut

`Idt`: the hulls of the stage up to the time `T` are complements of the components of infinity after the pasts of the curve `A`. `idt_of`: this holds for
the cut of a filling at a label. `idt_drv`: two stages with the same curve `A` have the same time and the same driver at this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj isClosed_past usr usr_mem past_mono sv_anti)
open IGBlueprint.Lib.N16_1Fin (Nice)
open QuantumZipper (fwdHull)

local notation "I" => unitInterval

/-- The points which are not in the component of infinity after the time `u`. -/
def cph (A : Curve) (u : ℝ) : Set ℂ := {y | y ∈ H ∧ pt y ∉ Sv (A.part 0 u).trace pole}

/-- The stage is the projection of the curve `A` up to `T`. -/
structure Idt (A : Curve) (β : Stage) (T : ℝ≥0) : Prop where
  fits : Fits A β T
  hull : ∀ t ≤ T, ∃ u ∈ I, fwdHull β.toDrive.realDriver t = cph A u

theorem cph_mono (A : Curve) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (h : u ≤ v) : cph A u ⊆ cph A v := fun y hy => by
  refine ⟨hy.1, fun h1 => hy.2 ?_⟩
  rw [N15_1.trace_part A le_rfl hu.1 hu.2]
  rw [N15_1.trace_part A le_rfl hv.1 hv.2] at h1
  exact sv_anti (isClosed_past A u) (isClosed_past A v) (past_mono A h) N1_1.pole_mem_closure_half h1

/-- **The cut at a label.** -/
theorem idt_of {a b : Curve} {β : Stage} {Q : ℝ → ℝ} (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (P : Prj a b pole 1 Q)
    (hp : a.times pole = {1}) (hf : a.fillsBefore half pole) {ℓ : ℂ} (hℓ : ℓ ∈ H) (hs : a.firstTime {pt ℓ} ∈ Ioo (0 : ℝ) 1)
    (hr : a.run (a.firstTime {pt ℓ}) = pt ℓ) (hA : Cut (a.byLabel ℓ)) : ∃ T, Idt (a.byLabel ℓ) β T := by
  obtain ⟨T, h1, -, -, φ, h4, h5⟩ := ident_clk hg hb P hp hf hℓ hs hr hA
  have hβ : Nice β := N16_1Fin.nice_of_goodSt hg
  subst hb
  set s := a.firstTime {pt ℓ} with hsdef
  have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
  refine ⟨T, h1, fun t ht => ?_⟩
  have hu := (usr_mem t.coe_nonneg).1
  have hle : φ (usr t) ≤ Q s := by
    rw [← h5]
    refine h4.mono hu (usr_mem T.coe_nonneg).1 ?_
    unfold N36_2Fin.usr
    have h1 : (t : ℝ) ≤ T := by exact_mod_cast ht
    have h2 := t.coe_nonneg
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨r, hrI, hrs, hQr⟩ : ∃ r ∈ I, r ≤ s ∧ Q r = φ (usr t) := by
    obtain ⟨r, hrI, hQr⟩ : φ (usr t) ∈ Q '' Icc 0 1 := by rw [P.img]; exact h4.maps hu
    rcases le_total r s with h | h
    · exact ⟨r, hrI, h, hQr⟩
    · exact ⟨s, hsI, le_rfl, le_antisymm (by rw [← hQr]; exact P.mono hsI hrI h) hle⟩
  obtain ⟨u, hu, e⟩ := N63_6Fin.part_part' a hsI hrI hrs
  refine ⟨u, hu, ?_⟩
  ext y
  have e1 : ((a.byLabel ℓ).part 0 u).trace = Past a r := by
    show ((a.part 0 s).part 0 u).trace = _
    rw [e, N15_1.trace_part a le_rfl hrI.1 hrI.2]; rfl
  constructor
  · intro hy
    have hyH : y ∈ H := (QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ hy
    refine ⟨hyH, ?_⟩
    rw [e1, P.sv r hrI, hQr]
    exact (stage_sv hβ h4 t hyH).1 hy
  · rintro ⟨hyH, hy⟩
    rw [e1, P.sv r hrI, hQr] at hy
    exact (stage_sv hβ h4 t hyH).2 hy

/-- **The driver at the cut.** -/
theorem idt_drv {A : Curve} {β β' : Stage} {T T' : ℝ≥0} (h : Idt A β T) (h' : Idt A β' T') : T = T' ∧ β.W T = β'.W T' := by
  have ht : T = T' := h.fits.cap.symm.trans h'.fits.cap
  subst ht
  refine ⟨rfl, ?_⟩
  have h1 := InteractingSLE.Sec6.eqOn_of_fwdHull_eq h.fits.dc h'.fits.dc h.fits.dz h'.fits.dz T.2 fun s hs => ?_
  · have h2 := h1 ⟨T.2, le_rfl⟩
    change β.W (T : ℝ).toNNReal = β'.W (T : ℝ).toNNReal at h2
    rwa [Real.toNNReal_coe] at h2
  · lift s to ℝ≥0 using hs.1
    obtain ⟨u, hu, e⟩ := h.hull s (by exact_mod_cast hs.2)
    obtain ⟨u', hu', e'⟩ := h'.hull s (by exact_mod_cast hs.2)
    rcases le_total u u' with h3 | h3
    · exact InteractingSLE.Theorem14.GW4Ident.fwdHull_eq_of_subset h.fits.dc h'.fits.dc s.2 ((e.le.trans (cph_mono A hu hu' h3)).trans e'.ge)
    · exact (InteractingSLE.Theorem14.GW4Ident.fwdHull_eq_of_subset h'.fits.dc h.fits.dc s.2 ((e'.le.trans (cph_mono A hu' hu h3)).trans e.ge)).symm

end IGBlueprint.Lib.N50_2Fin
