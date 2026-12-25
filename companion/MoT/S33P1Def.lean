import MoT.S33P1A
import MoT.S33P1AM

/-!
# 33.P1, words

`Fin γ l`: a Borel set of fields, invariant under dilations, which carries the disk of perimeter `l`. `Reg γ l`: what is known of this disk
from Sections 3 and 4, before 24.5 is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For

variable {γ l : ℝ}

/-- The length off the opening mark exists, with vanishing end bands, and its total is `l`. -/
def Fin (γ l : ℝ) : Set HField := {h | EdgeEvent γ {0}ᶜ h ∧ qLen γ h univ = ENNReal.ofReal l}

/-- What Sections 3 and 4 say of the disk of perimeter `l`. -/
structure Reg (γ l : ℝ) : Prop where
  prob : IsProbabilityMeasure (diskAt γ 2 l)
  good : ∀ᵐ h ∂diskAt γ 2 l, Sk03.EdgeGood γ {0}ᶜ h ∧ h ∈ Fin γ l ∧ diffuseSupport {0}ᶜ (qLen γ h)

theorem edgeLen_zero (γ : ℝ) (h : HField) : edgeLen γ {0}ᶜ h = qLen γ h := edgeLen_half γ _ h

theorem open_zero : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton

theorem measurable_qLen (γ : ℝ) : Measurable (qLen γ) := by
  have h := (S03A2M.edge_borel γ (flat_half open_zero)).1
  rwa [show (edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ from funext (edgeLen_zero γ)] at h

theorem measurable_rootLen (γ : ℝ) : Measurable (rootLen γ) := by
  have h := (S03A2M.edge_borel γ (flat_half isOpen_univ)).1
  rwa [show (edgeLen γ univ : HField → Measure ℝ) = rootLen γ from funext (edgeLen_half γ _)] at h

theorem measurable_fin : MeasurableSet (Fin γ l) :=
  (measurable_event open_zero).inter (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_qLen γ)) measurable_const)

theorem aff_zero (a : ℝ) : affChart a 0 = mulChart a := by funext z; simp [affChart, mulChart]

/-- The length and the dilations. -/
theorem event_dil (hγ : γ ∈ Ioo 0 2) {h : HField} (H : EdgeEvent γ {0}ᶜ h) {a : ℝ} (ha : 0 < a) :
    EdgeEvent γ {0}ᶜ (chg γ hWin (affChart a 0) h) ∧ qLen γ (chg γ hWin (affChart a 0) h) = (qLen γ h).map fun x => x / a := by
  have h1 := aff_event hγ open_zero H 0 ha
  have e : (fun x : ℝ => a * x + 0) ⁻¹' {0}ᶜ = {0}ᶜ := by ext x; simp [ha.ne']
  rw [e, edgeLen_zero, edgeLen_zero] at h1
  simpa using h1

theorem fin_dil' (hγ : γ ∈ Ioo 0 2) {h : HField} (H : h ∈ Fin γ l) {a : ℝ} (ha : 0 < a) : chg γ hWin (affChart a 0) h ∈ Fin γ l := by
  obtain ⟨h1, h2⟩ := event_dil hγ H.1 ha
  refine ⟨h1, ?_⟩
  rw [h2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, H.2]

/-- `Fin` is invariant under dilations. -/
theorem fin_dil (hγ : γ ∈ Ioo 0 2) (h : HField) {a : ℝ} (ha : 0 < a) : chg γ hWin (affChart a 0) h ∈ Fin γ l ↔ h ∈ Fin γ l := by
  refine ⟨fun H => ?_, fun H => fin_dil' hγ H ha⟩
  have := fin_dil' hγ H (inv_pos.2 ha)
  rwa [chg_comp γ (S35S4B.confOnto_aff 0 ha).conf (S35S4B.confOnto_aff 0 (inv_pos.2 ha)).conf,
    show affChart a 0 ∘ affChart a⁻¹ 0 = id by
      funext z
      have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      simp [affChart, this], chg_id] at this

/-- A measurable function of the field which is invariant under dilations is a measurable function of the disk with two marks. -/
theorem exists_lift {Y : Type} [MeasurableSpace Y] {G : HField → Y} (hG : Measurable G) (hinv : ∀ h, ∀ a : ℝ, 0 < a → G (chg γ hWin (affChart a 0) h) = G h) :
    ∃ F : Bead γ → Y, Measurable F ∧ ∀ h, F (Bead.of γ h) = G h := by
  refine ⟨Quot.lift (fun p : Dec hWin 0 => G p.1) ?_, ?_, fun h => rfl⟩
  · rintro p _ ⟨a, ha, rfl⟩
    show G p.1 = G (chg γ hWin (mulChart a) p.1)
    rw [← aff_zero, hinv _ a ha]
  · intro B hB
    exact (hG.comp measurable_fst) hB

theorem bead_dil (h : HField) {a : ℝ} (ha : 0 < a) : Bead.of γ (chg γ hWin (affChart a 0) h) = Bead.of γ h := by
  refine ((DBead.mk_eq_iff γ _ _).2 ⟨a, ha, ?_⟩).symm
  exact Prod.ext (by rw [aff_zero]; rfl) (Subsingleton.elim _ _)

end MoT.S33P1
