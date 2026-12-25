import MoT.S07I
import MoT.S04L4E

/-!
# Piece 8j, part D: the filtration with the bad null set, and the conditional law

`infoF ha hΓ`: the marked driver through the reverse time `t`, and the good event `Γ`.
`condExp_info`: conditional expectations are the same without `Γ`, if `Γ` has probability one.
`law_of_disk`: Lemma 7.2 (7.9), for a field which differs from `Φ_t^* h` by a random constant, on an event of the filtration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {a : Ω → PlaneRay} {Γ : Set Ω}

/-- The geometric information. -/
def infoF (ha : Measurable a) (hΓ : MeasurableSet Γ) : Filtration ℝ≥0 mΩ where
  seq t := (drivenBy t).comap a ⊔ MeasurableSpace.generateFrom {Γ}
  mono' _ _ h := sup_le_sup_right (MeasurableSpace.comap_mono (S07G.drivenBy_mono (NNReal.coe_le_coe.2 h))) _
  le' t := sup_le ((MeasurableSpace.comap_mono (S07G.drivenBy_le _)).trans ha.comap_le)
    (MeasurableSpace.generateFrom_le fun s hs => by rw [mem_singleton_iff.1 hs]; exact hΓ)

variable (ha : Measurable a) (hΓ : MeasurableSet Γ)

theorem driven_le_info (t : ℝ≥0) : (drivenBy t).comap a ≤ infoF ha hΓ t := le_sup_left

theorem good_info (t : ℝ≥0) : MeasurableSet[infoF ha hΓ t] Γ :=
  (le_sup_right : _ ≤ (drivenBy t).comap a ⊔ MeasurableSpace.generateFrom {Γ}) _ (MeasurableSpace.measurableSet_generateFrom rfl)

variable {P : Measure Ω}

/-- **The good event changes no conditional expectation.** -/
theorem condExp_info [IsProbabilityMeasure P] (hP : P Γᶜ = 0) (t : ℝ≥0) {f : Ω → ℂ} (hf : Integrable f P) :
    P[f | infoF ha hΓ t] =ᵐ[P] P[f | (drivenBy t).comap a] := by
  have e : S07G.drivenFrom ha 0 t = (drivenBy t).comap a := by
    show (drivenBy (0 + (t : ℝ))).comap a = _
    rw [zero_add]
  have h1 := Sec5.Aux61FibK.condExp_nullAugmented_ae_eq (P := P) (S07G.drivenFrom ha 0) t hf
  have hle : infoF ha hΓ t ≤ Ito.nullAugmented (S07G.drivenFrom ha 0) P t := by
    refine sup_le ?_ (MeasurableSpace.generateFrom_le fun s hs => ?_)
    · rw [← e]; exact Ito.le_nullAugmented _ P t
    · rw [mem_singleton_iff.1 hs]
      have h2 := Ito.measurableSet_nullAugmented_of_null (𝓕 := S07G.drivenFrom ha 0) hΓ.compl hP t
      have h3 := h2.compl
      rwa [compl_compl] at h3
  rw [e] at h1
  have h2 := condExp_condExp_of_le (f := f) (μ := P) hle ((Ito.nullAugmented (S07G.drivenFrom ha 0) P).le t)
  refine h2.symm.trans ((condExp_congr_ae h1).trans ?_)
  exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((infoF ha hΓ).le t)
    (stronglyMeasurable_condExp.mono (driven_le_info ha hΓ t)) integrable_condExp)

/-- **The conditional law of the field in the current disk**, from 7.9. -/
theorem law_of_disk {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {h : Ω → PlaneField} (E : InwardPair γ w P a h) (hP : P Γᶜ = 0) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[infoF ha hΓ t] A) {k : Ω → Fld dWin} (hk : Measurable k) {c : Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, k ω = shift (fieldInDisk γ (a ω) (h ω) t) (c ω)) {M : Ω → ℂ → ℝ}
    (hM : ∀ ω ∈ A, M ω = Anc6.Frame.disk.mean γ (w + 2) (rayTip (a ω) t) (rayForce (a ω) t)) :
    FreeGivenOn (infoF ha hΓ t) P A dWin S03F1.kerD M k := by
  have L := S07I.field_in_disk hγ hw E t
  have hPr := L.prob
  refine ⟨L.prob, (infoF ha hΓ).le t, hA, hk.aemeasurable, fun φ hφ => ?_⟩
  have h1 := L.char φ hφ
  simp only [mem_univ, forall_const, indicator_univ] at h1
  have hm : Measurable fun ω => cis (k ω φ) := S03F1.continuous_cis.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp hk)
  have hi : Integrable (fun ω => cis (k ω φ)) P := Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => (Lib.ArcNonconstancy.norm_cis _).le)
  have h2 : (fun ω => cis (k ω φ)) =ᵐ[P] fun ω => cis (fieldInDisk γ (a ω) (h ω) t φ) := by
    filter_upwards [hc] with ω e
    rw [e, S04L4.shift_apply, hφ, mul_zero, add_zero]
  filter_upwards [condExp_indicator hi hA, condExp_info ha hΓ hP t hi, condExp_congr_ae (m := (drivenBy t).comap a) h2, h1] with ω e1 e2 e3 e4 hω
  rw [e1, indicator_of_mem hω, e2, e3, e4, hM ω hω]

end MoT.S08J
