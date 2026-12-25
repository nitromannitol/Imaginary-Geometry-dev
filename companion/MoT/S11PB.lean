import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.Lib.N79_1DiscMarkov
import IGBlueprint.Lib.N8_2FinGerm2
import IGBlueprint.Lib.WeakReflect
import IGBlueprint.S76WeldingData
import MoT.Anc11Def
import MoT.S11S4A

/-!
# 11.P1, part B: independence, and pairings with the density of the pin, which lives above height four
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11P

open MoT.Anc MoT.S03F2 MoT.S03F4

theorem indep_shuffle {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} {R : Ω → C} (hX : Measurable X) (hY : Measurable Y) (hR : Measurable R)
    (h1 : IndepFun X Y P) (h2 : IndepFun (fun ω => (X ω, Y ω)) R P) : IndepFun X (fun ω => (R ω, Y ω)) P := by
  have e1 := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h1
  have e2 := (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hR.aemeasurable).1 h2
  have h3 : IndepFun Y R P := h2.comp measurable_snd measurable_id
  have e3 := (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hY.aemeasurable).1 h3.symm
  refine (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hR.prodMk hY).aemeasurable).2 ?_
  refine Eq.symm (Measure.ext_prod₃_iff.2 @fun s t u hs ht hu => ?_)
  rw [e3, Measure.prod_prod, Measure.prod_prod, Measure.map_apply (hX.prodMk (hR.prodMk hY)) (hs.prod (ht.prod hu))]
  have e4 : (fun ω => (X ω, R ω, Y ω)) ⁻¹' s ×ˢ t ×ˢ u = (fun ω => ((X ω, Y ω), R ω)) ⁻¹' (s ×ˢ u) ×ˢ t := by ext ω; simp; tauto
  rw [e4, ← Measure.map_apply ((hX.prodMk hY).prodMk hR) ((hs.prod hu).prod ht), e2, Measure.prod_prod, e1, Measure.prod_prod]
  ring

/-- The half-plane above height `1`. -/
def hiW : Window := ⟨{z | 1 < z.im}, isOpen_lt continuous_const Complex.continuous_im⟩

theorem hi_le : hiW ≤ hWin := fun z hz => show 0 < z.im from lt_trans one_pos hz

theorem conf_hi (x : ℝ) : Conf (fun z : ℂ => z + x) hiW hiW where
  diff := (differentiable_id.add_const (x : ℂ)).differentiableOn
  inj := (add_left_injective (x : ℂ)).injOn
  maps z hz := by
    have h : 1 < z.im := hz
    show 1 < (z + (x : ℂ)).im
    simpa using h

/-- The pairing of a translate with a test above height `1` only sees the field above height `1`. -/
theorem eval_hi (γ : ℝ) {σ : Test hWin} (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im}) (x : ℝ) {φ R : HField}
    (h : ∀ ψ : Test hWin, tsupport ψ ⊆ {z : ℂ | 1 ≤ z.im} → φ ψ = R ψ) : atRoot γ x φ σ = atRoot γ x R σ := by
  have hs : tsupport σ ⊆ (hiW : Set ℂ) := h4.trans fun z hz => show 1 < z.im from lt_trans (by norm_num) hz
  set τ : Test hiW := ⟨σ, σ.contDiff, σ.hasCompactSupport, hs⟩ with hτ
  have e0 : asTest hWin (τ : ℂ → ℝ) = σ := by
    refine DFunLike.ext _ _ fun z => ?_
    rw [S03F1.asTest_apply hi_le]; rfl
  have e1 : restrictField hiW φ = restrictField hiW R := by
    refine S03S2.fext fun ψ => ?_
    rw [S03F1.restrict_eval hi_le, S03F1.restrict_eval hi_le]
    refine h _ ?_
    have : (asTest hWin ψ : ℂ → ℝ) = ψ := funext (S03F1.asTest_apply hi_le ψ)
    rw [this]
    exact ψ.tsupport_subset.trans fun z hz => show 1 ≤ z.im from le_of_lt (show 1 < z.im from hz)
  have e2 : ∀ k : HField, atRoot γ x k σ = chg γ hiW (fun z : ℂ => z + x) (restrictField hiW k) τ := fun k => by
    rw [S03S2.chg_rest γ (conf_hi x) hi_le, ← S03S2.rest_chg γ (S11S4.conf_add x) hi_le, S03F1.restrict_eval hi_le, e0]; rfl
  rw [e2, e2, e1]

/-- In a half-disk of radius at most one there is nothing above height one. -/
theorem far_cell {x ρ : ℝ} (hρ : ρ ≤ 1 / 2) {S : Set ℂ} (hS : S ⊆ {z : ℂ | 1 ≤ z.im}) :
    Disjoint S (closure (points (Cell.half x ρ).dom)) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  have h1 : closure (points (Cell.half x ρ).dom) ⊆ {z : ℂ | z.im ≤ 1 / 2} := by
    refine closure_minimal (fun w hw => ?_) (isClosed_le Complex.continuous_im continuous_const)
    have h2 : dist w (x : ℂ) < ρ := hw.1
    have h3 := (le_abs_self _).trans (Complex.abs_im_le_norm (w - x))
    rw [← dist_eq_norm] at h3
    simp at h3
    show w.im ≤ 1 / 2
    linarith
  have h4 : z.im ≤ 1 / 2 := h1 hz'
  have h5 : 1 ≤ z.im := hS hz
  linarith

end MoT.S11P
