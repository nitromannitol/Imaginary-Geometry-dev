import MoT.S08AC
import MoT.S08E2A

/-!
# Piece 8k4, part B: the images of the charts, for one fixed curve

* `inside_sub`: the components cut off by the chord by the time `T` lie in one ball.
* `IsImg a v₀ v₁ R`: `R` is the image of a strip chart of the component of the ray with the gap `(v₀, v₁)`.
* `IsImg.sub`: it lies in the physical domain `Φ_{-m}(𝔻)` for every `m < v₁` ("bounded by earlier enclosing loops").
* `IsImg.gap`: `(v₀, v₁)` is a gap of the collisions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.S08K4

open Anc7 Anc8 S08C S08E

/-! ## The chord -/

/-- **The components cut off by the time `T` lie in one ball.** -/
theorem inside_sub {a : Stage} (h : S08A.Chord a) (T : ℝ≥0) : ∃ r : ℝ, ∀ g : ArcGap a T, g.inside ⊆ Metric.ball 0 r := by
  obtain ⟨r, hr⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image h.cont).isBounded.subset_closedBall (0 : ℂ)
  have hb : ∀ t ≤ T, ‖a.η t‖ ≤ r := fun t ht => mem_closedBall_zero_iff.1 (hr ⟨t, ⟨zero_le, ht⟩, rfl⟩)
  refine ⟨r + 1, fun g z hz => ?_⟩
  have hlt : g.1.1 < g.1.2 := g.2.1.1
  have h1 : ‖z‖ ≤ r := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := id) (S08A.bounded_inside h g) differentiable_id.diffContOnCl ?_
      (subset_closure hz)
    rw [S08A.frontier_inside h g]
    rintro _ (⟨t, ht, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hb t (ht.2.trans g.2.2)
    · have e1 := (Complex.abs_re_le_norm _).trans (hb g.1.1 (hlt.le.trans g.2.2))
      have e2 := (Complex.abs_re_le_norm _).trans (hb g.1.2 g.2.2)
      show ‖(x : ℂ)‖ ≤ r
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 ⟨(abs_le.1 e1).1.trans hx.1, hx.2.trans (abs_le.1 e2).2⟩
  exact mem_ball_zero_iff.2 (h1.trans_lt (lt_add_one r))

theorem inside_disj {a : Stage} (h : S08A.Chord a) {T : ℝ≥0} {g g' : ArcGap a T} (hg : g ≠ g') : Disjoint g.inside g'.inside :=
  S08E2.comp_disjoint (S08A.isComp_inside h g) (S08A.isComp_inside h g') fun e => hg (S08A.inside_inj h e)

/-! ## The ray -/

/-- `R` is the image of a strip chart of the component of the ray with the gap `(v₀, v₁)`. -/
def IsImg (a : PlaneRay) (v₀ v₁ : ℝ) (R : Set ℂ) : Prop :=
  ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ (∀ t, Complex.exp (l t) = a.η t) ∧
    ∃ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ ∧ max s₀ u₀ = v₀ ∧ max s₁ u₁ = v₁ ∧
      ∃ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ ∧ R = (fun z => Complex.exp (Ψ z)) '' S

variable {a : PlaneRay} {v₀ v₁ : ℝ} {R : Set ℂ}

/-- The two times are successive collisions. -/
theorem IsImg.gap (h : N37_4Fin.Ln a) (H : IsImg a v₀ v₁ R) :
    v₀ < v₁ ∧ v₀ ∈ collisions a ∧ v₁ ∈ collisions a ∧ ∀ v ∈ Ioo v₀ v₁, v ∉ collisions a := by
  obtain ⟨l, hl, -, he, s₀, u₀, s₁, u₁, c, rfl, rfl, -⟩ := H
  have g := (gap_of_consecutive h hl he c).2
  rw [max_comm u₀, max_comm u₁, S08C.repeatTimes_eq h] at g
  exact ⟨g.lt, g.left, g.right, g.free⟩

/-- **The component lies in the physical domain at every inward time before its closing time.** -/
theorem IsImg.sub (h : N37_4Fin.Ln a) (H : IsImg a v₀ v₁ R) {m : ℝ} (hm : m < v₁) : R ⊆ rayChart a (-m) '' D := by
  have hv := (H.gap h).1
  obtain ⟨l, hl, -, he, s₀, u₀, s₁, u₁, c, rfl, rfl, Ψ, x₁, x₂, ch, rfl⟩ := H
  obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hm hv)
  have C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v := ⟨h, hl, he, c, ch, (le_max_right _ _).trans_lt hv1, hv2⟩
  have hext : Extended (a.inv m) disc (a.domain m) := (N24_5Ray.atTip_of_generated h.fine.gen m).1.1
  rintro _ ⟨z, hz, rfl⟩
  have h1 := N29_7Fin.domain_anti a ((le_max_left _ _).trans hv1.le) (C.E_domain hz)
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, h2⟩ := hext.1.2.2.1.surjOn h1
  refine ⟨ζ, hζ, ?_⟩
  rw [Cut.rayChart_eq, h2]
  show (E Ψ z)⁻¹ = _
  rw [E, Complex.exp_neg, inv_inv]

/-- The chart of a component maps into the punctured plane. -/
theorem conf_exp {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) :
    Conf (fun z => Complex.exp (Ψ z)) quantumStrip deletedPlane := by
  refine ⟨ch.diff.cexp, ch.inj, fun z _ => ?_⟩
  show _ ∈ interior _
  rw [isOpen_compl_singleton.interior_eq]
  exact Complex.exp_ne_zero _

end MoT.S08K4
