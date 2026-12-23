import IGBlueprint.Lib.N37_4FinBnkTwB
import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N37_4FinLawInhD

/-!
# Node 37.4, `EndStep`: the fields of the domain and of the plane in the chart

`end_field`: the field of the domain in the view of an index, near the opening, is the field of the plane twin in the chart with its additive
constant. `end_last`: the last contact of two rays with the same past.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
  IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)

/-- **The additive constant.** -/
theorem end_pin {k l r c : ℝ} {A : Window} (hA : Rim A) {η κ : Fld A} (h : κ = shift η c) (hv : κ - regular A (adjD k l r) ∈ Vn k A) :
    pinA k l r A η = κ := by
  have h1 : shift (η - regular A (adjD k l r)) c = κ - regular A (adjD k l r) := by
    rw [h]; show η - _ + _ = η + _ - _; abel
  unfold pinA
  rw [pin_shift hA (h1 ▸ hv), h1, sub_add_cancel]

variable {U C V W : Window} {p : Seed} {φ : ℝ} {h : Fld U} {g : PlaneField} {i : Cix} {e₀ : PlaneRay} {L : ℂ → ℂ} {α : ℂ → ℝ} {c : ℝ}

/-- The branches of a view are branches of the chart. -/
theorem end_brs (hi : i.Ok) (hg : e₀.generated) (hL : (i.view e₀).lifts L α) : Brs (i.phi e₀) L α := by
  have h1 : ∀ z ∈ H, localCoord (i.view e₀).f z = i.phi e₀ z := fun z hz => by
    show value ((i.view e₀).f (pt z)) = _
    rw [hi.view_val hg hz]; rfl
  refine ⟨hL.1, fun z hz => (hL.2.1 z hz).trans (h1 z hz), hL.2.2.1, fun z hz => ?_⟩
  have h2 : localCoord (i.view e₀).f =ᶠ[𝓝 z] i.phi e₀ := by
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw using h1 w hw
  rw [← h2.deriv_eq]; exact hL.2.2.2 z hz

/-- **The two fields in the chart.** -/
theorem end_field (hi : i.Ok) (hg : e₀.generated) (hv : (i.view e₀).valid C) (hCU : C ≤ U) (hL : (i.view e₀).lifts L α) (hW : W ≤ U)
    (hcW : i.cap e₀ ⊆ points W) (hfg : restrictField W h = restrictField W (shift g c)) {l r : ℝ}
    (hf : restrictField i.N.middle.inside ((i.view e₀).field p φ L α (restrictField C h)) - regular i.N.middle.inside (adjD p.q l r) ∈
      Vn p.q i.N.middle.inside) :
    chF p l r i e₀ L α g = restrictField i.N.middle.inside ((i.view e₀).field p φ L α (restrictField C h)) := by
  have hN := hi.valid
  have hm : i.N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hF := view_conf hv
  have h1 : ∀ z ∈ H, localCoord (i.view e₀).f z = i.phi e₀ z := fun z hz => by
    show value ((i.view e₀).f (pt z)) = _
    rw [hi.view_val hg hz]; rfl
  set F := localCoord (i.view e₀).f with hFd
  have hFC : MapsTo F (points hWin) (points C) := hF.2.mapsTo.mono_right hv.1
  have hFW : MapsTo F (points i.N.middle.inside) (points W) := fun z hz => hcW (by rw [h1 z (hm hz)]; exact mem_image_of_mem _ (hm hz))
  have hs : ContinuousOn (viewShift p φ L α) (points hWin) := fun z hz => (shift_harm hv hL z hz).1.continuousAt.continuousWithinAt
  have hsm := hs.mono hm
  have hd : DifferentiableOn ℂ F (points i.N.middle.inside) := hF.1.mono hm
  have hj : InjOn F (points i.N.middle.inside) := hF.2.injOn.mono hm
  have hb : ContinuousOn (brn p L α) (points i.N.middle.inside) := by
    refine (hsm.sub (continuousOn_const (c := φ * p.σ))).congr fun z _ => ?_
    show brn p L α z = viewShift p φ L α z - φ * p.σ
    unfold brn viewShift; ring
  refine end_pin (rim_cap hN.2.1) (c := c + φ * p.σ) ?_ hf
  have e1 : restrictField i.N.middle.inside ((i.view e₀).field p φ L α (restrictField C h)) =
      pullAdd i.N.middle.inside F (viewShift p φ L α) (restrictField C h) :=
    N21_2.restrictField_pullAdd hm hF.1 hF.2.injOn hFC hs _
  rw [e1, N25_6Fin.pullAdd_restr hd hj (fun z hz => hFC (hm hz)) hCU hsm, ← N25_6Fin.pullAdd_restr hd hj hFW hW hsm, hfg,
    N25_6Fin.pullAdd_restr hd hj hFW le_top hsm]
  have e2 := PlaneTurn.pullAdd_shift (V := i.N.middle.inside) (U := ⊤) hd hj (fun _ _ => trivial) (g := brn p L α) (g' := viewShift p φ L α) hb c (-(φ * p.σ))
    (fun z _ => by unfold brn viewShift; ring) g
  rw [e2, sub_neg_eq_add]
  congr 1
  exact N4_6FieldRead.pullAdd_congr_on g (fun z hz => h1 z (hm hz)) fun _ _ => rfl

/-- **The last contact** depends on the past up to a number of turns. -/
theorem end_last {e e' : PlaneRay} {T s₀ t₀ : ℝ} {n : ℤ} (he : ∀ t ≤ T, e.tipLog t = deck n (e'.tipLog t)) (L' : Ln e') (L : Lst e' T s₀ t₀) :
    Lst e T s₀ t₀ := by
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, lt s ≤ T → lt t ≤ T →
      (lineArc e.tipLog s = lineArc (deck 1 ∘ e.tipLog) t ↔ lineArc e'.tipLog s = lineArc (deck 1 ∘ e'.tipLog) t) := fun s hs t ht h1 h2 => by
    rw [lineArc_mid hs, lineArc_mid ht, lineArc_mid hs, lineArc_mid ht, pk_injective.eq_iff, pk_injective.eq_iff, Function.comp_apply,
      Function.comp_apply, he _ h1, he _ h2]
    have e1 : deck 1 (deck n (e'.tipLog (lt t))) = deck n (deck 1 (e'.tipLog (lt t))) := by unfold deck; ring
    rw [e1]
    exact ⟨fun h => add_right_cancel h, fun h => congrArg _ h⟩
  refine ⟨L.s0, L.t0, L.st, L.tt, ?_, fun s hs t ht h1 h2 h3 => L.max s hs t ht h1 h2 ((key s hs t ht h1 h2).1 h3)⟩
  rcases L.s0.1.eq_or_lt with h0 | h0
  · have h1 := (L.zero_iff L').1 h0.symm
    rw [h1, ← h0, lineArc_zero, lineArc_zero]
  · have h1 : 0 < t₀ := L.t0.1.lt_of_ne fun h => h0.ne' ((L.zero_iff L').2 h.symm)
    exact (key s₀ ⟨h0, L.s0.2⟩ t₀ ⟨h1, L.t0.2⟩ (L.st h0) (L.tt h1)).2 L.hit

end IGBlueprint.Lib.N37_4Fin
