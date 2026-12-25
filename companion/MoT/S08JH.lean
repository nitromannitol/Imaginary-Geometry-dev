import MoT.S08JF
import MoT.S03S1A

/-!
# Piece 8j, part H: the field of the radial exploration, and the good rays

`run_law`: `Run.Law`, from 7.9 (`S07I.field_in_disk`). `strip_eq`: the field in the moving strip is the field in a strip chart of the component.
`ae_ray`: almost every ray is a `Ray`, from 8c and 8d.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7 Anc8 Sk08 S08C S08D S08E S07I

theorem chg_shift {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) (c : ℝ) :
    chg γ V f (shift h c) = shift (chg γ V f h) c := by
  have := Lib.PlaneTurn.pullAdd_shift hf.diff hf.inj hf.maps
    (g := corr γ f) (g' := corr γ f) (hf.corr_cont γ) c 0 (fun z _ => by simp) h
  simpa [chg] using this

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {Γ : Set Ω} {h : Ω → PlaneField} {ρ : Test dWin}

/-- The field in the current disk is measurable. -/
theorem measurable_fieldO (ha : Measurable a) (hΓ : MeasurableSet Γ) (hG : ∀ ω ∈ Γ, Ray (a ω)) (hh : Measurable h) (t : ℝ≥0) :
    Measurable (fieldO γ a Γ ρ h t) := by
  let Φ (t : ℝ) (ω : Ω) (z : ℂ) : ℂ := if ω ∈ Γ then rayChart (a ω) t z else z
  have hΦ (t : ℝ) (ω : Ω) : Conf (Φ t ω) dWin ⊤ := by
    by_cases hω : ω ∈ Γ
    · have e : Φ t ω = rayChart (a ω) t := funext fun z => ite_eq_left hω
      rw [e]; exact conf_chart (hG ω hω).gen t
    · have e : Φ t ω = id := funext fun z => ite_eq_right hω
      rw [e]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_univ _ _⟩
  have hM (t : ℝ) {k : Ω → PlaneField} (hk : Measurable k) : Measurable fun ω => chg γ dWin (Φ t ω) (k ω) :=
    (S05M6.measurable_chg_family γ (hΦ t) fun z hz =>
      measurable_chart hΓ ha (fun ω h => (hG ω h).contM) (fun ω h => (hG ω h).gen) t (mem_dWin.1 hz)).comp (hk.prodMk measurable_id)
  have hc : Measurable fun ω => -(chg γ dWin (Φ 0 ω) (h ω) ρ) := ((LQGMetric.measurable_distOn_apply ρ).comp (hM 0 hh)).neg
  have hp : Measurable fun ω => shift (h ω) (-(chg γ dWin (Φ 0 ω) (h ω) ρ)) := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [S04L4.shift_apply]
    exact ((LQGMetric.measurable_distOn_apply φ).comp hh).add (hc.mul_const _)
  have h3 : Measurable fun ω => if ω ∈ Γ then chg γ dWin (Φ t ω) (shift (h ω) (-(chg γ dWin (Φ 0 ω) (h ω) ρ))) else (0 : Fld dWin) :=
    Measurable.ite hΓ (hM t hp) measurable_const
  refine (congrArg Measurable (funext fun ω => ?_)).mp h3
  by_cases hω : ω ∈ Γ
  · have e (t : ℝ) : Φ t ω = rayChart (a ω) t := funext fun z => ite_eq_left hω
    simp only [fieldO, hω, ite_true, e]; rfl
  · simp only [fieldO, hω, ite_false]

/-- **The field of the radial exploration.** -/
theorem run_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (ha : Measurable a) (hΓ : MeasurableSet Γ) (hG : ∀ ω ∈ Γ, Ray (a ω)) (hP : P Γᶜ = 0)
    {h' : Ω → PlaneField} (E : InwardPair γ w P a h') (hh : Measurable h) (he : ∀ ω ∈ Γ, h ω = h' ω) (hρ : ∫ z, ρ z = 1) :
    (run ha hΓ (fieldO γ a Γ ρ h)).Law γ w P ρ where
  meas := measurable_fieldO ha hΓ hG hh
  move ω s t hst := by
    show fieldO γ a Γ ρ h s ω = chg γ dWin (mapO a Γ s t ω) (fieldO γ a Γ ρ h t ω)
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    by_cases hω : ω ∈ Γ
    · have hg := (hG ω hω).gen
      simp only [fieldO, mapO, hω, ite_true]
      rw [chg_comp γ (conf_chart hg t) (conf_flow hg hst')]
      exact (S03S1.chg_congr γ (fun z hz => chart_flow hg hst' (by rwa [pts] at hz)) _).symm
    · simp only [fieldO, mapO, hω, ite_false]
      exact (chg_id γ _).symm
  mass := hρ
  pin ω := by
    show fieldO γ a Γ ρ h 0 ω ρ = 0
    by_cases hω : ω ∈ Γ
    · simp only [fieldO, hω, ite_true, NNReal.coe_zero, pinIn]
      rw [chg_shift (conf_chart (hG ω hω).gen 0), S04L4.shift_apply, hρ]; ring
    · simp only [fieldO, hω, ite_false]; rfl
  law t := by
    have hA : MeasurableSet[infoF ha hΓ t] {ω | (run ha hΓ (fieldO γ a Γ ρ h)).Active t ω} :=
      (stopO_meas ha hΓ hG 0 t).inter (adapted_sepO ha hΓ t measurableSet_Ioi)
    refine law_of_disk ha hΓ hγ hw E hP t hA (measurable_fieldO ha hΓ hG hh t)
      (c := fun ω => -(chg γ dWin (rayChart (a ω) 0) (h' ω) ρ)) ?_ fun ω hω => ?_
    · have h1 : ∀ᵐ ω ∂P, ω ∈ Γ := hP
      filter_upwards [h1] with ω hω
      simp only [fieldO, hω, ite_true, pinIn, he ω hω]
      exact chg_shift (conf_chart (hG ω hω).gen t) _ _
    · have hω' : ω ∈ Γ := mem_of_sep hω.2
      show Anc6.Frame.disk.mean γ (w + 2) (if ω ∈ Γ then _ else _) (if ω ∈ Γ then _ else _) = _
      simp only [hω', ite_true]

/-- **The strip chart of the moving strip** is a chart of the component. -/
theorem strip_eq (ha : Measurable a) (hΓ : MeasurableSet Γ) (hG : ∀ ω ∈ Γ, Ray (a ω)) {ω : Ω} (hω : ω ∈ Γ) (g : RayGap (a ω)) {t : ℝ≥0}
    (ht : -(t : ℝ) ∈ Ioo g.1.1 g.1.2) :
    RayGap.IsStrip γ (pinIn γ (rayChart (a ω) 0) ρ (h ω)) g ((run ha hΓ (fieldO γ a Γ ρ h)).strip γ t ω) := by
  obtain ⟨⟨v₀, v₁⟩, hlt, h0, h1, hfree, hle⟩ := g
  dsimp only at ht hlt h0 h1 hfree hle
  have g' : TimeGap (collisions (a ω)) v₀ v₁ := ⟨hlt, h0, h1, hfree⟩
  obtain ⟨s₀, u₀, s₁, u₁, Ψ, x₁, x₂, e0, e1, e, C⟩ := (hG ω hω).exists_chart g'
  obtain ⟨F, B, hF⟩ := cut_at hG hω (C _ ht)
  have hS : stopO a Γ 0 ω ≤ t := by
    rw [stopO_zero hG]
    have h2 : firstAt (fun t => sepO a Γ t ω) 0 ≤ ⟨-v₁, by linarith⟩ := firstAt_le zero_le
      ((sepO_zero_iff hG hω).2 (by show -(-v₁) ∈ _; rwa [neg_neg]))
    exact h2.trans (NNReal.coe_le_coe.1 (show -v₁ ≤ (t : ℝ) by linarith [ht.2]))
  have hsep : 0 < sepO a Γ t ω := (sepO_nonneg t ω).lt_of_ne' fun h2 => hfree _ ht ((sepO_zero_iff hG hω).1 h2)
  refine ⟨(a ω).tipLog, (C _ ht).cont, (hG ω hω).ln.fine.line.inj, (C _ ht).exp, s₀, u₀, s₁, u₁, (C _ ht).cons, e0, e1, _, _, _,
    lens_shift (C _ ht).ch (cutCoord x₁ x₂ s₁ u₁ (-(t : ℝ))), ?_⟩
  show chg γ quantumStrip (fun z => gD (pathO a Γ t ω, z)) (fieldO γ a Γ ρ h t ω) = _
  simp only [fieldO, hω, ite_true]
  rw [chg_comp γ (conf_chart (hG ω hω).gen t) (free_at hG ⟨hS, hsep⟩).conf]
  refine S03S1.chg_congr γ (fun z hz => ?_) _
  have h3 := B.rayChart_val (add_mem_S (cutCoord x₁ x₂ s₁ u₁ (-(t : ℝ))) hz)
  rw [neg_neg, ← hF z hz] at h3
  exact h3

/-- Almost every ray has the facts of `Ray`. -/
theorem ae_ray {k : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) (hw' : w < k / 2) : ∀ᵐ a ∂wpLaw k (w - 2) 0, Ray a := by
  have hae := S08C.ae_ln (p := ⟨k, w - 2, 0⟩) ⟨hk0, by show -2 < w - 2; linarith⟩ hk
  rw [show Seed.rayLaw ⟨k, w - 2, 0⟩ = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hae
  filter_upwards [hae, components_gaps hk0 hk hw, (S07F.planeLaw hk0 hw).2.1] with a h1 h2 h3
  refine ⟨h1, h3.2.1, fun m => ?_⟩
  obtain ⟨v, hv, hvm⟩ := (((h2 a.tipLog h1.fine.cont h1.fine.exp).1 hw').1 m).1
  rw [repeatTimes_eq h1] at hv
  exact ⟨v, hv, hvm⟩

end MoT.S08J
