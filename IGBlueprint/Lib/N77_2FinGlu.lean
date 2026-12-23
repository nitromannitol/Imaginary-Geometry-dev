import IGBlueprint.Lib.N77_2FinPhs

/-!
# Node 77.2: the generated ray of a path with accessible future

`Fut.gen_all` continues the local steps to all times. `Fut.exists_ray`: a path with `Fut` is, in its capacity clock, a
generated plane ray, for every choice of the separator `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N20_0 (exteriorDriver continuous_exteriorDriver)

theorem shift_ext (U : ℝ → ℝ) (s : ℝ) (ρ : ℝ≥0) : shiftW (exteriorDriver U s) ρ = exteriorDriver U (s + ρ) := by
  funext r
  show -U (s + ((ρ + r : ℝ≥0) : ℝ)) = -U (s + ρ + r)
  rw [NNReal.coe_add, add_assoc]

namespace Fut

variable {γ : ℝ → ℂ} (h : Fut γ)
include h

/-- The steps up to `ρ` and the continuity of the tip. -/
def Upto (U : ℝ → ℝ) (s : ℝ) (ρ : ℝ≥0) : Prop :=
  (∀ ρ' ≤ ρ, h.Gen U s ρ') ∧ ContinuousOn (radialTip (exteriorDriver U s)) (Icc 0 ρ)

theorem upto_add {U : ℝ → ℝ} (hUc : Continuous U) {s : ℝ} {ρ₁ ρ₂ : ℝ≥0} (h1 : h.Upto U s ρ₁)
    (h2 : h.Upto U (s + ρ₁) ρ₂) : h.Upto U s (ρ₁ + ρ₂) := by
  have hW := continuous_exteriorDriver hUc s
  have g1 := (h1.1 ρ₁ le_rfl).gen
  have g2 : ∀ ρ' ≤ ρ₂, diskGenerated (shiftW (exteriorDriver U s) ρ₁) ρ' := fun ρ' hρ' => by
    rw [shift_ext]; exact (h2.1 ρ' hρ').gen
  refine ⟨fun ρ' hρ' => ?_, continuousOn_tip_add hW g1 g2 h1.2 (by rw [shift_ext]; exact h2.2)⟩
  rcases le_total ρ' ρ₁ with hle | hle
  · exact h1.1 ρ' hle
  · obtain ⟨r, rfl⟩ := exists_add_of_le hle
    have hr : r ≤ ρ₂ := le_of_add_le_add_left hρ'
    have g2' := g2 r hr
    refine ⟨diskGenerated_add hW g1 fun r' hr' => g2 r' (hr'.trans hr), fun z hz => ?_⟩
    have i1 := radialInv_mem_closure (continuous_shiftW hW ρ₁) g2'.1 hz
    rw [radialInv_add_closure hW g1.1 g2'.1 hz, (h1.1 ρ₁ le_rfl).chart _ i1, shift_ext, (h2.1 r hr).chart z hz,
      NNReal.coe_add, add_assoc]

/-- **All steps.** -/
theorem gen_all {U : ℝ → ℝ} (hUc : Continuous U) (hU : ∀ t, cis (-U t) = h.phs (h.clk.symm t)) (s : ℝ) (ρ : ℝ≥0) :
    h.Upto U s ρ := by
  have loc : ∀ S : ℝ, ∃ δ > (0 : ℝ), ∀ s ∈ Ioc (S - δ) S, ∀ ρ : ℝ≥0, s + (ρ : ℝ) ≤ S + δ → h.Upto U s ρ := by
    intro S
    obtain ⟨δ, hδ, H⟩ := h.local_gen hU S
    refine ⟨δ, hδ, fun s hs ρ hρ => ⟨fun ρ' hρ' => (H s hs).1 ρ' (le_trans (by gcongr) hρ),
      (H s hs).2.mono fun ρ' hρ' => ?_⟩⟩
    show s + (ρ' : ℝ) ≤ S + δ
    have : (ρ' : ℝ) ≤ ρ := by exact_mod_cast hρ'.2
    linarith
  let A : Set ℝ := {x | ∃ ρ : ℝ≥0, (ρ : ℝ) = x ∧ h.Upto U s ρ}
  have down : ∀ {ρ ρ' : ℝ≥0}, ρ' ≤ ρ → h.Upto U s ρ → h.Upto U s ρ' := fun hle hu =>
    ⟨fun r hr => hu.1 r (hr.trans hle), hu.2.mono (Icc_subset_Icc_right hle)⟩
  have hA0 : (0 : ℝ) ∈ A := by
    obtain ⟨δ, hδ, H⟩ := loc s
    exact ⟨0, rfl, H s ⟨by linarith, le_rfl⟩ 0 (by simp [hδ.le])⟩
  by_contra hn
  have hbd : BddAbove A := by
    refine ⟨ρ, ?_⟩
    rintro _ ⟨r, rfl, hr⟩
    by_contra hlt
    exact hn (down (by exact_mod_cast (not_le.1 hlt).le) hr)
  set σ := sSup A with hσ
  obtain ⟨δ, hδ, H⟩ := loc (s + σ)
  obtain ⟨x, ⟨ρ₁, rfl, hρ₁⟩, hx⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ (by linarith : σ - δ < sSup A)
  have hle : (ρ₁ : ℝ) ≤ σ := le_csSup hbd ⟨ρ₁, rfl, hρ₁⟩
  set ρ₂ : ℝ≥0 := (σ + δ - ρ₁).toNNReal
  have e2 : (ρ₂ : ℝ) = σ + δ - ρ₁ := Real.coe_toNNReal _ (by linarith)
  have h3 := h.upto_add hUc hρ₁ (H (s + ρ₁) ⟨by linarith, by linarith⟩ ρ₂ (by rw [e2]; linarith))
  have h4 := le_csSup hbd ⟨ρ₁ + ρ₂, rfl, h3⟩
  rw [NNReal.coe_add, e2] at h4
  linarith

/-- The path in the capacity clock. -/
def ray (U X : ℝ → ℝ) : PlaneRay := ⟨U, X, fun t => γ (h.clk.symm t)⟩

theorem ray_trace (U X : ℝ → ℝ) (t : ℝ) : (h.ray U X).trace t = seg γ (h.clk.symm t) := by
  show insert 0 ((fun t => γ (h.clk.symm t)) '' Iic t) = insert 0 (γ '' Iic _)
  rw [show (fun t => γ (h.clk.symm t)) = γ ∘ h.clk.symm from rfl, image_comp, OrderIso.image_Iic]

theorem ray_inv (U X : ℝ → ℝ) (t : ℝ) : (h.ray U X).inv t = cht γ (h.clk.symm t) := by
  unfold PlaneRay.inv
  rw [h.ray_trace, cht, h.clk_symm]

theorem inward_cis (U X : ℝ → ℝ) (s : ℝ) (t : ℝ≥0) :
    cis (((h.ray U X).inward s).W t) = cis (exteriorDriver U s t) := by
  show cis (-fracTurn (U s) - (U (s + t) - U s)) = cis (-U (s + t))
  have h1 : cis (-fracTurn (U s)) = cis (-U s) := cis_neg_of (N24_5Scale.cis_fracTurn _)
  rw [show -fracTurn (U s) - (U (s + t) - U s) = -fracTurn (U s) + (U s - U (s + t)) by ring, ← cis_mul_cis, h1,
    cis_mul_cis]
  congr 1; ring

/-- **The path is a generated ray in its capacity clock.** -/
theorem ray_generated {U : ℝ → ℝ} (hUc : Continuous U) (hU : ∀ t, cis (-U t) = h.phs (h.clk.symm t)) {X : ℝ → ℝ}
    (hX : ∀ t, X t ∈ Icc 0 fullTurn) : (h.ray U X).generated := by
  have hηc : Continuous (h.ray U X).η := h.cont.comp h.clk.symm.continuous
  have tipE : ∀ (s : ℝ) (t : ℝ≥0), cht γ (h.clk.symm s) (pt (radialTip (exteriorDriver U s) t)) =
      pt (γ (h.clk.symm (s + t))) := by
    intro s t
    have h1 := ((h.gen_all hUc hU s t).1 t le_rfl).chart (cis (-U (s + t))) (mem_closure_D_cis _)
    rw [hU, h.cht_phs, ← hU] at h1
    exact h1
  intro T
  refine ⟨h.zero.comp h.clk.symm.tendsto_atBot, hUc.continuousOn, hηc.continuousOn, fun s _ => ⟨hX s, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rw [h.ray_trace, h.ray_inv]
    have h1 := (h.cht_spec (h.clk.symm s)).1
    rwa [h.clk_symm] at h1
  · rw [h.ray_inv]
    have h1 : cis ((h.ray U X).w s) = h.phs (h.clk.symm s) := by
      rw [← hU]; exact cis_neg_of (N24_5Scale.cis_fracTurn _)
    show cht γ _ (pt (cis _)) = _
    rw [h1, h.cht_phs]; rfl
  · refine Continuous.continuousOn ?_
    have h1 : ((h.ray U X).inward s).tip = radialTip (exteriorDriver U s) := by
      funext t; exact tip_congr' fun u _ => h.inward_cis U X s u
    rw [h1]
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine (h.gen_all hUc hU s (t + 1)).2.continuousAt ?_
    have : Iic (t + 1) ∈ 𝓝 t := Iic_mem_nhds (lt_add_of_pos_right t one_pos)
    filter_upwards [this] with u hu using ⟨zero_le, hu⟩
  · intro t _
    have g := (h.gen_all hUc hU s t).1 t le_rfl
    have hc : ∀ u ≤ t, cis (exteriorDriver U s u) = cis (((h.ray U X).inward s).W u) := fun u _ =>
      (h.inward_cis U X s u).symm
    refine ⟨gen_congr hc g.gen, ?_, fun z hz => ?_⟩
    · rw [h.ray_inv]
      show cht γ _ (pt (radialTip ((h.ray U X).inward s).W t)) = _
      rw [← tip_congr' hc, tipE]; rfl
    · rw [h.ray_inv, h.ray_inv]
      show _ = cht γ _ (pt (radialInv ((h.ray U X).inward s).W t z))
      rw [← inv_congr' hc, g.chart z hz]

/-- **StepRay.** A path with `Fut` is a generated ray up to a homeomorphic change of time. -/
theorem exists_ray : ∃ (U : ℝ → ℝ) (c : ℝ ≃o ℝ), Continuous U ∧ ∀ X : ℝ → ℝ, (∀ t, X t ∈ Icc 0 fullTurn) →
    PlaneRay.generated ⟨U, X, fun t => γ (c t)⟩ := by
  obtain ⟨U, hUc, hU⟩ := h.exists_angle
  exact ⟨U, h.clk.symm, hUc, fun X hX => h.ray_generated hUc hU hX⟩

end Fut

end IGBlueprint.Lib.N77_2Fin
