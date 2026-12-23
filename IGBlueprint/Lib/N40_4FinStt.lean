import IGBlueprint.Lib.N40_4FinTip
import IGBlueprint.Lib.N40_4FinCrz

/-!
# Node 40.4: the values at the tip, for a path from the entry

`start_tip'`: as `start_tip`, for all times `a` with a property `P` of the times of the path. `entry_at`: the time of the entry.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N42_4Fin (Crs ck_mem lt_ck)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_mid pk)

variable {e : PlaneRay} {l : Lens} {X : HalfPath} {κ : ℝ≥0 → ℝ} {s : ℝ≥0} {W : ℝ≥0 → ℝ}
  {ζ : ℂ → ℂ} {z : ℝ → ℝ} {S S' : ℝ}

theorem start_tip' (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s) (hS : Side2 e l X κ W s ζ z) (hsH : X.η s ∈ H)
    {P : ℝ → Prop} (ha : ∀ u, 0 < u → P (κ u)) (hst : ∀ τ, Tendsto l.liftMap (𝓝[H] 0) (𝓝 (e.tipLog τ)) → P τ)
    {p : Seed} (hp : p.good) {φ : ℝ} {J : ℂ → ℝ} {O : Set ℂ} {E : Set ℝ} (hE : E.Finite)
    (hO : ∀ v ∈ H, v ∉ X.track s → Complex.exp (l.liftMap v) ∈ O)
    (hD : ∀ a θ ρ : ℝ, P a → Fresh e a (κ s) θ → θ ∉ E → 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi e (κ s) v) ∈ O) →
      SideVal e p (κ s) φ J θ) : TipVal p.q X s (W s) (mn p l.liftMap l.argument φ J) := by
  refine ⟨_, finite_pre hS hE, fun x hx hxW hxE => ?_⟩
  obtain ⟨a, hPa, hdr⟩ : ∃ a, P a ∧ Drawn e a (κ s) (z x) := by
    obtain ⟨u, hu, hxu⟩ := Fi_mid h.val h.inj hW hx
    rcases eq_or_lt_of_le (zero_le (a := u)) with h0 | h0
    · have h1 : Tendsto (Fi X s) (𝓝[H] (x : ℂ)) (𝓝[H] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := Fi_lim h.val s x
          rwa [← hxu, ← h0, h.val.2.1] at this
        · filter_upwards [self_mem_nhdsWithin] with y hy using ((Fi_conf h.val s).2.mapsTo hy).1
      rcases h.start with h2 | ⟨τ, hτ, h2⟩
      · exfalso
        have : (𝓝[H] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
        have hv := vis_side' h.fine (side_of h hW hS hsH hx hxW)
        have h3 : Tendsto (fun y => (gl l X s y).re) (𝓝[H] (x : ℂ)) atBot := h2.comp h1
        have h4 : Tendsto (gl l X s) (𝓝[H] (x : ℂ)) (𝓝 (Psi e (κ s) (z x : ℂ))) := by
          have h5 : Tendsto ζ (𝓝[H] (x : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (z x : ℂ)) := tendsto_nhdsWithin_iff.2
            ⟨hS.edge.lim x hx, by filter_upwards [self_mem_nhdsWithin] with y hy using le_of_lt (show 0 < (ζ y).im from hS.maps hy)⟩
          refine ((Psi_cont h.fine.gen hv).tendsto.comp h5).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy using hS.eq y hy
        exact not_tendsto_nhds_of_tendsto_atBot h3 _ ((Complex.continuous_re.tendsto _).comp h4)
      · exact ⟨τ, hst τ h2, τ, ⟨le_rfl, (hτ s hs).le⟩, by rw [(psi_at h hS hx (h2.comp h1)).2, h.fine.exp]⟩
    · exact ⟨κ u, ha u h0, fresh_late h hS hx h0 hu.2 hxu.symm le_rfl⟩
  exact side_lim h hW hs hS hsH hp hO (fun θ ρ => hD a θ ρ hPa) hx hxW (fun h2 => hxE ⟨hx, h2⟩) hdr

/-- **The time of the entry.** -/
theorem entry_at (O : LiftOK l) (hv : l.valid) {f : ℝ → ℂ} (hf : ProperLine f) (C : Crs l f S S') {τ : ℝ}
    (h : Tendsto l.liftMap (𝓝[H] 0) (𝓝 (f τ))) : at' τ = S := by
  have hne : (𝓝[H] (0 : ℂ)).NeBot := nhds_H_neBot (by simp)
  have h1 : Tendsto (fun z : ℂ => l.chart (pt z)) (𝓝[H] 0) (𝓝 (pt (pk (f τ)))) := by
    refine ((OnePoint.continuous_coe.tendsto _).comp ((N29_5Fin.continuous_pk.tendsto _).comp h)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (O.chart z ⟨subset_closure hz, fun h0 => by
      rw [mem_singleton_iff.1 h0] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)⟩).symm
  have h2 : Tendsto (fun z : ℂ => l.chart (pt z)) (𝓝[H] 0) (𝓝 (l.chart (pt 0))) := by
    have h3 : ContinuousWithinAt l.chart (closure half) (pt 0) := hv.2.2.1 _ (StrongMarkov.pt_mem_closure_half' (by simp))
    refine h3.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using StrongMarkov.pt_mem_closure_half' (le_of_lt (show (0 : ℝ) < z.im from hz))
  refine C.entry_eq hf ⟨(ck_mem τ).1.le, (ck_mem τ).2.le⟩ ?_
  rw [N42_4Fin.ck_arc]
  exact tendsto_nhds_unique h2 h1

end IGBlueprint.Lib.N40_4Fin
