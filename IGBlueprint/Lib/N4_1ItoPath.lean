import IGBlueprint.Lib.N4_1ItoGrid
import IGBlueprint.Lib.N4_1ItoRemainder

/-! Pathwise criterion for a moving observable. The fluctuation
bound is uniform in the mesh on each path, with no common modulus. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def VariationEstimate (X M B A D H J L : ℝ≥0 → ℝ) (Z : ℝ≥0 → ℝ≥0 → ℝ)
    (e : ℝ) (u v : ℝ≥0) : Prop :=
  |X v-X u| ≤ e ∧ |M v-M u| ≤ e ∧ |B v-B u| ≤ e ∧
  |Z v v - Z u v + D u*(B v-B u) + H u*(A v-A u) - (J v-J u)| ≤ e*(L v-L u)

theorem chart_path_trades {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}
    {X B A J L : ℝ≥0 → ℝ} {Z : ℝ≥0 → ℝ≥0 → ℝ} {K C : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hx : ∀ u, X u = M u ω + B u) (hq : ∀ u, Q u ω = M u ω ^ 2 - A u)
    (hg : ∀ u, G u ω = Z u u - J u) (hh : ∀ u, |H u ω| ≤ K)
    (hl : ∀ u v, u ≤ v → |B v-B u| ≤ L v-L u ∧ L v-L u ≤ K)
    (hR : ∀ u v, u ≤ v → |Z u v - Z u u - D u ω * (X v-X u) -
      H u ω * (X v-X u)^2| ≤ C*|X v-X u|^3)
    (hb : ∀ u v, u ≤ v → VariationEstimate X (M · ω) B A (D · ω) (H · ω) J L Z K u v)
    (he : ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      VariationEstimate X (M · ω) B A (D · ω) (H · ω) J L Z e u v) :
    ControlledTrades M Q (fun t x => D t x - 2*H t x*M t x) H G (4*C)
      (4*C*K^2 + K*(K+K) + K) ω := by
  let f := fun e : ℝ => 4*C*e^2 + K*(e+e) + e
  have hstep (e : ℝ) (u v : ℝ≥0) (hu : u ≤ v)
      (h : VariationEstimate X (M · ω) B A (D · ω) (H · ω) J L Z e u v) :
      |tradeError M Q (fun t x => D t x - 2*H t x*M t x) H G ω u v| ≤
        4*C*|M v ω - M u ω|^3 + f e * (L v-L u) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    have h₅ : X v - X u = M v ω - M u ω + (B v - B u) := by rw [hx v,hx u];ring
    have h₆ := moving_step_bound (M := M u ω) (y := Z v v - Z u u)
      (a := A v-A u) (j := J v-J u) (p := Z v v-Z u v)
      hc h₅ (hh u) h₁ h₂ h₃ (hl u v hu).1
      (by rw [sub_sub_sub_cancel_left]; exact hR u v hu) h₄
    unfold tradeError
    rw [hg v,hg u,hq v,hq u]
    refine le_trans (le_of_eq ?_) h₆
    congr 1
    ring
  refine ⟨L,fun u v hu => ⟨(abs_nonneg _).trans (hl u v hu).1,
    (hl u v hu).2.trans (le_add_of_nonneg_left (by positivity))⟩,
    fun u v hu => hstep K u v hu (hb u v hu),?_⟩
  intro ε hε
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hfc : Continuous f := by unfold f;fun_prop
    simpa [f] using (hfc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he',heε⟩ := (hp.and (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨δ,hδ,hδ'⟩ := he e he'
  refine ⟨δ,hδ,fun u v hu hd => ?_⟩
  exact (hstep e u v hu (hδ' u v hu hd)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right heε.le ((abs_nonneg _).trans (hl u v hu).1)))

end IGBlueprint.Lib.N4_1
