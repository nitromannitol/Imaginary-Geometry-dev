import IGBlueprint.Lib.N43_4FinSdb
import IGBlueprint.Lib.N43_4FinMmd

/-!
# Node 43.4: the side of the earlier contacts

`sideStep`: the statement `SideStep` of `N43_4FinTre`, from `ae_ord` by the four symmetries of 43.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

local notation "𝕀" => unitInterval

variable {K : ℝ} {w : Word} {z : ℂ}

/-- The order in the frame of a word. -/
def OrdT (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop := Wrong (inp K w u g) → Ord K w .right (two (inp K w u g))

/-- **The order in the frame of the second stage** of either colour. -/
theorem launch_ord (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, Wrong (launch flip (inp K w z h) s) →
      Ord K (launch flip (inp K w z h) s).w .right (two (launch flip (inp K w z h) s)) := by
  have hK0 := K_pos hK
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  have hc := compl_twoEnded hw
  have key : ∀ (v : Word) (u : ℂ), v.twoEnded K → u ∈ H → ∀ᵐ g ∂(v.unsigned K).law, OrdT K v u g := fun v u hv hu => ae_ord R hR hK hv hu
  have h2 := ae_pull meas_flip (law_swap hw.1.1) (key w.swap (-star z) (swap_twoEnded hw) (sigma_H hz))
  have h3 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (key (w.complement K) (-z⁻¹) hc hzJ)
  have h4 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_pull meas_flip (law_swap hc.1.1)
    (key (w.complement K).swap (-star (-z⁻¹)) (swap_twoEnded hc) (sigma_H hzJ)))
  filter_upwards [key w z hw hz, h2, h3, h4] with h a1 a2 a3 a4 hW
  by_cases hLg : Lg (inp K w z h) s
  · have e : launch flip (inp K w z h) s = mirrored flip (asLeft flip (inp K w z h) s).reversed := if_pos hLg
    rw [e] at hW ⊢
    cases s
    · exact (a4 : OrdT _ _ _ _) hW
    · have e' : mirrored flip (asLeft flip (inp K w z h) .right).reversed = (inp K w z h).reversed := by
        show mirrored flip (mirrored flip (inp K w z h)).reversed = _
        rw [← mirrored_reversed, mirrored_mirrored]
      rw [e'] at hW ⊢
      exact (a3 : OrdT _ _ _ _) hW
  · have e : launch flip (inp K w z h) s = asLeft flip (inp K w z h) s := if_neg hLg
    rw [e] at hW ⊢
    cases s
    · exact (a1 : OrdT _ _ _ _) hW
    · exact (a2 : OrdT _ _ _ _) hW

/-- The map of the real line of the second stage, in absolute value. -/
theorem launch_abs {a b : ArmInput} {s : Side} {r : ℝ → ℝ} {τ : Side → Side} (hL : N43_3Fin.Launch a s b (restore flip a s) r τ) {y : ℝ} (hy : y ≠ 0) :
    |r y| = if Lg a s then |y|⁻¹ else |y| := by
  have h1 := hL.sym.real y hy
  have hinj : ∀ u v : ℝ, realPt u = realPt v → u = v := fun u v e => by exact_mod_cast (OnePoint.coe_injective e : (u : ℂ) = v)
  by_cases hLg : Lg a s
  · rw [if_pos hLg]
    rw [restore_pos hLg] at h1
    cases s
    · rw [hinj _ _ (h1.symm.trans (sym_anti.real y hy)), abs_inv]
    · rw [show ArmInput.flipMap .right ∘ antiExchange = exchange from funext mirror_anti] at h1
      rw [hinj _ _ (h1.symm.trans (sym_exchange.real y hy)), abs_neg, abs_inv]
  · rw [if_neg hLg]
    rw [restore_neg hLg] at h1
    cases s
    · rw [hinj _ _ (h1.symm.trans (sym_id.real y hy))]
    · rw [hinj _ _ (h1.symm.trans (sym_mirror.real y hy)), abs_neg]

/-- A point of the wrong shore comes from the right shore. -/
theorem launch_ray {a b : ArmInput} {s : Side} {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (hL : N43_3Fin.Launch a s b ρ r τ) {y : ℝ}
    (hy : y ∈ s.opp.ray) : r y ∈ Side.right.ray := by
  have h1 := hL.sym.side s.opp y hy
  cases h : τ s.opp
  · exfalso
    rw [h] at h1
    have h2 := hL.sym.side .left (r y) h1
    rw [hL.left, hL.sym.back y (ne_of_ray hy)] at h2
    exact not_two_rays hy h2
  · rw [h] at h1; exact h1

/-- **The order of the contacts of a full arm** with the wrong shore. -/
theorem full_ord (R : R25.Repaired25_6) (hG : GapStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, Ord K w s.opp (full K w s z h) := by
  have hk := dual_flowing hK
  have hR : RestartStep := restartStep_of R hG Rst.valueStep
  filter_upwards [launch_ord R hR hK hw hz s, ae_rays mirrorStep exchangeStep hK hw hz,
    ae_launch (frozen43_2 R) (vertexStep R) hG mirrorStep exchangeStep hK hw hz s, ae_second (positiveStep R hR) hK hw hz ∅,
    ae_one (θ := s.θ) hk.1 hk.2 (steps_valid K w) hz] with h h1 h2 h3 h4 o σ t h0 hst ht1 y hy x hx ey ex
  by_cases hs : (inp K w z h).land s ∈ s.ray
  · exfalso
    rw [full_one hs] at ex
    have o2 : ((inp K w z h).initial s).openTrace ⊆ half := o.inside
    exact real_not_half x (by rw [← ex]; exact o2 ⟨t, ⟨h0.trans hst, ht1⟩, rfl⟩)
  have hW := h3 hs
  have hS := h4 s hW
  obtain ⟨r, τ, hL⟩ := exists_launch hw.1.1 h2 s
  rw [full_two hw.1.1 h2 hs hS] at ey ex
  have hrun : ∀ (u y : ℝ), y ∈ s.opp.ray → ((two (launch flip (inp K w z h) s)).map (restore flip (inp K w z h) s)).run u = realPt y →
      (two (launch flip (inp K w z h) s)).run u = realPt (r y) := fun u y hy e => by
    rw [hL.sym.run] at e
    rw [← hL.sym.invol ((two _).run u), e, hL.sym.real y (ne_of_ray hy)]
  have ey' := hrun σ y hy ey
  have ex' := hrun t x hx ex
  have rx := launch_ray hL hx
  have ry := launch_ray hL hy
  have h5 := h1 hW σ t h0 hst ht1 (r y) ry (r x) rx ey' ex'
  have hb : r x ∉ (launch flip (inp K w z h) s).w.breaks := fun hb => Set.disjoint_left.1 hS.avoids
    ⟨t, ⟨(h0.trans hst).le, ht1.le⟩, rfl⟩ (.inr ⟨r x, Finset.mem_coe.2 (Finset.mem_union_left _ hb), ex'.symm⟩)
  have h6 := hL.cum .right (r x) rx hb
  rw [hL.right, hL.sym.back x (ne_of_ray hx)] at h6
  have hx0 : 0 < |x| := abs_pos.2 (ne_of_ray hx)
  have hy0 : 0 < |y| := abs_pos.2 (ne_of_ray hy)
  change _ = if Lg (inp K w z h) s then crit K - w.cum s.opp |x| else w.cum s.opp |x| at h6
  rw [h6, launch_abs hL (ne_of_ray hx), launch_abs hL (ne_of_ray hy)] at h5
  by_cases hLg : Lg (inp K w z h) s
  · simp only [if_pos hLg] at h5
    rcases h5 with ⟨j1, j2⟩ | ⟨j1, j2⟩
    · exact .inr ⟨by linarith, (inv_lt_inv₀ hx0 hy0).1 j2⟩
    · exact .inl ⟨by linarith, (inv_lt_inv₀ hy0 hx0).1 j2⟩
  · simp only [if_neg hLg] at h5
    exact h5

/-- **`SideStep`**, for all earlier contacts. -/
theorem sideStep (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) : SideStep := by
  intro K w s z hK hw hz
  filter_upwards [full_ord h25 (gapStep h27) hK hw hz s, shapeStep (n43_3_of h25 h27) K w s z hK hw hz] with h h1 h2 t ht x hx ex _
  refine ⟨0, ⟨le_rfl, ht.1⟩, fun r' hr' y ey => ?_⟩
  have hy : y ∈ s.opp.ray := by
    rcases h2.2.2.2 ⟨r', ⟨hr'.1, hr'.2.trans ht.2⟩, rfl⟩ with h3 | ⟨y', hy', e⟩
    · rw [ey] at h3; exact absurd h3 (real_not_half y)
    · have : y = y' := by exact_mod_cast (OnePoint.coe_injective (ey.symm.trans e.symm) : (y : ℂ) = y')
      rw [this]; exact hy'
  have hcr : 0 ≤ crit K := by unfold crit; linarith
  unfold behind
  rcases h1 r' t hr'.1 hr'.2 ht.2 y hy x hx ey ex with ⟨j1, j2⟩ | ⟨j1, j2⟩
  · rw [if_pos j1]; exact j2
  · rw [if_neg (by linarith)]; exact j2

end IGBlueprint.Lib.N43_4Fin
