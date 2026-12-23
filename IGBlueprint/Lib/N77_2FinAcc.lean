import IGBlueprint.Lib.N77_2FinCap

/-!
# Node 77.2: an access of the exterior which is kept for a while

`Fut.exists_access`: around every time `S` there is a boundary point of the exterior at an earlier time `s₀` which the path
does not separate from infinity before a time `S₁ > S`. In the chart at time `s₀` this is a point `ζ` of the circle in the
closure of a connected set `Z ∋ 0` which the lifted path does not meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib

theorem pole_mem_ex (γ : ℝ → ℂ) (s : ℝ) : pole ∈ Ex γ s := N21_3.pole_mem_unboundedComp _

theorem ex_anti (γ : ℝ → ℂ) {s t : ℝ} (hst : s ≤ t) : Ex γ t ⊆ Ex γ s := N21_3.unboundedComp_anti (seg_mono γ hst)

/-- The boundary of the exterior is in the path. -/
theorem mem_seg_of_closure {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : Tendsto γ atBot (𝓝 0)) {s : ℝ} {z : ℂ}
    (hz : pt z ∈ closure (Ex γ s)) (hn : pt z ∉ Ex γ s) : z ∈ seg γ s := by
  have hO : IsOpen (pt '' seg γ s)ᶜ := ((isCompact_seg hc h0 s).image pt_cont).isClosed.isOpen_compl
  have h1 : pt z ∈ frontier (Ex γ s) := by
    rw [(isOpen_ex hc h0 s).frontier_eq]; exact ⟨hz, hn⟩
  have h2 := SphereTopology.frontier_subset_compl_of_isComp hO
    ⟨pole, connectedComponentIn_subset _ _ (pole_mem_ex γ s), rfl⟩ h1
  rw [compl_compl] at h2
  obtain ⟨w, hw, e⟩ := h2
  exact OnePoint.coe_injective e ▸ hw

variable {γ : ℝ → ℂ} (h : Fut γ)
include h

theorem Fut.exists_access (S : ℝ) : ∃ δ > 0, ∀ s₀ ∈ Ioc (S - δ) S, ∀ (F : SphereMap) (J : Sph → ℂ),
    Extended F disc (Ex γ s₀) → F (pt 0) = pole → ContinuousOn J (Ex γ s₀) →
    (∀ y ∈ Ex γ s₀, J y ∈ D ∧ F (pt (J y)) = y) →
    ∃ (ζ q : ℂ) (Z : Set ℂ), ‖ζ‖ = 1 ∧ F (pt ζ) = pt q ∧ IsPreconnected Z ∧ 0 ∈ Z ∧ Z ⊆ D ∧ ζ ∈ closure Z ∧
      ∀ t, s₀ ≤ t → t ≤ S + δ / 2 → γ t ≠ q ∧ ∀ z ∈ Z, F (pt z) ≠ pt (γ t) := by
  obtain ⟨c, G, hG, -⟩ := exists_chart h.cont h.zero h.ne S
  have hE : Extended G disc (Ex γ S) := hG.1
  have hG0 : G (pt 0) = pole := hG.2.1
  have hk := ArcNonconstancy.not_const_on_arc hE (zero_lt_one' ℝ) (pt (γ S))
  push Not at hk
  obtain ⟨φ, -, hφ⟩ := hk
  set o := cis φ
  have ho : ‖o‖ = 1 := N74_1Full.norm_cis' φ
  have hro : ∀ r ∈ Icc (0 : ℝ) 1, (r : ℂ) * o ∈ closedBall (0 : ℂ) 1 := fun r hr => by
    rw [mem_closedBall_zero_iff, norm_mul, ho, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  have hro' : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) * o ∈ D := fun r hr => by
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, ho, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  let κ : ℝ → Sph := fun r => G (pt ((r : ℂ) * o))
  have hκ : ContinuousOn κ (Icc 0 1) := (cont_ball hE).comp (by fun_prop) hro
  have hκE : ∀ r ∈ Ico (0 : ℝ) 1, κ r ∈ Ex γ S := fun r hr => hE.1.2.2.1.mapsTo ⟨_, hro' r hr, rfl⟩
  have hκ1 : κ 1 = G (cpt φ) := by simp [κ, o, cpt]
  have hκ1n : κ 1 ∉ Ex γ S := by rw [hκ1]; exact SectorSeparation.bdry_notMem hE φ
  have hκ1p : κ 1 ≠ pole := fun e => hκ1n (e ▸ pole_mem_ex γ S)
  obtain ⟨q, hq⟩ : ∃ q : ℂ, κ 1 = pt q := ⟨_, (N74_1Full.pt_value hκ1p).symm⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlim : Tendsto κ (𝓝[Ico 0 1] 1) (𝓝 (pt q)) := by
    rw [← hq]; exact (hκ 1 h1I).mono Ico_subset_Icc_self
  have hneB : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]; exact h1I
  have hqs : q ∈ seg γ S := by
    refine mem_seg_of_closure h.cont h.zero ?_ (hq ▸ hκ1n)
    exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall hκE)
  have hSS : pt (γ S) ∉ Ex γ S := fun hh => not_mem_of_ex hh (Or.inr ⟨S, self_mem_Iic, rfl⟩)
  -- the arc misses the path near `S`
  have hC : IsClosed (κ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hκ).isClosed
  have hSn : pt (γ S) ∉ κ '' Icc 0 1 := by
    rintro ⟨r, hr, e⟩
    rcases hr.2.lt_or_eq with h1 | rfl
    · exact hSS (e ▸ hκE r ⟨hr.1, h1⟩)
    · exact hφ (hκ1 ▸ e)
  obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.1
    ((pt_cont.comp h.cont).continuousAt.eventually (hC.isOpen_compl.mem_nhds hSn))
  refine ⟨δ, hδ, fun s₀ hs₀ F J hF hF0 hJc hJ => ?_⟩
  have hnear : ∀ t, s₀ ≤ t → t ≤ S + δ / 2 → pt (γ t) ∉ κ '' Icc 0 1 := fun t h1 h2 =>
    hδn (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs₀.1])
  have hsub : Ex γ S ⊆ Ex γ s₀ := ex_anti γ hs₀.2
  have hq0 : pt q ∉ Ex γ s₀ := fun hh => by
    refine not_mem_of_ex hh ?_
    rcases hqs with h1 | ⟨v, hv, h1⟩
    · exact Or.inl h1
    · refine Or.inr ⟨v, ?_, h1⟩
      by_contra hn
      refine hnear v (not_le.1 hn).le (by have : v ≤ S := hv; linarith) ⟨1, h1I, ?_⟩
      rw [hq, h1]
  let g : ℝ → ℂ := fun r => J (κ r)
  have hgD : ∀ r ∈ Ico (0 : ℝ) 1, g r ∈ D ∧ F (pt (g r)) = κ r := fun r hr => hJ _ (hsub (hκE r hr))
  have hg0 : g 0 = 0 := by
    have h1 := hgD 0 ⟨le_rfl, zero_lt_one⟩
    have e : κ 0 = pole := by simp [κ, hG0]
    refine OnePoint.coe_injective (hF.1.2.2.1.injOn ⟨_, h1.1, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩ ?_)
    exact h1.2.trans (e.trans hF0.symm)
  have hgB : ∀ᶠ r in 𝓝[Ico (0 : ℝ) 1] 1, g r ∈ closedBall (0 : ℂ) 1 :=
    eventually_nhdsWithin_of_forall fun r hr => ball_subset_closedBall (hgD r hr).1
  obtain ⟨ζ, hζ, hζc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt (tendsto_principal.2 hgB)
  have hζF : F (pt ζ) = pt q := by
    by_contra hne
    obtain ⟨V, W, hV, hW, hzV, hzW, hVW⟩ := t2_separation hne
    have h1 : ∀ᶠ w in 𝓝[closedBall 0 1] ζ, F (pt w) ∈ V := (cont_ball hF ζ hζ).eventually (hV.mem_nhds hzV)
    obtain ⟨O, hO, hOz⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    obtain ⟨r, hr1, hr2, hr3⟩ := ((hζc.frequently hO).and_eventually
      ((hlim.eventually (hW.mem_nhds hzW)).and self_mem_nhdsWithin)).exists
    have h2 := hgD r hr3
    exact disjoint_left.1 hVW (hOz ⟨hr1, ball_subset_closedBall h2.1⟩) (h2.2 ▸ hr2)
  refine ⟨ζ, q, g '' Ico 0 1, ?_, hζF, ?_, ⟨0, ⟨le_rfl, zero_lt_one⟩, hg0⟩, ?_, ?_, ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h1 | h1
    · exact absurd (hζF ▸ hF.1.2.2.1.mapsTo ⟨ζ, mem_ball_zero_iff.2 h1, rfl⟩) hq0
    · exact h1
  · exact isPreconnected_Ico.image _ (hJc.comp (hκ.mono Ico_subset_Icc_self) fun r hr => hsub (hκE r hr))
  · rintro _ ⟨r, hr, rfl⟩; exact (hgD r hr).1
  · refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨r, hr1, hr2⟩ := ((hζc.frequently hO).and_eventually self_mem_nhdsWithin).exists
    exact ⟨_, hr1, r, hr2, rfl⟩
  · intro t h1 h2
    refine ⟨fun e => hnear t h1 h2 ⟨1, h1I, by rw [hq, e]⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ e
    exact hnear t h1 h2 ⟨r, Ico_subset_Icc_self hr, (hgD r hr).2.symm.trans e⟩

end IGBlueprint.Lib.N77_2Fin
