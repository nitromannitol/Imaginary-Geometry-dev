import InteractingSLE.Foundations.Topology.Jordan.Complex

/-!
# Node 74.1: the crosscut separation step

The topological half of the crosscut argument (IG.tex, proof of the derivative at the seed:
"Close by the short subarc between its ends. The two crosscut components are on opposite sides of
this small Jordan curve since the arc has empty interior. Thus the one away from the normalizing
point shrinks uniformly.").

`crosscut_inside`: let `Γ` be a Jordan curve in a closed disc `closedBall c ρ`, `K` a set with
empty interior, and `U, V` preconnected sets off `Γ` with `Kᶜ ⊆ U ∪ V ∪ Γ` and `V` unbounded.
Then `U ⊆ closedBall c ρ`. The proof uses the Jordan curve theorem from Leo's library.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N74_1Cross

/-- The exterior of a closed disc in `ℂ` is connected. -/
theorem isPreconnected_compl_closedBall (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPreconnected (closedBall c ρ)ᶜ := by
  have hconn : IsConnected ((sphere (0 : ℂ) 1) ×ˢ (Ioi ρ)) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
      zero_le_one).prod isConnected_Ioi
  have himg := hconn.image (fun p : ℂ × ℝ => c + (p.2 : ℂ) * p.1)
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_fst)).continuousOn
  have hset : (closedBall c ρ)ᶜ = (fun p : ℂ × ℝ => c + (p.2 : ℂ) * p.1) ''
      ((sphere (0 : ℂ) 1) ×ˢ (Ioi ρ)) := by
    ext x
    simp only [mem_compl_iff, mem_closedBall, not_le, mem_image, mem_prod, mem_sphere_zero_iff_norm,
      mem_Ioi, Prod.exists]
    constructor
    · intro hx
      have hpos : 0 < dist x c := lt_of_le_of_lt hρ hx
      refine ⟨(x - c) / (dist x c : ℂ), dist x c, ⟨?_, hx⟩, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm,
          div_self hpos.ne']
      · have : (dist x c : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
        ring
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hs, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact lt_of_lt_of_le ht (le_abs_self t)
  rw [hset]
  exact himg.isPreconnected

/-- **Crosscut separation.** -/
theorem crosscut_inside {K Γ U V : Set ℂ} {c : ℂ} {ρ : ℝ}
    (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ) (hΓρ : Γ ⊆ closedBall c ρ) (hK : interior K = ∅)
    (hcover : Kᶜ ⊆ U ∪ V ∪ Γ) (hU : IsPreconnected U) (hV : IsPreconnected V)
    (hUΓ : Disjoint U Γ) (hVΓ : Disjoint V Γ) (hVb : ¬ IsBounded V) :
    U ⊆ closedBall c ρ := by
  obtain ⟨x₁, hx₁, x₀, hx₀, hb, hub, hdisj, hcov, -, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hΓ
  set W₁ := connectedComponentIn Γᶜ x₁
  set W₀ := connectedComponentIn Γᶜ x₀
  have hΓc : IsClosed Γ := by
    obtain ⟨γ, hγc, -, rfl⟩ := hΓ
    exact ((isCompact_sphere 0 1).image_of_continuousOn hγc).isClosed
  have hW₁o : IsOpen W₁ := hΓc.isOpen_compl.connectedComponentIn
  have hW₀o : IsOpen W₀ := hΓc.isOpen_compl.connectedComponentIn
  have hsplit : ∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → S ⊆ W₁ ∨ S ⊆ W₀ :=
    fun S hS hSΓ => hS.subset_or_subset hW₁o hW₀o hdisj
      (fun y hy => by
        have : y ∈ Γᶜ := fun h => disjoint_left.1 hSΓ hy h
        rw [hcov] at this
        exact this)
  have hρ : 0 ≤ ρ := by
    obtain ⟨γ, -, -, rfl⟩ := hΓ
    have h1 : γ 1 ∈ closedBall c ρ := hΓρ ⟨1, by simp, rfl⟩
    exact dist_nonneg.trans h1
  -- the exterior of the disc is in the unbounded component
  have hext : (closedBall c ρ)ᶜ ⊆ W₀ := by
    rcases hsplit _ (isPreconnected_compl_closedBall c hρ)
        (disjoint_left.2 fun y hy h => hy (hΓρ h)) with h | h
    · refine absurd (hb.subset h) fun hbd => ?_
      obtain ⟨R, hR⟩ := hbd.subset_closedBall c
      have hpos : (0 : ℝ) < max R ρ + 1 := by linarith [le_max_right R ρ]
      have hy : ((c + ((max R ρ + 1 : ℝ) : ℂ))) ∈ (closedBall c ρ)ᶜ := by
        simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          Complex.norm_real, Real.norm_eq_abs, not_le]
        rw [abs_of_pos hpos]
        linarith [le_max_right R ρ]
      have := hR hy
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs] at this
      rw [abs_of_pos hpos] at this
      linarith [le_max_left R ρ]
    · exact h
  have hW₁ρ : W₁ ⊆ closedBall c ρ := fun y hy => by
    by_contra hyc
    exact disjoint_left.1 hdisj hy (hext hyc)
  -- `V` lies in the unbounded component
  have hV₀ : V ⊆ W₀ := by
    rcases hsplit V hV hVΓ with h | h
    · exact absurd (hb.subset h) hVb
    · exact h
  rcases hsplit U hU hUΓ with h | h
  · exact h.trans hW₁ρ
  · -- otherwise the bounded component lies in `K`, which has empty interior
    have hW₁K : W₁ ⊆ K := fun y hy => by
      by_contra hyK
      rcases hcover hyK with (hyU | hyV) | hyΓ
      · exact disjoint_left.1 hdisj hy (h hyU)
      · exact disjoint_left.1 hdisj hy (hV₀ hyV)
      · exact connectedComponentIn_subset _ _ hy hyΓ
    have hx₁W : x₁ ∈ W₁ := mem_connectedComponentIn hx₁
    have : x₁ ∈ interior K := interior_mono hW₁K (by rw [hW₁o.interior_eq]; exact hx₁W)
    rw [hK] at this
    exact absurd this (notMem_empty _)

end IGBlueprint.Lib.N74_1Cross
