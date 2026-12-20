import IGBlueprint.Lib.N6_4Landing

/-! Node 6.4, interior tips. Hull correspondence along an interval. A map
which is continuous on small half balls at the points of a real interval
and keeps them off a closed set `T` sends all of them to the same side of
the filling of `T`, so one outside half ball at an anchor puts every half
ball outside. Also: an injective chart keeps the complement of a trace off
the image trace. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull IsForwardSol)

namespace IGBlueprint.Lib.N6_4

open InteractingSLE

/-- Membership in a filling is constant on a preconnected set off the closure. -/
theorem fillH_iff_of_isPreconnected {A V : Set ℂ} (hV : IsPreconnected V)
    (hVA : V ⊆ QuantumZipper.H \ closure A) {z z' : ℂ} (hz : z ∈ V) (hz' : z' ∈ V) :
    z ∈ fillH A ↔ z' ∈ fillH A := by
  have hsub := hV.subset_connectedComponentIn hz hVA
  have heq : connectedComponentIn (QuantumZipper.H \ closure A) z = connectedComponentIn (QuantumZipper.H \ closure A) z' :=
    connectedComponentIn_eq (hsub hz')
  have hzA := (hVA hz).2
  have hzA' := (hVA hz').2
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd h hzA
    · exact ⟨(hVA hz').1, Or.inr (by rw [← heq]; exact h)⟩
  · rintro ⟨-, h | h⟩
    · exact absurd h hzA'
    · exact ⟨(hVA hz).1, Or.inr (by rw [heq]; exact h)⟩

theorem isPreconnected_halfBall (u : ℂ) (δ : ℝ) : IsPreconnected (ball u δ ∩ QuantumZipper.H) :=
  ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

theorem mem_halfBall_up {u : ℝ} {δ ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    (u : ℂ) + (ε : ℂ) * I ∈ ball (u : ℂ) δ ∩ QuantumZipper.H := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos hε]
    exact hεδ
  · change 0 < ((u : ℂ) + (ε : ℂ) * I).im
    simp [hε]

/-- Two half balls at close real points share a point. -/
theorem halfBall_common {u u' δ δ' : ℝ} (hδ' : 0 < δ') (h : |u' - u| < δ) :
    (u' : ℂ) + ((min δ' (δ - |u' - u|) / 2 : ℝ) : ℂ) * I ∈
      (ball (u : ℂ) δ ∩ QuantumZipper.H) ∩ (ball (u' : ℂ) δ' ∩ QuantumZipper.H) := by
  have hm : 0 < min δ' (δ - |u' - u|) := lt_min hδ' (by linarith)
  have hε : 0 < min δ' (δ - |u' - u|) / 2 := by positivity
  have h1 := min_le_left δ' (δ - |u' - u|)
  have h2 := min_le_right δ' (δ - |u' - u|)
  have hmem := mem_halfBall_up (u := u') hε (show min δ' (δ - |u' - u|) / 2 < δ' by linarith)
  refine ⟨⟨?_, hmem.2⟩, hmem⟩
  rw [mem_ball, dist_eq_norm]
  have he : (u' : ℂ) + ((min δ' (δ - |u' - u|) / 2 : ℝ) : ℂ) * I - (u : ℂ) =
      ((u' - u : ℝ) : ℂ) + ((min δ' (δ - |u' - u|) / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [he]
  calc ‖((u' - u : ℝ) : ℂ) + ((min δ' (δ - |u' - u|) / 2 : ℝ) : ℂ) * I‖
      ≤ ‖((u' - u : ℝ) : ℂ)‖ + ‖((min δ' (δ - |u' - u|) / 2 : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |u' - u| + min δ' (δ - |u' - u|) / 2 := by
        rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hε]
    _ < δ := by linarith

/-- **Hull correspondence along an interval.** -/
theorem hull_correspondence {g : ℂ → ℂ} {T : Set ℂ} (hT : IsClosed T) {l r : ℝ}
    (hloc : ∀ u ∈ Ioo l r, ∃ δ > 0, ContinuousOn g (ball (u : ℂ) δ ∩ QuantumZipper.H) ∧
      MapsTo g (ball (u : ℂ) δ ∩ QuantumZipper.H) (QuantumZipper.H \ T))
    {ξ : ℝ} (hξ : ξ ∈ Ioo l r)
    (hanc : ∃ δ > 0, ∀ ζ ∈ ball (ξ : ℂ) δ ∩ QuantumZipper.H, g ζ ∉ fillH T) :
    ∀ u ∈ Ioo l r, ∃ δ > 0, ContinuousOn g (ball (u : ℂ) δ ∩ QuantumZipper.H) ∧
      MapsTo g (ball (u : ℂ) δ ∩ QuantumZipper.H) (QuantumZipper.H \ T) ∧ ∀ ζ ∈ ball (u : ℂ) δ ∩ QuantumZipper.H, g ζ ∉ fillH T := by
  classical
  have hloc' : ∀ u : ℝ, ∃ δ > 0, u ∈ Ioo l r → ContinuousOn g (ball (u : ℂ) δ ∩ QuantumZipper.H) ∧
      MapsTo g (ball (u : ℂ) δ ∩ QuantumZipper.H) (QuantumZipper.H \ T) := by
    intro u
    by_cases hu : u ∈ Ioo l r
    · obtain ⟨δ, hδ, h⟩ := hloc u hu
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hu⟩
  choose δ hδ hg using hloc'
  have hstat (u : ℝ) (hu : u ∈ Ioo l r) {ζ ζ' : ℂ} (hζ : ζ ∈ ball (u : ℂ) (δ u) ∩ QuantumZipper.H)
      (hζ' : ζ' ∈ ball (u : ℂ) (δ u) ∩ QuantumZipper.H) : g ζ ∈ fillH T ↔ g ζ' ∈ fillH T := by
    refine fillH_iff_of_isPreconnected ((isPreconnected_halfBall _ _).image _ (hg u hu).1) ?_
      ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', rfl⟩
    rw [hT.closure_eq]
    rintro _ ⟨w, hw, rfl⟩
    exact (hg u hu).2 hw
  let c (u : ℝ) : ℂ := (u : ℂ) + ((δ u / 2 : ℝ) : ℂ) * I
  have hc (u : ℝ) : c u ∈ ball (u : ℂ) (δ u) ∩ QuantumZipper.H :=
    mem_halfBall_up (by linarith [hδ u]) (by linarith [hδ u])
  let b (u : ℝ) : Bool := decide (g (c u) ∈ fillH T)
  have hnear (u u' : ℝ) (hu : u ∈ Ioo l r) (hu' : u' ∈ Ioo l r) (h : |u' - u| < δ u) :
      b u' = b u := by
    have hw := halfBall_common (hδ u') h
    have e1 := hstat u hu (hc u) hw.1
    have e2 := hstat u' hu' (hc u') hw.2
    exact decide_eq_decide.2 (e2.trans e1.symm)
  have hcont : ContinuousOn b (Ioo l r) := by
    intro u hu
    have hev : b =ᶠ[𝓝 u] fun _ => b u := by
      have h1 : Ioo l r ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
      filter_upwards [h1, Metric.ball_mem_nhds u (hδ u)] with u' hu' h'
      rw [mem_ball, Real.dist_eq] at h'
      exact hnear u u' hu hu' h'
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  obtain ⟨δa, hδa, ha⟩ := hanc
  have hbξ : b ξ = false := by
    have hm : 0 < min (δ ξ) δa := lt_min (hδ ξ) hδa
    have hw := mem_halfBall_up (u := ξ) (show 0 < min (δ ξ) δa / 2 by positivity)
      (show min (δ ξ) δa / 2 < min (δ ξ) δa by linarith)
    have hw1 : (ξ : ℂ) + ((min (δ ξ) δa / 2 : ℝ) : ℂ) * I ∈ ball (ξ : ℂ) (δ ξ) ∩ QuantumZipper.H :=
      ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
    have hw2 : (ξ : ℂ) + ((min (δ ξ) δa / 2 : ℝ) : ℂ) * I ∈ ball (ξ : ℂ) δa ∩ QuantumZipper.H :=
      ⟨ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
    have e := hstat ξ hξ (hc ξ) hw1
    exact decide_eq_false fun h => ha _ hw2 (e.1 h)
  intro u hu
  have hbu : b u = false := (isPreconnected_Ioo.constant hcont hu hξ).trans hbξ
  refine ⟨δ u, hδ u, (hg u hu).1, (hg u hu).2, fun ζ hζ hfill => ?_⟩
  have hcu : g (c u) ∈ fillH T := (hstat u hu (hc u) hζ).2 hfill
  exact of_decide_eq_false hbu hcu

/-- An injective chart keeps points off a trace off the image trace. -/
theorem image_avoid {f : ℂ → ℂ} {S T : Set ℂ} (hinj : InjOn f S) (hT : T ⊆ S) {w : ℂ}
    (hw : w ∈ S) (hwT : w ∉ T) : f w ∉ f '' T := by
  rintro ⟨p, hp, hpw⟩
  exact hwT ((hinj (hT hp) hw hpw) ▸ hp)

/-- Points of a trace in the open half plane lie in its filling. -/
theorem mem_fillH_of_mem {A : Set ℂ} {z : ℂ} (hz : z ∈ A) (hzH : z ∈ QuantumZipper.H) : z ∈ fillH A :=
  ⟨hzH, Or.inl (subset_closure hz)⟩

/-- The inverse map avoids the trace. -/
theorem fwdMapInv_notMem_trace {W : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ} (hη : IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    fwdMapInv W t ζ ∉ η '' Icc 0 t := by
  intro hmem
  have hout : fwdMapInv W t ζ ∈ QuantumZipper.H \ fwdHull W t := by
    rw [← QuantumZipper.RS.image_fwdMapInv_H hW hW0 ht]
    exact mem_image_of_mem _ hζ
  apply hout.2
  rw [hη.2.2 t ht]
  exact mem_fillH_of_mem hmem hout.1

end IGBlueprint.Lib.N6_4
