import IGBlueprint.Lib.N78_MvqCmp
import IGBlueprint.Lib.N78_MvqTop

/-!
# Node 78.1, `CornerStep`: which bank a map sees

`two_banks`: the map `ψ` of the half-plane onto a component of the complement of a line sends two real points `y₁`, `y₂` to a point `p` which the line passes
once. A map `φ` into the same component which tends to `p` tends to `y₁` or to `y₂` in the coordinates of `ψ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N78_Mvq

open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

/-- The coordinates of a chart on the disc. -/
theorem coord_conf {g : SphereMap} {V : Set ℂ} (hg : Extended g disc (pt '' V)) :
    IsConformalBijection (localCoord g) (ball 0 1) V ∧ ∀ z ∈ ball (0 : ℂ) 1, g (pt z) = pt (localCoord g z) := by
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hg
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, ∃ v ∈ V, g (pt z) = pt v := fun z hz => by
    obtain ⟨v, hv, e⟩ := hb.mapsTo (mem_image_of_mem pt hz); exact ⟨v, hv, e.symm⟩
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, g (pt z) = pt (localCoord g z) := fun z hz => by
    obtain ⟨v, -, e⟩ := h1 z hz
    show _ = pt (value (g (pt z)))
    rw [e]; rfl
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, localCoord g z ∈ V := fun z hz => by
    obtain ⟨v, hv, e⟩ := h1 z hz
    rw [h2 z hz] at e
    exact OnePoint.coe_injective e ▸ hv
  refine ⟨⟨fun z hz => (hd z (mem_image_of_mem pt hz) ?_).differentiableWithinAt, h3, fun z hz z' hz' e => ?_, fun v hv => ?_⟩, h2⟩
  · rw [h2 z hz]; exact OnePoint.coe_ne_infty _
  · refine OnePoint.coe_injective (hb.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') ?_)
    show g (pt z) = g (pt z')
    rw [h2 z hz, h2 z' hz', e]
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (mem_image_of_mem pt hv)
    exact ⟨z, hz, OnePoint.coe_injective ((h2 z hz).symm.trans e)⟩

theorem two_banks {V : Set ℂ} (hVo : IsOpen V) {g : SphereMap} {p : ℂ} (hg : Extended g disc (pt '' V)) (hacc : (accesses g (pt p)).encard ≤ 2)
    (hpV : p ∉ V) {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ H V) {a b : ℝ} (hc : ContinuousOn ψ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo a b))
    (hout : ∀ x ∈ Ioo a b, ψ (x : ℂ) ∉ V) {y₁ y₂ : ℝ} (h1 : y₁ ∈ Ioo a b) (h2 : y₂ ∈ Ioo a b) (hne : y₁ ≠ y₂) (e1 : ψ y₁ = p) (e2 : ψ y₂ = p)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ H) (hφV : MapsTo φ H V) {x : ℝ} (hl : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 p)) :
    Tendsto (fun u => invFunOn ψ H (φ u)) (𝓝[H] (x : ℂ)) (𝓝 (y₁ : ℂ)) ∨ Tendsto (fun u => invFunOn ψ H (φ u)) (𝓝[H] (x : ℂ)) (𝓝 (y₂ : ℂ)) := by
  obtain ⟨hG, hGp⟩ := coord_conf hg
  have hF := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  set F := invFunOn (localCoord g) (ball 0 1) with hFd
  have hGF : ∀ v ∈ V, localCoord g (F v) = v := fun v hv => hG.2.surjOn.rightInvOn_invFunOn hv
  have hgF : ∀ v ∈ V, g (pt (F v)) = pt v := fun v hv => by rw [hGp _ (hF.2.mapsTo hv), hGF v hv]
  have hψlim : ∀ y ∈ Ioo a b, Tendsto ψ (𝓝[H] (y : ℂ)) (𝓝 (ψ y)) := fun y hy =>
    (hc y (.inr ⟨y, hy, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
  set Θ : ℂ → ℂ := fun u => F (ψ u) with hΘ
  have hΘd : DifferentiableOn ℂ Θ H := hF.1.comp hψ.1 hψ.2.mapsTo
  have hΘm : MapsTo Θ H (ball 0 1) := fun u hu => hF.2.mapsTo (hψ.2.mapsTo hu)
  have hΘi : InjOn Θ H := hF.2.injOn.comp hψ.2.injOn hψ.2.mapsTo
  have hΘ1 : ∀ y ∈ Ioo a b, Tendsto (fun u => ‖Θ u‖) (𝓝[H] (y : ℂ)) (𝓝 1) := fun y hy =>
    lim_circle hF hVo hψ.2.mapsTo (hout y hy) (hψlim y hy)
  obtain ⟨ω₁, n1, l1, c1⟩ := omega hΘd hΘm hΘ1 h1
  obtain ⟨ω₂, n2, l2, c2⟩ := omega hΘd hΘm hΘ1 h2
  have hωne : ω₁ ≠ ω₂ := fun e => omega_ne hΘi hne n1 c1 (e ▸ c2)
  have hpU : pt p ∉ pt '' V := by rintro ⟨v, hv, e⟩; exact hpV (OnePoint.coe_injective e ▸ hv)
  have hdc : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ closure disc := fun z hz => subset_closure (mem_image_of_mem pt hz)
  have acc : ∀ {ω : ℂ} {y : ℝ}, Tendsto Θ (𝓝[H] (y : ℂ)) (𝓝 ω) → Tendsto ψ (𝓝[H] (y : ℂ)) (𝓝 p) → pt ω ∈ accesses g (pt p) := by
    intro ω y l l'
    have hnb := bot_real' y
    have t1 : Tendsto (fun u => pt (Θ u)) (𝓝[H] (y : ℂ)) (𝓝[closure disc] (pt ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto ω).comp l, by filter_upwards [self_mem_nhdsWithin] with u hu using hdc _ (hΘm hu)⟩
    have hωc : pt ω ∈ closure disc := isClosed_closure.mem_of_tendsto (tendsto_nhdsWithin_iff.1 t1).1 (tendsto_nhdsWithin_iff.1 t1).2
    refine mem_acc hg hpU hωc (tendsto_nhds_unique ((hg.2 _ hωc).tendsto.comp t1) (((OnePoint.continuous_coe.tendsto p).comp l').congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with u hu using (hgF _ (hψ.2.mapsTo hu)).symm
  have A1 := acc l1 (e1 ▸ hψlim _ h1)
  have A2 := acc l2 (e2 ▸ hψlim _ h2)
  have hall : ∀ w ∈ accesses g (pt p), w = pt ω₁ ∨ w = pt ω₂ := by
    intro w hw
    by_contra hcon
    rw [not_or] at hcon
    have h3 : ({w, pt ω₁, pt ω₂} : Set Sph).encard = 3 :=
      encard_eq_three.2 ⟨_, _, _, hcon.1, hcon.2, fun e => hωne (OnePoint.coe_injective e), rfl⟩
    have h4 := (encard_le_encard (show ({w, pt ω₁, pt ω₂} : Set Sph) ⊆ accesses g (pt p) by
      rintro v (rfl | rfl | rfl) <;> assumption)).trans hacc
    rw [h3] at h4
    exact absurd h4 (by norm_num)
  have hfin : {w | w ∈ closure disc ∧ g w = pt p}.Finite :=
    (finite_of_encard_le_coe (k := 2) hacc).subset fun w hw => mem_acc hg hpU hw.1 hw.2
  obtain ⟨w, hw, hwp, hwl⟩ := lim_of_fibre isClosed_closure.isCompact hg.2 hfin (μ := fun u => pt (F (φ u)))
    (OnePoint.continuous_coe.comp_continuousOn (hF.1.continuousOn.comp hφ hφV)) (fun u hu => hdc _ (hF.2.mapsTo (hφV hu))) (x := x)
    (((OnePoint.continuous_coe.tendsto p).comp hl).congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (hgF _ (hφV hu)).symm))
  have fin : ∀ {ω : ℂ} {y : ℝ}, w = pt ω → (∀ ρ > 0, ∃ δ > 0, ball ω δ ∩ ball 0 1 ⊆ Θ '' (H ∩ ball (y : ℂ) ρ)) →
      Tendsto (fun u => invFunOn ψ H (φ u)) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by
    intro ω y e hc
    have l3 : Tendsto (fun u => F (φ u)) (𝓝[H] (x : ℂ)) (𝓝 ω) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 (show Tendsto (fun u => pt (F (φ u))) (𝓝[H] (x : ℂ)) (𝓝 (pt ω)) from e ▸ hwl)
    refine Metric.tendsto_nhds.2 fun ρ hρ => ?_
    obtain ⟨δ, hδ, hs⟩ := hc ρ hρ
    filter_upwards [l3.eventually (ball_mem_nhds ω hδ), self_mem_nhdsWithin] with u hu huH
    obtain ⟨v, hv, e⟩ := hs ⟨hu, hF.2.mapsTo (hφV huH)⟩
    have h5 : ψ v = φ u := hF.2.injOn (hψ.2.mapsTo hv.1) (hφV huH) e
    rw [← h5, hψ.2.injOn.leftInvOn_invFunOn hv.1]
    exact hv.2
  rcases hall w (mem_acc hg hpU hw hwp) with h | h
  · exact .inl (fin h c1)
  · exact .inr (fin h c2)

end IGBlueprint.Lib.N78_Mvq
