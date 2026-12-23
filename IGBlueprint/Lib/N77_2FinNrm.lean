import IGBlueprint.Lib.N77_2FinCls
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N20_1
import IGBlueprint.Lib.KoebeChartUnique
import IGBlueprint.Lib.N74_1Ray

/-!
# Node 77.2: normalized charts along a window

The radial chain depends only on `cis` of its driver (`gen_congr`). In a window the
composition of the chart with the radial inverse is the normalized chart at the later time (`Win.reciprocal`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew

section Congr

variable {W W' : Angle} {t : ℝ≥0}

theorem cis_neg_of {a b : ℝ} (h : cis a = cis b) : cis (-a) = cis (-b) := by
  have h1 : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by unfold cis; rw [← Complex.exp_neg]; push_cast; ring_nf
  rw [h1, h1, h]

theorem sol_congr (h : ∀ u ≤ t, cis (W u) = cis (W' u)) (z : ℂ) : DiskSol W t z = DiskSol W' t z := by
  funext y
  refine propext (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun u hu => ?_)))
  have h1 : cis (-W u.toNNReal) = cis (-W' u.toNNReal) :=
    cis_neg_of (h _ (by rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hu.2))
  rw [h1]

theorem dom_congr (h : ∀ u ≤ t, cis (W u) = cis (W' u)) : radialDomain W t = radialDomain W' t := by
  unfold radialDomain; simp only [sol_congr h]

theorem map_congr' (h : ∀ u ≤ t, cis (W u) = cis (W' u)) : radialMap W t = radialMap W' t := by
  funext z; unfold radialMap; rw [sol_congr h]

theorem inv_congr' (h : ∀ u ≤ t, cis (W u) = cis (W' u)) : radialInv W t = radialInv W' t := by
  funext z; unfold radialInv; simp only [dom_congr h, map_congr' h]

theorem tip_congr' (h : ∀ u ≤ t, cis (W u) = cis (W' u)) : radialTip W t = radialTip W' t := by
  unfold radialTip; rw [inv_congr' h, h t le_rfl]

theorem gen_congr (h : ∀ u ≤ t, cis (W u) = cis (W' u)) (hg : diskGenerated W t) : diskGenerated W' t := by
  have h1 : radialTip W '' Icc 0 t = radialTip W' '' Icc 0 t :=
    image_congr fun u hu => tip_congr' fun v hv => h v (hv.trans hu.2)
  unfold diskGenerated at hg ⊢
  simp only [inv_congr' h, map_congr' h, dom_congr h, h1] at hg
  exact hg

end Congr

/-- The chart after a radial step. -/
def cmp (F : SphereMap) (W : Angle) (r : ℝ≥0) : SphereMap := fun x =>
  open Classical in if x ∈ closure disc then F (pt (radialInv W r (value x))) else pole

theorem closedBall_eq : closedBall (0 : ℂ) 1 = closure D := (closure_ball _ one_ne_zero).symm

theorem pt_mem_closure {z : ℂ} : pt z ∈ closure disc ↔ z ∈ closure D := by
  rw [closure_disc_eq, closedBall_eq]
  exact ⟨fun ⟨w, hw, e⟩ => OnePoint.coe_injective e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem cmp_pt (F : SphereMap) (W : Angle) (r : ℝ≥0) {z : ℂ} (hz : z ∈ closure D) :
    cmp F W r (pt z) = F (pt (radialInv W r z)) := by
  unfold cmp; rw [ite_eq_left (pt_mem_closure.2 hz)]; rfl

theorem cmp_off (F : SphereMap) (W : Angle) (r : ℝ≥0) {x : Sph} (hx : x ∉ closure disc) : cmp F W r x = pole := by
  unfold cmp; rw [ite_eq_right hx]

namespace Win

variable {γ : ℝ → ℂ} {F : SphereMap} {s₀ S₁ : ℝ} {W : Angle} {k : ℝ → ℝ} (h : Win γ F s₀ S₁ W k)
include h

theorem extended (hγ : Fut γ) (hF : Extended F disc (Ex γ s₀)) {t : ℝ} (ht : t ∈ Icc s₀ S₁) :
    Extended (cmp F W (k t).toNNReal) disc (Ex γ t) := by
  set r := (k t).toNNReal
  have hg := h.gen' ht
  have hin : ∀ z ∈ D, radialInv W r z ∈ D := fun z hz => radialInv_mem_D h.Wc hz
  have hDc : D ⊆ closure D := subset_closure
  refine ⟨⟨hF.1.1, ⟨isOpen_ex hγ.cont hγ.zero t, isConnected_connectedComponentIn_iff.2
    (connectedComponentIn_subset _ _ (pole_mem_ex γ t))⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [cmp_pt F W r (hDc hz)]
    exact (h.dom t ht _ (hin z hz)).2 (hg.2.2.1.mapsTo hz)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [cmp_pt F W r (hDc hz), cmp_pt F W r (hDc hw)] at e
    have h1 := OnePoint.coe_injective (hF.1.2.2.1.injOn ⟨_, hin z hz, rfl⟩ ⟨_, hin w hw, rfl⟩ e)
    rw [hg.2.2.1.injOn hz hw h1]
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hF.1.2.2.1.surjOn (ex_anti γ ht.1 hy)
    obtain ⟨z, hz, e2⟩ := hg.2.2.1.surjOn ((h.dom t ht x hx).1 (e ▸ hy))
    exact ⟨pt z, ⟨z, hz, rfl⟩, by rw [cmp_pt F W r (hDc hz), e2, e]⟩
  all_goals
    have hc : ContinuousOn (cmp F W r) (closure disc) := by
      refine continuousOn_closure_disc ?_
      rw [closedBall_eq]
      have h1 : ContinuousOn (fun z => F (pt (radialInv W r z))) (closure D) :=
        (cont_ball hF).comp hg.1 fun z hz => by rw [closedBall_eq]; exact radialInv_mem_closure h.Wc hg.1 hz
      exact h1.congr fun z hz => cmp_pt F W r hz
  · exact hc.mono subset_closure
  · rintro z ⟨z', hz', e⟩ hp
    obtain rfl : z' = z := OnePoint.coe_injective e
    rw [cmp_pt F W r (hDc hz')] at hp
    have d1 := hF.1.2.2.2.2 _ ⟨_, hin z' hz', rfl⟩ hp
    have d2 : DifferentiableAt ℂ (radialInv W r) z' := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz')
    refine (d1.comp z' d2).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ball : IsOpen (ball (0 : ℂ) 1)).mem_nhds hz'] with w hw
    show value (cmp F W r (pt w)) = _
    rw [cmp_pt F W r (hDc hw)]; rfl
  · exact hc

/-- **The normalized chart at a later time of a window.** -/
theorem reciprocal (hγ : Fut γ) {c : ℝ} (hF : reciprocalDisk (seg γ s₀) c F) {t : ℝ} (ht : t ∈ Icc s₀ S₁) :
    reciprocalDisk (seg γ t) (c + k t) (cmp F W (k t).toNNReal) := by
  set r := (k t).toNNReal with hr
  have hrk : (r : ℝ) = k t := h.k_coe ht
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hW' := RadSew.contW h.Wc r
  have e0 : radialInv W r 0 = 0 := radialInv_zero hW'
  refine ⟨h.extended hγ hF.1 ht, by rw [cmp_pt F W r (subset_closure h0), e0, hF.2.1], ?_⟩
  have e1 : localCoord (invert ∘ cmp F W r) =ᶠ[𝓝 0] localCoord (invert ∘ F) ∘ radialInv W r := by
    filter_upwards [(isOpen_ball : IsOpen (ball (0 : ℂ) 1)).mem_nhds h0] with w hw
    show value (invert (cmp F W r (pt w))) = _
    rw [cmp_pt F W r (subset_closure hw)]; rfl
  have d1 : DifferentiableAt ℂ (localCoord (invert ∘ F)) (radialInv W r 0) := by
    refine differentiableAt_of_deriv_ne_zero ?_
    rw [e0, hF.2.2]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have d2 : DifferentiableAt ℂ (radialInv W r) 0 := (h.gen' ht).2.1.differentiableAt (isOpen_ball.mem_nhds h0)
  rw [e1.deriv_eq, deriv_comp 0 d1 d2, e0, hF.2.2, N20_1.deriv_radialInv_zero hW', hrk]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

end Win

/-- The capacity of a set is unique. -/
theorem cap_unique {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s t : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K t f₂) : s = t := by
  have h1 := Real.exp_le_exp.1 (N74_1Ray.exp_le_of_reciprocalDisk hK h₁ h₂)
  have h2 := Real.exp_le_exp.1 (N74_1Ray.exp_le_of_reciprocalDisk hK h₂ h₁)
  linarith

end IGBlueprint.Lib.N77_2Fin
