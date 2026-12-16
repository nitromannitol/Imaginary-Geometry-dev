import IGBlueprint.Lib.N1_2Chart
import IGBlueprint.Lib.N1_1Curve
import InteractingSLE.Foundations.Topology.Schoenflies.Disc
import QuantumZipper.Proofs.Complex.BasicsReflection
import QuantumZipper.Proofs.Complex.HoloLog

/-!
# Node 4.5, clause 3: strip charts of Jordan domains

* `jChart`: for `φ` continuous and injective on the closed unit disc (a Schoenflies map), a boundary
  point `u` and a real shift `a`, the sphere map `pt z ↦ φ (u · cayley (z + a))`, `pole ↦ φ u`.
* `stripChart_jChart`: it is a strip chart of `φ (𝔻)` from `φ (u · cayley a)` to `φ u`.
* `exists_stripChart`: a bounded complementary component of a Jordan curve `Γ` has a strip chart
  between any two distinct points of `Γ`, which maps the closed half plane onto the closure of the
  component, with `frontier half` going onto `Γ`.
* `exists_lift_calibrated`: an injective holomorphic self-map `F` of `ℍ`, continuous up to an open
  real interval `I` which it maps into `ℝ`, has a continuous argument of `F'` on `ℍ` tending to `0`
  at every point of `I` (Schwarz reflection across `I`, the holomorphic logarithm of `F'` on `ℍ`,
  and the local branches glued along the connected `I`).
* `exists_calibrated`: hence a strip chart of a region in `half` whose real ray `s.ray` goes into
  the real line has the calibration of `Pocket.calibrated` on that side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open QuantumZipper.CA (cayley cayleyInv)

namespace IGBlueprint.Lib.N4_5

open IGBlueprint

/-! ### The Cayley transform at infinity -/

theorem tendsto_cayley_cobounded : Tendsto cayley (cobounded ℂ) (𝓝 1) := by
  have e : ∀ w : ℂ, w + Complex.I ≠ 0 → cayley w = 1 - 2 * Complex.I * (w + Complex.I)⁻¹ := by
    intro w hw
    unfold cayley
    field_simp
    ring
  have h1 : Tendsto (fun w : ℂ => w + Complex.I) (cobounded ℂ) (cobounded ℂ) :=
    tendsto_add_const_cobounded _
  have h2 : Tendsto (fun w : ℂ => 1 - 2 * Complex.I * (w + Complex.I)⁻¹) (cobounded ℂ) (𝓝 1) := by
    have := ((tendsto_inv₀_cobounded.comp h1).const_mul (2 * Complex.I)).const_sub (1 : ℂ)
    simpa using this
  refine h2.congr' ?_
  have hev : ∀ᶠ w in cobounded ℂ, w + Complex.I ≠ 0 := by
    have := h1.eventually (eventually_ne_cobounded (0 : ℂ))
    exact this
  filter_upwards [hev] with w hw
  exact (e w hw).symm

theorem add_mem_Hbar {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) (a : ℝ) : z + a ∈ QuantumZipper.Hbar := by
  show 0 ≤ (z + a).im
  have h : 0 ≤ z.im := hz
  simpa using h

theorem add_mem_H {z : ℂ} (hz : z ∈ QuantumZipper.H) (a : ℝ) : z + a ∈ QuantumZipper.H := by
  show 0 < (z + a).im
  have h : 0 < z.im := hz
  simpa using h

/-- The Cayley transform of the shifted point, extended to the sphere by `1` at the pole. -/
def cS (a : ℝ) (p : Sph) : ℂ := p.elim 1 fun z => cayley (z + a)

theorem continuousOn_cS (a : ℝ) : ContinuousOn (cS a) (closure half) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
    exact tendsto_cayley_cobounded.comp (tendsto_add_const_cobounded _)
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    have hz : z ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hp
    have hne : z + a + Complex.I ≠ 0 :=
      QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (add_mem_Hbar hz a)
    exact (QuantumZipper.CA.differentiableAt_cayley hne).continuousAt.comp
      (f := fun x : ℂ => x + (a : ℂ)) (continuous_add_const (a : ℂ)).continuousAt

theorem cS_mem_closedBall (a : ℝ) {p : Sph} (hp : p ∈ closure half) : cS a p ∈ closedBall (0 : ℂ) 1 := by
  induction p using OnePoint.rec with
  | infty => show (1 : ℂ) ∈ closedBall (0 : ℂ) 1; simp
  | coe z =>
    have hz : z ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hp
    exact (QuantumZipper.CA.bijOn_cayley_Hbar.mapsTo (add_mem_Hbar hz a)).1

theorem cS_injOn (a : ℝ) : InjOn (cS a) (closure half) := by
  intro p hp q hq hpq
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have hw : w ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hq
      exact absurd hpq.symm ((QuantumZipper.CA.bijOn_cayley_Hbar.mapsTo (add_mem_Hbar hw a)).2)
  | coe z =>
    have hz : z ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hp
    have hz' : z + a ∈ QuantumZipper.Hbar := add_mem_Hbar hz a
    induction q using OnePoint.rec with
    | infty => exact absurd hpq ((QuantumZipper.CA.bijOn_cayley_Hbar.mapsTo hz').2)
    | coe w =>
      have hw : w ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hq
      have hw' : w + a ∈ QuantumZipper.Hbar := add_mem_Hbar hw a
      have := QuantumZipper.CA.bijOn_cayley_Hbar.injOn hz' hw' hpq
      have : z = w := by linear_combination this
      rw [this]

/-! ### The chart -/

/-- The strip chart read off a Schoenflies map `φ`, a boundary point `u` and a shift `a`. -/
def jChart (φ : ℂ → ℂ) (u : ℂ) (a : ℝ) : SphereMap := fun p => pt (φ (u * cS a p))

variable {φ : ℂ → ℂ} {u : ℂ} {a : ℝ}

theorem mul_mem_closedBall (hu : ‖u‖ = 1) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    u * w ∈ closedBall (0 : ℂ) 1 := by
  simp only [mem_closedBall, dist_zero_right, norm_mul, hu, one_mul] at hw ⊢
  exact hw

theorem mul_mem_ball (hu : ‖u‖ = 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : u * w ∈ ball (0 : ℂ) 1 := by
  simp only [mem_ball, dist_zero_right, norm_mul, hu, one_mul] at hw ⊢
  exact hw

theorem pt_mem_half {z : ℂ} (hz : z ∈ H) : pt z ∈ half := ⟨z, hz, rfl⟩

theorem mem_H_of_pt {z : ℂ} (hz : pt z ∈ half) : z ∈ H := by
  obtain ⟨w, hw, hwz⟩ := hz
  have : w = z := OnePoint.coe_injective hwz
  exact this ▸ hw

theorem half_subset_closure : half ⊆ closure half := subset_closure

theorem stripChart_jChart (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (closedBall 0 1))
    (hd : DifferentiableOn ℂ φ (ball 0 1)) (hU : IsRegion (pt '' (φ '' ball 0 1)))
    (hu : ‖u‖ = 1) :
    StripChart (jChart φ u a) (pt '' (φ '' ball 0 1)) (pt (φ (u * cayley a))) (pt (φ u)) := by
  have hcont : ContinuousOn (jChart φ u a) (closure half) := by
    refine OnePoint.continuous_coe.comp_continuousOn (hc.comp ((continuousOn_const.mul (continuousOn_cS a)))
      fun p hp => mul_mem_closedBall hu (cS_mem_closedBall a hp))
  have hball : ∀ z ∈ H, u * cS a (pt z) ∈ ball (0 : ℂ) 1 := fun z hz =>
    mul_mem_ball hu (QuantumZipper.CA.cayley_mem_ball (add_mem_H hz a))
  refine ⟨⟨⟨⟨N1_2.isRegion_half, hU, ⟨?_, ?_, ?_⟩, hcont.mono half_subset_closure, ?_⟩, hcont⟩,
    ?_, ?_⟩, ?_⟩
  · rintro p ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, hball z hz, rfl⟩, rfl⟩
  · intro p hp q hq hpq
    have hpq' : φ (u * cS a p) = φ (u * cS a q) := OnePoint.coe_injective hpq
    have h1 := hi (mul_mem_closedBall hu (cS_mem_closedBall a (half_subset_closure hp)))
      (mul_mem_closedBall hu (cS_mem_closedBall a (half_subset_closure hq))) hpq'
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    exact cS_injOn a (half_subset_closure hp) (half_subset_closure hq) (mul_left_cancel₀ hu0 h1)
  · rintro p ⟨w, ⟨b, hb, rfl⟩, rfl⟩
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hb' : u⁻¹ * b ∈ ball (0 : ℂ) 1 := by
      have : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
      exact mul_mem_ball this hb
    have hb1 : u⁻¹ * b ≠ 1 := by rintro h; rw [h] at hb'; simp at hb'
    refine ⟨pt (cayleyInv (u⁻¹ * b) - a), pt_mem_half ?_, ?_⟩
    · have := QuantumZipper.CA.cayleyInv_mem_H hb'
      show 0 < (cayleyInv (u⁻¹ * b) - a).im
      have h : 0 < (cayleyInv (u⁻¹ * b)).im := this
      simpa using h
    · show pt (φ (u * cayley (cayleyInv (u⁻¹ * b) - a + a))) = pt (φ b)
      rw [sub_add_cancel, QuantumZipper.CA.cayley_cayleyInv hb1, ← mul_assoc, mul_inv_cancel₀ hu0,
        one_mul]
  · intro z hz _
    have hz' : z ∈ H := mem_H_of_pt hz
    have hne : z + a + Complex.I ≠ 0 :=
      QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (add_mem_H hz' a))
    have e : localCoord (jChart φ u a) = fun z => φ (u * cayley (z + a)) := rfl
    rw [e]
    have hφ : DifferentiableAt ℂ φ (u * cayley (z + a)) :=
      (hd _ (hball z hz')).differentiableAt (isOpen_ball.mem_nhds (hball z hz'))
    exact hφ.comp (f := fun z => u * cayley (z + a)) z ((((QuantumZipper.CA.differentiableAt_cayley hne).comp z
      (differentiableAt_id.add_const _)).const_mul u))
  · show pt (φ (u * cayley ((0 : ℂ) + a))) = pt (φ (u * cayley a))
    rw [zero_add]
  · show pt (φ (u * 1)) = pt (φ u)
    rw [mul_one]
  · intro p hp q hq hpq
    have hpq' : φ (u * cS a p) = φ (u * cS a q) := OnePoint.coe_injective hpq
    have h1 := hi (mul_mem_closedBall hu (cS_mem_closedBall a hp))
      (mul_mem_closedBall hu (cS_mem_closedBall a hq)) hpq'
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    exact cS_injOn a hp hq (mul_left_cancel₀ hu0 h1)


/-! ### Images of the closed half plane and of its frontier -/

theorem norm_cayley_ofReal (x : ℝ) : ‖cayley x‖ = 1 := by
  have hne : (x : ℂ) + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  have h : (x : ℂ) - Complex.I = (starRingEnd ℂ) ((x : ℂ) + Complex.I) := by
    simp [sub_eq_add_neg]
  rw [QuantumZipper.CA.cayley, norm_div, h, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hne)]

theorem pt_mem_closure_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h1 : z ∈ closure QuantumZipper.H := by
    rw [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
    exact hz
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h1, rfl⟩

theorem pole_mem_closure_half : pole ∈ closure half := by
  have h : Tendsto (fun n : ℕ => pt ((n : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℂ) * Complex.I) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_natCast_atTop_atTop (R := ℝ)
    have h2 : Tendsto ((↑) : ℂ → OnePoint ℂ) (cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    exact h2.comp h1
  refine mem_closure_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact pt_mem_half (z := (n : ℂ) * Complex.I) (show 0 < ((n : ℂ) * Complex.I).im by simpa using hn)

theorem cS_image_closure (a : ℝ) : cS a '' closure half = closedBall (0 : ℂ) 1 := by
  refine Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact cS_mem_closedBall a hp) fun w hw => ?_
  by_cases h1 : w = 1
  · exact ⟨pole, pole_mem_closure_half, h1.symm⟩
  · have hH := QuantumZipper.CA.cayleyInv_mem_Hbar hw
    refine ⟨pt (cayleyInv w - a), pt_mem_closure_half ?_, ?_⟩
    · have h : 0 ≤ (cayleyInv w).im := hH
      simpa using h
    · show cayley (cayleyInv w - a + a) = w
      rw [sub_add_cancel, QuantumZipper.CA.cayley_cayleyInv h1]

theorem cS_image_frontier (a : ℝ) : cS a '' (closure half \ half) = sphere (0 : ℂ) 1 := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨p, ⟨hp, hph⟩, rfl⟩
    induction p using OnePoint.rec with
    | infty => show (1 : ℂ) ∈ sphere (0 : ℂ) 1; simp
    | coe z =>
      have hz : 0 ≤ z.im := N1_1.mem_closure_half hp
      have hz' : z.im = 0 := le_antisymm (not_lt.1 fun h => hph (pt_mem_half h)) hz
      have e : z + a = ((z.re + a : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hz']
      show cayley (z + a) ∈ sphere (0 : ℂ) 1
      rw [e, mem_sphere_zero_iff_norm]
      exact norm_cayley_ofReal _
  · by_cases h1 : w = 1
    · refine ⟨pole, ⟨pole_mem_closure_half, ?_⟩, h1.symm⟩
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    · have hwb : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
      have hH := QuantumZipper.CA.cayleyInv_mem_Hbar hwb
      refine ⟨pt (cayleyInv w - a), ⟨pt_mem_closure_half ?_, ?_⟩, ?_⟩
      · have h : 0 ≤ (cayleyInv w).im := hH
        simpa using h
      · intro hm
        have hm' := add_mem_H (mem_H_of_pt hm) a
        rw [sub_add_cancel] at hm'
        have := QuantumZipper.CA.cayley_mem_ball hm'
        rw [QuantumZipper.CA.cayley_cayleyInv h1] at this
        rw [mem_sphere_zero_iff_norm] at hw
        rw [mem_ball_zero_iff, hw] at this
        exact lt_irrefl _ this
      · show cayley (cayleyInv w - a + a) = w
        rw [sub_add_cancel, QuantumZipper.CA.cayley_cayleyInv h1]

theorem mul_image_closedBall (hu : ‖u‖ = 1) : (u * ·) '' closedBall (0 : ℂ) 1 = closedBall 0 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact mul_mem_closedBall hu hw) fun w hw => ?_
  refine ⟨u⁻¹ * w, mul_mem_closedBall (by rw [norm_inv, hu, inv_one]) hw, ?_⟩
  show u * (u⁻¹ * w) = w
  rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]

theorem mul_image_sphere (hu : ‖u‖ = 1) : (u * ·) '' sphere (0 : ℂ) 1 = sphere 0 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hs : ∀ {v : ℂ}, ‖v‖ = 1 → ∀ w ∈ sphere (0 : ℂ) 1, v * w ∈ sphere (0 : ℂ) 1 := fun hv w hw => by
    rw [mem_sphere_zero_iff_norm] at hw ⊢; rw [norm_mul, hv, hw, one_mul]
  refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hs hu w hw) fun w hw => ?_
  refine ⟨u⁻¹ * w, hs (by rw [norm_inv, hu, inv_one]) w hw, ?_⟩
  show u * (u⁻¹ * w) = w
  rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]

theorem jChart_image_closure (hu : ‖u‖ = 1) :
    jChart φ u a '' closure half = pt '' (φ '' closedBall 0 1) := by
  have e : jChart φ u a = pt ∘ φ ∘ (u * ·) ∘ cS a := rfl
  rw [e, image_comp, image_comp, image_comp, cS_image_closure, mul_image_closedBall hu]

theorem jChart_image_frontier (hu : ‖u‖ = 1) :
    jChart φ u a '' (closure half \ half) = pt '' (φ '' sphere 0 1) := by
  have e : jChart φ u a = pt ∘ φ ∘ (u * ·) ∘ cS a := rfl
  rw [e, image_comp, image_comp, image_comp, cS_image_frontier, mul_image_sphere hu]

/-! ### Jordan domains -/

open LQGMetric.JordanMap in
/-- **A strip chart of a Jordan domain** between two distinct points of its boundary curve. -/
theorem exists_stripChart {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {z₀ : ℂ} (hz₀ : z₀ ∈ Γᶜ)
    (hb : IsBounded (connectedComponentIn Γᶜ z₀)) {x y : ℂ} (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : x ≠ y) :
    ∃ f : SphereMap, StripChart f (pt '' connectedComponentIn Γᶜ z₀) (pt x) (pt y) ∧
      f '' closure half = pt '' (connectedComponentIn Γᶜ z₀ ∪ Γ) ∧
      f '' (closure half \ half) = pt '' Γ := by
  obtain ⟨φ, hc, hi, hd, -, hball, hsph⟩ := InteractingSLE.Foundations.Schoenflies.schoenflies_disc hΓ hz₀ hb
  obtain ⟨v, hv, rfl⟩ : y ∈ φ '' sphere 0 1 := hsph ▸ hy
  obtain ⟨s, hs, rfl⟩ : x ∈ φ '' sphere 0 1 := hsph ▸ hx
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
  set t := v⁻¹ * s with ht
  have ht1 : ‖t‖ = 1 := by rw [ht, norm_mul, norm_inv, hv1, hs1, inv_one, one_mul]
  have htne : t ≠ 1 := by
    intro h
    have : s = v := by
      have := congrArg (v * ·) h
      simp only [ht, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul, mul_one] at this
      exact this
    exact hxy (by rw [this])
  have htb : t ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall, dist_zero_right, ht1]
  -- the real point of the circle point `t`
  have hre : cayleyInv t ∉ QuantumZipper.H := by
    intro hm
    have := QuantumZipper.CA.cayley_mem_ball hm
    rw [QuantumZipper.CA.cayley_cayleyInv htne, mem_ball_zero_iff, ht1] at this
    exact lt_irrefl _ this
  have him : (cayleyInv t).im = 0 :=
    le_antisymm (not_lt.1 hre) (QuantumZipper.CA.cayleyInv_mem_Hbar htb)
  set a := (cayleyInv t).re with ha
  have hca : cayley a = t := by
    have : ((a : ℝ) : ℂ) = cayleyInv t := by apply Complex.ext <;> simp [ha, him]
    rw [this, QuantumZipper.CA.cayley_cayleyInv htne]
  have hUo : IsOpen (connectedComponentIn Γᶜ z₀) :=
    (InteractingSLE.Foundations.Schoenflies.isCompact_of_isJordanCurve hΓ).isClosed.isOpen_compl.connectedComponentIn
  have hUc : IsConnected (connectedComponentIn Γᶜ z₀) := isConnected_connectedComponentIn_iff.2 hz₀
  have hreg : IsRegion (pt '' (φ '' ball 0 1)) := by
    rw [hball]
    exact ⟨OnePoint.isOpenMap_coe _ hUo, hUc.image _ OnePoint.continuous_coe.continuousOn⟩
  have hS := stripChart_jChart (a := a) hc hi hd hreg hv1
  rw [hca, ht, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul] at hS
  refine ⟨jChart φ v a, hball ▸ hS, ?_, ?_⟩
  · rw [jChart_image_closure hv1, ← ball_union_sphere, image_union, hball, hsph]
  · rw [jChart_image_frontier hv1, hsph]


/-! ### Calibration: a lift of the argument of the derivative, vanishing on a real base -/

section Calib

open Complex

local notation "QH" => QuantumZipper.H

variable {F : ℂ → ℂ} {I : Set ℝ}

theorem isOpen_QH : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im

theorem isPreconnected_QH : IsPreconnected QH :=
  (convex_halfSpace_im_gt 0).isPreconnected

theorem compl_unbounded_QH : ∀ a ∉ QH, ¬ IsBounded (connectedComponentIn QHᶜ a) := by
  intro a ha hb
  have hc : IsPreconnected QHᶜ := by
    have e : QHᶜ = {z : ℂ | z.im ≤ 0} := by ext z; simp [QuantumZipper.H]
    rw [e]; exact (convex_halfSpace_im_le 0).isPreconnected
  have hsub : QHᶜ ⊆ connectedComponentIn QHᶜ a := hc.subset_connectedComponentIn ha subset_rfl
  have hb' : IsBounded (QHᶜ) := hb.subset hsub
  obtain ⟨R, hR⟩ := hb'.subset_closedBall 0
  have hm : (((-(|R| + 1) : ℝ) : ℂ) * Complex.I) ∈ QHᶜ := by
    show ¬ (0 < (((-(|R| + 1) : ℝ) : ℂ) * Complex.I).im)
    have e : (((-(|R| + 1) : ℝ) : ℂ) * Complex.I).im = -(|R| + 1) := by simp
    rw [e]; linarith [abs_nonneg R]
  have := hR hm
  rw [mem_closedBall, dist_zero_right] at this
  have h2 : ‖(((-(|R| + 1) : ℝ) : ℂ) * Complex.I)‖ = |R| + 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (show 0 < |R| + 1 by positivity)]
  rw [h2] at this
  linarith [le_abs_self R]

/-- Real slopes of a function with real values on the real line are real. -/
theorem im_deriv_eq_zero {G : ℂ → ℂ} {g : ℂ} {t : ℝ} (hG : HasDerivAt G g t)
    (hr : ∀ᶠ y : ℝ in 𝓝 t, (G (y : ℂ)).im = 0) : g.im = 0 := by
  have h1 := hG.comp_ofReal.tendsto_slope_zero_right
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (h⁻¹ • (G ((t + h : ℝ) : ℂ) - G (t : ℂ))).im = 0 := by
    have hc : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) := by
      have := (continuous_const_add t).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually hr, eventually_mem_nhdsWithin.mono fun _ h => h] with h hh _
    have h0 : (G (t : ℂ)).im = 0 := hr.self_of_nhds
    have hh' : (G ((t : ℂ) + (h : ℂ))).im = 0 := by simpa using hh
    simp [Complex.smul_im, hh', h0]
  have h3 : Tendsto (fun h : ℝ => (h⁻¹ • (G ((t + h : ℝ) : ℂ) - G (t : ℂ))).im) (𝓝[>] 0) (𝓝 g.im) :=
    (Complex.continuous_im.tendsto g).comp (by simpa using h1)
  exact tendsto_nhds_unique_of_eventuallyEq h3 tendsto_const_nhds h2

/-- A function that maps upward vertical rays above a real point into `ℍ`, real at the point, has
derivative with nonnegative real part there. -/
theorem re_deriv_nonneg {G : ℂ → ℂ} {g : ℂ} {t : ℝ} (hG : HasDerivAt G g t) (h0 : (G t).im = 0)
    (hup : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < (G ((t : ℂ) + (y : ℂ) * Complex.I)).im) : 0 ≤ g.re := by
  have hv : HasDerivAt (fun y : ℝ => (t : ℂ) + y * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (t : ℂ)
  have hG' : HasDerivAt G g ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hG
  have hc := (hG'.comp (0 : ℝ) hv).tendsto_slope_zero_right
  have h3 : Tendsto (fun h : ℝ => (h⁻¹ • ((G ∘ fun y : ℝ => (t : ℂ) + y * Complex.I) (0 + h) -
      (G ∘ fun y : ℝ => (t : ℂ) + y * Complex.I) 0)).im) (𝓝[>] 0) (𝓝 (g * Complex.I).im) :=
    (Complex.continuous_im.tendsto _).comp hc
  have hgI : (g * Complex.I).im = g.re := by simp
  rw [hgI] at h3
  refine ge_of_tendsto h3 ?_
  filter_upwards [hup, eventually_mem_nhdsWithin] with y hy hy0
  have hy0' : 0 < y := hy0
  simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_mul, add_zero, Complex.smul_im,
    Complex.sub_im, h0, sub_zero]
  exact mul_nonneg (inv_nonneg.2 hy0'.le) hy.le


/-- The `2π`-multiples, a discrete set. -/
abbrev TT : Set ℝ := (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ)

theorem isDiscrete_TT : IsDiscrete TT :=
  (SetLike.isDiscrete_iff_discreteTopology).2 inferInstance

theorem mem_TT (n : ℤ) : (n : ℝ) * (2 * Real.pi) ∈ TT :=
  ⟨n, by simp [zsmul_eq_mul]⟩

theorem exp_mul_I_TT {c : ℝ} (hc : c ∈ TT) (x : ℝ) :
    Complex.exp (((x + c : ℝ) : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) := by
  obtain ⟨n, rfl⟩ := hc
  have e : (((x + n • (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast [zsmul_eq_mul]; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem neg_mem_TT {c : ℝ} (hc : c ∈ TT) : -c ∈ TT := (AddSubgroup.zmultiples (2 * Real.pi)).neg_mem hc

theorem sub_mem_TT {c d : ℝ} (hc : c ∈ TT) (hd : d ∈ TT) : c - d ∈ TT :=
  (AddSubgroup.zmultiples (2 * Real.pi)).sub_mem hc hd

/-- The reflection of `F` across a real interval of `I` around `t`, with its properties. -/
theorem local_calib (hd : DifferentiableOn ℂ F QH) (hH : MapsTo F QH QH) (hI : IsOpen I)
    (hc : ContinuousOn F (QH ∪ (fun r : ℝ => (r : ℂ)) '' I))
    (hi : InjOn F (QH ∪ (fun r : ℝ => (r : ℂ)) '' I)) (hr : ∀ t ∈ I, (F t).im = 0)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L QH) (hexp : ∀ z ∈ QH, Complex.exp (L z) = deriv F z)
    {t : ℝ} (ht : t ∈ I) :
    ∃ δ > 0, ∃ c ∈ TT, (∀ z ∈ QH ∩ ball (t : ℂ) δ, (L z).im = Complex.arg (deriv F z) + c) ∧
      Tendsto (fun z => Complex.arg (deriv F z)) (𝓝[QH] (t : ℂ)) (𝓝 0) := by
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI t ht
  have hrealI : ∀ z ∈ ball (t : ℂ) ε, z.im = 0 → z.re ∈ I := fun z hz h0 => by
    apply hεI
    rw [Real.ball_eq_Ioo, mem_Ioo]
    have h1 : dist z t < ε := hz
    have h2 : |z.re - t| ≤ dist z t := by
      rw [Complex.dist_eq]
      have := Complex.abs_re_le_norm (z - t)
      simpa using this
    constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt h2 h1)]
  have hzre : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z h0 => by
    apply Complex.ext <;> simp [h0]
  have hsub : QuantumZipper.Hbar ∩ ball (t : ℂ) ε ⊆ QH ∪ (fun r : ℝ => (r : ℂ)) '' I := by
    rintro z ⟨hz1, hz2⟩
    rcases (show 0 ≤ z.im from hz1).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨z.re, hrealI z hz2 h.symm, hzre z h.symm⟩
  obtain ⟨G, hGd, hGF, hGc⟩ := QuantumZipper.CA.exists_reflection_extension (g := F) (x := t) (r := ε)
    (hd.mono inter_subset_left) (hc.mono hsub) fun z hz h0 => by
      rw [← hzre z h0]; exact hr _ (hrealI z hz h0)
  have htb : (t : ℂ) ∈ ball (t : ℂ) ε := mem_ball_self hε
  -- the classes of `G`
  have hGup : ∀ z ∈ ball (t : ℂ) ε, 0 < z.im → 0 < (G z).im := fun z hz h => by
    rw [hGF ⟨h.le, hz⟩]; exact hH h
  have hGdown : ∀ z ∈ ball (t : ℂ) ε, z.im < 0 → (G z).im < 0 := fun z hz h => by
    have hz' := QuantumZipper.CA.conj_mem_ball_ofReal hz
    have := hGc _ hz'
    rw [Complex.conj_conj] at this
    rw [this, Complex.conj_im, neg_lt_zero]
    exact hGup _ hz' (by simpa using h)
  have hG0 : ∀ z ∈ ball (t : ℂ) ε, z.im = 0 → (G z).im = 0 := fun z hz h => by
    rw [hGF ⟨h.symm.le, hz⟩, ← hzre z h]; exact hr _ (hrealI z hz h)
  have hGinj : InjOn G (ball (t : ℂ) ε) := by
    intro z hz w hw he
    have hcase : ∀ z ∈ ball (t : ℂ) ε, 0 ≤ z.im → G z = F z ∧ z ∈ QH ∪ (fun r : ℝ => (r : ℂ)) '' I :=
      fun z hz h => ⟨hGF ⟨h, hz⟩, hsub ⟨h, hz⟩⟩
    rcases lt_trichotomy z.im 0 with hz0 | hz0 | hz0 <;>
      rcases lt_trichotomy w.im 0 with hw0 | hw0 | hw0
    · have hz' := QuantumZipper.CA.conj_mem_ball_ofReal hz
      have hw' := QuantumZipper.CA.conj_mem_ball_ofReal hw
      have e1 := hGc _ hz'; have e2 := hGc _ hw'
      rw [Complex.conj_conj] at e1 e2
      rw [e1, e2] at he
      have he' := congrArg (starRingEnd ℂ) he
      simp only [Complex.conj_conj] at he'
      obtain ⟨a1, a2⟩ := hcase _ hz' (by simp [hz0.le])
      obtain ⟨b1, b2⟩ := hcase _ hw' (by simp [hw0.le])
      rw [a1, b1] at he'
      have := hi a2 b2 he'
      simpa using congrArg (starRingEnd ℂ) this
    · exact absurd he (fun h => by have := hGdown z hz hz0; rw [h, hG0 w hw hw0] at this; exact lt_irrefl _ this)
    · exact absurd he (fun h => by have := hGdown z hz hz0; rw [h] at this; linarith [hGup w hw hw0])
    · exact absurd he (fun h => by have := hGdown w hw hw0; rw [← h, hG0 z hz hz0] at this; exact lt_irrefl _ this)
    · obtain ⟨a1, a2⟩ := hcase z hz hz0.ge; obtain ⟨b1, b2⟩ := hcase w hw hw0.ge
      rw [a1, b1] at he; exact hi a2 b2 he
    · exact absurd he (fun h => by have := hGup w hw hw0; rw [← h, hG0 z hz hz0] at this; exact lt_irrefl _ this)
    · exact absurd he (fun h => by have := hGdown w hw hw0; rw [← h] at this; linarith [hGup z hz hz0])
    · exact absurd he (fun h => by have := hGup z hz hz0; rw [h, hG0 w hw hw0] at this; exact lt_irrefl _ this)
    · obtain ⟨a1, a2⟩ := hcase z hz hz0.le; obtain ⟨b1, b2⟩ := hcase w hw hw0.le
      rw [a1, b1] at he; exact hi a2 b2 he
  -- the derivative at `t`
  have hGat : ∀ z ∈ ball (t : ℂ) ε, DifferentiableAt ℂ G z := fun z hz =>
    (hGd z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  set g := deriv G t with hg
  have hgd : HasDerivAt G g t := (hGat _ htb).hasDerivAt
  have hgim : g.im = 0 := by
    refine im_deriv_eq_zero hgd ?_
    have hc' : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 t) (𝓝 (t : ℂ)) := Complex.continuous_ofReal.tendsto t
    filter_upwards [hc'.eventually (isOpen_ball.mem_nhds htb)] with y hy
    exact hG0 _ hy (by simp)
  have hgre : 0 ≤ g.re := by
    refine re_deriv_nonneg hgd (hG0 _ htb (by simp)) ?_
    have hc' : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
      have : Continuous fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hc'.eventually (isOpen_ball.mem_nhds htb), eventually_mem_nhdsWithin] with y hy hy0
    exact hGup _ hy (by simpa using (hy0 : 0 < y))
  have hg0 : g ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGinj htb
  have hgpos : 0 < g.re := lt_of_le_of_ne hgre fun h => hg0 (Complex.ext h.symm hgim)
  have hgslit : g ∈ Complex.slitPlane := Or.inl hgpos
  have hgarg : Complex.arg g = 0 := by
    have : g = ((g.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hgim]
    rw [this]; exact Complex.arg_ofReal_of_nonneg hgpos.le
  -- `G'` near `t`
  have hG'c : ContinuousAt (deriv G) t :=
    ((hGd.deriv isOpen_ball) _ htb).differentiableAt (isOpen_ball.mem_nhds htb) |>.continuousAt
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := Metric.mem_nhds_iff.1 (hG'c.preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds hgslit))
  set δ := min δ₀ ε with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hε
  have hballδ : ball (t : ℂ) δ ⊆ ball (t : ℂ) ε := ball_subset_ball (min_le_right _ _)
  have hderiv : ∀ z ∈ QH ∩ ball (t : ℂ) ε, deriv F z = deriv G z := fun z hz => by
    have hmem : QH ∩ ball (t : ℂ) ε ∈ 𝓝 z := (isOpen_QH.inter isOpen_ball).mem_nhds hz
    exact (Filter.eventuallyEq_of_mem hmem fun w hw =>
      (hGF ⟨show 0 ≤ w.im from le_of_lt hw.1, hw.2⟩).symm).deriv_eq
  have hslit : ∀ z ∈ ball (t : ℂ) δ, deriv G z ∈ Complex.slitPlane := fun z hz =>
    hδ₀s (ball_subset_ball (min_le_left _ _) hz)
  -- the constant
  set S := QH ∩ ball (t : ℂ) δ with hS
  have hSc : IsPreconnected S := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hdc : ContinuousOn (fun z => (L z).im - Complex.arg (deriv F z)) S := by
    refine (Complex.continuous_im.comp_continuousOn (hL.continuousOn.mono inter_subset_left)).sub ?_
    have e : EqOn (fun z => Complex.arg (deriv F z)) (fun z => Complex.arg (deriv G z)) S :=
      fun z hz => by simp only [hderiv z ⟨hz.1, hballδ hz.2⟩]
    refine ContinuousOn.congr ?_ e
    intro z hz
    exact ((Complex.continuousAt_arg (hslit z hz.2)).comp
      ((((hGd.deriv isOpen_ball) _ (hballδ hz.2)).differentiableAt
        (isOpen_ball.mem_nhds (hballδ hz.2))).continuousAt)).continuousWithinAt
  have hdT : MapsTo (fun z => (L z).im - Complex.arg (deriv F z)) S TT := by
    intro z hz
    have hne : deriv F z ≠ 0 := by rw [← hexp z hz.1]; exact Complex.exp_ne_zero _
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hexp z hz.1).trans (Complex.exp_log hne).symm)
    have : (L z).im = Complex.arg (deriv F z) + n * (2 * Real.pi) := by
      rw [hn]; simp [Complex.log_im]
    show (L z).im - Complex.arg (deriv F z) ∈ TT
    rw [this, add_sub_cancel_left]; exact mem_TT n
  set z₀ : ℂ := (t : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hz₀ : z₀ ∈ S := by
    refine ⟨show 0 < z₀.im by simp [z₀]; linarith, ?_⟩
    rw [mem_ball, Complex.dist_eq]
    have : z₀ - t = ((δ / 2 : ℝ) : ℂ) * Complex.I := by simp [z₀]
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  refine ⟨δ, hδpos, _, hdT hz₀, fun z hz => ?_, ?_⟩
  · have := hSc.constant_of_mapsTo isDiscrete_TT hdc hdT hz hz₀
    linarith
  · have h1 : Tendsto (fun z => Complex.arg (deriv G z)) (𝓝 (t : ℂ)) (𝓝 0) := by
      rw [← hgarg]; exact (Complex.continuousAt_arg hgslit).comp (f := deriv G) hG'c
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [inter_mem_nhdsWithin QH (isOpen_ball.mem_nhds htb)] with z hz
    rw [hderiv z hz]


/-- **Calibration.** An injective holomorphic self-map of `ℍ`, continuous up to an open real
interval `I` that it maps into `ℝ`, has a continuous argument of its derivative on `ℍ` tending to
`0` at every point of `I`. -/
theorem exists_lift_calibrated (hd : DifferentiableOn ℂ F QH) (hH : MapsTo F QH QH) (hI : IsOpen I)
    (hIc : IsPreconnected I) (hc : ContinuousOn F (QH ∪ (fun r : ℝ => (r : ℂ)) '' I))
    (hi : InjOn F (QH ∪ (fun r : ℝ => (r : ℂ)) '' I)) (hr : ∀ t ∈ I, (F t).im = 0) :
    ∃ a : ℂ → ℝ, Lift H F a ∧ ∀ t ∈ I, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0) := by
  classical
  have h0 : ∀ z ∈ QH, deriv F z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_QH hd (hi.mono subset_union_left) hz
  obtain ⟨L, hL, hexp⟩ := QuantumZipper.CA.Homology.exists_holo_log isOpen_QH isPreconnected_QH
    compl_unbounded_QH (deriv F) (hd.deriv isOpen_QH) h0
  have hloc := fun t (ht : t ∈ I) => local_calib hd hH hI hc hi hr hL hexp ht
  choose δ hδ c hc' hcL hlim using hloc
  -- `c` is locally constant on `I`
  have hcl : ∀ t (ht : t ∈ I) t' (ht' : t' ∈ I), |t' - t| < δ t ht → c t' ht' = c t ht := by
    intro t ht t' ht' hd'
    set η := min (δ t ht - |t' - t|) (δ t' ht') / 2 with hη
    have hηpos : 0 < η := by
      have := hδ t' ht'
      have : 0 < min (δ t ht - |t' - t|) (δ t' ht') := lt_min (by linarith) this
      positivity
    set z : ℂ := (t' : ℂ) + (η : ℂ) * Complex.I
    have hzH : z ∈ QH := show 0 < z.im by simp [z, hηpos]
    have hnz : ∀ r : ℝ, dist z r ≤ |t' - r| + η := fun r => by
      rw [Complex.dist_eq]
      have e : z - r = ((t' - r : ℝ) : ℂ) + (η : ℂ) * Complex.I := by push_cast [z]; ring
      calc ‖z - r‖ = ‖((t' - r : ℝ) : ℂ) + (η : ℂ) * Complex.I‖ := by rw [e]
        _ ≤ ‖((t' - r : ℝ) : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |t' - r| + η := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hηpos]
    have hm1 : z ∈ ball (t : ℂ) (δ t ht) := by
      have h := hnz t
      rw [mem_ball]
      have : η ≤ (δ t ht - |t' - t|) / 2 := by
        rw [hη]; gcongr; exact min_le_left _ _
      linarith
    have hm2 : z ∈ ball (t' : ℂ) (δ t' ht') := by
      have h := hnz t'
      rw [mem_ball]
      have : η ≤ δ t' ht' / 2 := by
        rw [hη]; gcongr; exact min_le_right _ _
      have hδ' := hδ t' ht'
      simp at h
      linarith
    have e1 := hcL t ht z ⟨hzH, hm1⟩
    have e2 := hcL t' ht' z ⟨hzH, hm2⟩
    linarith
  -- hence constant
  by_cases hIn : I.Nonempty
  swap
  · refine ⟨fun z => (L z).im, ⟨Complex.continuous_im.comp_continuousOn hL.continuousOn, fun z hz => ?_⟩,
      fun t ht => absurd ⟨t, ht⟩ hIn⟩
    refine ⟨h0 z hz, ?_⟩
    have hne := h0 z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hexp z hz).trans (Complex.exp_log hne).symm)
    have him : (L z).im = Complex.arg (deriv F z) + n * (2 * Real.pi) := by rw [hn]; simp [Complex.log_im]
    show deriv F z = (‖deriv F z‖ : ℂ) * Complex.exp (((L z).im : ℂ) * Complex.I)
    rw [him, exp_mul_I_TT (mem_TT n), Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨t₀, ht₀⟩ := hIn
  set C := c t₀ ht₀ with hC
  have hconst : ∀ t (ht : t ∈ I), c t ht = C := by
    let cc : ℝ → ℝ := fun t => if h : t ∈ I then c t h else 0
    have hcc : ∀ t (ht : t ∈ I), cc t = c t ht := fun t ht => by simp [cc, ht]
    have hcont : ContinuousOn cc I := by
      intro t ht
      have hm : ball t (δ t ht) ∈ 𝓝 t := isOpen_ball.mem_nhds (mem_ball_self (hδ t ht))
      have hev : ∀ᶠ t' in 𝓝[I] t, cc t' = cc t := by
        filter_upwards [inter_mem_nhdsWithin I hm] with t' ht'
        rw [hcc t' ht'.1, hcc t ht]
        refine hcl t ht t' ht'.1 ?_
        have := ht'.2; rw [Real.ball_eq_Ioo, mem_Ioo] at this
        rw [abs_lt]; constructor <;> linarith
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
    have hmaps : MapsTo cc I TT := fun t ht => by rw [hcc t ht]; exact hc' t ht
    intro t ht
    have := hIc.constant_of_mapsTo isDiscrete_TT hcont hmaps ht ht₀
    rw [hcc t ht, hcc t₀ ht₀] at this
    exact this
  refine ⟨fun z => (L z).im - C, ⟨(Complex.continuous_im.comp_continuousOn hL.continuousOn).sub
    continuousOn_const, fun z hz => ?_⟩, fun t ht => ?_⟩
  · refine ⟨h0 z hz, ?_⟩
    have hne := h0 z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hexp z hz).trans (Complex.exp_log hne).symm)
    have him : (L z).im - C = Complex.arg (deriv F z) + (n * (2 * Real.pi) - C) := by
      rw [hn]; simp [Complex.log_im]; ring
    show deriv F z = (‖deriv F z‖ : ℂ) * Complex.exp ((((L z).im - C : ℝ) : ℂ) * Complex.I)
    rw [him, exp_mul_I_TT (sub_mem_TT (mem_TT n) (hconst t₀ ht₀ ▸ hc' t₀ ht₀)),
      Complex.norm_mul_exp_arg_mul_I]
  · have hlim' := hlim t ht
    have e : ∀ᶠ z in 𝓝[H] (t : ℂ), Complex.arg (deriv F z) = (L z).im - C := by
      filter_upwards [inter_mem_nhdsWithin QH (isOpen_ball.mem_nhds (mem_ball_self (hδ t ht)))]
        with z hz
      rw [hcL t ht z hz, hconst t ht]; ring
    exact hlim'.congr' e


theorem continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuous_id.continuousAt

theorem pt_value' {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => rfl

/-- **Calibration of a strip chart** whose real ray `s.ray` goes into the real line. -/
theorem exists_calibrated {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y)
    (hU : U ⊆ half) {s : Side}
    (hreal : ∀ t ∈ s.ray, ∃ r : ℝ, f (realPt t) = realPt r) :
    ∃ a : ℂ → ℝ, Lift H (localCoord f) a ∧ ∀ t ∈ s.ray, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨⟨⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, -, -⟩, hinj⟩ := hf
  have hpole : pole ∉ U := fun h => by
    obtain ⟨z, -, hz⟩ := hU h
    exact OnePoint.coe_ne_infty z hz
  have hH : ∀ z ∈ QH, f (pt z) ∈ U := fun z hz => hbij.mapsTo (pt_mem_half hz)
  have hfin : ∀ z ∈ QH ∪ (fun r : ℝ => (r : ℂ)) '' s.ray, f (pt z) ≠ pole := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact fun h => hpole (h ▸ hH z hz)
    · obtain ⟨r, hr⟩ := hreal t ht
      show f (realPt t) ≠ pole
      rw [hr]; exact OnePoint.coe_ne_infty _
  have hcl : ∀ z ∈ QH ∪ (fun r : ℝ => (r : ℂ)) '' s.ray, pt z ∈ closure half := by
    rintro z (hz | ⟨t, -, rfl⟩)
    · exact subset_closure (pt_mem_half hz)
    · exact pt_mem_closure_half (by simp)
  have hray : IsOpen s.ray ∧ IsPreconnected s.ray := by
    cases s
    · have e : Side.left.ray = Iio 0 := by ext r; simp [Side.ray, Side.sign]
      rw [e]; exact ⟨isOpen_Iio, isPreconnected_Iio⟩
    · have e : Side.right.ray = Ioi 0 := by ext r; simp [Side.ray, Side.sign]
      rw [e]; exact ⟨isOpen_Ioi, isPreconnected_Ioi⟩
  refine exists_lift_calibrated (F := localCoord f) (I := s.ray) ?_ ?_ hray.1 hray.2 ?_ ?_ ?_
  · intro z hz
    exact (hdiff z (pt_mem_half hz) (hfin z (Or.inl hz))).differentiableWithinAt
  · intro z hz
    obtain ⟨w, hw, hwz⟩ := hU (hH z hz)
    show (value (f (pt z))).im > 0
    rw [← hwz]; exact hw
  · intro z hz
    have h1 : ContinuousWithinAt (f ∘ pt) (QH ∪ (fun r : ℝ => (r : ℂ)) '' s.ray) z :=
      (hcont (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt)
      (continuousAt_value (hfin z hz)) h1
  · intro z hz w hw he
    have he' : f (pt z) = f (pt w) := by
      rw [← pt_value' (hfin z hz), ← pt_value' (hfin w hw)]
      exact congrArg pt he
    exact OnePoint.coe_injective (hinj (hcl z hz) (hcl w hw) he')
  · intro t ht
    obtain ⟨r, hr⟩ := hreal t ht
    show (value (f (realPt t))).im = 0
    rw [hr]; simp [realPt, pt, value]

end Calib

end IGBlueprint.Lib.N4_5
