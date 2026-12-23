import IGBlueprint.Lib.N11_4WlkLib
import IGBlueprint.Lib.N11_4RdgSep

/-!
# Node 11.4, the departure of a walk: copies for `Fit`

Written by `scratch/F114K/gen.py` from `N11_4RdgSep`: the proofs are the same, with `Fit J` for `J.OK`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Wlk

/-! ### From `N11_4RdgSep` -/

section

open IGBlueprint.Lib.N11_4Rdg

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4FrW
open IGBlueprint.Lib.N14_1FinTrcInn (ins)

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U₀ S : Set Sph}

/-- **The common modulus at the wall.** -/
theorem wall_modulus (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (r : Side → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
      (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U → BoxChart J r r₀ U a b →
      ∀ z₁ : ℂ, 0 < z₁.im → a.f (pt z₁) = (J.box .free).F.box.F ⟨1, 0⟩ →
      ∀ y : ℝ, |y| ≤ 5 / 4 → ∀ u ∈ closure half, a.f u = (J.box .free).F.box.F ⟨r₀, y⟩ → ∀ v ∈ closure half,
        ‖mob z₁ u - mob z₁ v‖ < δ → ‖mob I (a.f u) - mob I (a.f v)‖ ≤ ε := by
  have hE : (J.box .free).F.box.valid := (hJ.box).valid.1
  set E := (J.box .free).F.box with hEd
  have hr1 := D.range.1
  have hr2 := D.range.2
  have hEh : ∀ {A : Set ℂ}, A ⊆ EndBox.frame → E.F '' A ⊆ closure half := fun hA => by
    rintro _ ⟨z, hz, rfl⟩
    exact subset_closure (frame_half hE (hA hz))
  have fA : rc (-(1 / 2)) r₀ (5 / 4) ⊆ EndBox.frame := rc_frame (by norm_num) (by linarith) (by norm_num)
  have f1 : (⟨1, 0⟩ : ℂ) ∈ ro (-1) r₀ (8 / 5) :=
    ⟨⟨show (-1 : ℝ) < 1 by norm_num, show (1 : ℝ) < r₀ by linarith⟩, show |(0 : ℝ)| < 8 / 5 by norm_num⟩
  have fO : ro (-1) r₀ (8 / 5) ⊆ EndBox.frame := ro_frame (by norm_num) (by linarith) (by norm_num)
  obtain ⟨c₀, hc₀, H0⟩ := balls (A := {E.F ⟨1, 0⟩}) (O := E.F '' ro (-1) r₀ (8 / 5)) isCompact_singleton
    (im_open hE (ro_open _ _ _) (ro_ins (by norm_num) (by linarith) (by norm_num)))
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact frame_half hE (fO hz))
    (singleton_subset_iff.2 (mem_image_of_mem _ f1))
  obtain ⟨ε5, hε5, H5⟩ := sep (A := E.F '' rc (-(1 / 2)) r₀ (5 / 4)) (O := E.F '' ro (-1) (9 / 2) (8 / 5))
    ((rc_compact _ _ _).image_of_continuousOn (hE.1.mono fA)) (hEh fA)
    (im_open hE (ro_open _ _ _) (ro_ins (by norm_num) (by norm_num) (by norm_num)))
    (image_mono fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩)
  set ε' := min (ε / 2) (min (1 / 2) (c₀ / 4)) with hε'd
  have hε' : 0 < ε' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have m1 : ε' ≤ ε / 2 := min_le_left _ _
  have m2 : ε' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : ε' ≤ c₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ, hκ, hκ'⟩ := cb_unif' hE (show 0 < ε' / 2 by positivity)
  obtain ⟨ℓ2, hℓ2, L2⟩ := cb_unif hE hκ
  set ℓ := min (ε' / 2) (min ε5 (ℓ2 / 2)) with hℓd
  have hℓ : 0 < ℓ := lt_min (by positivity) (lt_min hε5 (by positivity))
  have k1 : ℓ ≤ ε' / 2 := min_le_left _ _
  have k2 : ℓ ≤ ε5 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : ℓ ≤ ℓ2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, HT⟩ := trail_modulus (c₀ := c₀) hℓ hε (by linarith : ℓ ≤ ε') (by linarith) m2 (by linarith) (by linarith)
  refine ⟨δ, hδ, fun U a b hUs hUi C z₁ hz1 e1 y hy u hu eu v hv huv => ?_⟩
  have hd := C.good
  have hinner : E.F '' ro (-1) r₀ (8 / 5) ⊆ a.region := C.region ▸ hUi
  have hblock : Disjoint (E.F '' rc r₀ (9 / 2) (8 / 5)) a.region := by
    rw [C.region]
    exact disjoint_left.2 fun p hp hpU => region_sub D (hUs hpU) (Or.inr (D.block hp))
  set ψ := psi a id z₁ with hψ
  have hψc := psi_cont (Φ := id) hd hz1 continuousOn_id (mapsTo_id _)
  have hψi := psi_inj (Φ := id) hd hz1 (mapsTo_id _) (injOn_id _)
  have hψd := psi_diff (Φ := id) (g := id) hd hz1 (fun _ _ => rfl) differentiableOn_id (mapsTo_id _)
  have hψm := psi_maps (Φ := id) hd hz1 (mapsTo_id _)
  have hψim : ψ '' ball 0 1 = mob I '' a.region := by
    rw [hψ, psi_image hz1, image_id]
    rfl
  rw [← hψ] at hψc hψi hψd hψm
  have hψp : ∀ p ∈ closure half, ψ (mob z₁ p) = mob I (a.f p) := fun p hp => by
    show mob I (a.f (Ez z₁ (mob z₁ p))) = _
    rw [Ez_mob hz1 hp]
  have hψ0 : ψ 0 = cb E ⟨1, 0⟩ := by
    have h1 : mob z₁ (pt z₁) = 0 := by rw [mob_pt, sub_self, zero_div]
    rw [← h1, hψp _ (mem_closure_pt.2 hz1.le), e1]
    rfl
  -- the straight way from the wall over the centre
  set zz : ℝ → ℂ := fun t => ⟨r₀ - 3 / 2 * t * (r₀ - 1), y * (1 - 3 / 2 * t)⟩ with hzz
  have hzc : Continuous zz := by
    have e : zz = fun t : ℝ => ((r₀ - 3 / 2 * t * (r₀ - 1) : ℝ) : ℂ) + ((y * (1 - 3 / 2 * t) : ℝ) : ℂ) * I := by
      funext t
      exact Complex.ext (by simp [hzz]) (by simp [hzz])
    rw [e]
    fun_prop
  have hab : ∀ t ∈ Icc (0:ℝ) 1, |y * (1 - 3 / 2 * t)| ≤ 5 / 4 := by
    intro t ht
    rw [abs_mul]
    have h2 : |1 - 3 / 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans hy
  have hzI : ∀ t ∈ Icc (0:ℝ) 1, zz t ∈ rc (-(1 / 2)) r₀ (5 / 4) := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, hab t ht⟩
    · show -(1 / 2) ≤ r₀ - 3 / 2 * t * (r₀ - 1)
      nlinarith [ht.2]
    · show r₀ - 3 / 2 * t * (r₀ - 1) ≤ r₀
      nlinarith [ht.1]
  have hzO : ∀ t ∈ Ioc (0:ℝ) 1, zz t ∈ ro (-1) r₀ (8 / 5) := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    refine ⟨⟨by linarith [(hzI t ht').1.1], ?_⟩, by linarith [(hzI t ht').2]⟩
    show r₀ - 3 / 2 * t * (r₀ - 1) < r₀
    nlinarith [ht.1]
  have hz0 : zz 0 = ⟨r₀, y⟩ := by simp [hzz]
  have hz23 : zz (2 / 3) = ⟨1, 0⟩ := Complex.ext (by simp [hzz]) (by simp [hzz])
  have hlin : ∀ t ∈ Ioc (0:ℝ) 1, cb E (zz t) ∈ ψ '' ball 0 1 := fun t ht =>
    hψim ▸ ⟨_, hinner ⟨_, hzO t ht, rfl⟩, rfl⟩
  have hlc : ContinuousOn (fun t => cb E (zz t)) (Icc 0 1) :=
    (cb_cont hE).comp hzc.continuousOn fun t ht => fA (hzI t ht)
  obtain ⟨x1, hx1, ex1⟩ := hlin 1 ⟨one_pos, le_rfl⟩
  have h0' : mob I (a.f u) = cb E (zz 0) := by
    rw [hz0, eu]
    rfl
  obtain ⟨κ', k1c, k2c, k3c, -, k5c⟩ := lift_trail hψd hψc hψi hlc (fun t ht => hlin t (Ioo_subset_Ioc_self ht))
    (x0 := mob z₁ u) (x1 := x1) (mob_norm_le hz1 hu) (mem_ball_zero_iff.1 hx1).le ((hψp u hu).trans h0') ex1
    (fun w hw e => by
      have hwc := Ez_mem hz1.le (mem_closedBall_zero_iff.1 hw)
      have e2 : mob I (a.f (Ez z₁ w)) = mob I (a.f u) := e.trans h0'.symm
      have e3 := dsc_inj (f_closure hd hwc) (f_closure hd hu) e2
      have e4 := C.wall_inj u hu _ hwc (by
        rw [eu]
        exact ⟨⟨r₀, y⟩, ⟨rfl, show |y| < 8 / 5 by linarith⟩, rfl⟩) e3
      rw [← e4, mob_Ez hz1])
    (fun w hw e => by
      have h6 : w ∈ ball (0:ℂ) 1 := by
        rw [mem_ball_zero_iff]
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun k => disc_boundary hψd hψc hψi k ?_
        rw [e]
        exact hlin 1 ⟨one_pos, le_rfl⟩
      exact hψi h6 hx1 (e.trans ex1.symm))
  have h7 := HT ψ hψd hψc hψi hψm (by
      rw [hψ0, hψim]
      exact (H0 _ (mem_singleton _)).trans (image_mono hinner)) _ κ' hlc k1c k2c k5c
    ⟨2 / 3, ⟨by norm_num, by norm_num⟩, by rw [hψ0]; simp only [hz23]⟩
    (fun t ht => by
      have ht' := Ioo_subset_Ioc_self ht
      rw [hψim]
      exact wall_joined hE hd hr1 hr2 hinner hblock k1 k3 hε' hκ' L2 (fun p hp hpq =>
        H5 _ ⟨_, hzI t (Ioo_subset_Icc_self ht), rfl⟩ p hp (hpq.trans k2)) (hψim ▸ hlin t ht'))
    0 ⟨le_rfl, zero_le_one⟩ (mob z₁ v) (mem_closedBall_zero_iff.2 (mob_norm_le hz1 hv)) (by rwa [k3c])
  rw [hψp v hv, ← h0'] at h7
  exact h7

end

end IGBlueprint.Lib.N11_4Wlk
