import IGBlueprint.Lib.N11_4RdgRoom

/-!
# Node 11.4, the redrawn chord: the uniform modulus of the alternative charts at the wall

`wall_modulus`: read in the disc coordinate `mob z₁` centred at the point `z₁` over `F (1, 0)`, all alternative charts
have one common modulus of continuity at the points over the wall `re = r₀`, `|im| ≤ 5/4`.
`mob_mod_of`: the disc coordinate against the round metric, uniformly for centres in a compact set.
`marks_calc`: when four points of the line are far apart in the disc, the centre and the marks are under control.
Used for `MarkStepU`; the first step for `GateStepU`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4FrW
open IGBlueprint.Lib.N14_1FinTrcInn (ins)

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U₀ S : Set Sph}

/-- The point over `F (1, 0)`. -/
theorem exists_base {U : Set Sph} {a : ChordData} {b : Side → ℝ} (D : FreeDomain J r₀ K₁ U₀ S)
    (hUi : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U)
    (C : BoxChart J r r₀ U a b) : ∃ z₁ : ℂ, 0 < z₁.im ∧ a.f (pt z₁) = (J.box .free).F.box.F ⟨1, 0⟩ := by
  have h : (J.box .free).F.box.F ⟨1, 0⟩ ∈ a.region := C.region ▸ hUi ⟨⟨1, 0⟩,
    ⟨⟨show (-1 : ℝ) < 1 by norm_num, show (1 : ℝ) < r₀ by linarith [D.range.1]⟩, show |(0 : ℝ)| < 8 / 5 by norm_num⟩, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h
  exact ⟨z, hz, e⟩

/-- Near the box the complement of the domain is the block. -/
theorem wall_joined {E : EndBox} (hE : E.valid) {a : ChordData} (hd : a.good) {r₀ : ℝ} (hr1 : 5 / 2 < r₀) (_hr2 : r₀ < 4)
    (hinner : E.F '' ro (-1) r₀ (8 / 5) ⊆ a.region) (hblock : Disjoint (E.F '' rc r₀ (9 / 2) (8 / 5)) a.region)
    {ε' κ ℓ2 ℓ : ℝ} (hℓ : ℓ ≤ ε' / 2) (hℓ2 : ℓ ≤ ℓ2 / 2) (hε' : 0 < ε')
    (hκ : ∀ z ∈ EndBox.frame, ∀ w ∈ EndBox.frame, ‖z - w‖ < κ → ‖cb E z - cb E w‖ < ε' / 2)
    (L2 : ∀ z ∈ EndBox.frame, ∀ w ∈ EndBox.frame, ‖cb E z - cb E w‖ ≤ ℓ2 → ‖z - w‖ < κ) {q : ℂ}
    (H : ∀ p ∈ closure half, ‖mob I p - q‖ ≤ ℓ → p ∈ E.F '' ro (-1) (9 / 2) (8 / 5))
    (hq : q ∈ mob I '' a.region) : Joined (mob I '' a.region) q ℓ ε' := by
  have fY : rc r₀ (9 / 2) (8 / 5) ⊆ EndBox.frame := rc_frame (by linarith) (by norm_num) (by norm_num)
  have ho : IsOpen (mob I '' a.region) := mob_open hd.2.1.1.2.1.1 hd.2.2
  refine joined_of (G := cb E '' rc r₀ (9 / 2) (8 / 5)) ho hq (by linarith) ?_ ?_
  · intro x hx hxn hxq
    have h1 : ‖x‖ ≤ 1 := by
      have : mob I '' a.region ⊆ closedBall 0 1 := by
        rintro _ ⟨p, hp, rfl⟩
        exact mem_closedBall_zero_iff.2 (dsc_lt (hd.2.2 hp)).le
      exact mem_closedBall_zero_iff.1 (closure_minimal this isClosed_closedBall hx)
    have e := mob_Ez I_im_pos x
    obtain ⟨z, hz, hz'⟩ := H (Ez I x) (Ez_mem I_im_pos.le h1) (by rwa [e])
    refine ⟨z, ⟨⟨not_lt.1 fun hlt => hxn ?_, hz.1.2.le⟩, hz.2.le⟩, by show mob I (E.F z) = x; rw [hz', e]⟩
    rw [← e, ← hz']
    exact mem_image_of_mem _ (hinner ⟨z, ⟨⟨hz.1.1, hlt⟩, hz.2⟩, rfl⟩)
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hx hx'
    have h4 : ‖cb E w - cb E w'‖ ≤ ℓ2 := by
      have := norm_sub_le_norm_sub_add_norm_sub (cb E w) q (cb E w')
      rw [norm_sub_rev q] at this
      linarith
    have h5 := L2 w (fY hw) w' (fY hw') h4
    have hsY : segment ℝ w w' ⊆ rc r₀ (9 / 2) (8 / 5) := (rc_convex _ _ _).segment_subset hw hw'
    refine ⟨cb E '' segment ℝ w w', ?_, (convex_segment _ _).isPreconnected.image _ ((cb_cont hE).mono
      (hsY.trans fY)), ?_, ⟨w, left_mem_segment _ _ _, rfl⟩, ⟨w', right_mem_segment _ _ _, rfl⟩, ?_⟩
    · refine IsCompact.image_of_continuousOn ?_ ((cb_cont hE).mono (hsY.trans fY))
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    · have e : cb E '' segment ℝ w w' = mob I '' (E.F '' segment ℝ w w') := by rw [image_image]; rfl
      rw [e]
      refine mob_disj (by
        rintro _ ⟨z, hz, rfl⟩
        exact subset_closure (frame_half hE (fY (hsY hz)))) (hd.2.2.trans subset_closure) ?_
      exact hblock.mono_left (image_mono hsY)
    · rintro _ ⟨z, hz, rfl⟩
      have h6 : ‖z - w‖ < κ := by
        refine lt_of_le_of_lt ?_ h5
        rw [norm_sub_rev w w']
        have := norm_sub_le_of_mem_segment hz
        simpa using this
      have h7 := hκ z (fY (hsY hz)) w (fY hw) h6
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (cb E z) (cb E w) q
      linarith

/-- **The common modulus at the wall.** -/
theorem wall_modulus (hJ : J.OK) (D : FreeDomain J r₀ K₁ U₀ S) (r : Side → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
      (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U → BoxChart J r r₀ U a b →
      ∀ z₁ : ℂ, 0 < z₁.im → a.f (pt z₁) = (J.box .free).F.box.F ⟨1, 0⟩ →
      ∀ y : ℝ, |y| ≤ 5 / 4 → ∀ u ∈ closure half, a.f u = (J.box .free).F.box.F ⟨r₀, y⟩ → ∀ v ∈ closure half,
        ‖mob z₁ u - mob z₁ v‖ < δ → ‖mob I (a.f u) - mob I (a.f v)‖ ≤ ε := by
  have hE : (J.box .free).F.box.valid := (hJ.models.midBox J.i).valid.1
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

/-! ### Elementary bounds -/

/-- The disc coordinate against the round metric, for centres in a compact set. -/
theorem mob_mod_of {z : ℂ} {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 1 ≤ R) (hcz : c ≤ z.im) (hzR : ‖z‖ ≤ R) {p q : Sph}
    (hp : p ∈ closure half) (hq : q ∈ closure half) :
    ‖mob z p - mob z q‖ ≤ 9 * R ^ 3 / c ^ 2 * sdist p q := by
  have hz : 0 < z.im := hc.trans_le hcz
  have hR0 : 0 < R := by linarith
  have hκ : 0 < c / (3 * R) := by positivity
  have hzz : ‖z - conj z‖ ≤ 2 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  have key : ∀ w : ℂ, 0 ≤ w.im → c / (3 * R) * √(1 + ‖w‖ ^ 2) ≤ ‖w - conj z‖ := by
    intro w hw
    rcases le_or_gt ‖w‖ (2 * R) with h | h
    · have h1 : c ≤ ‖w - conj z‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        rw [Complex.sub_im, Complex.conj_im]
        linarith
      have h2 : √(1 + ‖w‖ ^ 2) ≤ 3 * R := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [norm_nonneg w]
      refine (mul_le_mul_of_nonneg_left h2 hκ.le).trans (le_trans (le_of_eq ?_) h1)
      field_simp
    · have h1 := norm_sub_norm_le w (conj z)
      rw [Complex.norm_conj] at h1
      have h2 : √(1 + ‖w‖ ^ 2) ≤ 3 / 2 * ‖w‖ := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have h4 : c / (3 * R) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h3 := mul_le_mul h4 h2 (Real.sqrt_nonneg _) (by norm_num)
      linarith
  have hC : (c / (3 * R))⁻¹ * (c / (3 * R))⁻¹ * R = 9 * R ^ 3 / c ^ 2 := by
    field_simp
    ring
  have hk1 : 1 ≤ (c / (3 * R))⁻¹ := by
    rw [inv_div, le_div_iff₀ hc]
    linarith
  have pp : ∀ w : ℂ, 0 ≤ w.im → ‖mob z pole - mob z (pt w)‖ ≤ 9 * R ^ 3 / c ^ 2 * sdist pole (pt w) := by
    intro w hw
    have h1 := sub_conj_ne hz hw
    have e : mob z pole - mob z (pt w) = (z - conj z) / (w - conj z) := by
      rw [mob_pole, mob_pt]
      field_simp
      ring
    have hs : sdist pole (pt w) = 2 * Real.arcsin (1 / √(1 + ‖w‖ ^ 2)) := rfl
    have hg : 0 < √(1 + ‖w‖ ^ 2) := by positivity
    have h2 : 1 / √(1 + ‖w‖ ^ 2) ≤ 1 := by
      rw [div_le_one hg]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])
    have h3 := le_arcsin_self (by positivity) h2
    have h4 : ‖mob z pole - mob z (pt w)‖ ≤ (c / (3 * R))⁻¹ * (2 * R) * (1 / √(1 + ‖w‖ ^ 2)) := by
      rw [e, norm_div]
      refine (div_le_div₀ (by positivity) hzz (by positivity) (key w hw)).trans (le_of_eq ?_)
      field_simp
    refine h4.trans ?_
    rw [← hC, hs]
    have h5 : 0 ≤ (c / (3 * R))⁻¹ * (2 * R) * (1 / √(1 + ‖w‖ ^ 2)) := by positivity
    calc _ ≤ (c / (3 * R))⁻¹ * ((c / (3 * R))⁻¹ * (2 * R) * (1 / √(1 + ‖w‖ ^ 2))) := le_mul_of_one_le_left h5 hk1
      _ ≤ (c / (3 * R))⁻¹ * ((c / (3 * R))⁻¹ * (2 * R) * Real.arcsin (1 / √(1 + ‖w‖ ^ 2))) := by gcongr
      _ = _ := by ring
  rcases closure_half_cases hp with rfl | ⟨x, hx, rfl⟩
  · rcases closure_half_cases hq with rfl | ⟨w, hw, rfl⟩
    · rw [sub_self, norm_zero, CurveBorel.sdist_self, mul_zero]
    · exact pp w hw
  rcases closure_half_cases hq with rfl | ⟨w, hw, rfl⟩
  · rw [norm_sub_rev, show sdist (pt x) pole = sdist pole (pt x) from rfl]
    exact pp x hx
  have h1 := sub_conj_ne hz hx
  have h2 := sub_conj_ne hz hw
  have e : mob z (pt x) - mob z (pt w) = (x - w) * (z - conj z) / ((x - conj z) * (w - conj z)) := by
    rw [mob_pt, mob_pt, div_sub_div _ _ h1 h2]
    congr 1
    ring
  have hs : sdist (pt x) (pt w) = 2 * Real.arcsin (‖x - w‖ / (√(1 + ‖x‖ ^ 2) * √(1 + ‖w‖ ^ 2))) := rfl
  have h4 := le_arcsin_self (by positivity) (chord_le_one x w)
  have h5 : ‖mob z (pt x) - mob z (pt w)‖ ≤
      (c / (3 * R))⁻¹ * (c / (3 * R))⁻¹ * (2 * R) * (‖x - w‖ / (√(1 + ‖x‖ ^ 2) * √(1 + ‖w‖ ^ 2))) := by
    rw [e, norm_div, norm_mul, norm_mul]
    have h6 := mul_le_mul (key x hx) (key w hw) (by positivity) (norm_nonneg _)
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hzz (norm_nonneg _))
      (by positivity) h6).trans (le_of_eq ?_)
    field_simp
  rw [← hC, hs]
  refine h5.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_))
  ring

theorem mob_real {z : ℂ} (hz : 0 < z.im) (x : ℝ) : ‖mob z (realPt x) - 1‖ = 2 * z.im / ‖(x : ℂ) - z‖ := by
  have h1 : (x : ℂ) - conj z ≠ 0 := sub_conj_ne hz (by simp)
  have e : mob z (realPt x) - 1 = (conj z - z) / ((x : ℂ) - conj z) := by
    show ((x : ℂ) - z) / ((x : ℂ) - conj z) - 1 = _
    field_simp
    ring
  have h2 : ‖(x : ℂ) - conj z‖ = ‖(x : ℂ) - z‖ := by
    rw [← Complex.norm_conj ((x : ℂ) - z), map_sub, Complex.conj_ofReal]
  have h3 : ‖conj z - z‖ = 2 * z.im := by
    rw [norm_sub_rev, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [e, norm_div, h2, h3]

theorem mob_real2 {z : ℂ} (hz : 0 < z.im) (x y : ℝ) :
    ‖mob z (realPt x) - mob z (realPt y)‖ = 2 * z.im * |x - y| / (‖(x : ℂ) - z‖ * ‖(y : ℂ) - z‖) := by
  have h1 : (x : ℂ) - conj z ≠ 0 := sub_conj_ne hz (by simp)
  have h1' : (y : ℂ) - conj z ≠ 0 := sub_conj_ne hz (by simp)
  have e : mob z (realPt x) - mob z (realPt y) =
      (((x - y : ℝ)) : ℂ) * (z - conj z) / (((x : ℂ) - conj z) * ((y : ℂ) - conj z)) := by
    show ((x : ℂ) - z) / ((x : ℂ) - conj z) - ((y : ℂ) - z) / ((y : ℂ) - conj z) = _
    rw [div_sub_div _ _ h1 h1']
    congr 1
    push_cast
    ring
  have h2 : ∀ x : ℝ, ‖(x : ℂ) - conj z‖ = ‖(x : ℂ) - z‖ := fun x => by
    rw [← Complex.norm_conj ((x : ℂ) - z), map_sub, Complex.conj_ofReal]
  have h3 : ‖z - conj z‖ = 2 * z.im := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [e, norm_div, norm_mul, norm_mul, h2, h2, h3, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- Four points `0`, `1`, `-β` and the pole which are far apart in the disc. -/
theorem marks_calc {z : ℂ} (hz : 0 < z.im) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (p0 : δ ≤ ‖mob z (realPt 0) - 1‖) (p1 : δ ≤ ‖mob z (realPt 1) - 1‖) (pb : δ ≤ ‖mob z (realPt (-β)) - 1‖)
    (h1 : δ ≤ ‖mob z (realPt 1) - mob z (realPt 0)‖) (hb : δ ≤ ‖mob z (realPt (-β)) - mob z (realPt 0)‖) :
    δ / 4 ≤ z.im ∧ ‖z‖ ≤ 4 / δ ^ 2 ∧ δ ^ 2 / 8 ≤ β ∧ β ≤ 8 / δ ^ 2 := by
  have hN : ∀ x : ℝ, z.im ≤ ‖(x : ℂ) - z‖ := fun x => by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
    exact le_abs_self _
  have hN0 : ∀ x : ℝ, 0 < ‖(x : ℂ) - z‖ := fun x => hz.trans_le (hN x)
  have hU : ∀ x : ℝ, δ ≤ ‖mob z (realPt x) - 1‖ → δ * ‖(x : ℂ) - z‖ ≤ 2 * z.im := fun x h => by
    rwa [mob_real hz, le_div_iff₀ (hN0 x)] at h
  have q0 := hU 0 p0
  have q1 := hU 1 p1
  have qb := hU (-β) pb
  rw [mob_real2 hz, le_div_iff₀ (mul_pos (hN0 _) (hN0 _))] at h1 hb
  rw [sub_zero, abs_one, mul_one] at h1
  rw [sub_zero, abs_neg, abs_of_pos hβ] at hb
  set A := ‖((0 : ℝ) : ℂ) - z‖ with hA
  set B := ‖((1 : ℝ) : ℂ) - z‖ with hB
  set C := ‖((-β : ℝ) : ℂ) - z‖ with hC
  have a0 : z.im ≤ A := hN 0
  have b0 : z.im ≤ B := hN 1
  have c0 : z.im ≤ C := hN (-β)
  have hzA : ‖z‖ = A := by rw [hA, ofReal_zero, zero_sub, norm_neg]
  have t1 : 1 ≤ A + B := by
    have h := norm_sub_le (((1 : ℝ) : ℂ) - z) (((0 : ℝ) : ℂ) - z)
    rw [sub_sub_sub_cancel_right] at h
    simp only [ofReal_one, ofReal_zero, sub_zero, norm_one] at h
    have hA' : A = ‖(0 : ℂ) - z‖ := by rw [hA, ofReal_zero]
    have hB' : B = ‖(1 : ℂ) - z‖ := by rw [hB, ofReal_one]
    rw [hA', hB']
    linarith
  have t2 : β ≤ A + C := by
    have h := norm_sub_le (((-β : ℝ) : ℂ) - z) (((0 : ℝ) : ℂ) - z)
    rw [sub_sub_sub_cancel_right, ← ofReal_sub, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos hβ] at h
    linarith
  set i := z.im with hi
  have i1 : δ * i ≤ 2 := by
    have h3 : δ * (i * i) ≤ δ * (B * A) := by gcongr
    have h4 : δ * i * i ≤ 2 * i := by linarith
    exact le_of_mul_le_mul_right h4 hz
  have i2 : δ * i ≤ 2 * β := by
    have h3 : δ * (i * i) ≤ δ * (C * A) := by gcongr
    have h4 : δ * i * i ≤ 2 * β * i := by linarith
    exact le_of_mul_le_mul_right h4 hz
  have i3 : δ ≤ 4 * i := by nlinarith
  have i4 : δ ^ 2 * A ≤ 4 := by nlinarith
  have i5 : δ ^ 2 * C ≤ 4 := by nlinarith
  have hδ2 : 0 < δ ^ 2 := by positivity
  refine ⟨by linarith, ?_, by nlinarith, ?_⟩
  · rw [hzA, le_div_iff₀ hδ2]
    linarith
  · rw [le_div_iff₀ hδ2]
    nlinarith

end IGBlueprint.Lib.N11_4Rdg
