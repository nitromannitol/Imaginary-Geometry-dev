import IGBlueprint.Lib.N10_9FinSet
import IGBlueprint.Lib.N9_4FinBtw
import IGBlueprint.Lib.N13_3FinGeo

/-!
# Node 10.9, step S6: level arcs

`arc s ℓ θ`: the point of the level `ℓ` at the angle `θ` from the wall `s`. `hit_level`: a path from high to low
meets the level. `absorb`: a connected set off the boundary values lies in the range. `uniq`: a boundary point with a
half-disk in the range has one preimage. `mk_cut`: a level arc in the range is the image of a crosscut.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N10_9Fin
open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Wc tr mem_closed pt_inj)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero sign_sq)
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The point of the level `ℓ` at the angle `θ` from the wall `s`, in the plane. -/
def arcz (s : Side) (ℓ θ : ℝ) : ℂ := ⟨s.sign * (Real.exp ℓ * Real.cos θ), Real.exp ℓ * Real.sin θ⟩

/-- The point of the level `ℓ` at the angle `θ` from the wall `s`. -/
def arc (s : Side) (ℓ θ : ℝ) : Sph := pt (arcz s ℓ θ)

theorem continuous_arc (s : Side) (ℓ : ℝ) : Continuous (arc s ℓ) := by
  refine OnePoint.continuous_coe.comp ?_
  have e : arcz s ℓ = fun θ => ((s.sign * (Real.exp ℓ * Real.cos θ) : ℝ) : ℂ) +
      ((Real.exp ℓ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    funext θ; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  fun_prop

theorem norm_arcz (s : Side) (ℓ θ : ℝ) : ‖arcz s ℓ θ‖ = Real.exp ℓ := by
  rw [← abs_of_pos (Real.exp_pos ℓ), ← abs_of_nonneg (norm_nonneg (arcz s ℓ θ))]
  refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h1 := sign_sq s
  have h2 := Real.sin_sq_add_cos_sq θ
  show s.sign * (Real.exp ℓ * Real.cos θ) * (s.sign * (Real.exp ℓ * Real.cos θ)) +
    Real.exp ℓ * Real.sin θ * (Real.exp ℓ * Real.sin θ) = _
  linear_combination (Real.exp ℓ * Real.cos θ) ^ 2 * h1 + Real.exp ℓ ^ 2 * h2

theorem mem_level {ℓ : ℝ} {z : ℂ} (h : ‖z‖ = Real.exp ℓ) : pt z ∈ atLevel ℓ := by
  have h1 : level (pt z) = ℓ := by show Real.log ‖z‖ = ℓ; rw [h, Real.log_exp]
  have h0 : z ≠ 0 := fun e => by rw [e, norm_zero] at h; exact (Real.exp_pos ℓ).ne h
  constructor
  · rintro (h2 | h2)
    · exact OnePoint.coe_ne_infty _ h2
    · exact lt_irrefl _ (h1 ▸ h2.2)
  · rintro (h2 | h2)
    · exact h0 (pt_inj h2)
    · have := h2.2; rw [h1] at this; exact lt_irrefl _ this

theorem level_pt {ℓ : ℝ} {p : Sph} (h : p ∈ atLevel ℓ) : ∃ z : ℂ, p = pt z ∧ ‖z‖ = Real.exp ℓ := by
  have hp : p ≠ pole := fun e => h.1 (Or.inl e)
  have h0 : p ≠ pt 0 := fun e => h.2 (Or.inl e)
  obtain ⟨z, rfl⟩ : ∃ z, pt z = p := ⟨_, N17_2Chart.pt_value hp⟩
  have hz : z ≠ 0 := fun e => h0 (by rw [e])
  have h1 : level (pt z) = ℓ := le_antisymm (not_lt.1 fun h2 => h.1 (Or.inr ⟨h0, h2⟩))
    (not_lt.1 fun h2 => h.2 (Or.inr ⟨hp, h2⟩))
  refine ⟨z, rfl, ?_⟩
  rw [← h1]; exact (Real.exp_log (norm_pos_iff.2 hz)).symm

theorem arc_level (s : Side) (ℓ θ : ℝ) : arc s ℓ θ ∈ atLevel ℓ := mem_level (norm_arcz s ℓ θ)

theorem arc_half (s : Side) (ℓ : ℝ) {θ : ℝ} (h : θ ∈ Ioo 0 π) : arc s ℓ θ ∈ half :=
  ⟨_, mul_pos (Real.exp_pos ℓ) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2), rfl⟩

theorem arc_closed (s : Side) (ℓ : ℝ) {θ : ℝ} (h : θ ∈ Icc 0 π) : arc s ℓ θ ∈ closure half :=
  mem_closed.2 (mul_nonneg (Real.exp_pos ℓ).le (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2))

theorem arc_zero (s : Side) (ℓ : ℝ) : arc s ℓ 0 = realPt (s.sign * Real.exp ℓ) :=
  congrArg pt (Complex.ext (by
    show s.sign * (Real.exp ℓ * Real.cos 0) = s.sign * Real.exp ℓ
    rw [Real.cos_zero, mul_one]) (by
    show Real.exp ℓ * Real.sin 0 = 0
    rw [Real.sin_zero, mul_zero]))

theorem arc_ray (s : Side) (ℓ : ℝ) : arc s ℓ 0 ∈ s.physicalRay := by
  rw [arc_zero]
  refine ⟨_, ?_, rfl⟩
  show 0 < s.sign * (s.sign * Real.exp ℓ)
  rw [← mul_assoc, sign_sq, one_mul]; exact Real.exp_pos ℓ

theorem arc_inj (s : Side) (ℓ : ℝ) : InjOn (arc s ℓ) (Icc 0 π) := by
  intro x hx y hy e
  have h1 : s.sign * (Real.exp ℓ * Real.cos x) = s.sign * (Real.exp ℓ * Real.cos y) :=
    congrArg Complex.re (pt_inj e)
  have hs : s.sign ≠ 0 := fun h => by have := sign_sq s; rw [h] at this; simp at this
  exact Real.injOn_cos hx hy (mul_left_cancel₀ (Real.exp_pos ℓ).ne' (mul_left_cancel₀ hs h1))

theorem arc_surj (s : Side) {ℓ : ℝ} {p : Sph} (hp : p ∈ closure half) (h : p ∈ atLevel ℓ) :
    ∃ θ ∈ Icc (0 : ℝ) π, arc s ℓ θ = p := by
  obtain ⟨z, rfl, hz⟩ := level_pt h
  have hi := mem_closed.1 hp
  have he := Real.exp_pos ℓ
  have hs := sign_sq s
  have h1 : z.re * z.re + z.im * z.im = Real.exp ℓ ^ 2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]
  set x := s.sign * z.re / Real.exp ℓ with hx
  have hx' : Real.exp ℓ * x = s.sign * z.re := by rw [hx]; field_simp
  have hx2 : Real.exp ℓ ^ 2 * x ^ 2 = z.re ^ 2 := by
    rw [← mul_pow, hx', mul_pow, sq s.sign, hs, one_mul]
  have hx1 : x ^ 2 ≤ 1 := by
    have h2 : Real.exp ℓ ^ 2 * x ^ 2 ≤ Real.exp ℓ ^ 2 * 1 := by rw [hx2]; nlinarith [mul_self_nonneg z.im]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h3 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith) : |x| ≤ 1)
  refine ⟨Real.arccos x, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, congrArg pt (Complex.ext ?_ ?_)⟩
  · show s.sign * (Real.exp ℓ * Real.cos (Real.arccos x)) = z.re
    rw [Real.cos_arccos h3.1 h3.2, hx', ← mul_assoc, hs, one_mul]
  · show Real.exp ℓ * Real.sin (Real.arccos x) = z.im
    rw [Real.sin_arccos, ← Real.sqrt_sq he.le, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hi]
    congr 1
    nlinarith

/-- **A path between high and low meets the level.** -/
theorem hit_level {u : ℝ → Sph} {a b ℓ : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (h : (high ℓ (u a) ∧ low ℓ (u b)) ∨ (low ℓ (u a) ∧ high ℓ (u b))) : ∃ t ∈ Ioo a b, u t ∈ atLevel ℓ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have key : ∃ t ∈ Icc a b, u t ∈ atLevel ℓ := by
    by_contra hn
    have hc : IsPreconnected (u '' Icc a b) := isPreconnected_Icc.image _ hu
    obtain ⟨p, -, h1, h2⟩ := hc _ _ (N14_1.isOpen_high ℓ) (N14_1.isOpen_low ℓ) (by
      rintro _ ⟨t, ht, rfl⟩
      by_contra h3
      exact hn ⟨t, ht, fun h4 => h3 (Or.inl h4), fun h4 => h3 (Or.inr h4)⟩)
      (h.elim (fun h => ⟨_, ⟨a, ha, rfl⟩, h.1⟩) fun h => ⟨_, ⟨b, hb, rfl⟩, h.2⟩)
      (h.elim (fun h => ⟨_, ⟨b, hb, rfl⟩, h.2⟩) fun h => ⟨_, ⟨a, ha, rfl⟩, h.1⟩)
    exact N10_8Fin.high_not_low h1 h2
  obtain ⟨t, ht, h1⟩ := key
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, h1⟩
  · rintro rfl; exact h.elim (fun h => h1.1 h.1) fun h => h1.2 h.1
  · rintro rfl; exact h.elim (fun h => h1.2 h.2) fun h => h1.1 h.2

variable {Φ : SphereMap}

theorem clos_image (hΦ : Zp Φ) : closure (Φ '' half) ⊆ Φ '' closure half :=
  closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn hΦ.cont).isClosed

/-- **A connected set that contains no boundary value lies in the range.** -/
theorem absorb (hΦ : Zp Φ) {T : Set Sph} (hT : IsPreconnected T)
    (hd : ∀ q ∈ closure half \ half, Φ q ∉ T) (hm : (T ∩ Φ '' half).Nonempty) : T ⊆ Φ '' half := by
  refine hT.subset_left_of_subset_union hΦ.isOpen_image isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun p hp => ?_) hm
  by_cases h : p ∈ closure (Φ '' half)
  · obtain ⟨q, hq, rfl⟩ := clos_image hΦ h
    by_cases h1 : q ∈ half
    · exact Or.inl ⟨q, h1, rfl⟩
    · exact absurd hp (hd q ⟨hq, h1⟩)
  · exact Or.inr h

/-- **A point with a half-disk in the range has one preimage.** -/
theorem uniq (hΦ : Zp Φ) {v : ℂ} {r : ℝ} (hr : 0 < r) (h : pt '' (ball v r ∩ H) ⊆ Φ '' half) {x y : Sph}
    (hx : x ∈ closure half) (hy : y ∈ closure half) (hxv : Φ x = pt v) (hyv : Φ y = pt v) : x = y := by
  set ρ : ℕ → ℝ := fun n => r / (n + 1) with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => by positivity
  have hρr : ∀ n, ρ n ≤ r := fun n => div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hρm : ∀ m n : ℕ, m ≤ n → ρ n ≤ ρ m := fun m n hmn => by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    simp only [hρ]; gcongr
  set B : ℕ → Set Sph := fun n => pt '' (ball v (ρ n) ∩ H) with hB
  have hBs : ∀ n, B n ⊆ Φ '' half := fun n =>
    (image_mono (inter_subset_inter_left _ (ball_subset_ball (hρr n)))).trans h
  set K : ℕ → Set Sph := fun n => closure (InverseOn Φ half '' B n) with hK
  have mem : ∀ p ∈ closure half, Φ p = pt v → ∀ n, p ∈ K n := by
    intro p hp hpv n
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    have h1 : pt '' ball v (ρ n) ∈ 𝓝 (Φ p) := by
      rw [hpv]; exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨v, mem_ball_self (hρ0 n), rfl⟩
    have h2 := inter_mem (mem_nhdsWithin_of_mem_nhds hU) (hΦ.cont p hp h1)
    obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
    obtain ⟨q, hqO, hq⟩ := mem_closure_iff_nhds.1 hp O hO
    obtain ⟨hqU, z, hz, e⟩ := hOs ⟨hqO, subset_closure hq⟩
    obtain ⟨w, hw, e'⟩ := hΦ.up hq
    have hzw : z = w := pt_inj (e.trans e'.symm)
    refine ⟨q, hqU, Φ q, ⟨z, ⟨hz, hzw ▸ hw⟩, e⟩, ?_⟩
    have h3 := N14_1.inverseOn_spec (f := Φ) (K := half) ⟨q, hq, rfl⟩
    exact hΦ.injh h3.1 hq h3.2
  have hc : IsConnected (⋂ n, K n) := by
    refine N4_1BVCluster.connected_nested_inter (fun n => isClosed_closure)
      (fun m n hmn => closure_mono (image_mono (image_mono (inter_subset_inter_left _
        (ball_subset_ball (hρm m n hmn)))))) fun n => ?_
    refine ⟨⟨x, mem x hx hxv n⟩, IsPreconnected.closure (IsPreconnected.image ?_ _
      (hΦ.continuousOn_inv.mono (hBs n)))⟩
    exact ((convex_ball v _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  refine hΦ.fib (pt v) (⋂ n, K n) (fun p hp => ?_) hc.isPreconnected
    (mem_iInter.2 (mem x hx hxv)) (mem_iInter.2 (mem y hy hyv))
  have hKh : ∀ n, K n ⊆ closure half := fun n => closure_mono (by
    rintro _ ⟨q, hq, rfl⟩; exact (N14_1.inverseOn_spec (hBs n hq)).1)
  have hpc := hKh 0 (mem_iInter.1 hp 0)
  refine ⟨hpc, ?_⟩
  -- the value at a common limit point
  by_contra hne
  have hne' : Φ p ≠ pt v := hne
  obtain ⟨U, V, hU, hV, hpU, hvV, hUV⟩ := t2_separation hne'
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV.preimage OnePoint.continuous_coe) v hvV
  obtain ⟨n, hn⟩ := exists_nat_gt (r / ε)
  have hnε : ρ n ≤ ε := by
    rw [div_lt_iff₀ hε] at hn
    simp only [hρ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hΦ.cont p hpc (hU.mem_nhds hpU))
  obtain ⟨_, hqO, q, hq, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hp n) O hO
  have h3 := N14_1.inverseOn_spec (hBs n hq)
  have h4 : Φ (InverseOn Φ half q) ∈ U := hOs ⟨hqO, subset_closure h3.1⟩
  rw [h3.2] at h4
  obtain ⟨z, hz, rfl⟩ := hq
  exact disjoint_left.1 hUV h4 (hεV (ball_subset_ball hnε hz.1))

theorem wc_of {g : ℝ → Sph} (hc : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1))
    (hu : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ half) {s : Side} (h0 : g 0 ∈ s.physicalRay) (h1 : g 1 ∈ s.opp.physicalRay) :
    ∃ γ a, Wc γ a ∧ tr γ = g '' Icc 0 1 := by
  cases s
  · obtain ⟨x, hx, ex⟩ := h0
    obtain ⟨y, hy, ey⟩ := h1
    have hx' : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
    have hy' : 0 < y := by have : 0 < Side.right.sign * y := hy; simp only [Side.sign] at this; linarith
    refine ⟨g, fun s => s.select (-x) y, ⟨hc, hi, ?_, ?_, ?_, hu⟩, rfl⟩
    · rintro (_ | _)
      · show 0 < -x; linarith
      · exact hy'
    · rw [← ex]; show _ = realPt (- -x); rw [neg_neg]
    · exact ey.symm
  · obtain ⟨x, hx, ex⟩ := h0
    obtain ⟨y, hy, ey⟩ := h1
    have hx' : 0 < x := by have : 0 < Side.right.sign * x := hx; simp only [Side.sign] at this; linarith
    have hy' : y < 0 := by have : 0 < Side.left.sign * y := hy; simp only [Side.sign] at this; linarith
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => N10_8Fin.half_lt ht
    refine ⟨fun t => g (1 - t), fun s => s.select (-y) x, ⟨hc.comp (by fun_prop) hm, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha b hb e
      have := hi (hm a ha) (hm b hb) e
      linarith
    · rintro (_ | _)
      · show 0 < -y; linarith
      · exact hx'
    · show g (1 - 0) = realPt (- -y); rw [neg_neg, ey, sub_zero]
    · show g (1 - 1) = realPt x; rw [ex, sub_self]
    · exact fun t ht => hu _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · ext p
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm t ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm t ht, by show g (1 - (1 - t)) = _; rw [sub_sub_cancel]⟩

/-- **A level arc in the range is the image of a crosscut.** -/
theorem mk_cut (hΦ : Zp Φ) {s σ : Side} {ℓ a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ π)
    (hin : ∀ θ ∈ Ioo a b, arc s ℓ θ ∈ Φ '' half)
    (h1 : ∀ p ∈ closure half, Φ p = arc s ℓ a → p ∈ σ.physicalRay)
    (h2 : ∀ p ∈ closure half, Φ p = arc s ℓ b → p ∈ σ.opp.physicalRay) :
    ∃ γ c, Wc γ c ∧ ∀ p ∈ tr γ, Φ p ∈ atLevel ℓ := by
  obtain ⟨β, hβc, hβ, hβh⟩ := hΦ.lift hab (continuous_arc s ℓ).continuousOn hin
  have hba : 0 < b - a := sub_pos.2 hab
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hsub : Icc a b ⊆ Icc 0 π := Icc_subset_Icc ha hb
  obtain ⟨γ, c, hw, ht⟩ := wc_of (g := fun t => β (a + t * (b - a))) (s := σ)
    (hβc.comp (by fun_prop) hm) (fun x hx y hy e => by
      have e1 : arc s ℓ (a + x * (b - a)) = arc s ℓ (a + y * (b - a)) := by
        rw [← (hβ _ (hm x hx)).2, ← (hβ _ (hm y hy)).2]; exact congrArg Φ e
      have := arc_inj s ℓ (hsub (hm x hx)) (hsub (hm y hy)) e1
      exact mul_right_cancel₀ hba.ne' (add_left_cancel this))
    (fun t ht => hβh _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    (by
      show β (a + 0 * (b - a)) ∈ _
      rw [zero_mul, add_zero]
      exact h1 _ (hβ a ⟨le_rfl, hab.le⟩).1 (hβ a ⟨le_rfl, hab.le⟩).2)
    (by
      show β (a + 1 * (b - a)) ∈ _
      rw [one_mul, add_sub_cancel]
      exact h2 _ (hβ b ⟨hab.le, le_rfl⟩).1 (hβ b ⟨hab.le, le_rfl⟩).2)
  refine ⟨γ, c, hw, fun p hp => ?_⟩
  rw [ht] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  show Φ (β _) ∈ _
  rw [(hβ _ (hm t ht)).2]
  exact arc_level s ℓ _

end IGBlueprint.Lib.N10_9Fin
