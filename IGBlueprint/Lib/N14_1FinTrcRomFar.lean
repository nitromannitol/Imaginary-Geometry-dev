import IGBlueprint.Lib.N14_1FinTrcRomSid

/-!
# Node 14.1, room at a tip: the slab next to the ray

The slab of the levels between `h₃ - 1` and `h₃ + 1` and of the angles below `φ₁` from the ray is free of the slit and of `X` (`Slb`).

* `slab_in`: it is in the region. `far_wall`, `far_cut`: the paths of one level from a point of the slab to the ray and to `X`, read in the chart.
* **`far_unif`**: a point of the slab is, in the chart, not close to the real line, and the two ends are not much farther than it, uniformly.
* **`far_outer`**: the parts of the region above the level `h₂` are closer to the origin of the chart than the slab.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (Zp eA)
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [-instance] curveTopology

/-- A chart of the region behind a slit with a free slab. -/
structure Slb (Φ : SphereMap) (j σ : Side) (X S : Set Sph) (τ : Sph) (h₂ h₃ φ₁ : ℝ) : Prop where
  slt : Slt Φ j σ X S τ
  mem : τ ∈ S
  high : ∀ p ∈ S, ¬ low h₂ p
  free : ∀ h φ, |h - h₃| < 1 → 0 ≤ φ → φ < φ₁ → pt (hz σ h φ) ∉ X
  wide : 1 < h₂ - h₃
  ang : 0 < φ₁ ∧ φ₁ < π

variable {Φ : SphereMap} {j σ : Side} {X S : Set Sph} {τ : Sph} {h₂ h₃ φ₁ h φ φ₃ : ℝ}

namespace Slb
variable (H : Slb Φ j σ X S τ h₂ h₃ φ₁)
include H

theorem notS (h1 : |h - h₃| < 1) : pt (hz σ h φ) ∉ S := fun hs => H.high _ hs ((hz_low _).2 (by linarith [(abs_lt.1 h1).2, H.wide]))

theorem slab_in (h1 : |h - h₃| < 1) (h0 : 0 < φ) (h2 : φ < φ₁) : pt (hz σ h φ) ∈ Φ '' half := by
  have hπ := H.ang.2
  -- the slab in the plane of the coordinates
  set P : Set ℂ := {ζ | |ζ.re - h₃| < 1 ∧ 0 < ζ.im ∧ ζ.im < φ₁}
  have hP : IsPreconnected P := by
    refine Convex.isPreconnected (?_ : Convex ℝ P)
    have a1 : Convex ℝ {ζ : ℂ | |ζ.re - h₃| < 1} := by
      have : {ζ : ℂ | |ζ.re - h₃| < 1} = Complex.reLm ⁻¹' Ioo (h₃ - 1) (h₃ + 1) := by
        ext ζ; show |ζ.re - h₃| < 1 ↔ _; rw [abs_lt]; constructor
        · intro h; exact ⟨by show _ < ζ.re; linarith [h.1], by show ζ.re < _; linarith [h.2]⟩
        · intro h; exact ⟨by have : _ < ζ.re := h.1; linarith, by have : ζ.re < _ := h.2; linarith⟩
      rw [this]; exact (convex_Ioo _ _).linear_preimage _
    exact a1.inter ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt φ₁))
  set f : ℂ → Sph := fun ζ => pt (mir σ (Complex.exp ζ))
  have hf : Continuous f := OnePoint.continuous_coe.comp (mir_cont.comp Complex.continuous_exp)
  have hfe : ∀ ζ : ℂ, f ζ = pt (hz σ ζ.re ζ.im) := fun ζ => rfl
  refine H.slt.stay H.mem (hP.image f hf.continuousOn) ?_ ?_ ?_ ?_ ⟨⟨h, φ⟩, ⟨h1, h0, h2⟩, rfl⟩
  · rintro _ ⟨ζ, hζ, rfl⟩; exact hz_half hζ.2.1 (hζ.2.2.trans hπ)
  · refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩; exact H.notS hζ.1
  · refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩; exact H.free _ _ hζ.1 hζ.2.1.le hζ.2.2
  · obtain ⟨x, hx, ex⟩ := H.slt.land _ (hz_ray (h := h₃)) ⟨h₂, (hz_low _).2 (by linarith [H.wide]), H.high⟩
    have hU : pt '' Uw σ h₃ φ₁ ∈ 𝓝 (Φ (realPt x)) := by
      rw [ex]; exact (OnePoint.isOpenMap_coe _ (Uw_open _ _)).mem_nhds ⟨_, hz_Uw le_rfl H.ang.1 hπ (by simp), rfl⟩
    have h3 := (H.slt.zp.cont _ (real_closed x)).preimage_mem_nhdsWithin hU
    have h4 : (𝓝[half] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closed x)
    obtain ⟨p, hp, hp'⟩ := h4.nonempty_of_mem (inter_mem (nhdsWithin_mono _ subset_closure h3) self_mem_nhdsWithin)
    obtain ⟨z, hz, ez⟩ := hp
    have hi : 0 < z.im := N17_2Chart.mem_half.1 (show pt z ∈ half by rw [show pt z = Φ p from ez]; exact H.slt.zp.up hp')
    obtain ⟨h', φ', b1, -, b2, b3, rfl⟩ := Uw_spec hz hi.le
    exact ⟨Φ p, ⟨⟨h', φ'⟩, ⟨b1, b3 hi, b2⟩, ez⟩, p, hp', rfl⟩

theorem far_wall (h1 : |h - h₃| < 1) (h0 : 0 < φ) (h2 : φ < φ₁) : ∃ x ∈ j.ray, Φ (realPt x) = pt (hz σ h 0) ∧ ∃ K : Set Sph, IsPreconnected K ∧
    K ⊆ closure half ∧ realPt x ∈ K ∧ pt (zc Φ (hz σ h φ)) ∈ K ∧ ∀ p ∈ K, ∃ φ' ∈ Icc 0 φ, Φ p = pt (hz σ h φ') := by
  have hπ := H.ang.2
  have hV := H.slab_in h1 h0 h2
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, φ * (1 - t) ∈ Icc 0 φ := fun t ht => ⟨mul_nonneg h0.le (by linarith [ht.2]), by nlinarith [ht.1]⟩
  obtain ⟨p, hp, hn, K, k1, k2, k3, k4, k5⟩ := exit_set H.slt.zp (γ := fun t => pt (hz σ h (φ * (1 - t))))
    (OnePoint.continuous_coe.comp (hz_cont continuous_const (by fun_prop))).continuousOn (by simpa using hV) (by
      rintro ⟨q, hq, e⟩
      have := H.slt.zp.up hq
      simp only [sub_self, mul_zero] at e
      rw [e, hz_wall] at this; exact real_not _ this)
  have k6 : ∀ q ∈ K, ∃ φ' ∈ Icc 0 φ, Φ q = pt (hz σ h φ') := fun q hq => by
    obtain ⟨t, ht, e⟩ := k5 q hq; exact ⟨_, hr t ht, e.symm⟩
  obtain ⟨φ', hφ', e⟩ := k6 p k3
  obtain ⟨x, hx, rfl⟩ := H.slt.real_wall H.mem hp hn (by rw [e]; exact fun h => hz_ne (OnePoint.coe_injective h)) (by rw [e]; exact H.notS h1)
    (by rw [e]; exact H.free _ _ h1 hφ'.1 (hφ'.2.trans_lt h2))
  refine ⟨x, hx, ?_, K, k1, k2, k3, ?_, k6⟩
  · rcases H.slt.free x hx with h3 | h3
    · rw [e] at h3; exact absurd h3 (H.notS h1)
    · rw [e] at h3
      rcases hφ'.1.eq_or_lt with h4 | h4
      · rw [e, h4]
      · exact absurd h3 (hz_not_ray h4 (by linarith [hφ'.2]))
  · rw [show pt (zc Φ (hz σ h φ)) = _ from (zc_spec hV).1]; simpa using k4

theorem far_cut (h1 : |h - h₃| < 1) (h0 : 0 < φ) (h2 : φ < φ₁) : ∃ x ∈ j.opp.ray, Φ (realPt x) ∈ X ∧ ∃ K : Set Sph, IsPreconnected K ∧
    K ⊆ closure half ∧ realPt x ∈ K ∧ pt (zc Φ (hz σ h φ)) ∈ K ∧ ∀ p ∈ K, ∃ φ' ∈ Icc φ π, Φ p = pt (hz σ h φ') := by
  have hπ := H.ang.2
  have hV := H.slab_in h1 h0 h2
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, φ + t * (π - φ) ∈ Icc φ π := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  obtain ⟨p, hp, hn, K, k1, k2, k3, k4, k5⟩ := exit_set H.slt.zp (γ := fun t => pt (hz σ h (φ + t * (π - φ))))
    (OnePoint.continuous_coe.comp (hz_cont continuous_const (by fun_prop))).continuousOn (by simpa using hV) (by
      rintro ⟨q, hq, e⟩
      have := N17_2Chart.mem_half.1 (e ▸ H.slt.zp.up hq)
      rw [hz_im, one_mul, add_sub_cancel, Real.sin_pi, mul_zero] at this
      exact lt_irrefl _ this)
  have k6 : ∀ q ∈ K, ∃ φ' ∈ Icc φ π, Φ q = pt (hz σ h φ') := fun q hq => by
    obtain ⟨t, ht, e⟩ := k5 q hq; exact ⟨_, hr t ht, e.symm⟩
  obtain ⟨φ', hφ', e⟩ := k6 p k3
  obtain ⟨x, hx, rfl⟩ := H.slt.real_cut H.mem hp hn (by rw [e]; exact fun h => hz_ne (OnePoint.coe_injective h)) (by rw [e]; exact H.notS h1)
    (by rw [e]; exact hz_not_ray (h0.trans_le hφ'.1) hφ'.2)
  refine ⟨x, hx, ?_, K, k1, k2, k3, ?_, k6⟩
  · exact (H.slt.wall x hx).resolve_left (by rw [e]; exact H.notS h1)
  · rw [show pt (zc Φ (hz σ h φ)) = _ from (zc_spec hV).1]; simpa using k4

/-- **The outer part.** -/
theorem far_outer (hw : eA / (h₂ - h₃ - 1) ≤ 1 / 100) {I : Set Sph} (hI : IsPreconnected I) (hIc : I ⊆ closure half) (hI0 : pt 0 ∈ I)
    (hIu : ∀ p ∈ I, ¬ low h₂ (Φ p)) (h1 : |h - h₃| < 1) (h0 : 0 < φ) (h2 : φ < φ₁) :
    (∀ v : ℂ, pt v ∈ I → ‖v‖ < ‖zc Φ (hz σ h φ)‖) ∧ ∃ x ∈ j.ray, Φ (realPt x) = pt (hz σ h 0) ∧ ∀ (v : ℂ) (x' : ℝ), pt v ∈ I →
      j.sign * x ≤ j.sign * x' → ‖v‖ < |x'| := by
  obtain ⟨x, hx, ex, K, k1, k2, k3, k4, k5⟩ := H.far_wall h1 h0 h2
  obtain ⟨u, u1, u2, -, u3, u4, u5⟩ := N10_7Fin.exists_cutL (L := h₂ - h₃ - 1) (R := Real.exp h₂) (by linarith [H.wide]) (Real.exp_pos _)
  have h5 : Real.exp (-(h₂ - h₃ - 1)) * Real.exp h₂ = Real.exp (h₃ + 1) := by rw [← Real.exp_add]; congr 1; ring
  have hlow : ∀ p, low (h₃ + 1) p → ext u p = 1 := fun p hp => by
    induction p using OnePoint.rec with
    | infty => exact absurd hp (N14_1FinOvl.not_low_pole _)
    | coe z =>
      refine u3 z ?_
      rw [h5]
      by_cases hz0 : z = 0
      · rw [hz0, norm_zero]; exact (Real.exp_pos _).le
      · rw [hz_of (σ := .right) hz0, hz_norm] 
        rw [hz_of (σ := .right) hz0] at hp
        exact Real.exp_le_exp.2 ((hz_low (σ := .right) _).1 hp).le
  have hhigh : ∀ p, ¬ low h₂ p → ext u p = 0 := fun p hp => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine u4 z ?_
      have hz0 : z ≠ 0 := fun e => hp (.inl (congrArg pt e))
      rw [hz_of (σ := .right) hz0, hz_norm]
      rw [hz_of (σ := .right) hz0] at hp
      exact Real.exp_le_exp.2 (not_lt.1 fun h => hp ((hz_low (σ := .right) _).2 h))
  obtain ⟨a, b⟩ := H.slt.outer ⟨u1, u2, u5⟩ hw hlow hI hIc hI0 (fun p hp => hhigh _ (hIu p hp)) k1 k2 (fun p hp => by
    obtain ⟨φ', -, e⟩ := k5 p hp
    rw [e, hz_low]; linarith [(abs_lt.1 h1).2]) hx k3 (by rw [ex]; exact H.notS h1)
  exact ⟨fun v hv => a v _ hv k4, x, hx, ex, b⟩

end Slb

/-- **Uniform numbers for the slab.** -/
theorem far_unif (σ : Side) (h₃ : ℝ) (h0 : 0 < φ₃) (h1 : φ₃ < φ₁) (h2 : φ₁ < π) : ∃ C : ℝ, 1 ≤ C ∧ ∀ Φ j X S τ h₂, Slb Φ j σ X S τ h₂ h₃ φ₁ →
    ‖zc Φ (hz σ h₃ φ₃)‖ ≤ C * (zc Φ (hz σ h₃ φ₃)).im ∧
    (∃ x ∈ j.ray, Φ (realPt x) = pt (hz σ h₃ 0) ∧ |x| ≤ C * ‖zc Φ (hz σ h₃ φ₃)‖) ∧
    ∃ x ∈ j.opp.ray, Φ (realPt x) ∈ X ∧ (∃ φ' ∈ Icc φ₃ π, Φ (realPt x) = pt (hz σ h₃ φ')) ∧ |x| ≤ C * ‖zc Φ (hz σ h₃ φ₃)‖ := by
  have hc : Continuous fun φ : ℝ => hz σ h₃ φ := hz_cont continuous_const continuous_id
  obtain ⟨u₁, E₁, a1, a2, a3⟩ := bump (isCompact_Icc.image hc) (Uw_open (σ := σ) h₃ φ₁) (C := (fun φ : ℝ => hz σ h₃ φ) '' Icc 0 φ₃) (by
    rintro _ ⟨φ, hφ, rfl⟩; exact hz_Uw hφ.1 (hφ.2.trans_lt h1) h2 (by simp))
  obtain ⟨u₂, E₂, b1, b2, b3⟩ := bump (isCompact_Icc.image hc) (Uc_open (σ := σ) h₃) (C := (fun φ : ℝ => hz σ h₃ φ) '' Icc φ₃ π) (by
    rintro _ ⟨φ, hφ, rfl⟩; exact hz_Uc (h0.trans_le hφ.1) hφ.2 (by simp))
  have hπ := Real.pi_pos
  have p1 : 1 ≤ Real.exp (2 * π * E₁) := Real.one_le_exp (by have := a1.nonneg; positivity)
  have p2 : 1 ≤ Real.exp (2 * π * E₂) := Real.one_le_exp (by have := b1.nonneg; positivity)
  set C₀ := Real.exp (2 * π * E₁) + Real.exp (2 * π * E₂)
  refine ⟨C₀ + 1, by linarith, fun Φ j X S τ h₂ H => ?_⟩
  have h3 : |h₃ - h₃| < 1 := by simp
  have hV := H.slab_in h3 h0 h1
  obtain ⟨-, hi, -⟩ := zc_spec hV
  set z := zc Φ (hz σ h₃ φ₃)
  have hz0 : z ≠ 0 := fun e => by rw [e, Complex.zero_im] at hi; exact lt_irrefl _ hi
  obtain ⟨x, hx, ex, K, k1, k2, k3, k4, k5⟩ := H.far_wall h3 h0 h1
  obtain ⟨x', hx', ex', K', k1', k2', k3', k4', k5'⟩ := H.far_cut h3 h0 h1
  have oneK : ∀ p ∈ K, ext u₁ (Φ p) = 1 := fun p hp => by
    obtain ⟨φ', hφ', e⟩ := k5 p hp; rw [e]; exact a2 _ ⟨φ', hφ', rfl⟩
  have oneK' : ∀ p ∈ K', ext u₂ (Φ p) = 1 := fun p hp => by
    obtain ⟨φ', hφ', e⟩ := k5' p hp; rw [e]; exact b2 _ ⟨φ', hφ', rfl⟩
  have hlow : ∀ w : ℂ, pt w ∈ S → ¬ |Real.log ‖w‖ - h₃| < 1 := fun w hw h => by
    have h0 : w ≠ 0 := fun e => H.high _ hw (.inl (congrArg pt e))
    exact H.high _ hw (low_norm h0 (by linarith [(abs_lt.1 h).2, H.wide]))
  have zeroX : ∀ y ∈ j.opp.ray, ext u₁ (Φ (realPt y)) = 0 := fun y hy => by
    have h4 := H.slt.wall y hy
    have h5 := H.slt.zp.maps (real_closed y)
    obtain ⟨q, hq⟩ : ∃ q, Φ (realPt y) = q := ⟨_, rfl⟩
    rw [hq] at h4 h5 ⊢
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine a3 w fun hw => ?_
      rcases h4 with h4 | h4
      · exact hlow w h4 (Uw_level hw)
      · obtain ⟨h', φ', c1, c2, c3, -, rfl⟩ := Uw_spec hw (N6_3Fin.closure_half_coe h5)
        exact H.free _ _ c1 c2 c3 h4
  have zeroS : ∀ y ∈ j.ray, ext u₂ (Φ (realPt y)) = 0 := fun y hy => by
    have h4 := H.slt.free y hy
    obtain ⟨q, hq⟩ : ∃ q, Φ (realPt y) = q := ⟨_, rfl⟩
    rw [hq] at h4 ⊢
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => exact b3 w fun hw => h4.elim (fun h => hlow w h hw.2) (Uc_not_ray hw)
  have n1 := near_end H.slt.zp a1 (i := j) k1 k2 oneK zeroX k4 hz0 k3
  have n2 := near_end H.slt.zp b1 (i := j.opp) k1' k2' oneK' (by cases j <;> exact zeroS) k4' hz0 k3'
  have m1 := angle H.slt.zp a1 (c₀ := 1) (c₁ := 0) (by norm_num) k1 k2 oneK j.opp k4 hi (x := x) k3 (by
    have : 0 < j.sign * x := hx
    cases j <;> simp only [Side.sign, Side.opp] at this ⊢ <;> linarith) fun y hy _ => zeroX y hy
  have m2 := angle H.slt.zp b1 (c₀ := 1) (c₁ := 0) (by norm_num) k1' k2' oneK' j k4' hi (x := x') k3' (opp_neg.1 hx').le fun y hy _ => zeroS y hy
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  refine ⟨?_, ⟨x, hx, ex, n1.trans (by nlinarith)⟩, x', hx', ex', k5' _ k3', n2.trans (by nlinarith)⟩
  have h6 : |z.re| ≤ C₀ * z.im := by
    have q1 := mul_nonneg (Real.exp_pos (2 * π * E₁)).le hi.le
    have q2 := mul_nonneg (Real.exp_pos (2 * π * E₂)).le hi.le
    have e : C₀ * z.im = Real.exp (2 * π * E₁) * z.im + Real.exp (2 * π * E₂) * z.im := by ring
    rw [abs_le]
    cases j <;> simp only [Side.sign, Side.opp] at m1 m2 <;> constructor <;> linarith
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hi] at this
  linarith

end IGBlueprint.Lib.N14_1FinTrcRom
