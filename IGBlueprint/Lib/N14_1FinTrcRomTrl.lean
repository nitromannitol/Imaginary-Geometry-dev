import IGBlueprint.Lib.N14_1FinTrcRomCir
import IGBlueprint.Lib.N11_3FinSeg

/-!
# Node 14.1, room at a tip: the trail

`g` is a simple path in the half-plane which comes from a point near `0` to a point far away, at a fixed distance from the real line. It is completed by a
radial segment from `0` and by a radial ray to `∞`. The completed curve has room, with a number which does not depend on the path (`trail`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N11_3Fin (seg part_seg seg_trace simple_ofFun ends_ofFun)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The path with the two radial pieces. -/
def fulF (g : ℝ → ℂ) (t : ℝ) : Sph :=
  if t ≤ 1 / 3 then pt ((3 * t : ℝ) * g 0) else if t ≤ 2 / 3 then pt (g (3 * t - 1)) else exchange (pt (-((3 - 3 * t : ℝ) / g 1)))

/-- A compact set in an open set of the sphere keeps a distance. -/
theorem exists_marg {K U : Set Sph} (hK : IsClosed K) (hU : IsOpen U) (h : K ⊆ U) : ∃ δ > 0, ∀ z ∈ K, sBall z δ ⊆ U := by
  obtain ⟨δ, hδ, h1⟩ := hK.isCompact.exists_thickening_subset_open hU h
  refine ⟨δ, hδ, fun z hz p hp => h1 (mem_thickening_iff.2 ⟨z, hz, ?_⟩)⟩
  rw [dist_comm]; exact (CurveBorel.dist_le_sdist z p).trans_lt hp

/-- Near a bounded set the spherical balls are small in the plane. -/
theorem exists_ball {C η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ C → ∀ p ∈ sBall (pt z) δ, ∃ w : ℂ, p = pt w ∧ ‖w - z‖ < η := by
  have hK : IsCompact (pt '' closedBall (0 : ℂ) C) := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  obtain ⟨δ, hδ, h1⟩ := lebesgue_number_lemma_of_metric (c := fun y : ℂ => pt '' ball y (η / 2)) hK
    (fun y => OnePoint.isOpenMap_coe _ isOpen_ball) (by
      rintro _ ⟨y, -, rfl⟩; exact mem_iUnion.2 ⟨y, y, mem_ball_self (half_pos hη), rfl⟩)
  refine ⟨δ, hδ, fun z hz p hp => ?_⟩
  obtain ⟨y, hy⟩ := h1 (pt z) ⟨z, by simpa using hz, rfl⟩
  obtain ⟨z', hz', e⟩ := hy (mem_ball_self hδ)
  obtain ⟨w, hw, e'⟩ := hy (show p ∈ ball (pt z) δ by
    rw [mem_ball, dist_comm]; exact (CurveBorel.dist_le_sdist _ p).trans_lt hp)
  have e2 : z' = z := OnePoint.coe_injective e
  subst e2
  refine ⟨w, e'.symm, ?_⟩
  rw [mem_ball, dist_eq_norm] at hz' hw
  calc ‖w - z'‖ ≤ ‖w - y‖ + ‖z' - y‖ := by simpa using norm_sub_le (w - y) (z' - y)
    _ < η := by linarith

theorem exchange_div {x : ℝ} (hx : 0 < x) {e : ℂ} (he : e ≠ 0) : exchange (pt (-((x : ℂ) / e))) = pt (e / x) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [N6_3.exchange_pt (neg_ne_zero.2 (div_ne_zero hx' he))]
  congr 1; field_simp

variable {g : ℝ → ℂ}

theorem fulF_a {t : ℝ} (ht : t ≤ 1 / 3) : fulF g t = pt ((3 * t : ℝ) * g 0) := ite_eq_left ht

theorem fulF_b {t : ℝ} (h1 : 1 / 3 ≤ t) (ht : t ≤ 2 / 3) : fulF g t = pt (g (3 * t - 1)) := by
  rcases h1.eq_or_lt with rfl | h
  · rw [fulF_a le_rfl]; norm_num
  · rw [fulF, ite_eq_right (not_le.2 h), ite_eq_left ht]

theorem fulF_c (h0 : g 1 ≠ 0) {t : ℝ} (h1 : 2 / 3 ≤ t) (ht : t < 1) : fulF g t = pt (g 1 / ((3 - 3 * t : ℝ) : ℂ)) := by
  rcases h1.eq_or_lt with rfl | h
  · rw [fulF_b (by norm_num) le_rfl]; norm_num
  · rw [fulF, ite_eq_right (by linarith), ite_eq_right (not_le.2 h), ← exchange_div (by linarith) h0]

theorem fulF_one : fulF g 1 = pole := by
  rw [fulF, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  norm_num
  exact N17_2Ends.exchange_pt_zero

theorem fulF_cont (hg : ContinuousOn g (Icc 0 1)) (h0 : g 1 ≠ 0) : ContinuousOn (fulF g) (Icc 0 1) := by
  have a1 : ContinuousOn (fulF g) (Icc 0 (1 / 3)) := by
    have : Continuous fun t : ℝ => pt ((3 * t : ℝ) * g 0) := OnePoint.continuous_coe.comp (by fun_prop)
    exact this.continuousOn.congr fun t ht => fulF_a ht.2
  have a2 : ContinuousOn (fulF g) (Icc (1 / 3) (2 / 3)) := by
    have : ContinuousOn (fun t : ℝ => pt (g (3 * t - 1))) (Icc (1 / 3) (2 / 3)) :=
      OnePoint.continuous_coe.comp_continuousOn (hg.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact this.congr fun t ht => fulF_b ht.1 ht.2
  have a3 : ContinuousOn (fulF g) (Icc (2 / 3) 1) := by
    have : Continuous fun t : ℝ => exchange (pt (-((3 - 3 * t : ℝ) / g 1))) :=
      N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (by fun_prop))
    refine this.continuousOn.congr fun t ht => ?_
    rcases ht.2.eq_or_lt with rfl | h
    · rw [fulF, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    · rw [fulF_c h0 ht.1 h]; exact (exchange_div (by linarith) h0).symm
  have b1 := a1.union_of_isClosed a2 isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at b1
  have b2 := b1.union_of_isClosed a3 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at b2

/-- **The trail.** The number `δ` depends only on the numbers `c, C, η` and on the outer radii. -/
theorem trail {c C η r₂ R₂ : ℝ} (hc : 0 < c) (hη : 0 < η) (hr : r₂ < R₂) (hr0 : 0 < r₂) :
    ∃ δ > 0, ∀ (Ψ : SphereMap) (P : ℕ → Region) (g : ℝ → ℂ), ContinuousOn g (Icc 0 1) → InjOn g (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, c ≤ (g t).im ∧ ‖g t‖ ≤ C) → ‖g 1‖ = R₂ →
      (∀ t ∈ Ioo (0 : ℝ) 1, ‖g t‖ ∈ Ioo ‖g 0‖ R₂) → (∀ w : ℂ, 0 ≤ w.im → ‖w‖ < ‖g 0‖ + η → Ψ (pt w) ∈ P 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, 0 ≤ w.im → ‖w - g t‖ < η → Ψ (pt w) ∈ P 1) →
      (Ψ pole ∈ P 2 ∧ ∀ w : ℂ, 0 ≤ w.im → r₂ < ‖w‖ → Ψ (pt w) ∈ P 2) →
      ∃ (e : Curve) (a : ℕ → ℝ), Middle e ∧ (⟨3, P⟩ : Tube).division a ∧ ∀ i, i < 3 → ∀ z ∈ (e.part (a i) (a (i + 1))).trace,
        MapsTo Ψ (sBall z δ ∩ closure half) (P i) := by
  obtain ⟨δ₁, d1, m1⟩ := exists_ball (C := C) hη
  obtain ⟨δ₂, d2, m2⟩ := exists_marg (K := (pt '' ball (0 : ℂ) R₂)ᶜ) (U := (pt '' closedBall (0 : ℂ) r₂)ᶜ)
    (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
    (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl)
    (compl_subset_compl.2 (image_mono (closedBall_subset_ball hr)))
  refine ⟨min δ₁ δ₂, lt_min d1 d2, fun Ψ P g hg hi hb e1 hm h0 h1 h2 => ?_⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hR : 0 < R₂ := hr0.trans hr
  obtain ⟨ρ, e0⟩ : ∃ ρ, ‖g 0‖ = ρ := ⟨_, rfl⟩
  rw [e0] at hm h0
  have g1 : g 1 ≠ 0 := by rw [← norm_pos_iff, e1]; exact hR
  have g0 : g 0 ≠ 0 := fun h => by have := (hb 0 i0).1; rw [h, Complex.zero_im] at this; linarith
  have hρ0 : 0 < ρ := by rw [← e0]; exact norm_pos_iff.2 g0
  have hhalf : ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ ‖g t‖ ∧ ‖g t‖ ≤ R₂ := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | a
    · refine ⟨e0.ge, ?_⟩
      rw [← e1]
      have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact i0
      have hcn : ContinuousWithinAt (fun t => ‖g t‖) (Ioo 0 1) 0 := (hg 0 i0).norm.mono Ioo_subset_Icc_self
      have : MapsTo (fun t => ‖g t‖) (Ioo 0 1) (Iic R₂) := fun t ht => (hm t ht).2.le
      rw [e1]; exact isClosed_Iic.closure_subset (hcn.mem_closure hcl this)
    · rcases ht.2.eq_or_lt with rfl | b
      · refine ⟨?_, e1.le⟩
        have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact i1
        have hcn : ContinuousWithinAt (fun t => ‖g t‖) (Ioo 0 1) 1 := (hg 1 i1).norm.mono Ioo_subset_Icc_self
        have : MapsTo (fun t => ‖g t‖) (Ioo 0 1) (Ici ρ) := fun t ht => (hm t ht).1.le
        exact isClosed_Ici.closure_subset (hcn.mem_closure hcl this)
      · exact ⟨(hm t ⟨a, b⟩).1.le, (hm t ⟨a, b⟩).2.le⟩
  have hρR : ρ < R₂ := (hm (1 / 2) ⟨by norm_num, by norm_num⟩).1.trans (hm (1 / 2) ⟨by norm_num, by norm_num⟩).2
  have hF := fulF_cont hg g1
  -- the moduli of the three pieces
  have na : ∀ t, 0 ≤ t → t ≤ 1 / 3 → ‖((3 * t : ℝ) : ℂ) * g 0‖ = 3 * t * ρ := fun t a _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), e0]
  have nc : ∀ t, 2 / 3 ≤ t → t < 1 → ‖g 1 / ((3 - 3 * t : ℝ) : ℂ)‖ = R₂ / (3 - 3 * t) := fun t _ b => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), e1]
  have nc' : ∀ t, 2 / 3 < t → t < 1 → R₂ < R₂ / (3 - 3 * t) := fun t a b => by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have npole : ∀ t, 0 ≤ t → t < 1 → ∃ w : ℂ, fulF g t = pt w ∧ (t ≤ 1 / 3 → w = (3 * t : ℝ) * g 0) ∧ (1 / 3 < t → t ≤ 2 / 3 → w = g (3 * t - 1)) ∧
      (2 / 3 < t → w = g 1 / ((3 - 3 * t : ℝ) : ℂ)) := fun t a b => by
    rcases le_or_gt t (1 / 3) with h | h
    · exact ⟨_, fulF_a h, fun _ => rfl, fun h' => absurd h (not_le.2 h'), fun h' => by linarith⟩
    · rcases le_or_gt t (2 / 3) with h' | h'
      · exact ⟨_, fulF_b h.le h', fun h'' => by linarith, fun _ _ => rfl, fun h'' => by linarith⟩
      · exact ⟨_, fulF_c g1 h'.le b, fun h'' => by linarith, fun _ h'' => by linarith, fun _ => rfl⟩
  have key : ∀ s t, 0 ≤ s → s < t → t < 1 → fulF g s ≠ fulF g t := fun s t hs hst ht e => by
    obtain ⟨v, ev, v1, v2, v3⟩ := npole s hs (hst.trans ht)
    obtain ⟨w, ew, w1, w2, w3⟩ := npole t (hs.trans hst.le) ht
    rw [ev, ew] at e
    have e' : v = w := OnePoint.coe_injective e
    rcases le_or_gt t (1 / 3) with h | h
    · have := congrArg norm e'
      rw [v1 (by linarith), w1 h, na s hs (by linarith), na t (by linarith) h] at this
      nlinarith
    · rcases le_or_gt t (2 / 3) with h' | h'
      · have t1 : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rcases le_or_gt s (1 / 3) with k | k
        · by_cases hs3 : s = 1 / 3
          · have : v = g 0 := by rw [v1 k, hs3]; norm_num
            rw [this, w2 h h'] at e'
            have := hi i0 t1 e'; linarith
          · have a1 := congrArg norm e'
            rw [v1 k, w2 h h', na s hs k] at a1
            have a2 := (hhalf _ t1).1
            have : s < 1 / 3 := lt_of_le_of_ne k hs3
            nlinarith
        · rw [v2 k (by linarith), w2 h h'] at e'
          have := hi ⟨by linarith, by linarith⟩ t1 e'; linarith
      · have a1 := congrArg norm e'
        rw [w3 h', nc t h'.le ht] at a1
        have a2 := nc' t h' ht
        rcases le_or_gt s (1 / 3) with k | k
        · rw [v1 k, na s hs k] at a1; nlinarith
        · rcases le_or_gt s (2 / 3) with k' | k'
          · rw [v2 k k'] at a1
            have := (hhalf (3 * s - 1) ⟨by linarith, by linarith⟩).2; linarith
          · rw [v3 k', nc s k'.le (hst.trans ht)] at a1
            have : R₂ / (3 - 3 * s) < R₂ / (3 - 3 * t) := div_lt_div_of_pos_left hR (by linarith) (by linarith)
            linarith
  have hinj : InjOn (fulF g) (Icc 0 1) := by
    have k2 : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → fulF g s ≠ fulF g t := fun s t hs hst ht => by
      rcases ht.eq_or_lt with rfl | h
      · obtain ⟨v, ev, -⟩ := npole s hs hst
        rw [ev, fulF_one]; exact OnePoint.coe_ne_infty v
      · exact key s t hs hst h
    intro s hs t ht e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact k2 s t hs.1 h ht.2 e
    · exact k2 t s ht.1 h hs.2 e.symm
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, fulF g t ∈ half := fun t ht => by
    obtain ⟨w, ew, w1, w2, w3⟩ := npole t ht.1.le ht.2
    refine ew ▸ ⟨w, ?_, rfl⟩
    show 0 < w.im
    rcases le_or_gt t (1 / 3) with h | h
    · rw [w1 h, Complex.im_ofReal_mul]; exact mul_pos (by linarith [ht.1]) (hc.trans_le (hb 0 i0).1)
    · rcases le_or_gt t (2 / 3) with h' | h'
      · rw [w2 h h']; exact hc.trans_le (hb _ ⟨by linarith, by linarith⟩).1
      · rw [w3 h', Complex.div_ofReal_im]
        exact div_pos (hc.trans_le (hb 1 i1).1) (by linarith [ht.2])
  obtain ⟨φ, p1, p2, p3, p4, p4', p5, p6⟩ := N11_1FinFin.clock_exists hF
  have es : (Curve.ofFun (fulF g)).start = pt 0 := by rw [(ends_ofFun hF).1, fulF_a (by norm_num)]; simp
  have ef : (Curve.ofFun (fulF g)).finish = pole := by rw [(ends_ofFun hF).2, fulF_one]
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, fulF g t ∈ closure half := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | a
    · rw [fulF_a (by norm_num)]; simpa using closed_pt (z := 0) le_rfl
    · rcases ht.2.eq_or_lt with rfl | b
      · rw [fulF_one]; exact N1_1.pole_mem_closure_half
      · exact subset_closure (him t ⟨a, b⟩)
  have t1 : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have t2 : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨Curve.ofFun (fulF g), fun i => φ ((i : ℝ) / 3), ⟨⟨es, ef, ?_⟩, simple_ofFun hF hinj, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [N5_2.trace_ofFun hF]; rintro _ ⟨t, ht, rfl⟩; exact hup t ht
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, rfl⟩ := p5 u ⟨hu.1.le, hu.2.le⟩
    rw [p6 t ht]
    refine him t ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
    · rw [← h, p4] at hu; exact lt_irrefl _ hu.1
    · rw [h, p4'] at hu; exact lt_irrefl _ hu.2
  · show φ (((0 : ℕ) : ℝ) / 3) = 0
    rw [Nat.cast_zero, zero_div, p4]
  · show φ (((3 : ℕ) : ℝ) / 3) = 1
    rw [show (((3 : ℕ) : ℝ) / 3) = 1 by norm_num, p4']
  · intro i hi
    have hi : i < 3 := hi
    have hi' : (i : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hi
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    exact p1 ⟨by positivity, by push_cast; linarith⟩ ⟨by positivity, by push_cast; linarith⟩ (by push_cast; linarith)
  · intro i hi z hz
    have hi' : (i : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hi
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have j0 : (i : ℝ) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    have j1 : ((i + 1 : ℕ) : ℝ) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by push_cast; linarith⟩
    rw [show ((Curve.ofFun (fulF g)).part (φ ((i : ℝ) / 3)) (φ (((i + 1 : ℕ) : ℝ) / 3))) = _ from part_seg p1 p2 p3 p6 j0 j1, seg_trace hF j0 j1,
      uIcc_of_le (by push_cast; linarith)] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rintro p ⟨hp1, hp2⟩
    have hp1a : p ∈ sBall (fulF g t) δ₁ := lt_of_lt_of_le (show sdist _ _ < _ from hp1) (min_le_left _ _)
    have hp1b : p ∈ sBall (fulF g t) δ₂ := lt_of_lt_of_le (show sdist _ _ < _ from hp1) (min_le_right _ _)
    interval_cases i
    · have ht0 : 0 ≤ t := by simpa using ht.1
      have ht1 : t ≤ 1 / 3 := by simpa using ht.2
      rw [fulF_a ht1] at hp1a
      have hn := na t ht0 ht1
      have hle : 3 * t * ρ ≤ ρ := by nlinarith
      obtain ⟨w, rfl, hw⟩ := m1 _ (hn.le.trans (hle.trans (by rw [← e0]; exact (hb 0 i0).2))) p hp1a
      refine h0 w (N6_3Fin.closure_half_coe hp2) ?_
      have := norm_sub_norm_le w (((3 * t : ℝ) : ℂ) * g 0)
      rw [hn] at this; linarith
    · have ht0 : 1 / 3 ≤ t := by simpa using ht.1
      have ht1 : t ≤ 2 / 3 := by have := ht.2; norm_num at this; linarith
      have hm1 : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [fulF_b ht0 ht1] at hp1a
      obtain ⟨w, rfl, hw⟩ := m1 _ (hb _ hm1).2 p hp1a
      exact h1 _ hm1 w (N6_3Fin.closure_half_coe hp2) hw
    · have ht0 : 2 / 3 ≤ t := by simpa using ht.1
      have ht1 : t ≤ 1 := by have := ht.2; norm_num at this; linarith
      have hmem : fulF g t ∈ (pt '' ball (0 : ℂ) R₂)ᶜ := by
        rintro ⟨w, hw, e⟩
        rcases ht1.eq_or_lt with rfl | h
        · rw [fulF_one] at e; exact OnePoint.coe_ne_infty w e
        · rw [fulF_c g1 ht0 h] at e
          have e' := OnePoint.coe_injective e
          rw [e', mem_ball_zero_iff, nc t ht0 h] at hw
          rcases ht0.eq_or_lt with rfl | h'
          · norm_num at hw
          · exact absurd (nc' t h' h) (not_lt.2 hw.le)
      have h3 := m2 _ hmem hp1b
      induction p using OnePoint.rec with
      | infty => exact h2.1
      | coe w =>
        refine h2.2 w (N6_3Fin.closure_half_coe hp2) ?_
        by_contra hn
        exact h3 ⟨w, by simpa using not_lt.1 hn, rfl⟩

end IGBlueprint.Lib.N14_1FinTrcRom
