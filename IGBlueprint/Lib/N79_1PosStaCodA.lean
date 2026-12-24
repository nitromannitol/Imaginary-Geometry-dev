import IGBlueprint.Lib.N79_1PosTubCht
import IGBlueprint.Lib.N79_1PosLanCht
import IGBlueprint.Lib.N16_1FinMob

/-!
# Step 1a of 79.1, `CodeStep`: the chart of the narrow band

`narrow`: a chart `F` of a parallelogram, injective on the closed half-plane, with the middle of the left edge at 0, such that the points of the
closed half-plane with image in the parallelogram or on its open left edge are the points of the half-plane and the real points in `(-4, 4)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos (par rim hgt mid Fine par_chart continuous_hgt)
open IGBlueprint.Lib.N16_1Fin (mob mob_mob mob_dilation)

/-- The strip which cuts the band out of the closed band. -/
def slab (s a m b : ℝ) : Set ℂ := {w | w.re < s ∧ |hgt a m w| < b}

variable {s a m b : ℝ}

theorem isOpen_slab : IsOpen (slab s a m b) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt continuous_hgt.abs continuous_const)

/-- One half of the frontier. -/
theorem side_slab (hs : 0 < s) (hb : 0 < b) {φ : ℝ → ℂ} (hc : Continuous φ) (hi : Function.Injective φ) (h0 : φ 0 = mid a m 0)
    (hr : ∀ x, φ x ∈ rim s a m b) {p₁ p₂ τ : ℝ} (hp : 0 < p₁) (hp' : p₁ < p₂) (hτ : τ = 1 ∨ τ = -1) (h : ∀ x > 0, 0 < τ * hgt a m (φ x))
    (h1 : ∀ x > 0, x < p₁ → (φ x).re = 0) (h2 : ∀ x, p₁ < x → x < p₂ → (φ x).re ∈ Ioo 0 s) (h3 : ∀ x, p₂ < x → (φ x).re = s) {x : ℝ}
    (hx : 0 ≤ x) : φ x ∈ slab s a m b ↔ x < p₁ := by
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hc
  have hh : Continuous fun x => |hgt a m (φ x)| := (continuous_hgt.comp hc).abs
  have e1 : (φ p₁).re = 0 := by
    have k : Tendsto (fun x => (φ x).re) (𝓝[<] p₁) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hp] with x hx using (h1 x hx.1 hx.2).symm)
    exact tendsto_nhds_unique ((hre.tendsto p₁).mono_left nhdsWithin_le_nhds) k
  have hmid : ∀ x, p₁ < x → x < p₂ → |hgt a m (φ x)| = b := fun x k1 k2 => by
    have k3 := h2 x k1 k2
    rcases (hr x).2.2 with k | k | k
    · exact absurd k k3.1.ne'
    · exact absurd k k3.2.ne
    · exact k
  have e2 : |hgt a m (φ p₁)| = b := by
    have k : Tendsto (fun x => |hgt a m (φ x)|) (𝓝[>] p₁) (𝓝 b) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hp'] with x hx using (hmid x hx.1 hx.2).symm)
    exact tendsto_nhds_unique ((hh.tendsto p₁).mono_left nhdsWithin_le_nhds) k
  have e3 : (φ p₂).re = s := by
    have k : Tendsto (fun x => (φ x).re) (𝓝[>] p₂) (𝓝 s) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx using (h3 x hx).symm)
    exact tendsto_nhds_unique ((hre.tendsto p₂).mono_left nhdsWithin_le_nhds) k
  constructor
  · intro hm
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with k | k
    · rw [← k] at hm; exact hm.2.ne e2
    rcases lt_trichotomy x p₂ with k' | k' | k'
    · exact hm.2.ne (hmid x k k')
    · rw [k'] at hm; exact hm.1.ne e3
    · exact hm.1.ne (h3 x k')
  · intro hlt
    rcases hx.eq_or_lt with k | k
    · rw [← k, h0]
      exact ⟨by rw [N79_1Pos.mid_re]; exact hs, by rw [N79_1Pos.hgt_mid, abs_zero]; exact hb⟩
    · have k1 := h1 x k hlt
      refine ⟨by rw [k1]; exact hs, lt_of_le_of_ne (hr x).2.1 fun k2 => hlt.ne (hi ?_)⟩
      have k3 : hgt a m (φ x) = hgt a m (φ p₁) := by
        have k4 := h x k
        have k5 := h p₁ hp
        rw [← e2] at k2
        rcases hτ with rfl | rfl
        · rw [one_mul] at k4 k5; rwa [abs_of_pos k4, abs_of_pos k5] at k2
        · have k6 : hgt a m (φ x) < 0 := by linarith
          have k7 : hgt a m (φ p₁) < 0 := by linarith
          rw [abs_of_neg k6, abs_of_neg k7] at k2; linarith
      refine Complex.ext (k1.trans e1.symm) ?_
      unfold hgt at k3
      rw [k1, e1] at k3; linarith

theorem Fine.slab_iff {f : SphereMap} {A : ℂ → ℝ} {x₁ x₂ y₁ y₂ : ℝ} (hs : 0 < s) (hb : 0 < b) (h : Fine s a m b f A x₁ x₂ y₁ y₂)
    (hi : InjOn f (closure half)) (x : ℝ) : f (realPt x) ∈ pt '' slab s a m b ↔ x ∈ Ioo (-y₁) x₁ := by
  have hφc : Continuous fun x : ℝ => localCoord f x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ContinuousAt (fun x : ℝ => f (realPt x)) x := by
      have h2 : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
      exact (h.chord.1.2 _ (N7_3Fin.realPt_mem x)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h2.tendsto x, .of_forall fun y => N7_3Fin.realPt_mem y⟩)
    exact ContinuousAt.comp (g := value) (N4_5.continuousAt_value (by show f (realPt x) ≠ pole; rw [(h.real x).1]; exact OnePoint.coe_ne_infty _)) h1
  have hφi : Function.Injective fun x : ℝ => localCoord f x := fun x y e => by
    have h1 : f (realPt x) = f (realPt y) := by rw [(h.real x).1, (h.real y).1]; exact congrArg pt e
    exact N7_3Fin.realPt_inj (hi (N7_3Fin.realPt_mem x) (N7_3Fin.realPt_mem y) h1)
  have h0 : localCoord f ((0 : ℝ) : ℂ) = mid a m 0 := by
    show value (f (pt ((0 : ℝ) : ℂ))) = _
    rw [Complex.ofReal_zero, h.chord.2.1]; rfl
  have e : f (realPt x) ∈ pt '' slab s a m b ↔ localCoord f x ∈ slab s a m b := by
    rw [(h.real x).1]
    exact ⟨fun ⟨w, hw, e⟩ => OnePoint.coe_injective e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  rw [e]
  rcases le_total 0 x with hx | hx
  · refine (side_slab hs hb hφc hφi h0 (fun x => (h.real x).2) h.hx.1 h.hx.2 (Or.inr rfl) (fun x hx => by have := h.low x hx; linarith)
      (fun x a b => h.low₁ x a b) (fun x a b => h.low₂ x a b) (fun x a => h.low₃ x a) hx).trans ?_
    exact ⟨fun k => ⟨by linarith [h.hy.1], k⟩, fun k => k.2⟩
  · have k := side_slab (φ := fun x : ℝ => localCoord f ((-x : ℝ) : ℂ)) (x := -x) hs hb (hφc.comp continuous_neg)
      (fun x y e => neg_injective (hφi e)) (by rw [neg_zero]; exact h0) (fun x => (h.real (-x)).2) h.hy.1 h.hy.2 (Or.inl rfl)
      (fun x hx => by have := h.high (-x) (by linarith); linarith) (fun x a b => h.high₁ (-x) (by linarith) (by linarith))
      (fun x a b => h.high₂ (-x) (by linarith) (by linarith)) (fun x a => h.high₃ (-x) (by linarith)) (by linarith)
    simp only [neg_neg] at k
    exact k.trans ⟨fun k => ⟨by linarith, by linarith [h.hx.1]⟩, fun k => by linarith [k.1]⟩

theorem test_pos {p q r v x t : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : r / 4 + v = p) (h2 : r / 4 - v = q) (hx : 0 < x) (ht : t = r / x + v)
    (ht0 : t ≠ 0) : t⁻¹ ∈ Ioo (-q⁻¹) p⁻¹ ↔ |x| < 4 := by
  have hr : 0 < r := by linarith
  have hrx : 0 < r / x := div_pos hr hx
  rw [abs_of_pos hx]
  have h3 : x < 4 ↔ p < t := by
    rw [ht, ← h1, add_lt_add_iff_right, div_lt_div_iff_of_pos_left hr (by norm_num) hx]
  rw [h3]
  rcases lt_or_gt_of_ne ht0 with k | k
  · refine iff_of_false (fun h => ?_) (by linarith)
    have k1 : -t < q := by linarith
    have k2 := (inv_lt_inv₀ hq (neg_pos.2 k)).2 k1
    rw [inv_neg] at k2; linarith [h.1]
  · rw [mem_Ioo, inv_lt_inv₀ k hp]
    exact ⟨fun h => h.2, fun h => ⟨by have := inv_pos.2 k; have := inv_pos.2 hq; linarith, h⟩⟩

theorem test_all {p q r v x t : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : r / 4 + v = p) (h2 : r / 4 - v = q) (hx : x ≠ 0) (ht : t = r / x + v)
    (ht0 : t ≠ 0) : t⁻¹ ∈ Ioo (-q⁻¹) p⁻¹ ↔ |x| < 4 := by
  rcases lt_or_gt_of_ne hx with k | k
  · have := test_pos (r := r) (x := -x) (t := -t) (v := -v) hq hp (by linarith) (by linarith) (neg_pos.2 k) (by rw [ht, div_neg]; ring) (neg_ne_zero.2 ht0)
    rw [abs_neg, inv_neg] at this
    rw [← this]
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · exact test_pos hp hq h1 h2 k ht ht0

theorem ex_zero : exchange (pt 0) = pole := by
  exact N17_2Ends.exchange_pt_zero

theorem ex_pole : exchange pole = pt 0 := by
  exact N17_2Ends.exchange_pole

theorem mob_zero (v : ℝ) : mob v (pt 0) = pt 0 := by
  show exchange (translate _ (exchange (pt 0))) = _
  rw [ex_zero]; exact ex_pole

/-- Real points under the Moebius map: a real point or the pole. -/
theorem mob_real' (v : ℝ) {x : ℝ} (hx : x ≠ 0) : (x⁻¹ + v = 0 ∧ mob v (realPt x) = pole) ∨ (x⁻¹ + v ≠ 0 ∧ mob v (realPt x) = realPt (x⁻¹ + v)⁻¹) := by
  have e : mob v (realPt x) = exchange (pt ((-(x⁻¹ + v) : ℝ) : ℂ)) := by
    show exchange (translate _ (exchange (pt (x : ℂ)))) = _
    rw [N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 hx)]
    refine congrArg exchange (congrArg pt ?_)
    push_cast; ring
  by_cases h : x⁻¹ + v = 0
  · refine Or.inl ⟨h, ?_⟩
    rw [e, h, neg_zero, Complex.ofReal_zero, ex_zero]
  · refine Or.inr ⟨h, ?_⟩
    rw [e, N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 h))]
    refine congrArg pt ?_
    push_cast
    rw [inv_neg]; ring

theorem half_cases {u : Sph} (hu : u ∈ closure half) : u ∈ half ∨ u = pole ∨ ∃ x : ℝ, u = realPt x := by
  induction u using OnePoint.rec with
  | infty => exact Or.inr (Or.inl rfl)
  | coe z =>
    rcases (show 0 ≤ z.im from N1_1.mem_closure_half hu).eq_or_lt with h | h
    · exact Or.inr (Or.inr ⟨z.re, congrArg pt (Complex.ext rfl (by simpa using h.symm))⟩)
    · exact Or.inl ⟨z, h, rfl⟩

/-- **The chart of the narrow band.** -/
theorem narrow (hs : 0 < s) (hb : 0 < b) (a m : ℝ) : ∃ F : SphereMap, Extended F half (pt '' par s a m b) ∧ InjOn F (closure half) ∧
    F (pt 0) = pt (mid a m 0) ∧ F '' closure half ∩ pt '' slab s a m b ⊆ F '' (half ∪ realPt '' Ioo (-4) 4) ∧
    ∀ x : ℝ, F (realPt x) ∈ pt '' slab s a m b ↔ |x| < 4 := by
  obtain ⟨f, A, x₁, x₂, y₁, y₂, h⟩ := par_chart hs hb a m
  have hi : InjOn f (closure half) := by
    refine N79_1PosLan.inj_ext h.chord ?_ N79_1Pos.convex_par N79_1Pos.bounded_par fun w hw => hw.1.1
    rintro ⟨w, hw, e⟩
    rw [OnePoint.coe_injective e] at hw
    have := hw.1.2
    rw [N79_1Pos.mid_re] at this; exact lt_irrefl _ this
  have hpole : f pole ∉ pt '' slab s a m b := by
    rw [h.chord.2.2]
    rintro ⟨w, hw, e⟩
    rw [OnePoint.coe_injective e] at hw
    have := hw.1
    rw [N79_1Pos.mid_re] at this; exact lt_irrefl _ this
  set p := x₁⁻¹ with hp
  set q := y₁⁻¹ with hq
  have hp0 : 0 < p := inv_pos.2 h.hx.1
  have hq0 : 0 < q := inv_pos.2 h.hy.1
  set r := 2 * (p + q) with hr
  set v := (p - q) / 2 with hv
  have hr0 : 0 < r := by rw [hr]; linarith
  have hM := (mob_mob v).comp (mob_dilation (inv_pos.2 hr0))
  set S : SphereMap := mob v ∘ dilation r⁻¹ with hS
  have hreal : ∀ x : ℝ, f (S (realPt x)) ∈ pt '' slab s a m b ↔ |x| < 4 := fun x => by
    have e : S (realPt x) = mob v (realPt (r⁻¹ * x)) := by
      show mob v (dilation r⁻¹ (pt (x : ℂ))) = mob v (pt ((r⁻¹ * x : ℝ) : ℂ))
      rw [N16_1Fin.dilation_pt', Complex.ofReal_mul]
    rw [e]
    by_cases hx : x = 0
    · rw [hx, mul_zero, show realPt 0 = pt 0 by simp [realPt], mob_zero, show pt 0 = realPt 0 by simp [realPt], Fine.slab_iff hs hb h hi]
      exact iff_of_true ⟨by linarith [h.hy.1], h.hx.1⟩ (by norm_num)
    have hx' : r⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hr0.ne') hx
    have e2 : (r⁻¹ * x)⁻¹ = r / x := by rw [mul_inv, inv_inv]; rfl
    rcases mob_real' v hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      refine iff_of_false hpole fun h3 => ?_
      rw [e2] at h1
      rcases lt_or_gt_of_ne hx with k | k
      · rw [abs_of_neg k] at h3
        have : r / 4 < r / (-x) := div_lt_div_of_pos_left hr0 (neg_pos.2 k) h3
        rw [div_neg] at this; linarith
      · rw [abs_of_pos k] at h3
        have : r / 4 < r / x := div_lt_div_of_pos_left hr0 k h3
        linarith
    · rw [h2, Fine.slab_iff hs hb h hi, ← test_all hp0 hq0 (r := r) (v := v) (by rw [hr, hv]; ring) (by rw [hr, hv]; ring) hx
        (congrArg (· + v) e2) h1, hp, hq, inv_inv, inv_inv]
  have hSp : f (S pole) ∉ pt '' slab s a m b := by
    have e : S pole = exchange (pt ((-v : ℝ) : ℂ)) := by
      show exchange (translate _ (exchange (dilation r⁻¹ pole))) = _
      rw [show exchange (dilation r⁻¹ pole) = pt 0 from ex_pole]
      refine congrArg exchange (congrArg pt ?_)
      push_cast; ring
    by_cases hv0 : v = 0
    · rw [e, hv0, neg_zero, Complex.ofReal_zero, ex_zero]; exact hpole
    · rw [e, N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hv0)),
        show (-1 : ℝ) * ((-v : ℝ) : ℂ)⁻¹ = ((v⁻¹ : ℝ) : ℂ) by push_cast; rw [inv_neg]; ring]
      rw [show pt ((v⁻¹ : ℝ) : ℂ) = realPt v⁻¹ from rfl, Fine.slab_iff hs hb h hi]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hv0 with k | k
      · have h3 : (-v)⁻¹ < y₁ := by rw [inv_neg]; linarith
        have h4 := (inv_lt_inv₀ h.hy.1 (inv_pos.2 (neg_pos.2 k))).2 h3
        rw [inv_inv] at h4
        have : -v < q := by rw [hv]; linarith
        linarith
      · have h4 := (inv_lt_inv₀ h.hx.1 (inv_pos.2 k)).2 h2
        rw [inv_inv] at h4
        have : v < p := by rw [hv]; linarith
        linarith
  refine ⟨f ∘ S, hM.pre h.chord.1, hi.comp hM.bij.1.injOn hM.closed, ?_, ?_, hreal⟩
  · show f (mob v (dilation r⁻¹ (pt 0))) = _
    rw [N16_1Fin.dilation_pt', mul_zero, mob_zero, h.chord.2.1]
  · rintro _ ⟨⟨u, hu, rfl⟩, h1⟩
    rcases half_cases hu with k | rfl | ⟨x, rfl⟩
    · exact ⟨u, Or.inl k, rfl⟩
    · exact absurd h1 hSp
    · exact ⟨_, Or.inr ⟨x, abs_lt.1 ((hreal x).1 h1), rfl⟩, rfl⟩

end IGBlueprint.Lib.N79_1PosSta
