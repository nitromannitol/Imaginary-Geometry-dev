import IGBlueprint.Lib.N30_1FinPairLift
import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N30_1RecordedFlattening

/-!
# Node 30.1: self-contacts of one ray

`PlaneRay.noCrossTo` (node 23.1) says two things about a later portion of a ray: it is not contained
in the older trace, and it is a uniform limit of curves which avoid the older trace.
So no later interval runs inside the older trace, and in any chart in which the older trace is the
real axis the later portion stays in one closed half-plane (`side_of_noCross`). If one of two
simple arcs through a point stays on one closed side of the other, then neither of the two switches
sides of the other (`no_switch_of_side`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint

section Close

attribute [local instance] CurveBorel.sphMetric

/-- A curve close to a raw traversal has a matched raw representative inside its trace. -/
theorem exists_close_traversal {c : Curve} {q : RawCurve} {ε : ℝ}
    (h : c.fd (Curve.ofRaw q) < ε) : ∃ (p : RawCurve) (e : unitInterval ≃o unitInterval),
      (∀ u, p u ∈ c.trace) ∧ ∀ u, dist (p u) (q (e u)) < ε := by
  obtain ⟨p, rfl⟩ := CurveBorel.ofRaw_surjective c
  rw [CurveBorel.fd_ofRaw] at h
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt h
  refine ⟨p, e, fun u => ?_, fun u => ?_⟩
  · rw [N15_3G1Cut.trace_ofRaw]
    exact mem_range_self u
  · exact (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc p q e u).trans_lt he)

/-- The affine portion of a traversal as a raw curve. -/
def portionRaw (η : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) (hη : ContinuousOn η (Icc a b)) : RawCurve where
  toFun u := pt (η (a + (b - a) * u))
  continuous_toFun := by
    refine OnePoint.continuous_coe.comp (hη.comp_continuous (by fun_prop) fun u => ?_)
    have h1 := mul_nonneg (sub_nonneg.2 hab) u.2.1
    have h2 := mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.2 hab)
    constructor <;> linarith

theorem portion_eq {e : PlaneRay} {a b : ℝ} (hab : a ≤ b) (hη : ContinuousOn e.η (Icc a b)) :
    e.portion a b = Curve.ofRaw (portionRaw e.η a b hab hη) :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

theorem affine_onto {a b u : ℝ} (hab : a < b) (hu : u ∈ Icc a b) :
    ∃ x : unitInterval, a + (b - a) * x = u := by
  have h : 0 < b - a := sub_pos.2 hab
  exact ⟨⟨(u - a) / (b - a), div_nonneg (sub_nonneg.2 hu.1) h.le,
    (div_le_one h).2 (by linarith [hu.2])⟩, by
      change a + (b - a) * ((u - a) / (b - a)) = u
      field_simp
      ring⟩

theorem portion_finiteTrace {e : PlaneRay} {a b : ℝ} (hab : a < b)
    (hη : ContinuousOn e.η (Icc a b)) : (e.portion a b).finiteTrace = e.η '' Icc a b := by
  rw [portion_eq hab.le hη, Curve.finiteTrace, N15_3G1Cut.trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u, hu⟩
    have h1 := mul_nonneg (sub_nonneg.2 hab.le) u.2.1
    have h2 := mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.2 hab.le)
    exact ⟨a + (b - a) * u, ⟨by linarith, by linarith⟩, OnePoint.coe_injective hu⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx⟩ := affine_onto hab hu
    exact ⟨x, congrArg (fun v => pt (e.η v)) hx⟩

/-- In a chart where the older trace is locally the real axis, a later portion contained in the
chart stays in one closed half-plane. -/
theorem side_of_noCross {e : PlaneRay} {T a b : ℝ} (hcross : e.noCrossTo T) (hab : a < b)
    (hb : b ≤ T) (hη : ContinuousOn e.η (Icc a b)) (G : ℂ ≃ₜ ℂ) {ε : ℝ}
    (hN : ∀ z, G z ∈ ball (0 : ℂ) ε → (G z).im = 0 → z ∈ e.trace a)
    (hW : ∀ u ∈ Icc a b, G (e.η u) ∈ ball (0 : ℂ) ε) :
    (∀ u ∈ Icc a b, 0 ≤ (G (e.η u)).im) ∨ ∀ u ∈ Icc a b, (G (e.η u)).im ≤ 0 := by
  by_contra! hcon
  obtain ⟨⟨u, hu, hu0⟩, v, hv, hv0⟩ := hcon
  let q := portionRaw e.η a b hab.le hη
  have hopen {S : Set ℂ} (hS : IsOpen S) : IsOpen (pt '' (G ⁻¹' S)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (hS.preimage G.continuous)
  let O := pt '' (G ⁻¹' ball (0 : ℂ) ε)
  let Om := pt '' (G ⁻¹' {z | z.im < 0})
  let Op := pt '' (G ⁻¹' {z | 0 < z.im})
  have hO : IsOpen O := hopen isOpen_ball
  have hOm : IsOpen Om := hopen (isOpen_lt Complex.continuous_im continuous_const)
  have hOp : IsOpen Op := hopen (isOpen_lt continuous_const Complex.continuous_im)
  have hqO : range q ⊆ O := by
    rintro _ ⟨x, rfl⟩
    have h1 := mul_nonneg (sub_nonneg.2 hab.le) x.2.1
    have h2 := mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.2 hab.le)
    exact ⟨_, hW (a + (b - a) * x) ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hth⟩ := (isCompact_range q.continuous).exists_thickening_subset_open hO hqO
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hOm (pt (e.η u)) ⟨_, hu0, rfl⟩
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.1 hOp (pt (e.η v)) ⟨_, hv0, rfl⟩
  obtain ⟨c, hc, hcd⟩ := (hcross a b hab hb).2 (min δ₀ (min δ₁ δ₂))
    (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  rw [portion_eq hab.le hη] at hc
  obtain ⟨p, m, hpc, hpq⟩ := exists_close_traversal hc
  have hpO (x : unitInterval) : p x ∈ O := hth (Metric.mem_thickening_iff.2
    ⟨q (m x), mem_range_self _, (hpq x).trans_le (min_le_left _ _)⟩)
  obtain ⟨xu, hxu⟩ := affine_onto hab hu
  obtain ⟨xv, hxv⟩ := affine_onto hab hv
  have hpu : p (m.symm xu) ∈ Om := by
    refine hball₁ (mem_ball.2 ?_)
    have h := hpq (m.symm xu)
    rw [m.apply_symm_apply] at h
    have : q xu = pt (e.η u) := congrArg (fun v => pt (e.η v)) hxu
    rw [this] at h
    exact h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hpv : p (m.symm xv) ∈ Op := by
    refine hball₂ (mem_ball.2 ?_)
    have h := hpq (m.symm xv)
    rw [m.apply_symm_apply] at h
    have : q xv = pt (e.η v) := congrArg (fun v => pt (e.η v)) hxv
    rw [this] at h
    exact h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hval : Continuous fun x => (G (value (p x))).im := by
    refine Complex.continuous_im.comp (G.continuous.comp (continuous_iff_continuousAt.2 fun x => ?_))
    obtain ⟨z, -, hz⟩ := hpO x
    have h := N1_1.continuousAt_value z
    rw [hz] at h
    exact h.comp p.continuous.continuousAt
  have h1 : (G (value (p (m.symm xu)))).im ≤ 0 := by
    obtain ⟨z, hz, he⟩ := hpu
    rw [← he]
    exact le_of_lt hz
  have h2 : 0 ≤ (G (value (p (m.symm xv)))).im := by
    obtain ⟨z, hz, he⟩ := hpv
    rw [← he]
    exact le_of_lt hz
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hval ⟨_, h1⟩ ⟨_, h2⟩
  obtain ⟨z, hz, he⟩ := hpO x
  change (G (value (p x))).im = 0 at hx
  rw [← he] at hx
  have hzt := hN z hz hx
  have hzd := hcd (hpc x)
  rw [← he] at hzd
  exact connectedComponentIn_subset _ _ hzd ⟨z, hzt, rfl⟩

end Close

/-- No later interval is contained in the older trace. -/
theorem exists_new_time {e : PlaneRay} {T a b : ℝ} (hcross : e.noCrossTo T) (hab : a < b)
    (hb : b ≤ T) (hη : ContinuousOn e.η (Icc a b)) : ∃ u ∈ Icc a b, e.η u ∉ e.trace a := by
  have h := (hcross a b hab hb).1
  rw [portion_finiteTrace hab hη] at h
  obtain ⟨_, ⟨u, hu, rfl⟩, hz⟩ := not_subset.1 h
  exact ⟨u, hu, hz⟩

/-- The two switches of an imaginary coordinate at a time. -/
def NoSwitch (f : ℝ → ℝ) (r : ℝ) :=
  ¬ ((∃ᶠ v in 𝓝[<] r, 0 < f v) ∧ ∃ᶠ v in 𝓝[>] r, f v < 0) ∧
  ¬ ((∃ᶠ v in 𝓝[<] r, f v < 0) ∧ ∃ᶠ v in 𝓝[>] r, 0 < f v)

theorem noSwitch_of_side {f : ℝ → ℝ} {r : ℝ}
    (h : (∀ᶠ v in 𝓝 r, 0 ≤ f v) ∨ ∀ᶠ v in 𝓝 r, f v ≤ 0) : NoSwitch f r := by
  rcases h with h | h
  · refine ⟨fun hh => hh.2 ?_, fun hh => hh.1 ?_⟩
    · exact (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => not_lt.2 hv
    · exact (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => not_lt.2 hv
  · refine ⟨fun hh => hh.1 ?_, fun hh => hh.2 ?_⟩
    · exact (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => not_lt.2 hv
    · exact (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => not_lt.2 hv

/-- If the arc `β` lies on one closed side of the arc `α`, straightened by `G`, then `α` does not
switch sides in a chart `F` in which `β` is locally the real axis. -/
theorem no_switch_of_side {α : ℝ → ℂ} {s : ℝ} (hα : ContinuousAt α s) (G F : ℂ ≃ₜ ℂ)
    (h0 : G (α s) = 0) (hG : ∀ᶠ u in 𝓝 s, (G (α u)).im = 0) {B : Set ℂ}
    (hF : ∀ᶠ z in 𝓝 (α s), (F z).im = 0 → z ∈ B)
    (hB : (∀ᶠ z in 𝓝 (α s), z ∈ B → 0 ≤ (G z).im) ∨ ∀ᶠ z in 𝓝 (α s), z ∈ B → (G z).im ≤ 0) :
    NoSwitch (fun u => (F (α u)).im) s := by
  -- the open half-disc on the side away from `B`
  have key : ∃ L : Set ℂ, IsPreconnected L ∧ (∀ z ∈ L, (F z).im ≠ 0) ∧
      ∀ᶠ u in 𝓝 s, α u ∈ closure L := by
    have main (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (h : ∀ᶠ z in 𝓝 (α s), z ∈ B → 0 ≤ σ * (G z).im) :
        ∃ L : Set ℂ, IsPreconnected L ∧ (∀ z ∈ L, (F z).im ≠ 0) ∧
          ∀ᶠ u in 𝓝 s, α u ∈ closure L := by
      have h1 : ∀ᶠ y in 𝓝 (0 : ℂ), (F (G.symm y)).im = 0 → 0 ≤ σ * y.im := by
        have ht : Tendsto G.symm (𝓝 0) (𝓝 (α s)) := by
          have := G.symm.continuous.tendsto (G (α s))
          rwa [G.symm_apply_apply, h0] at this
        filter_upwards [ht.eventually (hF.and h)] with y hy hy0
        have := hy.2 (hy.1 hy0)
        rwa [G.apply_symm_apply] at this
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
      let P : Set ℂ := ball 0 ε ∩ {y | σ * y.im < 0}
      have hPc : Convex ℝ P := by
        refine (convex_ball _ _).inter ?_
        exact convex_halfSpace_lt (IsLinearMap.mk (fun x y => by simp [mul_add])
          (fun c x => by simp; ring)) 0
      refine ⟨G.symm '' P, hPc.isPreconnected.image _ G.symm.continuous.continuousOn, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩ hy0
        exact absurd (hball y hy.1 hy0) (not_le.2 hy.2)
      · have h2 : ∀ᶠ u in 𝓝 s, G (α u) ∈ ball (0 : ℂ) ε := by
          have : Tendsto (fun u => G (α u)) (𝓝 s) (𝓝 0) := by
            rw [← h0]
            exact (G.continuous.continuousAt.comp hα).tendsto
          exact this (ball_mem_nhds _ hε)
        filter_upwards [h2, hG] with u hu hu0
        rw [← G.symm.image_closure]
        refine ⟨G (α u), ?_, G.symm_apply_apply _⟩
        have hlim : Tendsto (fun n : ℕ => G (α u) - (σ / ((n : ℝ) + 1) : ℝ) * Complex.I) atTop
            (𝓝 (G (α u))) := by
          have h3 : Tendsto (fun n : ℕ => σ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h4 := ((Complex.continuous_ofReal.tendsto 0).comp h3).mul_const Complex.I
          simpa using (tendsto_const_nhds (x := G (α u))).sub h4
        refine mem_closure_of_tendsto hlim ?_
        filter_upwards [hlim (isOpen_ball.mem_nhds hu)] with n hn
        refine ⟨hn, ?_⟩
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        change σ * (G (α u) - (σ / ((n : ℝ) + 1) : ℝ) * Complex.I).im < 0
        rw [Complex.sub_im, hu0, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_sub, mul_neg,
          neg_lt_zero, ← mul_div_assoc]
        rcases hσ with rfl | rfl <;> · refine div_pos ?_ hpos; norm_num
    rcases hB with h | h
    · exact main 1 (Or.inl rfl) (h.mono fun z hz hzB => by simpa using hz hzB)
    · exact main (-1) (Or.inr rfl) (h.mono fun z hz hzB => by simpa using hz hzB)
  obtain ⟨L, hL, hL0, hcl⟩ := key
  have hFc : Continuous fun z => (F z).im := Complex.continuous_im.comp F.continuous
  refine noSwitch_of_side ?_
  have hsign : (∀ z ∈ L, 0 ≤ (F z).im) ∨ ∀ z ∈ L, (F z).im ≤ 0 := by
    by_contra! hcon
    obtain ⟨⟨z, hz, hz0⟩, w, hw, hw0⟩ := hcon
    obtain ⟨x, hx, hx0⟩ := hL.intermediate_value hz hw hFc.continuousOn ⟨hz0.le, hw0.le⟩
    exact hL0 x hx hx0
  rcases hsign with h | h
  · exact Or.inl (hcl.mono fun u hu =>
      closure_minimal h (isClosed_le continuous_const hFc) hu)
  · exact Or.inr (hcl.mono fun u hu =>
      closure_minimal h (isClosed_le hFc continuous_const) hu)

end IGBlueprint.Lib.N30_1Fin
