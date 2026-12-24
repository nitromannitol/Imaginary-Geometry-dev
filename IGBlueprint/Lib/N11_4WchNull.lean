import IGBlueprint.Lib.N11_4WchTst
import IGBlueprint.Lib.N14_1FinTrcFwdGte
import IGBlueprint.Lib.N14_1FinTrcLfiCst

/-!
# Node 11.4, `WallChange`: null sets of two chords which agree near the start

`Near.null`: a set of paths up to the first visit of `V`, inside the region of `d`, which `d'` does not charge is not charged by `d`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N11_4Wch
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht ext)

attribute [-instance] curveTopology

variable {d d' : ChordData} {φ : SphereMap} {ℓ k : ℝ}

/-- The ends of the cuts. -/
theorem Near.ends (n : Near d d' φ ℓ) : ∃ a ∈ Ioo (-ℓ) 0, ∃ b ∈ Ioo 0 ℓ, (∀ x ∈ Icc 0 b, d.f (realPt x) ≠ d.f (realPt a)) ∧
    (∀ x ∈ Ioo a 0, d.f (realPt x) ≠ d.f (realPt a)) ∧ ∀ x ∈ Ioo 0 b, d.f (realPt x) ≠ d.f (realPt b) := by
  have hℓ := n.pos
  have fc : Continuous fun x : ℝ => d.f (realPt x) :=
    n.good.2.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_closed
  have f0 : ∀ x : ℝ, d.f (realPt x) = d.f (realPt 0) → x = 0 := fun x hx =>
    real_inj ((n.tip _ (real_closed x) (by rw [zero_real]; exact hx)).trans zero_real)
  have lev : ∀ p, IsClosed {x : ℝ | d.f (realPt x) = p} := fun p => isClosed_eq fc continuous_const
  obtain ⟨a, ⟨ha, ha1⟩, ha2⟩ := ((isCompact_Icc (a := -(ℓ/2)) (b := 0)).inter_right (lev (d.f (realPt (-(ℓ/2)))))).exists_isGreatest
    ⟨-(ℓ/2), ⟨⟨le_rfl, by linarith⟩, rfl⟩⟩
  have ha1 : d.f (realPt a) = d.f (realPt (-(ℓ/2))) := ha1
  have a0 : a < 0 := lt_of_le_of_ne ha.2 fun e => by
    rw [e] at ha1; have := f0 _ ha1.symm; linarith
  obtain ⟨c, hc, h1⟩ : ∃ c ∈ Ioo 0 ℓ, ∀ x ∈ Icc 0 c, d.f (realPt x) ≠ d.f (realPt a) := by
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), d.f (realPt x) ∈ ({d.f (realPt a)} : Set Sph)ᶜ :=
      fc.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds fun e => a0.ne (f0 a (Eq.symm e)))
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    have h4 := lt_min hδ hℓ
    refine ⟨min δ ℓ / 2, ⟨by linarith, by linarith [min_le_right δ ℓ]⟩, fun x hx => h3 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2, min_le_left δ ℓ]
  obtain ⟨b, ⟨hb, hb1⟩, hb2⟩ := ((isCompact_Icc (a := 0) (b := c)).inter_right (lev (d.f (realPt c)))).exists_isLeast
    ⟨c, ⟨⟨hc.1.le, le_rfl⟩, rfl⟩⟩
  have hb1 : d.f (realPt b) = d.f (realPt c) := hb1
  have b0 : 0 < b := lt_of_le_of_ne hb.1 fun e => by
    rw [← e] at hb1; have := f0 _ hb1.symm; linarith [hc.1]
  refine ⟨a, ⟨by linarith [ha.1], a0⟩, b, ⟨b0, hb.2.trans_lt hc.2⟩, fun x hx => h1 x ⟨hx.1, hx.2.trans hb.2⟩, fun x hx e => ?_, fun x hx e => ?_⟩
  · exact not_le.2 hx.1 (ha2 ⟨⟨ha.1.trans hx.1.le, hx.2.le⟩, e.trans ha1⟩)
  · exact not_le.2 hx.2 (hb2 ⟨⟨hx.1.le, hx.2.le.trans hb.2⟩, e.trans hb1⟩)

/-- **Null sets.** -/
theorem Near.null (n : Near d d' φ ℓ) (hk : ordinary k) {V : Set Sph} (hV : IsClosed V) {G : Set Curve} (hG : MeasurableSet G)
    (h0 : d'.law k {c | c.through V ∈ G} = 0) :
    d.law k {c | c.through V ∈ G ∧ (c.through V).finish ∈ V ∧ (c.through V).trace ⊆ insert d.launch d.region} = 0 := by
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := n.ends
  set t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with ht
  have t0 : ∀ m, 0 < t m := fun m => by positivity
  have tl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the closed sets off the cuts
  have rc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have dc : ContinuousOn d.f (closure half) := n.good.2.1.2
  have hrc : ∀ m, Continuous fun x : ℝ => d.f (emb (t m) a b (realPt x)) := fun m =>
    have E1 := emb_cht (t0 m) ha.2 hb.1
    (dc.comp E1.cont E1.maps).comp_continuous rc real_closed
  set C : ℕ → ℕ → Set Sph := fun m j => {p | ∀ x ∈ Icc (-1 : ℝ) 1, t j ≤ sdist (d.f (emb (t m) a b (realPt x))) p} with hC
  have cC : ∀ m j, IsClosed (C m j) := fun m j => by
    have : C m j = ⋂ x ∈ Icc (-1 : ℝ) 1, {p | t j ≤ sdist (d.f (emb (t m) a b (realPt x))) p} := by ext p; simp [hC]
    rw [this]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const (N12_2Fin.sdist_cont _)
  have hCQ : ∀ m j, ∀ x : ℝ, |x| ≤ 1 → d.f (emb (t m) a b (realPt x)) ∉ C m j := fun m j x hx hp => by
    have := hp x (abs_le.1 hx)
    rw [CurveBorel.sdist_self] at this; exact not_lt.2 this (t0 j)
  -- each piece is a null set
  have hnull : ∀ m j, d.law k {c | c.through V ∈ {c | c ∈ G ∧ c.finish ∈ V ∧ c.trace ⊆ C m j}} = 0 := fun m j => by
    obtain ⟨N, B, E, B₁, ρ, u, U, v, hB, hcut, hu⟩ := n.cut (t0 m) ha hb h1 h2 h3 (cC m j) (hCQ m j)
    obtain ⟨M, hM, hL⟩ := cutLU hk N B E B₁ ρ hB
    have mA : MeasurableSet {c : Curve | c ∈ G ∧ c.finish ∈ V ∧ c.trace ⊆ C m j} :=
      hG.inter ((N1_1.measurable_run 1 hV.measurableSet).inter (N11_1Rep.meas_sub (cC m j)))
    have h4 := hL d d' _ _ _ u U v _ hcut V hV _ mA fun c hc => ⟨hc.2.1, fun p hp => hu p (hc.2.2 hp)⟩
    have h5 : d'.law k {c | c.through V ∈ {c | c ∈ G ∧ c.finish ∈ V ∧ c.trace ⊆ C m j}} = 0 :=
      measure_mono_null (fun c hc => hc.1) h0
    rw [h5, mul_zero] at h4
    exact le_antisymm h4 zero_le
  refine measure_mono_null ?_ (measure_iUnion_null fun m => measure_iUnion_null fun j => hnull m j)
  rintro c ⟨c1, c2, c3⟩
  set z := c.through V
  have cz : IsClosed z.trace := (N4_1.isCompact_trace z).isClosed
  -- the trace in the half plane
  set D : Set Sph := closure half ∩ d.f ⁻¹' z.trace with hD
  have cD : IsClosed D := dc.preimage_isClosed_of_isClosed isClosed_closure cz
  have D0 : ∀ x : ℝ, realPt x ∈ D → x = 0 := fun x hx => by
    rcases c3 hx.2 with h4 | h4
    · exact real_inj ((n.tip _ hx.1 h4).trans zero_real)
    · exact absurd h4 (n.real_off x)
  have Dp : pole ∉ D := fun hx => by
    rcases c3 hx.2 with h4 | h4
    · exact OnePoint.coe_ne_infty _ (n.tip _ hx.1 h4).symm
    · exact n.top h4
  obtain ⟨δ, hδ, h4⟩ := emb_off ha.2 hb.1 cD D0 Dp
  obtain ⟨m, hm⟩ := (tl.eventually (gt_mem_nhds hδ)).exists
  have h5 : Disjoint ((fun x : ℝ => d.f (emb (t m) a b (realPt x))) '' Icc (-1) 1) z.trace := disjoint_left.2 (by
    rintro _ ⟨x, hx, rfl⟩ h6
    exact h4 _ (t0 m) hm x (abs_le.2 hx) ⟨(emb_cht (t0 m) ha.2 hb.1).maps (real_closed x), h6⟩)
  obtain ⟨ρ, hρ, h6⟩ := N14_1FinTrcLfi.gap (isCompact_Icc.image (hrc m)) cz h5
  obtain ⟨j, hj⟩ := (tl.eventually (gt_mem_nhds hρ)).exists
  refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨j, c1, c2, fun p hp x hx => ?_⟩⟩
  by_contra h7
  exact h6 _ ⟨x, hx, rfl⟩ p ((not_le.1 h7).trans hj) hp

end IGBlueprint.Lib.N11_4Wch
