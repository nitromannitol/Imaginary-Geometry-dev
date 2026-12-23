import IGBlueprint.Lib.N14_1FinTrcTrfLowS
import IGBlueprint.Lib.N14_1FinTrcCor

/-!
# Node 11.4, a positive chance above the line `w`: the regions of a test

`Sep Q`: the region `Q.U` of the lower parts and the region `Q.R` of the upper parts meet only in the middle of the box. `sep_ray`, `sep_lft`: both tests have
this property. `low_off`: then two good lower parts with the same crossing are met by the good upper paths in the same points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPos
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcCor
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinTrcInn

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ : ℝ} {G : EndBox} {Q : Tst}

/-- The middle of the box. -/
def mid (E : EndBox) : Region := E.F '' {z ∈ EndBox.frame | |z.im| ≤ 2}

/-- The two regions meet only in the middle of the box. -/
def Sep (Q : Tst) : Prop := ∀ p ∈ Q.U, p ∈ Q.R → p ∈ mid Q.E

theorem sep_ray (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) : Sep (rayT a θ) := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_four
  rintro p (h2 | ⟨ζ, hζ, rfl⟩) (h3 | ⟨ξ, hξ, e⟩)
  · exact (high_low_false (by linarith) h3 h2).elim
  · subst e
    have h4 := N10_9Fin.low_log.1 h2
    linarith [hξ.1]
  · have h4 := N10_9Fin.high_log.1 h3
    linarith [hζ.1]
  · have a1 := abs_lt.1 hζ.2
    have a2 := abs_lt.1 hξ.2
    have e' : ξ = ζ := exp_inj (by linarith) (by linarith) (by linarith) (by linarith) (OnePoint.coe_injective e)
    subst e'
    linarith [hζ.1, hξ.1]

/-- A point of an open set can be moved off `0` and `∞`. -/
theorem to_log {O : Set Sph} (hO : IsOpen O) {p : Sph} (hp : p ∈ O) : ∃ ζ : ℂ, logPoint ζ ∈ O := by
  have h1 : ¬ O ⊆ {pt 0, pole} := fun h => by
    have h2 : (pt ⁻¹' O) ⊆ {0} := fun z hz => by
      rcases h hz with h3 | h3
      · exact OnePoint.coe_injective h3
      · exact absurd h3 (OnePoint.coe_ne_infty z)
    obtain ⟨_, hq, ⟨z, rfl⟩⟩ := mem_closure_iff.1 (OnePoint.denseRange_coe p) _ hO hp
    have h4 := (hO.preimage OnePoint.continuous_coe).mem_nhds hq
    have h5 : {(0 : ℂ)} ∈ 𝓝 z := mem_of_superset h4 h2
    have h6 : z ∈ interior {(0 : ℂ)} := mem_interior_iff_mem_nhds.2 h5
    rw [interior_singleton] at h6
    exact h6
  obtain ⟨q, hq, hn⟩ := not_subset.1 h1
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hn.2
  refine ⟨Complex.log z, ?_⟩
  have e : logPoint (Complex.log z) = pt z := by
    show pt _ = pt z
    rw [Complex.exp_log fun h => hn.1 (by rw [h]; rfl)]
  rw [e]; exact hq

theorem sep_lft {e : End} {γ : Curve} (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) (hγ : ModelIn a θ γ) (hG : Fits a θ G (turn e γ)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → Sep (lftT a σ (turn e γ) G) := by
  obtain ⟨σ₁, s1, hS⟩ := slices a θ ha h0 h1 e γ hγ G hG
  have hs := (arm_turn hγ.toModel e).simple
  set Γ := turn e γ
  obtain ⟨c0, c2, hc, h02, -⟩ := model_cross hG hs
  have hrun := (N17_2Window.continuous_run Γ).continuousOn (s := I)
  have i0 : c0 ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  have i2 : c2 ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  obtain ⟨-, -, tv, tw, -⟩ := hc.pieces hG.valid hrun le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at tv tw
  have t1 : (G.toV Γ).trace = Γ.run '' Icc 0 c0 := by rw [tv, seg_trace hrun I0 i0, uIcc_of_le i0.1]
  have t2 : (G.fromW Γ).trace = Γ.run '' Icc c2 1 := by rw [tw, seg_trace hrun i2 I1, uIcc_of_le i2.2]
  have cp : ∀ α β : ℝ, IsCompact (Γ.run '' Icc α β) := fun α β => isCompact_Icc.image (N17_2Window.continuous_run Γ)
  have hne : c0 ≠ c2 := by
    rintro rfl
    obtain ⟨z, hz, e1⟩ := hc.v
    obtain ⟨z', hz', e2⟩ := hc.w
    have := hG.valid.2.1 hz.1 hz'.1 (e1.trans e2.symm)
    have a1 := hz.2; have a2 := hz'.2
    rw [this, a2] at a1; norm_num at a1
  obtain ⟨ρ, r1, g1⟩ := gap (cp 0 c0) (cp c2 1).isClosed (disjoint_left.2 (by
    rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', e1⟩
    have := hs ⟨i2.1.trans hr'.1, hr'.2⟩ ⟨hr.1, hr.2.trans i0.2⟩ e1
    exact hne (le_antisymm h02 (by linarith [hr.2, hr'.1]))))
  refine ⟨min σ₁ (ρ / 2), lt_min s1 (half_pos r1), fun σ i0 i1 p hp hq => ?_⟩
  have area : ∀ {q : Sph}, q ∈ G.area → ∀ {ℓ : ℝ}, a / 4 ≤ ℓ → ¬ high ℓ q ∧ ¬ low (-ℓ) q := fun hq ℓ hℓ =>
    ⟨fun h2 => (hG.low hq).1 (N10_8Fin.high_mono (by linarith) h2), fun h2 => (hG.low hq).2 (N10_8Fin.low_mono (by linarith) h2)⟩
  have box : ∀ {q : Sph}, q ∈ tipZone G ∪ topZone G → q ∈ mid G := by
    rintro q (h2 | h2)
    · obtain ⟨z, hz, rfl⟩ := interior_subset h2
      exact ⟨z, ⟨hz.1, hz.2.2.2.trans (by norm_num)⟩, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := interior_subset h2
      exact ⟨z, ⟨hz.1, hz.2.2.2.trans (by norm_num)⟩, rfl⟩
  have wide : ∀ {c : Curve} {q : Sph}, q ∈ nbr σ c → q ∈ nbr σ₁ c := fun ⟨p, hp, hd⟩ => ⟨p, hp, hd.trans_le (i1.trans (min_le_left _ _))⟩
  rcases hp with (h2 | h2) | h2
  · rcases hq with h3 | h3 | h3
    · exact (high_low_false (by linarith) h3 h2).elim
    · obtain ⟨ζ, h4, h5⟩ := to_log ((N14_1.isOpen_low (-(17 * a / 16))).inter (isOpen_nbr σ (G.fromW Γ))) ⟨h2, h3⟩
      exact absurd (wide h5) ((hS ζ).2 (N10_9Fin.low_log.1 h4).le).2
    · exact box (.inr h3)
  · rcases hq with h3 | h3 | h3
    · obtain ⟨ζ, h4, h5⟩ := to_log ((N14_1.isOpen_high (3 * a)).inter (isOpen_nbr σ (G.toV Γ))) ⟨h3, h2⟩
      exact absurd (wide h5) ((hS ζ).1 (by linarith [N10_9Fin.high_log.1 h4]))
    · exfalso
      obtain ⟨x, hx, dx⟩ := h2
      obtain ⟨y, hy, dy⟩ := h3
      rw [t1] at hx
      rw [t2] at hy
      refine g1 x hx y ?_ hy
      have d1 := (CurveBorel.dist_le_sdist x p).trans_lt dx
      have d2 := (CurveBorel.dist_le_sdist y p).trans_lt dy
      have := dist_triangle_right x y p
      linarith [min_le_right σ₁ (ρ / 2)]
    · exact box (.inr h3)
  · exact box (.inl h2)

/-- The part of the region in which the good upper paths run. -/
def Gd (Q : Tst) : Region := Q.R \ (Q.E.v ∪ Q.E.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2})

theorem gd_open (hQ : Q.ok) : IsOpen (Gd Q) := by
  have fc : IsClosed EndBox.frame := frame_compact.isClosed
  have h1 : IsClosed {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2} :=
    fc.inter ((isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have h2 : {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2} ⊆ EndBox.frame := fun z hz => hz.1
  exact hQ.opR.sdiff ((v_closed hQ.box).union ((frame_compact.of_isClosed_subset h1 h2).image_of_continuousOn (hQ.box.1.mono h2)).isClosed)

theorem upp_iff {u : Curve} : UppG Q u ↔ u.start ∈ Q.E.w ∧ u.trace ⊆ Gd Q := by
  constructor
  · intro h
    exact ⟨h.inn.1, fun p hp => ⟨h.rcd hp, fun h1 => h1.elim (disjoint_left.1 h.off hp) (disjoint_left.1 h.inn.2 hp)⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, disjoint_left.2 fun p hp h3 => (h2 hp).2 (.inr h3)⟩, disjoint_left.2 fun p hp h3 => (h2 hp).2 (.inl h3), fun p hp => (h2 hp).1⟩

/-- A lower part is its exterior part and its crossing. -/
theorem low_split (hQ : Q.ok) (ℓ : Curve) : ℓ.trace = (pre Q.E ℓ).trace ∪ (crs Q.E ℓ).trace := by
  obtain ⟨x, hx, -, -, e, e'⟩ := through_seg ℓ.rev (v_closed hQ.box)
  have h1 : (pre Q.E ℓ).trace = ℓ.rev.run '' Icc x 1 := by
    rw [pre_eq hQ, N14_1.trace_rev_eq, e', seg_trace (run_cont _) hx I1, uIcc_of_le hx.2]
  have h2 : (crs Q.E ℓ).trace = ℓ.rev.run '' Icc 0 x := by
    unfold crs
    rw [N14_1.trace_rev_eq, e, seg_trace (run_cont _) I0 hx, uIcc_of_le hx.1]
  rw [h1, h2, union_comm, ← image_union, Icc_union_Icc_eq_Icc hx.1 hx.2, ← N14_1.trace_rev_eq]
  rfl

/-- **A point of the good region on a lower part is on its crossing.** -/
theorem low_off (hQ : Q.ok) (hS : Sep Q) {ℓ : Curve} (h : LowG Q ℓ) {p : Sph} (hp : p ∈ ℓ.trace) (hg : p ∈ Gd Q) : p ∈ (crs Q.E ℓ).trace := by
  rw [low_split hQ] at hp
  refine hp.resolve_left fun h1 => ?_
  obtain ⟨z, hz, rfl⟩ := hS p (h.out h1) hg.1
  rcases le_total z.re (1 / 2) with h2 | h2
  · exact hg.2 (.inr ⟨z, ⟨hz.1, by linarith, hz.2⟩, rfl⟩)
  · exact disjoint_left.1 h.ext.2 h1 ⟨z, ⟨hz.1, h2, hz.2⟩, rfl⟩

end IGBlueprint.Lib.N14_1FinTrcPos
