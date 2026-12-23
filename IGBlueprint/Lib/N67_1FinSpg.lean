import IGBlueprint.Lib.N67_1FinSpt

/-!
# Node 67.1: two walks go on together at a common real point

`spot_go`: two walks in exchanged planes which arrive together at a real point, on the same side of their roots and with angles which differ by half a turn, go on
together: along the line, or as flow lines from common restarts (`cross_go`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N65_4Fin (Spot turnAngle)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest diskCodeValid ChartCodeGood openingWord)

variable {K : ℝ} {w : Word} {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {gA gB : HField} {A B S S' : Curve} {k r r' t v y φ φ' : ℝ} {σ : Side} {bA bB : Steps}

theorem side_bot (σ : Side) (y : ℝ) : (𝓝[{x : ℝ | 0 < σ.sign * (x - y)}] y).NeBot := by
  cases σ
  · rw [side_left]; infer_instance
  · rw [side_right]; infer_instance

theorem pointX (h : A.run t = exchange (B.run v)) : A.part t t = (B.part v v).map exchange := by
  have h1 : (B.part v v).map exchange = Curve.ofFun fun s => exchange (B.run (v + (v - v) * s)) := by
    refine N62_7Fin.map_ofFun ?_ ?_
    · exact ((N17_2Window.continuous_run B).comp (by fun_prop)).continuousOn
    · exact (ex_cont.comp ((N17_2Window.continuous_run B).comp (by fun_prop))).continuousOn
  rw [h1]
  unfold Curve.part
  congr 1
  funext s
  simp only [sub_self, zero_mul, add_zero, h]

/-- Two flow lines go on together. -/
theorem flowX (hk : 0 < k) (hC : Loaded k C G Q E) (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hm : MeetX A B t v) (hy : A.run t = realPt y) (hy0 : y ≠ 0) (hS : realPt y ∉ S.trace) (hS' : realPt (-y⁻¹) ∉ S'.trace)
    (hr : 0 < σ.sign * (y - r)) (hr' : 0 < σ.sign * (-y⁻¹ - r')) (hg : Swp k y gA gB) (hch : y ∈ bA.changes ↔ -y⁻¹ ∈ bB.changes)
    {q p : ℝ} (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1)
    (h : ∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = (B.part e v).map exchange ∧ (u = t ∧ e = v ∨ y ∉ bA.changes) ∧
      Restart C k bA gA r S A σ u x q ∧ Restart C k bB gB r' S' B σ e (-x⁻¹) p) : AheadX A B t v := by
  have hrun := meetX_run hm
  obtain ⟨a₀, ha₀, b₀, hb₀, hm⟩ := hm
  have hy' : B.run v = realPt (-y⁻¹) := ex_real' hy0 (hrun.symm.trans hy)
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w => (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have n1 : realPt y ∉ A.run '' Icc 0 a₀ := by
    rintro ⟨s, hs, h1⟩
    have := hA ⟨hs.1, hs.2.trans (ha₀.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ (h1.trans hy.symm)
    linarith [hs.2, ha₀.2]
  have n2 : realPt (-y⁻¹) ∉ B.run '' Icc 0 b₀ := by
    rintro ⟨s, hs, h1⟩
    have := hB ⟨hs.1, hs.2.trans (hb₀.2.le.trans hv.2.le)⟩ ⟨hv.1.le, hv.2.le⟩ (h1.trans hy'.symm)
    linarith [hs.2, hb₀.2]
  have e1 := far_of (N4_1.isCompact_trace S).isClosed hS
  have e2 := far_ex (N4_1.isCompact_trace S').isClosed (y := y) (by rwa [ex_real hy0])
  have e3 := far_of (hcl A a₀) n1
  have e4 := far_ex (hcl B b₀) (y := y) (by rwa [ex_real hy0])
  have e5 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), 0 < σ.sign * (z.re - r) ∧ 0 < σ.sign * (-z.re⁻¹ - r') := by
    have c1 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r)) (y : ℂ) := by fun_prop
    have c2 : ContinuousAt (fun z : ℂ => σ.sign * (-z.re⁻¹ - r')) (y : ℂ) := by
      have c3 : ContinuousAt (fun z : ℂ => z.re⁻¹) (y : ℂ) := Complex.continuous_re.continuousAt.inv₀ (by rwa [Complex.ofReal_re])
      exact continuousAt_const.mul (c3.neg.sub continuousAt_const)
    exact (c1.eventually (lt_mem_nhds hr)).and (c2.eventually (lt_mem_nhds hr'))
  have e6 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), z.re ∈ bA.changes ∨ -z.re⁻¹ ∈ bB.changes → z.re = y := by
    have h1 : ∀ (b : Finset ℝ) (x : ℝ), ((b : Set ℝ) \ {x})ᶜ ∈ 𝓝 x := fun b x =>
      ((b.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
    have c1 : ContinuousAt (fun z : ℂ => z.re) (y : ℂ) := by fun_prop
    have c2 : ContinuousAt (fun z : ℂ => -z.re⁻¹) (y : ℂ) := (Complex.continuous_re.continuousAt.inv₀ (by rwa [Complex.ofReal_re])).neg
    filter_upwards [c1.eventually (h1 bA.changes y), c2.eventually (h1 bB.changes (-y⁻¹))] with z hz hz'
    rintro (h2 | h2)
    · by_contra hn; exact hz ⟨h2, hn⟩
    · by_contra hn; exact hz' ⟨h2, fun h3 => hn (inv_injective (neg_injective h3))⟩
  have e7 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), dist z y < |y| := Metric.ball_mem_nhds _ (abs_pos.2 hy0)
  obtain ⟨ρ', hρ', hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (lt_min hρ' (abs_pos.2 hy0))
  replace hb := fun z hz => hb z (ball_subset_ball (hρ1.le.trans (min_le_left _ _)) hz)
  -- times close to `t`
  have e8 : ∀ᶠ s in 𝓝 t, A.run s ∈ (fun z => pt z) '' ball (y : ℂ) ρ := by
    refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
    rw [hy]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ))
  obtain ⟨δ, hδ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 e8
  obtain ⟨u, hu, e, he, x, hue, hcase, RA, RB⟩ := h (max a₀ (t - δ)) (max_lt ha₀.2 (by linarith))
  refine cross_go hk hC hA hB ht hv ha₀ hb₀ hm hy hρ (hρ1.trans_le (min_le_right _ _)) hg (fun z hz => ?_) (fun w hw => ?_) (fun w hw => ?_)
    ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩ he hue (fun s hs => ?_) (hcase.imp id fun h => ⟨h, fun h1 => h (hch.2 h1)⟩) hq hp RA RB
  · obtain ⟨h1, h2, h3, h4, -⟩ := hb z hz
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · obtain ⟨-, -, -, -, h5, -⟩ := hb w hw
    exact h5
  · obtain ⟨-, -, -, -, -, h6⟩ := hb w hw
    exact h6
  · obtain ⟨z, hz, h1⟩ := hb' s (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := (le_max_right a₀ (t - δ)).trans_lt hu.1
      constructor <;> linarith [hs.1, hs.2])
    exact ⟨z, hz, h1.symm⟩

/-- **Two walks which arrive together at a real point go on together.** -/
theorem spot_go (hK : 0 < K) (hw : w.ordered) (hC : Loaded (dual K) C G Q E)
    (hA : Spot C (dual K) φ (clean (w.outerSteps K)) gA r S A σ t y)
    (hB : Spot C (dual K) φ' (clean ((w.complement K).outerSteps K)) gB r' S' B σ v (-y⁻¹)) (hy0 : y ≠ 0)
    (e : φ - φ' = if 0 < y then π else -π) (hg : Swp (dual K) y gA gB) (hm : MeetX A B t v) : AheadX A B t v := by
  have hk : 0 < dual K := by unfold dual; positivity
  have ht := hA.time
  have hv := hB.time
  have hy' : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
  have hch := (clean_compl hK hw hy0).symm
  have := side_bot σ y
  rcases hA.go with ⟨l1, y₁, hy₁, l2⟩ | ⟨l1, q, hq, l2, l3⟩ <;> rcases hB.go with ⟨m1, y₂, hy₂, m2⟩ | ⟨m1, p, hp, m2, m3⟩
  · -- both go on along the line
    have c1 : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, 0 < σ.sign * (y₁ - x) := by
      have : ContinuousAt (fun x => σ.sign * (y₁ - x)) y := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds hy₁))
    have c2 : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - -y⁻¹)}] (-y⁻¹), 0 < σ.sign * (x - -y⁻¹) ∧ 0 < σ.sign * (y₂ - x) := by
      have : ContinuousAt (fun x => σ.sign * (y₂ - x)) (-y⁻¹) := by fun_prop
      exact eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (this.eventually (lt_mem_nhds hy₂)))
    have c3 : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, 0 < σ.sign * (x - y) ∧ 0 < x * y :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (same_sign hy0))
    obtain ⟨x, ⟨h1, h2, h3⟩, h4, h5⟩ := ((c1.and ((inv_side σ hy0).eventually c2)).and c3).exists
    obtain ⟨q, hq, e1⟩ := l2 x h4 h1.le
    obtain ⟨p, hp, e2⟩ := m2 (-x⁻¹) h2 h3.le
    refine ⟨q, hq, p, hp, ?_⟩
    rw [e1, e2, line_ex (fun h => by rw [h, sub_self, mul_zero] at h4; exact lt_irrefl _ h4) h5]
  · exact (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) (near_rel hK hw hy0 e l1) m1).elim
  · exact (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) m1 (near_rel hK hw hy0 e l1)).elim
  -- both go on as flow lines
  refine flowX hk hC hA.simple hB.simple ht hv hm hA.real hy0 hA.off hB.off hA.side hB.side hg hch hq hp fun a ha => ?_
  have same : (LandsAt A t ∨ LineAt A r t y) → (LandsAt B v ∨ LineAt B r' v (-y⁻¹)) → ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ,
      A.part u t = (B.part e v).map exchange ∧ (u = t ∧ e = v ∨ y ∉ (clean (w.outerSteps K)).changes) ∧
        Restart C (dual K) (clean (w.outerSteps K)) gA r S A σ u x q ∧ Restart C (dual K) (clean ((w.complement K).outerSteps K)) gB r' S' B σ e (-x⁻¹) p :=
    fun h1 h2 => ⟨t, ⟨ha, le_rfl⟩, v, ⟨hv.1, le_rfl⟩, y, pointX (meetX_run hm), Or.inl ⟨rfl, rfl⟩, l2 h1, m2 h2⟩
  rcases hA.arr with hl | hl | hl
  · exact same (Or.inl hl) (Or.inl (landsX hA.simple hB.simple ht.2.le ⟨hv.1.le, hv.2.le⟩ hm hl))
  · refine same (Or.inr hl) ?_
    rcases hB.arr with hl' | hl' | hl'
    · exact Or.inl hl'
    · exact Or.inr hl'
    · exact absurd (accX hB.simple hA.simple ⟨hv.1, hv.2.le⟩ ⟨ht.1, ht.2.le⟩ hm.symm hB.real hy' hl') (line_not_acc hA.simple ht.2.le hl)
  · obtain ⟨h1, a₁, ha₁, h2⟩ := l3 hl
    obtain ⟨-, b₁, hb₁, h4⟩ := m3 (accX hA.simple hB.simple ⟨ht.1, ht.2.le⟩ ⟨hv.1, hv.2.le⟩ hm hA.real hy0 hl)
    obtain ⟨u, hu, e, he, he0, h5, hlu, hle, x, -, hx, hx'⟩ := accX_common hA.simple hB.simple ht.2.le ⟨hv.1, hv.2.le⟩ hm hA.real hy0 hl (max a a₁)
      (max_lt ha ha₁) b₁ hb₁
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩, e, ⟨he0, he.2.le⟩, x, h5, Or.inr h1,
      h2 u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hlu x hx, h4 e he hle _ hx'⟩

end IGBlueprint.Lib.N67_1Fin
