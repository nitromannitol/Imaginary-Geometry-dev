import IGBlueprint.Lib.PrintedP1SameChart
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N27_5BankRay

/-!
# A chart of the exterior at a far boundary arc

Let the trace at time `s` leave the closed disc of radius `r` about `z1`. Then an arc of the unit
circle is mapped by the exterior map into the trace, away from that disc, away from a given finite
set, and a half disc at the arc lands in the unbounded component of the complement of the trace
and of the disc together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedIV.Same

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3
open scoped Classical

theorem isCompact_trace_cont {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (s : ℝ) : IsCompact (e.trace s) := by
  have h := isCompact_closure_trace (e := e) ⟨hc, h0⟩ s
  rwa [(isClosed_trace e s h0 hc.continuousOn).closure_eq] at h

theorem isOpen_exterior_of {e : PlaneRay} {s : ℝ}
    (hr : reciprocalDisk (e.trace s) s (e.inv s)) : IsOpen (e.exterior s) :=
  (planePart (unboundedComp (e.trace s)) hr.1.1.2.1.1).isOpen

/-- A point near an exterior point, off the trace, is in the exterior. -/
theorem mem_exterior_of_closure {e : PlaneRay} {s : ℝ} (hK : IsClosed (e.trace s)) {y : ℂ}
    (hy : y ∈ closure (e.exterior s)) (hyK : y ∉ e.trace s) : y ∈ e.exterior s := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hK.isOpen_compl y hyK
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.1 hy ρ hρ
  have hzB : z ∈ ball y ρ := by rwa [mem_ball, dist_comm]
  have hS : IsPreconnected (pt '' ball y ρ) :=
    (convex_ball y ρ).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hSK : pt '' ball y ρ ⊆ (pt '' e.trace s)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hsub ha (pt_injective hab ▸ hb)
  have h1 := hS.subset_connectedComponentIn (mem_image_of_mem pt hzB) hSK
  have h2 : pt z ∈ connectedComponentIn (pt '' e.trace s)ᶜ pole := hz
  rw [← connectedComponentIn_eq h2] at h1
  exact h1 (mem_image_of_mem pt (mem_ball_self hρ))

/-- **The chart at a far arc.** -/
theorem exists_far_chart (e : PlaneRay) (s : ℝ) (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hr : reciprocalDisk (e.trace s) s (e.inv s))
    (z1 : ℂ) (r : ℝ) (hr0 : 0 ≤ r) (hfar : ∃ z ∈ e.trace s, r < ‖z - z1‖)
    (U : Set ℂ) (hU : IsOpen U) (hKU : e.trace s ⊆ U) (B : Set ℂ) (hB : B.Finite) :
    ∃ (i : ℚ × ℚ) (n k : ℕ), (0 : ℝ) < i.2 ∧ (i.2 : ℝ) < 1 ∧
      closedBall (TopologicalSpace.denseSeq ℂ n) (1 / ((k : ℝ) + 1)) ⊆ U ∧
      Disjoint (closedBall (TopologicalSpace.denseSeq ℂ n) (1 / ((k : ℝ) + 1)))
        (closedBall z1 r) ∧
      (∀ w ∈ halfDisk 1, chart (e.inv s) (cay i w) ∈
        closedBall (TopologicalSpace.denseSeq ℂ n) (1 / ((k : ℝ) + 1))) ∧
      (∀ K' : Set ℂ, e.trace s ⊆ K' → K' ⊆ e.trace s ∪ closedBall z1 r →
        ∀ w ∈ halfDisk 1, pt (chart (e.inv s) (cay i w)) ∈ unboundedComp K') ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1,
        Tendsto (fun w => chart (e.inv s) (cay i w)) (𝓝[halfDisk 1] (x : ℂ))
          (𝓝 (chart (e.inv s) (cay i x))) ∧
        chart (e.inv s) (cay i x) ∈ e.trace s ∧ chart (e.inv s) (cay i x) ∉ B ∧
        r < ‖chart (e.inv s) (cay i x) - z1‖ := by
  set K := e.trace s with hKdef
  have hK : IsCompact K := isCompact_trace_cont hc h0 s
  obtain ⟨zs, hzs, hmax⟩ := hK.exists_isMaxOn ⟨0, mem_insert _ _⟩
    (f := fun z => ‖z - z1‖) (by fun_prop)
  set d : ℝ := ‖zs - z1‖ with hd
  have hrd : r < d := by
    obtain ⟨z, hz, hzr⟩ := hfar
    exact hzr.trans_le (hmax hz)
  have hd0 : 0 < d := hr0.trans_lt hrd
  -- the ray beyond the far point
  set R : Set ℂ := (fun l : ℝ => z1 + (l : ℂ) * (zs - z1)) '' Ioi 1 with hR
  have hRn : ∀ y ∈ R, d < ‖y - z1‖ := by
    rintro _ ⟨l, hl, rfl⟩
    have hl1 : 1 < l := hl
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (one_pos.trans hl1), ← hd]
    exact lt_mul_of_one_lt_left hd0 hl1
  have hRK : R ⊆ Kᶜ := fun y hy hyK => (lt_irrefl d) ((hRn y hy).trans_le (hmax hyK))
  have hRc : IsPreconnected R :=
    isPreconnected_Ioi.image _ (by fun_prop : Continuous
      (fun l : ℝ => z1 + (l : ℂ) * (zs - z1))).continuousOn
  have hRub : ¬ Bornology.IsBounded R := by
    intro h
    obtain ⟨M, hM⟩ := h.exists_norm_le
    set l : ℝ := max 2 ((M + ‖z1‖) / d + 1) with hl
    have hl1 : 1 < l := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have h1 := hM _ (mem_image_of_mem (fun l : ℝ => z1 + (l : ℂ) * (zs - z1)) (mem_Ioi.2 hl1))
    have h2 : l * d ≤ M + ‖z1‖ := by
      have := norm_sub_le (z1 + (l : ℂ) * (zs - z1)) z1
      rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos (one_pos.trans hl1), ← hd] at this
      linarith
    have h3 : (M + ‖z1‖) / d < l := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ hd0] at h3
    linarith
  set y : ℕ → ℂ := fun m => z1 + ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (zs - z1) with hy
  have hyR : ∀ m, y m ∈ R := fun m =>
    ⟨1 + 1 / ((m : ℝ) + 1), by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      show (1 : ℝ) < _
      linarith, rfl⟩
  have hylim : Tendsto y atTop (𝓝 zs) := by
    have h1 : Tendsto (fun m : ℕ => ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝 ((1 + 0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have h2 := (h1.mul_const (zs - z1)).const_add z1
    have e1 : z1 + ((1 + 0 : ℝ) : ℂ) * (zs - z1) = zs := by push_cast; ring
    rw [e1] at h2
    exact h2
  have hRext : R ⊆ e.exterior s := by
    intro z hz
    refine IGBlueprint.Lib.N27_5.mem_unboundedComp_of_unbounded fun h => hRub (h.subset ?_)
    exact hRc.subset_connectedComponentIn hz hRK
  have hyext : ∀ m, y m ∈ e.exterior s := fun m => hRext (hyR m)
  set w : ℕ → ℂ := fun m => e.jCoord s (y m) with hw
  have hwp : ∀ m, w m ∈ (puncDisc : Set ℂ) := fun m => jCoord_mem hr (hyext m)
  obtain ⟨ζ, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (fun m => ball_subset_closedBall (hwp m).1)
  have hzsext : zs ∉ e.exterior s := fun h => by
    exact (connectedComponentIn_subset _ _ (h : pt zs ∈ unboundedComp K)) (mem_image_of_mem pt hzs)
  have hclus := IGBlueprint.Lib.N27_5.coord_cluster (e := e) (u := s) hr (l := atTop)
    (F := w ∘ φ) (z := y ∘ φ) (y := zs) (ζ := ζ)
    (Eventually.of_forall fun m => hyext _) (Eventually.of_forall fun m => rfl) hlim
    (hylim.comp hφ.tendsto_atTop) hzsext
  obtain ⟨hζ1, hζv⟩ := hclus
  -- continuity of the chart near `ζ`
  have hcl : ∀ v ∈ closedBall (0 : ℂ) 1, pt v ∈ closure disc := fun v hv =>
    IGBlueprint.Lib.ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt hv)
  set ε : ℝ := (d - r) / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]; linarith
  obtain ⟨ε₁, hε₁, hε₁U⟩ := Metric.isOpen_iff.1 hU zs (hKU hzs)
  set ε₂ : ℝ := min ε ε₁ with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε0 hε₁
  have hfc : ContinuousOn (fun v => e.inv s (pt v)) (closedBall (0 : ℂ) 1) :=
    hr.1.2.comp OnePoint.continuous_coe.continuousOn hcl
  have hζc : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ1.le
  have hN : {v | e.inv s (pt v) ∈ pt '' ball zs ε₂} ∈ 𝓝[closedBall (0 : ℂ) 1] ζ := by
    refine hfc ζ hζc ?_
    show pt '' ball zs ε₂ ∈ 𝓝 (e.inv s (pt ζ))
    rw [show e.inv s (pt ζ) = pt zs from hζv]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem pt (mem_ball_self hε₂0))
  obtain ⟨δ₀, hδ₀, hδ₀N⟩ := Metric.mem_nhdsWithin_iff.1 hN
  set δ : ℝ := min δ₀ (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by norm_num)
  set W : Set ℂ := closedBall (0 : ℂ) 1 ∩ ball ζ δ with hW
  have hval : ∀ v ∈ W, e.inv s (pt v) = pt (chart (e.inv s) v) ∧
      chart (e.inv s) v ∈ ball zs ε₂ := by
    intro v hv
    obtain ⟨a, ha, hav⟩ := hδ₀N ⟨ball_subset_ball (min_le_left _ _) hv.2, hv.1⟩
    have : chart (e.inv s) v = a := by
      rw [chart, ← hav, value_pt]
    exact ⟨by rw [this, hav], by rw [this]; exact ha⟩
  have hGc : ContinuousOn (chart (e.inv s)) W := by
    intro v hv
    have h1 : Tendsto (fun v => e.inv s (pt v)) (𝓝[W] v) (𝓝 (pt (chart (e.inv s) v))) := by
      rw [← (hval v hv).1]
      exact (hfc v hv.1).mono inter_subset_left
    have h2 : ContinuousAt value (pt (chart (e.inv s) v)) :=
      OnePoint.continuousAt_coe.2 continuousAt_id
    exact h2.tendsto.comp h1
  have hint : ∀ v ∈ ball (0 : ℂ) 1 ∩ ball ζ δ, v ∈ (puncDisc : Set ℂ) := by
    intro v hv
    refine ⟨hv.1, fun h => ?_⟩
    have h1 : dist v ζ < δ := hv.2
    rw [show v = 0 from h, dist_zero_left, hζ1] at h1
    exact absurd (h1.trans_le (min_le_right _ _)) (by norm_num)
  have hGext : ∀ v ∈ ball (0 : ℂ) 1 ∩ ball ζ δ, chart (e.inv s) v ∈ e.exterior s := fun v hv =>
    (isConformalBijection_chart hr).2.mapsTo (hint v hv)
  have hGK : ∀ v ∈ W, ‖v‖ = 1 → chart (e.inv s) v ∈ K := by
    intro v hv hv1
    set c : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2) with hcdef
    have hc01 : ∀ m, 0 ≤ c m ∧ c m < 1 := by
      intro m
      have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have h2 : 1 / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      simp only [hcdef]
      constructor <;> linarith
    have hclim : Tendsto c atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun m => ?_
        simp only [Function.comp_apply]
        push_cast
        ring
      simpa only [sub_zero] using h1.const_sub 1
    have hvlim : Tendsto (fun m => (c m : ℂ) * v) atTop (𝓝 v) := by
      have h1 := ((continuous_ofReal.tendsto _).comp hclim).mul_const v
      rwa [ofReal_one, one_mul] at h1
    have hvb : ∀ m, (c m : ℂ) * v ∈ ball (0 : ℂ) 1 := by
      intro m
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hc01 m).1,
        hv1, mul_one]
      exact (hc01 m).2
    have hve : ∀ᶠ m in atTop, (c m : ℂ) * v ∈ ball (0 : ℂ) 1 ∩ ball ζ δ :=
      (hvlim.eventually (isOpen_ball.mem_nhds hv.2)).mono fun m hm => ⟨hvb m, hm⟩
    have hvW : Tendsto (fun m => (c m : ℂ) * v) atTop (𝓝[W] v) :=
      tendsto_nhdsWithin_iff.2 ⟨hvlim,
        hve.mono fun m hm => ⟨ball_subset_closedBall hm.1, hm.2⟩⟩
    have hG1 : Tendsto (fun m => chart (e.inv s) ((c m : ℂ) * v)) atTop
        (𝓝 (chart (e.inv s) v)) := (hGc v hv).tendsto.comp hvW
    by_contra hnot
    have hmem : chart (e.inv s) v ∈ closure (e.exterior s) :=
      mem_closure_of_tendsto hG1 (hve.mono fun m hm => hGext _ hm)
    have hex := mem_exterior_of_closure (isClosed_trace e s h0 hc.continuousOn) hmem hnot
    have hj : ContinuousAt (e.jCoord s) (chart (e.inv s) v) :=
      ((differentiableOn_jCoord hr).differentiableAt
        ((isOpen_exterior_of hr).mem_nhds hex)).continuousAt
    have h1 : Tendsto (fun m => (c m : ℂ) * v) atTop (𝓝 (e.jCoord s (chart (e.inv s) v))) :=
      (hj.tendsto.comp hG1).congr' (hve.mono fun m hm => jCoord_chart hr (hint _ hm))
    have h2 := tendsto_nhds_unique hvlim h1
    have h3 := (jCoord_mem hr hex).1
    rw [← h2, mem_ball_zero_iff, hv1] at h3
    exact lt_irrefl _ h3
  -- a point of the arc whose value is not in `B`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, cis θ = ζ := by
    refine ⟨ζ.arg, ?_⟩
    have := norm_mul_exp_arg_mul_I ζ
    rw [hζ1, ofReal_one, one_mul] at this
    exact this
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have hcis1 : ∀ t, ‖cis t‖ = 1 := fun t => by
    unfold cis
    exact norm_exp_ofReal_mul_I t
  obtain ⟨β, hβ, hβsub⟩ := Metric.mem_nhds_iff.1
    (show cis ⁻¹' ball ζ δ ∈ 𝓝 θ from
      hcis.continuousAt.preimage_mem_nhds (by rw [hθ]; exact ball_mem_nhds _ hδ0))
  have harcW : ∀ t ∈ Ioo (θ - β) (θ + β), cis t ∈ W := by
    intro t ht
    refine ⟨mem_closedBall_zero_iff.2 (hcis1 t).le, hβsub ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ht
  obtain ⟨t, ht, htB⟩ : ∃ t ∈ Ioo (θ - β) (θ + β), chart (e.inv s) (cis t) ∉ B := by
    by_contra h
    push Not at h
    set g : ℝ → ℂ := fun t => chart (e.inv s) (cis t) with hg
    have hgc : ContinuousOn g (Ioo (θ - β) (θ + β)) :=
      hGc.comp hcis.continuousOn harcW
    have hsub : (g '' Ioo (θ - β) (θ + β)).Subsingleton := by
      rcases (g '' Ioo (θ - β) (θ + β)).subsingleton_or_nontrivial with h1 | h1
      · exact h1
      · exact absurd (hB.subset (image_subset_iff.2 h))
          ((isPreconnected_Ioo.image _ hgc).infinite_of_nontrivial h1)
    have hθm : θ ∈ Ioo (θ - β) (θ + β) := ⟨by linarith, by linarith⟩
    refine IGBlueprint.Lib.ArcNonconstancy.not_const_on_arc hr.1
      (show θ - β < θ + β by linarith) (pt (g θ)) fun t ht => ?_
    have h1 : g t = g θ := hsub (mem_image_of_mem g ht) (mem_image_of_mem g hθm)
    show e.inv s (pt (cis t)) = pt (g θ)
    rw [(hval _ (harcW t ht)).1]
    exact congrArg pt h1
  set v0 : ℂ := cis t with hv0
  set y0 : ℂ := chart (e.inv s) v0 with hy0
  have hv0W : v0 ∈ W := harcW t ht
  have hy0b : y0 ∈ ball zs ε₂ := (hval v0 hv0W).2
  have hfarb : ∀ a ∈ ball zs ε₂, r < ‖a - z1‖ := by
    intro a ha
    have h1 : ‖zs - a‖ < ε := by
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_lt_of_le ha (min_le_left _ _)
    have h2 := norm_sub_le_norm_sub_add_norm_sub zs a z1
    rw [← hd] at h2
    have : ε = (d - r) / 2 := hε
    linarith
  have hUa : ball zs ε₂ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hε₁U
  -- a rational disc about `y0`
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1
    (isOpen_ball.inter (Metric.isClosed_closedBall (x := z1) (ε := r)).isOpen_compl) y0
    (show y0 ∈ ball zs ε₂ ∩ (closedBall z1 r)ᶜ from
      ⟨hy0b, fun h => (not_le.2 (hfarb y0 hy0b)) (by rwa [mem_closedBall, dist_eq_norm] at h)⟩)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hρ)
  have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt y0 hk0
  set c0 : ℂ := TopologicalSpace.denseSeq ℂ n with hc0
  have hdisc : closedBall c0 (1 / ((k : ℝ) + 1)) ⊆ ball zs ε₂ ∩ (closedBall z1 r)ᶜ := by
    refine Subset.trans (fun a ha => ?_) hρsub
    have h1 := dist_triangle a c0 y0
    rw [dist_comm c0 y0] at h1
    have h2 : dist a c0 ≤ 1 / ((k : ℝ) + 1) := ha
    exact mem_ball.2 (by linarith)
  -- a neighbourhood of `v0`
  have hN2 : {v | chart (e.inv s) v ∈ ball c0 (1 / ((k : ℝ) + 1)) ∩ (B \ {y0})ᶜ} ∈
      𝓝[W] v0 := by
    refine hGc v0 hv0W ?_
    refine inter_mem (isOpen_ball.mem_nhds (mem_ball.2 hn)) ?_
    exact (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨δ₂, hδ₂, hδ₂N⟩ := Metric.mem_nhdsWithin_iff.1 hN2
  obtain ⟨δ₃, hδ₃, hδ₃sub⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball (x := ζ) (ε := δ)) v0 hv0W.2
  set δ₄ : ℝ := min δ₂ δ₃ with hδ₄
  have hδ₄0 : 0 < δ₄ := lt_min hδ₂ hδ₃
  -- a rational arc about `v0`
  obtain ⟨r1, hr1⟩ : ∃ r1 : ℚ, ‖v0 + Complex.exp (((r1 : ℝ) : ℂ) * I)‖ < δ₄ / 2 := by
    have hcont : Continuous fun a : ℝ => ‖v0 + cis a‖ := by fun_prop
    have h0' : ‖v0 + cis (t + Real.pi)‖ = 0 := by
      have : cis (t + Real.pi) = -cis t := by
        unfold cis
        rw [ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I, mul_neg_one]
      rw [this, ← hv0, add_neg_cancel, norm_zero]
    have hopen : IsOpen {a : ℝ | ‖v0 + cis a‖ < δ₄ / 2} := isOpen_lt hcont continuous_const
    obtain ⟨r1, hr1⟩ := Rat.denseRange_cast.exists_mem_open hopen
      ⟨t + Real.pi, show ‖v0 + cis (t + Real.pi)‖ < δ₄ / 2 by rw [h0']; positivity⟩
    exact ⟨r1, hr1⟩
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℚ, (0 : ℝ) < q ∧ (q : ℝ) < min (δ₄ / 8) (1 / 2) := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min (by positivity : (0 : ℝ) < δ₄ / 8)
      (by norm_num : (0 : ℝ) < 1 / 2))
    exact ⟨q, h1, h2⟩
  have hq8 : (q : ℝ) < δ₄ / 8 := hq.trans_le (min_le_left _ _)
  have hq2 : (q : ℝ) ≤ 1 / 2 := (hq.trans_le (min_le_right _ _)).le
  have hq1 : (q : ℝ) < 1 := by linarith
  set i : ℚ × ℚ := (r1, q) with hi
  have hnear : ∀ a : ℂ, ‖a‖ ≤ 1 → ‖cay i a‖ ≤ 1 →
      cay i a ∈ W ∧ chart (e.inv s) (cay i a) ∈ ball c0 (1 / ((k : ℝ) + 1)) ∩ (B \ {y0})ᶜ := by
    intro a ha hb
    have h1 : ‖cay i a + Complex.exp (((r1 : ℝ) : ℂ) * I)‖ ≤ 4 * (q : ℝ) :=
      norm_cay_add (i := i) hq0 hq2 ha
    have h2 : dist (cay i a) v0 < δ₄ := by
      rw [dist_eq_norm]
      have e1 : cay i a - v0 = (cay i a + Complex.exp (((r1 : ℝ) : ℂ) * I)) -
          (v0 + Complex.exp (((r1 : ℝ) : ℂ) * I)) := by ring
      rw [e1]
      refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      linarith
    have h3 : cay i a ∈ W :=
      ⟨mem_closedBall_zero_iff.2 hb, hδ₃sub (lt_of_lt_of_le h2 (min_le_right _ _))⟩
    exact ⟨h3, hδ₂N ⟨lt_of_lt_of_le h2 (min_le_left _ _), h3⟩⟩
  have hhalf : ∀ a ∈ halfDisk 1, cay i a ∈ (puncDisc : Set ℂ) ∧ cay i a ∈ W ∧
      chart (e.inv s) (cay i a) ∈ ball c0 (1 / ((k : ℝ) + 1)) := by
    intro a ha
    have h1 : cay i a ∈ (puncDisc : Set ℂ) := cay_mem_punc (i := i) hq0 hq1 ha
    have h2 := hnear a (mem_ball_zero_iff.1 ha.2).le (mem_ball_zero_iff.1 h1.1).le
    exact ⟨h1, h2.1, h2.2.1⟩
  refine ⟨i, n, k, hq0, hq1, fun a ha => hUa (hdisc ha).1,
    Set.disjoint_left.2 fun a ha => (hdisc ha).2,
    fun a ha => ball_subset_closedBall (hhalf a ha).2.2, ?_, ?_⟩
  · intro K' hKK' hK' a ha
    set S : Set ℂ := chart (e.inv s) '' (ball (0 : ℂ) 1 ∩ ball ζ δ) with hS
    have hSpre : IsPreconnected S :=
      ((convex_ball (0 : ℂ) 1).inter (convex_ball ζ δ)).isPreconnected.image _
        (hGc.mono (inter_subset_inter_left _ ball_subset_closedBall))
    have hSK : S ⊆ K'ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ h
      rcases hK' h with h1 | h1
      · have h2 : pt (chart (e.inv s) v) ∈ unboundedComp K := hGext v hv
        exact (connectedComponentIn_subset _ _ h2) (mem_image_of_mem pt h1)
      · have h2 := hfarb _ (hval v ⟨ball_subset_closedBall hv.1, hv.2⟩).2
        rw [mem_closedBall, dist_eq_norm] at h1
        exact absurd h1 (not_le.2 h2)
    have hRK' : R ⊆ K'ᶜ := by
      intro z hz h
      rcases hK' h with h1 | h1
      · exact hRK hz h1
      · rw [mem_closedBall, dist_eq_norm] at h1
        exact absurd h1 (not_le.2 (hrd.trans (hRn z hz)))
    obtain ⟨m, hm⟩ : ∃ m, w (φ m) ∈ ball ζ δ :=
      (hlim.eventually (ball_mem_nhds ζ hδ0)).exists
    have hmS : y (φ m) ∈ S :=
      ⟨w (φ m), ⟨(hwp (φ m)).1, hm⟩, chart_jCoord hr (hyext (φ m))⟩
    have hSR : IsPreconnected (S ∪ R) :=
      hSpre.union (y (φ m)) hmS (hyR (φ m)) hRc
    have haS : chart (e.inv s) (cay i a) ∈ S :=
      ⟨cay i a, ⟨(hhalf a ha).1.1, (hhalf a ha).2.1.2⟩, rfl⟩
    refine IGBlueprint.Lib.N27_5.mem_unboundedComp_of_unbounded fun h => hRub (h.subset ?_)
    refine subset_union_right.trans (hSR.subset_connectedComponentIn (Or.inl haS) ?_)
    exact union_subset hSK hRK'
  · intro x hx
    have hx1 : |x| ≤ 1 := (abs_lt.2 hx).le
    have hxn : ‖(x : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_eq_abs]
    have hcx : ‖cay i x‖ = 1 := norm_cay_real (i := i) hq0 hq1 hx1
    have h1 := hnear x hxn hcx.le
    have htend : Tendsto (cay i) (𝓝[halfDisk 1] (x : ℂ)) (𝓝[W] (cay i x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (differentiableAt_cay (i := i) hq0 hq1 hxn).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun a ha => (hhalf a ha).2.1
    have hfy : chart (e.inv s) (cay i x) ∈ closedBall c0 (1 / ((k : ℝ) + 1)) :=
      ball_subset_closedBall h1.2.1
    refine ⟨(hGc _ h1.1).tendsto.comp htend, hGK _ h1.1 hcx, fun hmem => ?_,
      hfarb _ (hdisc hfy).1⟩
    by_cases hcase : chart (e.inv s) (cay i x) = y0
    · exact htB (hcase ▸ hmem)
    · exact h1.2.2 ⟨hmem, hcase⟩

end IGBlueprint.PrintedIV.Same
