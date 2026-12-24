import IGBlueprint.Lib.PrintedP8dArcOut

/-!
Persistence: the mean of the ray in a chart along the arc does not change at the boundary of the
chart when time goes on, also after the ray has left the arc and has cut the chart off from the
exterior.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7 IGBlueprint.PrintedP5

/-- Points of a side chart whose times are good up to any later time are dense. -/
theorem exists_good_point_at {e : PlaneRay} (h : N27_5.GoodRay e) {s r t : ℝ}
    (hinj : InjOn e.η (Icc s r)) (hrt : r ≤ t) {F G : ℂ → ℂ} {τ : ℝ → ℝ} {dir : Bool}
    (hF : SideChart e s r F G τ dir) {α β : ℝ} (hα : -1 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ x ∈ Ioo α β, GoodTime e t (τ x) := by
  have good : ∀ c d : ℝ, s ≤ c → c < d → d ≤ r → ∃ u ∈ Ioo c d, GoodTime e t u := by
    intro c d hsc hcd hdr
    obtain ⟨t1, ht1, hs1⟩ := exists_single h hcd (hdr.trans hrt)
    have h1 : ∀ᶠ u in 𝓝 t1, Single e t u ∧ u ∈ Ioo c d :=
      (eventually_single h (ht1.2.trans_le (hdr.trans hrt)) hs1).and (isOpen_Ioo.mem_nhds ht1)
    obtain ⟨c', d', hcd', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    set B : Set ℝ := ⋃ q : ℚ, {u ∈ Icc s r | e.inv q (cpt (-(e.V q))) = pt (e.η u)} with hB
    have hBc : B.Countable := by
      refine countable_iUnion fun q => Set.Subsingleton.countable fun a ha b hb => ?_
      have h2 := ha.2.symm.trans hb.2
      exact hinj ha.1 hb.1 (OnePoint.coe_injective h2)
    obtain ⟨u, huc, huB⟩ := (hBc.dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (hcd'.1.trans hcd'.2))
    have h3 := hsub huB
    refine ⟨u, h3.2, h3.1, fun q hq => huc (mem_iUnion.2 ⟨q, ?_, hq⟩)⟩
    exact ⟨hsc.trans h3.2.1.le, h3.2.2.le.trans hdr⟩
  have haI : α ∈ Ioo (-1 : ℝ) 1 := ⟨hα, hαβ.trans hβ⟩
  have hbI : β ∈ Ioo (-1 : ℝ) 1 := ⟨hα.trans hαβ, hβ⟩
  have hsub : Icc α β ⊆ Ioo (-1 : ℝ) 1 := fun y hy =>
    ⟨hα.trans_le hy.1, hy.2.trans_lt hβ⟩
  obtain ⟨s0, s1, hs0, -, hs1, hτmaps⟩ := hF.inner
  have hrange : ∀ x ∈ Ioo (-1 : ℝ) 1, τ x ∈ Ioo s r := fun x hx =>
    ⟨hs0.trans (hτmaps hx).1, (hτmaps hx).2.trans hs1⟩
  have hm := hF.mono
  cases dir with
  | true =>
    simp only [if_true] at hm
    have hlt : τ α < τ β := hm haI hbI hαβ
    obtain ⟨u, hu, gu⟩ := good (τ α) (τ β) (hrange α haI).1.le hlt (hrange β hbI).2.le
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hαβ.le (hF.cont.mono hsub) hu
    exact ⟨x, hx, gu⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at hm
    have hlt : τ β < τ α := hm haI hbI hαβ
    obtain ⟨u, hu, gu⟩ := good (τ β) (τ α) (hrange β hbI).1.le hlt (hrange α haI).2.le
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo' hαβ.le (hF.cont.mono hsub) hu
    exact ⟨x, hx, gu⟩

/-- At a time whose exterior domain still contains the chart, the mean has the same boundary
values as at the early time. -/
theorem persist_exterior {p : Seed} (hp : p.good) {e : PlaneRay} (h : N27_5.GoodRay e)
    (hcan : e.canonical) {s r : ℝ} (hinj : InjOn e.η (Icc s r)) {F G : ℂ → ℂ} {τ : ℝ → ℝ}
    {dir : Bool} (hF : SideChart e s r F G τ dir) {b0 u : ℝ} (hb0q : b0 ∈ range ((↑) : ℚ → ℝ))
    (hτb : ∀ x ∈ Ioo (-1 : ℝ) 1, τ x < b0) (hbu : b0 ≤ u)
    (hext : ∀ w ∈ halfDisk 1, F w ∈ e.exterior u) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto (fun w => e.mean p u (F w) - e.mean p b0 (F w))
      (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
  rcases hbu.eq_or_lt with heq | hlt
  · intro x _; rw [← heq]; simp only [sub_self]; exact tendsto_const_nhds
  have hderiv : DifferentiableOn ℂ (deriv F) (halfDisk 1) := hF.diff.deriv isOpen_halfDisk_one
  obtain ⟨Φ, hΦd, hΦ⟩ := exists_holo_log hderiv (deriv_ne_of_injOn hF.diff hF.inj)
  have hrec : ∀ v, reciprocalDisk (e.trace v) v (e.inv v) := fun v =>
    (((hcan.2 v).1.2.2.2 v le_rfl).2.1).1
  have hext0 : ∀ w ∈ halfDisk 1, F w ∈ e.exterior b0 := fun w hw =>
    N21_2.plane_exterior_antitone e hbu (hext w hw)
  have S : ∀ v, b0 ≤ v → (∀ w ∈ halfDisk 1, F w ∈ e.exterior v) →
      StepBdry (chartRest e p v F G Φ 0) := by
    intro v hv hv'
    refine stepBdry_mean p hp.1 (hrec v) hF.diff hF.inj
      (fun w hw => by rw [sub_zero]; exact hv' w hw) (fun x hx => ?_) hF.logd
      (fun w hw => by rw [sub_zero]; exact hF.log w hw) hΦd hΦ
    refine ⟨e.η (τ x), mem_insert_of_mem _ ⟨τ x, ((hτb x hx).trans_le hv).le, rfl⟩, ?_⟩
    simpa only [sub_zero] using hF.lim x hx
  have hgeq : (fun w => e.mean p u (F w) - e.mean p b0 (F w))
      = fun w => chartRest e p u F G Φ 0 w - chartRest e p b0 F G Φ 0 w := by
    funext w; simp only [chartRest, sub_zero]; ring
  have SD : StepBdry (fun w => e.mean p u (F w) - e.mean p b0 (F w)) := by
    rw [hgeq]; exact (S u hbu hext).sub (S b0 le_rfl hext0)
  obtain ⟨s0, s1, hs0, -, hs1, hτmaps⟩ := hF.inner
  have hτr : ∀ x ∈ Ioo (-1 : ℝ) 1, τ x ∈ Icc s r := fun x hx =>
    ⟨(hs0.trans (hτmaps hx).1).le, ((hτmaps hx).2.trans hs1).le⟩
  have hτinj : InjOn τ (Ioo (-1) 1) := by
    have hm := hF.mono
    cases dir with
    | true => simp only [if_true] at hm; exact hm.injOn
    | false => simp only [Bool.false_eq_true, if_false] at hm; exact hm.injOn
  set Z : Set ℝ := {x ∈ Ioo (-1 : ℝ) 1 | e.inv u (cpt (-(e.V u))) = pt (e.η (τ x))} with hZ
  have hZs : Z.Subsingleton := fun a ha b hb =>
    hτinj ha.1 hb.1 (hinj (hτr a ha.1) (hτr b hb.1)
      (OnePoint.coe_injective (ha.2.symm.trans hb.2)))
  refine SD.zero (D := {x | GoodTime e (max u r) (τ x) ∧ x ∉ Z}) (fun α β hα hαβ hβ => ?_)
    fun x hgood hx => ?_
  · obtain ⟨c, d, hc, hcd, hd, hZcd⟩ : ∃ c d : ℝ, α ≤ c ∧ c < d ∧ d ≤ β ∧ ∀ y ∈ Ioo c d, y ∉ Z := by
      by_cases hz : ∃ z ∈ Z, z ∈ Ioo α β
      · obtain ⟨z, hzZ, hzI⟩ := hz
        refine ⟨α, z, le_rfl, hzI.1, hzI.2.le, fun y hy hyZ => ?_⟩
        exact hy.2.ne (hZs hyZ hzZ)
      · exact ⟨α, β, le_rfl, hαβ, le_rfl, fun y hy hyZ => hz ⟨y, hyZ, hy⟩⟩
    obtain ⟨x, hx, gx⟩ := exists_good_point_at h hinj (le_max_right u r) hF
      (hα.trans_le hc) hcd (hd.trans_lt hβ)
    exact ⟨x, ⟨hc.trans_lt hx.1, hx.2.trans_le hd⟩, gx, hZcd x hx⟩
  have hb0 : e.inv b0 (cpt (-(e.V b0))) ≠ pt (e.η (τ x)) := by
    obtain ⟨m, hm⟩ := hb0q; rw [← hm]; exact hgood.1.2 m
  exact point_persist hp h hcan hF.diff hF.cont hF.lim hx hlt (hτb x hx) (le_max_left u r)
    hgood.1.1 hb0 (fun hc => hgood.2 ⟨hx, hc⟩) (eventually_nhdsWithin_of_forall hext)
    ((hF.cont.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually (ge_mem_nhds (hτb x hx)))

end IGBlueprint.PrintedIV.P8d
