import IGBlueprint.Lib.PrintedP5Jump
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.N43_1FinRun

/-!
# IG IV, Theorem 1.7: the ray whose stopped path is a given simple arc

A ray is geometric up to `T` and its path up to `T` is, as a curve, a simple arc `α` on `[s, r]`. Then the ray runs through
the arc once and in order, its trace at `T` is the arc, and every point off the arc is exterior (`Along`). So the ray
satisfies `ArcRay` at each inner point of the arc (`canon_arcRay`).

Equal curves have the same initial pieces (`exists_match`), and the trace of a geometric ray determines its time
(`time_of_trace`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (arcRaw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The ray runs through the whole simple arc. -/
structure Along (e : PlaneRay) (T : ℝ) (α : ℝ → ℂ) (s r : ℝ) : Prop where
  geo : e.geometricTo T
  lt : s < r
  cont : ContinuousOn α (Icc s r)
  inj : InjOn α (Icc s r)
  path : e.prefixTo T = arc α s r

namespace Along

variable {e : PlaneRay} {T s r : ℝ} {α : ℝ → ℂ}

theorem mem_param (h : s < r) (u : unitInterval) : s + (r - s) * (u : ℝ) ∈ Icc s r :=
  ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩

theorem exists_param (h : s < r) {m : ℝ} (hm : m ∈ Icc s r) : ∃ u : unitInterval, s + (r - s) * (u : ℝ) = m := by
  have hd : 0 < r - s := sub_pos.2 h
  exact ⟨⟨(m - s) / (r - s), div_nonneg (by linarith [hm.1]) hd.le, (div_le_one hd).2 (by linarith [hm.2])⟩, by
    show s + (r - s) * ((m - s) / (r - s)) = m
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]⟩

theorem image_arcRaw (h : s < r) (hc : ContinuousOn α (Icc s r)) (u : unitInterval) :
    arcRaw α s r h.le hc '' Iic u = pt '' (α '' Icc s (s + (r - s) * (u : ℝ))) := by
  have hd : 0 < r - s := sub_pos.2 h
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : (v : ℝ) ≤ u := hv
    exact ⟨_, ⟨s + (r - s) * (v : ℝ), ⟨(mem_param h v).1, by nlinarith⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := exists_param h (m := m) ⟨hm.1, hm.2.trans (mem_param h u).2⟩
    refine ⟨v, ?_, rfl⟩
    show (v : ℝ) ≤ u
    have h1 : (r - s) * (v : ℝ) ≤ (r - s) * (u : ℝ) := by linarith [hm.2]
    exact le_of_mul_le_mul_left h1 hd

theorem cost (H : Along e T α s r) :
    matchCost (N26_1Fin.raw H.geo) (arcRaw α s r H.lt.le H.cont) = 0 :=
  N24_5.matchCost_zero_of_eq (by rw [← N26_1Fin.prefix_eq_raw, H.path, arc_eq H.lt.le H.cont])

/-- The arc starts at the origin. -/
theorem start (H : Along e T α s r) : α s = 0 := by
  obtain ⟨v, -, h2⟩ := N24_5.exists_match H.cost 0
  rw [image_arcRaw H.lt H.cont] at h2
  have h3 : pt (α s) ∈ N26_1Fin.raw H.geo '' Iic 0 := by
    rw [h2]
    exact ⟨_, ⟨s, ⟨le_rfl, (mem_param H.lt v).1⟩, rfl⟩, rfl⟩
  obtain ⟨x, hx, hxe⟩ := h3
  have hx' : (x : ℝ) ≤ 0 := hx
  rw [N26_1Fin.raw_zero H.geo hx'] at hxe
  exact (OnePoint.coe_injective hxe).symm

/-- The ray at a time is a point of the arc, and its trace is the arc up to there. -/
theorem at_time (H : Along e T α s r) {c : ℝ} (hcT : c ≤ T) :
    ∃ m ∈ Icc s r, α m = e.η c ∧ e.trace c = α '' Icc s m := by
  have hu1 : Real.exp (c - T) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  obtain ⟨v, h1, h2⟩ := N24_5.exists_match H.cost ⟨Real.exp (c - T), (Real.exp_pos _).le, hu1⟩
  have ht : T + Real.log (Real.exp (c - T)) = c := by rw [Real.log_exp]; ring
  rw [N26_1Fin.raw_pos H.geo (Real.exp_pos _)] at h1
  rw [N26_1Fin.image_raw H.geo (Real.exp_pos _), image_arcRaw H.lt H.cont] at h2
  simp only [ht] at h1 h2
  exact ⟨_, mem_param H.lt v, OnePoint.coe_injective h1, OnePoint.coe_injective.image_injective h2⟩

/-- Each point of the arc after the start is a point of the ray, with the same trace. -/
theorem at_point (H : Along e T α s r) {m : ℝ} (hm : m ∈ Ioc s r) :
    ∃ c ≤ T, e.η c = α m ∧ e.trace c = α '' Icc s m := by
  obtain ⟨u, hu⟩ := exists_param H.lt (Ioc_subset_Icc_self hm)
  have hcost : matchCost (arcRaw α s r H.lt.le H.cont) (N26_1Fin.raw H.geo) = 0 := by
    rw [CurveBorel.matchCost_comm]
    exact H.cost
  obtain ⟨v, h1, h2⟩ := N24_5.exists_match hcost u
  have h1' : N26_1Fin.raw H.geo v = pt (α (s + (r - s) * (u : ℝ))) := h1
  rw [image_arcRaw H.lt H.cont, hu] at h2
  rw [hu] at h1'
  have hv : 0 < (v : ℝ) := by
    refine lt_of_not_ge fun h0 => ?_
    rw [N26_1Fin.raw_zero H.geo h0] at h1'
    have h3 : α m = α s := by rw [H.start]; exact (OnePoint.coe_injective h1').symm
    exact hm.1.ne' (H.inj (Ioc_subset_Icc_self hm) ⟨le_rfl, H.lt.le⟩ h3)
  rw [N26_1Fin.raw_pos H.geo hv] at h1'
  rw [N26_1Fin.image_raw H.geo hv] at h2
  exact ⟨_, by linarith [Real.log_nonpos v.2.1 v.2.2], OnePoint.coe_injective h1',
    (OnePoint.coe_injective.image_injective h2).symm⟩

theorem trace_mono {c c' : ℝ} (h : c ≤ c') : e.trace c ⊆ e.trace c' := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨x, le_trans hx h, rfl⟩

theorem time_le (H : Along e T α s r) {c c' : ℝ} (hc : c ≤ T) (hc' : c' ≤ T) (h : e.trace c ⊆ e.trace c') : c ≤ c' := by
  by_contra hn
  have h1 : c' ≤ c := (not_le.1 hn).le
  exact hn (N26_1Fin.time_of_trace H.geo H.geo hc hc' (Subset.antisymm h (trace_mono h1))).le

theorem point_le (H : Along e T α s r) {m m' : ℝ} (hm : m ∈ Icc s r) (hm' : m' ∈ Icc s r)
    (h : α '' Icc s m ⊆ α '' Icc s m') : m ≤ m' := by
  obtain ⟨n, hn, he⟩ := h ⟨m, ⟨hm.1, le_rfl⟩, rfl⟩
  rw [← H.inj ⟨hn.1, hn.2.trans hm'.2⟩ hm he]
  exact hn.2

/-- The whole trace is the arc. -/
theorem trace_eq (H : Along e T α s r) : e.trace T = α '' Icc s r := by
  obtain ⟨m, hm, -, h1⟩ := H.at_time le_rfl
  obtain ⟨c, hc, -, h2⟩ := H.at_point (m := r) ⟨H.lt, le_rfl⟩
  have h3 : r ≤ m := H.point_le ⟨H.lt.le, le_rfl⟩ hm (by rw [← h1, ← h2]; exact trace_mono hc)
  rw [h1, le_antisymm hm.2 h3]

theorem ray_inj (H : Along e T α s r) : InjOn e.η (Iic T) := by
  intro c hc c' hc' he
  obtain ⟨m, hm, h1, h2⟩ := H.at_time hc
  obtain ⟨m', hm', h1', h2'⟩ := H.at_time hc'
  have h3 : m = m' := H.inj hm hm' (by rw [h1, h1', he])
  exact N26_1Fin.time_of_trace H.geo H.geo hc hc' (by rw [h2, h2', h3])

/-- Each piece of the arc is a piece of the ray. -/
theorem piece (H : Along e T α s r) {m₁ m₂ : ℝ} (h1 : s < m₁) (h12 : m₁ < m₂) (h2 : m₂ ≤ r) :
    ∃ c₁ c₂, c₁ < c₂ ∧ c₂ ≤ T ∧ e.η c₁ = α m₁ ∧ e.η c₂ = α m₂ ∧ e.η '' Icc c₁ c₂ = α '' Icc m₁ m₂ := by
  have k1 : m₁ ∈ Ioc s r := ⟨h1, h12.le.trans h2⟩
  have k2 : m₂ ∈ Ioc s r := ⟨h1.trans h12, h2⟩
  obtain ⟨c₁, hc₁, e1, t1⟩ := H.at_point k1
  obtain ⟨c₂, hc₂, e2, t2⟩ := H.at_point k2
  have h12' : c₁ < c₂ := by
    by_contra hn
    refine absurd (H.point_le (Ioc_subset_Icc_self k2) (Ioc_subset_Icc_self k1) ?_) (not_le.2 h12)
    rw [← t1, ← t2]
    exact trace_mono (not_lt.1 hn)
  refine ⟨c₁, c₂, h12', hc₂, e1, e2, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨m, hm, e3, t3⟩ := H.at_time (hc.2.trans hc₂)
    refine ⟨m, ⟨?_, ?_⟩, e3⟩
    · exact H.point_le (Ioc_subset_Icc_self k1) hm (by rw [← t1, ← t3]; exact trace_mono hc.1)
    · exact H.point_le hm (Ioc_subset_Icc_self k2) (by rw [← t2, ← t3]; exact trace_mono hc.2)
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨c, hc, e3, t3⟩ := H.at_point (m := m) ⟨h1.trans_le hm.1, hm.2.trans h2⟩
    refine ⟨c, ⟨?_, ?_⟩, e3⟩
    · exact H.time_le hc₁ hc (by rw [t1, t3]; exact image_mono (Icc_subset_Icc_right hm.1))
    · exact H.time_le hc hc₂ (by rw [t2, t3]; exact image_mono (Icc_subset_Icc_right hm.2))

/-- Every point off the arc is exterior. -/
theorem exterior (H : Along e T α s r) {z : ℂ} (hz : z ∉ α '' Icc s r) : z ∈ e.exterior T := by
  have HT : N24_3Fin.Hull (e.trace T) := N24_3Fin.hull_trace H.geo le_rfl
  obtain ⟨y, hyT⟩ := HT.ext_cocompact.exists
  have hy' : y ∉ e.trace T := fun h => connectedComponentIn_subset _ _ hyT ⟨y, h, rfl⟩
  have key : y ∈ connectedComponentIn (e.trace T)ᶜ z := by
    rw [H.trace_eq] at hy' ⊢
    exact joined_off_arc H.lt H.cont H.inj hz hy'
  have hzT : z ∉ e.trace T := by rwa [H.trace_eq]
  have hpre : IsPreconnected (pt '' connectedComponentIn (e.trace T)ᶜ z) :=
    isPreconnected_connectedComponentIn.image pt OnePoint.continuous_coe.continuousOn
  have hsub : pt '' connectedComponentIn (e.trace T)ᶜ z ⊆ (pt '' e.trace T)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact connectedComponentIn_subset _ _ hx (OnePoint.coe_injective he ▸ hx')
  have hyD : pt y ∈ connectedComponentIn (pt '' e.trace T)ᶜ pole := hyT
  show pt z ∈ connectedComponentIn (pt '' e.trace T)ᶜ pole
  rw [connectedComponentIn_eq hyD]
  exact hpre.subset_connectedComponentIn ⟨y, key, rfl⟩ hsub ⟨z, mem_connectedComponentIn hzT, rfl⟩

end Along

/-- **The canonical ray of a simple arc runs through each short piece of it**, and both sides are exterior. -/
theorem canon_arcRay {E : PlaneRay} {T s r t : ℝ} {x : ℝ → ℂ} {q : ℂ} (hE : E.canonicalTo T)
    (hc : ContinuousOn x (Icc s r)) (hi : InjOn x (Icc s r))
    (hp : E.prefixTo T = arc (fun m => x m + -q) s r) (ht : t ∈ Ioo s r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ r₀ > 0, ∀ ρ ∈ Ioc 0 r₀,
      ArcRay E T q (fun τ => x (t - ε + 2 * ε * τ)) (x t) ρ := by
  have H : Along E T (fun m => x m + -q) s r :=
    ⟨hE.1, ht.1.trans ht.2, hc.add continuousOn_const, fun m hm n hn h => hi hm hn (add_right_cancel h), hp⟩
  have hst : 0 < min (t - s) (r - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have m1 := min_le_left (t - s) (r - t)
  have m2 := min_le_right (t - s) (r - t)
  refine ⟨min (t - s) (r - t) / 2, half_pos hst, fun ε hε => ?_⟩
  have h0 := hε.1
  have h1 : s < t - ε := by linarith [hε.2]
  have h2 : t + ε ≤ r := by linarith [hε.2]
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (arc_near hc hi (t := t) (a' := t - ε) (b' := t + ε) h1.le h2 ⟨by linarith, by linarith⟩)
  obtain ⟨c₁, c₂, hcc, hcT, e1, e2, him⟩ := H.piece h1 (by linarith : t - ε < t + ε) h2
  have back : ∀ z, z - q ∈ (fun m => x m + -q) '' Icc s r → z ∈ x '' Icc s r := by
    rintro z ⟨m, hm, he⟩
    exact ⟨m, hm, by
      have he : x m + -q = z - q := he
      linear_combination he⟩
  refine ⟨r₁ / 2, half_pos hr₁, fun ρ hρ => ⟨hE, ⟨c₁, c₂, hcc, hcT, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact H.ray_inj.mono fun m hm => hm.2.trans hcT
  · rw [e1]
    show x (t - ε) + -q + q = x (t - ε + 2 * ε * 0)
    rw [mul_zero, add_zero, neg_add_cancel_right]
  · rw [e2]
    show x (t + ε) + -q + q = x (t - ε + 2 * ε * 1)
    rw [mul_one, show t - ε + 2 * ε = t + ε by ring, neg_add_cancel_right]
  · rw [arc_image x h0, show (fun c => E.η c + q) '' Icc c₁ c₂ = (fun z => z + q) '' (E.η '' Icc c₁ c₂) from
      by rw [image_image], him, image_image]
    simp only [neg_add_cancel_right]
  · intro z hz hzt
    rw [arc_image x h0]
    refine (hball z (Metric.closedBall_subset_ball (by linarith [hρ.2]) hz)).1 (back z ?_)
    rwa [← H.trace_eq]
  · intro z hz
    rw [arc_image x h0] at hz
    exact H.exterior fun h3 => hz.2
      ((hball z (Metric.ball_subset_ball (by linarith [hρ.2]) hz.1)).1 (back z h3))

/-- The path of the canonical ray of a piece of a line is the piece, moved to the origin. -/
theorem piece_moved {a : OffRay} {s r : ℝ} (h : s ≤ r) (hc : ContinuousOn a.pos (Icc s r)) (q : ℂ) :
    (a.piece s r).map (translate (-q)) = arc (fun m => a.pos m + -q) s r :=
  N43_1Fin.map_arc h hc (continuous_id.add continuous_const).continuousOn

end IGBlueprint.PrintedP5
