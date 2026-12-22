import IGBlueprint.Lib.N30_5FinMkDefs
import IGBlueprint.Lib.N30_5FinMkCov
import IGBlueprint.Lib.N30_5FinRan
import IGBlueprint.Lib.N30_3FinGreen

/-!
# Node 30.5, `CutCov`: the covariance along one ray

`trk pos w t` is the track of a path `pos` up to the time `t`, with the seed `w`. `green_right`, `green_left`: the Green
form of `U \ (F ∪ trk pos w t)` is continuous in `t`; from the left the tip is a point without energy which leaves every
compact set of the window without the tip. `green_full`: the limit for the complete ray. `cutCov`: the step `CutCov`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5FinMkCov

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2FinG LQGMetric

/-! ### A monotone function which is continuous along sequences -/

theorem step_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

theorem step_anti {a b : ℕ} (h : a ≤ b) : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by
  have : (a : ℝ) ≤ b := Nat.cast_le.2 h
  gcongr

theorem step_lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem cont_of_seq {f : ℝ → ℝ} (hf : Antitone f) (h1 : ∀ t, Tendsto (fun n : ℕ => f (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (f t)))
    (h2 : ∀ t, Tendsto (fun n : ℕ => f (t + 1 / ((n : ℝ) + 1))) atTop (𝓝 (f t))) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := ((tendsto_order.1 (h2 t)).1 a ha).exists
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t (step_pos n))] with s hs
    exact hn.trans_le (hf (le_of_lt hs))
  · obtain ⟨n, hn⟩ := ((tendsto_order.1 (h1 t)).2 a ha).exists
    filter_upwards [Ioi_mem_nhds (sub_lt_self t (step_pos n))] with s hs
    exact (hf (le_of_lt hs)).trans_lt hn

/-! ### Tracks -/

/-- The track of a path with its seed. -/
def trk (pos : ℝ → ℂ) (w : ℂ) (t : ℝ) : Set ℂ := insert w (pos '' Iic t)

variable {pos : ℝ → ℂ} {w : ℂ} {U : Window} {F : Set ℂ} {A : ℝ → Window} {e : ℝ}

theorem trk_mono {s t : ℝ} (h : s ≤ t) : trk pos w s ⊆ trk pos w t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 h))

theorem A_anti (hA : ∀ t ≤ e, points (A t) = points U \ (F ∪ trk pos w t)) {s t : ℝ} (h : s ≤ t) (ht : t ≤ e) :
    A t ≤ A s := by
  show points (A t) ⊆ points (A s)
  rw [hA t ht, hA s (h.trans ht)]
  exact sdiff_subset_sdiff_right (union_subset_union_right _ (trk_mono h))

/-- **From the right.** -/
theorem green_right (hc : ContinuousOn pos (Iic e)) (hA : ∀ t ≤ e, points (A t) = points U \ (F ∪ trk pos w t))
    (hadm : ∀ t ≤ e, ZBAdmissible (A t)) {T : ℕ → ℝ} {t : ℝ} (hT : Antitone T) (hl : Tendsto T atTop (𝓝 t))
    (ht : ∀ n, t ≤ T n) (hTe : ∀ n, T n ≤ e) (φ : Test U) :
    Tendsto (fun n => greenCov (points (A (T n))) φ φ) atTop (𝓝 (greenCov (points (A t)) φ φ)) := by
  have hte : t ≤ e := (ht 0).trans (hTe 0)
  refine tendsto_green_mono (hadm t hte) (fun a b h => A_anti hA (hT h) (hTe a)) (fun n => A_anti hA (ht n) (hTe n)) ?_ φ
  intro x hx
  by_contra hn
  rw [hA t hte] at hx
  have h1 : ∀ n, ∃ s ≤ T n, pos s = x := fun n => by
    have h2 : x ∉ points (A (T n)) := fun h => hn (mem_iUnion.2 ⟨n, h⟩)
    rw [hA _ (hTe n)] at h2
    have h3 : x ∈ trk pos w (T n) := by
      by_contra h4
      exact h2 ⟨hx.1, fun h => h.elim (fun h => hx.2 (Or.inl h)) h4⟩
    rcases h3 with h3 | ⟨s, hs, h3⟩
    · exact absurd (Or.inr (Or.inl h3)) hx.2
    · exact ⟨s, hs, h3⟩
  choose s hs hsx using h1
  have h2 : ∀ n, t < s n := fun n => not_le.1 fun h => hx.2 (Or.inr (Or.inr ⟨s n, h, hsx n⟩))
  have h3 : Tendsto s atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun n => (h2 n).le) hs
  have h4 : Tendsto (fun n => pos (s n)) atTop (𝓝 (pos t)) :=
    (hc t hte).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun n => (hs n).trans (hTe n)⟩)
  have h5 : pos t = x := tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun n => (hsx n).symm)
  exact hx.2 (Or.inr (Or.inr ⟨t, self_mem_Iic, h5⟩))

/-- **From the left.** -/
theorem green_left (hc : ContinuousOn pos (Iic e)) (hA : ∀ t ≤ e, points (A t) = points U \ (F ∪ trk pos w t))
    (hadm : ∀ t ≤ e, ZBAdmissible (A t)) {T : ℕ → ℝ} {t : ℝ} (hT : Monotone T) (hl : Tendsto T atTop (𝓝 t))
    (ht : ∀ n, T n ≤ t) (hte : t ≤ e) (φ : Test U) :
    Tendsto (fun n => greenCov (points (A (T n))) φ φ) atTop (𝓝 (greenCov (points (A t)) φ φ)) := by
  let W : ℕ → Window := fun n => ⟨points (A (T n)) \ {pos t}, (A (T n)).isOpen.sdiff isClosed_singleton⟩
  have hW : ∀ n, points (W n) = points (A (T n)) \ {pos t} := fun n => rfl
  have hWA : ∀ n, W n ≤ A (T n) := fun n => sdiff_subset
  have ha : ∀ n, ZBAdmissible (W n) := fun n =>
    InteractingSLE.GFF.zbAdmissible_mono (hWA n) (hadm _ ((ht n).trans hte))
  have hle : ∀ n, A t ≤ W n := fun n x hx => by
    refine ⟨A_anti hA (ht n) hte hx, fun h => ?_⟩
    have h1 : x ∈ points (A t) := hx
    rw [hA t hte] at h1
    exact h1.2 (Or.inr (Or.inr ⟨t, self_mem_Iic, h.symm⟩))
  have key := tendsto_green_anti (W := W) (W' := A t) (ha 0)
    (fun a b h => sdiff_subset_sdiff_left (A_anti hA (hT h) ((ht b).trans hte))) hle ?_ φ
  · exact key.congr fun n => N30_3Fin.green_polar (hadm _ ((ht n).trans hte)) (ha n) (finite_singleton _) (hW n) φ φ
  intro L hL hL0
  have h1 : pos t ∈ Lᶜ := fun h => (hL0 h).2 rfl
  have h2 := (hc t hte).tendsto.eventually (hL.isClosed.isOpen_compl.mem_nhds h1)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hl).1 (t - δ) (by linarith)).exists
  refine ⟨n, ?_⟩
  rintro x ⟨hx, hxL⟩
  have h4 := hx.1
  rw [hA _ ((ht n).trans hte)] at h4
  rw [hA t hte]
  refine ⟨h4.1, fun h => h.elim (fun h => h4.2 (Or.inl h)) ?_⟩
  rintro (h | ⟨s, hs, rfl⟩)
  · exact h4.2 (Or.inr (Or.inl h))
  · have hs : s ≤ t := hs
    by_cases h5 : s ≤ T n
    · exact h4.2 (Or.inr (Or.inr ⟨s, h5, rfl⟩))
    · refine h3 ⟨?_, hs.trans hte⟩ hxL
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [not_le.1 h5]

/-- **Continuity up to an exit.** -/
theorem green_cont (hc : ContinuousOn pos (Iic e)) (hA : ∀ t ≤ e, points (A t) = points U \ (F ∪ trk pos w t))
    (hadm : ∀ t ≤ e, ZBAdmissible (A t)) (φ : Test U) : Continuous fun t => greenCov (points (A (min t e))) φ φ := by
  have hm : ∀ t, Tendsto (fun s : ℝ => min s e) (𝓝 t) (𝓝 (min t e)) := fun t =>
    (continuous_id.min continuous_const).tendsto t
  refine cont_of_seq (fun s t h => ?_) (fun t => ?_) fun t => ?_
  · exact (green_mono (hadm _ (min_le_right _ _)) (A_anti hA (min_le_min_right e h) (min_le_right _ _)) φ).2
  · refine green_left hc hA hadm (T := fun n : ℕ => min (t - 1 / ((n : ℝ) + 1)) e) (fun a b h => ?_)
      ((hm t).comp (by simpa using step_lim.const_sub t)) (fun n => ?_) (min_le_right _ _) φ
    · exact min_le_min_right e (sub_le_sub_left (step_anti h) t)
    · exact min_le_min_right e (sub_le_self t (step_pos n).le)
  · refine green_right hc hA hadm (T := fun n : ℕ => min (t + 1 / ((n : ℝ) + 1)) e) (fun a b h => ?_)
      ((hm t).comp (by simpa using step_lim.const_add t)) (fun n => ?_) (fun n => min_le_right _ _) φ
    · exact min_le_min_right e (add_le_add_right (step_anti h) t)
    · exact min_le_min_right e (le_add_of_nonneg_right (step_pos n).le)

/-! ### Rays -/

variable {p : Seed} {g : Ray}

/-- The position of the ray with its seed `w`. -/
def ps (U : Window) (w : ℂ) (g : Ray) (t : ℝ) : ℂ := N25_6Fin.posAt (around U w) g t + w

theorem trk_eq (h : Rg p (around U w) g) {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime (around U w) g n) :
    (· + w) '' (g n).trace t = trk (ps U w g) w t := by
  have hr : ∀ s ≤ t, (g n).η s + w = ps U w g s := fun s hs => by
    unfold ps
    rw [((N28_2Fin.walks_of_rg h).read (hs.trans ht)).2]
  unfold PlaneRay.trace trk
  rw [image_insert_eq, zero_add, image_image]
  congr 1
  exact image_congr fun s hs => hr s hs

theorem cut_eq (h : Rg p (around U w) g) {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime (around U w) g n) :
    (RayCut.cut t).pointsSeen U w g = trk (ps U w g) w t := by
  rw [← trk_eq h (Rg.clock_le ⟨n, ht⟩)]
  exact N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto

theorem ps_cont (h : Rg p (around U w) g) (n : ℕ) : ContinuousOn (ps U w g) (Iic (Ray.endTime (around U w) g n)) := by
  refine ((h.adm n).continuous_η.add continuous_const).continuousOn.congr (f := fun s => (g n).η s + w) fun s hs => ?_
  unfold ps
  rw [((N28_2Fin.walks_of_rg h).read hs).2]

theorem range_eq (h : Rg p (around U w) g) :
    Ray.rangeAt U w g = ⋃ n, trk (ps U w g) w (Ray.endTime (around U w) g n) :=
  iUnion_congr fun n => by rw [h.geometry_trace, trk_eq h le_rfl]

/-! ### Schedules -/

variable {n m : ℕ} {z : Fin n → ℂ} {γ : Fin n → Ray}

/-- What the other requests see. -/
def oth (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) (j : Fin m) : Set ℂ :=
  closure (⋃ k ∈ {k | k ≠ j}, (s k).seen U z γ)

theorem points_upd (s : Schedule n m) (j : Fin m) (r : Request n) :
    points (Schedule.outside U z γ (Function.update s j r)) = points U \ (oth U z γ s j ∪ closure (r.seen U z γ)) := by
  rw [points_outside, oth, ← closure_union]
  congr 2
  ext x
  simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k = j
    · subst h; rw [Function.update_self] at hk; exact Or.inr hk
    · rw [Function.update_of_ne h] at hk; exact Or.inl ⟨k, h, hk⟩
  · rintro (⟨k, h, hk⟩ | hk)
    · exact ⟨k, by rw [Function.update_of_ne h]; exact hk⟩
    · exact ⟨j, by rw [Function.update_self]; exact hk⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : Survey n}

/-- **The windows after a positive request**, for all schedules at once. -/
theorem ae_adm {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) :
    ∀ᵐ x ∂P, ∀ (m : ℕ) (s : Schedule n m), Schedule.positive s → ZBAdmissible (Schedule.outside d.b.U d.z (γ x) s) := by
  have hf := hs.2.2.2
  rcases bg_cases hf.1 with ⟨-, U, m, hb, h1, -, -⟩ | ⟨hU, -⟩
  · have h2 : ZBAdmissible d.b.U := by rw [hb]; exact h1.2
    exact ae_of_all _ fun x m s _ => InteractingSLE.GFF.zbAdmissible_mono (outside_le _ _ _ _) h2
  · filter_upwards [ae_nontrivial h21 hs.1 hf hU, (ae_rays hs).2] with x h4 h5 m s ⟨i, hi⟩
    obtain ⟨K, a1, a2, a3, a4, a5⟩ := seen_continuum (h5 (s i).label) (h4 _) hi
    refine adm_of_anch ((anch_compl_at a1 a2 a3 a4).mono fun w hw hwK => ?_)
    have h6 : w ∈ points (Schedule.outside d.b.U d.z (γ x) s) := hw
    rw [points_outside] at h6
    exact h6.2 (subset_closure (mem_iUnion.2 ⟨i, a5 hwK⟩))

end IGBlueprint.Lib.N30_5FinMkCov

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5FinMkCov LQGMetric

/-- **The covariance along one ray.** -/
theorem cutCov {n : ℕ} (d : Survey n) : CutCov d := by
  intro Ω _ P h γ hs
  filter_upwards [(N30_2FinG.ae_rays hs).2, ae_adm hs, rangeLocal d P h γ hs] with x hrg hadm hloc m s j hfit hesc φ
  intro i e v
  have hg := hrg i
  set A : ℝ → Window := fun t => Schedule.outside d.b.U d.z (γ x) (Function.update s j ⟨i, .cut t, true⟩) with hAdef
  have hpos : ∀ t, ZBAdmissible (A t) := fun t => hadm m _ ⟨j, by rw [Function.update_self]; simp⟩
  have hA : ∀ l, ∀ t ≤ e l, points (A t) = points d.b.U \ (oth d.b.U d.z (γ x) s j ∪ trk (ps d.b.U (d.z i) (γ x i)) (d.z i) t) := by
    intro l t ht
    have h1 : IsClosed ((RayCut.cut t).pointsSeen d.b.U (d.z i) (γ x i)) :=
      (N30_2FinE.seen_compact (c := .cut t) hg (show Ray.live _ _ t from ⟨l, ht⟩) (by simp)).isClosed
    rw [hAdef]
    beta_reduce
    rw [points_upd]
    show _ \ (_ ∪ closure ((RayCut.cut t).pointsSeen d.b.U (d.z i) (γ x i))) = _
    rw [h1.closure_eq, cut_eq hg ht]
  refine ⟨fun l => green_cont (ps_cont hg l) (hA l) (fun t _ => hpos t) φ, fun l t t' htt => ?_, fun hfull => ?_⟩
  · exact green_mono (hpos _) (A_anti (hA l) (min_le_min_right (e l) htt) (min_le_right _ _)) φ
  have he : Monotone e := fun a b hab => N30_1Fin.endTime_mono (N28_2Fin.walks_of_rg hg) hab
  have hT : Monotone fun k : ℕ => min (k : ℝ) (e k) := fun a b hab => min_le_min (Nat.cast_le.2 hab) (he hab)
  have hR := hloc i (hesc.imp id fun h => h j hfull)
  have hcl := range_closed hR
  have hfin : points (Schedule.outside d.b.U d.z (γ x) s) =
      points d.b.U \ (oth d.b.U d.z (γ x) s j ∪ closure (Ray.rangeAt d.b.U (d.z i) (γ x i))) := by
    conv_lhs => rw [← Function.update_eq_self j s]
    rw [points_upd]
    unfold Request.seen
    rw [hfull]; rfl
  refine tendsto_green_anti (W := fun k : ℕ => A (min k (e k))) (hpos _) (fun a b hab => ?_) (fun k => ?_) ?_ φ
  · exact A_anti (hA b) (hT hab) (min_le_right _ _)
  · show points _ ⊆ points (A _)
    rw [hfin, hA k _ (min_le_right _ _)]
    refine sdiff_subset_sdiff_right (union_subset_union_right _ ?_)
    refine Subset.trans ?_ subset_closure
    rw [range_eq hg]
    exact (trk_mono (min_le_right _ _)).trans (subset_iUnion (fun k => trk _ _ (e k)) k)
  intro L hL hL0
  have hLU : L ⊆ points d.b.U := fun y hy => by
    have := hL0 hy
    rw [hA 0 _ (min_le_right _ _)] at this
    exact this.1
  obtain ⟨k, hk⟩ := hR L hLU hL
  rw [hg.geometry_trace, trk_eq hg le_rfl] at hk
  obtain ⟨N, hN⟩ := exists_nat_ge (e k)
  refine ⟨max k N, ?_⟩
  rintro y ⟨hy, hyL⟩
  rw [hA _ _ (min_le_right _ _)] at hy
  rw [hfin]
  refine ⟨hy.1, fun h => h.elim (fun h => hy.2 (Or.inl h)) fun h => hy.2 (Or.inr ?_)⟩
  refine trk_mono (le_min ?_ (he (le_max_left _ _))) (hk ⟨hcl ⟨hy.1, h⟩, hyL⟩)
  exact hN.trans (Nat.cast_le.2 (le_max_right _ _))

end IGBlueprint.Lib.N30_5Fin
