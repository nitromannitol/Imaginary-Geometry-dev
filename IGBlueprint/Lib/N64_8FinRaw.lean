import IGBlueprint.Lib.N64_8FinSur
import IGBlueprint.S29Support

/-!
# Node 64.8: the path in the half-plane as a half path

`raw`: the path on the clock `[0, ∞)`. `valid`, `ext_K`, `strict`: it is a valid half path, its exterior is the region of the exit, and the
exterior shrinks strictly, so the capacity increases strictly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N57_2Fin (Kap)

/-- The clock of the disk. -/
def tm (a b : ℝ) (r : ℝ≥0) : ℝ := a + (b-a)*((r:ℝ)/(1+r))
/-- The half path. -/
def raw (F : SphereMap) (X : ℝ → Sph) (a b : ℝ) : HalfPath := ⟨fun r => et F X (tm a b r)⟩

section Clock

variable {a b : ℝ} (hab : a < b)
include hab

theorem tm_mem (r : ℝ≥0) : tm a b r ∈ Ico a b := by
  have h0 := r.coe_nonneg
  have h1 : (r:ℝ)/(1+r) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h2 : (0:ℝ) ≤ (r:ℝ)/(1+r) := by positivity
  unfold tm; constructor <;> nlinarith

theorem tm_strict : StrictMono (tm a b) := fun s t hst => by
  have : (s:ℝ) < t := hst
  have h : (s:ℝ)/(1+s) < (t:ℝ)/(1+t) := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  unfold tm; nlinarith

omit hab in
theorem tm_cont : Continuous (tm a b) := by
  have : Continuous fun r : ℝ≥0 => (r:ℝ)/(1+r) := by
    refine NNReal.continuous_coe.div (by fun_prop) fun r => ?_
    have := r.coe_nonneg; positivity
  unfold tm; fun_prop

omit hab in
theorem tm_zero : tm a b 0 = a := by unfold tm; simp

theorem tm_surj {x : ℝ} (hx : x ∈ Ico a b) : ∃ r, tm a b r = x := by
  have h1 : 0 < b - x := sub_pos.2 hx.2
  have h2 : 0 < b - a := sub_pos.2 hab
  refine ⟨⟨(x-a)/(b-x), div_nonneg (sub_nonneg.2 hx.1) h1.le⟩, ?_⟩
  unfold tm
  show a + (b-a)*((x-a)/(b-x)/(1+(x-a)/(b-x))) = x
  have h3 : 1 + (x-a)/(b-x) = (b-a)/(b-x) := by field_simp; ring
  rw [h3, div_div_div_cancel_right₀ h1.ne', mul_div_cancel₀ _ h2.ne']; ring

theorem tm_lim : Tendsto (tm a b) atTop (𝓝[Ico a b] b) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (tm_mem hab)⟩
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => Eventually.of_forall fun r => (tm_mem hab r).2.trans hy⟩
  obtain ⟨z, h1, h2⟩ := exists_between (max_lt hy hab)
  obtain ⟨r, rfl⟩ := tm_surj hab ⟨(le_max_right y a).trans h1.le, h2⟩
  filter_upwards [eventually_ge_atTop r] with t ht
  exact ((le_max_left y a).trans_lt h1).trans_le ((tm_strict hab).monotone ht)

end Clock

namespace Box

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b : ℝ} (h : Box u r X U F a b) (k : Kap r κ)
include h

theorem raw_cont : Continuous (raw F X a b).η := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 := h.et_cont _ (tm_mem h.hab s)
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tm_cont.continuousAt, Eventually.of_forall (tm_mem h.hab)⟩)

theorem raw_zero : (raw F X a b).η 0 = 0 := by
  show et F X (tm a b 0) = 0
  rw [tm_zero, h.et_a]

theorem raw_im (s : ℝ≥0) : 0 ≤ ((raw F X a b).η s).im := h.et_im (tm_mem h.hab s)

theorem raw_lim : Tendsto (fun s => ‖(raw F X a b).η s‖) atTop atTop := h.et_lim.comp (tm_lim h.hab)

/-- **The half path is valid.** -/
theorem raw_valid : (raw F X a b).valid := by
  refine ⟨h.raw_cont, h.raw_zero, h.raw_im, ?_, ?_⟩
  · exact OnePoint.tendsto_coe_infty.comp (tendsto_norm_atTop_iff_cobounded.1 h.raw_lim |>.mono_right (by rw [Metric.cobounded_eq_cocompact, coclosedCompact_eq_cocompact]))
  · refine dense_iff_inter_open.2 fun O hO hne => ?_
    obtain ⟨s, hs⟩ := hne
    obtain ⟨t, hst, ht⟩ : ∃ t, s < t ∧ Icc s t ⊆ O := by
      obtain ⟨t, h1, h2⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds hs) ⟨s + 1, by simp⟩
      obtain ⟨t', h3, h4⟩ := exists_between h1
      exact ⟨t', h3, fun x hx => h2 ⟨hx.1, hx.2.trans_lt h4⟩⟩
    have h1 := tm_mem h.hab s; have h2 := tm_mem h.hab t
    obtain ⟨x, hx, hxU⟩ := h.dense _ _ h1.1 (tm_strict h.hab hst) h2.2.le
    have hxI : x ∈ Ico a b := ⟨h1.1.trans hx.1.le, hx.2.trans h2.2⟩
    obtain ⟨v, rfl⟩ := tm_surj h.hab hxI
    exact ⟨v, ht ⟨((tm_strict h.hab).lt_iff_lt.1 hx.1).le, ((tm_strict h.hab).lt_iff_lt.1 hx.2).le⟩, (h.inU hxI).1 hxU⟩

theorem track_K (s : ℝ≥0) : (raw F X a b).track s = Kt F X a (tm a b s) := by
  ext z; constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨tm a b v, ⟨(tm_mem h.hab v).1, (tm_strict h.hab).monotone hv.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := tm_surj h.hab ⟨hx.1, hx.2.trans_lt (tm_mem h.hab s).2⟩
    exact ⟨v, ⟨bot_le, (tm_strict h.hab).le_iff_le.1 hx.2⟩, rfl⟩

theorem ext_K (s : ℝ≥0) : (raw F X a b).exterior s = H \ fillH (Kt F X a (tm a b s)) := by
  unfold HalfPath.exterior
  rw [h.track_K]
  exact Hydro.diff_epsilon_isFilling (h.K_compact (tm_mem h.hab s))

/-- **The region of the exit** in the chart. -/
theorem region_ext (s : ℝ≥0) : activeRegion U (X b) (X '' Icc a (tm a b s)) = F '' (pt '' (raw F X a b).exterior s) := by
  rw [h.region (tm_mem h.hab s), h.ext_K]

theorem hydro (s : ℝ≥0) : (raw F X a b).hydro s ((raw F X a b).cap s) ((raw F X a b).f s) := (n29_3 _ h.raw_valid).1 s
theorem cap_zero : (raw F X a b).cap 0 = 0 := (n29_3 _ h.raw_valid).2.1
theorem cap_cont : Continuous (raw F X a b).cap := (n29_3 _ h.raw_valid).2.2.1

include k

/-- **A visit of the exterior** in every interval of times. -/
theorem raw_visit {s t : ℝ≥0} (hst : s < t) : ∃ v ∈ Ioo s t, (raw F X a b).η v ∈ (raw F X a b).exterior s := by
  have h1 := tm_mem h.hab s
  obtain ⟨s', hs'⟩ := h.time_of k h1
  obtain ⟨x, hx, -, h2⟩ := h.visit k (s := s') (by rw [hs']; exact h1) (t := tm a b t) (by rw [hs']; exact tm_strict h.hab hst) (tm_mem h.hab t).2.le
  rw [hs'] at hx h2
  obtain ⟨v, rfl⟩ := tm_surj h.hab ⟨h1.1.trans hx.1.le, hx.2.trans (tm_mem h.hab t).2⟩
  refine ⟨v, ⟨(tm_strict h.hab).lt_iff_lt.1 hx.1, (tm_strict h.hab).lt_iff_lt.1 hx.2⟩, ?_⟩
  rw [h.ext_K]; exact h2

/-- **The capacity increases strictly.** -/
theorem cap_strict : StrictMono (raw F X a b).cap := by
  intro s t hst
  have hn := n29_3 _ h.raw_valid
  refine lt_of_le_of_ne (hn.2.2.2.1 hst.le) fun e => ?_
  have h1 := hn.2.2.2.2.1 s t e
  obtain ⟨v, hv, h2⟩ := h.raw_visit k hst
  rw [h1, h.ext_K] at h2
  refine h2.2 ⟨h2.1, Or.inl (subset_closure ?_)⟩
  rw [← h.track_K]; exact ⟨v, ⟨bot_le, hv.2.le⟩, rfl⟩

end Box

end IGBlueprint.Lib.N64_8Fin
