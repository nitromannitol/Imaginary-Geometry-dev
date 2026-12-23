import IGBlueprint.Lib.N4_5B
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Step 1a of 79.1, part `TubeStep`: the band as a Jordan domain

`par s a m b` is the parallelogram `0 < x < s`, `|y - (a + m x)| < b`. Its frontier is a Jordan curve, and it is a component of the
complement. `climb` is a coordinate on each half of the frontier: 0 at the start, `b` and `b + s` at the corners, `2 b + s` at the end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint

/-- Height over the middle line. -/
def hgt (a m : ℝ) (w : ℂ) : ℝ := w.im - (a + m * w.re)

def par (s a m b : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 s ∧ |hgt a m w| < b}

/-- The closed parallelogram without the open one. -/
def rim (s a m b : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 s ∧ |hgt a m w| ≤ b ∧ (w.re = 0 ∨ w.re = s ∨ |hgt a m w| = b)}

def climb (s a m b : ℝ) (w : ℂ) : ℝ := b + w.re + (b - |hgt a m w|) * (2 * w.re / s - 1)

variable {s a m b : ℝ}

theorem continuous_hgt : Continuous (hgt a m) := by unfold hgt; fun_prop

theorem continuous_climb : Continuous (climb s a m b) := by
  have := continuous_hgt (a := a) (m := m)
  unfold climb; fun_prop

theorem isOpen_par : IsOpen (par s a m b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt continuous_hgt.abs continuous_const)

theorem convex_par : Convex ℝ (par s a m b) := by
  intro z hz w hw t u ht hu htu
  have e : hgt a m (t • z + u • w) = t * hgt a m z + u * hgt a m w := by
    unfold hgt; simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination (-a) * (1 - htu)
  refine ⟨?_, ?_⟩
  · have := convex_Ioo 0 s hz.1 hw.1 ht hu htu
    simpa [Complex.add_re] using this
  · have h1 := abs_lt.1 hz.2
    have h2 := abs_lt.1 hw.2
    have := convex_Ioo (-b) b ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩ ht hu htu
    rw [e, abs_lt]
    simpa using this

/-- The middle line. -/
def mid (a m : ℝ) (x : ℝ) : ℂ := (x : ℂ) + (a + m * x : ℝ) * Complex.I

theorem mid_re (x : ℝ) : (mid a m x).re = x := by simp [mid]

theorem hgt_mid (x : ℝ) : hgt a m (mid a m x) = 0 := by simp [mid, hgt]

theorem mid_mem (hb : 0 < b) {x : ℝ} (hx : x ∈ Ioo 0 s) : mid a m x ∈ par s a m b :=
  ⟨by rwa [mid_re], by rwa [hgt_mid, abs_zero]⟩

theorem closure_par : closure (par s a m b) ⊆ {w | w.re ∈ Icc 0 s ∧ |hgt a m w| ≤ b} :=
  closure_minimal (fun _ hw => ⟨Ioo_subset_Icc_self hw.1, hw.2.le⟩)
    ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_le continuous_hgt.abs continuous_const))

theorem frontier_par : frontier (par s a m b) ⊆ rim s a m b := by
  intro w hw
  rw [isOpen_par.frontier_eq] at hw
  have h1 := closure_par hw.1
  refine ⟨h1.1, h1.2, ?_⟩
  by_contra h
  push Not at h
  exact hw.2 ⟨⟨lt_of_le_of_ne h1.1.1 (Ne.symm h.1), lt_of_le_of_ne h1.1.2 h.2.1⟩, lt_of_le_of_ne h1.2 h.2.2⟩

theorem mid_frontier (hs : 0 < s) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc 0 s) (h : x = 0 ∨ x = s) : mid a m x ∈ frontier (par s a m b) := by
  rw [isOpen_par.frontier_eq]
  refine ⟨?_, fun h1 => ?_⟩
  · rw [← closure_Ioo hs.ne] at hx
    exact map_mem_closure (by unfold mid; fun_prop) hx fun y hy => mid_mem hb hy
  · have := h1.1
    rw [mid_re] at this
    rcases h with rfl | rfl
    · exact lt_irrefl _ this.1
    · exact lt_irrefl _ this.2

theorem bounded_par : Bornology.IsBounded (par s a m b) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := s + (b + (|a| + |m| * s)))).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_of_pos hz.1.1]; exact hz.1.2.le
  · have h1 : |m * z.re| ≤ |m| * s := by
      rw [abs_mul, abs_of_pos hz.1.1]; exact mul_le_mul_of_nonneg_left hz.1.2.le (abs_nonneg _)
    have h2 := abs_add_le (hgt a m z) (a + m * z.re)
    have h3 := abs_add_le a (m * z.re)
    have e : hgt a m z + (a + m * z.re) = z.im := by unfold hgt; ring
    rw [e] at h2
    linarith [hz.2]

theorem jordan_par (hs : 0 < s) (hb : 0 < b) : LQGMetric.JordanMap.IsJordanCurve (frontier (par s a m b)) := by
  have hne : (interior (par s a m b)).Nonempty := by
    rw [isOpen_par.interior_eq]; exact ⟨_, mid_mem hb (x := s / 2) ⟨by linarith, by linarith⟩⟩
  obtain ⟨h, -, -, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_par hne bounded_par
  refine ⟨h.symm, h.symm.continuous.continuousOn, h.symm.injective.injOn, ?_⟩
  rw [← hf]; exact h.toEquiv.symm_image_image _

theorem comp_par (hs : 0 < s) (hb : 0 < b) :
    mid a m (s / 2) ∈ (frontier (par s a m b))ᶜ ∧ connectedComponentIn (frontier (par s a m b))ᶜ (mid a m (s / 2)) = par s a m b := by
  have h0 : mid a m (s / 2) ∈ par s a m b := mid_mem hb ⟨by linarith, by linarith⟩
  have h1 : par s a m b ⊆ (frontier (par s a m b))ᶜ := fun w hw h => by
    rw [isOpen_par.frontier_eq] at h; exact h.2 hw
  refine ⟨h1 h0, Subset.antisymm ?_ (convex_par.isPreconnected.subset_connectedComponentIn h0 h1)⟩
  have h2 : connectedComponentIn (frontier (par s a m b))ᶜ (mid a m (s / 2)) ⊆ par s a m b ∪ (closure (par s a m b))ᶜ := by
    intro w hw
    have h3 := connectedComponentIn_subset _ _ hw
    rw [isOpen_par.frontier_eq] at h3
    by_cases h4 : w ∈ par s a m b
    · exact Or.inl h4
    · exact Or.inr fun h5 => h3 ⟨h5, h4⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_par isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) h2 ⟨_, mem_connectedComponentIn (h1 h0), h0⟩

/-! ### The coordinate on the frontier -/

/-- The three edges, seen by `climb`. -/
theorem rim_cases (hs : 0 < s) {w : ℂ} (hw : w ∈ rim s a m b) :
    (w.re = 0 ∧ climb s a m b w = |hgt a m w|) ∨ (|hgt a m w| = b ∧ climb s a m b w = b + w.re) ∨
      (w.re = s ∧ climb s a m b w = 2 * b + s - |hgt a m w|) := by
  unfold climb
  rcases hw.2.2 with h | h | h
  · left; refine ⟨h, ?_⟩; rw [h]; ring
  · right; right; refine ⟨h, ?_⟩; rw [h, mul_div_cancel_right₀ _ hs.ne']; ring
  · right; left; refine ⟨h, ?_⟩; rw [h]; ring

theorem climb_nonneg (hs : 0 < s) (hb : 0 < b) {w : ℂ} (hw : w ∈ rim s a m b) : 0 ≤ climb s a m b w := by
  have h1 := hw.1.1
  have h2 := hw.2.1
  rcases rim_cases hs hw with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact abs_nonneg _
  · linarith
  · linarith

theorem climb_inj (hs : 0 < s) {w z : ℂ} (hw : w ∈ rim s a m b) (hz : z ∈ rim s a m b)
    (h : climb s a m b w = climb s a m b z) : w.re = z.re ∧ |hgt a m w| = |hgt a m z| := by
  have h1 := hw.1.1
  have h2 := hw.2.1
  have h3 := hz.1.1
  have h4 := hz.2.1
  have h5 := hw.1.2
  have h6 := hz.1.2
  rcases rim_cases hs hw with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> rcases rim_cases hs hz with ⟨e', h''⟩ | ⟨e', h''⟩ | ⟨e', h''⟩ <;>
    rw [h', h''] at h <;> constructor <;> linarith

theorem climb_left (hs : 0 < s) {w : ℂ} (hw : w ∈ rim s a m b) (h : climb s a m b w < b) : w.re = 0 := by
  have h1 := hw.1.1
  have h2 := hw.2.1
  rcases rim_cases hs hw with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> linarith

theorem climb_mid (hs : 0 < s) {w : ℂ} (hw : w ∈ rim s a m b) (h : b < climb s a m b w) (h0 : climb s a m b w < b + s) : w.re ∈ Ioo 0 s := by
  have h1 := hw.1.1
  have h2 := hw.2.1
  rcases rim_cases hs hw with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> constructor <;> linarith

theorem climb_right (hs : 0 < s) {w : ℂ} (hw : w ∈ rim s a m b) (h : b + s < climb s a m b w) : w.re = s := by
  have h1 := hw.1.2
  have h2 := hw.2.1
  rcases rim_cases hs hw with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> linarith

/-- **One half of the frontier.** A continuous injective half-line in the frontier, from the start to the end, on one side of the middle line,
runs along the first edge, then a long edge, then the last edge. -/
theorem half_run (hs : 0 < s) (hb : 0 < b) {F : ℝ → ℂ} (hc : ContinuousOn F (Ici 0)) (hi : InjOn F (Ici 0))
    (hr : ∀ x ∈ Ici (0 : ℝ), F x ∈ rim s a m b) (h0 : F 0 = mid a m 0) (hlim : Tendsto F atTop (𝓝 (mid a m s))) {σ : ℝ}
    (hσ : ∀ x > 0, 0 < σ * hgt a m (F x)) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ (∀ x > 0, x < x₁ → (F x).re = 0) ∧ (∀ x, x₁ < x → x < x₂ → (F x).re ∈ Ioo 0 s) ∧
      ∀ x, x₂ < x → (F x).re = s := by
  set g : ℝ → ℝ := fun x => climb s a m b (F x) with hg
  have hgc : ContinuousOn g (Ici 0) := continuous_climb.comp_continuousOn hc
  have hg0 : g 0 = 0 := by
    show climb s a m b (F 0) = 0
    rw [h0]; unfold climb; rw [hgt_mid, mid_re]; simp
  have hgi : InjOn g (Ici 0) := by
    have hz : ∀ x ∈ Ici (0 : ℝ), 0 ≤ σ * hgt a m (F x) := fun x hx => by
      rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with h | h
      · rw [← h, h0, hgt_mid, mul_zero]
      · exact (hσ x h).le
    have hσ0 : σ ≠ 0 := fun h => by have := hσ 1 one_pos; rw [h, zero_mul] at this; exact lt_irrefl _ this
    intro x hx y hy h
    obtain ⟨h1, h2⟩ := climb_inj hs (hr x hx) (hr y hy) h
    have h3 : σ * hgt a m (F x) = σ * hgt a m (F y) := by
      rw [← abs_of_nonneg (hz x hx), ← abs_of_nonneg (hz y hy), abs_mul, abs_mul, h2]
    have h4 := mul_left_cancel₀ hσ0 h3
    refine hi hx hy (Complex.ext h1 ?_)
    unfold hgt at h4
    rw [h1] at h4; linarith
  have hgm : ∀ x ∈ Ici (0 : ℝ), ∀ y, x < y → g x < g y := by
    intro x hx y hxy
    have hx0 : (0 : ℝ) ≤ x := hx
    have hy : (0 : ℝ) ≤ y := hx0.trans hxy.le
    exact ContinuousOn.strictMonoOn_of_injOn_Icc hy (by rw [hg0]; exact climb_nonneg hs hb (hr y hy)) (hgc.mono Icc_subset_Ici_self)
      (hgi.mono Icc_subset_Ici_self) ⟨hx0, hxy.le⟩ ⟨hy, le_rfl⟩ hxy
  have hgl : Tendsto g atTop (𝓝 (2 * b + s)) := by
    have h1 := (continuous_climb (s := s) (a := a) (m := m) (b := b)).tendsto (mid a m s)
    have e : climb s a m b (mid a m s) = 2 * b + s := by
      unfold climb; rw [hgt_mid, mid_re, mul_div_cancel_right₀ _ hs.ne', abs_zero]; ring
    rw [e] at h1
    exact h1.comp hlim
  obtain ⟨X, hX, hX0⟩ := ((hgl.eventually_const_lt (show b + s < 2 * b + s by linarith)).and (eventually_ge_atTop 0)).exists
  have hiv : ∀ c ∈ Icc (g 0) (g X), ∃ x ∈ Icc 0 X, g x = c := fun c hcc =>
    intermediate_value_Icc hX0 (hgc.mono Icc_subset_Ici_self) hcc
  obtain ⟨x₁, h1, e1⟩ := hiv b ⟨by rw [hg0]; exact hb.le, by linarith⟩
  obtain ⟨x₂, h2, e2⟩ := hiv (b + s) ⟨by rw [hg0]; linarith, hX.le⟩
  have h01 : 0 < x₁ := lt_of_le_of_ne h1.1 fun h => by rw [← h, hg0] at e1; linarith
  have h12 : x₁ < x₂ := by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with h | h
    · rw [h, e1] at e2; linarith
    · have := hgm x₂ h2.1 x₁ h; linarith
  refine ⟨x₁, x₂, h01, h12, fun x hx hx1 => ?_, fun x hx hx2 => ?_, fun x hx => ?_⟩
  · exact climb_left hs (hr x hx.le) (by have := hgm x hx.le x₁ hx1; rwa [e1] at this)
  · exact climb_mid hs (hr x (h01.trans hx).le) (by have := hgm x₁ h1.1 x hx; rwa [e1] at this)
      (by have := hgm x (h01.trans hx).le x₂ hx2; rwa [e2] at this)
  · exact climb_right hs (hr x (h2.1.trans hx.le)) (by have := hgm x₂ h2.1 x hx; rwa [e2] at this)

end IGBlueprint.Lib.N79_1Pos
