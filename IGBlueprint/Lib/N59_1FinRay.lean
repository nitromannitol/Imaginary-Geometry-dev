import IGBlueprint.Lib.N59_1FinCol

/-!
# Node 59.1: the free real points of a chart

`Slit.single`: a point which is not in the closed set has one preimage. `Tip.ray_pos`, `Tip.ray_surj`, `Tip.ray_mono`: the free ray
of a chart with a real tip runs over the free ray in order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open QuantumZipper (Hbar)

variable {r y : ℝ} {σ : Side} {T : Set ℂ} {a : ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ}

theorem real_mem (x : ℝ) : (x : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (x : ℂ).im; simp

theorem real_of {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem side_cases (σ : Side) {x : ℝ} (hx : x ≠ 0) : x ∈ σ.ray ∨ ∃ s : Side, x ∈ s.ray ∧ s.sign = -σ.sign := by
  rcases hx.lt_or_gt with h | h <;> cases σ
  · exact Or.inl (by show (0 : ℝ) < -1 * x; linarith)
  · exact Or.inr ⟨.left, by show (0 : ℝ) < -1 * x; linarith, rfl⟩
  · exact Or.inr ⟨.right, by show (0 : ℝ) < 1 * x; linarith, by simp [Side.sign]⟩
  · exact Or.inl (by show (0 : ℝ) < 1 * x; linarith)

/-- A free real point of the chart. -/
theorem Slit.free_real (h : Slit r T a f θ) {x : ℝ} (hn : f x ∉ T) :
    x ≠ 0 ∧ (f x).im = 0 ∧ ∀ s : Side, x ∈ s.ray → 0 < s.sign * ((f x).re - r) := by
  have h0 : x ≠ 0 := fun e => hn (by rw [e, Complex.ofReal_zero, h.tip]; exact h.mem)
  have key : ∀ s : Side, x ∈ s.ray → (f x).im = 0 ∧ 0 < s.sign * ((f x).re - r) := fun s hs => (h.bd s x hs).resolve_left hn
  refine ⟨h0, ?_, fun s hs => (key s hs).2⟩
  rcases side_cases .left h0 with h1 | ⟨s, h1, -⟩
  · exact (key _ h1).1
  · exact (key _ h1).1

theorem tendsto_real (h : Plate f θ) (x : ℝ) : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (f x)) :=
  (h.cont x (real_mem x)).tendsto.mono_left (nhdsWithin_mono _ H_sub)

theorem neBot_real (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh (by simp))

/-- Close to a free real point the half-plane is in the image. -/
theorem Slit.half_disk (h : Slit r T a f θ) {x : ℝ} {w : ℝ} (hx : f x = w) (hn : (w : ℂ) ∉ T) :
    ∃ ε > 0, ball (w : ℂ) ε ∩ H ⊆ f '' H := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h.closed.isOpen_compl _ hn
  refine ⟨ε, hε, h.grab ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected inter_subset_right (fun z hz => hb hz.1) ?_⟩
  have := neBot_real x
  have h1 := tendsto_real h.plate x
  rw [hx] at h1
  obtain ⟨z, hz, hz'⟩ := ((h1.eventually (ball_mem_nhds _ hε)).and self_mem_nhdsWithin).exists
  exact ⟨f z, ⟨hz, h.plate.up hz'⟩, mem_image_of_mem f hz'⟩

/-- **One preimage.** -/
theorem Slit.single (h : Slit r T a f θ) {z w : ℂ} (hz : z ∈ Hbar) (hw : w ∈ Hbar) (he : f z = f w) (hn : f z ∉ T) : z = w := by
  have aux : ∀ {z w : ℂ}, z ∈ H → w ∈ Hbar → f z = f w → f z ∉ T → z = w := by
    intro z w hz hw he hn
    rcases (show (0 : ℝ) ≤ w.im from hw).eq_or_lt with h1 | h1
    · exfalso
      have h2 := real_of h1.symm
      have h3 : 0 < (f z).im := h.plate.up hz
      rw [he, h2] at h3 hn
      rw [(h.free_real hn).2.1] at h3
      exact lt_irrefl _ h3
    · exact h.plate.inj hz h1 he
  rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h1 | h1
  swap
  · exact aux h1 hw he hn
  rcases (show (0 : ℝ) ≤ w.im from hw).eq_or_lt with h2 | h2
  swap
  · exact (aux h2 hz he.symm (he ▸ hn)).symm
  have e1 := real_of h1.symm
  have e2 := real_of h2.symm
  set x₁ := z.re
  set x₂ := w.re
  have hn' : f x₁ ∉ T := e1 ▸ hn
  set v := (f x₁).re with hv
  have hv1 : f x₁ = v := real_of (h.free_real hn').2.1
  obtain ⟨ε, hε, hb⟩ := h.half_disk hv1 (hv1 ▸ hn')
  obtain ⟨G, δ, hδ, -, h3, h4, -⟩ := collar h.plate (ψ := fun z => z) (p := v) hε continuousOn_id differentiableOn_id
    (fun z hz => hb hz) (fun _ _ _ _ e => e) (fun y _ hy => by
      obtain ⟨u, hu, e⟩ := hy
      have h5 : 0 < (f u).im := h.plate.up hu
      rw [e, Complex.ofReal_im] at h5; exact lt_irrefl _ h5)
  have hG : Tendsto G (𝓝 (v : ℂ)) (𝓝 (G v)) := (h3.diff.continuousOn.continuousAt (ball_mem_nhds _ hδ)).tendsto
  have key : ∀ x : ℝ, f x = v → (x : ℂ) = G v := fun x hx => by
    have := neBot_real x
    have h5 := tendsto_real h.plate x
    rw [hx] at h5
    have h6 : Tendsto (fun z : ℂ => z) (𝓝[H] (x : ℂ)) (𝓝 (x : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h6 ((hG.comp h5).congr' ?_)
    filter_upwards [h5.eventually (ball_mem_nhds _ hδ), self_mem_nhdsWithin] with z hz hz'
    show G (f z) = z
    rw [h4 _ hz (h.plate.up hz'), inv_left h.plate hz']
  rw [e1, e2, key x₁ hv1, key x₂ (by rw [← e2, ← he, e1, hv1])]

/-- The position on the free ray. -/
def pos (σ : Side) (f : ℂ → ℂ) (y s : ℝ) : ℝ := σ.sign * ((f ((σ.sign * s : ℝ) : ℂ)).re - y)

theorem ray_of (σ : Side) {s : ℝ} (hs : 0 < s) : σ.sign * s ∈ σ.ray := by
  show 0 < σ.sign * (σ.sign * s); rwa [← mul_assoc, sign_sq, one_mul]

theorem of_ray {x : ℝ} : σ.sign * (σ.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]

variable (h : Tip r σ T y f θ)
include h

theorem Tip.im_ray {x : ℝ} (hx : x ∈ σ.ray) : (f x).im = 0 := (h.free_real (h.free x hx)).2.1

theorem Tip.pos_cont : Continuous (pos σ f y) := by
  have h1 : Continuous fun s : ℝ => f ((σ.sign * s : ℝ) : ℂ) :=
    h.plate.cont.comp_continuous (by fun_prop) fun s => real_mem _
  exact continuous_const.mul ((Complex.continuous_re.comp h1).sub continuous_const)

theorem Tip.pos_zero : pos σ f y 0 = 0 := by
  unfold pos; rw [mul_zero, Complex.ofReal_zero, h.tip, Complex.ofReal_re, sub_self, mul_zero]

theorem Tip.pos_top : Tendsto (pos σ f y) atTop atTop := by
  have h1 : Tendsto (fun s : ℝ => ((σ.sign * s : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun s => real_mem _)⟩
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_ tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul]
    exact le_abs_self s
  have h2 := h.plate.far.comp h1
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(|r| + |r - y|)) h2)
  filter_upwards [eventually_gt_atTop 0] with s hs
  have h3 := h.free_real (h.free _ (ray_of σ hs))
  have h4 := h3.2.2 σ (ray_of σ hs)
  show ‖f ((σ.sign * s : ℝ) : ℂ)‖ + -(|r| + |r - y|) ≤ σ.sign * ((f ((σ.sign * s : ℝ) : ℂ)).re - y)
  rw [real_of h3.2.1, Complex.norm_real, Real.norm_eq_abs]
  set v := (f ((σ.sign * s : ℝ) : ℂ)).re
  rw [Complex.ofReal_re]
  have h5 : |v| ≤ |v - r| + |r| := by have := abs_add_le (v - r) r; rwa [sub_add_cancel] at this
  have h6 : |v - r| = σ.sign * (v - r) := by
    cases σ <;> simp only [Side.sign, neg_one_mul, one_mul] at h4 ⊢
    · exact abs_of_neg (by linarith)
    · exact abs_of_pos h4
  have h7 : -|r - y| ≤ σ.sign * (r - y) := by
    cases σ <;> simp only [Side.sign, neg_one_mul, one_mul]
    · linarith [le_abs_self (r - y)]
    · exact neg_abs_le _
  linarith [mul_sub σ.sign v r, mul_sub σ.sign r y, mul_sub σ.sign v y]

theorem Tip.pos_inj {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (he : pos σ f y s = pos σ f y t) : s = t := by
  have hn := h.free _ (ray_of σ hs)
  have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
  have h1 : (f ((σ.sign * s : ℝ) : ℂ)).re = (f ((σ.sign * t : ℝ) : ℂ)).re := by have := mul_left_cancel₀ hσ he; linarith
  have h2 : (f ((σ.sign * t : ℝ) : ℂ)).im = 0 := by
    rcases ht.eq_or_lt with e | e
    · rw [← e, mul_zero, Complex.ofReal_zero, h.tip, Complex.ofReal_im]
    · exact h.im_ray (ray_of σ e)
  have h3 := h.single (real_mem _) (real_mem _) (Complex.ext h1 ((h.im_ray (ray_of σ hs)).trans h2.symm)) hn
  exact mul_left_cancel₀ hσ (Complex.ofReal_injective h3)

theorem Tip.pos_pos {s : ℝ} (hs : 0 < s) : 0 < pos σ f y s := by
  by_contra hn
  rw [not_lt] at hn
  obtain ⟨t, h1, h2⟩ := ((h.pos_top.eventually (eventually_gt_atTop 0)).and (eventually_gt_atTop s)).exists
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc h2.le h.pos_cont.continuousOn ⟨hn, h1.le⟩
  have := h.pos_inj (hs.trans_le hu.1) le_rfl (hu'.trans h.pos_zero.symm)
  exact (hs.trans_le hu.1).ne' this

/-- The free ray runs over all points after the tip. -/
theorem Tip.pos_surj {v : ℝ} (hv : 0 < v) : ∃ s > 0, pos σ f y s = v := by
  obtain ⟨t, h1, h2⟩ := ((h.pos_top.eventually (eventually_gt_atTop v)).and (eventually_gt_atTop 0)).exists
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc h2.le h.pos_cont.continuousOn ⟨h.pos_zero.trans_le hv.le, h1.le⟩
  refine ⟨u, lt_of_le_of_ne hu.1 fun e => ?_, hu'⟩
  rw [← e, h.pos_zero] at hu'
  exact hv.ne hu'

/-- The free ray runs in order. -/
theorem Tip.pos_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : pos σ f y s ≤ pos σ f y t := by
  rcases hs.eq_or_lt with e | hs
  · rw [← e, h.pos_zero]
    rcases (hs.trans hst).eq_or_lt with e' | e'
    · rw [← e', h.pos_zero]
    · exact (h.pos_pos e').le
  by_contra hn
  rw [not_le] at hn
  obtain ⟨u, h1, h2⟩ := ((h.pos_top.eventually (eventually_gt_atTop (pos σ f y s))).and (eventually_gt_atTop t)).exists
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc h2.le h.pos_cont.continuousOn ⟨hn.le, h1.le⟩
  have h3 := h.pos_inj hs (hs.le.trans (hst.trans hv.1)) hv'.symm
  rw [← h3] at hv
  rw [le_antisymm hst hv.1] at hn
  exact lt_irrefl _ hn

end IGBlueprint.Lib.N59_1Fin
