import IGBlueprint.S21Entrance
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib

/-! Copies of the definitions of `IGBlueprint/S34Arc.lean` with identical
bodies (this file must not import that module). -/

def backwardArc (w v : ℝ → ℝ) (s t : ℝ) (e : Side) :=
  let F := radialInv (fun u => w (s+u)) (t-s).toNNReal
  let l := logRatio D F (s-t)
  ∃ δ : ℝ, 0 < δ ∧
    let I := {x | e.sign*(x-v t) ∈ Ioo 0 δ}
    ContinuousOn F (D ∪ cis '' I) ∧ MapsTo F (cis '' I) circle ∧
    ∃ y : ℝ → ℝ, ContinuousOn y I ∧ ∀ x ∈ I,
      cis (y x) = F (cis x) ∧
      Tendsto (fun z => x+(l z).im) (𝓝[D] (cis x)) (𝓝 (y x)) ∧
      0 ≤ e.sign*(y x - v s)

def separatorODE (I : Set ℝ) (w v : ℝ → ℝ) :=
  ContinuousOn w I ∧ ContinuousOn v I ∧
  ∀ t ∈ I, w t - v t ∈ Icc 0 fullTurn ∧
    (w t - v t ∈ Ioo 0 fullTurn →
      HasDerivWithinAt v (-Real.cot ((w t - v t)/2)) I t)

/-- Local bounded variation on small windows around each point of an
interval gives local bounded variation on the interval. -/
theorem lbv_of_local {I : Set ℝ} {v : ℝ → ℝ} (hI : OrdConnected I)
    (h : ∀ u ∈ I, ∃ ε > 0, LocallyBoundedVariationOn v (I ∩ Ioo (u - ε) (u + ε))) :
    LocallyBoundedVariationOn v I := by
  intro a b ha hb
  rcases lt_or_ge b a with hba | hab
  · apply BoundedVariationOn.of_subsingleton
    intro x hx y hy
    exact absurd (hx.2.1.trans hx.2.2) (not_le.2 hba)
  choose! ε hε hloc using h
  have hsub : Icc a b ⊆ I := hI.out ha hb
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun i : I => Ioo ((i : ℝ) - ε i) ((i : ℝ) + ε i)) (fun _ => isOpen_Ioo)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hsub hx⟩, by
      show x ∈ Ioo (x - ε x) (x + ε x)
      exact ⟨by linarith [hε x (hsub hx)], by linarith [hε x (hsub hx)]⟩⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hn
  have hh : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn0.le
  have hhδ : (b - a) / n < δ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  let E : ℕ → ℝ := fun k => a + k * ((b - a) / n)
  have hE : Monotone E := by
    intro i j hij
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hij) hh
    simp only [E]
    linarith
  have hE0 : E 0 = a := by simp [E]
  have hEn : E n = b := by
    simp only [E]
    field_simp
    ring
  have hEmem : ∀ k ≤ n, E k ∈ Icc a b := by
    intro k hk
    constructor
    · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh
      simp only [E]
      linarith
    · rw [← hEn]
      exact hE hk
  have key : ∀ k < n, eVariationOn v (Icc (E k) (E (k + 1))) ≠ ∞ := by
    intro k hk
    have hk1 : E k ∈ Icc a b := hEmem k hk.le
    have hk2 : E (k + 1) ∈ Icc a b := hEmem (k + 1) hk
    obtain ⟨i, hi⟩ := hball (E k) hk1
    have hstep : E (k + 1) - E k = (b - a) / n := by
      simp only [E]
      push_cast
      ring
    have hIcc : Icc (E k) (E (k + 1)) ⊆ Ioo ((i : ℝ) - ε i) ((i : ℝ) + ε i) := by
      intro x hx
      apply hi
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hbv := hloc i i.2 (E k) (E (k + 1))
      ⟨hsub hk1, hIcc ⟨le_rfl, hE (Nat.le_succ k)⟩⟩
      ⟨hsub hk2, hIcc ⟨hE (Nat.le_succ k), le_rfl⟩⟩
    exact BoundedVariationOn.mono hbv (fun x hx =>
      ⟨⟨hsub ⟨(hEmem k hk.le).1.trans hx.1, hx.2.trans (hEmem (k + 1) hk).2⟩, hIcc hx⟩, hx⟩)
  have hsum := eVariationOn.sum' v hE (n := n)
  rw [hE0, hEn] at hsum
  rw [BoundedVariationOn, inter_eq_right.2 hsub, ← hsum]
  exact ENNReal.sum_ne_top.2 fun k hk => key k (Finset.mem_range.1 hk)

/-- A continuous function that increases along a dense set of an
open window increases on the window. -/
theorem monotoneOn_of_dense {I T N : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hT : T ⊆ I) (hc : I ⊆ closure T) (hN : IsOpen N)
    (h : ∀ s ∈ T ∩ N, ∀ t ∈ T ∩ N, s < t → f s ≤ f t) : MonotoneOn f (I ∩ N) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  haveI hxT : (𝓝[T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hc hx.1)
  haveI hyT : (𝓝[T] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hc hy.1)
  have tx : Tendsto f (𝓝[T] x) (𝓝 (f x)) := (hf x hx.1).tendsto.mono_left (nhdsWithin_mono x hT)
  have ty : Tendsto f (𝓝[T] y) (𝓝 (f y)) := (hf y hy.1).tendsto.mono_left (nhdsWithin_mono y hT)
  have tend : Tendsto (fun p : ℝ × ℝ => f p.2 - f p.1) (𝓝[T] x ×ˢ 𝓝[T] y)
      (𝓝 (f y - f x)) := (ty.comp tendsto_snd).sub (tx.comp tendsto_fst)
  have A : T ∩ N ∩ Iio ((x + y) / 2) ∈ 𝓝[T] x :=
    inter_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hN.mem_nhds hx.2)))
      (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
  have B : T ∩ N ∩ Ioi ((x + y) / 2) ∈ 𝓝[T] y :=
    inter_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hN.mem_nhds hy.2)))
      (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith)))
  have ev : ∀ᶠ p in 𝓝[T] x ×ˢ 𝓝[T] y, 0 ≤ f p.2 - f p.1 := by
    filter_upwards [prod_mem_prod A B] with p hp
    exact sub_nonneg.2 (h p.1 hp.1.1 p.2 hp.2.1 (lt_trans hp.1.2 hp.2.2))
  exact sub_nonneg.1 (ge_of_tendsto tend ev)

theorem side_sign_mul_self (e : Side) : e.sign * e.sign = 1 := by
  cases e <;> norm_num [Side.sign]

theorem abs_side_sign (e : Side) : |e.sign| = 1 := by
  cases e <;> norm_num [Side.sign]

/-- Reduction of 34.1: the separator ODE off coincidences together with
one-sided monotonicity near each coincidence (along the dense cuts)
gives locally bounded variation. The monotonicity near `w = v`
(resp. `w = v + 2π`) is what the backward-arc hypothesis provides through
the boundary Loewner flow. -/
theorem n34_1_of_local_monotone (I : Set ℝ) (w v : ℝ → ℝ) (hI : OrdConnected I)
    (hs : separatorODE I w v) (T : Set ℝ) (hd : T ⊆ I) (hc : I ⊆ closure T)
    (hm : ∀ u ∈ I, ∀ e : Side, w u - v u = e.select 0 fullTurn →
      ∃ N ∈ 𝓝 u, ∀ s ∈ T ∩ N, ∀ t ∈ T ∩ N, s < t → 0 ≤ e.sign * (v t - v s)) :
    LocallyBoundedVariationOn v I := by
  obtain ⟨hw, hv, hode⟩ := hs
  have hft : fullTurn = 2 * π := by unfold fullTurn; ring
  apply lbv_of_local hI
  intro u hu
  -- collision case, shared by both sides
  have hcoll : ∀ e : Side, w u - v u = e.select 0 fullTurn →
      ∃ ε > 0, LocallyBoundedVariationOn v (I ∩ Ioo (u - ε) (u + ε)) := by
    intro e he
    obtain ⟨N, hN, hmon⟩ := hm u hu e he
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
    have hsub : Ioo (u - ε) (u + ε) ⊆ N := by
      rw [← Real.ball_eq_Ioo]
      exact hball
    have hmono : MonotoneOn (fun x => e.sign * v x) (I ∩ Ioo (u - ε) (u + ε)) := by
      apply monotoneOn_of_dense (continuousOn_const.mul hv) hd hc isOpen_Ioo
      intro s hs t ht hst
      have := hmon s ⟨hs.1, hsub hs.2⟩ t ⟨ht.1, hsub ht.2⟩ hst
      rw [mul_sub] at this
      show e.sign * v s ≤ e.sign * v t
      linarith
    have hlip : LipschitzWith 1 (fun y : ℝ => e.sign * y) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_side_sign]
        simp
    have key := hlip.comp_locallyBoundedVariationOn hmono.locallyBoundedVariationOn
    refine ⟨ε, hε, ?_⟩
    have hfun : v = (fun y : ℝ => e.sign * y) ∘ (fun x => e.sign * v x) := by
      funext x
      show v x = e.sign * (e.sign * v x)
      rw [← mul_assoc, side_sign_mul_self, one_mul]
    rw [hfun]
    exact key
  have hmem := (hode u hu).1
  by_cases h0 : w u - v u = 0
  · exact hcoll Side.left (by simp [Side.select, h0])
  by_cases h1 : w u - v u = fullTurn
  · exact hcoll Side.right (by simp [Side.select, h1])
  -- off coincidences: the ODE gives a local Lipschitz bound
  have hc0 : 0 < w u - v u := lt_of_le_of_ne hmem.1 (Ne.symm h0)
  have hc1 : w u - v u < 2 * π := hft ▸ lt_of_le_of_ne hmem.2 h1
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < w u - v u ∧ η < 2 * π - (w u - v u) :=
    ⟨min (w u - v u) (2 * π - (w u - v u)) / 2,
      half_pos (lt_min hc0 (by linarith)),
      by linarith [min_le_left (w u - v u) (2 * π - (w u - v u))],
      by linarith [min_le_right (w u - v u) (2 * π - (w u - v u))]⟩
  have hdc : ContinuousWithinAt (fun t => w t - v t) I u := (hw u hu).sub (hv u hu)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hdc η hη0
  let K := Icc (w u - v u - η) (w u - v u + η)
  have hK : ∀ x ∈ K, 0 < x / 2 ∧ x / 2 < π := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hcot : ContinuousOn (fun x : ℝ => Real.cot (x / 2)) K := by
    have : ContinuousOn (fun x : ℝ => Real.cos (x / 2) / Real.sin (x / 2)) K :=
      ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun x hx => (Real.sin_pos_of_pos_of_lt_pi (hK x hx).1 (hK x hx).2).ne')
    exact this.congr (fun x _ => Real.cot_eq_cos_div_sin _)
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcot
  have hnear : ∀ t ∈ I ∩ Ioo (u - δ) (u + δ), w t - v t ∈ K := by
    intro t ht
    have h1 := hδ' ht.1 (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [ht.2.1, ht.2.2])
    simp only [Real.dist_eq, abs_sub_lt_iff] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hconv : Convex ℝ (I ∩ Ioo (u - δ) (u + δ)) :=
    (hI.convex (𝕜 := ℝ)).inter (convex_Ioo _ _)
  have hderiv : ∀ t ∈ I ∩ Ioo (u - δ) (u + δ),
      HasDerivWithinAt v (-Real.cot ((w t - v t) / 2)) (I ∩ Ioo (u - δ) (u + δ)) t := by
    intro t ht
    have hk := hnear t ht
    refine ((hode t ht.1).2 ?_).mono inter_subset_left
    rw [hft]
    constructor <;> linarith [hk.1, hk.2]
  have hbound : ∀ t ∈ I ∩ Ioo (u - δ) (u + δ),
      ‖-Real.cot ((w t - v t) / 2)‖₊ ≤ C.toNNReal := by
    intro t ht
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_neg]
    exact (hC _ (hnear t ht)).trans (Real.le_coe_toNNReal C)
  have hlip := hconv.lipschitzOnWith_of_nnnorm_hasDerivWithin_le hderiv hbound
  exact ⟨δ, hδ, hlip.locallyBoundedVariationOn⟩

/-! ### Boundary flow comparison near a coincidence

A boundary point following `θ' = -cot ((W - θ)/2)` strictly between two
copies of the driver moves away from the nearer copy. On a short window
(driver oscillation at most `π/4`) a point ending within `π/2` to the left
of the driver has moved left throughout, and symmetrically on the right. -/

theorem cot_pos_of_mem {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) : 0 < Real.cot α := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))

theorem cot_neg_of_mem {α : ℝ} (h0 : π / 2 < α) (h1 : α < π) : Real.cot α < 0 := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h1)

theorem flow_antitone {a b c : ℝ} (hac : a ≤ c) {W θ : ℝ → ℝ}
    (hθc : ContinuousOn θ (Icc a b))
    (hder : ∀ r ∈ Icc a b, HasDerivWithinAt θ (-Real.cot ((W r - θ r) / 2)) (Icc a b) r)
    (h : ∀ r ∈ Ioo c b, -π < θ r - W r ∧ θ r - W r < 0) : AntitoneOn θ (Icc c b) := by
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c b) (hθc.mono hsub)
  · intro r hr
    rw [interior_Icc] at hr ⊢
    exact (hder r (hsub (Ioo_subset_Icc_self hr))).mono (Ioo_subset_Icc_self.trans hsub)
  · intro r hr
    rw [interior_Icc] at hr
    have := h r hr
    exact neg_nonpos.2 (cot_pos_of_mem (by linarith) (by linarith)).le

theorem flow_monotone {a b c : ℝ} (hac : a ≤ c) {W θ : ℝ → ℝ}
    (hθc : ContinuousOn θ (Icc a b))
    (hder : ∀ r ∈ Icc a b, HasDerivWithinAt θ (-Real.cot ((W r - θ r) / 2)) (Icc a b) r)
    (h : ∀ r ∈ Ioo c b, -(2 * π) < θ r - W r ∧ θ r - W r < -π) : MonotoneOn θ (Icc c b) := by
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c b) (hθc.mono hsub)
  · intro r hr
    rw [interior_Icc] at hr ⊢
    exact (hder r (hsub (Ioo_subset_Icc_self hr))).mono (Ioo_subset_Icc_self.trans hsub)
  · intro r hr
    rw [interior_Icc] at hr
    have := h r hr
    exact neg_nonneg.2 (cot_neg_of_mem (by linarith) (by linarith)).le

/-- Left of the driver: the point moved left over the window. -/
theorem flow_left {a b : ℝ} (hab : a ≤ b) {W θ : ℝ → ℝ}
    (hθc : ContinuousOn θ (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hband : ∀ r ∈ Icc a b, θ r ∈ Ioo (W r - 2 * π) (W r))
    (hder : ∀ r ∈ Icc a b, HasDerivWithinAt θ (-Real.cot ((W r - θ r) / 2)) (Icc a b) r)
    (hosc : ∀ r ∈ Icc a b, |W r - W b| ≤ π / 4)
    (hend : -(π / 2) ≤ θ b - W b) : θ b ≤ θ a := by
  have hgt : ∀ r ∈ Icc a b, -π < θ r - W r := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨r, hr, hrle⟩ := hcon
    have hclosed : IsClosed (Icc a b ∩ (fun r => θ r - W r) ⁻¹' Iic (-π)) :=
      (hθc.sub hWc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    obtain ⟨r₀, hr₀, hmax⟩ :=
      (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isGreatest
        ⟨r, hr, hrle⟩
    have hr₀le : θ r₀ - W r₀ ≤ -π := hr₀.2
    have hr₀b : r₀ < b := by
      rcases hr₀.1.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hr₀le
        linarith [Real.pi_pos]
    have hanti := flow_antitone hr₀.1.1 hθc hder (fun q hq => by
      have hqI : q ∈ Icc a b := ⟨hr₀.1.1.trans hq.1.le, hq.2.le⟩
      refine ⟨?_, by linarith [(hband q hqI).2]⟩
      by_contra hq'
      push_neg at hq'
      have := hmax ⟨hqI, hq'⟩
      linarith [hq.1])
    have h1 : θ b ≤ θ r₀ := hanti ⟨le_rfl, hr₀b.le⟩ ⟨hr₀b.le, le_rfl⟩ hr₀b.le
    have h2 := abs_le.1 (hosc r₀ hr₀.1)
    linarith [Real.pi_pos, h2.1, h2.2]
  have hanti := flow_antitone le_rfl hθc hder (fun q hq =>
    ⟨hgt q (Ioo_subset_Icc_self hq), by linarith [(hband q (Ioo_subset_Icc_self hq)).2]⟩)
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Right of the lower driver copy: the point moved right over the window. -/
theorem flow_right {a b : ℝ} (hab : a ≤ b) {W θ : ℝ → ℝ}
    (hθc : ContinuousOn θ (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hband : ∀ r ∈ Icc a b, θ r ∈ Ioo (W r - 2 * π) (W r))
    (hder : ∀ r ∈ Icc a b, HasDerivWithinAt θ (-Real.cot ((W r - θ r) / 2)) (Icc a b) r)
    (hosc : ∀ r ∈ Icc a b, |W r - W b| ≤ π / 4)
    (hend : θ b - W b ≤ -(3 * π / 2)) : θ a ≤ θ b := by
  have hlt : ∀ r ∈ Icc a b, θ r - W r < -π := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨r, hr, hrle⟩ := hcon
    have hclosed : IsClosed (Icc a b ∩ (fun r => θ r - W r) ⁻¹' Ici (-π)) :=
      (hθc.sub hWc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨r₀, hr₀, hmax⟩ :=
      (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isGreatest
        ⟨r, hr, hrle⟩
    have hr₀le : -π ≤ θ r₀ - W r₀ := hr₀.2
    have hr₀b : r₀ < b := by
      rcases hr₀.1.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hr₀le
        linarith [Real.pi_pos]
    have hmono := flow_monotone hr₀.1.1 hθc hder (fun q hq => by
      have hqI : q ∈ Icc a b := ⟨hr₀.1.1.trans hq.1.le, hq.2.le⟩
      refine ⟨by linarith [(hband q hqI).1], ?_⟩
      by_contra hq'
      push_neg at hq'
      have := hmax ⟨hqI, hq'⟩
      linarith [hq.1])
    have h1 : θ r₀ ≤ θ b := hmono ⟨le_rfl, hr₀b.le⟩ ⟨hr₀b.le, le_rfl⟩ hr₀b.le
    have h2 := abs_le.1 (hosc r₀ hr₀.1)
    linarith [Real.pi_pos, h2.1, h2.2]
  have hmono := flow_monotone le_rfl hθc hder (fun q hq =>
    ⟨by linarith [(hband q (Ioo_subset_Icc_self hq)).1], hlt q (Ioo_subset_Icc_self hq)⟩)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- The boundary-flow form of the backward-arc hypothesis: every point of
the surviving arc near `v t` follows the boundary Loewner equation back
to the earlier circle, strictly between two driver copies, and lands at
its lifted image `y x`. -/
def BackwardFlow (w v : ℝ → ℝ) (s t : ℝ) (e : Side) : Prop :=
  ∃ δ > 0, ∃ y : ℝ → ℝ, ∀ x, e.sign * (x - v t) ∈ Ioo 0 δ →
    0 ≤ e.sign * (y x - v s) ∧
    (x ∈ Ioo (w t - 2 * π) (w t) → ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc s t) ∧ θ t = x ∧
      θ s = y x ∧ (∀ r ∈ Icc s t, θ r ∈ Ioo (w r - 2 * π) (w r)) ∧
      ∀ r ∈ Icc s t, HasDerivWithinAt θ (-Real.cot ((w r - θ r) / 2)) (Icc s t) r)

theorem step_left {w v : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hw : ContinuousOn w (Icc s t))
    (hosc : ∀ r ∈ Icc s t, |w r - w t| ≤ π / 4) (h0 : 0 ≤ w t - v t)
    (h1 : w t - v t < π / 8) (hf : BackwardFlow w v s t Side.left) : v t ≤ v s := by
  obtain ⟨δ, hδ, y, hy⟩ := hf
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < min δ (min (π / 8) (v t - v s)) :=
    lt_min hδ (lt_min (by positivity) (by linarith))
  obtain ⟨ε, hε0, hεδ, hεπ, hεv⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < π / 8 ∧ ε < v t - v s :=
    ⟨min δ (min (π / 8) (v t - v s)) / 2, by linarith,
      by linarith [min_le_left δ (min (π / 8) (v t - v s))],
      by linarith [min_le_right δ (min (π / 8) (v t - v s)),
        min_le_left (π / 8) (v t - v s)],
      by linarith [min_le_right δ (min (π / 8) (v t - v s)),
        min_le_right (π / 8) (v t - v s)]⟩
  have hx : Side.left.sign * (v t - ε - v t) ∈ Ioo 0 δ := by
    show (-1 : ℝ) * (v t - ε - v t) ∈ Ioo 0 δ
    constructor <;> linarith
  obtain ⟨hys, hflow⟩ := hy (v t - ε) hx
  have hys' : y (v t - ε) ≤ v s := by
    have : (0 : ℝ) ≤ -1 * (y (v t - ε) - v s) := hys
    linarith
  obtain ⟨θ, hθc, hθt, hθs, hθband, hθder⟩ :=
    hflow ⟨by linarith [Real.pi_pos], by linarith⟩
  have := flow_left hst.le hθc hw hθband hθder hosc (by rw [hθt]; linarith)
  rw [hθt, hθs] at this
  linarith

theorem step_right {w v : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hw : ContinuousOn w (Icc s t))
    (hosc : ∀ r ∈ Icc s t, |w r - w t| ≤ π / 4) (h0 : w t - v t ≤ 2 * π)
    (h1 : 2 * π - π / 8 < w t - v t) (hf : BackwardFlow w v s t Side.right) :
    v s ≤ v t := by
  obtain ⟨δ, hδ, y, hy⟩ := hf
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < min δ (min (π / 8) (v s - v t)) :=
    lt_min hδ (lt_min (by positivity) (by linarith))
  obtain ⟨ε, hε0, hεδ, hεπ, hεv⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < π / 8 ∧ ε < v s - v t :=
    ⟨min δ (min (π / 8) (v s - v t)) / 2, by linarith,
      by linarith [min_le_left δ (min (π / 8) (v s - v t))],
      by linarith [min_le_right δ (min (π / 8) (v s - v t)),
        min_le_left (π / 8) (v s - v t)],
      by linarith [min_le_right δ (min (π / 8) (v s - v t)),
        min_le_right (π / 8) (v s - v t)]⟩
  have hx : Side.right.sign * (v t + ε - v t) ∈ Ioo 0 δ := by
    show (1 : ℝ) * (v t + ε - v t) ∈ Ioo 0 δ
    constructor <;> linarith
  obtain ⟨hys, hflow⟩ := hy (v t + ε) hx
  have hys' : v s ≤ y (v t + ε) := by
    have : (0 : ℝ) ≤ 1 * (y (v t + ε) - v s) := hys
    linarith
  obtain ⟨θ, hθc, hθt, hθs, hθband, hθder⟩ :=
    hflow ⟨by linarith, by linarith [Real.pi_pos]⟩
  have := flow_right hst.le hθc hw hθband hθder hosc (by rw [hθt]; linarith [Real.pi_pos])
  rw [hθt, hθs] at this
  linarith

/-- 34.1 from the boundary-flow form of the backward-arc hypothesis. -/
theorem n34_1_of_flow (I : Set ℝ) (w v : ℝ → ℝ) (hI : OrdConnected I)
    (hs : separatorODE I w v) (T : Set ℝ) (hd : T ⊆ I) (hc : I ⊆ closure T)
    (hl : ∀ u ∈ I, ∀ e : Side, w u - v u = e.select 0 fullTurn →
      ∃ N ∈ 𝓝 u, ∀ s ∈ T ∩ N, ∀ t ∈ T ∩ N, s < t → backwardArc w v s t e)
    (hflow : ∀ s t, s < t → ContinuousOn w (Icc s t) → ∀ e : Side,
      backwardArc w v s t e → BackwardFlow w v s t e) :
    LocallyBoundedVariationOn v I := by
  have hs' := hs
  obtain ⟨hw, hv, hode⟩ := hs'
  have hft : fullTurn = 2 * π := by unfold fullTurn; ring
  apply n34_1_of_local_monotone I w v hI hs T hd hc
  intro u hu e he
  obtain ⟨N, hN, hNarc⟩ := hl u hu e he
  obtain ⟨ρ₁, hρ₁, hw1⟩ := Metric.continuousWithinAt_iff.1 (hw u hu) (π / 8) (by positivity)
  obtain ⟨ρ₂, hρ₂, hd1⟩ :=
    Metric.continuousWithinAt_iff.1 ((hw u hu).sub (hv u hu)) (π / 8) (by positivity)
  refine ⟨N ∩ Metric.ball u (min ρ₁ ρ₂),
    inter_mem hN (Metric.ball_mem_nhds _ (lt_min hρ₁ hρ₂)), ?_⟩
  intro s hsN t htN hst
  have hsI : s ∈ I := hd hsN.1
  have htI : t ∈ I := hd htN.1
  have harc := hNarc s ⟨hsN.1, hsN.2.1⟩ t ⟨htN.1, htN.2.1⟩ hst
  have hsub : Icc s t ⊆ I := hI.out hsI htI
  have hwst : ContinuousOn w (Icc s t) := hw.mono hsub
  have hF := hflow s t hst hwst e harc
  have hball : ∀ r ∈ Icc s t, dist r u < min ρ₁ ρ₂ := by
    intro r hr
    have h1 : dist s u < min ρ₁ ρ₂ := hsN.2.2
    have h2 : dist t u < min ρ₁ ρ₂ := htN.2.2
    rw [Real.dist_eq] at h1 h2 ⊢
    exact abs_lt.2 ⟨by linarith [(abs_lt.1 h1).1, hr.1], by linarith [(abs_lt.1 h2).2, hr.2]⟩
  have hwr : ∀ r ∈ Icc s t, |w r - w u| < π / 8 := fun r hr => by
    have := hw1 (hsub hr) (lt_of_lt_of_le (hball r hr) (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have hdr : ∀ r ∈ Icc s t, |(w r - v r) - (w u - v u)| < π / 8 := fun r hr => by
    have := hd1 (hsub hr) (lt_of_lt_of_le (hball r hr) (min_le_right _ _))
    rwa [Real.dist_eq] at this
  have hosc : ∀ r ∈ Icc s t, |w r - w t| ≤ π / 4 := fun r hr => by
    have h1 := abs_lt.1 (hwr r hr)
    have h2 := abs_lt.1 (hwr t ⟨hst.le, le_rfl⟩)
    rw [abs_le]
    constructor <;> linarith
  have htt := abs_lt.1 (hdr t ⟨hst.le, le_rfl⟩)
  have hmem := (hode t htI).1
  rw [hft] at hmem
  cases e with
  | left =>
    have he' : w u - v u = 0 := by simpa [Side.select] using he
    have := step_left hst hwst hosc hmem.1 (by linarith [htt.2]) hF
    show 0 ≤ (-1 : ℝ) * (v t - v s)
    linarith
  | right =>
    have he' : w u - v u = 2 * π := by simpa [Side.select, hft] using he
    have := step_right hst hwst hosc hmem.2 (by linarith [htt.1]) hF
    show 0 ≤ (1 : ℝ) * (v t - v s)
    linarith

end IGBlueprint.Lib
