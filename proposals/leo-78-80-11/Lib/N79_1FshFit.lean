import IGBlueprint.Lib.N79_1FshRet
import IGBlueprint.Lib.N79_1FshTip
import IGBlueprint.Lib.N79_1FogeoRds
import IGBlueprint.Lib.N79_1FsvClk
import IGBlueprint.Lib.N79_1FotStp
import IGBlueprint.Lib.N23_1AccessAtCut

/-!
# `HullStep` of 79.1, part 3: every path of `Carries` fits the two lines

`Good k n`: the facts of the sample which are used. `clock_after`: the clock runs after the last closing time. `start_out`: before the times of the path the second line is
not outside the stub (`no_return`). `fit`: the driver of the path is `Fit`; the tip is continuous, since it is the lift of the second line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fsh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fogeo IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)
open IGBlueprint.Lib.N79_1Fot (Fit ncis rot_mem)

/-- The facts of the sample. -/
structure Good (p : PairParameters) (k : Smp p) (n : ℤ) : Prop where
  fine1 : Fine (one p k)
  fine2 : Fine (two p k)
  mid : Mid (one p k).tipLog (deck n ∘ (two p k).tipLog)
  once : ∀ u, (one p k).η u = (one p k).η 1 → u = 1

variable {p : PairParameters} {v : ℝ} {k : Smp p} {n : ℤ} {Y : Radial} {T : ℝ≥0 → ℝ} {F : Flattening}

/-- The second line in the disc, at its own time `r`. -/
def lft (p : PairParameters) (v : ℝ) (k : Smp p) (n : ℤ) (F : Flattening) (r : ℝ) : ℂ :=
  cis (v - (one p k).v 1) * Complex.exp (Complex.I * cov (one p k) F (deck n ∘ (two p k).tipLog) r)

section
variable (G : Good p k n) (hF : Straight F (deck n ∘ (two p k).tipLog)) (hY : Carries p v k Y) (hT : Clock p v k Y T)
include G

omit hF in
theorem line_exp (r : ℝ) : Complex.exp ((deck n ∘ (two p k).tipLog) r) = (two p k).η r := by
  show Complex.exp (deck n ((two p k).tipLog r)) = _
  rw [N79_1Fogeo.exp_deck, G.fine2.exp]

/-- The chart of the stub is one-to-one on the disc without the centre. -/
theorem chart_inj {x y : ℂ} (hx : x ∈ D \ {0}) (hy : y ∈ D \ {0}) (h : N79_1Fog.chart p v k x = N79_1Fog.chart p v k y) : x = y := by
  have hE := (gen_disk G.fine1.gen 1).1
  have hne : ∀ z ∈ D \ {0}, (one p k).inv 1 (pt (cis (rot p v k) * z)) = pt (N79_1Fog.chart p v k z) := fun z hz => by
    refine (SectorSeparation.pt_value_of_ne fun h0 => ?_).symm
    rw [← (gen_disk G.fine1.gen 1).2.1] at h0
    have h1 := OnePoint.coe_injective (hE.1.2.2.1.injOn (mem_image_of_mem pt (rot_mem hz.1)) (mem_image_of_mem pt (mem_ball_self one_pos)) h0)
    exact (mul_ne_zero (norm_ne_zero_iff.1 (by rw [ncis]; exact one_ne_zero)) hz.2) h1
  have h2 : (one p k).inv 1 (pt (cis (rot p v k) * x)) = (one p k).inv 1 (pt (cis (rot p v k) * y)) := by rw [hne x hx, hne y hy, h]
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [ncis]; exact one_ne_zero))
    (OnePoint.coe_injective (hE.1.2.2.1.injOn (mem_image_of_mem pt (rot_mem hx.1)) (mem_image_of_mem pt (rot_mem hy.1)) h2))

theorem after_of_out {u : ℝ} (h : (two p k).η u ∈ (one p k).exterior 1) : u ∈ After (one p k) (deck n ∘ (two p k).tipLog) := fun r hr hc =>
  late_out G.fine1 G.mid hc hr (by
    show Complex.exp ((deck n ∘ (two p k).tipLog) u) ∈ (one p k).exterior 1
    rw [line_exp G]; exact h)

include hF

/-- At the times when the second line is outside the stub its lift has the same image. -/
theorem lft_spec {r : ℝ} (hr : r ∈ After (one p k) (deck n ∘ (two p k).tipLog)) (h : (two p k).η r ∈ (one p k).exterior 1) :
    lft p v k n F r ∈ D \ {0} ∧ N79_1Fog.chart p v k (lft p v k n F r) = (two p k).η r := by
  obtain ⟨a1, a2⟩ := cov_spec G.fine1 G.mid hF hr
  have h1 : cov (one p k) F (deck n ∘ (two p k).tipLog) r ∈ H := im_pos_of G.fine1.gen a1 (by
    rw [a2]; show Complex.exp ((deck n ∘ (two p k).tipLog) r) ∈ (one p k).exterior 1; rw [line_exp G]; exact h)
  refine ⟨⟨?_, mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩, ?_⟩
  · refine mem_ball_zero_iff.2 ?_
    unfold lft
    rw [norm_mul, N79_1Fogeo.norm_cis', one_mul, norm_exp_I]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 h1)
  · unfold lft
    rw [chart_cover G.fine1.gen a1, a2, line_exp G]

theorem lft_cont {r : ℝ} (hr : r ∈ After (one p k) (deck n ∘ (two p k).tipLog)) : ContinuousOn (lft p v k n F) (Ici r) := fun s hs => by
  have h1 := cov_cont G.fine1 G.mid hF hr (s + 1) s ⟨hs, by linarith⟩
  have h2 : ContinuousWithinAt (cov (one p k) F (deck n ∘ (two p k).tipLog)) (Ici r) s :=
    h1.mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (show s < s + 1 by linarith))] with x hx hx2 using ⟨hx, hx2⟩)
  exact continuousWithinAt_const.mul (Complex.continuous_exp.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul h2))

include hY hT

omit hY in
/-- At the times when the tip is in the punctured disc the path is the lift of the second line. -/
theorem tip_good {t : ℝ≥0} (ht : 0 < t) (h : radialTip Y.W t ∈ D \ {0}) :
    T t ∈ After (one p k) (deck n ∘ (two p k).tipLog) ∧ radialTip Y.W t = lft p v k n F (T t) := by
  have h1 := hT.2.2 t ht h
  have h2 : (two p k).η (T t) ∈ (one p k).exterior 1 := h1 ▸ chart_exterior G.fine1.gen h
  have h3 := after_of_out G h2
  obtain ⟨h4, h5⟩ := lft_spec (v := v) G hF h3 h2
  exact ⟨h3, chart_inj G h h4 (h1.trans h5.symm)⟩

theorem clock_after {t : ℝ≥0} (ht : 0 < t) : T t ∈ After (one p k) (deck n ∘ (two p k).tipLog) := by
  obtain ⟨s, hs, h⟩ := N79_1Fsv.exists_good hY.gen ht
  exact fun r hr => (tip_good G hF hT hs.1 h).1 r ((hT.2.1 hs.1 ht hs.2).le.trans hr)

/-- **The tip is the lift of the second line at all times.** -/
theorem tip_eq {t : ℝ≥0} (ht : 0 < t) : radialTip Y.W t = lft p v k n F (T t) := by
  have hW : Continuous Y.W := hY.marked.1.1
  have h1 : Tendsto (radialTip Y.W) (𝓝[>] t) (𝓝 (radialTip Y.W t)) :=
    (tip_right hW hY.gen t).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : Tendsto (fun s => lft p v k n F (T s)) (𝓝[>] t) (𝓝 (lft p v k n F (T t))) := by
    refine ((lft_cont (v := v) G hF (clock_after G hF hY hT ht)) (T t) self_mem_Ici).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hT.1.continuousAt (Ioi_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hT.2.1 ht (ht.trans hs) hs).le
  have h3 : ∃ᶠ s in 𝓝[>] t, radialTip Y.W s = lft p v k n F (T s) := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨c, hc, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
    obtain ⟨s, hs, h⟩ := N79_1Fsv.exists_good hY.gen (show t < c from hc)
    exact ⟨s, hsub hs, (tip_good G hF hT (ht.trans hs.1) h).2⟩
  by_contra hne
  have h4 := (h1.prodMk_nhds h2).eventually ((isClosed_diagonal.isOpen_compl).mem_nhds hne)
  obtain ⟨s, hs1, hs2⟩ := (h3.and_eventually h4).exists
  exact hs2 hs1

theorem tip_cont : Continuous (radialTip Y.W) := by
  have hW : Continuous Y.W := hY.marked.1.1
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | h0
  · have h1 := tip_right hW hY.gen 0
    rwa [show Ici (0 : ℝ≥0) = univ from eq_univ_of_forall fun x => show 0 ≤ x from zero_le, continuousWithinAt_univ] at h1
  · have ht : 0 < t := pos_iff_ne_zero.2 h0
    obtain ⟨s, hs, hst⟩ := exists_between ht
    have h1 : ContinuousAt (fun s => lft p v k n F (T s)) t := by
      have h2 := (lft_cont (v := v) G hF (clock_after G hF hY hT hs)).continuousAt (Ici_mem_nhds (hT.2.1 hs ht hst))
      exact ContinuousAt.comp (g := lft p v k n F) h2 (hT.1.continuousAt (Ioi_mem_nhds ht))
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (tip_eq G hF hY hT hs).symm

/-- **Before the times of the path the second line is not outside the stub.** -/
theorem start_out {u : ℝ} (hu : ∀ t, 0 < t → u < T t) : (two p k).η u ∉ (one p k).exterior 1 := by
  intro hout
  have hua := after_of_out G hout
  set r₁ := sInf (T '' Ioi 0) with hr₁
  have hne : (T '' Ioi 0).Nonempty := ⟨_, 1, (one_pos : (0 : ℝ≥0) < 1), rfl⟩
  have hbd : BddBelow (T '' Ioi 0) := ⟨u, by rintro _ ⟨t, ht, rfl⟩; exact (hu t ht).le⟩
  have hur : u ≤ r₁ := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact (hu t ht).le)
  have hr₁a : r₁ ∈ After (one p k) (deck n ∘ (two p k).tipLog) := fun r hr => hua r (hur.trans hr)
  have hle : ∀ t : ℝ≥0, 0 < t → r₁ ≤ T t := fun t ht => csInf_le hbd ⟨t, ht, rfl⟩
  have hlim : Tendsto T (𝓝[>] 0) (𝓝[≥] r₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using hle t ht⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne (show sInf (T '' Ioi 0) < r₁ + ε by linarith)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < t₀ from ht₀)] with t ht
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hle t ht.1, hT.2.1 ht.1 ht₀ ht.2]
  have h2 : Tendsto (fun s => lft p v k n F (T s)) (𝓝[>] 0) (𝓝 (lft p v k n F r₁)) :=
    ((lft_cont (v := v) G hF hr₁a) r₁ self_mem_Ici).tendsto.comp hlim
  have hW : Continuous Y.W := hY.marked.1.1
  have h1 : Tendsto (radialTip Y.W) (𝓝[>] 0) (𝓝 (radialTip Y.W 0)) :=
    (tip_right hW hY.gen 0).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h3 := tendsto_nhds_unique (h1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using tip_eq G hF hY hT ht)) h2
  have h4 : radialTip Y.W 0 = cis v := by
    rw [N23_1.radialTip_at_zero (hY.gen 0), hY.marked.2.2.1]; rfl
  rw [h4] at h3
  unfold lft at h3
  refine no_return G.fine1 G.mid hF hY.mem G.once hr₁a (Complex.exp_ne_zero _) ?_
  have h5 : cis (v - (one p k).v 1) * cis ((one p k).v 1) = cis v := by rw [← N29_6Fin.cis_add, sub_add_cancel]
  exact (mul_left_cancel₀ (Complex.exp_ne_zero _) (h5.trans h3)).symm

/-- **The driver of the path fits the two lines.** -/
theorem fit : Fit (one p k) (two p k) (rot p v k) Y.W T := by
  have hE := gen_disk G.fine1.gen 1
  have hval : ∀ y ∈ D, y ≠ 0 → (one p k).inv 1 (pt (cis (rot p v k) * y)) = pt (N79_1Fog.chart p v k y) := fun y hy h0 => by
    refine (SectorSeparation.pt_value_of_ne fun h => ?_).symm
    rw [← hE.2.1] at h
    have h1 := OnePoint.coe_injective (hE.1.1.2.2.1.injOn (mem_image_of_mem pt (rot_mem hy)) (mem_image_of_mem pt (mem_ball_self one_pos)) h)
    exact (mul_ne_zero (norm_ne_zero_iff.1 (by rw [ncis]; exact one_ne_zero)) h0) h1
  refine ⟨G.fine1.gen, G.fine2.gen, G.fine1.ne, G.fine2.ne, hY.marked.1.1, hY.gen, tip_cont G hF hY hT, ?_, fun b c hbc => ?_, hT.1, hT.2.1, fun t ht h => ?_,
    fun u hu y hy he => ?_⟩
  · rw [N23_1.radialTip_at_zero (hY.gen 0), ncis]
  · obtain ⟨s, hs, h⟩ := N79_1Fsv.exists_good hY.gen hbc
    exact ⟨s, hs, mem_ball_zero_iff.1 h.1⟩
  · have h0 : radialTip Y.W t ≠ 0 := by
      rw [tip_eq G hF hY hT ht]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hD : radialTip Y.W t ∈ D := mem_ball_zero_iff.2 h
    rw [hval _ hD h0, hT.2.2 t ht ⟨hD, h0⟩]
  · have h0 : y ≠ 0 := fun h0 => by
      rw [h0, mul_zero, hE.2.1] at he
      exact OnePoint.coe_ne_infty _ he.symm
    rw [hval y hy h0] at he
    exact start_out G hF hY hT hu (OnePoint.coe_injective he ▸ chart_exterior G.fine1.gen ⟨hy, h0⟩)

end

end IGBlueprint.Lib.N79_1Fsh
