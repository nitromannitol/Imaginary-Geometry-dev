import IGBlueprint.LensFields
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N34_3_SepTools
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N14_1Det
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N29_7FinPhase
import IGBlueprint.Lib.N29_8NameRay

/-!
# The argument of a sector lens is measurable

A family of lenses whose lifted map is measurable at every point of the half plane, and which is
calibrated with its lower wall line, has a measurable argument at every point.  The value of the
turn on the pair `(1, 2)` is a secant angle of the wall line, and the turn elsewhere is obtained
from it by following the argument of the difference quotient along a segment of pairs.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The time at which a proper simple line passes a point depends measurably on the data. -/
theorem measurable_lineTime {Ω : Type*} [MeasurableSpace Ω] (γ : Ω → ℝ → ℂ)
    (hc : ∀ ω, Continuous (γ ω)) (hm : ∀ t, Measurable fun ω => γ ω t)
    (hi : ∀ ω, Function.Injective (γ ω))
    (hbot : ∀ ω, Tendsto (fun t => (γ ω t).re) atBot atBot)
    (htop : ∀ ω, Tendsto (fun t => (γ ω t).re) atTop atTop)
    (m : Ω → ℂ) (hmm : Measurable m) (s : Ω → ℝ) (hs : ∀ ω, γ ω (s ω) = m ω) :
    Measurable s := by
  classical
  have hex : ∀ n : ℕ, ∀ ω, ∃ k : ℕ,
      ‖γ ω (TopologicalSpace.denseSeq ℝ k) - m ω‖ < 1/((n:ℝ)+1) := by
    intro n ω
    have ho : IsOpen {t : ℝ | ‖γ ω t - m ω‖ < 1/((n:ℝ)+1)} :=
      isOpen_lt ((hc ω).sub continuous_const).norm continuous_const
    have hne : {t : ℝ | ‖γ ω t - m ω‖ < 1/((n:ℝ)+1)}.Nonempty :=
      ⟨s ω, by
        show ‖γ ω (s ω) - m ω‖ < 1/((n:ℝ)+1)
        rw [hs ω, sub_self, norm_zero]; positivity⟩
    exact (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open ho hne
  have hσm : ∀ n, Measurable fun ω => TopologicalSpace.denseSeq ℝ (Nat.find (hex n ω)) := by
    intro n
    exact (measurable_from_nat (f := TopologicalSpace.denseSeq ℝ)).comp
      (measurable_find (hex n) fun k =>
        measurableSet_lt ((hm _).sub hmm).norm measurable_const)
  refine measurable_of_tendsto_metrizable hσm (tendsto_pi_nhds.2 fun ω => ?_)
  have hproper : IsProperMap (γ ω) := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hc ω, ?_⟩
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
      cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine tendsto_atTop_mono (fun t => ?_) (tendsto_neg_atBot_atTop.comp (hbot ω))
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    · exact tendsto_atTop_mono
        (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm _)) (htop ω)
  have hemb : IsClosedEmbedding (γ ω) :=
    .of_continuous_injective_isClosedMap (hc ω) (hi ω) hproper.isClosedMap
  rw [hemb.isInducing.tendsto_nhds_iff, hs ω]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact (Nat.find_spec (hex n ω)).le

/-- The change of a continuous argument, read from the values at the points of a fine mesh. -/
theorem sum_arg_ratio (A : ℝ → ℝ) (Q : ℝ → ℂ) (hA : ContinuousOn A (Icc 0 1))
    (hQ : ∀ τ ∈ Icc (0:ℝ) 1, ArgOf (A τ) (Q τ)) :
    ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ Finset.range n, (Q (((i:ℝ)+1)/n) / Q ((i:ℝ)/n)).arg = A 1 - A 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hA) π Real.pi_pos
  have : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) < δ :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  filter_upwards [this, eventually_gt_atTop 0] with n hn hn0
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have key : ∀ i ∈ Finset.range n, (Q (((i:ℝ)+1)/n) / Q ((i:ℝ)/n)).arg
      = A (((i+1 : ℕ):ℝ)/n) - A ((i:ℝ)/n) := by
    intro i hi
    have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    have m0 : (i:ℝ)/n ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hnr).2 (by linarith)⟩
    have m1 : ((i:ℝ)+1)/n ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hnr).2 hi'⟩
    have hd := h _ m1 _ m0 (by
      rw [Real.dist_eq, ← sub_div, add_sub_cancel_left,
        abs_of_pos (div_pos one_pos hnr)]
      exact hn)
    rw [Real.dist_eq] at hd
    push_cast
    obtain ⟨h0, e0⟩ := hQ _ m0
    obtain ⟨h1, e1⟩ := hQ _ m1
    set θ : ℝ := A (((i:ℝ)+1)/n) - A ((i:ℝ)/n) with hθ
    have e : Q (((i:ℝ)+1)/n) / Q ((i:ℝ)/n)
        = ((‖Q (((i:ℝ)+1)/n)‖ / ‖Q ((i:ℝ)/n)‖ : ℝ) : ℂ)
          * (Complex.cos (θ:ℂ) + Complex.sin (θ:ℂ) * Complex.I) := by
      rw [← Complex.exp_mul_I]
      conv_lhs => rw [e1, e0]
      unfold cis
      rw [mul_div_mul_comm, ← Complex.exp_sub, Complex.ofReal_div]
      congr 2
      rw [hθ]; push_cast; ring
    rw [e]
    have := abs_lt.1 hd
    exact Complex.arg_mul_cos_add_sin_mul_I
      (div_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h0)) ⟨this.1, this.2.le⟩
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub (fun i : ℕ => A ((i:ℝ)/n))]
  simp [hnr.ne']

private theorem ofReal_mem_closure_half (x : ℝ) : pt (x:ℂ) ∈ closure half := by
  refine map_mem_closure OnePoint.continuous_coe (s := H) ?_ fun w hw => ⟨w, hw, rfl⟩
  rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
  simp

private theorem pole_mem_closure_half : pole ∈ closure half := by
  have h : Tendsto (fun n : ℕ => (((n:ℝ)+1 : ℝ):ℂ) * Complex.I) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have e : (fun n : ℕ => ‖(((n:ℝ)+1 : ℝ):ℂ) * Complex.I‖) = fun n : ℕ => (n:ℝ)+1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp h)
    (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < ((((n:ℝ)+1 : ℝ):ℂ) * Complex.I).im
  rw [Complex.mul_I_im, Complex.ofReal_re]
  positivity

private theorem chart_eq_packed {l : Lens} (hv : l.valid) {w : ℂ} (hw : w ∈ H) :
    l.chart (pt w) = packed (l.liftMap w) := by
  obtain ⟨m, _, em⟩ := hv.2.1 (show pt w ∈ half from ⟨w, hw, rfl⟩)
  have : l.liftMap w = m := by
    show unpack (l.chart (pt w)) = m
    rw [← em, IGBlueprint.Lib.N29_5.unpack_packed]
  rw [this, em]

private theorem chart_pos_real {a c : Passage} (ha : N34_3.ProperLine a)
    (hc : N34_3.ProperLine c) (hd : Disjoint (range a.pos) (range c.pos)) {l : Lens}
    (h : l.incident a c) {x : ℝ} (hx : 0 < x) : ∃ s, l.chart (pt x) = packed (a.pos s) := by
  have hv : l.valid := h.1
  have hends := N34_3.incident_ends ha hc hd h
  have hp : a.packedLine.precedes l.entry l.exit := h.2.2.1
  have hmem : l.chart (pt x) ∈ (a.packedLine.between l.entry l.exit).openTrace := by
    rw [h.2.2.2.2.1]
    refine ⟨pt x, ⟨x, ?_, rfl⟩, rfl⟩
    show 0 < (1:ℝ) * x
    linarith
  have h0 : ∀ A : Set Sph, 0 ≤ a.packedLine.firstTime A := fun A =>
    le_csInf (insert_nonempty _ _) fun t ht => by
      rcases ht with rfl | ht
      · exact zero_le_one
      · exact ht.1.1
  have h1 : ∀ A : Set Sph, a.packedLine.firstTime A ≤ 1 := fun A =>
    csInf_le ⟨0, fun t ht => by
      rcases ht with rfl | ht
      · exact zero_le_one
      · exact ht.1.1⟩ (mem_insert _ _)
  have h2 : l.chart (pt x) ∈ a.packedLine.trace :=
    N30_1Subparts.trace_part_subset (h0 _) hp.2.2 (h1 _) (image_mono Ioo_subset_Icc_self hmem)
  have hinj := hv.2.2.2.1.injOn
  rcases N34_3.packedLine_trace_sub ha h2 with (h3 | h3) | ⟨_, ⟨s, rfl⟩, h3⟩
  · have e : l.chart (pt x) = l.chart (pt ((0:ℝ):ℂ)) := by
      rw [mem_singleton_iff.1 h3, Complex.ofReal_zero]
      exact hends.1.symm
    have := OnePoint.coe_injective (hinj (ofReal_mem_closure_half x) (ofReal_mem_closure_half 0) e)
    exact absurd (Complex.ofReal_injective this) hx.ne'
  · have e : l.chart (pt x) = l.chart pole := by
      rw [mem_singleton_iff.1 h3]
      exact hends.2.symm
    exact absurd (hinj (ofReal_mem_closure_half x) pole_mem_closure_half e)
      (OnePoint.coe_ne_infty _)
  · exact ⟨s, h3.symm⟩

private theorem add_I_mem_H (x : ℝ) (n : ℕ) : (x:ℂ) + Complex.I/((n:ℂ)+1) ∈ H := by
  show 0 < ((x:ℂ) + Complex.I/((n:ℂ)+1)).im
  have e : ((n:ℂ)+1) = (((n:ℝ)+1 : ℝ):ℂ) := by push_cast; ring
  rw [e, Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_ofReal_im, Complex.I_im]
  positivity

private theorem tendsto_I_div : Tendsto (fun n : ℕ => Complex.I/((n:ℂ)+1)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul Complex.I
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [mul_one_div]

private theorem liftMap_pos_real {a c : Passage} (ha : N34_3.ProperLine a)
    (hc : N34_3.ProperLine c) (hd : Disjoint (range a.pos) (range c.pos)) {l : Lens}
    (h : l.incident a c) {x : ℝ} (hx : 0 < x) :
    (∃ s, a.pos s = l.liftMap x) ∧ l.chart (pt x) = packed (l.liftMap x) ∧
      Tendsto (fun n : ℕ => l.liftMap ((x:ℂ) + Complex.I/((n:ℂ)+1))) atTop
        (𝓝 (l.liftMap x)) := by
  have hv : l.valid := h.1
  obtain ⟨s, hs⟩ := chart_pos_real ha hc hd h hx
  have e : l.liftMap x = a.pos s := by
    show unpack (l.chart (pt x)) = _
    rw [hs, IGBlueprint.Lib.N29_5.unpack_packed]
  refine ⟨⟨s, e.symm⟩, by rw [e]; exact hs, ?_⟩
  set w : ℕ → ℂ := fun n => (x:ℂ) + Complex.I/((n:ℂ)+1) with hw
  have hwH : ∀ n, w n ∈ H := fun n => add_I_mem_H x n
  have hwt : Tendsto w atTop (𝓝 (x:ℂ)) := by
    have := tendsto_I_div.const_add (x:ℂ)
    rwa [add_zero] at this
  have h1 : Tendsto (fun n => pt (w n)) atTop (𝓝[closure half] (pt (x:ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp hwt,
      Eventually.of_forall fun n => subset_closure ⟨w n, hwH n, rfl⟩⟩
  have h2 : Tendsto (fun n => l.chart (pt (w n))) atTop (𝓝 (packed (a.pos s))) := by
    rw [← hs]
    exact (hv.2.2.1 _ (ofReal_mem_closure_half x)).tendsto.comp h1
  have h3 : Tendsto (fun n => N34_3.unpackC (value (l.chart (pt (w n))))) atTop
      (𝓝 (N34_3.unpackC (N34_3.packedC (a.pos s)))) :=
    (N34_3.continuousAt_unpackC (a.pos s)).tendsto.comp
      ((N1_1.continuousAt_value (N34_3.packedC (a.pos s))).tendsto.comp h2)
  rw [N34_3.unpackC_packedC, ← e] at h3
  refine h3.congr fun n => ?_
  rw [chart_eq_packed hv (hwH n)]
  exact N34_3.unpackC_packedC _

/-- The argument of a calibrated sector lens is measurable at every point of the half plane. -/
theorem measurable_lens_argument {Ω : Type*} [MeasurableSpace Ω] (a c : Ω → Passage)
    (ha : ∀ ω, N34_3.ProperLine (a ω)) (hc : ∀ ω, N34_3.ProperLine (c ω))
    (hd : ∀ ω, Disjoint (range (a ω).pos) (range (c ω).pos))
    (ham : ∀ t, Measurable fun ω => (a ω).pos t)
    (haI : ∀ ω, (a ω).I = univ)
    (hA : ∀ ω, liftedSecants univ (a ω).pos (a ω).arg)
    (hN : ∀ ω t, ∀ᶠ s in atBot, (a ω).arg s t = ((a ω).pos t - (a ω).pos s).arg)
    (l : Ω → Lens) (hl : ∀ ω, (l ω).incident (a ω) (c ω))
    (hagr : ∀ ω, (l ω).agrees (a ω) .right)
    (g : Ω → ℂ → ℂ) (hgm : ∀ z, Measurable fun ω => g ω z)
    (hg : ∀ ω, EqOn (l ω).liftMap (g ω) H) :
    ∀ z ∈ H, Measurable fun ω => (l ω).argument z := by
  have hv : ∀ ω, (l ω).valid := fun ω => (hl ω).1
  have hlm : ∀ w ∈ H, Measurable fun ω => (l ω).liftMap w := by
    intro w hw
    rw [show (fun ω => (l ω).liftMap w) = fun ω => g ω w from funext fun ω => hg ω hw]
    exact hgm w
  have hR : ∀ x : ℝ, 0 < x → Measurable fun ω => (l ω).liftMap x := fun x hx =>
    measurable_of_tendsto_metrizable
      (fun n : ℕ => hlm ((x:ℂ) + Complex.I/((n:ℂ)+1)) (add_I_mem_H x n))
      (tendsto_pi_nhds.2 fun ω => (liftMap_pos_real (ha ω) (hc ω) (hd ω) (hl ω) hx).2.2)
  have htime : ∀ x : ℝ, 0 < x → ∃ s : Ω → ℝ, Measurable s ∧
      ∀ ω, (a ω).pos (s ω) = (l ω).liftMap x := by
    intro x hx
    choose s hs using fun ω => (liftMap_pos_real (ha ω) (hc ω) (hd ω) (hl ω) hx).1
    exact ⟨s, measurable_lineTime _ (fun ω => (ha ω).cont) ham (fun ω => (ha ω).inj)
      (fun ω => (ha ω).bot) (fun ω => (ha ω).top) _ (hR x hx) s hs, hs⟩
  obtain ⟨s1, s1m, e1⟩ := htime 1 one_pos
  obtain ⟨s2, s2m, e2⟩ := htime 2 two_pos
  have hne : ∀ ω, (l ω).liftMap ((1:ℝ):ℂ) ≠ (l ω).liftMap ((2:ℝ):ℂ) := by
    intro ω h
    have c1 := (liftMap_pos_real (ha ω) (hc ω) (hd ω) (hl ω) one_pos).2.1
    have c2 := (liftMap_pos_real (ha ω) (hc ω) (hd ω) (hl ω) two_pos).2.1
    rw [h, ← c2] at c1
    have := Complex.ofReal_injective (OnePoint.coe_injective
      ((hv ω).2.2.2.1.injOn (ofReal_mem_closure_half 1) (ofReal_mem_closure_half 2) c1))
    norm_num at this
  have h12 : Measurable fun ω => (l ω).turn ((1:ℝ):ℂ) ((2:ℝ):ℂ) := by
    have hlt : ∀ ω, min (s1 ω) (s2 ω) < max (s1 ω) (s2 ω) := fun ω =>
      min_lt_max.2 fun e => hne ω (by rw [← e1 ω, ← e2 ω, e])
    have hjoint : ∀ u : Ω → ℝ, Measurable u → Measurable fun ω => (a ω).pos (u ω) := by
      intro u hu
      have h := (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun (t : ℝ) (ω : Ω) => (a ω).pos t) (fun ω => (ha ω).cont)
        (fun t => (ham t).stronglyMeasurable)).measurable
      exact h.comp (hu.prodMk measurable_id)
    have hm := N29_8.measurable_secantAt
      (v := fun ω => (⟨(a ω).pos, (ha ω).cont⟩ : C(ℝ, ℂ))) hjoint (s1m.min s2m) (s1m.max s2m)
    refine (funext fun ω => ?_ : (fun ω => N29_8.secantAt (a ω).pos (min (s1 ω) (s2 ω))
      (max (s1 ω) (s2 ω))) = fun ω => (l ω).turn ((1:ℝ):ℂ) ((2:ℝ):ℂ)) ▸ hm
    rw [N29_8.secantAt_eq (hA ω) (fun t _ => hN ω t) (hlt ω)]
    have hI : ∀ t, t ∈ (a ω).I := fun t => by rw [haI ω]; trivial
    have h0 : Side.right.select π 0 = 0 := by simp [Side.select]
    have r1 : (1:ℝ) ∈ Side.right.ray := by
      show 0 < (1:ℝ) * 1
      norm_num
    have r2 : (2:ℝ) ∈ Side.right.ray := by
      show 0 < (1:ℝ) * 2
      norm_num
    have hs12 : s1 ω ≠ s2 ω := fun e => hne ω (by rw [← e1 ω, ← e2 ω, e])
    rcases lt_or_gt_of_ne hs12 with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      have := hagr ω (s1 ω) (hI _) (s2 ω) (hI _) h 1 r1 2 r2 (e1 ω).symm (e2 ω).symm
      rw [h0, add_zero] at this
      exact this
    · rw [min_eq_right h.le, max_eq_left h.le]
      have := hagr ω (s2 ω) (hI _) (s1 ω) (hI _) h 2 r2 1 r1 (e2 ω).symm (e1 ω).symm
      rw [h0, add_zero] at this
      rw [this]
      have hmem : ∀ x : ℝ, 0 < x → (x:ℂ) ∈ closure H \ {0} := by
        intro x hx
        refine ⟨?_, by simpa using hx.ne'⟩
        rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
        simp
      exact ((hv ω).2.2.2.2.2 _ (hmem 2 two_pos) _ (hmem 1 one_pos) (by norm_num)).2
  have hturn : ∀ z w : ℂ, z ∈ H → w ∈ H → z.im ≠ w.im →
      Measurable fun ω => (l ω).turn z w := by
    intro z w hz hw him
    set u : ℝ → ℂ := fun τ => ((1:ℝ):ℂ) + (τ:ℂ) * (z - ((1:ℝ):ℂ)) with hu
    set v : ℝ → ℂ := fun τ => ((2:ℝ):ℂ) + (τ:ℂ) * (w - ((2:ℝ):ℂ)) with hv'
    have huim : ∀ τ, (u τ).im = τ * z.im := fun τ => by simp [hu]
    have hvim : ∀ τ, (v τ).im = τ * w.im := fun τ => by simp [hv']
    have hH : ∀ q : ℂ, q ∈ H ↔ 0 < q.im := fun q => Iff.rfl
    have hcl : ∀ q : ℂ, 0 ≤ q.im → q ∈ closure H := by
      intro q hq
      rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
      exact hq
    have h0cases : ∀ τ ∈ Icc (0:ℝ) 1, τ = 0 ∨ (u τ ∈ H ∧ v τ ∈ H) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with h | h
      · exact Or.inl h.symm
      · refine Or.inr ⟨(hH _).2 ?_, (hH _).2 ?_⟩
        · rw [huim]; exact mul_pos h ((hH _).1 hz)
        · rw [hvim]; exact mul_pos h ((hH _).1 hw)
    have hu0 : u 0 = ((1:ℝ):ℂ) := by simp [hu]
    have hv0 : v 0 = ((2:ℝ):ℂ) := by simp [hv']
    have hne0 : ∀ q : ℂ, q ∈ H → q ≠ 0 := by
      intro q hq h
      rw [h, hH] at hq
      simp at hq
    have humem : ∀ τ ∈ Icc (0:ℝ) 1, u τ ∈ closure H \ {0} := by
      intro τ hτ
      refine ⟨hcl _ (by rw [huim]; exact mul_nonneg hτ.1 (le_of_lt ((hH _).1 hz))), ?_⟩
      rcases h0cases τ hτ with h | h
      · rw [h, hu0]; simp
      · exact hne0 _ h.1
    have hvmem : ∀ τ ∈ Icc (0:ℝ) 1, v τ ∈ closure H \ {0} := by
      intro τ hτ
      refine ⟨hcl _ (by rw [hvim]; exact mul_nonneg hτ.1 (le_of_lt ((hH _).1 hw))), ?_⟩
      rcases h0cases τ hτ with h | h
      · rw [h, hv0]; simp
      · exact hne0 _ h.2
    have huv : ∀ τ ∈ Icc (0:ℝ) 1, u τ ≠ v τ := by
      intro τ hτ h
      have h' := congrArg Complex.im h
      rw [huim, hvim] at h'
      rcases mul_eq_mul_left_iff.1 h' with h'' | h''
      · exact him h''
      · rw [h'', hu0, hv0] at h
        have := Complex.ofReal_injective h
        norm_num at this
    set Q : Ω → ℝ → ℂ := fun ω τ =>
      ((l ω).liftMap (v τ) - (l ω).liftMap (u τ)) / (v τ - u τ) with hQ
    have hQm : ∀ τ ∈ Icc (0:ℝ) 1, Measurable fun ω => Q ω τ := by
      intro τ hτ
      simp only [hQ]
      rcases h0cases τ hτ with h | h
      · rw [h, hu0, hv0]
        exact ((hR 2 two_pos).sub (hR 1 one_pos)).div_const _
      · exact ((hlm _ h.2).sub (hlm _ h.1)).div_const _
    have hmesh : ∀ n i : ℕ, i ∈ Finset.range n →
        (i:ℝ)/n ∈ Icc (0:ℝ) 1 ∧ ((i:ℝ)+1)/n ∈ Icc (0:ℝ) 1 := by
      intro n i hi
      have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
      have hnr : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hi'
      exact ⟨⟨by positivity, (div_le_one hnr).2 (by linarith)⟩,
        ⟨by positivity, (div_le_one hnr).2 hi'⟩⟩
    have hSm : ∀ n : ℕ, Measurable fun ω => (l ω).turn ((1:ℝ):ℂ) ((2:ℝ):ℂ)
        + ∑ i ∈ Finset.range n, (Q ω (((i:ℝ)+1)/n) / Q ω ((i:ℝ)/n)).arg := fun n =>
      h12.add (Finset.measurable_sum _ fun i hi =>
        Complex.measurable_arg.comp ((hQm _ (hmesh n i hi).2).div (hQm _ (hmesh n i hi).1)))
    refine measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 fun ω => ?_)
    have hAc : ContinuousOn (fun τ => (l ω).turn (u τ) (v τ)) (Icc 0 1) := by
      have huc : Continuous u := by rw [hu]; fun_prop
      have hvc : Continuous v := by rw [hv']; fun_prop
      exact (hv ω).2.2.2.2.1.comp (huc.prodMk hvc).continuousOn
        fun τ hτ => ⟨humem τ hτ, hvmem τ hτ, huv τ hτ⟩
    have hsum := sum_arg_ratio (fun τ => (l ω).turn (u τ) (v τ)) (Q ω) hAc
      fun τ hτ => ((hv ω).2.2.2.2.2 _ (humem τ hτ) _ (hvmem τ hτ) (huv τ hτ)).1
    refine tendsto_const_nhds.congr' (hsum.mono fun n hn => ?_)
    have hu1 : u 1 = z := by simp [hu]
    have hv1 : v 1 = w := by simp [hv']
    dsimp only
    rw [hn, hu1, hv1, hu0, hv0]
    ring
  intro z hz
  have hw : ∀ k : ℕ, z + Complex.I/((k:ℂ)+1) ∈ H ∧ z.im ≠ (z + Complex.I/((k:ℂ)+1)).im := by
    intro k
    have e : ((k:ℂ)+1) = (((k:ℝ)+1 : ℝ):ℂ) := by push_cast; ring
    have him : (z + Complex.I/((k:ℂ)+1)).im = z.im + 1/((k:ℝ)+1) := by
      rw [e, Complex.add_im, Complex.div_ofReal_im, Complex.I_im]
    have hk : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
    have hz' : 0 < z.im := hz
    refine ⟨?_, by rw [him]; linarith⟩
    show 0 < (z + Complex.I/((k:ℂ)+1)).im
    rw [him]; linarith
  refine measurable_of_tendsto_metrizable (fun k => hturn z _ hz (hw k).1 (hw k).2)
    (tendsto_pi_nhds.2 fun ω => ?_)
  have hdiff : DifferentiableOn ℂ (l ω).liftMap H := fun w hw =>
    ((hv ω).1.2.2.2.2 w ⟨w, hw, rfl⟩ (OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hinj : InjOn (l ω).liftMap H := by
    intro w1 h1 w2 h2 e
    have c := chart_eq_packed (hv ω) h1
    rw [e, ← chart_eq_packed (hv ω) h2] at c
    exact OnePoint.coe_injective ((hv ω).2.2.2.1.injOn (subset_closure ⟨w1, h1, rfl⟩)
      (subset_closure ⟨w2, h2, rfl⟩) c)
  have hsub : H ⊆ closure H \ {0} := N29_7Fin.H_sub
  have hT : PairLift H (l ω).liftMap (l ω).turn :=
    ⟨(hv ω).2.2.2.2.1.mono fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩,
      fun p hp q hq h => (hv ω).2.2.2.2.2 p (hsub hp) q (hsub hq) h⟩
  obtain ⟨Θ, h1, _, h3⟩ := N29_7Fin.turn_diag hdiff hinj hT
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hΘ : Tendsto (fun w => Θ (z, w)) (𝓝 z) (𝓝 (Θ (z, z))) :=
    (h1.continuousAt ((hHo.prod hHo).mem_nhds ⟨hz, hz⟩)).tendsto.comp
      ((continuous_const.prodMk continuous_id).tendsto z)
  have hlim : Tendsto ((l ω).turn z) (𝓝[≠] z) (𝓝 (Θ (z, z))) := by
    refine (hΘ.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hHo.mem_nhds hz)]
      with w hwz hwH
    exact (h3 (z, w) ⟨hz, hwH⟩ (Ne.symm hwz)).symm
  have earg : (l ω).argument z = Θ (z, z) := hlim.limUnder_eq
  rw [earg]
  refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k h => ?_⟩)
  · have := tendsto_I_div.const_add z
    rwa [add_zero] at this
  · exact (hw k).2 (congrArg Complex.im h).symm

end IGBlueprint.Lib.N46_1
