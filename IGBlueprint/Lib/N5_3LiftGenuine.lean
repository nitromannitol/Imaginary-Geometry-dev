import IGBlueprint.Lib.N5_3LiftArc

/-! A genuine real base fixes the lift of the divided difference, not merely the derivative
argument. The calibration at a diagonal boundary point determines its value on every ordered
pair of distinct base points. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N5_3LiftGenuine

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase
open IGBlueprint.Lib.N5_3LiftDivide IGBlueprint.Lib.N5_3LiftTransport

/-- If the derivative argument has a boundary limit at a point where the chart extends
holomorphically and has nonzero derivative, the divided-difference argument has the same
limit at the boundary diagonal. -/
theorem dd_diagonal_limit {D V : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D) (hV : IsOpen V)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfV : DifferentiableOn ℂ f V)
    {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2))
    {a : ℂ → ℝ} (hdiag : ∀ z ∈ D, b (z,z) = a z)
    {x : ℂ} (hx : x ∈ closure D) (hxV : x ∈ V) (hfn : deriv f x ≠ 0)
    {A : ℝ} (haL : Tendsto a (𝓝[D] x) (𝓝 A)) :
    Tendsto b (𝓝[D ×ˢ D] (x,x)) (𝓝 A) := by
  have hp : (x,x) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx,hx⟩
  have hdd : ContinuousAt (fun p : ℂ × ℂ => dd f p.1 p.2) (x,x) :=
    (continuousOn_dd hV hfV (x,x) ⟨hxV,hxV⟩).continuousAt ((hV.prod hV).mem_nhds ⟨hxV,hxV⟩)
  have hn : dd f x x ≠ 0 := by simpa [dd] using hfn
  obtain ⟨B, -, hB⟩ := exists_boundary_arg_limit (hD.prod hD) (continuousOn_dd ho hf)
    hb hb' hp hdd.continuousWithinAt hn
  have hmap : Tendsto (fun z : ℂ => (z,z)) (𝓝[D] x) (𝓝[D ×ˢ D] (x,x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨hz,hz⟩
  have haB : Tendsto a (𝓝[D] x) (𝓝 B) := (hB.comp hmap).congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hdiag z hz)
  haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  rw [tendsto_nhds_unique haB haL] at hB
  exact hB

/-- On a genuine increasing real base, all distinct base pairs have zero divided-difference
argument when the boundary diagonal has the calibrated zero limit. -/
theorem genuine_real_base_lift_zero {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfc : ContinuousOn f (closure D))
    (hfi : InjOn f (closure D)) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2)) {u v : ℝ}
    (hbase : ∀ t ∈ Icc u v, (t : ℂ) ∈ closure D)
    (hreal : ∀ t ∈ Icc u v, (f t).im = 0)
    (hmono : StrictMonoOn (fun t : ℝ => (f t).re) (Icc u v))
    {x : ℝ} (hx : x ∈ Ioo u v) (hxL : Tendsto b (𝓝[D ×ˢ D] ((x : ℂ),(x : ℂ))) (𝓝 0)) :
    ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, s < t →
      extendFrom (D ×ˢ D) b ((s : ℂ),(t : ℂ)) = 0 := by
  let P := {p : ℝ × ℝ | u ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ v}
  have hP : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    have hpos : 0 < a * (x.2 - x.1) + b * (y.2 - y.1) := by
      rcases ha.eq_or_lt with h | h
      · have hb' : 0 < b := by linarith
        have h2 := mul_pos hb' (sub_pos.2 hy.2.1)
        rw [← h, zero_mul, zero_add]
        exact h2
      · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.2 hx.2.1))
          (mul_nonneg hb (sub_nonneg.2 hy.2.1.le))
    refine ⟨?_, ?_, ?_⟩
    · change u ≤ a * x.1 + b * y.1
      calc
        u = (a+b)*u := by rw [hab, one_mul]
        _ = a*u+b*u := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
    · change a * x.1 + b * y.1 < a * x.2 + b * y.2
      linarith
    · change a * x.2 + b * y.2 ≤ v
      calc
        _ ≤ a*v+b*v := add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
        _ = (a+b)*v := by ring
        _ = v := by rw [hab, one_mul]
  let c : ℝ × ℝ → ℂ × ℂ := fun p => ((p.1 : ℂ),(p.2 : ℂ))
  have hc : Continuous c := by unfold c; fun_prop
  have hcP (p : ℝ × ℝ) (hp : p ∈ P) : c p ∈ distinctClosurePairs D :=
    ⟨hbase p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2⟩,
      hbase p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2⟩, fun e => hp.2.1.ne (Complex.ofReal_injective e)⟩
  have hxD : (x : ℂ) ∈ closure D := hbase x (Ioo_subset_Icc_self hx)
  have hcx : c (x,x) ∈ closure (D ×ˢ D) := by
    rw [closure_prod_eq]
    exact ⟨hxD,hxD⟩
  have hzero (p : ℝ × ℝ) (hp : p ∈ P) : ArgOf 0 (dd f (c p).1 (c p).2) := by
    have hps : p.1 ∈ Icc u v := ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
    have hpt : p.2 ∈ Icc u v := ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
    have hfs : f (p.1 : ℂ) = ((f (p.1 : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [hreal _ hps])
    have hft : f (p.2 : ℂ) = ((f (p.2 : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [hreal _ hpt])
    have hq : 0 < ((f (p.1 : ℂ)).re - (f (p.2 : ℂ)).re) / (p.1 - p.2) :=
      div_pos_of_neg_of_neg (sub_neg.2 (hmono hps hpt hp.2.1)) (sub_neg.2 hp.2.1)
    have hn : (p.1 : ℂ) ≠ (p.2 : ℂ) := fun h => hp.2.1.ne (Complex.ofReal_injective h)
    change ArgOf 0 (dd f (p.1 : ℂ) (p.2 : ℂ))
    rw [dd, if_neg hn, hfs, hft, ← ofReal_sub, ← ofReal_sub, ← ofReal_div]
    exact N4_5X.argOf_pos hq
  have hxP : (x,x) ∈ closure P := by
    have hc' : Continuous (fun ε : ℝ => (x,x+ε)) := by fun_prop
    have ht : Tendsto (fun ε : ℝ => (x,x+ε)) (𝓝[>] (0 : ℝ)) (𝓝 (x,x)) := by
      simpa using (hc'.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < v-x by linarith [hx.2]))] with ε hε hδ
    exact ⟨hx.1.le, by linarith [show 0 < ε from hε], by linarith [show ε < v-x from hδ]⟩
  have heq := IGBlueprint.Lib.N5_3LiftArc.boundary_dd_lift_eq_of_calibration hP.isPreconnected hxP
    hD ho hf hfc hfi hb hb' hc.continuousOn hc.continuousAt.continuousWithinAt hcP hcx
    (continuousOn_const (c := (0 : ℝ))) hzero tendsto_const_nhds hxL
  intro s hs t ht hst
  exact heq (show (s,t) ∈ P from ⟨hs.1,hst,ht.2⟩)

end IGBlueprint.Lib.N5_3LiftGenuine
