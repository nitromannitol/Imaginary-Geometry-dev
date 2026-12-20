import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N4_3Rep

/-!
# Node 14.1: the chart between the left ray and the right path

* `alongRay_start`, `alongRay_finish`, `alongRay_openTrace`: the ray curve runs from `pt 0` to
  `pole` through the physical ray.
* `base_eq`: the base of a pocket on a side the chord misses is the whole physical ray of that side.
* `isBetween_pocket`: a left pocket chart is a chart between `alongRay .left` and the chord.
* **`betweenChart_left`**: for a good chord missing the left ray, `betweenChart (alongRay .left) c`
  is, on the closed half-plane, the chart of a left pocket (from `pt 0` to `pole`) composed with a
  dilation (`region_eq_pocket`, `N17_2Chart.stripChart_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-! ### The ray curve -/

/-- The parametrizing function of `alongRay s`. -/
def rayFun (s : Side) (t : ℝ) : Sph := if t < 1 then realPt (s.sign * t / (1 - t)) else pole

theorem abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

theorem tendsto_rayFun_one (s : Side) : Tendsto (rayFun s) (𝓝[<] 1) (𝓝 pole) := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  have h1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
    have ha : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto (1 : ℝ)
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show (0 : ℝ) < 1 - t
        have : t < 1 := ht
        linarith
    have hb := (tendsto_inv_nhdsGT_zero.comp ha)
    have hc : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto 1)
    have := hc.pos_mul_atTop one_pos hb
    refine this.congr fun t => ?_
    simp [div_eq_mul_inv]
  have h2 : Tendsto (fun t : ℝ => ((s.sign * t / (1 - t) : ℝ) : ℂ)) (𝓝[<] 1)
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_abs_atTop_atTop.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, abs_mul,
      abs_sign, one_mul]
  refine (h.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t < 1 := ht
  simp only [Function.comp_apply, rayFun, if_pos this]
  rfl

theorem continuousOn_rayFun (s : Side) : ContinuousOn (rayFun s) unitInterval := by
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · have hev : rayFun s =ᶠ[𝓝 t] fun u => realPt (s.sign * u / (1 - u)) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      simp only [rayFun, if_pos (show u < 1 from hu)]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    refine (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.comp ?_
    exact ((continuous_const.mul continuous_id).continuousAt).div
      (continuous_const.sub continuous_id).continuousAt (by linarith)
  · have hv : rayFun s 1 = pole := by simp [rayFun]
    rw [ContinuousWithinAt, hv]
    have hle : 𝓝[unitInterval] (1 : ℝ) ≤ 𝓝[<] 1 ⊔ pure 1 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union]
      exact nhdsWithin_mono _ fun u hu => by
        rcases hu.2.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h
    refine (tendsto_sup.2 ⟨tendsto_rayFun_one s, ?_⟩).mono_left hle
    rw [tendsto_pure_left]
    intro V hV
    rw [hv]
    exact mem_of_mem_nhds hV

theorem rayFun_lt (s : Side) {t : ℝ} (ht : t < 1) : rayFun s t = realPt (s.sign * t / (1 - t)) := by
  simp [rayFun, ht]

theorem injective_rayRaw (s : Side) :
    Function.Injective (N1_1.rawOf (continuousOn_rayFun s)) := by
  intro u v he
  have he' : rayFun s u = rayFun s v := he
  have key : ∀ a b : ℝ, a < 1 → b < 1 → s.sign * a / (1 - a) = s.sign * b / (1 - b) → a = b := by
    intro a b ha hb hab
    have h1 : 0 < 1 - a := by linarith
    have h2 : 0 < 1 - b := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hab
    have hs := N4_5G.sign_ne s
    have : a * (1 - b) = b * (1 - a) := by
      have := mul_left_cancel₀ hs (by linarith [hab] : s.sign * (a * (1 - b)) = s.sign * (b * (1 - a)))
      exact this
    linarith
  apply Subtype.ext
  rcases (u.2.2).lt_or_eq with hu | hu <;> rcases (v.2.2).lt_or_eq with hv | hv
  · rw [rayFun_lt s hu, rayFun_lt s hv] at he'
    exact key _ _ hu hv (Complex.ofReal_injective (OnePoint.coe_injective he'))
  · rw [rayFun_lt s hu, show (v : ℝ) = 1 from hv] at he'
    simp [rayFun] at he'
    exact absurd he' (OnePoint.coe_ne_infty _)
  · rw [rayFun_lt s hv, show (u : ℝ) = 1 from hu] at he'
    simp [rayFun] at he'
    exact absurd he'.symm (OnePoint.coe_ne_infty _)
  · rw [hu, hv]

theorem alongRay_eq (s : Side) :
    alongRay s = Curve.ofRaw (N1_1.rawOf (continuousOn_rayFun s)) :=
  N1_1.ofFun_eq_rawOf (continuousOn_rayFun s)

theorem alongRay_start (s : Side) : (alongRay s).start = pt 0 := by
  rw [alongRay_eq, N4_3Rep.start_ofRaw]
  show rayFun s 0 = pt 0
  rw [rayFun_lt s zero_lt_one]
  simp [realPt]

theorem alongRay_finish (s : Side) : (alongRay s).finish = pole := by
  rw [alongRay_eq, N4_3Rep.finish_ofRaw]
  show rayFun s 1 = pole
  simp [rayFun]

theorem alongRay_openTrace (s : Side) : (alongRay s).openTrace = s.physicalRay := by
  rw [alongRay_eq, N4_5B.openTrace_ofRaw (injective_rayRaw s)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    show rayFun s t ∈ _
    rw [rayFun_lt s ht.2]
    refine ⟨_, ?_, rfl⟩
    show 0 < s.sign * (s.sign * t / (1 - t))
    rw [← mul_div_assoc, ← mul_assoc, N4_5G.sign_sq, one_mul]
    exact div_pos ht.1 (by linarith [ht.2])
  · rintro ⟨y, hy, rfl⟩
    have hy' : 0 < s.sign * y := hy
    set a := s.sign * y with ha
    refine ⟨⟨a / (1 + a), ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩⟩,
      ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    show rayFun s (a / (1 + a)) = realPt y
    rw [rayFun_lt s ((div_lt_one (by linarith)).2 (by linarith))]
    congr 2
    have h1 : (1 : ℝ) - a / (1 + a) = 1 / (1 + a) := by field_simp; ring
    rw [h1, mul_div_assoc, div_div_div_cancel_right₀ (by linarith : (1 + a) ≠ 0), div_one, ha,
      ← mul_assoc, N4_5G.sign_sq, one_mul]

/-! ### The base of a pocket on a missed side -/

theorem isEmbedding_realPt : Topology.IsEmbedding realPt :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding

theorem abs_of_ray {s : Side} {t : ℝ} (ht : 0 < s.sign * t) : |t| = s.sign * t := by
  rw [← abs_of_pos ht, abs_mul, abs_sign, one_mul]

/-- **The base of a pocket on a side the chord misses is the whole physical ray.** -/
theorem base_eq' {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) {s : Side}
    (hav : Disjoint c.realTrace s.ray)
    {p : Pocket} (hp : p.ofChord c) (hps : p.side = s) : p.base = s.physicalRay := by
  have hfl := first_last hs h0 h1 hp (hps ▸ hav)
  have hsc := hp.2.2.2.2.1
  have hbase : p.base ⊆ s.physicalRay := hps ▸ hp.2.2.2.2.2.1
  have hcont := hsc.1.1.2
  have hsub : s.physicalRay ⊆ closure half := by
    rintro _ ⟨x, -, rfl⟩; exact N9_8.realPt_mem_closure_half x
  have hpb : p.base = p.chart '' s.physicalRay := by rw [← hps]; rfl
  set S := realPt ⁻¹' p.base with hS
  have himg : realPt '' S = p.base := image_preimage_eq_of_subset fun q hq => by
    obtain ⟨x, -, rfl⟩ := hbase hq; exact ⟨x, rfl⟩
  have hSray : ∀ t ∈ S, 0 < s.sign * t := fun t ht => by
    obtain ⟨x, hx, hxe⟩ := hbase ht
    have : x = t := Complex.ofReal_injective (OnePoint.coe_injective hxe)
    exact this ▸ hx
  have hray : IsPreconnected s.ray := by
    cases s
    · have e : Side.left.ray = Iio 0 := by
        ext x; simp only [Side.ray, Side.sign, mem_setOf_eq, mem_Iio]; constructor <;> intro h <;>
          linarith
      rw [e]; exact isPreconnected_Iio
    · have e : Side.right.ray = Ioi 0 := by
        ext x; simp only [Side.ray, Side.sign, mem_setOf_eq, mem_Ioi]; constructor <;> intro h <;>
          linarith
      rw [e]; exact isPreconnected_Ioi
  have hphys : IsPreconnected s.physicalRay :=
    hray.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  have hbc : IsPreconnected p.base := by
    rw [hpb]; exact hphys.image _ (hcont.mono hsub)
  have hSc : IsPreconnected S := by
    rw [← isEmbedding_realPt.isInducing.isPreconnected_image, himg]; exact hbc
  have hcl : ∀ q ∈ closure s.physicalRay, q ∈ closure half → p.chart q ∈ closure p.base :=
    fun q hq hqh => by rw [hpb]; exact ((hcont q hqh).mono hsub).mem_closure_image hq
  -- `0` is in the closure of `S`
  have h0S : (0 : ℝ) ∈ closure S := by
    rw [isEmbedding_realPt.closure_eq_preimage_closure_image, himg]
    have := hcl _ (zero_mem_closure_ray s) (N9_8.realPt_mem_closure_half 0)
    have e : p.chart (realPt 0) = realPt 0 := by
      show p.chart (pt 0) = pt 0
      rw [hsc.1.2.1, hfl.1, h0]
    rw [e] at this
    exact this
  -- `S` is unbounded along the ray
  have hpole : pole ∈ closure p.base := by
    have := hcl _ (pole_mem_closure_ray s) N17_2Chart.pole_mem
    rwa [hsc.1.2.2, hfl.2, h1] at this
  have hunb : ∀ M : ℝ, ∃ t ∈ S, M < s.sign * t := by
    intro M
    by_contra hcon
    push_neg at hcon
    have hK : IsCompact (realPt '' Icc (-|M|) |M|) :=
      isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    have hsubK : p.base ⊆ realPt '' Icc (-|M|) |M| := by
      rw [← himg]
      refine image_mono fun t ht => ?_
      have h1' := hcon t ht
      have h2' := abs_of_ray (hSray t ht)
      rw [mem_Icc, ← abs_le, h2']
      exact h1'.trans (le_abs_self M)
    have := closure_minimal hsubK hK.isClosed hpole
    obtain ⟨t, -, ht⟩ := this
    exact OnePoint.coe_ne_infty _ ht
  ext q
  refine ⟨fun hq => hbase hq, ?_⟩
  rintro ⟨x, hx, rfl⟩
  have hx' : 0 < s.sign * x := hx
  obtain ⟨t1, ht1, ht1x⟩ := hunb (s.sign * x)
  obtain ⟨t2, ht2, ht2x⟩ := Metric.mem_closure_iff.1 h0S |x| (by rw [abs_of_ray hx']; exact hx')
  rw [Real.dist_eq, zero_sub, abs_neg] at ht2x
  have h2 : s.sign * t2 < s.sign * x := by
    rw [← abs_of_ray (hSray t2 ht2), ← abs_of_ray hx']; exact ht2x
  show x ∈ S
  cases s
  · simp only [Side.sign] at ht1x h2
    exact hSc.Icc_subset ht1 ht2 ⟨by linarith, by linarith⟩
  · simp only [Side.sign] at ht1x h2
    exact hSc.Icc_subset ht2 ht1 ⟨by linarith, by linarith⟩

theorem base_eq {c : Curve} (hc : N4_5I.Good c) {s : Side} (hav : Disjoint c.realTrace s.ray)
    {p : Pocket} (hp : p.ofChord c) (hps : p.side = s) : p.base = s.physicalRay :=
  base_eq' hc.1 hc.2.1 hc.2.2.1 hav hp hps

/-! ### The chart between the left ray and the chord -/

/-- **A left pocket chart is a chart between the left ray and the chord.** -/
theorem isBetween_pocket {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray)
    {p : Pocket} (hp : p.ofChord c) (hps : p.side = .left) :
    IsBetween (alongRay .left) c (onSphere p.dom) p.chart := by
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hps ▸ hav)
  have hsc := hp.2.2.2.2.1
  rw [hfl.1, hfl.2, hc.2.1, hc.2.2.1] at hsc
  refine ⟨by rw [alongRay_start, alongRay_finish]; exact hsc, ?_, ?_, ?_, ?_⟩
  · rw [alongRay_start]; exact hc.2.1
  · rw [alongRay_finish]; exact hc.2.2.1
  · rw [alongRay_openTrace]
    have := base_eq hc hav hp hps
    unfold Pocket.base at this
    rw [hps] at this
    exact this
  · have := hp.2.2.2.2.2.2.2.1
    rw [hps] at this
    simp only [Side.opp] at this
    rw [this]
    unfold Pocket.arc
    rw [hfl.1, hfl.2, N1_1.part_zero_one]

/-- **The chart between the left ray and a good chord missing it** is, on the closed half-plane,
a left pocket chart composed with a dilation. -/
theorem betweenChart_left {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = .left ∧ q.first = 0 ∧ q.last = 1 ∧
      ∃ a : ℝ, 0 < a ∧
        EqOn (betweenChart (alongRay .left) c) (q.chart ∘ dilation a) (closure half) := by
  obtain ⟨p, hp, hps, -⟩ := exists_side_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 .left hav
  have hex : ∃ f, ∃ U, IsBetween (alongRay .left) c U f :=
    ⟨p.chart, _, isBetween_pocket hc hav hp hps⟩
  obtain ⟨U, hU⟩ : ∃ U, IsBetween (alongRay .left) c U (betweenChart (alongRay .left) c) :=
    Classical.epsilon_spec hex
  obtain ⟨hfU, -, -, hbl, hbr⟩ := hU
  rw [alongRay_start, alongRay_finish] at hfU
  rw [alongRay_openTrace] at hbl
  obtain ⟨q, hq, hqs, hq0, hq1, hUq⟩ := region_eq_pocket hc hav hfU hbl hbr
  have hqsc := hq.2.2.2.2.1
  rw [hq0, hq1, hc.2.1, hc.2.2.1, ← hUq] at hqsc
  have hpole : pole ∉ U := by
    rw [hUq]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨a, ha, heq⟩ := N17_2Chart.stripChart_unique hpole hfU hqsc
  exact ⟨q, hq, hqs, hq0, hq1, a, ha, heq⟩

end IGBlueprint.Lib.N14_1
