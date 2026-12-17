import IGBlueprint.Arms
import IGBlueprint.Lib.N4_5C
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N9_8U

/-!
# Node 15.6: the pocket of a landed chord at `-1`

A chord `c` from `0` that stays in the open half-plane or on the positive axis before its end and
ends at a real point `y < -1` (`Land c y`) has a left pocket with first time `0` and last time `1`.

* `ray y`: the escape ray from `realPt y` along the negative axis to `pole`.
* `escaping c = c.join (ray y)` is a simple chord from `0` to `pole` (`simple_esc`), and the visit
  of `c` from `0` to `y` is a bounded left excursion of it (`exc_esc`). Its pocket
  (`N4_5C.exists_pocket_left`) is a pocket of `c` with first time `0` and last time `1`
  (`exists_pocket`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_6P

open IGBlueprint

/-! ### The landing data -/

/-- A chord from `0` that stays in the open half-plane or on the positive axis before its end and
ends at the real point `y < -1`. -/
structure Land (c : Curve) (y : ℝ) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  finish : c.finish = realPt y
  far : y < -1
  range : c.run '' Ico 0 1 ⊆ half ∪ realPt '' Ici 0

theorem realPt_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty _

theorem mem_half_iff {z : ℂ} : pt z ∈ half ↔ 0 < z.im := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← OnePoint.coe_injective he]
    exact hw
  · intro h
    exact ⟨z, h, rfl⟩

theorem realPt_not_half (x : ℝ) : realPt x ∉ half := by
  intro h
  have := mem_half_iff.1 h
  simp at this

theorem pole_not_half : pole ∉ half := by
  rintro ⟨w, -, he⟩
  exact pt_ne_pole w he

variable {c : Curve} {y : ℝ}

theorem Land.y_neg (hL : Land c y) : y < 0 := by linarith [hL.far]

/-- Off its end, a landed chord misses the negative axis and `pole`. -/
theorem Land.run_ne (hL : Land c y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x < 0)
    (hxy : x ≠ y) : c.run t ≠ realPt x ∧ c.run t ≠ pole := by
  rcases lt_or_eq_of_le ht.2 with h1 | h1
  · have hm := hL.range ⟨t, ⟨ht.1, h1⟩, rfl⟩
    rcases hm with hh | ⟨x', hx', he⟩
    · exact ⟨fun e => realPt_not_half x (e ▸ hh), fun e => pole_not_half (e ▸ hh)⟩
    · rw [← he]
      refine ⟨fun e => ?_, realPt_ne_pole x'⟩
      have := N9_8.realPt_injective e
      rw [mem_Ici] at hx'
      linarith
  · subst h1
    have hf : c.run 1 = realPt y := hL.finish
    rw [hf]
    exact ⟨fun e => hxy (N9_8.realPt_injective e).symm, realPt_ne_pole y⟩

theorem Land.trace_sub (hL : Land c y) : c.trace ⊆ closure half := by
  rintro _ ⟨t, ht, rfl⟩
  rcases lt_or_eq_of_le ht.2 with h1 | h1
  · rcases hL.range ⟨t, ⟨ht.1, h1⟩, rfl⟩ with hh | ⟨x', -, he⟩
    · exact subset_closure hh
    · rw [← he]
      exact N9_8.realPt_mem_closure_half x'
  · subst h1
    have hf : c.run 1 = realPt y := hL.finish
    rw [hf]
    exact N9_8.realPt_mem_closure_half y

/-! ### The escape ray -/

/-- The escape ray from `y` along the negative axis to `pole` (the body of `escaping`). -/
def rayF (y t : ℝ) : Sph := if t < 1 then realPt (y - t / (1 - t)) else pole

theorem tendsto_ray (y : ℝ) :
    Tendsto (fun t : ℝ => realPt (y - t / (1 - t))) (𝓝[<] 1) (𝓝 pole) := by
  show Tendsto (fun t : ℝ => pt (((y - t / (1 - t) : ℝ)) : ℂ)) _ _
  apply N1_1.tendsto_pole_of_norm
  have hden : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
    · have h := (continuous_sub_left (1 : ℝ)).tendsto (1 : ℝ)
      simp only [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact sub_pos.2 (mem_Iio.1 ht)
  have hnum : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun t : ℝ => t * (1 - t)⁻¹) (𝓝[<] 1) atTop :=
    hnum.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hden)
  have h2 : Tendsto (fun t : ℝ => t * (1 - t)⁻¹ - y) (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_right _ (-y) h1
  refine tendsto_atTop_mono (fun t => ?_) h2
  rw [Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
  linarith [neg_le_abs (y - t * (1 - t)⁻¹)]

theorem continuousOn_rayF (y : ℝ) : ContinuousOn (rayF y) (Icc 0 1) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with h | h
  · have hc : ContinuousAt (fun s : ℝ => realPt (y - s / (1 - s))) t := by
      have h0 : (1 : ℝ) - t ≠ 0 := by linarith
      have : ContinuousAt (fun s : ℝ => y - s / (1 - s)) t :=
        continuousAt_const.sub (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h0)
      exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.comp this
    have he : rayF y =ᶠ[𝓝 t] fun s => realPt (y - s / (1 - s)) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp only [rayF, if_pos (show s < 1 from hs)]
    exact (hc.congr he.symm).continuousWithinAt
  · subst h
    have hR : rayF y 1 = pole := by simp [rayF]
    show Tendsto (rayF y) (𝓝[Icc 0 1] 1) (𝓝 (rayF y 1))
    rw [hR, ← Ico_union_right zero_le_one, nhdsWithin_union, nhdsWithin_singleton]
    refine Tendsto.sup ?_ ?_
    · refine ((tendsto_ray y).congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [rayF, if_pos (show s < 1 from hs)]
    · have := tendsto_pure_nhds (rayF y) 1
      rwa [hR] at this

/-- The escape ray as a curve. -/
def ray (y : ℝ) : Curve := Curve.ofFun (rayF y)

theorem ray_spec (y : ℝ) (u : unitInterval) :
    (Classical.epsilon fun p : RawCurve => ∀ u, p u = rayF y u) u = rayF y u :=
  N1_2.ofFun_spec (continuousOn_rayF y) u

theorem ray_start (y : ℝ) : (ray y).start = realPt y := by
  unfold ray Curve.ofFun
  rw [N4_3Rep.start_ofRaw, ray_spec]
  simp [rayF]

theorem ray_finish (y : ℝ) : (ray y).finish = pole := by
  unfold ray Curve.ofFun
  rw [N4_3Rep.finish_ofRaw, ray_spec]
  simp [rayF]

theorem rayF_inj (y : ℝ) : InjOn (rayF y) (Icc 0 1) := by
  intro u hu v hv he
  rcases lt_or_eq_of_le hu.2 with hu1 | hu1 <;> rcases lt_or_eq_of_le hv.2 with hv1 | hv1
  · simp only [rayF, if_pos hu1, if_pos hv1] at he
    have h := N9_8.realPt_injective he
    have h1 : (1 : ℝ) - u ≠ 0 := by linarith
    have h2 : (1 : ℝ) - v ≠ 0 := by linarith
    field_simp at h
    linarith
  · simp only [rayF, if_pos hu1, hv1, lt_irrefl, if_false] at he
    exact absurd he (realPt_ne_pole _)
  · simp only [rayF, if_pos hv1, hu1, lt_irrefl, if_false] at he
    exact absurd he.symm (realPt_ne_pole _)
  · rw [hu1, hv1]

theorem ray_simple (y : ℝ) : (ray y).Simple := by
  unfold ray Curve.ofFun
  refine N4_5B.simple_ofRaw fun u v he => ?_
  rw [ray_spec, ray_spec] at he
  exact Subtype.ext (rayF_inj y u.2 v.2 he)

theorem ray_trace (y : ℝ) : (ray y).trace = rayF y '' Icc 0 1 :=
  N5_2.trace_ofFun (continuousOn_rayF y)

/-- Off its start, the escape ray is `pole` or a real point beyond `y`. -/
theorem ray_run (y : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr0 : 0 < r) :
    (ray y).run r = pole ∨ ∃ x < y, (ray y).run r = realPt x := by
  have hm : (ray y).run r ∈ (ray y).trace := N9_8.run_mem_trace _ r
  rw [ray_trace] at hm
  obtain ⟨t, ht, he⟩ := hm
  rcases lt_or_eq_of_le ht.2 with h1 | h1
  · simp only [rayF, if_pos h1] at he
    rcases lt_or_eq_of_le ht.1 with h0 | h0
    · right
      refine ⟨y - t / (1 - t), ?_, he.symm⟩
      have : 0 < t / (1 - t) := div_pos h0 (by linarith)
      linarith
    · exfalso
      rw [← h0] at he
      simp only [zero_div, sub_zero] at he
      have hs : (ray y).run 0 = (ray y).run r := by
        rw [show (ray y).run 0 = (ray y).start from rfl, ray_start, he]
      have := ray_simple y ⟨le_rfl, zero_le_one⟩ hr hs
      linarith
  · left
    rw [← he, h1]
    simp [rayF]

/-! ### The escaping chord -/

theorem esc_eq (c : Curve) :
    escaping c = Curve.ofFun (N1_1J.joinF c (ray (value c.finish).re)) := rfl

theorem Land.value_finish (hL : Land c y) : (value c.finish).re = y := by
  rw [hL.finish]
  rfl

theorem Land.match (hL : Land c y) : c.finish = (ray y).start := by
  rw [hL.finish, ray_start]

theorem Land.continuous_joinF (hL : Land c y) : Continuous (N1_1J.joinF c (ray y)) :=
  N1_1J.continuous_joinF hL.match

theorem Land.esc_spec (hL : Land c y) (u : unitInterval) :
    (Classical.epsilon fun p : RawCurve => ∀ u, p u = N1_1J.joinF c (ray y) u) u =
      N1_1J.joinF c (ray y) u :=
  N1_2.ofFun_spec hL.continuous_joinF.continuousOn u

theorem joinF_lo {a b : Curve} {t : ℝ} (ht : t ≤ 1 / 2) : N1_1J.joinF a b t = a.run (2 * t) := by
  simp only [N1_1J.joinF, if_pos ht]

theorem joinF_hi {a b : Curve} {t : ℝ} (ht : ¬ t ≤ 1 / 2) :
    N1_1J.joinF a b t = b.run (2 * t - 1) := by
  simp only [N1_1J.joinF, if_neg ht]

theorem Land.joinF_inj (hL : Land c y) : InjOn (N1_1J.joinF c (ray y)) (Icc 0 1) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, t ≤ 1 / 2 → ¬ s ≤ 1 / 2 →
      c.run (2 * t) ≠ (ray y).run (2 * s - 1) := by
    intro t ht s hs hts hss he
    have hr : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    rcases ray_run y hr (by linarith) with hp | ⟨x, hx, hxe⟩
    · exact (hL.run_ne h2t (x := -1) (by norm_num) (by linarith [hL.far])).2 (he.trans hp)
    · exact (hL.run_ne h2t (by linarith [hL.y_neg]) hx.ne).1 (he.trans hxe)
  intro t ht s hs he
  by_cases h1 : t ≤ 1 / 2 <;> by_cases h2 : s ≤ 1 / 2
  · rw [joinF_lo h1, joinF_lo h2] at he
    have := hL.simple ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [hs.1], by linarith⟩ he
    linarith
  · rw [joinF_lo h1, joinF_hi h2] at he
    exact absurd he (key t ht s hs h1 h2)
  · rw [joinF_hi h1, joinF_lo h2] at he
    exact absurd he.symm (key s hs t ht h2 h1)
  · rw [joinF_hi h1, joinF_hi h2] at he
    have := ray_simple y ⟨by linarith, by linarith [ht.2]⟩ ⟨by linarith, by linarith [hs.2]⟩ he
    linarith

theorem Land.simple_esc (hL : Land c y) : (escaping c).Simple := by
  rw [esc_eq, hL.value_finish]
  unfold Curve.ofFun
  refine N4_5B.simple_ofRaw fun u v he => ?_
  rw [hL.esc_spec, hL.esc_spec] at he
  exact Subtype.ext (hL.joinF_inj u.2 v.2 he)

theorem Land.trace_esc (hL : Land c y) :
    (escaping c).trace = N1_1J.joinF c (ray y) '' Icc 0 1 := by
  rw [esc_eq, hL.value_finish]
  exact N5_2.trace_ofFun hL.continuous_joinF.continuousOn

theorem Land.trace_sub_esc (hL : Land c y) : c.trace ⊆ (escaping c).trace := by
  rw [hL.trace_esc]
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  rw [joinF_lo (by linarith [hs.2])]
  congr 1
  ring

/-- A point of the escaping chord is a point of `c`, or `pole`, or a real point beyond `y`. -/
theorem Land.mem_esc (hL : Land c y) {q : Sph} (hq : q ∈ (escaping c).trace) :
    q ∈ c.trace ∨ q = pole ∨ ∃ x < y, q = realPt x := by
  rw [hL.trace_esc] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  by_cases h1 : t ≤ 1 / 2
  · rw [joinF_lo h1]
    exact Or.inl (N9_8.run_mem_trace c _)
  · rw [joinF_hi h1]
    rcases ray_run y (r := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ (by linarith) with
      hp | ⟨x, hx, hxe⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr ⟨x, hx, hxe⟩)

theorem Land.esc_start (hL : Land c y) : (escaping c).run 0 = pt 0 := by
  have h : (escaping c).start = N1_1J.joinF c (ray y) 0 := by
    rw [esc_eq, hL.value_finish]
    unfold Curve.ofFun
    rw [N4_3Rep.start_ofRaw, hL.esc_spec]
    rfl
  rw [show (escaping c).run 0 = (escaping c).start from rfl, h, joinF_lo (by norm_num),
    mul_zero]
  exact hL.start

theorem Land.esc_finish (hL : Land c y) : (escaping c).run 1 = pole := by
  have h : (escaping c).finish = N1_1J.joinF c (ray y) 1 := by
    rw [esc_eq, hL.value_finish]
    unfold Curve.ofFun
    rw [N4_3Rep.finish_ofRaw, hL.esc_spec]
    rfl
  rw [show (escaping c).run 1 = (escaping c).finish from rfl, h, joinF_hi (by norm_num)]
  norm_num
  exact ray_finish y

theorem Land.inside_esc (hL : Land c y) : (escaping c).trace ⊆ closure half := by
  intro q hq
  rcases hL.mem_esc hq with h | rfl | ⟨x, -, rfl⟩
  · exact hL.trace_sub h
  · exact N17_2Chart.pole_mem
  · exact N9_8.realPt_mem_closure_half x

/-- The finite points of the two chords in the open half-plane agree. -/
theorem Land.H_diff_esc (hL : Land c y) :
    IGBlueprint.H \ (escaping c).finiteTrace = IGBlueprint.H \ c.finiteTrace := by
  ext z
  constructor
  · rintro ⟨hz, hzt⟩
    exact ⟨hz, fun h => hzt (hL.trace_sub_esc h)⟩
  · rintro ⟨hz, hzt⟩
    refine ⟨hz, fun h => ?_⟩
    rcases hL.mem_esc h with h' | h' | ⟨x, -, hx⟩
    · exact hzt h'
    · exact pt_ne_pole z h'
    · have := OnePoint.coe_injective hx
      have hz' : 0 < z.im := hz
      rw [this] at hz'
      simp at hz'

/-! ### The excursion and its pocket -/

theorem Land.nonconst (hL : Land c y) : ∃ x ∈ unitInterval, c.run x ≠ c.run 0 := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun he => ?_⟩
  have h1 : c.run 1 = realPt y := hL.finish
  have h0 : c.run 0 = pt 0 := hL.start
  rw [h1, h0] at he
  have := OnePoint.coe_injective he
  have hy := hL.y_neg
  simp at this
  linarith

theorem Land.parts (hL : Land c y) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (escaping c).part 0 θ = c := by
  obtain ⟨θ, h0, h1, hp, -⟩ := N1_1J.join_parts hL.match hL.nonconst
    (by rw [ray_start, ray_finish]; exact realPt_ne_pole y)
  refine ⟨θ, h0, h1, ?_⟩
  rw [esc_eq, hL.value_finish]
  exact hp

theorem Land.exc (hL : Land c y) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hp : (escaping c).part 0 θ = c) : N4_5B.Exc (escaping c) 0 θ 0 y := by
  have hθ : (escaping c).run θ = realPt y := by
    rw [← N1_1J.part_finish, hp]
    exact hL.finish
  refine ⟨hL.simple_esc, hL.esc_finish, hL.esc_start, hL.inside_esc, le_rfl, h0, h1, ?_, hθ,
    hL.y_neg.ne', fun s hs hm => ?_⟩
  · rw [hL.esc_start]
    simp [realPt]
  · have hy := hL.y_neg
    have hx0 : 0 + (y - 0) * s < 0 := by nlinarith [hs.1]
    have hxy : y < 0 + (y - 0) * s := by nlinarith [hs.2]
    rcases hL.mem_esc hm with h | h | ⟨x, hx, he⟩
    · obtain ⟨t, ht, hte⟩ := h
      exact (hL.run_ne ht hx0 hxy.ne').1 hte
    · exact realPt_ne_pole _ h
    · have := N9_8.realPt_injective he
      linarith

/-- **The pocket of a landed chord**: a left pocket with first time `0` and last time `1`. -/
theorem Land.exists_pocket (hL : Land c y) :
    ∃ p : Pocket, p.side = Side.left ∧ p.first = 0 ∧ p.last = 1 ∧ p.ofChord c ∧
      realPt (-1) ∈ closure (onSphere p.dom) := by
  obtain ⟨θ, h0, h1, hp⟩ := hL.parts
  obtain ⟨p, hs, hf, hl, hdom, hc⟩ :=
    N4_5C.exists_pocket_left (hL.exc h0 h1 hp) le_rfl hL.y_neg
  have hy := hL.y_neg
  have hy0 : y ≠ 0 := hy.ne
  obtain ⟨r, hr, hball⟩ := N4_5C.near_gap (hL.exc h0 h1 hp) (x := ((-1 : ℝ) : ℂ))
    ⟨-1 / y, ⟨div_pos_of_neg_of_neg (by norm_num) hy, (div_lt_one_of_neg hy).2 (by linarith [hL.far])⟩,
      by
        show (((0 + (y - 0) * (-1 / y) : ℝ)) : ℂ) = ((-1 : ℝ) : ℂ)
        rw [zero_add, sub_zero, mul_div_assoc', mul_neg_one, neg_div, div_self hy0]⟩
  have hcl : ((-1 : ℝ) : ℂ) ∈ closure (points p.dom) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ : 0 < min ε r / 2 := by positivity
    have hd : dist (((-1 : ℝ) : ℂ) + ((min ε r / 2 : ℝ) : ℂ) * Complex.I) ((-1 : ℝ) : ℂ) =
        min ε r / 2 := by
      rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hδ.le]
    refine ⟨((-1 : ℝ) : ℂ) + ((min ε r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [hdom]
      refine hball _ ?_ (by simpa using hδ)
      rw [Metric.mem_ball, hd]
      linarith [min_le_right ε r]
    · rw [dist_comm, hd]
      linarith [min_le_left ε r]
  have hcl' : realPt (-1) ∈ closure (onSphere p.dom) :=
    mem_closure_image OnePoint.continuous_coe.continuousAt hcl
  obtain ⟨-, -, -, hcomp, hchart, hbase, hdisj, hbank, hsimp, hcal⟩ := hc
  unfold Pocket.arc at hbank hsimp
  rw [hf, hl, hp] at hbank hsimp
  rw [hf, hl] at hchart
  have hθ : (escaping c).run θ = c.run 1 := by
    rw [← N1_1J.part_finish, hp]
    rfl
  have h0' : (escaping c).run 0 = c.run 0 := by
    rw [hL.esc_start]
    exact hL.start.symm
  rw [hθ, h0'] at hchart
  refine ⟨{ p with first := 0, last := 1 }, hs, rfl, rfl, ⟨le_rfl, zero_lt_one, le_rfl, ?_, hchart,
    hbase, ?_, ?_, ?_, hcal⟩, hcl'⟩
  · rw [← hL.H_diff_esc]
    exact hcomp
  · exact hdisj.mono_right hL.trace_sub_esc
  · show bank p.chart p.side.opp = (c.part 0 1).openTrace
    rw [N1_1.part_zero_one]
    exact hbank
  · show (c.part 0 1).Simple
    rw [N1_1.part_zero_one]
    exact hsimp

end IGBlueprint.Lib.N15_6P
