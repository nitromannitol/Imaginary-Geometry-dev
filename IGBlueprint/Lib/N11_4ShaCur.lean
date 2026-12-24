import IGBlueprint.Lib.N11_4ShaWal

/-! # Node 11.4, a state is ready: the readings at a cursor of the pass

`Ln`: the chart `φ` of a lane between a flank `W` (on the side `s` of the chart) and a middle `X`. `own`, `opp_cases`: the points of the line at a cursor `c`.
`path_read`: on the path off the flank nothing is read. `cst_opp`: where the line runs along path and flank, one reads the wall with the other sign.
`own_cst`, `opp_cst`: where the wall is constant the word does not change. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sha
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdo (ray_sign ray_eq push_chart)

/-! ### Words -/

theorem loc_off {w : Wall} {r : ℝ} (h : ∀ i, r ≠ w.pos i) : ∀ᶠ r' in 𝓝 r, w.val r' = w.val r := by
  have h2 : ∀ᶠ r' in 𝓝 r, ∀ j, (w.pos j ≤ r' ↔ w.pos j ≤ r) := by
    rw [eventually_all]
    intro j
    rcases lt_or_gt_of_ne (h j) with hj | hj
    · filter_upwards [gt_mem_nhds hj] with r' hr' using iff_of_false (not_le.2 hr') (not_le.2 hj)
    · filter_upwards [lt_mem_nhds hj] with r' hr' using iff_of_true hr'.le hj.le
  filter_upwards [h2] with r' hr
  unfold Wall.val
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [if_congr (hr j) rfl rfl]

/-- Off the marks the weight is locally constant. -/
theorem cum_near {w : Word} (ho : w.ordered) {t : Side} {v : ℝ} (hv : v ∈ t.ray) (hm : v ∉ w.marks) : ∀ᶠ u in 𝓝 v, w.cum t |u| = w.cum t |v| := by
  have h : ∀ i : Fin (w.atSide t).length, ∀ᶠ u in 𝓝 v, (|((w.atSide t).get i).1| ≤ |u| ↔ |((w.atSide t).get i).1| ≤ |v|) := fun i => by
    have hne : |((w.atSide t).get i).1| ≠ |v| := fun e => by
      have h1 := N8_1Fin.position_sign ho t i
      rw [N8_1Fin.position_get w t i] at h1
      have h2 := N8_2Totals.mem_marks_of_mem (List.get_mem (w.atSide t) i)
      refine hm ?_
      have h3 : ((w.atSide t).get i).1 = v := by
        have h4 : 0 < t.sign * v := hv
        have a1 : ∀ z : ℝ, 0 ≤ t.sign * z → |z| = t.sign * z := fun z hz => by
          rw [← abs_of_nonneg hz, abs_mul]; cases t <;> simp [Side.sign]
        rw [a1 _ h1, a1 _ h4.le] at e
        exact mul_left_cancel₀ (sign_ne t) e
      rwa [h3] at h2
    have c : Tendsto (fun u : ℝ => |u|) (𝓝 v) (𝓝 |v|) := continuous_abs.continuousAt
    rcases lt_or_gt_of_ne hne with hj | hj
    · filter_upwards [c.eventually (lt_mem_nhds hj)] with u hu using iff_of_true hu.le hj.le
    · filter_upwards [c.eventually (gt_mem_nhds hj)] with u hu using iff_of_false (not_le.2 hu) (not_le.2 hj)
  filter_upwards [eventually_all.2 h] with u hu
  unfold Word.cum
  exact Finset.sum_congr rfl fun j _ => by rw [if_congr (hu j) rfl rfl]

/-- A jump at a mark cannot be missed. -/
theorem no_jump {w : Word} {t : Side} {v : ℝ} (hv : v ∈ t.ray) (h : ∀ᶠ u in 𝓝 v, w.cum t |u| = w.cum t |v|) : ∀ᶠ z in 𝓝[<] |v|, w.cum t z = w.cum t |v| := by
  have h0 := (ray_eq hv).2
  have c : Tendsto (fun z : ℝ => t.sign * z) (𝓝 |v|) (𝓝 v) := by
    have : Tendsto (fun z : ℝ => t.sign * z) (𝓝 |v|) (𝓝 (t.sign * |v|)) := (continuous_const.mul continuous_id).continuousAt
    rwa [← (ray_eq hv).1] at this
  filter_upwards [(c.eventually h).filter_mono nhdsWithin_le_nhds, (lt_mem_nhds h0).filter_mono nhdsWithin_le_nhds] with z hz hz0
  rwa [(ray_sign (s := t) hz0).2] at hz

/-! ### A lane -/

/-- The chart of a lane between the flank `W` and the middle `X`. -/
structure Ln (s : Side) (φ : SphereMap) (W X : Set Sph) : Prop where
  cont : ContinuousOn φ (closure half)
  inj : InjOn φ (closure half)
  own : ∀ q ∈ s.ray, φ (realPt q) ∈ W
  opp : ∀ q ∈ s.opp.ray, φ (realPt q) ∈ X
  inn : ∀ p ∈ half, φ p ∉ W ∧ φ p ∉ X
  dj : Disjoint W X
  zero : φ (pt 0) ∈ W
  inf : φ pole ∈ W

variable {k : ℝ} {s : Side} {w : Wall} {h : HField} {c : Cursor} {φ : SphereMap} {W X : Set Sph} {v q : ℝ}

theorem opp_ray : v ∈ s.opp.ray ↔ s.sign * v < 0 := by
  show 0 < s.opp.sign * v ↔ _
  rw [sign_opp, neg_mul, neg_pos]

theorem ray_nhds {s : Side} {v : ℝ} (hv : v ∈ s.ray) : ∀ᶠ u in 𝓝 v, u ∈ s.ray :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hv

theorem side_two (s τ : Side) : τ = s ∨ τ = s.opp := by cases s <;> cases τ <;> simp [Side.opp]

/-- The reading on the side of the wall. -/
theorem own_val (hk : 0 < k) (S : St k s w h c) (hv : v ∈ s.ray) (e : c.chart (realPt v) = realPt q) : c.w.cum s |v| = w.val |q| - 2 := by
  have hT := S.trav
  obtain ⟨hv1, hv0⟩ := ray_eq hv
  obtain ⟨g, hg, hm⟩ := hT.real
  have hv' : 0 < s.sign * v := hv
  have gv : g v = q := realPt_inj ((hg v hv'.le).symm.trans e)
  obtain ⟨q', hq', e'⟩ := trav_ray hT hv
  have hq : q ∈ s.ray := realPt_inj (e'.trans e) ▸ hq'
  let G : ℝ → ℝ := fun z => |(value (c.chart (realPt (s.sign * z)))).re|
  have hG : Continuous G := (hT.emb.continuous_re.comp (continuous_const.mul continuous_id)).abs
  have G0 : G |v| = |q| := by show |(value (c.chart (realPt (s.sign * |v|)))).re| = _; rw [← hv1, Emb.re_eq e]
  have Gz : ∀ z, 0 < z → c.chart (realPt (s.sign * z)) = realPt (g (s.sign * z)) ∧ g (s.sign * z) ∈ s.ray := fun z hz => by
    have h1 := (ray_sign (s := s) hz).1
    obtain ⟨y, hy, e1⟩ := trav_ray hT h1
    have e2 := hg _ (le_of_lt h1)
    exact ⟨e2, realPt_inj (e1.trans e2) ▸ hy⟩
  have a1 : ∀ y : ℝ, y ∈ s.ray → |y| = s.sign * y := fun y hy => by
    have hy' : 0 < s.sign * y := hy
    rw [← abs_of_pos hy', abs_mul]; cases s <;> simp [Side.sign]
  have Gt : ∀ z, |v| < z → |q| < G z := fun z hz => by
    have hz0 := hv0.trans hz
    obtain ⟨e1, e2⟩ := Gz z hz0
    have e3 : G z = s.sign * g (s.sign * z) := by show |_| = _; rw [Emb.re_eq e1, a1 _ e2]
    rw [e3, a1 _ hq, ← gv]
    have m1 : v ∈ {x | 0 ≤ s.sign * x} := hv'.le
    have m2 : s.sign * z ∈ {x | 0 ≤ s.sign * x} := (show 0 < s.sign * (s.sign * z) from (ray_sign (s := s) hz0).1).le
    have hz' : s.sign * v < z := by rw [← a1 v hv]; exact hz
    cases s
    · have h1 : (-1 : ℝ) * v < z := hz'
      have := hm m2 m1 (by show (-1 : ℝ) * z < v; linarith)
      show (-1 : ℝ) * g v < -1 * g (Side.left.sign * z)
      linarith
    · have h1 : (1 : ℝ) * v < z := hz'
      have := hm m1 m2 (by show v < (1 : ℝ) * z; linarith)
      show (1 : ℝ) * g v < 1 * g (Side.right.sign * z)
      linarith
  have hlim : Tendsto G (𝓝[>] |v|) (𝓝[>] |q|) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hG.tendsto |v|; rw [G0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using Gt z hz
  refine st_value S s (abs_nonneg v) ?_ hk
  filter_upwards [hlim.eventually (right_ev w |q|), self_mem_nhdsWithin] with z hz (hzv : |v| < z)
  have hzs : s.sign * z ∈ s.ray := (ray_sign (hv0.trans hzv)).1
  have hn0 : ∀ᶠ x : ℝ in 𝓝 (s.sign * z), x ∈ s.ray := ray_nhds hzs
  have hn : near s c.chart (s.sign * z) := hn0.mono fun x hx => trav_ray hT hx
  have hopp : c.chart (realPt (s.sign * z)) ∉ s.opp.physicalRay := by
    obtain ⟨y, hy, e⟩ := trav_ray hT hzs
    have hy : 0 < s.sign * y := hy
    rw [← e, mem_opp]; exact not_lt.2 hy.le
  refine ⟨fun h => absurd h hopp, fun _ => ?_⟩
  have : seen s w c.chart (s.sign * z) = w.val |q| := by unfold seen; rw [ite_eq_left hn]; exact hz
  rw [this]; ring

/-- On the other side, where the line runs along the flank. -/
theorem val_opp (hk : 0 < k) (S : St k s w h c) (hv : v ∈ s.opp.ray) (e : c.chart (realPt v) = realPt q) (hn : ∀ᶠ u : ℝ in 𝓝 v, c.chart (realPt u) ∈ s.physicalRay)
    (H : ∀ᶠ r in 𝓝 |q|, w.val r = w.val |q|) : c.w.cum s.opp |v| = -w.val |q| := by
  have hT := S.trav
  refine st_value S s.opp (abs_nonneg v) ?_ hk
  have hc : Tendsto (fun z : ℝ => s.opp.sign * z) (𝓝 |v|) (𝓝 v) := by
    have : Tendsto (fun z : ℝ => s.opp.sign * z) (𝓝 |v|) (𝓝 (s.opp.sign * |v|)) := (continuous_const.mul continuous_id).continuousAt
    rwa [← (ray_eq hv).1] at this
  have h1 : Tendsto (fun u : ℝ => |(value (c.chart (realPt u))).re|) (𝓝 v) (𝓝 |q|) := by
    have := (hT.emb.continuous_re.abs).tendsto v
    rwa [Emb.re_eq e] at this
  filter_upwards [(hc.eventually (hn.eventually_nhds.and (h1.eventually H))).filter_mono nhdsWithin_le_nhds] with z hz
  have hopp : c.chart (realPt (s.opp.sign * z)) ∉ s.opp.physicalRay := by
    obtain ⟨y, hy, e⟩ := hz.1.self_of_nhds
    have hy : 0 < s.sign * y := hy
    rw [← e, mem_opp]; exact not_lt.2 hy.le
  refine ⟨fun h => absurd h hopp, fun _ => ?_⟩
  have : seen s w c.chart (s.opp.sign * z) = w.val |q| := by unfold seen; rw [ite_eq_left (show near s c.chart (s.opp.sign * z) from hz.1)]; exact hz.2
  rw [this, sign_opp]; ring

/-! ### The points of the line -/

section
variable (L : Ln s φ W X) (S : St k s w h c)
include L S

/-- The points ahead: on the flank, off the path. -/
theorem own (hk : 0 < k) (hv : v ∈ s.ray) : ∃ q ∈ s.ray, c.chart (realPt v) = realPt q ∧ φ (c.chart (realPt v)) ∈ W ∧ φ (c.chart (realPt v)) ∉ X ∧
    φ (c.chart (realPt v)) ∉ φ '' c.past.trace ∧ c.w.cum s |v| = w.val |q| - 2 := by
  have hT := S.trav
  obtain ⟨q, hq, e⟩ := trav_ray hT hv
  have h1 : φ (c.chart (realPt v)) ∈ W := by rw [← e]; exact L.own q hq
  refine ⟨q, hq, e.symm, h1, disjoint_left.1 L.dj h1, ?_, own_val hk S hv e.symm⟩
  rintro ⟨p, hp, e1⟩
  have h2 := L.inj (hT.walk.sub hp) (hT.emb.maps (realPt_mem v)) e1
  obtain ⟨x, hx, e2⟩ := hT.of_trace (realPt_mem v) (h2 ▸ hp)
  rw [realPt_inj e2] at hx
  exact absurd (show 0 < s.sign * v from hv) (not_lt.2 hx)

variable (hO : Disjoint (φ '' c.past.trace) X)
include hO

/-- The points behind: on the middle, or on the path. -/
theorem opp_cases (hk : 0 < k) (hv : v ∈ s.opp.ray) :
    (φ (c.chart (realPt v)) ∈ X ∧ φ (c.chart (realPt v)) ∉ φ '' c.past.trace ∧ c.w.cum s.opp |v| = avoid k) ∨
      (c.chart (realPt v) ∈ c.past.trace ∧ φ (c.chart (realPt v)) ∉ X) := by
  have h1 : c.chart (realPt v) ∈ s.opp.physicalRay ∪ c.past.trace := by
    rw [← S.trav.left]
    exact mem_image_of_mem _ ⟨v, (opp_ray.1 hv).le, rfl⟩
  rcases h1 with h1 | h1
  · left
    have h2 : φ (c.chart (realPt v)) ∈ X := by obtain ⟨y, hy, e⟩ := h1; rw [← e]; exact L.opp y hy
    exact ⟨h2, disjoint_right.1 hO h2, st_reading_opp hk S hv h1⟩
  · exact Or.inr ⟨h1, disjoint_left.1 hO (mem_image_of_mem _ h1)⟩

omit hO in
/-- A point behind on the flank. -/
theorem flank_pt (hW : φ (c.chart (realPt v)) ∈ W) : c.chart (realPt v) = pt 0 ∨ c.chart (realPt v) ∈ s.physicalRay := by
  rcases closed_cases (S.trav.emb.maps (realPt_mem v)) with h1 | h1 | ⟨x, h1⟩
  · exact absurd hW (L.inn _ h1).1
  · exact absurd (S.trav.emb.inj (realPt_mem v) N17_2Chart.pole_mem (h1.trans S.trav.emb.inf.symm)) (OnePoint.coe_ne_infty _)
  · rw [h1] at hW ⊢
    rcases lt_trichotomy (s.sign * x) 0 with h2 | h2 | h2
    · exact absurd (L.opp x (opp_ray.2 h2)) (disjoint_left.1 L.dj hW)
    · left; rw [(mul_eq_zero.1 h2).resolve_left (sign_ne s)]; exact realPt_zero
    · exact Or.inr ⟨x, h2, rfl⟩

/-- On the path, off the flank, nothing is read. -/
theorem path_read (hk : 0 < k) {τ : Side} (hv : v ∈ τ.ray) (hP : φ (c.chart (realPt v)) ∈ φ '' c.past.trace) (hW : φ (c.chart (realPt v)) ∉ W) :
    c.w.cum τ |v| = 0 := by
  rcases side_two s τ with rfl | rfl
  · obtain ⟨-, -, -, h1, -⟩ := own L S hk hv
    exact absurd h1 hW
  rcases opp_cases L S hO hk hv with ⟨-, h1, -⟩ | ⟨h1, h2⟩
  · exact absurd hP h1
  refine st_reading_path hk S hv ?_
  rcases closed_cases (S.trav.emb.maps (realPt_mem v)) with h3 | h3 | ⟨x, h3⟩
  · exact h3
  · exact absurd (S.trav.emb.inj (realPt_mem v) N17_2Chart.pole_mem (h3.trans S.trav.emb.inf.symm)) (OnePoint.coe_ne_infty _)
  · exfalso
    rw [h3] at h2 hW
    rcases lt_trichotomy (s.sign * x) 0 with h4 | h4 | h4
    · exact h2 (L.opp x (opp_ray.2 h4))
    · rw [(mul_eq_zero.1 h4).resolve_left (sign_ne s), realPt_zero] at hW; exact hW L.zero
    · exact hW (L.own x h4)

omit hO in
/-- Where the line behind runs along the flank it does so on the open ray. -/
theorem tip_ray (hW : ∀ᶠ u : ℝ in 𝓝 v, φ (c.chart (realPt u)) ∈ W) :
    ∃ q ∈ s.ray, c.chart (realPt v) = realPt q ∧ ∀ᶠ u : ℝ in 𝓝 v, c.chart (realPt u) ∈ s.physicalRay := by
  have E := S.trav.emb
  have h1 : ∀ᶠ u : ℝ in 𝓝 v, ∃ y, 0 ≤ s.sign * y ∧ c.chart (realPt u) = realPt y := hW.mono fun u hu => by
    rcases flank_pt L S hu with h | ⟨y, hy, h⟩
    · exact ⟨0, by simp, h.trans realPt_zero.symm⟩
    · exact ⟨y, le_of_lt hy, h.symm⟩
  obtain ⟨q, q0, e⟩ := h1.self_of_nhds
  have key := nhds_le_map E.continuous_re h1 (fun x hx x' hx' hh => by
    obtain ⟨y, -, e1⟩ := hx; obtain ⟨y', -, e2⟩ := hx'
    have hh : (value (c.chart (realPt x))).re = (value (c.chart (realPt x'))).re := hh
    rw [Emb.re_eq e1, Emb.re_eq e2] at hh
    exact realPt_inj (E.inj (realPt_mem x) (realPt_mem x') (by rw [e1, e2, hh])))
  rw [Emb.re_eq e] at key
  have h2 : ∀ᶠ y : ℝ in 𝓝 q, 0 ≤ s.sign * y := by
    refine key ?_
    show ∀ᶠ u : ℝ in 𝓝 v, 0 ≤ s.sign * (value (c.chart (realPt u))).re
    filter_upwards [h1] with u h5
    obtain ⟨y, hy, e1⟩ := h5
    rwa [Emb.re_eq e1]
  have hq : q ∈ s.ray := by
    refine lt_of_le_of_ne q0 fun h3 => ?_
    have h4 : q = 0 := (mul_eq_zero.1 h3.symm).resolve_left (sign_ne s)
    subst h4
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h2
    have := h5 (y := -(s.sign * (ε / 2))) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_pos (by linarith)]; linarith)
    rw [mul_neg, ← mul_assoc, sign_sq, one_mul] at this
    linarith
  refine ⟨q, hq, e, ?_⟩
  have h3 : ∀ᶠ u : ℝ in 𝓝 v, 0 < s.sign * (value (c.chart (realPt u))).re := by
    have hc : Continuous fun u : ℝ => s.sign * (value (c.chart (realPt u))).re := continuous_const.mul E.continuous_re
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < s.sign * (value (c.chart (realPt v))).re
    rw [Emb.re_eq e]; exact hq
  filter_upwards [h1, h3] with u h5 h4
  obtain ⟨y, -, e1⟩ := h5
  rw [Emb.re_eq e1] at h4
  exact ⟨y, h4, e1.symm⟩

omit hO L S in
theorem to_abs {Q : ℝ → Prop} (hq : q ∈ s.ray) (h : ∀ᶠ y in 𝓝 q, Q |y|) : ∀ᶠ r in 𝓝 |q|, Q r := by
  have h0 := (ray_eq hq).2
  have c : Tendsto (fun z : ℝ => s.sign * z) (𝓝 |q|) (𝓝 q) := by
    have : Tendsto (fun z : ℝ => s.sign * z) (𝓝 |q|) (𝓝 (s.sign * |q|)) := (continuous_const.mul continuous_id).continuousAt
    rwa [← (ray_eq hq).1] at this
  filter_upwards [c.eventually h, lt_mem_nhds h0] with z hz hz0
  rwa [(ray_sign (s := s) hz0).2] at hz

omit hO L in
/-- No mark ahead: the wall is constant. -/
theorem cst_own (hk : 0 < k) (hv : v ∈ s.ray) (e : c.chart (realPt v) = realPt q) (hq : q ∈ s.ray) (H : ∀ᶠ u in 𝓝 v, c.w.cum s |u| = c.w.cum s |v|) :
    ∀ᶠ r in 𝓝 |q|, w.val r = w.val |q| := by
  refine to_abs hq (Q := fun r => w.val r = w.val |q|) ?_
  have h1 := push_chart S hv e (Q := fun p => ∀ y, p = realPt y → w.val |y| = w.val |q|) (by
    filter_upwards [H, ray_nhds hv] with u hu hu' y e1
    rw [own_val hk S hu' e1, own_val hk S hv e] at hu
    linarith)
  exact h1.mono fun y hy => hy y rfl

omit hO in
/-- **The line behind along path and flank reads the wall with the other sign.** -/
theorem cst_opp (hk : 0 < k) (hv : v ∈ s.opp.ray) (H : ∀ᶠ u in 𝓝 v, c.w.cum s.opp |u| = c.w.cum s.opp |v|)
    (hW : ∀ᶠ u : ℝ in 𝓝 v, φ (c.chart (realPt u)) ∈ W) :
    ∃ q ∈ s.ray, c.chart (realPt v) = realPt q ∧ (∀ᶠ r in 𝓝 |q|, w.val r = w.val |q|) ∧ c.w.cum s.opp |v| = -w.val |q| := by
  have E := S.trav.emb
  obtain ⟨q, hq, e, hn⟩ := tip_ray L S hW
  have key := nhds_le_map E.continuous_re hn (fun x hx x' hx' hh => by
    obtain ⟨y, -, e1⟩ := hx; obtain ⟨y', -, e2⟩ := hx'
    have hh : (value (c.chart (realPt x))).re = (value (c.chart (realPt x'))).re := hh
    rw [Emb.re_eq e1.symm, Emb.re_eq e2.symm] at hh
    exact realPt_inj (E.inj (realPt_mem x) (realPt_mem x') (by rw [← e1, ← e2, hh])))
  rw [Emb.re_eq e] at key
  have h1 : ∀ᶠ r in 𝓝 |q|, (∀ i, r ≠ w.pos i) → w.val r = -c.w.cum s.opp |v| := by
    refine to_abs hq (Q := fun r => (∀ i, r ≠ w.pos i) → w.val r = -c.w.cum s.opp |v|) (key ?_)
    show ∀ᶠ u : ℝ in 𝓝 v, (∀ i, |(value (c.chart (realPt u))).re| ≠ w.pos i) → w.val |(value (c.chart (realPt u))).re| = -c.w.cum s.opp |v|
    filter_upwards [H, hn.eventually_nhds, ray_nhds hv] with u h1 h2 h3 h4
    obtain ⟨y, -, e1⟩ := h2.self_of_nhds
    rw [Emb.re_eq e1.symm] at h4 ⊢
    rw [← h1, val_opp hk S h3 e1.symm h2 (loc_off h4), neg_neg]
  have h2 : ∀ᶠ r in 𝓝 |q|, w.val r = -c.w.cum s.opp |v| := by
    refine fill ?_
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, off_pos w |q|] with r h3 h4 using h3 h4
  have h3 := h2.self_of_nhds
  exact ⟨q, hq, e, h2.mono fun r hr => hr.trans h3.symm, by rw [h3, neg_neg]⟩

omit hO L in
/-- Where the wall ahead is constant the word does not change. -/
theorem own_cst (hk : 0 < k) (hv : v ∈ s.ray) (e : c.chart (realPt v) = realPt q) (H : ∀ᶠ r in 𝓝 |q|, w.val r = w.val |q|) :
    ∀ᶠ u in 𝓝 v, c.w.cum s |u| = c.w.cum s |v| := by
  have h1 : Tendsto (fun u : ℝ => |(value (c.chart (realPt u))).re|) (𝓝 v) (𝓝 |q|) := by
    have := (S.trav.emb.continuous_re.abs).tendsto v
    rwa [Emb.re_eq e] at this
  filter_upwards [h1.eventually H, ray_nhds hv] with u h2 h3
  obtain ⟨y, -, e1⟩ := trav_ray S.trav h3
  rw [Emb.re_eq e1.symm] at h2
  rw [own_val hk S h3 e1.symm, own_val hk S hv e, h2]

omit hO in
theorem opp_cst (hk : 0 < k) (hv : v ∈ s.opp.ray) (hW : ∀ᶠ u : ℝ in 𝓝 v, φ (c.chart (realPt u)) ∈ W)
    (H : ∀ q ∈ s.ray, c.chart (realPt v) = realPt q → ∀ᶠ r in 𝓝 |q|, w.val r = w.val |q|) : ∀ᶠ u in 𝓝 v, c.w.cum s.opp |u| = c.w.cum s.opp |v| := by
  obtain ⟨q, hq, e, hn⟩ := tip_ray L S hW
  have H := H q hq e
  have h1 : Tendsto (fun u : ℝ => |(value (c.chart (realPt u))).re|) (𝓝 v) (𝓝 |q|) := by
    have := (S.trav.emb.continuous_re.abs).tendsto v
    rwa [Emb.re_eq e] at this
  filter_upwards [h1.eventually H.eventually_nhds, hn.eventually_nhds, ray_nhds hv] with u h2 h3 h4
  obtain ⟨y, -, e1⟩ := h3.self_of_nhds
  rw [Emb.re_eq e1.symm] at h2
  have h5 := h2.self_of_nhds
  rw [val_opp hk S hv e hn H, val_opp hk S h4 e1.symm h3 (h2.mono fun r hr => hr.trans h5.symm), h5]

end

end IGBlueprint.Lib.N11_4Sha
