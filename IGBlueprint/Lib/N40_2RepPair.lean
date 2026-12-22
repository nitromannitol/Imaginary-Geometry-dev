import IGBlueprint.Lib.N40_2RepTrk
import IGBlueprint.Lib.N40_2RepTwin
import IGBlueprint.Lib.N40_2RepRel
import IGBlueprint.Lib.N73_1FinGood

/-!
# Node 40.2, repaired form: the runs of a field and of its slide

`Same`: the held ray `c` of the field `g` is described by the pair `x`, and the held ray `c'` of the field `g + f - m r` is
described by the twin of `x`. `Same.agree`: then both agree, up to the turn by `m`, until the exit from a window `V` which
is away from the support of `f`. `Same.step`: this is preserved by a change before the exit. `pair_run`: so the runs agree
up to the exit from `V`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N29_1 (cutExteriorField cutCorrection)
open IGBlueprint.Lib.N22_1Fin (SamePast Leaves)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ θ' K : ℝ}
  {c c' : HeldRay} {x : St × DiskField} {y : St} {e e' : PlaneRay} {d : Radial} {f : ℂ → ℝ} {Θ : St → DiskField} {m : ℤ}
  {V : Window} {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)}

/-! ### The ray leaves the window -/

theorem Inv.trans (h : Inv F p g S j θ c x) : Tendsto c.e.η atTop (Bornology.cobounded ℂ) := by
  have hg := h.held.gen
  have ht := (N20_0.radial_geometry_of_cis (cis_inward h.driver)).2.2.2
  have h1 : Tendsto (fun u : ℝ≥0 => pt (c.e.η (x.1.2.2.1 + u))) atTop (𝓝 pole) := by
    have hc := (N21_2Fin.rd hg x.1.2.2.1)
    have h2 : Tendsto (fun u => pt ((rd F x).tip u)) atTop (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto 0).comp h.ok.frm.reg.tip
    have h3 : ContinuousAt (c.e.inv x.1.2.2.1) (pt 0) := by
      refine hc.1.2.continuousAt (mem_of_superset ?_ subset_closure)
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball |>.mem_nhds ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    have h4 := h3.tendsto.comp h2
    rw [hc.2.1] at h4
    refine h4.congr fun u => ?_
    have := N73_1Fin.chart_tip hg x.1.2.2.1 u
    rw [Function.comp_apply, ← this]
    congr 2
    exact congrFun ht u
  refine N24_5.tendsto_cobounded_of_pt ?_
  have h2 : Tendsto (fun t : ℝ => (t - x.1.2.2.1).toNNReal) atTop atTop :=
    tendsto_real_toNNReal_atTop.comp (tendsto_atTop_add_const_right _ (-x.1.2.2.1) tendsto_id)
  refine (h1.comp h2).congr' ?_
  filter_upwards [eventually_ge_atTop x.1.2.2.1] with t ht
  show pt (c.e.η (x.1.2.2.1 + ((t - x.1.2.2.1).toNNReal : ℝ))) = pt (c.e.η t)
  rw [Real.coe_toNNReal _ (sub_nonneg.2 ht), add_sub_cancel]

theorem Inv.leaves (h : Inv F p g S j θ c x) (h0 : (0:ℂ) ∈ points V) (hV : IsCompact (closure (points V))) :
    Leaves V c.e := by
  refine N22_1Fin.leaves_of h0 (h.held.gen 0).1 (N20_0.continuous_of_generated h.held.gen).2 ?_
  have hb : (points V)ᶜ ∈ Bornology.cobounded ℂ := Bornology.isBounded_def.1 (hV.isBounded.subset subset_closure)
  exact (h.trans.eventually hb).exists

theorem trace_exit (hg : e.generated) (hl : Leaves V e) (h0 : (0:ℂ) ∈ points V) :
    e.trace (e.exitTime V) ⊆ closure (points V) := by
  have hc := (N20_0.continuous_of_generated hg).2
  have h1 : Iio (e.exitTime V) ⊆ e.η ⁻¹' closure (points V) := fun t ht => subset_closure (hl.2 t ht)
  have h2 : Iic (e.exitTime V) ⊆ e.η ⁻¹' closure (points V) := by
    rw [← closure_Iio]; exact closure_minimal h1 (isClosed_closure.preimage hc)
  rintro z (rfl | ⟨t, ht, rfl⟩)
  · exact subset_closure h0
  · exact h2 ht

/-! ### The field of the twin -/

theorem fills_twin (hy : Held S j y e) (hΘ' : Θ y = regular dWin (lft e y.2.2.1 f)) {b : DiskField} (hb : Fills b)
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (hd : Disjoint (tsupport f) (e.trace y.2.2.1)) : Fills (tau p m Θ (y, b)).2 := by
  show Fills (shift (b + Θ y) _)
  rw [hΘ']
  have h1 := (lifted_mem hy.gen hfs hfc hd).1.continuous
  exact (hb.add (fills_regular h1.continuousOn)).add (fills_regular continuousOn_const)

theorem twin_cut (hy : Held S j y e) (hΘ' : Θ y = regular dWin (lft e y.2.2.1 f)) {b : DiskField} {H : PlaneField}
    (hb : cutExteriorField p e y.2.2.1 H = restrictField punctured b) (hfs : Continuous f) (hfc : HasCompactSupport f)
    (hs : SamePast e' (e.addIndex (-m)) y.2.2.1) :
    cutExteriorField p e' y.2.2.1 (shift (H + regular ⊤ f) (-(m * p.r))) =
      restrictField punctured (tau p m Θ (y, b)).2 := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hfs
  rw [cut_congr hs]
  show cutExteriorField p e _ _ = restrictField punctured (shift (b + Θ y) _)
  rw [cut_shift hy.gen, cut_tilt hy.gen p _ H hfs hC, hb, hΘ', restrict_shift']
  exact congrArg (fun k => shift k _) (N4_1.restrictField_add punctured_le _ _).symm

/-- The next state of the twin is the twin of the next state. -/
theorem twS_nxt (hj : j < S.length) {d d' : Radial} {v : ℝ≥0} (δ θ : ℝ)
    (h : ∀ s ≤ v, d'.W s = d.W s + 2 * π * m ∧ ∀ i < S.length, d'.V i s = d.V i s + 2 * π * m) :
    twS m (nxt S j δ θ y d v) = nxt S j δ θ (twS m y) d' v := by
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (Prod.ext rfl (Prod.ext rfl ?_)))
  · show (if t < y.2.2.1 then y.1 t else _) - _ = if t < y.2.2.1 then y.1 t - _ else
      -d'.W (min (t - y.2.2.1).toNNReal v)
    split_ifs
    · rfl
    · rw [(h _ (min_le_right _ _)).1]; ring
  · show (if t < y.2.2.1 then y.2.1 t else _) = if t < y.2.2.1 then y.2.1 t else
      d'.W (min (t - y.2.2.1).toNNReal v) - d'.V j (min (t - y.2.2.1).toNNReal v)
    split_ifs
    · rfl
    · rw [(h _ (min_le_right _ _)).1, (h _ (min_le_right _ _)).2 j hj]; ring
  · show tw _ (CircleWord.turn _ δ) = CircleWord.turn _ δ
    have e1 : (wd S (d'.W v) fun i => d'.V i v) = tw (2 * π * m) (wd S (d.W v) fun i => d.V i v) := by
      rw [tw_wd]; exact wd_congr (h v le_rfl).1 fun i hi => (h v le_rfl).2 i hi
    rw [e1]
    unfold tw CircleWord.turn
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil]
    have e2 : (wd S (d.W v) fun i => d.V i v).w + 2 * π * m + fullTurn =
        (wd S (d.W v) fun i => d.V i v).w + fullTurn + 2 * π * m := by ring
    rw [e2]

/-! ### Two runs -/

/-- The slid field. -/
def sld (p : Seed) (m : ℤ) (f : ℂ → ℝ) (g : PlaneField) : PlaneField := shift (g + regular ⊤ f) (-(m * p.r))

structure Same (F : CircleWord → DiskField → Radial) (p : Seed) (g : PlaneField) (f : ℂ → ℝ) (Θ : St → DiskField)
    (V : Window) (m : ℤ) (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (c c' : HeldRay) (x : St × DiskField) : Prop where
  inv : Inv F p g S j θ c x
  inv' : Inv F p (sld p m f g) S j θ c' (tau p m Θ x)
  time : x.1.2.2.1 ≤ c.e.exitTime V
  old : ∀ r ≤ x.1.2.2.1, c'.marks r = tw (2 * π * m) (c.marks r)

/-- What is used of the function and of the window. -/
structure Apart (f : ℂ → ℝ) (V : Window) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f
  cpt : HasCompactSupport f
  zero : (0:ℂ) ∈ points V
  cV : IsCompact (closure (points V))
  dis : Disjoint (tsupport f) (closure (points V))

theorem Inv.gap (h : Inv F p g S j θ c x) (u : ℝ≥0) : c.e.X (x.1.2.2.1 + u) = (rd F x).W u - (rd F x).V j u := by
  conv_lhs => rw [← h.ext]
  exact cont_X_add u

variable (hA : Apart f V)
include hA

theorem Same.clear (h : Same F p g f Θ V m S j θ c c' x) {t : ℝ} (ht : t ≤ c.e.exitTime V) :
    Disjoint (tsupport f) (c.e.trace t) := by
  refine hA.dis.mono_right (subset_trans ?_ (trace_exit h.inv.held.gen (h.inv.leaves hA.zero hA.cV) hA.zero))
  exact insert_subset_insert (image_mono (Iic_subset_Iic.2 ht))

/-- The two paths agree until the exit. -/
theorem Same.follow (h : Same F p g f Θ V m S j θ c c' x) (hx : x ∉ loose F p S j (tsupport f) m Θ) {t : ℝ≥0}
    (ht : x.1.2.2.1 + t ≤ c.e.exitTime V) : ∀ s ≤ t,
      (rd F (tau p m Θ x)).W s = (rd F x).W s + 2 * π * m ∧
      ∀ i < S.length, (rd F (tau p m Θ x)).V i s = (rd F x).V i s + 2 * π * m := by
  refine (IGBlueprint.Lib.N40_2Rep.follow h.inv.held h.inv.ok.frm hA.cpt hx (h.clear hA h.time)).2 t ?_
  have e1 : glued j c.e x.1.2.2.1 (F x.1.2.2.2.2 x.2) = c.e := h.inv.ext
  rw [e1]; exact h.clear hA ht

/-- **The two held rays agree until the exit.** -/
theorem Same.agree (h : Same F p g f Θ V m S j θ c c' x) (hs : Stage p S j θ) (hx : x ∉ loose F p S j (tsupport f) m Θ) :
    Agr m (c.e.exitTime V) c c' := by
  set T := c.e.exitTime V
  set s := x.1.2.2.1 with hsd
  have hfo := h.follow hA hx (t := (T - s).toNNReal) (by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 h.time), ← hsd]; linarith)
  have split {r : ℝ} (hr : r ≤ T) (hrs : ¬ r ≤ s) : ∃ u : ℝ≥0, u ≤ (T - s).toNNReal ∧ r = s + u :=
    ⟨(r - s).toNNReal, Real.toNNReal_le_toNNReal (by linarith), by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (not_le.1 hrs).le)]; ring⟩
  have hU : EqOn c'.e.U (c.e.addIndex (-m)).U (Iic T) := fun r hr => by
    show c'.e.U r = c.e.U r + ((-m : ℤ) : ℝ) * fullTurn
    by_cases hrs : r ≤ s
    · have h1 := h.inv.held.U r
      have h2 : x.1.1 r - 2 * π * m = c'.e.U (min r s) := h.inv'.held.U r
      rw [min_eq_left hrs] at h1 h2
      rw [← h2, h1]; unfold fullTurn; push_cast; ring
    · obtain ⟨u, hu, rfl⟩ := split hr hrs
      have h2 : c'.e.U (s + u) = -(rd F (tau p m Θ x)).W u := h.inv'.driver u
      rw [h2, h.inv.driver u, (hfo u hu).1]; unfold fullTurn; push_cast; ring
  have hg' := h.inv'.held.gen
  refine ⟨⟨hU, fun r hr => ?_, fun r hr => ?_⟩, fun r hr => ?_⟩
  · show c'.e.X r = c.e.X r
    by_cases hrs : r ≤ s
    · have h1 := h.inv.held.X r
      have h2 : x.1.2.1 r = c'.e.X (min r s) := h.inv'.held.X r
      rw [min_eq_left hrs] at h1 h2
      rw [← h2, h1]
    · obtain ⟨u, hu, rfl⟩ := split hr hrs
      have h2 : c'.e.X (s + u) = (rd F (tau p m Θ x)).W u - (rd F (tau p m Θ x)).V j u := h.inv'.gap u
      rw [h2, h.inv.gap u, (hfo u hu).1, (hfo u hu).2 j hs.shp.lt]; ring
  · show c'.e.η r = c.e.η r
    rw [← N20_0.exteriorTipM_eq_generated hg']
    refine N20_0.exteriorTipM_of_prefix h.inv.held.gen (N20_0.continuous_of_generated hg').1 fun q hq => ?_
    rw [hU (mem_Iic.2 (hq.trans hr))]
    show cis (c.e.U q + ((-m : ℤ) : ℝ) * fullTurn) = _
    unfold cis fullTurn
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
    push_cast; ring
  · by_cases hrs : r ≤ s
    · exact h.old r hrs
    · obtain ⟨u, hu, rfl⟩ := split hr hrs
      have h2 : c'.marks (s + u) = (rd F (tau p m Θ x)).atCut (tau p m Θ x).1.2.2.2.2 u := h.inv'.marks u
      rw [h2, h.inv.marks u, atCut_eq_wd h.inv'.held.shp, atCut_eq_wd h.inv.held.shp, tw_wd]
      exact wd_congr (hfo u hu).1 fun i hi => (hfo u hu).2 i hi

end IGBlueprint.Lib.N40_2Rep
