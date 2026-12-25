import IGBlueprint.Lib.N11_1FinArg
import IGBlueprint.Lib.N27_5FinGap
import IGBlueprint.Lib.N27_1Q5
import IGBlueprint.Lib.N27_1_ExpTurn

/-!
# Lifts of arguments of differences, compared along segments

General lemmas for two curves `x`, `y` of the plane. A lift of `w ≠ 0` is a real `a` with `ArgOf a w`.
They compare continuous lifts of `x s - y t` along a segment of `s`, as the time `t` moves:

* `diff_const`, `corner`, `anchor`: two lifts of one function differ by a constant;
* `exists_lift_plane`, `exists_lift_Icc`, `exists_global_lift`: lifts exist;
* `param_tendsto`, `isClosed_image`: a simple curve which leaves every vertical strip;
* `chart_of_pairLift`: in the logarithmic plane a map with a pair lift is a chart;
* `count_const`, `chart_lift`, `chart_lift_cont`, `side_eq`: a chart which straightens a curve;
* `near_arg`, `far_lift`, `eventually_ne`, `lift_tendsto`: lifts move continuously with the point;
* `passing`: the limits of a lift as the time passes a meeting of the two curves;
* `const_of_local`: an integer which is locally constant on a dense set of an interval.

Nothing here refers to passages or to random objects.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.LiftSegments

open IGBlueprint.Lib.N27_3Fin (argOf_diff argOf_add_turn argOf_arg argOf_mul argOf_neg)

/-! ### Two lifts of one function -/

/-- Two continuous lifts of one function on a preconnected set differ by a constant. -/
theorem diff_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {a b : X → ℝ} {w : X → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (ea : ∀ x ∈ S, ArgOf (a x) (w x)) (eb : ∀ x ∈ S, ArgOf (b x) (w x)) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : a x - b x = a y - b y :=
  IGBlueprint.Lib.N11_1FinRail.int_const (u := fun x => a x - b x) hS (ha.sub hb)
    (fun z hz => argOf_diff (ea z hz) (eb z hz)) hx hy

/-- The difference of two lifts along an L-shaped path `(u, t0) → (u, v) → (s0, v)`. -/
theorem corner {F G : ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℂ} {Q : Set (ℝ × ℝ)} (hF : ContinuousOn F Q)
    (hG : ContinuousOn G Q) (eF : ∀ p ∈ Q, ArgOf (F p) (w p)) (eG : ∀ p ∈ Q, ArgOf (G p) (w p))
    {u s0 t0 v : ℝ} (h1 : ∀ t ∈ uIcc t0 v, (u, t) ∈ Q) (h2 : ∀ s ∈ uIcc u s0, (s, v) ∈ Q) :
    F (u, t0) - G (u, t0) = F (s0, v) - G (s0, v) := by
  have key : ∀ S : Set (ℝ × ℝ), IsPreconnected S → S ⊆ Q → ∀ p ∈ S, ∀ q ∈ S,
      F p - G p = F q - G q := fun S hS hSQ p hp q hq =>
    diff_const hS (hF.mono hSQ) (hG.mono hSQ) (fun z hz => eF z (hSQ hz))
      (fun z hz => eG z (hSQ hz)) hp hq
  have e1 := key ((fun t => (u, t)) '' uIcc t0 v)
    (isPreconnected_uIcc.image _ (by fun_prop)) (image_subset_iff.2 h1)
    (u, t0) ⟨t0, left_mem_uIcc, rfl⟩ (u, v) ⟨v, right_mem_uIcc, rfl⟩
  have e2 := key ((fun s => (s, v)) '' uIcc u s0)
    (isPreconnected_uIcc.image _ (by fun_prop)) (image_subset_iff.2 h2)
    (u, v) ⟨u, left_mem_uIcc, rfl⟩ (s0, v) ⟨s0, right_mem_uIcc, rfl⟩
  exact e1.trans e2

/-- **The anchor.** Two families of lifts on a preconnected set whose difference tends to `0` at
one point are eventually equal on the whole set. -/
theorem anchor {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {S : Set X} (hS : IsPreconnected S)
    {M N : ι → X → ℝ} {w : ι → X → ℂ}
    (h : ∀ᶠ i in l, ContinuousOn (M i) S ∧ ContinuousOn (N i) S ∧
      ∀ s ∈ S, ArgOf (M i s) (w i s) ∧ ArgOf (N i s) (w i s))
    {s0 : X} (hs0 : s0 ∈ S) (h0 : Tendsto (fun i => M i s0 - N i s0) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ s ∈ S, M i s = N i s := by
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  filter_upwards [h, h0.eventually (Metric.ball_mem_nhds 0 hT)] with i ⟨hM, hN, ha⟩ hi s hs
  have hz : M i s0 - N i s0 = 0 := by
    obtain ⟨j, hj⟩ := argOf_diff (ha s0 hs0).1 (ha s0 hs0).2
    rw [dist_zero_right, Real.norm_eq_abs, hj, abs_mul, abs_of_pos hT] at hi
    have h1 : |(j : ℝ)| < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hT.le
      linarith
    have h2 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hj, h2, Int.cast_zero, zero_mul]
  have := diff_const hS hM hN (fun z hz => (ha z hz).1) (fun z hz => (ha z hz).2) hs hs0
  linarith

/-! ### Lifts exist -/

/-- A continuous function on the plane without zeros has a continuous lift. -/
theorem exists_lift_plane {w : ℝ × ℝ → ℂ} (hw : Continuous w) (h0 : ∀ p, w p ≠ 0) :
    ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧ ∀ p, ArgOf (θ p) (w p) := by
  have : SimplyConnectedSpace (univ : Set (ℝ × ℝ)) := by
    have : ContractibleSpace (univ : Set (ℝ × ℝ)) := convex_univ.contractibleSpace univ_nonempty
    infer_instance
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set (ℝ × ℝ)))
    this isOpen_univ hw.continuousOn (by
      rintro ⟨p, -, h⟩
      exact h0 p h)
  refine ⟨fun p => (L p).im, Complex.continuous_im.comp (continuousOn_univ.1 hL), fun p => ?_⟩
  have h : Complex.exp (L p) = w p := he (mem_univ p)
  refine ⟨h0 p, ?_⟩
  rw [← h, Complex.norm_exp, Complex.ofReal_exp]
  unfold cis
  rw [← Complex.exp_add, Complex.re_add_im]

/-- A lift on an interval, with a given value at one point. -/
theorem exists_lift_Icc {w : ℝ → ℂ} {a b s0 θ0 : ℝ} (hw : ContinuousOn w (Icc a b))
    (h0 : ∀ s ∈ Icc a b, w s ≠ 0) (hs0 : s0 ∈ Icc a b) (hθ : ArgOf θ0 (w s0)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ s ∈ Icc a b, ArgOf (θ s) (w s)) ∧ θ s0 = θ0 := by
  have hab : a ≤ b := hs0.1.trans hs0.2
  have hc : Continuous fun p : ℝ × ℝ => (projIcc a b hab p.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hB : Continuous fun p : ℝ × ℝ => w (projIcc a b hab p.1) :=
    hw.comp_continuous hc fun p => (projIcc a b hab p.1).2
  obtain ⟨θ, θc, hθ'⟩ := exists_lift_plane hB fun p => h0 _ (projIcc a b hab p.1).2
  have h1 : ∀ s ∈ Icc a b, ArgOf (θ (s, 0)) (w s) := fun s hs => by
    have := hθ' (s, 0)
    rwa [projIcc_of_mem hab hs] at this
  obtain ⟨n, hn⟩ := argOf_diff hθ (h1 s0 hs0)
  refine ⟨fun s => θ (s, 0) + n * fullTurn,
    (θc.comp (continuous_id.prodMk continuous_const)).add continuous_const,
    fun s hs => argOf_add_turn (h1 s hs) n, ?_⟩
  show θ (s0, 0) + n * fullTurn = θ0
  linarith

/-- One continuous lift of `x s' - x s` for all `0 ≤ s < s'`, when `x` is simple. -/
theorem exists_global_lift {x : ℝ → ℂ} (hx : Continuous x) (hinj : InjOn x (Ici 0)) :
    ∃ A : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) {p | 0 ≤ p.1 ∧ p.1 < p.2} ∧
      ∀ s s', 0 ≤ s → s < s' → ArgOf (A s s') (x s' - x s) := by
  have hw : Continuous fun p : ℝ × ℝ => x (max p.1 0 + Real.exp p.2) - x (max p.1 0) := by
    fun_prop
  have h0 : ∀ p : ℝ × ℝ, x (max p.1 0 + Real.exp p.2) - x (max p.1 0) ≠ 0 := fun p h => by
    have h1 : (0 : ℝ) ≤ max p.1 0 := le_max_right _ _
    have h2 := Real.exp_pos p.2
    have := hinj (show max p.1 0 + Real.exp p.2 ∈ Ici 0 from add_nonneg h1 h2.le) h1
      (sub_eq_zero.1 h)
    linarith
  obtain ⟨θ, θc, hθ⟩ := exists_lift_plane hw h0
  refine ⟨fun s s' => θ (s, Real.log (s' - s)), ?_, fun s s' hs hss => ?_⟩
  · refine θc.comp_continuousOn (continuousOn_fst.prodMk ?_)
    exact (continuousOn_snd.sub continuousOn_fst).log fun p hp => (sub_pos.2 hp.2).ne'
  · have := hθ (s, Real.log (s' - s))
    simpa only [max_eq_left hs, Real.exp_log (sub_pos.2 hss), add_sub_cancel] using this

/-! ### A simple curve which leaves every vertical strip -/

/-- The parameter of a point of such a curve depends continuously on the point. -/
theorem param_tendsto {ι : Type*} {l : Filter ι} {x : ℝ → ℂ} (hx : Continuous x)
    (hinj : InjOn x (Ici 0)) (hesc : Tendsto (fun r => |(x r).re|) atTop atTop) {r : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 ≤ r i) {s : ℝ} (hs : 0 ≤ s)
    (h : Tendsto (fun i => x (r i)) l (𝓝 (x s))) : Tendsto r l (𝓝 s) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hesc.eventually_gt_atTop (|(x s).re| + 1))
  have h1 : ∀ᶠ i in l, |(x (r i)).re| < |(x s).re| + 1 :=
    ((Complex.continuous_re.abs.tendsto (x s)).comp h).eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ i in l, r i ∈ Icc 0 R := by
    filter_upwards [hr, h1] with i hi hi1
    exact ⟨hi, le_of_not_gt fun hc => lt_asymm (hR _ hc.le) hi1⟩
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt h2 fun c hc hcl => ?_
  refine hinj hc.1 hs ?_
  have h3 : MapClusterPt (x c) l (fun i => x (r i)) := hcl.continuousAt_comp hx.continuousAt
  exact eq_of_nhds_neBot (ClusterPt.mono h3 h)

theorem isClosed_image {x : ℝ → ℂ} (hx : Continuous x)
    (hesc : Tendsto (fun r => |(x r).re|) atTop atTop) : IsClosed (x '' Ici 0) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hesc.eventually_gt_atTop (|z.re| + 1))
  have hK : IsClosed (x '' Icc 0 R) := (isCompact_Icc.image hx).isClosed
  have : z ∈ closure (x '' Icc 0 R) := by
    have hO : IsOpen {v : ℂ | |v.re| < |z.re| + 1} :=
      isOpen_lt Complex.continuous_re.abs continuous_const
    refine _root_.mem_closure_iff.2 fun U hU hzU => ?_
    obtain ⟨v, ⟨hvU, hvO⟩, r, hr, rfl⟩ :=
      _root_.mem_closure_iff.1 hz _ (hU.inter hO) ⟨hzU, show |z.re| < |z.re| + 1 from lt_add_one _⟩
    exact ⟨_, hvU, r, ⟨hr, le_of_not_gt fun h => lt_asymm (hR r h.le) hvO⟩, rfl⟩
  exact image_mono Icc_subset_Ici_self (hK.closure_subset this)

/-! ### Lifts move continuously with the point -/

/-- A lift of `v` moved to a lift of `u`, when `u` is nearer to `v` than `0` is. -/
theorem near_arg {u v : ℂ} {th : ℝ} (hth : ArgOf th v) (h : ‖u - v‖ < ‖v‖) :
    ArgOf (th + (u / v).arg) u ∧ u / v ∈ Complex.slitPlane := by
  have hv : v ≠ 0 := hth.1
  have hsl : u / v ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖(u - v) / v‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.2 hv)).2 h
    have h2 : u / v = 1 + (u - v) / v := by field_simp; ring
    have h3 := (abs_le.1 (Complex.abs_re_le_norm ((u - v) / v))).1
    rw [h2, Complex.add_re, Complex.one_re]
    linarith
  refine ⟨?_, hsl⟩
  have := argOf_mul hth (argOf_arg (Complex.slitPlane_ne_zero hsl))
  rwa [mul_div_cancel₀ _ hv] at this

/-- The lift of `X - z` for all `z` in a disk which does not reach `X`. -/
theorem far_lift {X : ℂ} {R th : ℝ} (hX : R < ‖X‖) (hth : ArgOf th X) :
    ContinuousOn (fun z => th + ((X - z) / X).arg) {z : ℂ | ‖z‖ ≤ R} ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ArgOf (th + ((X - z) / X).arg) (X - z) := by
  have key : ∀ z : ℂ, ‖z‖ ≤ R → ‖X - z - X‖ < ‖X‖ := fun z hz => by
    rw [sub_sub_cancel_left, norm_neg]
    exact hz.trans_lt hX
  refine ⟨fun z hz => ?_, fun z hz => (near_arg hth (key z hz)).1⟩
  have h := (Complex.continuousAt_arg (near_arg hth (key z hz)).2)
  exact (continuousAt_const.add
    (ContinuousAt.comp (g := Complex.arg) (f := fun z => (X - z) / X) h
      (by fun_prop))).continuousWithinAt

/-- The lifts of `x s - y i`, obtained by moving a lift of `x s - c`, on a compact set of
parameters which the curve does not send to `c`. -/
theorem perturbed {ι : Type*} {l : Filter ι} {S : Set ℝ} (hS : IsCompact S) {x : ℝ → ℂ}
    {L : ℝ → ℝ} {c : ℂ} {y : ι → ℂ} (hx : ContinuousOn x S) (hL : ContinuousOn L S)
    (hLa : ∀ s ∈ S, ArgOf (L s) (x s - c)) (hy : Tendsto y l (𝓝 c)) :
    (∀ᶠ i in l, ContinuousOn (fun s => L s + ((x s - y i) / (x s - c)).arg) S ∧
      ∀ s ∈ S, ArgOf (L s + ((x s - y i) / (x s - c)).arg) (x s - y i)) ∧
      ∀ s ∈ S, Tendsto (fun i => L s + ((x s - y i) / (x s - c)).arg) l (𝓝 (L s)) := by
  have hne : ∀ s ∈ S, x s - c ≠ 0 := fun s hs => (hLa s hs).1
  constructor
  · obtain ⟨δ, hδ, hle⟩ := hS.exists_forall_le' (f := fun s => ‖x s - c‖)
      (hx.sub continuousOn_const).norm (a := 0) fun s hs => norm_pos_iff.2 (hne s hs)
    filter_upwards [hy.eventually (Metric.ball_mem_nhds c hδ)] with i hi
    have key : ∀ s ∈ S, ‖x s - y i - (x s - c)‖ < ‖x s - c‖ := fun s hs => by
      rw [sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
      exact lt_of_lt_of_le (Metric.mem_ball.1 hi) (hle s hs)
    refine ⟨fun s hs => ?_, fun s hs => (near_arg (hLa s hs) (key s hs)).1⟩
    exact (hL s hs).add ((Complex.continuousAt_arg (near_arg (hLa s hs) (key s hs)).2)
      |>.comp_continuousWithinAt (f := fun s => (x s - y i) / (x s - c))
        (((hx s hs).sub continuousWithinAt_const).div
          ((hx s hs).sub continuousWithinAt_const) (hne s hs)))
  · intro s hs
    have h1 : Tendsto (fun i => (x s - y i) / (x s - c)) l (𝓝 1) := by
      have := (tendsto_const_nhds (x := x s) |>.sub hy).div_const (x s - c)
      rwa [div_self (hne s hs)] at this
    have h2 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.arg_one] at h2
    simpa using (tendsto_const_nhds (x := L s)).add h2

/-- A compact arc which misses `c` misses all points near `c`. -/
theorem eventually_ne {ι : Type*} {l : Filter ι} {S : Set ℝ} (hS : IsCompact S) {x : ℝ → ℂ}
    {c : ℂ} {y : ι → ℂ} (hx : ContinuousOn x S) (h : ∀ s ∈ S, x s ≠ c) (hy : Tendsto y l (𝓝 c)) :
    ∀ᶠ i in l, ∀ s ∈ S, x s ≠ y i := by
  obtain ⟨δ, hδ, hle⟩ := hS.exists_forall_le' (f := fun s => ‖x s - c‖)
    (hx.sub continuousOn_const).norm (a := 0) fun s hs => norm_pos_iff.2 (sub_ne_zero.2 (h s hs))
  filter_upwards [hy.eventually (Metric.ball_mem_nhds c hδ)] with i hi s hs hc
  have := hle s hs
  rw [hc, ← dist_eq_norm] at this
  exact absurd (Metric.mem_ball.1 hi) (not_lt.2 this)

/-- **Lifts move continuously with the time**: if they agree in the limit at one end `T`, they
converge everywhere on the segment. -/
theorem lift_tendsto {l : Filter ℝ} {x y : ℝ → ℂ} {M : ℝ → ℝ → ℝ} {a T ts : ℝ} (haT : a ≤ T)
    (hx : ContinuousOn x (Icc a T)) (hy : Tendsto y l (𝓝 (y ts)))
    (hts : ContinuousOn (M ts) (Icc a T)) (hMts : ∀ s ∈ Icc a T, ArgOf (M ts s) (x s - y ts))
    (hM : ∀ᶠ t in l, ContinuousOn (M t) (Icc a T) ∧ ∀ s ∈ Icc a T, ArgOf (M t s) (x s - y t))
    (hT : Tendsto (fun t => M t T) l (𝓝 (M ts T))) :
    ∀ s ∈ Icc a T, Tendsto (fun t => M t s) l (𝓝 (M ts s)) := by
  obtain ⟨hN, hlim⟩ := perturbed isCompact_Icc hx hts hMts hy
  have hTm : T ∈ Icc a T := right_mem_Icc.2 haT
  have heq := anchor (l := l) (S := Icc a T) isPreconnected_Icc (M := M)
    (N := fun t s => M ts s + ((x s - y t) / (x s - y ts)).arg) (w := fun t s => x s - y t)
    (by
      filter_upwards [hM, hN] with t h1 h2
      exact ⟨h1.1, h2.1, fun s hs => ⟨h1.2 s hs, h2.2 s hs⟩⟩) hTm
    (by simpa using hT.sub (hlim T hTm))
  intro s hs
  refine (hlim s hs).congr' ?_
  filter_upwards [heq] with t ht
  exact (ht s hs).symm

/-! ### A chart which straightens a curve -/

/-- `phi` turns the direction from `z` to `w` by `Lam z w`, for close distinct points. -/
structure Chart (phi : ℂ → ℂ) (Lam : ℂ → ℂ → ℝ) : Prop where
  arg : ∀ z w a, ‖w - z‖ < 1 → ArgOf a (w - z) → ArgOf (a + Lam z w) (phi w - phi z)
  cont : ContinuousOn (fun p : ℂ × ℂ => Lam p.1 p.2) {p | p.1 ≠ p.2 ∧ ‖p.2 - p.1‖ < 1}
  symm : ∀ z w, z ≠ w → ‖w - z‖ < 1 → Lam z w = Lam w z

/-- A map with a lift of its divided differences, read in the logarithmic plane, is a chart. -/
theorem chart_of_pairLift {F : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift univ F L) :
    Chart (fun z => F (Complex.exp z))
      (fun z w => L (Complex.exp z) (Complex.exp w) + expTurn z w) := by
  have him : ∀ z w : ℂ, ‖w - z‖ < 1 → |(w - z).im| < π := fun z w hzw =>
    (Complex.abs_im_le_norm _).trans_lt (hzw.trans (by linarith [Real.pi_gt_three]))
  have hexp : ∀ z w : ℂ, z ≠ w → ‖w - z‖ < 1 → Complex.exp z ≠ Complex.exp w := by
    intro z w hne hzw he
    have h1 := (IGBlueprint.Lib.N27_1Q5.argOf_expTurn (him z w hzw)).1
    refine h1 ?_
    unfold IGBlueprint.Lib.N4_2.dd
    rw [ite_eq_right hne, he, sub_self, zero_div]
  refine ⟨fun z w a hzw ha => ?_, ?_, fun z w hne hzw => ?_⟩
  · have hne : z ≠ w := fun e => ha.1 (by rw [e, sub_self])
    have h1 := IGBlueprint.Lib.N27_1Q5.argOf_expTurn (him z w hzw)
    have he := hexp z w hne hzw
    have h2 := (h.2 _ (mem_univ _) _ (mem_univ _) he).1
    have h3 := argOf_mul (argOf_mul ha h1) h2
    have h4 : a + (L (Complex.exp z) (Complex.exp w) + expTurn z w) =
        a + expTurn z w + L (Complex.exp z) (Complex.exp w) := by ring
    rw [h4]
    convert h3 using 1
    unfold IGBlueprint.Lib.N4_2.dd
    rw [ite_eq_right hne]
    have h5 : w - z ≠ 0 := ha.1
    have h6 : z - w ≠ 0 := sub_ne_zero.2 hne
    have h7 : Complex.exp w - Complex.exp z ≠ 0 := sub_ne_zero.2 he.symm
    field_simp
    ring
  · refine ContinuousOn.add ?_ ?_
    · refine h.1.comp (f := fun p : ℂ × ℂ => (Complex.exp p.1, Complex.exp p.2)) (by fun_prop)
        fun p hp => ?_
      exact ⟨mem_univ _, mem_univ _, hexp _ _ hp.1 hp.2⟩
    · exact IGBlueprint.Lib.N27_1Q5.expTurn_cont continuousOn_fst continuousOn_snd
        fun p hp => him _ _ hp.2
  · have he := hexp z w hne hzw
    rw [(h.2 _ (mem_univ _) _ (mem_univ _) he).2,
      IGBlueprint.Lib.N27_1.Q025.expTurn_comm (him z w hzw)]

/-- **The count of a chart**: along an arc which the chart sends to the real line, increasing, the
lift of the secant plus the turning of the chart is one multiple of the full turn. -/
theorem count_const {phi : ℂ → ℂ} {Lam : ℂ → ℂ → ℝ} (hc : Chart phi Lam) {x : ℝ → ℂ}
    {A : ℝ → ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (hx : ContinuousOn x J)
    (hA : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) {p | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2})
    (hAa : ∀ s ∈ J, ∀ s' ∈ J, s < s' → ArgOf (A s s') (x s' - x s))
    (hnear : ∀ s ∈ J, ∀ s' ∈ J, ‖x s' - x s‖ < 1) (hreal : ∀ s ∈ J, (phi (x s)).im = 0)
    (hmono : StrictMonoOn (fun s => (phi (x s)).re) J) :
    ∃ m : ℤ, ∀ s ∈ J, ∀ s' ∈ J, s < s' → A s s' + Lam (x s) (x s') = m * fullTurn := by
  set T : Set (ℝ × ℝ) := {p | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} with hTdef
  have hT : Convex ℝ T := by
    have h1 : T = (J ×ˢ J) ∩ {p : ℝ × ℝ | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) p < 0} := by
      ext p
      simp [hTdef, sub_neg, and_assoc]
    rw [h1]
    exact (hJ.prod hJ).inter (convex_halfSpace_lt (LinearMap.isLinear _) 0)
  have hne : ∀ p ∈ T, x p.1 ≠ x p.2 := fun p hp h =>
    (hAa _ hp.1 _ hp.2.1 hp.2.2).1 (by rw [h, sub_self])
  have hval : ∀ p ∈ T, ∃ n : ℤ, A p.1 p.2 + Lam (x p.1) (x p.2) = n * (2 * π) := fun p hp => by
    have h1 := hc.arg _ _ _ (hnear _ hp.1 _ hp.2.1) (hAa _ hp.1 _ hp.2.1 hp.2.2)
    have h2 : phi (x p.2) - phi (x p.1) =
        (((phi (x p.2)).re - (phi (x p.1)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hreal _ hp.1, hreal _ hp.2.1]
    have h3 : 0 < (phi (x p.2)).re - (phi (x p.1)).re := sub_pos.2 (hmono hp.1 hp.2.1 hp.2.2)
    have h4 := argOf_arg (show (phi (x p.2) - phi (x p.1)) ≠ 0 from h1.1)
    have h5 : (phi (x p.2) - phi (x p.1)).arg = 0 := by
      rw [h2]; exact Complex.arg_ofReal_of_nonneg h3.le
    rw [h5] at h4
    obtain ⟨n, hn⟩ := argOf_diff h1 h4
    refine ⟨n, ?_⟩
    rw [sub_zero] at hn
    exact hn
  have hcont : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2 + Lam (x p.1) (x p.2)) T := by
    refine hA.add (hc.cont.comp (f := fun p : ℝ × ℝ => (x p.1, x p.2)) ?_ ?_)
    · exact (hx.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hx.comp continuousOn_snd fun p hp => hp.2.1)
    · exact fun p hp => ⟨hne p hp, hnear _ hp.1 _ hp.2.1⟩
  rcases T.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
  · refine ⟨0, fun s hs s' hs' hss => ?_⟩
    have : (s, s') ∈ T := ⟨hs, hs', hss⟩
    rw [h0] at this
    exact absurd this (notMem_empty _)
  obtain ⟨m, hm⟩ := hval q hq
  refine ⟨m, fun s hs s' hs' hss => ?_⟩
  have := IGBlueprint.Lib.N11_1FinRail.int_const hT.isPreconnected hcont hval
    (show (s, s') ∈ T from ⟨hs, hs', hss⟩) hq
  rw [this]
  exact hm

/-- The lift of `x s - y t` read in a chart at a meeting of the two curves. -/
def chartK (phi : ℂ → ℂ) (Lam : ℂ → ℂ → ℝ) (x y : ℝ → ℂ) (e : Side) (m : ℤ) (s t : ℝ) : ℝ :=
  Flattening.halfArg e (phi (x s) - phi (y t)) - Lam (y t) (x s) + m * fullTurn

theorem chart_lift {phi : ℂ → ℂ} {Lam : ℂ → ℂ → ℝ} (hc : Chart phi Lam) {x y : ℝ → ℂ} (e : Side)
    (m : ℤ) {s t : ℝ} (hne : x s ≠ y t) (hnear : ‖x s - y t‖ < 1) :
    ArgOf (chartK phi Lam x y e m s t) (x s - y t) := by
  have h0 := argOf_arg (sub_ne_zero.2 hne)
  have h1 := hc.arg (y t) (x s) _ hnear h0
  have h2 := IGBlueprint.Lib.N27_5Fin.argOf_halfArg e h1.1
  obtain ⟨j, hj⟩ := argOf_diff h2 h1
  have h3 : chartK phi Lam x y e m s t = (x s - y t).arg + ((j + m : ℤ) : ℝ) * fullTurn := by
    unfold chartK
    push_cast
    linarith
  rw [h3]
  exact argOf_add_turn h0 _

theorem chart_lift_cont {phi : ℂ → ℂ} {Lam : ℂ → ℂ → ℝ} (hc : Chart phi Lam) (hphi : Continuous phi)
    {x y : ℝ → ℂ} (hx : Continuous x) (hy : Continuous y) (e : Side) (m : ℤ) :
    ContinuousOn (fun p : ℝ × ℝ => chartK phi Lam x y e m p.1 p.2)
      {p | x p.1 ≠ y p.2 ∧ ‖x p.1 - y p.2‖ < 1 ∧ (phi (x p.1)).im = 0 ∧
        0 ≤ -(e.sign * (phi (y p.2)).im)} := by
  unfold chartK
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_const
  · refine (IGBlueprint.Lib.N27_5Fin.halfArg_contOn e).comp
      (f := fun p : ℝ × ℝ => phi (x p.1) - phi (y p.2)) (by fun_prop) fun p hp => ⟨?_, ?_⟩
    · show 0 ≤ e.sign * (phi (x p.1) - phi (y p.2)).im
      rw [Complex.sub_im, hp.2.2.1, zero_sub, mul_neg]
      exact hp.2.2.2
    · exact (hc.arg _ _ _ hp.2.1 (argOf_arg (sub_ne_zero.2 hp.1))).1
  · refine hc.cont.comp (f := fun p : ℝ × ℝ => (y p.2, x p.1)) (by fun_prop) fun p hp => ?_
    exact ⟨hp.1.symm, hp.2.1⟩

theorem halfArg_of_pos (e : Side) {r : ℝ} (hr : 0 < r) : Flattening.halfArg e (r : ℂ) = 0 := by
  cases e <;> simp [Flattening.halfArg, Side.select, Complex.arg_ofReal_of_nonneg hr.le]

theorem halfArg_of_neg (e : Side) {r : ℝ} (hr : r < 0) :
    Flattening.halfArg e (r : ℂ) = e.sign * π := by
  cases e <;> simp [Flattening.halfArg, Side.select, Side.sign, Complex.arg_ofReal_of_neg hr]

/-- **The side does not depend on the chart.** Lifts `K`, `K'` of one function on a segment which
agree in the limit at the right end and differ by `(e.sign - e'.sign) π` at the left end. -/
theorem side_eq {ι : Type*} {l : Filter ι} [l.NeBot] {e e' : Side} {a b : ℝ} (hab : a ≤ b)
    {K K' : ι → ℝ → ℝ} {w : ι → ℝ → ℂ}
    (h : ∀ᶠ i in l, ContinuousOn (K i) (Icc a b) ∧ ContinuousOn (K' i) (Icc a b) ∧
      ∀ s ∈ Icc a b, ArgOf (K i s) (w i s) ∧ ArgOf (K' i s) (w i s))
    (hr : Tendsto (fun i => K i b - K' i b) l (𝓝 0))
    (hl : Tendsto (fun i => K i a - K' i a) l (𝓝 ((e.sign - e'.sign) * π))) : e = e' := by
  have h1 : Tendsto (fun i => K i a - K' i a) l (𝓝 0) := by
    refine hr.congr' ?_
    filter_upwards [h] with i ⟨hK, hK', ha⟩
    exact diff_const isPreconnected_Icc hK hK' (fun z hz => (ha z hz).1) (fun z hz => (ha z hz).2)
      (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  have h2 := (mul_eq_zero.1 (tendsto_nhds_unique hl h1)).resolve_right Real.pi_ne_zero
  revert h2
  cases e <;> cases e' <;> norm_num [Side.sign]

/-! ### Passing a meeting -/

/-- **Passing a meeting.** `y ts = x sg`. `M t` is a lift of `s ↦ x s - y t` on `[a, T]`, tied at
`T` to the global lift `A` of the secants of `x`; `K t` is a lift near `sg` which has at `ts` the
value `A sg s` to the right of `sg` and `A s sg + ε π` to the left of it. Then `M` has limits on
both sides of `sg`, and at `sg` it is `K` up to the same full turns. -/
theorem passing {x y : ℝ → ℂ} {A K M : ℝ → ℝ → ℝ} {l : Filter ℝ} {a sg T ts ε ρ : ℝ} {j : ℤ}
    (hx : Continuous x) (hy : Continuous y) (hl : l ≤ 𝓝 ts) (hsg : a ≤ sg) (hT : sg < T)
    (hρ : 0 < ρ) (hρT : sg + ρ ≤ T) (hε : ε = 1 ∨ ε = -1)
    (hmeet : y ts = x sg)
    (hA : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) {p | a ≤ p.1 ∧ p.1 < p.2})
    (hAa : ∀ s s', a ≤ s → s < s' → ArgOf (A s s') (x s' - x s))
    (hM : ∀ᶠ t in l, ContinuousOn (M t) (Icc a T) ∧ ∀ s ∈ Icc a T, ArgOf (M t s) (x s - y t))
    (hend : Tendsto (fun t => M t T) l (𝓝 (A sg T + j * fullTurn)))
    (hK : ∀ᶠ t in l, ContinuousOn (K t) (Icc (max a (sg - ρ)) (sg + ρ)) ∧
      ∀ s ∈ Icc (max a (sg - ρ)) (sg + ρ), ArgOf (K t s) (x s - y t))
    (hKr : ∀ s, sg < s → s ≤ sg + ρ → Tendsto (fun t => K t s) l (𝓝 (A sg s)))
    (hKl : ∀ s, a ≤ s → sg - ρ ≤ s → s < sg → Tendsto (fun t => K t s) l (𝓝 (A s sg + ε * π))) :
    (∀ s, sg < s → s ≤ T → Tendsto (fun t => M t s) l (𝓝 (A sg s + j * fullTurn))) ∧
      (∀ s, a ≤ s → s < sg →
        Tendsto (fun t => M t s) l (𝓝 (A s sg + ε * π + j * fullTurn))) ∧
      ∀ᶠ t in l, M t sg = K t sg + j * fullTurn := by
  have hyl : Tendsto y l (𝓝 (x sg)) := hmeet ▸ (hy.tendsto ts).mono_left hl
  -- to the right of the meeting
  have right : ∀ s, sg < s → s ≤ T → Tendsto (fun t => M t s) l (𝓝 (A sg s + j * fullTurn)) := by
    intro s hs hsT
    have hsub : Icc s T ⊆ Icc a T := Icc_subset_Icc_left (hsg.trans hs.le)
    have hLc : ContinuousOn (fun r => A sg r + j * fullTurn) (Icc s T) := by
      refine (hA.comp (f := fun r => (sg, r)) (by fun_prop) fun r hr => ?_).add continuousOn_const
      exact ⟨hsg, hs.trans_le hr.1⟩
    have hLa : ∀ r ∈ Icc s T, ArgOf (A sg r + j * fullTurn) (x r - x sg) := fun r hr =>
      argOf_add_turn (hAa sg r hsg (hs.trans_le hr.1)) j
    obtain ⟨hN, hlim⟩ := perturbed isCompact_Icc hx.continuousOn hLc hLa hyl
    have hTm : T ∈ Icc s T := right_mem_Icc.2 hsT
    have heq := anchor (l := l) isPreconnected_Icc (M := M)
      (N := fun t r => A sg r + j * fullTurn + ((x r - y t) / (x r - x sg)).arg)
      (w := fun t r => x r - y t) (by
        filter_upwards [hM, hN] with t h1 h2
        exact ⟨h1.1.mono hsub, h2.1, fun r hr => ⟨h1.2 r (hsub hr), h2.2 r hr⟩⟩) hTm
      (by simpa using hend.sub (hlim T hTm))
    have hsm : s ∈ Icc s T := left_mem_Icc.2 hsT
    refine (hlim s hsm).congr' ?_
    filter_upwards [heq] with t ht
    exact (ht s hsm).symm
  -- across the meeting
  set J := Icc (max a (sg - ρ)) (sg + ρ) with hJ
  have hJs : J ⊆ Icc a T := Icc_subset_Icc (le_max_left _ _) hρT
  have hrJ : sg + ρ ∈ J := right_mem_Icc.2 (max_le (by linarith) (by linarith))
  have hsgJ : sg ∈ J := ⟨max_le hsg (by linarith), by linarith⟩
  have mid : ∀ᶠ t in l, ∀ s ∈ J, M t s = K t s + j * fullTurn := by
    refine anchor (l := l) isPreconnected_Icc (M := M) (N := fun t r => K t r + j * fullTurn)
      (w := fun t r => x r - y t) ?_ hrJ ?_
    · filter_upwards [hM, hK] with t h1 h2
      exact ⟨h1.1.mono hJs, h2.1.add continuousOn_const,
        fun r hr => ⟨h1.2 r (hJs hr), argOf_add_turn (h2.2 r hr) j⟩⟩
    · have := (right (sg + ρ) (by linarith) hρT).sub
        ((hKr (sg + ρ) (by linarith) le_rfl).add_const (j * fullTurn))
      simpa using this
  have midlim : ∀ s, a ≤ s → sg - ρ ≤ s → s < sg →
      Tendsto (fun t => M t s) l (𝓝 (A s sg + ε * π + j * fullTurn)) := by
    intro s has hρs hs
    have hsJ : s ∈ J := ⟨max_le has hρs, by linarith⟩
    refine ((hKl s has hρs hs).add_const (j * fullTurn)).congr' ?_
    filter_upwards [mid] with t ht
    exact (ht s hsJ).symm
  refine ⟨right, fun s has hs => ?_, mid.mono fun t ht => ht sg hsgJ⟩
  rcases le_or_gt (sg - ρ) s with hρs | hρs
  · exact midlim s has hρs hs
  -- far to the left of the meeting
  set u := sg - ρ with hu
  have husg : u < sg := by linarith
  have hsub : Icc s u ⊆ Icc a T := Icc_subset_Icc has (husg.le.trans hT.le)
  have hLc : ContinuousOn (fun r => A r sg + ε * π + j * fullTurn) (Icc s u) := by
    refine ((hA.comp (f := fun r => (r, sg)) (by fun_prop) fun r hr => ?_).add
      continuousOn_const).add continuousOn_const
    exact ⟨has.trans hr.1, hr.2.trans_lt husg⟩
  have hLa : ∀ r ∈ Icc s u, ArgOf (A r sg + ε * π + j * fullTurn) (x r - x sg) := fun r hr => by
    refine argOf_add_turn ?_ j
    have h := argOf_neg (hAa r sg (has.trans hr.1) (hr.2.trans_lt husg))
    rw [neg_sub] at h
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · have h' := argOf_add_turn h (-1)
      have e : A r sg + π + ((-1 : ℤ) : ℝ) * fullTurn = A r sg + -1 * π := by
        unfold fullTurn
        push_cast
        ring
      rwa [e] at h'
  obtain ⟨hN, hlim⟩ := perturbed isCompact_Icc hx.continuousOn hLc hLa hyl
  have hum : u ∈ Icc s u := right_mem_Icc.2 hρs.le
  have heq := anchor (l := l) isPreconnected_Icc (M := M)
    (N := fun t r => A r sg + ε * π + j * fullTurn + ((x r - y t) / (x r - x sg)).arg)
    (w := fun t r => x r - y t) (by
      filter_upwards [hM, hN] with t h1 h2
      exact ⟨h1.1.mono hsub, h2.1, fun r hr => ⟨h1.2 r (hsub hr), h2.2 r hr⟩⟩) hum
    (by simpa using (midlim u (has.trans hρs.le) le_rfl husg).sub (hlim u hum))
  have hsm : s ∈ Icc s u := left_mem_Icc.2 hρs.le
  refine (hlim s hsm).congr' ?_
  filter_upwards [heq] with t ht
  exact (ht s hsm).symm

/-! ### An integer which is locally constant -/

/-- An integer on a dense set of an interval which is constant near every point of the interval is
constant. -/
theorem const_of_local {f : ℝ → ℤ} {G : Set ℝ} {t0 t1 : ℝ} (hd : Ioo t0 t1 ⊆ closure G)
    (h : ∀ ts ∈ Ioo t0 t1, ∃ n : ℤ, ∀ᶠ t in 𝓝[G] ts, f t = n) :
    ∀ s ∈ G ∩ Ioo t0 t1, ∀ t ∈ G ∩ Ioo t0 t1, f s = f t := by
  choose! g hg using h
  have hfg : ∀ t ∈ G ∩ Ioo t0 t1, f t = g t := fun t ht =>
    (hg t ht.2).self_of_nhdsWithin ht.1
  have hloc : ContinuousOn g (Ioo t0 t1) := by
    intro ts hts
    have h1 : ∀ᶠ t' in 𝓝[Ioo t0 t1] ts, g t' = g ts := by
      obtain ⟨U, hU, hsU, hUf⟩ := mem_nhdsWithin.1 (hg ts hts)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hsU), self_mem_nhdsWithin]
        with t' ht'U ht'
      have : (𝓝[G] t').NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd ht')
      have h2 : ∀ᶠ t in 𝓝[G] t', f t = g ts := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht'U), self_mem_nhdsWithin]
          with t htU htG
        exact hUf ⟨htU, htG⟩
      obtain ⟨t, a, b⟩ := ((hg t' ht').and h2).exists
      exact a.symm.trans b
    exact (continuousWithinAt_const (b := g ts)).congr_of_eventuallyEq h1 rfl
  intro s hs t ht
  rw [hfg s hs, hfg t ht]
  exact isPreconnected_Ioo.constant hloc hs.2 ht.2

end IGBlueprint.LiftSegments
