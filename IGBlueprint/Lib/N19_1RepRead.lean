import IGBlueprint.Lib.N19_1RepDefs
import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N10_1Word
import IGBlueprint.Lib.N17_2Comp

/-!
# Node 19.1, repaired: words read in a chart

`Rd K d ρ D f v`: the filling word `v` reads `d` where the chart `f` is in the half-plane and `ρ y` at the points `y`
of the dense set `D`, up to finitely many places. `Rd.law_eq`: the law is determined by the readings. `Rd.inherits`:
after some passive marks the word has the property asked for in 19.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib

variable {K d : ℝ} {ρ : ℝ → ℝ} {D : Set ℝ} {f : SphereMap} {v v' w : Word} {U : Region} {p q : Sph}

/-- The cumulative of a word at a real point. -/
def wt (w : Word) (y : ℝ) : ℝ := w.cum (if y < 0 then .left else .right) |y|

theorem ray_left {y : ℝ} : y ∈ Side.left.ray ↔ y < 0 := by
  show 0 < -1 * y ↔ _
  constructor <;> intro h <;> linarith

theorem ray_right {y : ℝ} : y ∈ Side.right.ray ↔ 0 < y := by
  show 0 < 1 * y ↔ _
  rw [one_mul]

theorem wt_ray (w : Word) {s : Side} {y : ℝ} (hy : y ∈ s.ray) : wt w y = w.cum s |y| := by
  unfold wt
  cases s
  · rw [ite_eq_left (ray_left.1 hy)]
  · rw [ite_eq_right (not_lt.2 (ray_right.1 hy).le)]

/-- The readings of the word `v` in the chart `f`. -/
structure Rd (K d : ℝ) (ρ : ℝ → ℝ) (D : Set ℝ) (f : SphereMap) (v : Word) : Prop where
  fill : v.filling K
  read : ∃ J : Set ℝ, J.Finite ∧ ∀ s : Side, ∀ r ∈ s.ray, r ∉ J →
    (f (realPt r) ∈ half → v.cum s |r| = d) ∧ ∀ y ∈ D, f (realPt r) = realPt y → v.cum s |r| = ρ y

theorem inducing_real : IsInducing realPt :=
  OnePoint.isOpenEmbedding_coe.isInducing.comp Complex.isometry_ofReal.isEmbedding.isInducing

theorem cont_real : Continuous realPt := inducing_real.continuous

theorem chart_mem (hf : StripChart f U p q) (hU : U ⊆ half) (r : ℝ) : f (realPt r) ∈ closure half := by
  have h1 := hf.1.1.2.image_closure (mem_image_of_mem f (N9_8.realPt_mem_closure_half r))
  rw [hf.1.1.1.2.2.1.image_eq] at h1
  exact closure_mono hU h1

/-- **Every interval has a place whose image is known.** -/
theorem hit (hf : StripChart f U p q) (hU : U ⊆ half) (hD : Dense D) {J : Set ℝ} (hJ : J.Finite) {a b : ℝ}
    (hab : a < b) : ∃ r ∈ Ioo a b, r ∉ J ∧ (f (realPt r) ∈ half ∨ ∃ y ∈ D, f (realPt r) = realPt y) := by
  have hinj : Function.Injective fun r : ℝ => f (realPt r) := fun r r' h =>
    N9_8.realPt_injective (hf.2 (N9_8.realPt_mem_closure_half r) (N9_8.realPt_mem_closure_half r') h)
  have hB : (J ∪ (fun r : ℝ => f (realPt r)) ⁻¹' {pole}).Finite := hJ.union ((finite_singleton _).preimage hinj.injOn)
  obtain ⟨c, hc, hcB⟩ := (Ioo_infinite hab).exists_notMem_finset hB.toFinset
  rw [Finite.mem_toFinset] at hcB
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hB.isClosed) c ⟨hc, hcB⟩
  by_contra hn
  push Not at hn
  have hsub : ∀ r ∈ Ioo c (c + ε), r ∈ Ioo a b ∧ r ∉ J ∧ f (realPt r) ≠ pole := fun r hr => by
    have h1 := hb (show r ∈ Metric.ball c ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    exact ⟨h1.1, fun h => h1.2 (Or.inl h), fun h => h1.2 (Or.inr h)⟩
  set S : Set ℝ := realPt ⁻¹' ((fun r : ℝ => f (realPt r)) '' Ioo c (c + ε)) with hS
  have hSim : realPt '' S = (fun r : ℝ => f (realPt r)) '' Ioo c (c + ε) := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hsub r hr
    rcases N5_2Fin.closure_half_cases' (chart_mem hf hU r) with h4 | h4 | ⟨y, h4⟩
    · exact absurd h4 (hn r h1 h2).1
    · exact absurd h4 h3
    · exact ⟨y, h4.symm⟩
  have hcon : IsPreconnected S := by
    rw [← inducing_real.isPreconnected_image, hSim]
    exact isPreconnected_Ioo.image _ (hf.1.1.2.comp cont_real.continuousOn fun r _ => N9_8.realPt_mem_closure_half r)
  have hpt : ∀ r ∈ Ioo c (c + ε), ∃ y ∈ S, f (realPt r) = realPt y := fun r hr => by
    have : f (realPt r) ∈ realPt '' S := by rw [hSim]; exact mem_image_of_mem _ hr
    obtain ⟨y, hy, h⟩ := this
    exact ⟨y, hy, h.symm⟩
  obtain ⟨y₁, h1, e1⟩ := hpt (c + ε / 3) ⟨by linarith, by linarith⟩
  obtain ⟨y₂, h2, e2⟩ := hpt (c + ε / 2) ⟨by linarith, by linarith⟩
  have hne : y₁ ≠ y₂ := fun h => by
    have := hinj (e1.trans ((congrArg realPt h).trans e2.symm))
    linarith
  have key : ∀ {u u' : ℝ}, u ∈ S → u' ∈ S → u < u' → False := fun {u u'} hu hu' huu => by
    obtain ⟨y, hyD, hy1, hy2⟩ := hD.exists_between huu
    obtain ⟨r, hr, he⟩ := hcon.ordConnected.out hu hu' ⟨hy1.le, hy2.le⟩
    obtain ⟨h1, h2, -⟩ := hsub r hr
    exact (hn r h1 h2).2 y hyD he
  rcases lt_or_gt_of_ne hne with h | h
  · exact key h1 h2 h
  · exact key h2 h1 h

/-- The same on a side of the chart. -/
theorem hit_side (hf : StripChart f U p q) (hU : U ⊆ half) (hD : Dense D) {J : Set ℝ} (hJ : J.Finite) (s : Side)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ r ∈ s.ray, |r| ∈ Ioo a b ∧ r ∉ J ∧
      (f (realPt r) ∈ half ∨ ∃ y ∈ D, f (realPt r) = realPt y) := by
  cases s
  · obtain ⟨r, hr, h⟩ := hit hf hU hD hJ (neg_lt_neg hab)
    have h1 : r < 0 := by linarith [hr.2]
    exact ⟨r, ray_left.2 h1, by rw [abs_of_neg h1]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩, h⟩
  · obtain ⟨r, hr, h⟩ := hit hf hU hD hJ hab
    have h1 : 0 < r := ha.trans_lt hr.1
    exact ⟨r, ray_right.2 h1, by rw [abs_of_pos h1]; exact hr, h⟩

/-- **The law is determined by the readings.** -/
theorem Rd.law_eq (hK : 0 < K) (h : Rd K d ρ D f v) (h' : Rd K d ρ D f v') (hf : StripChart f U p q) (hU : U ⊆ half)
    (hD : Dense D) : chordal K v = chordal K v' := by
  refine N14_1.chordal_eq_of_cum hK h.fill.1.1 h'.fill.1.1 fun s r hr => ?_
  obtain ⟨J, hJ, hrd⟩ := h.read
  obtain ⟨J', hJ', hrd'⟩ := h'.read
  obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((N7_3Fin.cum_right_cont h.fill.1.1 s r).and (N7_3Fin.cum_right_cont h'.fill.1.1 s r))
  obtain ⟨u, hu, hub, huJ, hc⟩ := hit_side hf hU hD (hJ.union hJ') s hr hb
  obtain ⟨e1, e2⟩ := hI hub
  have e1 : v.cum s |u| = v.cum s r := e1
  have e2 : v'.cum s |u| = v'.cum s r := e2
  have h1 := hrd s u hu fun h => huJ (Or.inl h)
  have h2 := hrd' s u hu fun h => huJ (Or.inr h)
  rw [← e1, ← e2]
  rcases hc with hc | ⟨y, hy, hc⟩
  · rw [h1.1 hc, h2.1 hc]
  · rw [h1.2 y hy hc, h2.2 y hy hc]

/-- **Passive marks at the points of a finite set.** -/
theorem exists_marks (hK : 0 < K) {J : Set ℝ} (hJ : J.Finite) : ∀ v : Word, v.ordered →
    ∃ v' : Word, v'.ordered ∧ chordal K v' = chordal K v ∧ (∀ s r, v'.cum s r = v.cum s r) ∧ J ⊆ v'.marks ∧
      v.marks ⊆ v'.marks := by
  induction J, hJ using Set.Finite.induction_on with
  | empty => exact fun v hv => ⟨v, hv, rfl, fun _ _ => rfl, empty_subset _, Subset.rfl⟩
  | @insert z J hz hJ ih =>
    intro v hv
    obtain ⟨v₁, h1, h2, h3, h4, h5⟩ := ih v hv
    have key : ∃ v' : Word, v'.ordered ∧ chordal K v' = chordal K v₁ ∧ (∀ s r, v'.cum s r = v₁.cum s r) ∧
        z ∈ v'.marks ∧ v₁.marks ⊆ v'.marks := by
      rcases le_total z 0 with h | h
      · obtain ⟨v', a1, a2, a3, ⟨j, hj⟩, a5, a6⟩ := N10_1.step_L hK v₁ h1 h
        refine ⟨v', a1, a2, a3, Or.inr (Or.inl ⟨j, hj⟩), ?_⟩
        rintro y (rfl | ⟨i, hi⟩ | ⟨i, hi⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (a6 y ⟨i, hi⟩))
        · exact Or.inr (Or.inr (a5 y ⟨i, hi⟩))
      · obtain ⟨v', a1, a2, a3, ⟨j, hj⟩, a5, a6⟩ := N10_1.step_R hK v₁ h1 h
        refine ⟨v', a1, a2, a3, Or.inr (Or.inr ⟨j, hj⟩), ?_⟩
        rintro y (rfl | ⟨i, hi⟩ | ⟨i, hi⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (a6 y ⟨i, hi⟩))
        · exact Or.inr (Or.inr (a5 y ⟨i, hi⟩))
    obtain ⟨v', b1, b2, b3, b4, b5⟩ := key
    exact ⟨v', b1, b2.trans h2, fun s r => (b3 s r).trans (h3 s r), insert_subset b4 (h4.trans b5), h5.trans b5⟩

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

/-- **The property of the words of 19.1.** -/
theorem Rd.inherits (hK : 0 < K) {C : Chamber} (hC : StripChart C.chart C.U C.enter C.leave) (hU : C.U ⊆ half)
    {past : Bool} (h : Rd K (if past then crit K else 0) (wt w) D C.chart v) (hD : Dense D) (hw : w.ordered) :
    ∃ v', WideChildLaws.inherits' C K w v' past ∧ chordal K v' = chordal K v := by
  obtain ⟨J, hJ, hrd⟩ := h.read
  obtain ⟨v', h1, h2, h3, h4, -⟩ := exists_marks hK hJ v h.fill.1.1
  refine ⟨v', ⟨⟨⟨h1, fun s r hr => by rw [h3]; exact h.fill.1.2 s r hr⟩, fun s r hr => by
    rw [h3]; exact h.fill.2 s r hr⟩, fun s x hx hm => ?_⟩, h2⟩
  have hcl : IsClosed v'.marks := (N5_3.marks_finite v').isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((ray_open s).sdiff hcl) x ⟨hx, hm⟩
  have hcum : ∀ r ∈ Metric.ball x ε, r ∈ s.ray ∧ r ∉ J ∧ v.cum s |r| = v'.cum s |x| := fun r hr => by
    refine ⟨(hb hr).1, fun h => (hb hr).2 (h4 h), ?_⟩
    rw [← h3]
    refine WideChildLaws.cum_congr h1 (hb hr).1 hx (disjoint_left.2 fun z hz => (hb ?_).2)
    exact (convex_ball x ε).ordConnected.uIcc_subset hr (Metric.mem_ball_self hε) hz
  refine ⟨fun hj => ?_, fun hj t y hy hxy hyw => ?_⟩
  · have h5 : ∃ r ∈ Metric.ball x ε, C.chart (realPt r) ∉ frontier half := by
      by_contra hn
      push Not at hn
      exact hj (mem_interior.2 ⟨_, hn, Metric.isOpen_ball, Metric.mem_ball_self hε⟩)
    obtain ⟨r, hr, hrf⟩ := h5
    obtain ⟨h6, h7, h8⟩ := hcum r hr
    rw [← h8]
    refine (hrd s r h6 h7).1 ?_
    by_contra hn
    exact hrf (by rw [hopen.frontier_eq]; exact ⟨chart_mem hC hU r, hn⟩)
  · obtain ⟨δ, hδ, hbw⟩ := Metric.isOpen_iff.1 ((ray_open t).sdiff (N5_3.marks_finite w).isClosed) y ⟨hy, hyw⟩
    have hN : ∀ᶠ r in 𝓝 x, C.chart (realPt r) ∈ frontier half ∧ r ∈ Metric.ball x ε ∧
        C.chart (realPt r) ∈ pt '' {z : ℂ | z.re ∈ Metric.ball y δ} := by
      have hc : ContinuousAt (fun r : ℝ => C.chart (realPt r)) x :=
        (hC.1.1.2.comp_continuous cont_real fun r => N9_8.realPt_mem_closure_half r).continuousAt
      have h0 : ∀ᶠ r in 𝓝 x, C.chart (realPt r) ∈ frontier half := mem_interior_iff_mem_nhds.1 hj
      have h0' : ∀ᶠ r in 𝓝 x, r ∈ Metric.ball x ε := Metric.ball_mem_nhds x hε
      refine h0.and (h0'.and (hc ?_))
      show _ ∈ 𝓝 (C.chart (realPt x))
      rw [hxy]
      exact (OnePoint.isOpenMap_coe _ (Metric.isOpen_ball.preimage Complex.continuous_re)).mem_nhds
        ⟨(y : ℂ), by show (y : ℂ).re ∈ Metric.ball y δ; rw [Complex.ofReal_re]; exact Metric.mem_ball_self hδ, rfl⟩
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.1 hN
    obtain ⟨r, hr, hrJ, hc⟩ := hit hC hU hD hJ (show x < x + η by linarith)
    obtain ⟨g1, g2, ⟨z, hz, g3⟩⟩ := hηb r (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    obtain ⟨h6, h7, h8⟩ := hcum r g2
    obtain ⟨u, hu, hc⟩ := hc.resolve_left (frontier_not_half g1)
    have hzu : z = (u : ℂ) := OnePoint.coe_injective (g3.trans hc)
    have hu' : u ∈ Metric.ball y δ := by
      have : z.re ∈ Metric.ball y δ := hz
      rwa [hzu, Complex.ofReal_re] at this
    rw [← h8, (hrd s r h6 h7).2 u hu hc, wt_ray w (hbw hu').1]
    refine WideChildLaws.cum_congr hw (hbw hu').1 hy (disjoint_left.2 fun z hz => (hbw ?_).2)
    exact (convex_ball y δ).ordConnected.uIcc_subset hu' (Metric.mem_ball_self hδ) hz

end IGBlueprint.Lib.N19_1Rep
