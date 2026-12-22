import IGBlueprint.Lib.N38_1FinJoin

/-!
# Node 38.1: the cut at `-1`

`cut_data`: the filling chord cut at the boundary point `-1`, also when `-1` is a mark. Given the arc `a` (coordinate `tn`,
in which it goes from `0` to `y < -1`), the past and the future are independent filling chords in the two sides `V` and `V'`
of the arc, with nonnegative words. `Cell`: the facts of the arc. `Fits`: the facts of the two paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin (esc_trace comp_closed)
open IGBlueprint.Lib.N17_1Fin (parts land_of gap_half Meet tn mob_tn tn_zero)
open IGBlueprint.Lib.N17_3Fin (chart_spec)
open IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.N19_3Fin (arcLaw law_step gap_ends_one piece_all nonneg_of_rd wq_nonneg)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word}

local notation "cl" => closure (half : Set Sph)

/-- The two sides of the arc, with charts and words. -/
structure Cell (K : ℝ) (a : Curve) (y : ℝ) (h h' : SphereMap) (V V' : Region) (u u' : Word) : Prop where
  sub : V ⊆ half
  sub' : V' ⊆ half
  strip : StripChart h V pole (pt 0)
  strip' : StripChart h' V' (pt 0) (realPt (-1))
  fill : u.filling K
  fill' : u'.filling K
  pos : u.nonneg
  pos' : u'.nonneg
  far : y < -1
  disj : Disjoint V V'
  real : ∀ x, realPt x ∈ closure V → realPt x ∈ closure V' → x = 0 ∨ x = y
  near : ∀ t ∈ Ioo (0 : ℝ) 1, h' (realPt t) ∈ a.trace
  arcReal : ∀ x, realPt x ∈ a.trace → x = 0 ∨ x = y
  arcPole : pole ∉ a.trace
  arcIn : a.trace ⊆ cl

/-- The past and the future over the arc. -/
structure Fits (a : Curve) (V V' : Region) (p q : Curve) : Prop where
  meet : Meet p q
  inP : p.trace ⊆ closure V
  inQ : q.trace ⊆ closure V'
  arc : a.trace ⊆ p.trace
  pole : pole ∉ q.trace

theorem many_one {c : Curve} {z : Sph} (h : z ∈ c.trace) : Many c 1 z := by
  rw [N15_3G1Cut.trace_eq_range] at h
  obtain ⟨s, hs⟩ := h
  refine many_iff.2 ⟨fun _ => s, monotone_const, fun _ _ => hs, fun i hi => absurd hi (by omega)⟩

theorem not_many_of_unique {c : Curve} {z : Sph} {t₀ : ℝ} (h : ∀ t ∈ unitInterval, c.run t = z → t = t₀) :
    ¬ Many c 2 z := by
  rw [many_iff]
  rintro ⟨t, h1, h2, h3⟩
  have e : ∀ i < 2, ((t (2 * i) : unitInterval) : ℝ) = t₀ := fun i hi =>
    h _ (t _).2 ((N17_2Chart.run_coe c _).trans (h2 i hi))
  have h4 := Subtype.coe_le_coe.2 (h1 (show 2 * 0 ≤ 2 * 0 + 1 by omega))
  have h5 := Subtype.coe_le_coe.2 (h1 (show 2 * 0 + 1 ≤ 2 * 1 by omega))
  rw [e 0 (by omega)] at h4
  rw [e 1 (by omega)] at h5
  refine h3 0 (by omega) ?_
  rw [← h2 0 (by omega)]
  exact congrArg _ (Subtype.ext ((le_antisymm h5 h4).trans (e 0 (by omega)).symm))

/-- The path in the coordinate of the arc. -/
theorem join_parts {c : Curve} (h : N19_1Cor.Facts c) :
    Meet (parts c).1 (parts c).2 ∧ c.map tn = (parts c).1.join (parts c).2 ∧ pole ∉ (parts c).2.trace := by
  obtain ⟨h1, h2, -⟩ := facts_cut h
  refine ⟨h1, h2, fun hq => ?_⟩
  have h3 : ¬ Many c 2 (pt 0) := not_many_of_unique h.root
  refine h3 ((chartStep tn c mob_tn.cont.continuousOn mob_tn.bij.1.injOn h.half.2.2 _ N17_2Chart.pt_zero_mem 2).1 ?_)
  rw [tn_zero, h2]
  refine join_many (h1.finish.trans h1.start.symm) ?_ ?_ (many_one hq)
  · rw [h1.finish]; exact (OnePoint.coe_ne_infty _).symm
  · rw [← h1.first]; exact N9_8.run_mem_trace _ 0

/-- The real points of the arc. -/
theorem arc_real {a : Curve} {y : ℝ} (hL : N15_6P.Land a y) (hpos : ∀ x > 0, realPt x ∉ a.trace) {x : ℝ}
    (hx : realPt x ∈ a.trace) : x = 0 ∨ x = y := by
  obtain ⟨t, ht, he⟩ := id hx
  rcases ht.2.lt_or_eq with h1 | rfl
  · left
    rcases hL.range ⟨t, ⟨ht.1, h1⟩, he⟩ with h2 | ⟨x', h2, h3⟩
    · exact absurd h2 (N7_3Fin.realPt_not_half x)
    · obtain rfl := N9_8.realPt_injective h3
      rcases (show (0 : ℝ) ≤ x' from h2).eq_or_lt with h4 | h4
      · exact h4.symm
      · exact absurd hx (hpos _ h4)
  · right; exact N9_8.realPt_injective (he.symm.trans hL.finish)

theorem arc_sub {a : Curve} {y : ℝ} (hL : N15_6P.Land a y) : a.trace ⊆ cl := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with h1 | rfl
  · rcases hL.range ⟨t, ⟨ht.1, h1⟩, rfl⟩ with h2 | ⟨x', -, h3⟩
    · exact subset_closure h2
    · rw [← h3]; exact N9_8.realPt_mem_closure_half _
  · rw [show a.run 1 = realPt y from hL.finish]; exact N9_8.realPt_mem_closure_half _

theorem arc_pole {a : Curve} {y : ℝ} (hL : N15_6P.Land a y) : pole ∉ a.trace := by
  rintro ⟨t, ht, he⟩
  rcases ht.2.lt_or_eq with h1 | rfl
  · rcases hL.range ⟨t, ⟨ht.1, h1⟩, rfl⟩ with h2 | ⟨x', -, h3⟩
    · rw [he] at h2; exact N17_2Comp.pole_not_mem_half h2
    · exact OnePoint.coe_ne_infty _ (h3.trans he)
  · exact OnePoint.coe_ne_infty _ (hL.finish.symm.trans he)

/-- **The cut at `-1`.** -/
theorem cut_data (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg) : ∃ κ : Kernel Curve (Curve × Curve),
    IsMarkovKernel κ ∧ IsProbabilityMeasure (arcLaw K w) ∧
    (arcLaw K w ⊗ₘ κ).map Prod.snd = (chordal K w).map parts ∧
    ∀ᵐ a ∂arcLaw K w, ∃ (y : ℝ) (h h' : SphereMap) (V V' : Region) (u u' : Word), Cell K a y h h' V V' u u' ∧
      κ a = (chordIn h K u).prod (chordIn h' K u') ∧ ∀ᵐ z ∂κ a, Fits a V V' z.1 z.2 := by
  have hK0 : 0 < K := by linarith
  obtain ⟨κ, hκ, hm, h1, h2, h3⟩ := law_step K hK w hw
  refine ⟨κ, hκ, hm, h1, ?_⟩
  have h4 : ∀ᵐ z ∂(chordal K w).map parts, pole ∉ z.2.trace :=
    (ae_map_iff (joint_law hK hw).1 (measurable_snd (N17_2Ends.isClosed_mem_trace pole).measurableSet.compl)).2
      ((N19_1Cor.fill_facts (by linarith) hw).mono fun c hc => (join_parts hc).2.2)
  rw [← h1] at h4
  have h5 := Measure.ae_ae_of_ae_compProd (h3.and (ae_of_ae_map measurable_snd.aemeasurable h4))
  filter_upwards [h2, h5] with a ⟨μ, ν, i1, i2, e1, hP, hF⟩ g1
  obtain ⟨z₀, ⟨hg, hfit⟩, -⟩ := g1.exists
  have hla := hg.1.land
  obtain ⟨y, hy, hf, hL⟩ := land_of hla
  have hpos := hg.1.pos hl
  obtain ⟨C, hC⟩ := gaps_single hfit hpos
  have hCm : C ∈ gaps a := by rw [hC]; rfl
  obtain ⟨he, hle⟩ := gap_ends_one hla hpos hCm
  have hs : StripChart C.chart C.U pole (pt 0) := by have := chart_spec hCm.1; rwa [he, hle] at this
  have hU : C.U ⊆ half := gap_half hCm
  have hc0 : 0 ≤ crit K := by unfold crit; linarith
  obtain ⟨u, hu, -, hlaw⟩ := hP.1 C hCm
  obtain ⟨u', hu', rfl⟩ := hF
  have hdj : ∀ U₁ U₂ : Region, IsComp (half \ a.trace) U₁ → IsComp (half \ a.trace) U₂ → U₁ ≠ U₂ → Disjoint U₁ U₂ :=
    fun U₁ U₂ k1 k2 hne => by
      by_contra hn
      exact hne (comp_eq k1 k2 (not_disjoint_iff_nonempty_inter.1 hn))
  have c1 := gap_comp hla hCm
  have c2 := dom_comp hla
  have hne := gap_ne_dom hfit.geo hCm
  have hμ : μ = chordIn C.chart K u := by
    rw [← hlaw]
    refine Measure.map_id.symm.trans (Measure.map_congr ?_)
    rw [e1] at g1
    filter_upwards [Measure.ae_ae_of_ae_prod g1] with p hp
    obtain ⟨q, ⟨hq, -⟩, -⟩ := hp.exists
    exact (piece_all ⟨hla, hq.2.2.order⟩ hC).symm
  refine ⟨y, C.chart, gg a, C.U, dom a, u, u', ⟨hU, dom_half hla, hs, gg_strip hla, hu.fill, hu'.fill,
    nonneg_of_rd hu hs hU dense_Dq hc0 fun q _ => wq_nonneg hl q,
    nonneg_of_rd hu' (gg_strip hla) (dom_half hla) dense_Dq le_rfl fun q _ => wq_nonneg hl q, hy,
    hdj _ _ c1 c2 hne, fun x hx hx' => ?_, fun t ht => gg_near hla ht.1 ht.2, fun x hx => arc_real hL hpos hx,
    arc_pole hL, arc_sub hL⟩, by rw [← hμ]; exact e1, ?_⟩
  · refine arc_real hL hpos ?_
    by_contra hn
    obtain ⟨N, hN, hm, hs⟩ := near_real c1 hn hx
    obtain ⟨N', hN', hm', hs'⟩ := near_real c2 hn hx'
    obtain ⟨z, hz, hzh⟩ := mem_closure_iff.1 (N9_8.realPt_mem_closure_half x) _ (hN.inter hN') ⟨hm, hm'⟩
    exact hne (comp_eq c1 c2 ⟨z, hs ⟨hz.1, hzh⟩, hs' ⟨hz.2, hzh⟩⟩)
  · filter_upwards [g1] with z ⟨⟨k1, k2⟩, k3⟩
    have ho := k2.geo.order
    have hp := piece_all k2.geo hC
    have hcov := (ho.2.2.2.2.2.2.2.1.1 C hCm).2.2.2.2.1
    rw [hp] at hcov
    refine ⟨k2.meet, hcov, k2.inn, fun x hx => ho.2.2.2.2.2.2.2.2.1.1 ?_, k3⟩
    rw [esc_trace hL]; exact Or.inl hx

end IGBlueprint.Lib.N38_1Fin
