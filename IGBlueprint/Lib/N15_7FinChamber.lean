import IGBlueprint.Lib.N15_7FinGap

/-!
# Node 15.7: the chamber of a pocket of the inner path

* **`exists_gap`**: the image of a right pocket `q` of `y` is a `Chamber` in the gap of `y.map p.chart`
  and `c`, and the open part of `c` on its frontier is the image of the base of `q`.
* **`free_of_off`**: if `y.map p.chart` misses the arc of `c` over the times `[s,t]`, then this arc lies
  strictly inside the frontier part of one such chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_7Fin

open IGBlueprint IGBlueprint.Lib.N6_6Region
open IGBlueprint.Lib.N15_5Fin (Open)
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {c y : Curve} {p q : Pocket}

theorem maps_run (hy : Good y) (t : ℝ) : y.run t ∈ closure half :=
  hy.2.2.2 (N9_8.run_mem_trace y t)

theorem Left.shore_trace (h : Left c p) : (p.chart ∘ ray) '' I = c.trace := by
  have h0 : c.run 0 = pt 0 := h.good.2.1
  have h1 : c.run 1 = IGBlueprint.pole := h.good.2.2.1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with a | a
    · rcases ht.2.lt_or_eq with b | b
      · exact h.right (ray_physical ⟨a, b⟩)
      · rw [Function.comp_apply, b, ray_one, h.pole, ← h1]
        exact N9_8.run_mem_trace c 1
    · rw [Function.comp_apply, ← a, ray_zero, h.zero, ← h0]
      exact N9_8.run_mem_trace c 0
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with a | a
    · rcases ht.2.lt_or_eq with b | b
      · have hm : c.run t ∈ p.chart '' Side.right.physicalRay := by
          rw [h.arc]; exact ⟨t, ⟨a, b⟩, rfl⟩
        obtain ⟨w, hw, e⟩ := hm
        obtain ⟨u, hu, rfl⟩ := physical_ray hw
        exact ⟨u, Ioo_subset_Icc_self hu, e⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [Function.comp_apply, ray_one, h.pole, b, h1]⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [Function.comp_apply, ray_zero, h.zero, ← a, h0]⟩

theorem image_ray_Icc {f : SphereMap} {a b : ℝ} (hab : a ≤ b) :
    (f ∘ ray) '' Icc a b = f '' (ray '' Ioo a b) ∪ {f (ray a), f (ray b)} := by
  rw [← Ioo_union_both hab, image_union, image_pair, image_comp]
  rfl

/-- **The chamber of a right pocket of the inner path.** -/
theorem exists_gap (h : Left c p) (hy : Good y) (hq : q.ofChord y) (hs : q.side = .right) :
    ∃ C : Chamber, C.gap (y.map p.chart) c ∧
      (c.between C.leave C.enter).openTrace = p.chart '' q.base := by
  obtain ⟨a, ha, b, hb, hab, ea, eb, hbase⟩ := base_ray hy hq hs
  have hn : IGBlueprint.pole ∉ onSphere p.dom := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hqc := hq.2.2.2.2.1
  have hsc := N17_2Comp.stripChart_comp hn h.pocket.2.2.2.2.1 hqc
    ((dom_in hq).trans sdiff_subset)
  have hent : q.first ∈ I := ⟨hq.1, hq.2.1.le.trans hq.2.2.1⟩
  have hexi : q.last ∈ I := ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩
  -- the two arcs
  obtain ⟨p1, t1, o1⟩ := arc_between h.good.1 (γ := p.chart ∘ ray)
    (h.cont.comp (N14_1.continuousOn_rayFun _) fun t ht => ray_half ht)
    (h.inj.comp ray_inj fun t ht => ray_half ht)
    (by rw [Function.comp_apply, ray_zero, h.zero]; exact h.good.2.1.symm)
    h.shore_trace ha hb hab
  have hsimple : (y.map p.chart).Simple :=
    N6_4Fin.simple_map_on hy.1 hy.2.2.2 h.cont h.inj
  obtain ⟨p2, t2, o2⟩ := arc_between hsimple (γ := p.chart ∘ y.run)
    (h.cont.comp (N5_2Fin.continuousOn_run y) fun t _ => maps_run hy t)
    (h.inj.comp hy.1 fun t _ => maps_run hy t)
    (N6_4Fin.start_map_on hy.2.2.2 h.cont).symm
    (by rw [image_comp, h.trace_map hy]; rfl) hent hexi hq.2.1
  simp only [Function.comp_apply] at p1 t1 o1 p2 t2 o2
  rw [ea, eb] at p1 t1 o1
  obtain ⟨V, hV, hVe⟩ := between_component h hy hq hs
  refine ⟨⟨p.chart '' onSphere q.dom, p.chart (y.run q.last), p.chart (y.run q.first)⟩,
    ⟨⟨_, chart_exchange hsc⟩, ⟨V, hV, hVe⟩, p2, p1, ?_, ?_⟩, ?_⟩
  · show frontier (p.chart '' onSphere q.dom) = _
    rw [t2, t1]
    have hcl : closure (p.chart '' onSphere q.dom) = p.chart '' closure (onSphere q.dom) := by
      refine Subset.antisymm (fun z hz => ?_) ?_
      · obtain ⟨w, hw, e⟩ := h.image_closed hq hz
        exact ⟨w, hw, e⟩
      · exact (h.cont.mono (closure_mono ((dom_in hq).trans sdiff_subset))).image_closure
    rw [(h.image_region hq).1.frontier_eq, hcl]
    have hclh : closure (onSphere q.dom) ⊆ closure half :=
      closure_mono ((dom_in hq).trans sdiff_subset)
    have harc : ∀ t ∈ Icc q.first q.last, y.run t ∈ closure (onSphere q.dom) := fun t ht =>
      (run_mem hq hy.1 ⟨hq.1.trans ht.1, ht.2.trans hq.2.2.1⟩).2 ht
    have key : ∀ w ∈ closure (onSphere q.dom), w ∉ onSphere q.dom →
        p.chart w ∉ p.chart '' onSphere q.dom := by
      rintro w hw hwn ⟨w', hw', e⟩
      exact hwn (h.inj (hclh (subset_closure hw')) (hclh hw) e ▸ hw')
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hzn⟩
      rcases closed_cases hq hw with h1 | h1 | ⟨t, ht, rfl⟩
      · exact absurd (mem_image_of_mem _ h1) hzn
      · right
        rw [hbase] at h1
        obtain ⟨u, hu, rfl⟩ := h1
        exact ⟨u, Ioo_subset_Icc_self hu, rfl⟩
      · exact Or.inl ⟨t, ht, rfl⟩
    · have hrun : ∀ t ∈ Icc q.first q.last,
          p.chart (y.run t) ∈ p.chart '' closure (onSphere q.dom) \ p.chart '' onSphere q.dom :=
        fun t ht => ⟨mem_image_of_mem _ (harc t ht), key _ (harc t ht) fun hd =>
          (dom_in hq hd).2 (N9_8.run_mem_trace y t)⟩
      rintro (⟨t, ht, rfl⟩ | hz)
      · exact hrun t ht
      · have hz' := (image_ray_Icc (f := p.chart) hab.le).subset hz
        rcases hz' with ⟨w, hw, rfl⟩ | hz'
        · rw [← hbase] at hw
          refine ⟨mem_image_of_mem _ (base_closure hq hw), key _ (base_closure hq hw) fun hd => ?_⟩
          exact disjoint_left.1 (N6_6Compose.base_off hq) hw (dom_in hq hd).1
        · rw [ea, eb] at hz'
          rcases hz' with rfl | rfl
          · exact hrun _ (left_mem_Icc.2 hq.2.1.le)
          · exact hrun _ (right_mem_Icc.2 hq.2.1.le)
  · show Disjoint (Curve.openTrace _) (Curve.openTrace _)
    rw [o2, o1, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
    have hu' : ray u ∈ q.base := by rw [hbase]; exact ⟨u, hu, rfl⟩
    have hub : ray u ∈ closure half := ray_half ⟨ha.1.trans hu.1.le, hu.2.le.trans hb.2⟩
    have := h.inj hub (maps_run hy t) e
    exact disjoint_left.1 hq.2.2.2.2.2.2.1 hu' (this ▸ N9_8.run_mem_trace y t)
  · show (c.between (p.chart (y.run q.first)) (p.chart (y.run q.last))).openTrace = _
    rw [o1, hbase, ← image_comp]
    rfl

/-! ### The preimage of an interior arc -/

/-- The points of the shore over an interior arc of `c`. -/
def lift (p : Pocket) (c : Curve) (s t : ℝ) : Set ℝ := {x | p.chart (realPt x) ∈ c.run '' Icc s t}

/-- The arc is the image of a connected set of positive reals between two bounds. -/
theorem lift_spec (h : Left c p) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (∃ u v : ℝ, 0 < u ∧ u < v ∧ lift p c s t ⊆ Icc u v) ∧ IsPreconnected (lift p c s t) ∧
      (lift p c s t).Nonempty ∧ ∀ z ∈ c.run '' Icc s t, ∃ x ∈ lift p c s t, p.chart (realPt x) = z := by
  have hsub : Icc s t ⊆ Ioo 0 1 := fun x hx => ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩
  have hpre : ∀ z ∈ c.run '' Icc s t, ∃ x : ℝ, 0 < x ∧ p.chart (realPt x) = z := by
    rintro _ ⟨r, hr, rfl⟩
    have hm : c.run r ∈ p.chart '' Side.right.physicalRay := by
      rw [h.arc]; exact ⟨r, hsub hr, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hm
    exact ⟨x, by have hx' : 0 < (1 : ℝ) * x := hx; linarith, e⟩
  have hpos : ∀ x ∈ lift p c s t, 0 < x := fun x hx => by
    obtain ⟨x', hx', e⟩ := hpre _ hx
    have := N4_5D.realPt_inj (h.inj (N9_8.realPt_mem_closure_half _)
      (N9_8.realPt_mem_closure_half _) e)
    exact this ▸ hx'
  have hK : IsCompact (c.run '' Icc s t) := isCompact_Icc.image (N17_2Window.continuous_run c)
  have hg : ContinuousOn (InverseOn p.chart (closure half)) (c.run '' Icc s t) := by
    refine (N6_6Branch.inverse_continuous h.pocket).mono ?_
    rintro z hz
    obtain ⟨x, -, rfl⟩ := hpre z hz
    rw [← N6_6Branch.closed_image h.pocket]
    exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half x)
  have himg : realPt '' lift p c s t = InverseOn p.chart (closure half) '' (c.run '' Icc s t) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, N6_6Branch.inverse_at h.pocket (N9_8.realPt_mem_closure_half x)⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, -, rfl⟩ := hpre w hw
      exact ⟨x, hw, (N6_6Branch.inverse_at h.pocket (N9_8.realPt_mem_closure_half x)).symm⟩
  have hc : IsCompact (lift p c s t) := by
    rw [N6_6.isEmbedding_realPt.isCompact_iff, himg]
    exact hK.image_of_continuousOn hg
  have hne : (lift p c s t).Nonempty := by
    obtain ⟨x, -, e⟩ := hpre _ ⟨s, left_mem_Icc.2 hst, rfl⟩
    exact ⟨x, show p.chart (realPt x) ∈ c.run '' Icc s t from e ▸ ⟨s, left_mem_Icc.2 hst, rfl⟩⟩
  refine ⟨?_, ?_, hne, fun z hz => ?_⟩
  · obtain ⟨u, hu, hmin⟩ := hc.exists_isLeast hne
    obtain ⟨v, hv, hmax⟩ := hc.exists_isGreatest hne
    exact ⟨u, v + 1, hpos u hu, by linarith [hmin hv], fun x hx => ⟨hmin hx, by linarith [hmax hx]⟩⟩
  · rw [← N6_6.isEmbedding_realPt.isInducing.isPreconnected_image, himg]
    exact ((isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn).image _ hg)
  · obtain ⟨x, -, e⟩ := hpre z hz
    exact ⟨x, show p.chart (realPt x) ∈ c.run '' Icc s t from e.symm ▸ hz, e⟩

/-- **An arc of `c` off the inner path lies strictly inside one gap.** -/
theorem free_of_off (h : Left c p) (hy : Good y) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1)
    (hd : Disjoint (c.run '' Icc s t) (y.map p.chart).trace) :
    ∃ C : Chamber, C.gap (y.map p.chart) c ∧
      c.run '' Icc s t ⊆ (c.between C.leave C.enter).openTrace := by
  obtain ⟨⟨u, v, hu, -, huv⟩, hcon, ⟨x, hx⟩, hon⟩ := lift_spec h hs hst ht
  have hoff : ∀ x ∈ lift p c s t, realPt x ∉ y.trace := fun x hx hxy =>
    disjoint_left.1 hd hx ((h.mem_map hy (N9_8.realPt_mem_closure_half x)).2 hxy)
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 (hoff x hx)
  have hside : q.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hq)
    (show 0 < Side.right.sign * x by
      show 0 < (1 : ℝ) * x
      linarith [(huv hx).1])
  obtain ⟨C, hC, hCo⟩ := exists_gap h hy hq.1 hside
  refine ⟨C, hC, fun z hz => ?_⟩
  rw [hCo]
  obtain ⟨w, hw, rfl⟩ := hon z hz
  refine mem_image_of_mem _ ?_
  have hAo : IsOpen (realPt ⁻¹' q.base) := isOpen_iff_mem_nhds.2 fun _ h => N6_6.base_nhds hq.1 h
  have hcl : closure (realPt ⁻¹' q.base) ∩ lift p c s t ⊆ realPt ⁻¹' q.base := by
    rintro r ⟨hr, hro⟩
    have hj : realPt r ∈ closure (onSphere q.dom) :=
      closure_minimal (s := realPt ⁻¹' q.base) (fun _ hy' => base_closure hq.1 hy')
        (isClosed_closure.preimage N6_6.isEmbedding_realPt.continuous) hr
    rcases closed_cases hq.1 hj with e | e | ⟨m, -, e⟩
    · exact absurd (dom_in hq.1 e).1 (N15_6P.realPt_not_half r)
    · exact e
    · exact absurd (e ▸ N9_8.run_mem_trace y m) (hoff r hro)
  exact hcon.subset_of_closure_inter_subset hAo ⟨x, hx, hq.2.1⟩ hcl hw

end IGBlueprint.Lib.N15_7Fin
