import IGBlueprint.Lib.ExtYuGeo

/-!
# The times spent in a pocket (deterministic part)

For an ordered pair `(L, R)` and a pocket `p` to the right of `L` with entry and exit times `e < l` of `R`,
the times at which `R` is in the pocket, on its base or on the open arc of `L` are exactly `(e, l)`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region
open InteractingSLE.Supp9B (IsProperCurve)
open N3_2 (heightOf height_real height_infty real_height_lt)

/-- The pocket, its base and the open arc. -/
def shed (c : Curve) (p : Pocket) : Set Sph := onSphere p.dom ∪ p.base ∪ c.run '' Ioo p.first p.last

namespace Pair

variable {c : Curve} {L R : ℝ≥0 → ℂ} {p q : Pocket} (S : Pair c L R)

theorem closure_pt {A : Set ℂ} {z : ℂ} : z ∈ closure A ↔ pt z ∈ closure (pt '' A) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; rfl

theorem time_unit (hp : p.ofChord c) {u : ℝ} (hu : u ∈ Icc p.first p.last) : u ∈ unitInterval :=
  ⟨hp.1.trans hu.1, hu.2.trans hp.2.2.1⟩

include S

theorem dom_eq_of_arc (hp : p.ofChord c) (hs : p.side = .right) (hq : q.ofChord c) (hqs : q.side = .right)
    {u : ℝ} (hu : u ∈ Ioo p.first p.last) (h : c.run u ∈ closure (onSphere q.dom)) : p.dom = q.dom := by
  have h1 : u ∈ Icc q.first q.last := (run_mem hq S.good.1 (time_unit hp (Ioo_subset_Icc_self hu))).1 h
  have h2 : (Ioo p.first p.last ∩ Ioo q.first q.last).Nonempty := by
    rw [Ioo_inter_Ioo, nonempty_Ioo]
    refine max_lt (lt_min hp.2.1 (hu.1.trans_le h1.2)) (lt_min (h1.1.trans_lt hu.2) hq.2.1)
  obtain ⟨t, ht, ht'⟩ := h2
  exact dom_of_overlap S.good hp hs hq hqs ht ht'


theorem mem_pocket {z : ℂ} (hz : z ∈ H \ range L) : ∃ q : Pocket, q.ofChord c ∧ z ∈ points q.dom := by
  obtain ⟨q, hq, he⟩ := S.comps _ ⟨z, by rw [S.tr]; exact hz, rfl⟩
  exact ⟨q, hq, by rw [← he, S.tr]; exact mem_connectedComponentIn hz⟩

/-- Near a time spent in the shed, `R` stays in the shed. -/
theorem shed_open (hp : p.ofChord c) (hs : p.side = .right) {t : ℝ≥0} (ht : pt (R t) ∈ shed c p) :
    ∀ᶠ s in 𝓝 t, pt (R s) ∈ shed c p := by
  set z := R t with hz
  have hRc : ContinuousAt R t := S.hR.1.continuousAt
  -- the rest of the trace is a closed set not containing `z`
  set K : Set Sph := c.run '' (Icc 0 1 \ Ioo p.first p.last) with hK
  have hKc : IsClosed K := by
    refine (IsCompact.image_of_continuousOn ?_ ((N1_2.continuousOn_run c).mono sdiff_subset)).isClosed
    exact isCompact_Icc.diff isOpen_Ioo
  have hzK : pt z ∉ K := by
    rintro ⟨u, hu, he⟩
    rcases ht with (h | h) | ⟨v, hv, h⟩
    · exact (dom_in hp h).2 (he ▸ mem_image_of_mem c.run hu.1)
    · exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 h (he ▸ mem_image_of_mem c.run hu.1)
    · have := S.good.1 hu.1 (time_unit hp (Ioo_subset_Icc_self hv)) (he.trans h.symm)
      exact hu.2 (this ▸ hv)
  have hev : ∀ᶠ s in 𝓝 t, pt (R s) ∉ K :=
    (ptCont.continuousAt.comp hRc).eventually (hKc.isOpen_compl.mem_nhds hzK)
  have onL : ∀ s, pt (R s) ∉ K → R s ∈ range L → pt (R s) ∈ shed c p := fun s hsK hsL => by
    obtain ⟨u, hu, he⟩ := S.mem_trace.2 hsL
    by_contra hn
    exact hsK ⟨u, ⟨hu, fun h => hn (Or.inr ⟨u, h, he⟩)⟩, he⟩
  rcases ht with (h | h) | ⟨u, hu, h⟩
  · -- inside the pocket
    have hop : IsOpen (onSphere p.dom) := ptOpen _ p.dom.isOpen
    filter_upwards [(ptCont.continuousAt.comp hRc).eventually (hop.mem_nhds h)] with s h1
    exact Or.inl (Or.inl h1)
  · -- at a base point
    obtain ⟨y, hy, hyz⟩ := h
    obtain ⟨x, hx, rfl⟩ := hy
    have hb := base_coord hp hx
    rw [(coord_base hp hx).1] at hyz
    have hzc : realPt (p.atReal x) ∉ c.trace := Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hb
    obtain ⟨U, hUo, hxU, hUD⟩ := half_near (ptOpen _ p.dom.isOpen) (dom_closed hp) hzc
      (base_closure hp hb) (fun y hy => (dom_in hp hy).1)
    have hU : ∀ᶠ s in 𝓝 t, pt (R s) ∈ U :=
      (ptCont.continuousAt.comp hRc).eventually (hUo.mem_nhds (by rw [Function.comp_apply, ← hz, ← hyz]; exact hxU))
    filter_upwards [hev, hU] with s h1 h2
    by_cases hsL : R s ∈ range L
    · exact onL s h1 hsL
    have hcl : pt (R s) ∈ closure (onSphere p.dom) := by
      have h3 : pt (R s) ∈ closure half := by
        rw [half, ← closure_pt]
        have := S.im_nonneg s
        rwa [IGBlueprint.H, QuantumZipper.H, Complex.closure_setOfPred_lt_im]
      exact closure_mono hUD (hUo.inter_closure ⟨h2, h3⟩)
    rcases closed_cases hp hcl with h4 | h4 | ⟨v, hv, h4⟩
    · exact Or.inl (Or.inl h4)
    · exact Or.inl (Or.inr h4)
    · exact absurd (S.mem_trace.1 (h4 ▸ mem_image_of_mem c.run (time_unit hp hv))) hsL
  · -- at a point of the arc
    have hnS : pt z ∉ shore .right := fun h' => by
      refine Set.disjoint_left.1 (gap_left S.good hp hs) hu ⟨time_unit hp (Ioo_subset_Icc_self hu), ?_⟩
      rw [mem_preimage, h]; exact h'
    have hO : IsOpen (pt ⁻¹' (K ∪ shore .right)ᶜ) := (hKc.union isClosed_closure).isOpen_compl.preimage ptCont
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z (by rintro (h' | h'); exacts [hzK h', hnS h'])
    have hB : ∀ᶠ s in 𝓝 t, R s ∈ ball z r := hRc.eventually (ball_mem_nhds _ hr)
    filter_upwards [hB] with s hsB
    have hsK : pt (R s) ∉ K := fun h' => hball hsB (Or.inl h')
    by_cases hsL : R s ∈ range L
    · exact onL s hsK hsL
    rcases (S.im_nonneg s).eq_or_lt with h0 | h0
    · exfalso
      have he : R s = ((R s).re : ℂ) := Complex.ext rfl h0.symm
      rcases lt_or_ge (R s).re 0 with h1 | h1
      · refine hsL ?_
        rw [he]
        exact S.mem_L h1 ⟨s, he⟩
      · refine hball hsB (Or.inr ?_)
        rcases h1.eq_or_lt with h2 | h2
        · exact absurd ⟨0, by rw [S.hL0, he, ← h2]; rfl⟩ hsL
        · exact subset_closure ⟨(R s).re, by simpa [Side.ray, Side.sign] using h2, by rw [realPt, ← he]⟩
    · obtain ⟨q, hq, hsq⟩ := S.mem_pocket ⟨h0, hsL⟩
      have hqs := S.side_right hq ⟨s, rfl⟩ hsq
      suffices p.dom = q.dom by
        refine Or.inl (Or.inl ?_); rw [this]; exact mem_image_of_mem pt hsq
      by_contra hne
      have hno : ∀ v ∈ Ioo p.first p.last, c.run v ∉ closure (onSphere q.dom) := fun v hv hv' =>
        hne (S.dom_eq_of_arc hp hs hq hqs hv hv')
      have hsub : ball z r ∩ H ⊆ points q.dom := by
        have hconv : IsPreconnected (ball z r ∩ H) :=
          ((convex_ball z r).inter (convex_halfSpace_im_gt 0)).isPreconnected
        refine hconv.subset_of_closure_inter_subset q.dom.isOpen ⟨R s, ⟨hsB, h0⟩, hsq⟩ ?_
        rintro w ⟨hw, hwB, hwH⟩
        have hw' : pt w ∈ closure (onSphere q.dom) := closure_pt.1 hw
        by_cases hwL : pt w ∈ c.trace
        · obtain ⟨v, hv, he⟩ := hwL
          by_cases hv' : v ∈ Ioo p.first p.last
          · exact absurd (he ▸ hw') (hno v hv')
          · exact absurd (Or.inl ⟨v, ⟨hv, hv'⟩, he⟩) (hball hwB)
        · obtain ⟨w', hw1, hw2⟩ := dom_closed hq ⟨hw', mem_image_of_mem pt hwH, hwL⟩
          exact ptInj hw2 ▸ hw1
      refine hno u hu ?_
      rw [h]
      refine closure_pt.1 (closure_mono hsub ?_)
      refine isOpen_ball.inter_closure ⟨mem_ball_self hr, ?_⟩
      have := S.im_nonneg t
      rwa [IGBlueprint.H, QuantumZipper.H, Complex.closure_setOfPred_lt_im]

theorem shed_closure (hp : p.ofChord c) : closure (shed c p) ⊆ closure (onSphere p.dom) := by
  refine closure_minimal ?_ isClosed_closure
  rintro x ((h | h) | ⟨u, hu, rfl⟩)
  · exact subset_closure h
  · exact base_closure hp h
  · exact (run_mem hp S.good.1 (time_unit hp (Ioo_subset_Icc_self hu))).2 (Ioo_subset_Icc_self hu)

omit S in
theorem shed_edge (hp : p.ofChord c) {x : Sph} (hx : x ∈ closure (onSphere p.dom)) (hn : x ∉ shed c p) :
    x = p.entry ∨ x = p.exit := by
  rcases closed_cases hp hx with h | h | ⟨u, hu, h⟩
  · exact absurd (Or.inl (Or.inl h)) hn
  · exact absurd (Or.inl (Or.inr h)) hn
  · rcases hu.1.eq_or_lt with h1 | h1
    · exact Or.inl (by rw [entry_eq hp, h1, h])
    · rcases hu.2.eq_or_lt with h2 | h2
      · exact Or.inr (by rw [exit_eq hp, ← h2, h])
      · exact absurd (Or.inr ⟨u, ⟨h1, h2⟩, h⟩) hn

theorem run_notMem_shed (hp : p.ofChord c) {u : ℝ} (hu : u ∈ unitInterval) (hn : u ∉ Ioo p.first p.last) :
    c.run u ∉ shed c p := by
  rintro ((h | h) | ⟨v, hv, h⟩)
  · exact (dom_in hp h).2 (mem_image_of_mem c.run hu)
  · exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 h (mem_image_of_mem c.run hu)
  · exact hn (S.good.1 (time_unit hp (Ioo_subset_Icc_self hv)) hu h ▸ hv)

theorem zero_notMem (hp : p.ofChord c) : pt (R 0) ∉ shed c p := by
  have h : c.run 0 = pt (R 0) := by rw [S.hR0]; exact S.good.2.1
  rw [← h]
  exact S.run_notMem_shed hp ⟨le_rfl, zero_le_one⟩ fun h => absurd h.1 (not_lt.2 hp.1)

theorem edge_time {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l) {s : ℝ≥0}
    (h : pt (R s) = p.entry ∨ pt (R s) = p.exit) : s = e ∨ (s : ℝ≥0∞) = l := by
  rcases h with h | h
  · exact Or.inl (S.hR.2.1 (ptInj (h.trans hT.entry)))
  · refine Or.inr ?_
    rcases eq_or_ne l ⊤ with hl | hl
    · exact absurd (h.trans (hT.exit_top hl)) (pt_ne _)
    · lift l to ℝ≥0 using hl
      rw [S.hR.2.1 (ptInj (h.trans (hT.exit l rfl)))]

/-- The times spent in the shed lie between entry and exit. -/
theorem time_of_shed (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l)
    {t : ℝ≥0} (ht : pt (R t) ∈ shed c p) : e < t ∧ (t : ℝ≥0∞) < l := by
  have hopen : IsOpen {s : ℝ≥0 | pt (R s) ∈ shed c p} := isOpen_iff_mem_nhds.2 fun s hs' => S.shed_open hp hs hs'
  have hcl : ∀ s, s ∈ closure {s : ℝ≥0 | pt (R s) ∈ shed c p} → pt (R s) ∈ closure (onSphere p.dom) := fun s h =>
    S.shed_closure hp (map_mem_closure (f := fun s => pt (R s)) (OnePoint.continuous_coe.comp S.hR.1) h fun _ h => h)
  have hpole : pole ∉ shed c p := by
    rw [← show c.run 1 = pole from S.good.2.2.1]
    exact S.run_notMem_shed hp ⟨zero_le_one, le_rfl⟩ fun h => absurd h.2 (not_lt.2 hp.2.2.1)
  constructor
  · by_contra hle
    push Not at hle
    -- the last time before `t` outside the shed
    set A : Set ℝ≥0 := {s | s ≤ t ∧ pt (R s) ∉ shed c p} with hA
    have hAc : IsClosed A := isClosed_Iic.inter hopen.isClosed_compl
    have h0 : (0 : ℝ≥0) ∈ A := ⟨zero_le, S.zero_notMem hp⟩
    have hb : BddAbove A := ⟨t, fun s h => h.1⟩
    have hm := hAc.csSup_mem ⟨0, h0⟩ hb
    set a := sSup A
    have hat : a < t := lt_of_le_of_ne hm.1 fun h => hm.2 (h ▸ ht)
    have hsub : Ioc a t ⊆ {s : ℝ≥0 | pt (R s) ∈ shed c p} := fun s hs' => by
      by_contra hn
      exact absurd (le_csSup hb ⟨hs'.2, hn⟩) (not_le.2 hs'.1)
    have hac : a ∈ closure {s : ℝ≥0 | pt (R s) ∈ shed c p} := by
      refine closure_mono (Ioo_subset_Ioc_self.trans hsub) ?_
      rw [closure_Ioo hat.ne]; exact left_mem_Icc.2 hat.le
    rcases S.edge_time hT (shed_edge hp (hcl a hac) hm.2) with h | h
    · exact absurd (h ▸ hat) (not_lt.2 hle)
    · have h1 : (a : ℝ≥0∞) < l := (ENNReal.coe_lt_coe.2 (hat.trans_le hle)).trans hT.lt
      exact h1.ne h
  · by_contra hle
    push Not at hle
    set A : Set ℝ≥0 := {s | t ≤ s ∧ pt (R s) ∉ shed c p} with hA
    have hAc : IsClosed A := isClosed_Ici.inter hopen.isClosed_compl
    have hlt : ∀ s : ℝ≥0, t < s → ¬ (pt (R s) = p.entry ∨ pt (R s) = p.exit) := fun s hs' h => by
      have h2 : l < s := hle.trans_lt (ENNReal.coe_lt_coe.2 hs')
      rcases S.edge_time hT h with h1 | h1
      · rw [h1] at h2; exact absurd h2 (not_lt.2 hT.lt.le)
      · exact h2.ne h1.symm
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · have hin : ∀ s : ℝ≥0, t ≤ s → pt (R s) ∈ shed c p := fun s hs' => by
        by_contra hn
        exact (hAe ▸ (show s ∈ A from ⟨hs', hn⟩) : s ∈ (∅ : Set ℝ≥0))
      have hlim : Tendsto (fun s => pt (R s)) atTop (𝓝 pole) :=
        OnePoint.tendsto_coe_infty.comp (by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_norm_atTop_iff_cobounded.1 S.hR.2.2.2)
      have hmem : pole ∈ closure (onSphere p.dom) := S.shed_closure hp
        (mem_closure_of_tendsto hlim ((eventually_ge_atTop t).mono hin))
      rcases shed_edge hp hmem hpole with h | h
      · exact pt_ne _ (hT.entry.symm.trans h.symm)
      · lift l to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hle
        exact pt_ne _ ((hT.exit l rfl).symm.trans h.symm)
    · have hb : BddBelow A := ⟨t, fun s h => h.1⟩
      have hm := hAc.csInf_mem hAne hb
      set a := sInf A
      have hat : t < a := lt_of_le_of_ne hm.1 fun h => hm.2 (h ▸ ht)
      have hsub : Ico t a ⊆ {s : ℝ≥0 | pt (R s) ∈ shed c p} := fun s hs' => by
        by_contra hn
        exact absurd (csInf_le hb ⟨hs'.1, hn⟩) (not_le.2 hs'.2)
      have hac : a ∈ closure {s : ℝ≥0 | pt (R s) ∈ shed c p} := by
        refine closure_mono (Ioo_subset_Ico_self.trans hsub) ?_
        rw [closure_Ioo hat.ne]; exact right_mem_Icc.2 hat.le
      exact hlt a hat (shed_edge hp (hcl a hac) hm.2)

end Pair

end IGBlueprint.Lib.ExtYu
