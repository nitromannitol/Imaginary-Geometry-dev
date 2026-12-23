import IGBlueprint.Lib.N38_1FinSng

/-!
# Node 38.1: the refinement at the cut point `-1`

`cutStep`: given the arc, both parts are filling chords in charts, so they satisfy the counts of level `m`. A point on both
parts is on the boundary of both sides. A point of the old boundary on both parts is an end of the arc, and each part
visits it once. Given the past, the future visits each of the finitely many double points of the past only once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_1Fin (parts Meet)
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N19_1Rep (ccl maps_chart inChart_comp ae_inChart)
open IGBlueprint.Lib.N19_3Fin (arcLaw Nice nice_comp nice_cont strip_post turnT mob_turnT turnT_zero turnT_pole
  turnT_mark law_two)

attribute [-instance] curveTopology

variable {K ε : ℝ} {m : ℕ} {w u : Word} {f g h G : SphereMap} {U V : Region} {x y z ζ : Sph} {p q : Curve}

local notation "cl" => closure (half : Set Sph)

/-! ### Charts -/

/-- The boundary, the closure and the domain in a chart. -/
theorem frontier_strip (hf : StripChart f U x y) :
    frontier U = f '' frontier half ∧ closure U = f '' cl ∧ U = f '' half := by
  have e2 : U = f '' half := hf.1.1.1.2.2.1.image_eq.symm
  have e1 : closure U = f '' cl := by
    refine subset_antisymm ?_ (N19_2.image_closure_subset hf)
    have h : IsClosed (f '' cl) := (ccl.image_of_continuousOn hf.1.1.2).isClosed
    refine closure_minimal ?_ h
    conv_lhs => rw [e2]
    exact image_mono subset_closure
  refine ⟨?_, e1, e2⟩
  have h1 : IsOpen half := N1_1.isOpen_half
  rw [h1.frontier_eq, (hf.1.1.1.2.1.1).frontier_eq, e1]
  conv_lhs => rw [e2]
  exact (hf.2.image_sdiff_subset subset_closure).symm

theorem front_of (hf : StripChart f U x y) (h1 : z ∈ closure U) (h2 : z ∉ U) : z ∈ f '' frontier half := by
  rw [← (frontier_strip hf).1, hf.1.1.1.2.1.1.frontier_eq]; exact ⟨h1, h2⟩

theorem nice_inj (hg : Nice g) : InjOn g cl := by
  obtain ⟨U, x, y, hU, h | h⟩ := hg
  · exact h.2
  · intro a ha b hb he
    have e : ∀ z, (g ∘ mirror) (mirror z) = g z := fun z => congrArg g (N1_1.mirror_mirror z)
    have h1 := h.2 (N19_1Rep.mirror_maps ha) (N19_1Rep.mirror_maps hb) (by rw [e, e]; exact he)
    rw [← N1_1.mirror_mirror a, h1, N1_1.mirror_mirror]

/-- **A point off the domain is visited at most once.** -/
theorem single_any (hS : SingleStep) (hK : 8 ≤ K) (hf : StripChart f U x y) (hu : u.filling K)
    (hl : u.nonneg) (hz : ζ ∉ U) : ∀ᵐ c ∂inChart f (chordal K u), ¬ Many c 2 ζ := by
  have hK0 : 0 < K := by linarith
  by_cases h1 : ζ ∈ closure U
  · obtain ⟨ξ, h2, rfl⟩ := front_of hf h1 hz
    exact single_chart hK0 hu.1.1 hf.1.1.2 hf.2 (frontier_subset_closure h2) (hS K hK u hu hl ξ h2)
  · have h2 := N17_2Big.ae_trace_in hf.1.1.2 isClosed_closure
      (fun z hz => N19_2.image_closure_subset hf ⟨z, hz, rfl⟩) (N3_2.ae_trace hK0 hu.1.1)
    filter_upwards [h2] with c hc ⟨δ, _, hv⟩
    exact h1 (hc (vis_trace hv (by omega)))

/-- The level `m` for a part of the path. -/
theorem level_part (hL : Level K ε m) (hK : 0 < K) (hf : StripChart f U x y) (hU : U ⊆ half) (hu : u.filling K)
    (hl : u.nonneg) (hG : ContinuousOn G cl) (hn : Nice (G ∘ f)) :
    ∀ᵐ c ∂inChart f (chordal K u), Moves (mapK G c) (ε / 32) m ∨ Good ε ((G ∘ f) '' frontier half) (mapK G c) := by
  have ht := N3_2.ae_trace hK hu.1.1
  have hm := maps_chart hf hU
  have h1 := hL u hu hl _ hn
  rw [← inChart_comp ht hf.1.1.2 hm hG, N17_2Layout.inChart_eq (ae_inChart ht hf.1.1.2 hm)] at h1
  exact ae_of_ae_map (measurable_mapK hG).aemeasurable h1

theorem isClosed_two (ε : ℝ) {B : Set Sph} (hB : IsClosed B) :
    IsClosed {x : Curve × Curve | ∃ z, z ∈ B ∧ Vis x.1 ε 2 z ∧ Vis x.2 ε 2 z} := by
  refine isClosed_ex (S := {x : (Curve × Curve) × Sph | x.2 ∈ B ∧ Vis x.1.1 ε 2 x.2 ∧ Vis x.1.2 ε 2 x.2}) ?_
  have h1 := (isClosed_vis ε 2).preimage (by fun_prop : Continuous fun x : (Curve × Curve) × Sph => (x.1.1, x.2))
  have h2 := (isClosed_vis ε 2).preimage (by fun_prop : Continuous fun x : (Curve × Curve) × Sph => (x.1.2, x.2))
  exact (hB.preimage continuous_snd).inter (h1.inter h2)

/-- **The double points of the past are visited once by the future.** -/
theorem no_common (hG : ContinuousOn G cl) {B : Set Sph} (hB : IsClosed B) {μ ν : Measure Curve}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z ∈ B, ∀ᵐ q ∂ν, ¬ Vis (mapK G q) ε 2 z) :
    ∀ᵐ x ∂μ.prod ν, Good ε B (mapK G x.1) → ∀ z ∈ B, ¬ (Vis (mapK G x.1) ε 2 z ∧ Vis (mapK G x.2) ε 2 z) := by
  have hm := measurable_mapK hG
  have hM : MeasurableSet {x : Curve × Curve | Good ε B (mapK G x.1) →
      ∀ z ∈ B, ¬ (Vis (mapK G x.1) ε 2 z ∧ Vis (mapK G x.2) ε 2 z)} := by
    have h1 : MeasurableSet {x : Curve × Curve | Good ε B (mapK G x.1)} :=
      (hm.comp measurable_fst) (measurable_good ε hB)
    have h2 : MeasurableSet {x : Curve × Curve | ∃ z, z ∈ B ∧ Vis (mapK G x.1) ε 2 z ∧ Vis (mapK G x.2) ε 2 z} :=
      ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd)) (isClosed_two ε hB).measurableSet
    convert h1.compl.union h2.compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, not_exists, not_and]
    tauto
  refine (Measure.ae_prod_iff_ae_ae hM).2 (Eventually.of_forall fun p => ?_)
  by_cases hp : Good ε B (mapK G p)
  · have h1 : ∀ᵐ q ∂ν, ∀ z ∈ {z | z ∈ B ∧ Vis (mapK G p) ε 2 z}, ¬ Vis (mapK G q) ε 2 z :=
      (ae_ball_iff hp.edgeFin.countable).2 fun z hz => h z hz.1
    filter_upwards [h1] with q hq _ z hz hv
    exact hq z ⟨hz, hv.1⟩ hv.2
  · exact Eventually.of_forall fun q h => absurd h hp

/-- **The counts for one arc.** -/
theorem glue_good (hG : ContinuousOn G cl) (hGi : InjOn G cl) {a : Curve} {y₀ : ℝ} {h h' : SphereMap} {V V' : Region}
    {u u' : Word} (hc : Cell K a y₀ h h' V V' u u') (hf : Fits a V V' p q) {B : Set Sph}
    (hB : ∀ ζ ∈ cl, G ζ ∈ B → ζ ∈ frontier half)
    (h1 : Good ε ((G ∘ h) '' frontier half) (p.map G)) (h2 : Good ε ((G ∘ h') '' frontier half) (q.map G))
    (h3 : ∀ z ∈ (G ∘ h) '' frontier half, ¬ (Vis (p.map G) ε 2 z ∧ Vis (q.map G) ε 2 z))
    (h4 : ∀ ζ ∈ ({pt 0, realPt y₀} : Set Sph), ¬ Vis (p.map G) ε 2 (G ζ) ∧ ¬ Vis (q.map G) ε 2 (G ζ)) :
    Good ε B ((p.map G).join (q.map G)) := by
  have cV : closure V ⊆ cl := closure_mono hc.sub
  have cV' : closure V' ⊆ cl := closure_mono hc.sub'
  have tp : (p.map G).trace = G '' p.trace := N6_4Fin.trace_map_on ccl hf.meet.inP hG
  have tq : (q.map G).trace = G '' q.trace := N6_4Fin.trace_map_on ccl hf.meet.inQ hG
  have oV := hc.strip.1.1.1.2.1.1
  have oV' := hc.strip'.1.1.1.2.1.1
  have hab : (p.map G).finish = (q.map G).start := by
    rw [N6_4Fin.finish_map_on hf.meet.inP hG, N6_4Fin.start_map_on hf.meet.inQ hG, hf.meet.finish, hf.meet.start]
  have both : ∀ z ∈ (p.map G).trace, z ∈ (q.map G).trace → ∃ ζ ∈ p.trace, ζ ∈ q.trace ∧ G ζ = z := by
    rw [tp, tq]
    rintro _ ⟨ζ, k1, rfl⟩ ⟨ζ', k2, he⟩
    obtain rfl := hGi (hf.meet.inQ k2) (hf.meet.inP k1) he
    exact ⟨ζ', k1, k2, rfl⟩
  have e1 : ∀ ζ ∈ closure V, ζ ∉ V → G ζ ∈ (G ∘ h) '' frontier half := fun ζ k1 k2 => by
    rw [image_comp]; exact mem_image_of_mem G (front_of hc.strip k1 k2)
  have e2 : ∀ ζ ∈ closure V', ζ ∉ V' → G ζ ∈ (G ∘ h') '' frontier half := fun ζ k1 k2 => by
    rw [image_comp]; exact mem_image_of_mem G (front_of hc.strip' k1 k2)
  have fr : ∀ {ζ : Sph}, ζ ∈ frontier half → ζ ∉ half := fun h => N19_1Rep.frontier_not_half h
  refine good_join (Z := G '' {pt 0, realPt y₀}) hab h1 h2 (fun z z1 z2 => ?_) (fun z hz z1 => ?_) (fun z hz z1 => ?_)
    ((toFinite _).image G) (fun z hz z1 z2 => ?_) ?_ fun z z1 _ => h3 z z1
  · obtain ⟨ζ, k1, k2, rfl⟩ := both z z1 z2
    exact ⟨e1 ζ (hf.inP k1) fun h => (hc.disj.closure_right oV).le_bot ⟨h, hf.inQ k2⟩,
      e2 ζ (hf.inQ k2) fun h => (hc.disj.closure_left oV').le_bot ⟨hf.inP k1, h⟩⟩
  · rw [tp] at z1
    obtain ⟨ζ, k1, rfl⟩ := z1
    exact e1 ζ (hf.inP k1) fun h => fr (hB ζ (hf.meet.inP k1) hz) (hc.sub h)
  · rw [tq] at z1
    obtain ⟨ζ, k1, rfl⟩ := z1
    exact e2 ζ (hf.inQ k1) fun h => fr (hB ζ (hf.meet.inQ k1) hz) (hc.sub' h)
  · obtain ⟨ζ, k1, k2, rfl⟩ := both z z1 z2
    refine mem_image_of_mem G ?_
    rcases N17_2Far.frontier_half_cases (hB ζ (hf.meet.inP k1) hz) with rfl | ⟨r, rfl⟩
    · exact absurd k2 hf.pole
    · rcases hc.real r (hf.inP k1) (hf.inQ k2) with rfl | rfl
      · left; simp
      · right; rfl
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact h4 ζ hζ

/-- The points of the cut and their images. -/
structure Turn (g G : SphereMap) : Prop where
  cont : ContinuousOn G cl
  inj : InjOn G cl
  edge : ∀ ζ ∈ cl, G ζ ∈ g '' frontier half → ζ ∈ frontier half
  nice : ∀ {f : SphereMap} {V : Region} {p q : Sph}, StripChart f V p q → V ⊆ half → Nice (G ∘ f)

theorem turn_of (hg : Nice g) : Turn g (g ∘ turnT) := by
  have hgi := nice_inj hg
  refine ⟨(nice_cont hg).comp mob_turnT.cont.continuousOn mob_turnT.closed,
    hgi.comp mob_turnT.bij.1.injOn mob_turnT.closed, ?_, fun {f V p q} hf hV => ?_⟩
  · rintro ζ hζ ⟨ξ, k1, k2⟩
    have k3 := hgi (frontier_subset_closure k1) (mob_turnT.closed hζ) k2
    rw [N19_1Rep.hopen.frontier_eq]
    exact ⟨hζ, fun h => N19_1Rep.frontier_not_half (k3 ▸ k1) (mob_turnT.half.mapsTo h)⟩
  · obtain ⟨h1, h2⟩ := strip_post mob_turnT hf hV
    have h3 : Nice (g ∘ (turnT ∘ f)) := nice_comp hg h1 h2
    exact h3

/-- One more movement, or the counts, for one arc and one pair of paths. -/
theorem pair_step (hε : 0 < ε) (hT : Turn g G) {a : Curve} {y₀ : ℝ} {h h' : SphereMap} {V V' : Region}
    {u u' : Word} (hc : Cell K a y₀ h h' V V' u u') (hf : Fits a V V' p q)
    (f0 : ε / 32 ≤ sdist (G pole) (G (pt 0))) (f1 : ε / 32 ≤ sdist (G (pt 0)) (G (realPt (-1))))
    (y2 : ∀ ζ ∈ ({pt 0, realPt y₀} : Set Sph), ¬ Many p 2 ζ) (y3 : ∀ ζ ∈ ({pt 0, realPt y₀} : Set Sph), ¬ Many q 2 ζ)
    (y4 : Good ε ((G ∘ h) '' frontier half) (mapK G p) →
      ∀ z ∈ (G ∘ h) '' frontier half, ¬ (Vis (mapK G p) ε 2 z ∧ Vis (mapK G q) ε 2 z))
    (y5 : Moves (mapK G p) (ε / 32) m ∨ Good ε ((G ∘ h) '' frontier half) (mapK G p))
    (y6 : Moves (mapK G q) (ε / 32) m ∨ Good ε ((G ∘ h') '' frontier half) (mapK G q)) :
    Moves (mapK G (p.join q)) (ε / 32) (m + 1) ∨ Good ε (g '' frontier half) (mapK G (p.join q)) := by
  have hG := hT.cont
  have M := hf.meet
  have hab : p.finish = q.start := M.finish.trans M.start.symm
  have k1 : (p.join q).trace ⊆ cl := by rw [N7_3Fin.trace_join hab]; exact union_subset M.inP M.inQ
  rw [mapK_of M.inP] at y4 y5
  rw [mapK_of M.inQ] at y4 y6
  rw [mapK_of k1, N8_2Fin.map_join' hab M.inP M.inQ hG]
  have hab' : (p.map G).finish = (q.map G).start := by
    rw [N6_4Fin.finish_map_on M.inP hG, N6_4Fin.start_map_on M.inQ hG, hab]
  have mv : Moves (p.map G) (ε / 32) m ∨ Moves (q.map G) (ε / 32) m →
      Moves ((p.map G).join (q.map G)) (ε / 32) (m + 1) := by
    refine moves_join hab' ?_ ?_
    · rw [N6_4Fin.start_map_on M.inP hG, N6_4Fin.finish_map_on M.inP hG, M.first, M.finish]; exact f0
    · rw [N6_4Fin.start_map_on M.inQ hG, N6_4Fin.finish_map_on M.inQ hG, M.start, M.last]; exact f1
  rcases y5 with y5 | y5
  · exact Or.inl (mv (Or.inl y5))
  rcases y6 with y6 | y6
  · exact Or.inl (mv (Or.inr y6))
  have z0 : ∀ ζ ∈ ({pt 0, realPt y₀} : Set Sph), ζ ∈ cl := by
    rintro ζ (rfl | rfl)
    · exact N17_2Chart.pt_zero_mem
    · exact N9_8.realPt_mem_closure_half y₀
  exact Or.inr (glue_good hG hT.inj hc hf hT.edge y5 y6 (y4 y5) fun ζ hζ =>
    ⟨fun k => y2 ζ hζ ((chartStep G p hG hT.inj M.inP ζ (z0 ζ hζ) 2).1 ⟨ε, hε, k⟩),
      fun k => y3 ζ hζ ((chartStep G q hG hT.inj M.inQ ζ (z0 ζ hζ) 2).1 ⟨ε, hε, k⟩)⟩)

/-- **The refinement for one arc.** -/
theorem arc_step (hS : SingleStep) (hK : 8 ≤ K) (hε : 0 < ε) (hL : Level K ε m) (hT : Turn g G) {a : Curve} {y₀ : ℝ}
    {h h' : SphereMap} {V V' : Region} {u u' : Word} (hc : Cell K a y₀ h h' V V' u u')
    (f0 : ε / 32 ≤ sdist (G pole) (G (pt 0))) (f1 : ε / 32 ≤ sdist (G (pt 0)) (G (realPt (-1))))
    (hF : ∀ᵐ z ∂(inChart h (chordal K u)).prod (inChart h' (chordal K u')), Fits a V V' z.1 z.2) :
    ∀ᵐ z ∂(inChart h (chordal K u)).prod (inChart h' (chordal K u')),
      Moves (mapK G (z.1.join z.2)) (ε / 32) (m + 1) ∨ Good ε (g '' frontier half) (mapK G (z.1.join z.2)) := by
  have hK0 : 0 < K := by linarith
  have hG := hT.cont
  have i1 := prob_in hK0 hc.fill.1.1 hc.strip.1.1.2
  have i2 := prob_in hK0 hc.fill'.1.1 hc.strip'.1.1.2
  have hsub := ae_inChart (N3_2.ae_trace hK0 hc.fill'.1.1) hc.strip'.1.1.2 (maps_chart hc.strip' hc.sub')
  have oV' := hc.strip'.1.1.1.2.1.1
  -- the ends of the arc
  have z1 : ∀ ζ ∈ ({pt 0, realPt y₀} : Set Sph), ζ ∉ half := by
    rintro ζ (rfl | rfl)
    · exact N19_1Rep.frontier_not_half (N19_1Rep.hopen.frontier_eq ▸ N4_5B.realPt_mem_frontier 0)
    · exact N7_3Fin.realPt_not_half y₀
  have z2 : ∀ᵐ c ∂inChart h (chordal K u), ∀ ζ ∈ ({pt 0, realPt y₀} : Set Sph), ¬ Many c 2 ζ :=
    (ae_ball_iff (toFinite _).countable).2 fun ζ hζ =>
      single_any hS hK hc.strip hc.fill hc.pos fun h => z1 ζ hζ (hc.sub h)
  have z3 : ∀ᵐ c ∂inChart h' (chordal K u'), ∀ ζ ∈ ({pt 0, realPt y₀} : Set Sph), ¬ Many c 2 ζ :=
    (ae_ball_iff (toFinite _).countable).2 fun ζ hζ =>
      single_any hS hK hc.strip' hc.fill' hc.pos' fun h => z1 ζ hζ (hc.sub' h)
  -- the double points of the past
  have hBp : IsClosed ((G ∘ h) '' frontier half) :=
    ((ccl.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
      ((nice_cont (hT.nice hc.strip hc.sub)).mono frontier_subset_closure)).isClosed
  have z4 : ∀ z ∈ (G ∘ h) '' frontier half, ∀ᵐ q ∂inChart h' (chordal K u'), ¬ Vis (mapK G q) ε 2 z := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have k1 : h ξ ∈ frontier V := by rw [(frontier_strip hc.strip).1]; exact mem_image_of_mem h hξ
    have k2 : h ξ ∉ V' := fun k => (hc.disj.closure_left oV').le_bot ⟨frontier_subset_closure k1, k⟩
    filter_upwards [single_any hS hK hc.strip' hc.fill' hc.pos' k2, hsub] with q k3 k4 k5
    rw [mapK_of k4] at k5
    exact k3 ((chartStep G q hG hT.inj k4 _ (closure_mono hc.sub (frontier_subset_closure k1)) 2).1 ⟨ε, hε, k5⟩)
  have q1 : Measure.QuasiMeasurePreserving Prod.fst ((inChart h (chordal K u)).prod (inChart h' (chordal K u')))
    (inChart h (chordal K u)) := Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving Prod.snd ((inChart h (chordal K u)).prod (inChart h' (chordal K u')))
    (inChart h' (chordal K u')) := Measure.quasiMeasurePreserving_snd
  filter_upwards [hF, q1.ae z2, q2.ae z3, no_common hG hBp z4,
    q1.ae (level_part hL hK0 hc.strip hc.sub hc.fill hc.pos hG (hT.nice hc.strip hc.sub)),
    q2.ae (level_part hL hK0 hc.strip' hc.sub' hc.fill' hc.pos' hG (hT.nice hc.strip' hc.sub'))]
    with z hf y2 y3 y4 y5 y6
  exact pair_step hε hT hc hf f0 f1 y2 y3 y4 y5 y6

/-- **The refinement at the cut point `-1`.** -/
theorem cutStep : CutStep := by
  intro hS K hK ε hε m hL w hw hl g hg f0 f1
  have hgc := nice_cont hg
  have hT := turn_of hg
  have hBc : IsClosed (g '' frontier half) :=
    ((ccl.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
      (hgc.mono frontier_subset_closure)).isClosed
  have hM : MeasurableSet {c | Moves c (ε / 32) (m + 1) ∨ Good ε (g '' frontier half) c} :=
    (N17_2Moves.isClosed_moves _ _).measurableSet.union (measurable_good ε hBc)
  have hΦ : Measurable fun z : Curve × Curve => mapK (g ∘ turnT) (z.1.join z.2) :=
    (measurable_mapK hT.cont).comp CurveMeas.measurable_join
  obtain ⟨κ, hκ, hm, h1, h2⟩ := cut_data hK hw hl
  rw [law_two (by linarith) hw (N19_1Rep.joint_law hK hw).1 hgc, ← h1]
  refine (ae_map_iff hΦ.aemeasurable hM).2 ((ae_map_iff measurable_snd.aemeasurable (hΦ hM)).2 ?_)
  refine Measure.ae_compProd_of_ae_ae (measurable_snd (hΦ hM)) ?_
  filter_upwards [h2] with a ⟨y, h, h', V, V', u, u', hc, he, hF⟩
  rw [he] at hF ⊢
  refine arc_step hS hK hε hL hT hc ?_ ?_ hF
  · show _ ≤ sdist (g (turnT pole)) (g (turnT (pt 0)))
    rw [turnT_zero, turnT_pole, CurveBorel.sdist_comm]; exact f0
  · show _ ≤ sdist (g (turnT (pt 0))) (g (turnT (realPt (-1))))
    rw [turnT_zero, turnT_mark]; exact f1

end IGBlueprint.Lib.N38_1Fin
