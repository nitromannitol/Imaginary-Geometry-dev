import IGBlueprint.Lib.N77_3FinHld
import IGBlueprint.Lib.N77_3FinThr

/-!
# Node 77.3: a path on the ribbon stays in the good part

`Way f U c`: a path in the closed half-plane from `0` which visits `U` for the first time at its end, in the chart `f`. If its open
trace runs over the inner part of the ribbon and the frontier of the outer part, then every point of it is the image of a point of the half-plane
or of a flank point of the chart of the ribbon (`cover`). Then the frontier, or the free flanks, may be replaced by the closed set `closure B.inner \ B.outer`
(`flank_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_inj finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => Icc (0 : ℝ) 1

variable {φ f : SphereMap} {G U : Region} {B : Ribbon} {c : Curve}

/-- Every point of the path on the line is a limit of points of the path in the half-plane. -/
def Den (c : Curve) : Prop := ∀ p ∈ c.trace, p ∉ half → p ≠ pole → p ∈ closure (c.trace ∩ half)

/-- A path from `0` which is stopped at its first visit of `U`, in the chart `f`. -/
structure Way (f : SphereMap) (U : Region) (c : Curve) : Prop where
  sub : c.trace ⊆ closure half
  st : c.start = pt 0
  den : Den c
  fin : f c.finish ∈ U
  bef : ∀ t ∈ Ico (0 : ℝ) 1, f (c.run t) ∉ U

theorem run_mem {t : ℝ} (ht : t ∈ 𝕀) : c.run t ∈ c.trace := ⟨t, ht, rfl⟩

/-- The interior points are over the ribbon or over the set `E`. -/
def Hop (B : Ribbon) (E : Region) (f : SphereMap) (c : Curve) : Prop := ∀ t ∈ Ioo (0 : ℝ) 1, f (c.run t) ∈ B.inner ∪ E

/-- The end of the ribbon is a limit of inner points. -/
theorem exit_mem (hB : B.valid) : B.exit ∈ closure B.inner := by
  rw [← hB.2.2.2.2.2.2.1]
  refine closure_mono hB.2.2.2.2.2.2.2 ?_
  refine image_closure_subset_closure_image (N17_2Window.continuous_run B.model) (mem_image_of_mem _ ?_)
  rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩

namespace Hold

/-- A boundary point over the closure of the inner part is a flank point. -/
theorem flk_of (H : Hold B f G φ) {y : Sph} (hy : y ∈ closure half) (hn : y ∉ half) (h : B.chart y ∈ closure B.inner) :
    y ∈ Flk B := by
  refine ⟨hy, hn, ?_⟩
  by_contra h1
  exact ext_out H.val.1.1 hy hn (H.val.2.2.1 ⟨h, h1⟩)

theorem fin_not (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) : c.finish ∉ half := fun h =>
  disjoint_left.1 hU hW.fin (H.ext.1.2.2.1.mapsTo h)

/-- The interior times of the points in the half-plane. -/
theorem up_time (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) {t : ℝ} (ht : t ∈ 𝕀) (h : c.run t ∈ half) :
    t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne ht.1 fun e => pt0_not ?_, lt_of_le_of_ne ht.2 fun e => H.fin_not hU hW ?_⟩
  · rw [← hW.st]; show c.run 0 ∈ half; rw [e]; exact h
  · show c.run 1 ∈ half; rw [← e]; exact h

/-- A point of the path on the line, near which nothing is missing, is over the closure of the inner part. -/
theorem lim_of (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) (hh : Hop B (frontier B.outer) f c) {p : Sph}
    (hp : p ∈ c.trace) (hn : p ∉ half) (hpp : p ≠ pole) (h : ∀ᶠ x in 𝓝 p, x ∈ half → f x ∈ B.outer) :
    f p ∈ closure B.inner := by
  obtain ⟨O, hO1, hO, hpO⟩ := _root_.eventually_nhds_iff.1 h
  have h1 : p ∈ closure (c.trace ∩ half ∩ O) := by
    rw [inter_comm]; exact hO.inter_closure ⟨hpO, hW.den p hp hn hpp⟩
  have h2 : ContinuousWithinAt f (c.trace ∩ half ∩ O) p := (H.ext.2 p (hW.sub hp)).mono fun x hx => hW.sub hx.1.1
  refine closure_mono ?_ (h2.mem_closure_image h1)
  rintro _ ⟨x, ⟨⟨⟨t, ht, rfl⟩, hx⟩, hxO⟩, rfl⟩
  rcases hh t (H.up_time hU hW ht hx) with h3 | h3
  · exact h3
  · rw [H.val.1.1.1.2.1.1.frontier_eq] at h3
    exact absurd (hO1 _ hxO hx) h3.2

theorem img_closed (H : Hold B f G φ) : IsClosed (φ '' closure half) :=
  (isClosed_closure.isCompact.image_of_continuousOn H.sem.cont).isClosed

/-- **The path before its end.** -/
theorem cover_in (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) (hh : Hop B (frontier B.outer) f c) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∃ y, (y ∈ half ∨ y ∈ Flk B ∧ B.chart y ∈ closure B.inner) ∧ φ y = c.run t := by
  have hrun := N17_2Window.continuous_run c
  have hc := hW.sub
  have h0 := hW.st
  have h0i : B.chart (pt 0) ∈ closure B.inner := by
    have h1 : B.model.start ∈ closure B.inner := by
      refine closure_mono H.val.2.2.2.2.2.2.2 (image_closure_subset_closure_image (N17_2Window.continuous_run B.model)
        (mem_image_of_mem _ ?_))
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    rwa [H.val.2.2.2.2.2.1, ← H.val.1.2.1] at h1
  set u : Set ℝ := {t | t < 1 ∧ ∃ y, (y ∈ half ∨ y ∈ Flk B ∧ B.chart y ∈ closure B.inner) ∧ φ y = c.run t} with hu
  have hneg : ∀ t : ℝ, t ≤ 0 → c.run t = pt 0 := fun t ht => by
    rw [← h0]
    rcases ht.eq_or_lt with h | h
    · rw [h]; rfl
    · show _ = c.run 0
      unfold Curve.run
      rw [dite_eq_right (fun h' => absurd h'.1 (not_le.2 h)), ite_eq_left h, dite_eq_left ⟨le_rfl, zero_le_one⟩]; rfl
  have hin : ∀ t : ℝ, t < 1 → c.run t ∈ closure half := fun t ht => by
    rcases le_or_gt t 0 with h | h
    · rw [hneg t h]; exact pt_zero_mem
    · exact hc (run_mem ⟨h.le, ht.le⟩)
  -- a point which is the image of a point of the closed half-plane
  have cl : ∀ t : ℝ, t < 1 → ∀ y ∈ closure half, φ y = c.run t → (y ∉ half → f (c.run t) ∈ closure B.inner) → t ∈ u := by
    intro t ht y hy e h
    by_cases hn : y ∈ half
    · exact ⟨ht, y, .inl hn, e⟩
    · have h1 := h hn
      rw [← e, H.fac y hy] at h1
      exact ⟨ht, y, .inr ⟨H.flk_of hy hn h1, h1⟩, e⟩
  have hopen : IsOpen u := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    obtain ⟨ht1, y, hy, e⟩ := ht
    rcases hy with hy | ⟨hy, -⟩
    · have h1 : c.run t ∈ half := e ▸ H.sem.up hy
      have h2 : ∀ᶠ x in 𝓝 (c.run t), x ∈ half ∧ f x ∈ B.outer := by
        refine Filter.Eventually.and (N17_2Far.isOpen_half.eventually_mem h1) ?_
        have h3 : ContinuousAt f (c.run t) := (H.ext.2.mono subset_closure).continuousAt (N17_2Far.isOpen_half.mem_nhds h1)
        refine h3.eventually (H.val.1.1.1.2.1.1.mem_nhds ?_)
        rw [← e, H.fac y (subset_closure hy)]; exact H.val.1.1.1.2.2.1.mapsTo hy
      filter_upwards [hrun.continuousAt.eventually h2, isOpen_Iio.mem_nhds ht1] with s hs hs1
      obtain ⟨z, hz, e'⟩ := H.back hs.1 hs.2
      exact ⟨hs1, z, .inl hz, e'⟩
    · have h1 := H.good hy
      have h2 := H.near y hy
      rw [e] at h1 h2
      rw [eventually_nhdsWithin_iff] at h2
      filter_upwards [hrun.continuousAt.eventually h2.eventually_nhds, hrun.continuousAt.eventually (good_near h1),
        isOpen_Iio.mem_nhds ht1] with s hs hs' hs1
      by_cases h3 : c.run s ∈ half
      · obtain ⟨z, hz, e'⟩ := H.back h3 (hs.self_of_nhds h3)
        exact ⟨hs1, z, .inl hz, e'⟩
      · have h4 := hs' (hin s hs1) h3
        have hne : (𝓝[half] (c.run s)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h4.1
        have h5 : c.run s ∈ closure (φ '' half) := mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) h4.2.2
        obtain ⟨z, hz, e'⟩ := H.img_closed.closure_subset_iff.2 (image_mono subset_closure) h5
        refine cl s hs1 z hz e' fun _ => ?_
        rcases le_or_gt s 0 with h6 | h6
        · rw [hneg s h6, ← H.zero, H.fac _ pt_zero_mem]; exact h0i
        by_cases h7 : c.run s = pole
        · rw [h7, ← H.top, H.fac _ pole_mem, H.val.1.2.2]; exact exit_mem H.val
        · exact H.lim_of hU hW hh (run_mem ⟨h6.le, le_of_lt hs1⟩) h3 h7 hs
  have hsub : Iio (1 : ℝ) ⊆ u := by
    refine isPreconnected_Iio.subset_of_closure_inter_subset hopen
      ⟨0, mem_Iio.2 zero_lt_one, zero_lt_one, pt 0, .inr ⟨H.fl0, h0i⟩, by rw [H.zero, hneg 0 le_rfl]⟩ ?_
    rintro t ⟨h1, h2⟩
    have h3 : c.run t ∈ closure (φ '' closure half) := by
      refine closure_mono ?_ (image_closure_subset_closure_image hrun (mem_image_of_mem _ h1))
      rintro _ ⟨s, ⟨-, y, hy, e⟩, rfl⟩
      exact ⟨y, hy.elim (fun h => subset_closure h) fun h => h.1.1, e⟩
    rw [H.img_closed.closure_eq] at h3
    obtain ⟨y, hy, e⟩ := h3
    refine cl t h2 y hy e fun _ => ?_
    have h4 : c.run t ∈ closure (c.run '' u) := image_closure_subset_closure_image hrun (mem_image_of_mem _ h1)
    have h5 : ContinuousWithinAt f (c.run '' u) (c.run t) := (H.ext.2 _ (hin t h2)).mono (by
      rintro _ ⟨s, hs, rfl⟩; exact hin s hs.1)
    refine closure_minimal ?_ isClosed_closure (h5.mem_closure_image h4)
    rintro _ ⟨_, ⟨s, ⟨hs1, z, hz, e'⟩, rfl⟩, rfl⟩
    rcases hz with hz | hz
    · have h6 : c.run s ∈ half := e' ▸ H.sem.up hz
      have h7 : 0 < s := not_le.1 fun h7 => pt0_not (hneg s h7 ▸ h6)
      have h8 : f (c.run s) ∈ B.outer := by
        rw [← e', H.fac z (subset_closure hz)]; exact H.val.1.1.1.2.2.1.mapsTo hz
      rcases hh s ⟨h7, hs1⟩ with h9 | h9
      · exact subset_closure h9
      · rw [H.val.1.1.1.2.1.1.frontier_eq] at h9; exact absurd h8 h9.2
    · rw [← e', H.fac z hz.1.1]; exact hz.2
  exact fun t ht => (hsub ht.2).2

/-- The points of the path in the half-plane are over the inner part. -/
theorem up_inner (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) (hh : Hop B (frontier B.outer) f c)
    {t : ℝ} (ht : t ∈ 𝕀) (h : c.run t ∈ half) : f (c.run t) ∈ B.inner := by
  have ht0 := H.up_time hU hW ht h
  rcases hh t ht0 with h1 | h1
  · exact h1
  · obtain ⟨y, hy, e⟩ := H.cover_in hU hW hh t ⟨ht0.1.le, ht0.2⟩
    rcases hy with hy | hy
    · have h2 : f (c.run t) ∈ B.outer := by
        rw [← e, H.fac y (subset_closure hy)]; exact H.val.1.1.1.2.2.1.mapsTo hy
      rw [H.val.1.1.1.2.1.1.frontier_eq] at h1
      exact absurd h2 h1.2
    · exact absurd (e ▸ h) (H.good hy.1).2.1

/-- The points of the path on the line are over the closure of the inner part. -/
theorem lim_inner (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) (hh : Hop B (frontier B.outer) f c) {p : Sph}
    (hp : p ∈ c.trace) (hn : p ∉ half) (hpp : p ≠ pole) : f p ∈ closure B.inner := by
  have h1 := hW.den p hp hn hpp
  have h2 : ContinuousWithinAt f (c.trace ∩ half) p := (H.ext.2 p (hW.sub hp)).mono fun x hx => hW.sub hx.1
  refine closure_mono ?_ (h2.mem_closure_image h1)
  rintro _ ⟨x, ⟨⟨t, ht, rfl⟩, hx⟩, rfl⟩
  exact H.up_inner hU hW hh ht hx

/-- **The path stays in the good part.** -/
theorem cover (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) (hh : Hop B (frontier B.outer) f c) :
    ∀ p ∈ c.trace, ∃ y, (y ∈ half ∨ y ∈ Flk B) ∧ φ y = p := by
  have hin := H.cover_in hU hW hh
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with h1 | rfl
  · obtain ⟨y, hy, e⟩ := hin t ⟨ht.1, h1⟩
    exact ⟨y, hy.imp id fun h => h.1, e⟩
  by_cases hp : c.finish = pole
  · exact ⟨pole, .inr H.flp, by rw [H.top]; exact hp.symm⟩
  have h2 : c.run 1 ∈ φ '' closure half := by
    have h3 : c.run 1 ∈ closure (c.run '' Ico 0 1) := by
      refine image_closure_subset_closure_image (N17_2Window.continuous_run c) (mem_image_of_mem _ ?_)
      rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    refine H.img_closed.closure_subset_iff.2 ?_ h3
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, hy, e⟩ := hin s hs
    exact ⟨y, hy.elim (fun h => subset_closure h) fun h => h.1.1, e⟩
  obtain ⟨y, hy, e⟩ := h2
  have h4 := H.fin_not hU hW
  have hyn : y ∉ half := fun h => h4 (by show c.run 1 ∈ half; rw [← e]; exact H.sem.up h)
  refine ⟨y, .inr (H.flk_of hy hyn ?_), e⟩
  rw [← H.fac y hy, e]; exact H.lim_inner hU hW hh ⟨1, ht, rfl⟩ h4 hp

/-- The points of the closed half-plane over the path. -/
theorem cover_pre (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) (hh : Hop B (frontier B.outer) f c) :
    closure half ∩ φ ⁻¹' c.trace ⊆ half ∪ Flk B := by
  rintro y ⟨hy, hy'⟩
  obtain ⟨z, hz, e⟩ := H.cover hU hW hh _ hy'
  rcases hz with hz | hz
  · by_cases hn : y ∈ half
    · exact .inl hn
    · exact absurd ⟨z, hz, e⟩ (H.out hy hn)
  · rw [H.fibre (H.good hz) hz.1 hy e.symm]; exact .inr hz

/-- **The frontier and the closed set of the flanks give the same paths.** -/
theorem flank_iff (H : Hold B f G φ) (hU : Disjoint U G) (hW : Way f U c) :
    Hop B (frontier B.outer) f c ↔ Hop B (closure B.inner \ B.outer) f c := by
  constructor
  · intro hh t ht
    have ht' : t ∈ 𝕀 := ⟨ht.1.le, ht.2.le⟩
    by_cases hn : c.run t ∈ half
    · exact .inl (H.up_inner hU hW hh ht' hn)
    obtain ⟨y, hy, e⟩ := H.cover hU hW hh _ (run_mem ht')
    have hyF : y ∈ Flk B := hy.elim (fun h => absurd (e ▸ H.sem.up h) hn) id
    refine .inr ⟨?_, by rw [← e, H.fac y hyF.1]; exact ext_out H.val.1.1 hyF.1 hyF.2.1⟩
    by_cases hp : c.run t = pole
    · rw [hp, ← H.top, H.fac _ pole_mem, H.val.1.2.2]; exact exit_mem H.val
    · exact H.lim_inner hU hW hh (run_mem ht') hn hp
  · intro hh t ht
    refine (hh t ht).imp id fun h => ?_
    rw [H.val.1.1.1.2.1.1.frontier_eq]
    exact ⟨closure_mono H.val.2.1 h.1, h.2⟩

end Hold

/-- **The event of the clause**, with the set `E` in the place of the free flanks. -/
def EvE (B : Ribbon) (U I E : Region) : Set Curve := {A | A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ E ∧ trueLanding U I A}

/-- The event, read on the path before the chart. -/
theorem ev_hop (hf : ContinuousOn f c.trace) (hW : Way f U c) {I E : Region} (hE : B.entry ∈ E) (h0 : f (pt 0) = B.entry) :
    c.map f ∈ EvE B U I E ↔ Hop B E f c ∧ f c.finish ∈ I ∧ I ⊆ U := by
  obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := map_clock hf
  have hφ0 : φ 0 = 0 := by
    obtain ⟨s, hs, e⟩ := h4 0 ⟨le_rfl, zero_le_one⟩
    exact le_antisymm (e ▸ h1 ⟨le_rfl, zero_le_one⟩ hs hs.1) (h2 ⟨le_rfl, zero_le_one⟩).1
  have hfin : (c.map f).finish = f c.finish := by
    have := h5 1 ⟨zero_le_one, le_rfl⟩; rwa [h3] at this
  have hst : (c.map f).start = B.entry := by
    have := h5 0 ⟨le_rfl, zero_le_one⟩
    rw [hφ0] at this
    rw [← h0, ← hW.st]; exact this
  have hlt : ∀ s ∈ Ico (0 : ℝ) 1, φ s < 1 := fun s hs => lt_of_le_of_ne (h2 ⟨hs.1, hs.2.le⟩).2 fun e => hW.bef s hs (by
    rw [← h5 s ⟨hs.1, hs.2.le⟩, e]
    show (c.map f).finish ∈ U
    rw [hfin]; exact hW.fin)
  have hT : (c.map f).firstTime U = 1 := by
    refine le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 (le_csInf ⟨1, mem_insert _ _⟩ fun t ht => ?_)
    rcases ht with rfl | ⟨ht, htU⟩
    · exact le_rfl
    · obtain ⟨s, hs, rfl⟩ := h4 t ht
      rw [h5 s hs] at htU
      have : s = 1 := le_antisymm hs.2 (not_lt.1 fun h => hW.bef s ⟨hs.1, h⟩ htU)
      rw [this, h3]
  constructor
  · rintro ⟨-, h6, h7, h8, -⟩
    refine ⟨fun t ht => ?_, by rw [← hfin]; exact h7, h8⟩
    have ht' : t ∈ 𝕀 := ⟨ht.1.le, ht.2.le⟩
    rw [← h5 t ht']
    rcases (h2 ht').1.eq_or_lt with h9 | h9
    · right
      rw [← h9]
      show (c.map f).start ∈ E
      rw [hst]; exact hE
    · exact h6 ⟨φ t, ⟨h9, hlt t ⟨ht.1.le, ht.2⟩⟩, rfl⟩
  · rintro ⟨h6, h7, h8⟩
    refine ⟨hst, ?_, by rw [hfin]; exact h7, h8, hT⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := h4 t ⟨ht.1.le, ht.2.le⟩
    rw [h5 s hs]
    refine h6 s ⟨lt_of_le_of_ne hs.1 fun e => ?_, lt_of_le_of_ne hs.2 fun e => ?_⟩
    · rw [← e, hφ0] at ht; exact lt_irrefl _ ht.1
    · rw [e, h3] at ht; exact lt_irrefl _ ht.2

end IGBlueprint.Lib.N77_3Fin.Sup
