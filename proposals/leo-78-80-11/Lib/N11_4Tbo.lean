import IGBlueprint.Lib.N11_4TboBas

/-! # Node 11.4: `ClearPicBorel`, clearness of a gate picture is a Borel condition

One lemma for each clause of `ClearPic`; the continuity of the picture is given. Countable forms:
* `meas_inj`: the picture is injective iff on each compact set of pairs with distance `≥ 1/(n+1)` the distance of the values is positive;
* `meas_maps`: a compact part of the rectangle goes into the region iff it goes into the picture of one of the compact parts of the half plane;
* `meas_off`: the long sides stay in the closed complement of the region; `meas_goal`, `meas_marks`: they miss a measurable point.
No topology on curves and no analytic set is used, and the space of parameters is any measurable space. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tbo

open MeasureTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {X : Type} [MeasurableSpace X] {d : X → ChordData} {W : X → ℂ → Sph} {R : Set X}

theorem meas_all {P : ℕ → X → Prop} (h : ∀ n, MeasurableSet {x | x ∈ R ∧ P n x}) (hR : MeasurableSet R) : MeasurableSet {x | x ∈ R ∧ ∀ n, P n x} := by
  have e : {x | x ∈ R ∧ ∀ n, P n x} = R ∩ ⋂ n, {x | x ∈ R ∧ P n x} := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right fun hx => ⟨fun h n => ⟨hx, h n⟩, fun h n => (h n).2⟩
  rw [e]; exact hR.inter (MeasurableSet.iInter h)

/-- Pairs of points of `rows n` which are not close. -/
def pairs (n : ℕ) : Set (ℂ × ℂ) := (rows n ×ˢ rows n) ∩ {q | 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2}

theorem pairs_compact (n : ℕ) : IsCompact (pairs n) :=
  ((rows_compact n).prod (rows_compact n)).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))

theorem inj_iff {f : ℂ → Sph} : InjOn f withRails ↔ ∀ n, ∀ q ∈ pairs n, f q.1 ≠ f q.2 := by
  constructor
  · rintro h n q ⟨⟨h1, h2⟩, h3⟩ e
    have h4 : 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2 := h3
    rw [h (rows_sub n h1) (rows_sub n h2) e, dist_self] at h4
    exact absurd h4 (not_le.2 (frac_pos n))
  · intro h z hz w hw e
    by_contra hn
    obtain ⟨a, ha⟩ := rows_cover hz
    obtain ⟨b, hb⟩ := rows_cover hw
    obtain ⟨c, hc⟩ := exists_nat_one_div_lt (dist_pos.2 hn)
    refine h (max (max a b) c) (z, w) ⟨⟨rows_mono (by omega) ha, rows_mono (by omega) hb⟩, ?_⟩ e
    exact (Nat.one_div_le_one_div (α := ℝ) (le_max_right _ c)).trans hc.le

theorem meas_inj (hR : MeasurableSet R) (hW : Measurable fun p : X × ℂ => W p.1 p.2) (hc : ∀ x ∈ R, ContinuousOn (W x) withRails) :
    MeasurableSet {x | x ∈ R ∧ InjOn (W x) withRails} := by
  simp only [inj_iff]
  refine meas_all (fun n => ?_) hR
  exact never_eq hR (pairs_compact n) (W := fun x q => W x q.1) (W' := fun x q => W x q.2)
    (fun q _ => hW.comp (measurable_id.prodMk measurable_const)) (fun q _ => hW.comp (measurable_id.prodMk measurable_const))
    (fun x hx => (hc x hx).comp continuous_fst.continuousOn fun q hq => rows_sub n hq.1.1)
    (fun x hx => (hc x hx).comp continuous_snd.continuousOn fun q hq => rows_sub n hq.1.2)

section
variable (hR : MeasurableSet R) (hf : Measurable fun p : X × Sph => (d p.1).f p.2) (hW : Measurable fun p : X × ℂ => W p.1 p.2)
  (hg : ∀ x ∈ R, (d x).good) (hc : ∀ x ∈ R, ContinuousOn (W x) withRails)
include hR hf hW hg hc

theorem meas_maps : MeasurableSet {x | x ∈ R ∧ MapsTo (W x) rect (d x).region} := by
  have cf : ∀ x ∈ R, ContinuousOn (d x).f half := fun x hx => (hg x hx).2.1.1.2.2.2.1
  have cl : ∀ x ∈ R, ∀ m, IsClosed ((d x).f '' core m) := fun x hx m => ((core_compact m).image_of_continuousOn ((cf x hx).mono (core_sub m))).isClosed
  -- the picture of one point lies in the picture of a compact part of the half plane
  have one : ∀ m (z : ℂ), MeasurableSet {x | x ∈ R ∧ W x z ∈ (d x).f '' core m} := fun m z => by
    have h := never_eq hR (core_compact m) (W := fun x u => (d x).f u) (W' := fun x _ => W x z) (fun u _ => hf.comp (measurable_id.prodMk measurable_const))
      (fun u _ => hW.comp (measurable_id.prodMk measurable_const)) (fun x hx => (cf x hx).mono (core_sub m)) fun x _ => continuousOn_const
    have e : {x | x ∈ R ∧ W x z ∈ (d x).f '' core m} = R \ {x | x ∈ R ∧ ∀ u ∈ core m, (d x).f u ≠ W x z} := by
      ext x
      constructor
      · rintro ⟨hx, u, hu, e⟩; exact ⟨hx, fun k => k.2 u hu e⟩
      · rintro ⟨hx, k⟩
        by_contra h
        exact k ⟨hx, fun u hu e => h ⟨hx, u, hu, e⟩⟩
    rw [e]; exact hR.diff h
  have key : ∀ n, MeasurableSet (⋃ m, {x | x ∈ R ∧ ∀ z ∈ kern n, W x z ∈ (d x).f '' core m}) := fun n => MeasurableSet.iUnion fun m =>
    all_closed hR (fun x hx => (hc x hx).mono ((kern_sub n).trans fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)) (fun x hx => cl x hx m) fun z _ => one m z
  have e : {x | x ∈ R ∧ MapsTo (W x) rect (d x).region} = R ∩ ⋂ n, ⋃ m, {x | x ∈ R ∧ ∀ z ∈ kern n, W x z ∈ (d x).f '' core m} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    refine and_congr_right fun hx => ⟨fun h n => ?_, fun h z hz => ?_⟩
    · have K : IsCompact (W x '' kern n) :=
        (kern_compact n).image_of_continuousOn ((hc x hx).mono ((kern_sub n).trans fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩))
      obtain ⟨m, hm⟩ := K.elim_directed_cover (fun m => (d x).f '' core₀ m)
        (fun m => N11_3Fin.open_img (hg x hx).2.1.1 (hg x hx).2.2 (core₀_open m) ((core₀_sub m).trans (core_sub m)))
        (by
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨u, hu, e⟩ := h (kern_sub n hz)
          obtain ⟨m, hm⟩ := core₀_cover hu
          exact mem_iUnion.2 ⟨m, u, hm, e⟩)
        (directed_of_isDirected_le fun a b hab => image_mono (core₀_mono hab))
      exact ⟨m, hx, fun z hz => image_mono (core₀_sub m) (hm (mem_image_of_mem _ hz))⟩
    · obtain ⟨n, hn⟩ := kern_cover hz
      obtain ⟨m, -, h1⟩ := h n
      exact image_mono (core_sub m) (h1 z hn)
  rw [e]; exact hR.inter (MeasurableSet.iInter key)

theorem meas_off (n : ℕ) : MeasurableSet {x | x ∈ R ∧ ∀ z ∈ rail n, W x z ∉ (d x).region} := by
  have hH := measurableSet_chart_hits (f := fun x => (d x).f) hR (fun u => hf.comp (measurable_id.prodMk measurable_const))
    (fun x hx => (hg x hx).2.1.1.2.2.2.1) isOpen_halfRegion subset_rfl
  refine all_closed hR (C := fun x => ((d x).region)ᶜ) (fun x hx => (hc x hx).mono (inter_subset_left.trans (rows_sub n)))
    (fun x hx => (N11_3Fin.open_img (hg x hx).2.1.1 (hg x hx).2.2 isOpen_halfRegion subset_rfl).isClosed_compl) fun z _ => ?_
  have h : Measurable fun x => (x, W x z) := measurable_id.prodMk (hW.comp (measurable_id.prodMk measurable_const))
  have e : {x | x ∈ R ∧ W x z ∈ ((d x).region)ᶜ} = R \ ((fun x => (x, W x z)) ⁻¹' {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ half, (d p.1).f u = p.2}) := by
    ext x
    constructor
    · rintro ⟨hx, k⟩; exact ⟨hx, fun ⟨_, u, hu, e⟩ => k ⟨u, hu, e⟩⟩
    · rintro ⟨hx, k⟩; exact ⟨hx, fun ⟨u, hu, e⟩ => k ⟨hx, u, hu, e⟩⟩
  rw [e]; exact hR.diff (h hH)

omit hf hg in
theorem meas_miss {Y : Type} [MeasurableSpace Y] {π : Y → X} (hπ : Measurable π) {q : Y → Sph} (hq : Measurable q) (n : ℕ) :
    MeasurableSet {y | π y ∈ R ∧ ∀ z ∈ rail n, W (π y) z ≠ q y} :=
  never_eq (R := π ⁻¹' R) (hπ hR) (rail_compact n) (W := fun y z => W (π y) z) (W' := fun y _ => q y) (fun _ _ => hW.comp (hπ.prodMk measurable_const))
    (fun _ _ => hq) (fun _ hy => (hc _ hy).mono (inter_subset_left.trans (rows_sub n))) fun _ _ => continuousOn_const

omit hg in
theorem meas_marks (hd : Measurable d) (n : ℕ) : MeasurableSet {x | x ∈ R ∧ ∀ m ∈ insert (0 : ℝ) (d x).w.marks, ∀ z ∈ rail n, W x z ≠ (d x).f (realPt m)} := by
  have hw : Measurable fun x => (d x).w := (measurable_fst.comp (comap_measurable (fun d : ChordData => (d.w, d.f)))).comp hd
  have h0 := meas_miss hR hW hc (Y := X × ℝ) (q := fun y => (d y.1).f (realPt y.2)) measurable_fst
    (hf.comp (measurable_fst.prodMk (N4_5ZE.continuous_realPt.measurable.comp measurable_snd))) n
  have side := fun s => N7_3Fin.measurableSet_forall_mem ((N7_3Fin.measurable_atSide s).comp hw)
    (P := {y : X × (ℝ × ℝ) | (y.1, y.2.1) ∈ {y : X × ℝ | y.1 ∈ R ∧ ∀ z ∈ rail n, W y.1 z ≠ (d y.1).f (realPt y.2)}})
    ((measurable_fst.prodMk measurable_snd.fst) h0)
  have zero : MeasurableSet ((fun x : X => (x, (0 : ℝ))) ⁻¹' {y : X × ℝ | y.1 ∈ R ∧ ∀ z ∈ rail n, W y.1 z ≠ (d y.1).f (realPt y.2)}) :=
    (measurable_id.prodMk measurable_const) h0
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp (zero.inter ((side .left).inter (side .right)))
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1.1, fun m hm => ?_⟩
    rcases hm with rfl | hm
    · exact h1.2
    rcases N10_6.marks_cases hm with rfl | ⟨b, h⟩ | ⟨b, h⟩
    exacts [h1.2, (h2 _ h).2, (h3 _ h).2]
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, h 0 (mem_insert _ _)⟩, fun m hm => ⟨hx, h _ (Or.inr (N10_6.mark_of_mem hm))⟩, fun m hm => ⟨hx, h _ (Or.inr (N10_6.mark_of_mem hm))⟩⟩

end

/-- **Clearness of a picture is a Borel condition.** -/
theorem clearPicBorel : ClearPicBorel := by
  intro X _ d W R hR hd hf hW hg hc
  have hp : Measurable fun x => (d x).goal := hf.comp (measurable_id.prodMk measurable_const)
  have a1 := meas_inj hR hW hc
  have a2 := meas_maps hR hf hW hg hc
  have a3 := meas_all (meas_off hR hf hW hg hc) hR
  have a4 := meas_all (fun n => meas_miss hR hW hc measurable_id hp n) hR
  have a5 := meas_all (meas_marks hR hf hW hc hd) hR
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp ((a1.inter a2).inter ((a3.inter a4).inter a5))
  constructor
  · rintro ⟨⟨⟨hx, b1⟩, -, b2⟩, ⟨⟨-, b3⟩, -, b4⟩, -, b5⟩
    refine ⟨hx, hc x hx, b1, b2, fun z hz => ?_⟩
    obtain ⟨n, hn⟩ := rail_iff.1 hz
    exact ⟨b3 n z hn, b4 n z hn, fun m hm => b5 n m hm z hn⟩
  · rintro ⟨hx, -, b1, b2, b3⟩
    exact ⟨⟨⟨hx, b1⟩, hx, b2⟩, ⟨⟨hx, fun n z hz => (b3 z (rail_iff.2 ⟨n, hz⟩)).1⟩, hx, fun n z hz => (b3 z (rail_iff.2 ⟨n, hz⟩)).2.1⟩,
      hx, fun n m hm z hz => (b3 z (rail_iff.2 ⟨n, hz⟩)).2.2 m hm⟩

end IGBlueprint.Lib.N11_4Tbo
