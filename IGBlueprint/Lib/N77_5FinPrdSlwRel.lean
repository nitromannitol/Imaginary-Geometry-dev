import IGBlueprint.Lib.N77_5FinPrdPts
import IGBlueprint.Lib.N77_3FinSel
import IGBlueprint.Lib.N77_3FinGeo
import IGBlueprint.Lib.N36_2FinLnk

/-!
# 77.5, `SecondLaw`: the charts from tip to tip form a Borel relation

`Tch`: the pairs of the three paths `((A, D), Y)` and a map of the closed half-plane which is a chart from tip to tip. `tch_meas`: a Borel set.
`tch_tip`, `tip_tch`: its points are the charts `TipChart`. `exists_tch`: a measurable choice. `Inn`: the event that a path runs in the image of
the chart, `inn_iff`, `inn_meas`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_5FinPrd.Slw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin IGBlueprint.Lib.N77_3Fin.Sup
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

/-- The two stubs and the second path. -/
abbrev Tri : Type := (Curve × Curve) × Curve

/-- The complement of the three paths. -/
def off (z : Tri) : Set Sph := (z.1.1.trace ∪ z.1.2.trace ∪ z.2.trace)ᶜ

/-- The distance to the three paths. -/
def gapT (z : Tri) (p : Sph) : ℝ≥0∞ := (infEDist p z.1.1.trace ⊓ infEDist p z.1.2.trace) ⊓ infEDist p z.2.trace

theorem gapT_eq (z : Tri) (p : Sph) : gapT z p = infEDist p (z.1.1.trace ∪ z.1.2.trace ∪ z.2.trace) := by
  unfold gapT; rw [infEDist_union, infEDist_union]

theorem gapT_cont (z : Tri) : Continuous (gapT z) := by
  rw [show gapT z = fun p => infEDist p (z.1.1.trace ∪ z.1.2.trace ∪ z.2.trace) from funext (gapT_eq z)]
  exact continuous_infEDist

theorem gapT_pos {z : Tri} {p : Sph} : 0 < gapT z p ↔ p ∈ off z := by
  have hc : IsClosed (z.1.1.trace ∪ z.1.2.trace ∪ z.2.trace) := ((trace_shut _).union (trace_shut _)).union (trace_shut _)
  rw [gapT_eq, pos_iff_ne_zero, Ne, ← mem_closure_iff_infEDist_zero, hc.closure_eq]
  rfl

section Comp

variable {P : Type} [MeasurableSpace P]

theorem two_comp {F : Curve × Sph → ℝ≥0∞} (hF : Measurable F) {c : P → Curve} {x : P → Sph} (hc : Measurable c) (hx : Measurable x) :
    Measurable fun p => F (c p, x p) :=
  have h : Measurable fun p => ((c p, x p) : Curve × Sph) := hc.prodMk hx
  hF.comp h

theorem tr_comp {c : P → Curve} {x : P → Sph} (hc : Measurable c) (hx : Measurable x) : Measurable fun p => infEDist (x p) (c p).trace :=
  two_comp (F := fun x => infEDist x.2 x.1.trace) trace_meas hc hx

theorem gapT_comp {z : P → Tri} {x : P → Sph} (hz : Measurable z) (hx : Measurable x) : Measurable fun p => gapT (z p) (x p) :=
  ((tr_comp (measurable_fst.comp (measurable_fst.comp hz)) hx).inf (tr_comp (measurable_snd.comp (measurable_fst.comp hz)) hx)).inf
    (tr_comp (measurable_snd.comp hz) hx)

theorem same_meas {f g : P → Sph} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have e : {x | f x = g x} = {x | edist (f x) (g x) = 0} := by ext x; simp
  rw [e]
  exact measurableSet_eq_fun (hf.edist hg) measurable_const

theorem ev_comp {F : P → Maps} (hF : Measurable F) (p : HP) : Measurable fun x => F x p :=
  have _hbs : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun g : Maps => g p := (continuous_eval_const p).measurable
  h.comp hF

theorem one_meas {F : P → Maps} (hF : Measurable F) (e : HP) : MeasurableSet {x : P | ∀ p : HP, F x p = F x e → p.1 = e.1} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h := meas_offp (P := P) (Φ := fun x p => edist (F x p) (F x e)) (φ := fun p : HP => edist p.1 e.1)
    (continuous_subtype_val.edist continuous_const) (fun p => (ev_comp hF p).edist (ev_comp hF e)) fun x => (F x).continuous.edist continuous_const
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, pos_iff_ne_zero, ne_eq, edist_eq_zero]
  exact ⟨fun h p => mt (h p), fun h p h1 => by
    by_contra h2; exact h p h2 h1⟩

end Comp

/-! ### Holomorphic maps without the pole -/

/-- The maps with finite values on the open half-plane. -/
def Fin' : Set Maps := {g | ∀ x : HP, x.1 ∈ half → g x ≠ pole}

/-- The holomorphic ones. -/
def HolF : Set Maps := {g | g ∈ Fin' ∧ DifferentiableOn ℂ (localCoord (ext g)) H}

theorem holF_closed : HolF = Fin' ∩ closure HolF := by
  refine subset_antisymm (fun g hg => ⟨hg.1, subset_closure hg⟩) fun g hg => ⟨hg.1, ?_⟩
  have hne : (𝓝[HolF] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hg.2
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := 𝓝[HolF] g) (F := fun f : Maps => localCoord (ext f)) ?_
    (by filter_upwards [self_mem_nhdsWithin] with f hf using hf.2) N1_1.isOpen_H
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hzc : pt z ∈ closure half := subset_closure (mem_half.2 hz)
  have h3 : ext g (pt z) ≠ pole := fun e => hg.1 ⟨pt z, hzc⟩ (mem_half.2 hz) ((ext_eq g hzc).symm.trans e)
  have h1 : Tendsto (fun y : Maps × ℂ => localCoord (ext y.1) y.2) (𝓝[HolF] g ×ˢ 𝓝[H] z) (𝓝 (localCoord (ext g) z)) := by
    have h2 : Continuous fun y : Maps × ℂ => ext y.1 (pt y.2) := by
      show Continuous fun y : Maps × ℂ => y.1 (foldK (pt y.2))
      exact ContinuousEval.continuous_eval.comp (continuous_fst.prodMk (foldK_cont.comp (OnePoint.continuous_coe.comp continuous_snd)))
    have h4 : Tendsto (fun y : Maps × ℂ => ext y.1 (pt y.2)) (𝓝[HolF] g ×ˢ 𝓝[H] z) (𝓝 (ext g (pt z))) :=
      (h2.tendsto (g, z)).mono_left (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    exact (N4_5.continuousAt_value h3).tendsto.comp h4
  have h5 : Tendsto (fun y : Maps × ℂ => localCoord (ext g) y.2) (𝓝[HolF] g ×ˢ 𝓝[H] z) (𝓝 (localCoord (ext g) z)) := by
    have h6 : ContinuousAt (localCoord (ext g)) z :=
      ContinuousAt.comp (f := fun w : ℂ => ext g (pt w)) (N4_5.continuousAt_value h3)
        ((ext_cont g).comp OnePoint.continuous_coe).continuousAt
    exact (h6.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_snd
  exact (h5.prodMk_nhds h1).mono_right (nhds_le_uniformity _)

theorem fin_meas : MeasurableSet Fin' := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h := meas_offp (P := Maps) (Φ := fun g p => edist (g p) pole) (φ := fun p : HP => infEDist p.1 (halfᶜ : Set Sph))
    (continuous_infEDist.comp continuous_subtype_val) (fun p => (ev_comp measurable_id p).edist measurable_const) fun g => g.continuous.edist continuous_const
  simp only [Sup.half_pos] at h
  simp only [pos_iff_ne_zero, ne_eq, edist_eq_zero] at h
  exact h

theorem holF_meas : MeasurableSet HolF := by
  rw [holF_closed]; exact fin_meas.inter isClosed_closure.measurableSet

/-! ### The relation -/

/-- **The charts from tip to tip**, as maps of the closed half-plane. -/
def Tch : Set (Tri × Maps) :=
  {x | x.2 ⟨pt 0, pt_zero_mem⟩ = x.1.1.1.finish ∧ x.2 ⟨pole, pole_mem⟩ = x.1.1.2.start ∧ x.2 ∈ HolF ∧
    (∀ p : HP, p.1 ∈ half → x.2 p ∈ off x.1) ∧ (∀ p : HP, p.1 ∉ half → x.2 p ∉ off x.1) ∧
    (∀ p r : HP, p.1 ∈ half → r.1 ∈ half → x.2 p = x.2 r → p = r) ∧
    (∀ p : HP, x.2 p = x.2 ⟨pt 0, pt_zero_mem⟩ → p.1 = pt 0) ∧ ∀ p : HP, x.2 p = x.2 ⟨pole, pole_mem⟩ → p.1 = pole}

/-- **The relation is Borel.** -/
theorem tch_meas : MeasurableSet Tch := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have at_m : ∀ p : HP, Measurable fun x : Tri × Maps => x.2 p := ev_comp measurable_snd
  have gm : ∀ p : HP, Measurable fun x : Tri × Maps => gapT x.1 (x.2 p) := fun p => gapT_comp measurable_fst (at_m p)
  have f1 : Measurable fun x : Tri × Maps => x.1.1.1.finish :=
    (N1_1.measurable_run 1).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have f2 : Measurable fun x : Tri × Maps => x.1.1.2.start :=
    (N1_1.measurable_run 0).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have h1 : MeasurableSet {x : Tri × Maps | ∀ p : HP, p.1 ∈ half → x.2 p ∈ off x.1} := by
    have h := meas_offp (P := Tri × Maps) (Φ := fun x p => gapT x.1 (x.2 p)) (φ := fun p : HP => infEDist p.1 (halfᶜ : Set Sph))
      (continuous_infEDist.comp continuous_subtype_val) gm fun x => (gapT_cont x.1).comp x.2.continuous
    simpa only [Sup.half_pos, gapT_pos] using h
  have h2 : MeasurableSet {x : Tri × Maps | ∀ p : HP, p.1 ∉ half → x.2 p ∉ off x.1} := by
    have h := meas_zero (P := Tri × Maps) (Φ := fun x p => gapT x.1 (x.2 p)) (Q := {p : HP | p.1 ∉ half})
      gm fun x => (gapT_cont x.1).comp x.2.continuous
    simpa only [mem_ofPred_eq, ← gapT_pos, pos_iff_ne_zero, ne_eq, not_not] using h
  have h3 : MeasurableSet {x : Tri × Maps | ∀ p r : HP, p.1 ∈ half → r.1 ∈ half → x.2 p = x.2 r → p = r} := by
    have h := meas_offp (P := Tri × Maps) (X := HP × HP) (Φ := fun x y => edist (x.2 y.1) (x.2 y.2))
      (φ := fun y => infEDist y.1.1 (halfᶜ : Set Sph) ⊓ (infEDist y.2.1 (halfᶜ : Set Sph) ⊓ edist y.1.1 y.2.1))
      ((continuous_infEDist.comp (continuous_subtype_val.comp continuous_fst)).min
        ((continuous_infEDist.comp (continuous_subtype_val.comp continuous_snd)).min ((continuous_subtype_val.comp continuous_fst).edist (continuous_subtype_val.comp continuous_snd))))
      (fun y => (at_m y.1).edist (at_m y.2)) fun x =>
        (x.2.continuous.comp continuous_fst).edist (x.2.continuous.comp continuous_snd)
    convert h using 1
    ext x
    simp only [mem_ofPred_eq, lt_inf_iff, Sup.half_pos]
    simp only [pos_iff_ne_zero, ne_eq, edist_eq_zero, Prod.forall]
    exact ⟨fun h p r ⟨a, b, c⟩ e => c (congrArg Subtype.val (h p r a b e)), fun h p r a b e => by
      by_contra c; exact h p r ⟨a, b, fun h' => c (Subtype.ext h')⟩ e⟩
  exact (same_meas (at_m _) f1).inter ((same_meas (at_m _) f2).inter ((measurable_snd holF_meas).inter
    (h1.inter (h2.inter (h3.inter ((one_meas measurable_snd _).inter (one_meas measurable_snd _)))))))

/-- The points of the relation are charts. -/
theorem tch_tip {z : Tri} {g : Maps} (h : (z, g) ∈ Tch) : TipChart z.1.1 z.1.2 z.2 (ext g '' half) (ext g) := by
  obtain ⟨e0, e1, ⟨hfin, hd⟩, hin, hout, hinj, hs0, hs1⟩ := h
  have hcl : ∀ {p : Sph}, p ∈ half → p ∈ closure half := fun h => subset_closure h
  have i1 : InjOn (ext g) half := fun p hp q hq e => by
    rw [ext_eq g (hcl hp), ext_eq g (hcl hq)] at e
    exact congrArg Subtype.val (hinj _ _ hp hq e)
  have hpt : ∀ w ∈ H, ext g (pt w) = pt (localCoord (ext g) w) := fun w hw =>
    (N17_2Chart.pt_value fun e => hfin ⟨pt w, hcl (mem_half.2 hw)⟩ (mem_half.2 hw) ((ext_eq g (hcl (mem_half.2 hw))).symm.trans e)).symm
  have ho : IsOpen (ext g '' half) := by
    have : ext g '' half = pt '' (localCoord (ext g) '' H) := by
      ext p; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, (hpt w hw).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨pt w, ⟨w, hw, rfl⟩, hpt w hw⟩
    rw [this]
    refine OnePoint.isOpenMap_coe _ (N3_2.open_upper_image hd fun z hz w hw h => ?_)
    exact OnePoint.coe_injective (i1 (mem_half.2 hz) (mem_half.2 hw) ((hpt z hz).trans ((congrArg pt h).trans (hpt w hw).symm)))
  have hconn : IsConnected (ext g '' half) := N1_2.isRegion_half.2.image _ (ext_cont g).continuousOn
  have sub : ext g '' half ⊆ off z := by
    rintro _ ⟨p, hp, rfl⟩
    rw [ext_eq g (hcl hp)]; exact hin _ hp
  refine ⟨?_, ⟨⟨⟨N1_2.isRegion_half, ⟨ho, hconn⟩, ⟨mapsTo_image _ _, i1, surjOn_image _ _⟩, (ext_cont g).continuousOn, fun w hw _ => ?_⟩,
    (ext_cont g).continuousOn⟩, ?_, ?_⟩, fun p hp e => ?_, fun p hp e => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    refine ⟨x₀, sub hx₀, subset_antisymm (hconn.isPreconnected.subset_connectedComponentIn hx₀ sub) ?_⟩
    have hcs : IsClosed (ext g '' closure half) := (half_compact.image (ext_cont g)).isClosed
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hcs.isOpen_compl
      (disjoint_left.2 fun p h1 h2 => h2 (image_mono subset_closure h1)) (fun p hp => ?_) ⟨x₀, mem_connectedComponentIn (sub hx₀), hx₀⟩
    by_cases h : p ∈ ext g '' closure half
    · obtain ⟨y, hy, rfl⟩ := h
      refine .inl ⟨y, ?_, rfl⟩
      by_contra hn
      refine hout ⟨y, hy⟩ hn ?_
      rw [← ext_eq g hy]; exact connectedComponentIn_subset _ _ hp
    · exact .inr h
  · exact (hd w (mem_half.1 hw)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hw))
  · rw [ext_eq g pt_zero_mem]; exact e0
  · rw [ext_eq g pole_mem]; exact e1
  · exact hs0 ⟨p, hp⟩ ((ext_eq g hp).symm.trans (e.trans e0.symm))
  · exact hs1 ⟨p, hp⟩ ((ext_eq g hp).symm.trans (e.trans e1.symm))

/-- The charts are points of the relation. -/
theorem tip_tch {z : Tri} {G : Region} {f : SphereMap} (h : TipChart z.1.1 z.1.2 z.2 G f) (hp : pole ∉ G) :
    (z, res f h.2.1.1.2) ∈ Tch := by
  obtain ⟨hG, hf, h0, h1⟩ := id h
  have hb := hf.1.1.2.2.1
  have hs : G ⊆ off z := by obtain ⟨x, -, rfl⟩ := hG; exact connectedComponentIn_subset _ _
  refine ⟨hf.2.1, hf.2.2, ⟨fun p hp' e => hp (e ▸ hb.mapsTo hp'), ?_⟩, fun p hp' => hs (hb.mapsTo hp'), fun p hp' hm => hp' ?_,
    fun p r hp' hr e => Subtype.ext (hb.injOn hp' hr e), fun p e => h0 p.1 p.2 (e.trans hf.2.1), fun p e => h1 p.1 p.2 (e.trans hf.2.2)⟩
  · have hd : DifferentiableOn ℂ (localCoord f) H := fun w hw =>
      (hf.1.1.2.2.2.2 w (mem_half.2 hw) fun e => hp (e ▸ hb.mapsTo (mem_half.2 hw))).differentiableWithinAt
    refine hd.congr fun w hw => ?_
    show value (ext _ (pt w)) = value (f (pt w))
    rw [ext_eq _ (subset_closure (mem_half.2 hw))]; rfl
  · refine N36_2Fin.bd_of hf.1 hp p.1 p.2 (comp_shut hG ?_ hm)
    have := hf.1.2.image_closure ⟨p.1, p.2, rfl⟩
    rwa [hb.image_eq] at this

/-- **A measurable choice of the chart.** -/
theorem exists_tch (ν : Measure Tri) [IsFiniteMeasure ν] :
    ∃ F : Tri → Maps, Measurable F ∧ ∀ᵐ z ∂ν, (∃ g, (z, g) ∈ Tch) → (z, F z) ∈ Tch := by
  have : Nonempty Maps := ⟨⟨fun p => p.1, continuous_subtype_val⟩⟩
  exact N29_12Fin.exists_selection tch_meas.analyticSet ν

/-! ### The paths in the image -/

/-- The path stays off the three paths, and at the time 1/2 it is in the image of the chart. -/
def Inn (z : Tri) (g : Maps) (m : Curve) : Prop := m.openTrace ⊆ off z ∧ ∃ p : HP, g p = m.run (1 / 2)

theorem inn_iff {z : Tri} {g : Maps} (h : (z, g) ∈ Tch) {m : Curve} : m.openTrace ⊆ ext g '' half ↔ Inn z g m := by
  have hT := tch_tip h
  have hin : ∀ p : HP, p.1 ∈ half → g p ∈ off z := h.2.2.2.1
  have hout : ∀ p : HP, p.1 ∉ half → g p ∉ off z := h.2.2.2.2.1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  constructor
  · intro hm
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hm hp
      rw [ext_eq g (subset_closure hy)]; exact hin _ hy
    · obtain ⟨y, hy, e⟩ := hm ⟨1 / 2, hhalf, rfl⟩
      exact ⟨⟨y, subset_closure hy⟩, (ext_eq g _).symm.trans e⟩
  · rintro ⟨hm, p, hp⟩
    have hph : p.1 ∈ half := by
      by_contra hn
      exact hout p hn (hp ▸ hm ⟨1 / 2, hhalf, rfl⟩)
    have h1 : m.run (1 / 2) ∈ ext g '' half := ⟨p.1, hph, (ext_eq g p.2).trans hp⟩
    obtain ⟨x, -, e⟩ := hT.1
    have h2 : IsPreconnected m.openTrace := isPreconnected_Ioo.image _ (N17_2Window.continuous_run m).continuousOn
    rw [e] at h1 ⊢
    rw [connectedComponentIn_eq h1]
    exact h2.subset_connectedComponentIn ⟨1 / 2, hhalf, rfl⟩ hm

theorem inn_meas {P : Type} [MeasurableSpace P] {z : P → Tri} {g : P → Maps} {m : P → Curve} (hz : Measurable z) (hg : Measurable g)
    (hm : Measurable m) : MeasurableSet {x | Inn (z x) (g x) (m x)} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have hr : ∀ t : ℝ, Measurable fun x => (m x).run t := fun t => (N1_1.measurable_run t).comp hm
  have h1 : MeasurableSet {x | (m x).openTrace ⊆ off (z x)} := by
    have h := meas_offp (P := P) (X := Icc (0 : ℝ) 1) (Φ := fun x t => gapT (z x) ((m x).run t)) (φ := fun t => ENNReal.ofReal (t.1 * (1 - t.1)))
      (ENNReal.continuous_ofReal.comp (by fun_prop)) (fun t => gapT_comp hz (hr t)) fun x =>
        (gapT_cont _).comp ((N17_2Window.continuous_run _).comp continuous_subtype_val)
    convert h using 1
    ext x
    simp only [mem_ofPred_eq, gapT_pos, ENNReal.ofReal_pos]
    constructor
    · intro h t ht
      refine h ⟨t.1, ⟨t.2.1.lt_of_ne fun e => ?_, t.2.2.lt_of_ne fun e => ?_⟩, rfl⟩
      · rw [← e] at ht; simp at ht
      · rw [e] at ht; simp at ht
    · rintro h _ ⟨t, ht, rfl⟩
      exact h ⟨t, Ioo_subset_Icc_self ht⟩ (mul_pos ht.1 (sub_pos.2 ht.2))
  have h2 : MeasurableSet {x | ∃ p : HP, g x p = (m x).run (1 / 2)} := by
    have h := (meas_pos (P := P) (X := HP) (Q := univ) (Φ := fun x p => edist (g x p) ((m x).run (1 / 2))) isCompact_univ
      (fun p => (ev_comp hg p).edist (hr _)) fun x => (g x).continuous.edist continuous_const).compl
    convert h using 1
    ext x
    simp [pos_iff_ne_zero]
  exact h1.inter h2

end IGBlueprint.Lib.N77_5FinPrd.Slw
