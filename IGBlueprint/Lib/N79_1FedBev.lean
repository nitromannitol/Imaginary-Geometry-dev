import IGBlueprint.Lib.N79_1FedBevRel
import IGBlueprint.Lib.N79_1FedPtdPts
import IGBlueprint.Lib.N79_1FedFib

/-!
# `LateEvent` and `BadEvent` of node 79.1

`Rel`: the conditions of `Meets` on a continuous chart and two times, for the measurable reference line `G`. It is a Borel set of a product with a standard space, so its projection is
null-measurable (`core_null`). `lateEvent`, `badEvent`: the two bad sets are such projections, up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd stdAe_std)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {c ε : ℚ} {i : Idx} {F : Fm} {G : Radial → Curve}

/-- The reference line of a pair. -/
def ref (G : Radial → Curve) (ω : Cod × HField) : Curve := G (pd ω.1).1

/-- The conditions of `Meets` on the chart `Θ` and the times, and that `A` leaves the line. -/
structure Rel (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (i : Idx) (F : Fm) (G : Radial → Curve) (T : Set (Cod × Sph)) {c' ε' : ℚ} (h0 : 0 < ε')
    (ω : Cod × HField) (Θ : Th c' ε') (t τ : ℝ) : Prop where
  on : OnE Θ (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ
  free : FreeQ F Θ ω.1
  time : t ∈ Ioo (0:ℝ) 1
  time' : τ ∈ Ioo (0:ℝ) 1
  new : ¬ InP F ω.1 ((ref G ω).run t)
  extra : (ω.1, (ref G ω).run t) ∈ T
  at_path : AtQ h0 rot Θ (ref G ω) t
  at_line : AtQ h0 id Θ (i.lin p I c ε ω.2) τ
  same : (ref G ω).run t = rot ((i.lin p I c ε ω.2).run τ)
  before : ∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, (ref G ω).run v ∈ rot '' (i.lin p I c ε ω.2).trace
  after : ¬ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, (ref G ω).run v ∈ rot '' (i.lin p I c ε ω.2).trace

theorem lin_meas (hp : p.good) : Measurable (i.lin p I c ε) := N27_3Fin.measurable_line hp.1 _ _ _
theorem wal_meas (hp : p.good) : Measurable (i.wal p I c ε) := N27_3Fin.measurable_line hp.1 _ _ _

theorem rel_meas (hp : p.good) (hG : Measurable G) {T : Set (Cod × Sph)} (hT : MeasurableSet T) {c' ε' : ℚ} (h0 : 0 < ε') :
    MeasurableSet {q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) | Rel p I c ε i F G T h0 q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  have mZ : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => q.1.1 := measurable_fst.comp measurable_fst
  have mh : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => q.1.2 := measurable_snd.comp measurable_fst
  have mΘ : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have mt : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => q.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mτ : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => q.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have mA : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => ref G q.1 := hG.comp (measurable_fst.comp (measurable_pd.comp mZ))
  have mN : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => i.lin p I c ε q.1.2 := (lin_meas hp).comp mh
  have mW : Measurable fun q : (Cod × HField) × (Th c' ε' × ℝ × ℝ) => i.wal p I c ε q.1.2 := (wal_meas hp).comp mh
  have a1 := OnE_meas mΘ mW (i.o : ℝ) (i.ρ : ℝ)
  have a2 := free_meas (F := F) mΘ mZ
  have a3 := mt (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  have a4 := mτ (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  have a5 := (inP_meas (F := F) mZ (run_meas mA mt)).compl
  have a6 := (mZ.prodMk (run_meas mA mt)) hT
  have a7 := AtQ_meas h0 continuous_rot mΘ mA mt
  have a8 := AtQ_meas h0 continuous_id mΘ mN mτ
  have a9 := measurableSet_eq_fun (run_meas mA mt) (continuous_rot.measurable.comp (run_meas mN mτ))
  have a10 := before_meas continuous_rot mA mN mt
  have a11 := (after_meas continuous_rot mA mN mt).compl
  convert a1.inter (a2.inter (a3.inter (a4.inter (a5.inter (a6.inter (a7.inter (a8.inter (a9.inter (a10.inter a11)))))))))  using 1
  ext q
  exact ⟨fun h => ⟨h.on, h.free, h.time, h.time', h.new, h.extra, h.at_path, h.at_line, h.same, h.before, h.after⟩,
    fun ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ => ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩⟩

/-- `At` only sees the chart on the half disc. -/
theorem at_congr {d d' : Door} (hc : d.c = d'.c) (he : d.ε = d'.ε) (h0 : 0 < d.ε) (h : EqOn d.Θ d'.Θ d.low) {f : Sph → Sph} {C : Curve} {t : ℝ} (hd : d.At f C t) :
    d'.At f C t := by
  have hε : (0 : ℝ) < d.ε := by exact_mod_cast h0
  obtain ⟨⟨y, h1, h2⟩, h3⟩ := hd
  refine ⟨⟨y, by rw [← hc, ← he]; exact h1, ?_⟩, h3.mono ?_⟩
  · rw [h2, h (show ((y : ℝ) : ℂ) ∈ d.low from near_low h0 h1)]
  · rintro u ⟨ζ, hζ, e⟩
    refine ⟨ζ, ⟨hζ.1, by rw [← hc, ← he]; exact hζ.2⟩, ?_⟩
    rw [← e]
    exact congrArg (fun z => f (pt z)) (h ⟨hζ.1, hζ.2.trans (by linarith)⟩).symm

/-- **A bad door is a point of `Rel`.** -/
theorem meets_iff (hI : I.marked) (ht : TipRead I) {ω : Cod × HField} (hr : Rn p I (pd ω.1).1) (hl : RefLine I x (pd ω.1).1 (ref G ω)) (hF : Is F I x i.s ω.1)
    (T : Set (Cod × Sph)) :
    (∃ (A : Curve) (d : Door) (t τ : ℝ), Meets p I x c ε i ω A d t τ ∧ (ω.1, A.run t) ∈ T ∧
      ¬ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace) ↔
    (∀ ζ : ℂ, dist ζ ((i.o : ℝ) : ℂ) ≤ i.ρ → (InP F ω.1 (lift i.k ζ) ↔ trd id (i.wal p I c ε ω.2) (pt ζ) ≤ 0)) ∧
      ∃ (e : ℚ × ℚ) (h0 : 0 < e.2) (y : Th e.1 e.2 × ℝ × ℝ), Rel p I c ε i F G T h0 ω y.1 y.2.1 y.2.2 := by
  constructor
  · rintro ⟨A, d, t, τ, hM, hT, hB⟩
    obtain rfl : A = ref G ω := line_unique hI ht hr.run.gen hM.line hl
    have h0 := hM.on.pos
    refine ⟨(wall_iff hF _ _ _ _).1 hM.wall, (d.c, d.ε), h0, ?_⟩
    let Θ : Th d.c d.ε := ⟨fun ζ => d.Θ ζ, hM.on.cont.comp_continuous continuous_subtype_val fun ζ => ζ.2⟩
    have hΘ : EqOn d.Θ (drs Θ 0).Θ d.low := fun ζ hζ => (exv_of Θ hζ).symm
    have hon : OnE Θ (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ := by
      refine ⟨fun ζ ζ' e => Subtype.ext (hM.on.inj ζ.2 ζ'.2 e), ?_, fun y => ?_, fun ζ => hM.on.room ζ ζ.1.2 ζ.2⟩
      · have := hM.on.diff
        rw [up_points] at this
        exact this.congr fun ζ hζ => (hΘ (up_low hζ)).symm
      · rw [exv_of Θ (real_low y.2)]; exact hM.on.wall y y.2
    refine ⟨(Θ, t, τ), ⟨hon, (free_iff hF Θ).1 fun ζ hζ h1 j => ?_, hM.time, hM.time', fun h => hM.new ((hF _).2 h), hT, ?_, ?_, hM.same, hM.before, hB⟩⟩
    · rw [← hΘ hζ]; exact hM.free ζ hζ h1 j
    · exact (at_iff h0 continuous_rot injective_rot hon.inj).1 (at_congr (d := d) (d' := drs Θ 0) rfl rfl h0 hΘ hM.at_path)
    · exact (at_iff h0 continuous_id Function.injective_id hon.inj).1 (at_congr (d := d) (d' := drs Θ 0) rfl rfl h0 hΘ hM.at_line)
  · rintro ⟨hW, ⟨c', ε'⟩, h0, ⟨Θ, t, τ⟩, h⟩
    obtain ⟨α, hα⟩ := (on_iff h0 Θ).2 h.on
    have hs : ∀ {f : Sph → Sph} {C : Curve} {t : ℝ}, (drs Θ 0).At f C t → (drs Θ α).At f C t := fun h1 => at_congr rfl rfl h0 (fun _ _ => rfl) h1
    exact ⟨ref G ω, drs Θ α, t, τ, ⟨hl, (wall_iff hF _ _ _ _).2 hW, hα, (free_iff hF Θ).2 h.free, h.time, h.time', fun h1 => h.new ((hF _).1 h1),
      hs ((at_iff h0 continuous_rot injective_rot h.on.inj).2 h.at_path), hs ((at_iff h0 continuous_id Function.injective_id h.on.inj).2 h.at_line),
      h.same, h.before⟩, h.extra, h.after⟩

/-- What holds for almost every pair, and the measurable data. -/
theorem data (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) {P : Measure (Cod × HField)} (hP : Coupled p I L c ε P) :
    IsFiniteMeasure P ∧ (∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ ω ∂P, Rn p I (pd ω.1).1 ∧ RefLine I x (pd ω.1).1 (ref G ω)) ∧
      ∀ s : ℚ≥0, ∃ F : Fm, ∀ᵐ ω ∂P, Is F I x s ω.1 := by
  have hord := (ref_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ hord
  have hQ : IsFiniteMeasure (P.map Prod.fst) := by rw [hP.fst]; infer_instance
  have hfin : IsFiniteMeasure P := by
    refine ⟨?_⟩
    have := measure_lt_top (P.map Prod.fst) univ
    rwa [Measure.map_apply measurable_fst .univ, preimage_univ] at this
  obtain ⟨G, hG, hGl⟩ := ref_line p I hp hI hs ht x hx
  have h1 : ∀ᵐ z ∂P.map Prod.fst, Rn p I (pd z).1 ∧ RefLine I x (pd z).1 (G (pd z).1) := by
    rw [hP.fst]
    exact ae_code (Q := fun y => Rn p I y.1 ∧ RefLine I x y.1 (G y.1)) (cset_ae hp hI hs ht hL)
      ((nice_ae hp hI hs ht hL hGl).mono fun y hy => ⟨hy.rn, hy.line⟩)
  refine ⟨hfin, ⟨G, hG, ae_of_ae_map measurable_fst.aemeasurable h1⟩, fun s => ?_⟩
  obtain ⟨α, hα, -, -, -, h2, h3⟩ := ref_edge I hI ht
  obtain ⟨E, f, e1, e2, e3⟩ := past_family (Q := P.map Prod.fst) ⟨hI, ht, hx, hα, h3, h2⟩ (h1.mono fun z hz => hz.1) s
  refine ⟨⟨E, f, e1, e2⟩, ae_of_ae_map measurable_fst.aemeasurable (e3.mono fun z hz w => (hz w).trans ?_)⟩
  exact exists_congr fun n => and_congr_right fun _ => exists_congr fun v => dist_eq_zero.symm

/-- **The projection.** -/
theorem core_null (hp : p.good) (hI : I.marked) (ht : TipRead I) {P : Measure (Cod × HField)} [IsFiniteMeasure P] (hG : Measurable G)
    (h1 : ∀ᵐ ω ∂P, Rn p I (pd ω.1).1 ∧ RefLine I x (pd ω.1).1 (ref G ω)) (h2 : ∀ᵐ ω ∂P, Is F I x i.s ω.1) {T : Set (Cod × Sph)} (hT : MeasurableSet T) :
    NullMeasurableSet {ω | ∃ (A : Curve) (d : Door) (t τ : ℝ), Meets p I x c ε i ω A d t τ ∧ (ω.1, A.run t) ∈ T ∧
      ¬ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace} P := by
  have hw := same_wall (F := F) (P := P) (stdAe_std P) measurable_fst ((wal_meas (i := i) (I := I) (c := c) (ε := ε) hp).comp measurable_snd) i.k (i.o : ℝ) (i.ρ : ℝ)
  have hr : NullMeasurableSet {ω | ∃ (e : ℚ × ℚ) (h0 : 0 < e.2) (y : Th e.1 e.2 × ℝ × ℝ), Rel p I c ε i F G T h0 ω y.1 y.2.1 y.2.2} P := by
    simp only [ofPred_exists]
    refine .iUnion fun e => .iUnion fun h0 => ?_
    have sθ : StandardBorelSpace (Th e.1 e.2) := inferInstance
    have := IGBlueprint.Lib.N27_1Fin.proj_null (Y := Th e.1 e.2 × ℝ × ℝ) (stdAe_std P) (rel_meas (I := I) (c := c) (ε := ε) (i := i) (F := F) hp hG hT h0)
    simp only [ofPred_exists] at this
    exact this
  refine (hw.inter hr).congr ?_
  filter_upwards [h1, h2] with ω a b
  exact propext (meets_iff hI ht a.1 a.2 b T).symm

/-- **The bad set is an event, for contacts shortly after the time.** -/
theorem lateEvent (κ : ℝ) : LateEvent κ := by
  intro p I hp hI hs ht x hx L hL c ε P hP i _ b
  obtain ⟨hfin, ⟨G, hG, h1⟩, hF⟩ := data hp hI hs ht hx hL hP
  obtain ⟨F, h2⟩ := hF i.s
  obtain ⟨F', h3⟩ := hF (i.s + b)
  have hT : MeasurableSet {q : Cod × Sph | InP F' q.1 q.2} := inP_meas measurable_fst measurable_snd
  have hS : MeasurableSet {ω : Cod × HField | Short κ i.s b (pd ω.1).1} := Short_meas.preimage (measurable_pd.comp measurable_fst)
  refine (hS.nullMeasurableSet.inter (core_null (c := c) (ε := ε) (i := i) hp hI ht hG h1 h2 hT)).congr ?_
  filter_upwards [h3] with ω h
  have h : ∀ w, w ∈ Past I x (pd ω.1).1 ((i.s : ℝ≥0) + (b : ℝ≥0)) ↔ InP F' ω.1 w := fun w => by
    have := h w
    rwa [NNRat.cast_add] at this
  refine propext ⟨?_, ?_⟩
  · rintro ⟨a1, A, d, t, τ, a2, a3, a4⟩
    exact ⟨A, d, t, τ, ⟨a2, a1, (h _).2 a3⟩, a4⟩
  · rintro ⟨A, d, t, τ, a, a4⟩
    exact ⟨a.short, A, d, t, τ, a.toMeets, (h _).1 a.soon, a4⟩

/-- **The bad set is an event**, without the condition on the time. -/
theorem badEvent : BadEvent := by
  intro p I hp hI hs ht x hx L hL c ε P hP i _
  obtain ⟨hfin, ⟨G, hG, h1⟩, hF⟩ := data hp hI hs ht hx hL hP
  obtain ⟨F, h2⟩ := hF i.s
  refine (core_null (c := c) (ε := ε) (i := i) hp hI ht hG h1 h2 .univ).congr (.of_forall fun ω => propext ?_)
  exact ⟨fun ⟨A, d, t, τ, a, _, b⟩ => ⟨A, d, t, τ, a, b⟩, fun ⟨A, d, t, τ, a, b⟩ => ⟨A, d, t, τ, a, trivial, b⟩⟩

end IGBlueprint.Lib.N79_1FedBev
