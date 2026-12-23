import IGBlueprint.Lib.N11_1WidTal
import IGBlueprint.Lib.N11_1WidRTop

/-! # Node 11.1 for wider gates: the laws of the records

`tallC` is the comparison with tall gates. Its excluded rectangles are smaller; that a record misses the old
excluded rectangles is put into the restriction `keep`. So the laws of the records are the old ones
(`tall_law`), and so are the bank means (`tall_means`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Wid

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin (half_compact Same)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N4_1Parts (Good)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.Wid (Hh one_le_Hh Hh_pos Hh_ne Tall)

variable {n : ℕ} {N : ℕ} {B δ k : ℝ}

/-- A width of the gate `i`. -/
def wd (P : Partition n) (δ : ℝ) (i : Fin n) : ℝ :=
  if h : ∃ a ∈ Icc (min δ 1) 1, Width P δ i a then h.choose else 1

theorem wd_spec {P : Partition n} (h : Partition.valid' P N B δ) (i : Fin n) :
    min δ 1 ≤ wd P δ i ∧ Width P δ i (wd P δ i) := by
  have h1 := exists_width h i
  rw [wd, dite_eq_left h1]
  exact ⟨h1.choose_spec.1.1, h1.choose_spec.2⟩

/-- The records which miss the excluded rectangles, read in the core chart. -/
def Cn (P : Partition n) : Set Curve :=
  {e | Disjoint (mapOnTrace (closure half) P.core e).trace P.excluded}

theorem cn_meas {P : Partition n} (h : Partition.valid' P N B δ) : MeasurableSet (Cn P) := by
  have h1 : MeasurableSet {c : Curve | Disjoint c.trace P.excluded} := by
    rw [N11_1Rep.excluded_eq]
    simp only [disjoint_iUnion_right, ofPred_forall]
    refine MeasurableSet.iInter fun p => N19_1Rep.meas_miss ?_
    refine (IsCompact.image_of_continuousOn (isCompact_Icc.reProdIm isCompact_Icc) ?_).isClosed
    refine (h.2.2.1 p.1).1.mono fun z hz => ?_
    have h3 : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) := by positivity
    have h4 := abs_le.2 hz.1
    exact ⟨by linarith, hz.2⟩
  exact (measurable_mapOnTrace half_compact (core_cont h)) h1

theorem cn_iff {P : Partition n} (h : Partition.valid' P N B δ) {e : Curve} (he : e.trace ⊆ closure half) :
    e ∈ Cn P ↔ Disjoint (e.map P.core).trace P.excluded := by
  show Disjoint _ _ ↔ _
  rw [mapOnTrace_apply he]

theorem cn_same {P P' : Partition n} (h : Partition.valid' P N B δ) (h' : Partition.valid' P' N B δ)
    (hs : Same P P') {e : Curve} (he : e.trace ⊆ closure half) (hc : e ∈ Cn P) : e ∈ Cn P' := by
  rw [cn_iff h he, N19_2.trace_map_eq he (core_cont h)] at hc
  rw [cn_iff h' he, N19_2.trace_map_eq he (core_cont h')]
  rw [disjoint_left] at hc ⊢
  rintro _ ⟨q, hq, rfl⟩ hx
  exact hc (mem_image_of_mem _ hq) ((excl_iff h h' hs q (he hq)).2 hx)

variable [Tall]

/-- The comparison with tall gates. -/
def tallC (C : Comparison n) (δ : ℝ) : Wid.Comparison n where
  A t := tallP (C.A t) (wd (C.A t) δ)
  S := C.S
  keep := C.keep ∩ Cn (C.A false)

variable (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) {C : Comparison n} (hC : Comparison.valid' C N B δ)

include hC in
theorem same_t (t : Bool) : Same (C.A false) (C.A t) := by
  cases t
  · exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  · exact ⟨hC.2.2.1.1, hC.2.2.2.2.1⟩

include hH in
theorem hb_of {P : Partition n} (h : Partition.valid' P N B δ) (i : Fin n) : 1 ≤ Hh * wd P δ i := by
  rw [← hH]; exact mul_le_mul_of_nonneg_left (wd_spec h i).1 Hh_pos.le

include hδ in
theorem wd_eq {P P' : Partition n} (h : Partition.valid' P N B δ) (h' : Partition.valid' P' N B δ)
    {i : Fin n} (he : EqOn (P.place i) (P'.place i) withRails) : wd P δ i = wd P' δ i :=
  width_unique he hδ hδ (wd_spec h i).2 (wd_spec h' i).2

include hH hδ in
theorem place_tall {P P' : Partition n} (h : Partition.valid' P N B δ) (h' : Partition.valid' P' N B δ)
    {i : Fin n} (he : EqOn (P.place i) (P'.place i) withRails) :
    EqOn ((tallP P (wd P δ)).place i) ((tallP P' (wd P' δ)).place i) Wid.withRails := fun z hz => by
  show P.place i (sig (wd P δ i) z) = P'.place i (sig (wd P' δ i) z)
  rw [← wd_eq hδ h h' he]
  exact he (sig_rails (hb_of hH h i) hz)

include hH hδ hC

/-- **The comparison with tall gates is valid.** -/
theorem tallC_valid : (tallC C δ).valid N B (δ / Hh) := by
  have hv := hC.2.2.2.1
  have hb := fun t => hb_of hH (hv t)
  obtain ⟨s1, s2, s3⟩ := hC.2.2.1
  refine ⟨hC.1, hC.2.1.inter (cn_meas (hv false)), ⟨s1, fun z hz hw => s2 z hz ?_, s3.imp id ?_⟩,
    fun t => tall_valid (hb t) (hv t) fun i => (wd_spec (hv t) i).2,
    fun i => place_tall hH hδ (hv false) (hv true) (hC.2.2.2.2.1 i), fun i z hz => ?_⟩
  · intro hw'
    refine hw ?_
    show (C.A false).core z ∈ (tallP (C.A false) (wd (C.A false) δ)).wall
    rw [tall_wall (hb false)]; exact hw'
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, (tall_cap (hb false) (hv false) i pole).2 h1, (tall_cap (hb true) (hv true) i pole).2 h2⟩
  · have h1 := hC.2.2.2.2.2 i _ (sig_edge (hb false i) hz)
    show (C.A false).d.sameReading (C.A true).d ((C.A false).gate i (sig (wd (C.A false) δ i) z))
      ((C.A true).gate i (sig (wd (C.A true) δ i) z))
    rw [← wd_eq hδ (hv false) (hv true) (hC.2.2.2.2.1 i)]
    exact h1

/-- The reading of the curve is almost surely measurable, and the old confinement is the new one with the
restriction. -/
theorem conf_ae (hk : ordinary k) (t : Bool) : AEMeasurable ((C.A t).read C.S) (chordal k (C.A t).d.w) ∧
    ∀ᵐ c ∂chordal k (C.A t).d.w, ((C.A t).confined C.S c ↔
      ((tallC C δ).A t).confined C.S c ∧ (C.A t).read C.S c ∈ Cn (C.A false)) := by
  have hv := hC.2.2.2.1
  have hb := hb_of hH (hv t)
  have hT : ((tallC C δ).A t).valid N B (δ / Hh) := (tallC_valid hH hδ hC).2.2.2.1 t
  have hw : (C.A t).d.w.ready := (hv t).1.1
  have hr : ((tallC C δ).A t).read C.S = (C.A t).read C.S := funext fun c => tall_read hb _ _ c
  obtain ⟨Ω, _, hs, Q, hQ, _, _, _, _, β, _, _, hcp⟩ := N11_1FinKer.exists_canon hk.1 hw.1
  obtain ⟨F, X, hG⟩ : ∃ F X, Good k ((tallC C δ).A t).d.w Q F X β :=
    ⟨_, _, N11_1FinKer.good_of_coupling hk.1 hw.1 hcp⟩
  obtain ⟨r, r1, r2⟩ := Wid.N11_1Rep.exists_rd hk hT hC.1 hG
  rw [hr] at r2
  refine ⟨⟨r, r1, r2.mono fun c h => h.1.symm⟩, r2.mono ?_⟩
  rintro c ⟨-, a, ha, rfl⟩
  obtain ⟨h1, h2, -⟩ := Wid.N11_1Rep.read_cut hT hC.1 ha.reg ha.simple.1
  rw [hr] at h1 h2
  have h3 : (C.A t).read C.S a.path ∈ Cn (C.A false) ↔
      Disjoint (((C.A t).read C.S a.path).map (C.A t).core).trace (C.A t).excluded := by
    rw [← cn_iff (hv t) h1]
    exact ⟨cn_same (hv false) (hv t) (same_t hC t) h1, cn_same (hv t) (hv false) (same_t hC t).symm h1⟩
  rw [h3]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    show (((((tallC C δ).A t).read C.S a.path).map (C.A t).core).Prefix a.path) ∧ Disjoint
      ((((tallC C δ).A t).read C.S a.path).map (C.A t).core).trace ((tallC C δ).A t).excluded
    rw [hr]
    exact ⟨h.1, h.2.mono_right (tall_excl hb _)⟩
  · exact fun h => ⟨h2, h.2⟩

/-- The kept confined curves are the same. -/
theorem kept_ae (hk : ordinary k) (t : Bool) :
    {c | (C.A t).confined C.S c ∧ (C.A t).read C.S c ∈ C.keep} =ᵐ[chordal k (C.A t).d.w]
      {c | ((tallC C δ).A t).confined C.S c ∧ ((tallC C δ).A t).read C.S c ∈ (tallC C δ).keep} := by
  have hr : ((tallC C δ).A t).read C.S = (C.A t).read C.S :=
    funext fun c => tall_read (hb_of hH (hC.2.2.2.1 t)) _ _ c
  filter_upwards [(conf_ae hH hδ hC hk t).2] with c hc
  refine propext ?_
  show _ ∧ _ ↔ _ ∧ ((tallC C δ).A t).read C.S c ∈ C.keep ∩ Cn (C.A false)
  rw [hr, hc]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

theorem tall_law (hk : ordinary k) (t : Bool) : (tallC C δ).law k t = C.law k t := by
  have hr : ((tallC C δ).A t).read C.S = (C.A t).read C.S :=
    funext fun c => tall_read (hb_of hH (hC.2.2.2.1 t)) _ _ c
  have hm := (conf_ae hH hδ hC hk t).1
  have key : ∀ (A : Set Curve) {K : Set Curve}, MeasurableSet K →
      (((chordal k (C.A t).d.w).restrict A).map ((C.A t).read C.S)).restrict K =
        ((chordal k (C.A t).d.w).restrict {c | c ∈ A ∧ (C.A t).read C.S c ∈ K}).map ((C.A t).read C.S) := by
    intro A K hK
    rw [Measure.restrict_map_of_aemeasurable hm.restrict hK,
      Measure.restrict_restrict₀ (hm.restrict.nullMeasurableSet_preimage hK)]
    congr 2
    ext c; exact and_comm
  have h1 : (tallC C δ).law k t = (((chordal k (C.A t).d.w).restrict {c | ((tallC C δ).A t).confined C.S c}).map
      ((C.A t).read C.S)).restrict (tallC C δ).keep := by
    rw [← hr]; rfl
  have h2 : C.law k t = (((chordal k (C.A t).d.w).restrict {c | (C.A t).confined C.S c}).map
      ((C.A t).read C.S)).restrict C.keep := rfl
  have h3 := Measure.restrict_congr_set (kept_ae hH hδ hC hk t)
  rw [hr] at h3
  rw [h1, h2, key _ hC.2.1, key _ (tallC_valid hH hδ hC).2.1]
  exact congrArg (Measure.map _) h3.symm

theorem tall_means (hk : ordinary k) {ok : Set Curve} {m : Bool → Curve → ℂ → ℝ}
    (h : Wid.N11_1Rep.bankMeans (tallC C δ) k ok m) : N11_1Rep.bankMeans C k ok m := by
  intro t
  have hr : ((tallC C δ).A t).read C.S = (C.A t).read C.S :=
    funext fun c => tall_read (hb_of hH (hC.2.2.2.1 t)) _ _ c
  have hw : (C.A t).d.w.ready := (hC.2.2.2.1 t).1.1
  have hq : Measure.QuasiMeasurePreserving Prod.fst (paired k (C.A t).d.w) (chordal k (C.A t).d.w) :=
    ⟨measurable_fst, by rw [N4_5ZT.paired_fst hk.1 hw.1]⟩
  have hR : (paired k (C.A t).d.w).restrict {x | (C.A t).confined C.S x.1 ∧ (C.A t).read C.S x.1 ∈ C.keep} =
      (paired k (C.A t).d.w).restrict {x | ((tallC C δ).A t).confined C.S x.1 ∧
        ((tallC C δ).A t).read C.S x.1 ∈ (tallC C δ).keep} :=
    Measure.restrict_congr_set (hq.preimage_ae_eq (kept_ae hH hδ hC hk t))
  obtain ⟨K, hK, hK'⟩ := h t
  refine ⟨K, ?_, hK'⟩
  rw [hR, ← hr]
  exact hK

end IGBlueprint.Lib.N11_1Wid
