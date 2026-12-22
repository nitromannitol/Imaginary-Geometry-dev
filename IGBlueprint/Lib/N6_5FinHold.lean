import IGBlueprint.Lib.N6_5FinFront
import IGBlueprint.Lib.N14_1RecordRead

/-!
# Node 6.5: a resampled curve changed between a visit and a contact

`holder_move`: let `x` be resampled beside the holder `c` on the side `σ`, let `K` be a closed set
inside the half-plane and `z = c.run T` a contact of `c` with the shore of `σ`. A class of curves
given by the part up to the first visit of `K` and by the part after `z` is null as soon as its
members with no point of the far shore between the two are null.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {σ : Side} {c : Curve} {k b : ℝ} {w : Word}

/-- Only finitely many disks between two inner contact times reach the far shore. -/
theorem bad_finite (hc : Good c) {a T : ℝ} (ha : 0 < a) (hT1 : T < 1) :
    {i : Disks σ c | a ≤ (representative i).first ∧ (representative i).last ≤ T ∧
      ¬Disjoint (closure (onSphere i.val)) (shore σ.opp)}.Finite := by
  set B := {i : Disks σ c | a ≤ (representative i).first ∧ (representative i).last ≤ T ∧
      ¬Disjoint (closure (onSphere i.val)) (shore σ.opp)} with hB
  have key : {i : Disks σ c | i ∈ B ∧ (representative i).first ∈ Icc a T}.Finite := by
    refine isCompact_Icc.induction_on (p := fun s =>
      {i : Disks σ c | i ∈ B ∧ (representative i).first ∈ s}.Finite) ?_ ?_ ?_ ?_
    · simp
    · intro s t hst ht
      exact ht.subset fun i hi => ⟨hi.1, hst hi.2⟩
    · intro s t hs ht
      refine (hs.union ht).subset fun i hi => ?_
      rcases hi.2 with h | h
      · exact Or.inl ⟨hi.1, h⟩
      · exact Or.inr ⟨hi.1, h⟩
    · intro t ht
      have ht0 : 0 < t := ha.trans_le ht.1
      have ht1 : t < 1 := ht.2.trans_lt hT1
      rcases time_cases (σ := σ) hc ⟨ht0.le, ht1.le⟩ with hct | ⟨j, hj⟩
      · have hU : (shore σ.opp)ᶜ ∈ 𝓝 (c.run t) :=
          isClosed_closure.isOpen_compl.mem_nhds (contact_far hc hct ht0 ht1)
        obtain ⟨δ, hδ, hd⟩ := small_disk hc hct hU
        refine ⟨Ioo (t - δ / 2) (t + δ / 2), mem_nhdsWithin_of_mem_nhds
          (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
        refine Set.Subsingleton.finite fun i hi j hj => ?_
        have far : ∀ i : Disks σ c, i ∈ B → (representative i).first ∈ Ioo (t - δ / 2) (t + δ / 2) →
            t + δ * 3 / 4 ∈ Ioo (representative i).first (representative i).last := by
          intro i hi hif
          refine ⟨by linarith [hif.2], ?_⟩
          by_contra hn
          have h1 := hd _ (rep_info i).1 (rep_info i).2.1 (by linarith [hif.1])
            (by linarith [not_lt.1 hn])
          rw [(rep_info i).2.2] at h1
          exact hi.2.2 (disjoint_left.2 fun z hz hs => h1 hz hs)
        exact disk_eq hc (far i hi.1 hi.2) (far j hj.1 hj.2)
      · refine ⟨Ioo (representative j).first (representative j).last,
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hj.1 hj.2), ?_⟩
        refine (Set.finite_empty).subset fun i hi => ?_
        exact absurd (first_contact i)
          (disjoint_left.1 (gap_left hc (rep_info j).1 (rep_info j).2.1) hi.2)
  exact key.subset fun i hi => ⟨hi, hi.1, (rep_mem i).2.2.le.trans hi.2.1⟩

/-- The curve visits `K` before the point `z` and is off `S` in between. -/
def Mid (K : Set Sph) (z : Sph) (S : Set Sph) (x : Curve) : Prop :=
  x.firstTime K < x.firstTime {z} ∧ Disjoint (x.part (x.firstTime K) (x.firstTime {z})).trace S

/-- The part up to the first visit of `K` and the part after the point `z`. -/
def ends (K : Set Sph) (z : Sph) (x : Curve) : Curve × Curve :=
  (x.through K, x.part (x.firstTime {z}) 1)

theorem measurable_ends {K : Set Sph} (hK : IsClosed K) :
    Measurable fun q : Curve × Sph => ends K q.2 q.1 := by
  have h1 : Measurable fun q : Curve × Sph => q.1.through K :=
    (N2_9.measurable_through hK).comp measurable_fst
  have h2 : Measurable fun q : Curve × Sph => q.1.firstTime {q.2} :=
    N14_1.measurable_firstTime_point
  have h3 : Measurable fun q : Curve × Sph => (q.1, q.1.firstTime {q.2}, (1 : ℝ)) :=
    measurable_fst.prodMk (h2.prodMk measurable_const)
  have h4 : Measurable fun q : Curve × Sph => q.1.part (q.1.firstTime {q.2}) 1 :=
    CurveMeas.measurable_part.comp h3
  exact h1.prodMk h4

theorem measurableSet_mid {K S : Set Sph} (hK : IsClosed K) (hS : IsClosed S) :
    MeasurableSet {q : Curve × Sph | Mid K q.2 S q.1} := by
  have h1 : Measurable fun q : Curve × Sph => q.1.firstTime K :=
    (N2_9.measurable_firstTime hK).comp measurable_fst
  have h2 : Measurable fun q : Curve × Sph => q.1.firstTime {q.2} :=
    N14_1.measurable_firstTime_point
  have hp : Measurable fun q : Curve × Sph => q.1.part (q.1.firstTime K) (q.1.firstTime {q.2}) :=
    CurveMeas.measurable_part.comp (measurable_fst.prodMk (h1.prodMk h2))
  exact (measurableSet_lt h1 h2).inter (hp (N6_3Fin.measurableSet_miss hS))

theorem pair_const (z : Sph) : Measurable fun x : Curve => (x, z) :=
  measurable_id.prodMk measurable_const

variable (hc : Good c) {K : Set Sph} {T : ℝ} {A : Set (Curve × Curve)} {q : Disks σ c}

/-- The families of pieces with the visit of `K` in the disk `q` and with ends in `A`. -/
def Cls (K : Set Sph) (T : ℝ) (A : Set (Curve × Curve)) (q : Disks σ c) :
    Set (Disks σ c → Curve) :=
  {Y | (∀ i, Piece c i (Y i)) ∧ Front K Y q ∧ ends K (c.run T) (glue hc Y) ∈ A}

include hc in
theorem measurableSet_pieces : MeasurableSet {Y : Disks σ c → Curve | ∀ i, Piece c i (Y i)} := by
  have := countable_disks (σ := σ) hc
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply (X := fun _ : Disks σ c => Curve) i) (measurableSet_piece i)

include hc in
theorem measurableSet_front (hK : IsClosed K) :
    MeasurableSet {Y : Disks σ c → Curve | Front K Y q} := by
  have := countable_disks (σ := σ) hc
  have hmiss := N6_3Fin.measurableSet_miss hK
  have h1 : MeasurableSet {Y : Disks σ c → Curve | (Y q).firstTime K < 1} := measurableSet_lt
    ((N2_9.measurable_firstTime hK).comp (measurable_pi_apply q)) measurable_const
  suffices h2 : MeasurableSet {Y : Disks σ c → Curve | ∀ i : Disks σ c,
      (representative i).last ≤ (representative q).first → Disjoint (Y i).trace K} from h1.inter h2
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : (representative i).last ≤ (representative q).first
  · have h3 : MeasurableSet {Y : Disks σ c → Curve | Disjoint (Y i).trace K} :=
      measurable_pi_apply (X := fun _ : Disks σ c => Curve) i hmiss
    simpa only [hi, true_imp_iff] using h3
  · simp [hi]

theorem measurableSet_cls (hK : IsClosed K) (hA : MeasurableSet A) :
    MeasurableSet (Cls hc K T A q) :=
  (measurableSet_pieces hc).inter ((measurableSet_front hc hK).inter
    (measurable_glue hc (((measurable_ends hK).comp (pair_const (c.run T))) hA)))

/-- Families with the same pieces outside the middle have the same ends. -/
theorem ends_eq (hK : IsClosed K) (hKh : K ⊆ half) (hT : T ∈ contacts σ c) (hT1 : T < 1)
    {Y Y' : Disks σ c → Curve} (hY : ∀ i, Piece c i (Y i)) (hY' : ∀ i, Piece c i (Y' i))
    (hf : Front K Y q) (hf' : Front K Y' q)
    (h1 : ∀ i : Disks σ c, (representative i).last ≤ (representative q).first → Y i = Y' i)
    (h2 : (Y q).through K = (Y' q).through K)
    (h3 : ∀ i : Disks σ c, T ≤ (representative i).first → Y i = Y' i) :
    ends K (c.run T) (glue hc Y) = ends K (c.run T) (glue hc Y') := by
  rw [glue_eq hc hY, glue_eq hc hY']
  exact Prod.ext (front_through hc hY hY' hK hKh hf hf' h1 h2) (tail_eq hc hY hY' hT hT1 h3)

/-- Changing a middle piece. -/
theorem cls_update (hK : IsClosed K) (hKh : K ⊆ half) (hT : T ∈ contacts σ c) (hT1 : T < 1)
    {i : Disks σ c} (h1 : (representative q).last ≤ (representative i).first)
    (h2 : (representative i).last ≤ T) {Y : Disks σ c → Curve} (hY : Y ∈ Cls hc K T A q)
    {ζ : Curve} (hζ : Piece c i ζ) : Function.update Y i ζ ∈ Cls hc K T A q := by
  have hYG' : ∀ j, Piece c j (Function.update Y i ζ j) := fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hζ
    · rw [Function.update_of_ne hj]; exact hY.1 j
  have hbefore : ∀ j : Disks σ c, (representative j).last ≤ (representative q).first → j ≠ i := by
    rintro j hj rfl
    exact absurd (((rep_mem j).2.2.trans_le hj).trans (rep_mem q).2.2) (not_lt.2 h1)
  have hafter : ∀ j : Disks σ c, T ≤ (representative j).first → j ≠ i := by
    rintro j hj rfl
    exact absurd ((rep_mem j).2.2.trans_le h2) (not_lt.2 hj)
  have hqi : q ≠ i := by
    rintro rfl
    exact absurd (rep_mem q).2.2 (not_lt.2 h1)
  have hqe : Function.update Y i ζ q = Y q := Function.update_of_ne hqi _ _
  have hfr : Front K (Function.update Y i ζ) q :=
    ⟨by rw [hqe]; exact hY.2.1.1, fun j hj => by
      rw [Function.update_of_ne (hbefore j hj)]; exact hY.2.1.2 j hj⟩
  refine ⟨hYG', hfr, ?_⟩
  rw [ends_eq hc hK hKh hT hT1 hYG' hY.1 hfr hY.2.1
    (fun j hj => Function.update_of_ne (hbefore j hj) _ _) (by rw [hqe])
    (fun j hj => Function.update_of_ne (hafter j hj) _ _)]
  exact hY.2.2

/-- Changing the piece of the visit, when the bad middle pieces are off the far shore. -/
theorem cls_tip (hK : IsClosed K) (hKh : K ⊆ half) (hT : T ∈ contacts σ c) (hT1 : T < 1)
    (hqT : (representative q).last ≤ T) {Y : Disks σ c → Curve} {ζ ζ' : Curve}
    (hY : Function.update Y q ζ ∈ Cls hc K T A q)
    (hbad : ∀ i : Disks σ c, (representative q).last ≤ (representative i).first →
      (representative i).last ≤ T → ¬Disjoint (closure (onSphere i.val)) (shore σ.opp) →
      Disjoint (Function.update Y q ζ i).trace (shore σ.opp))
    (hp' : Piece c q ζ') (hoff : Off K (shore σ.opp) ζ') (hthr : ζ'.through K = ζ.through K) :
    ends K (c.run T) (glue hc (Function.update Y q ζ')) ∈ A ∧
      Mid K (c.run T) (shore σ.opp) (glue hc (Function.update Y q ζ')) := by
  obtain ⟨hYG', hfr, hYA⟩ := hY
  set Y1 := Function.update Y q ζ with hY1
  set Y2 := Function.update Y q ζ' with hY2
  have e1 : Y1 q = ζ := by simp [hY1]
  have e2 : Y2 q = ζ' := by simp [hY2]
  have e3 : ∀ j, j ≠ q → Y2 j = Y1 j := fun j hj => by
    rw [hY1, hY2, Function.update_of_ne hj, Function.update_of_ne hj]
  have hYG2 : ∀ j, Piece c j (Y2 j) := fun j => by
    by_cases hj : j = q
    · subst hj; rw [e2]; exact hp'
    · rw [e3 j hj]; exact hYG' j
  have hbefore : ∀ j : Disks σ c, (representative j).last ≤ (representative q).first → j ≠ q := by
    rintro j hj rfl
    exact absurd (rep_mem j).2.2 (not_lt.2 hj)
  have hafter : ∀ j : Disks σ c, (representative q).last ≤ (representative j).first → j ≠ q := by
    rintro j hj rfl
    exact absurd (rep_mem j).2.2 (not_lt.2 hj)
  have hfr2 : Front K Y2 q := ⟨by rw [e2]; exact hoff.1, fun j hj => by
    rw [e3 j (hbefore j hj)]; exact hfr.2 j hj⟩
  refine ⟨?_, ?_⟩
  · rw [ends_eq hc hK hKh hT hT1 hYG2 hYG' hfr2 hfr (fun j hj => e3 j (hbefore j hj))
      (by rw [e1, e2]; exact hthr) (fun j hj => e3 j (hafter j (hqT.trans hj)))]
    exact hYA
  · rw [glue_eq hc hYG2]
    refine front_middle hc hYG2 hK hKh hfr2 hT hqT hT1 (by rw [e2]; exact hoff) fun i h1 h2 => ?_
    by_cases hd : Disjoint (closure (onSphere i.val)) (shore σ.opp)
    · exact hd.mono_left (hYG2 i).2.2.2
    · rw [e3 i (hafter i h1)]
      exact hbad i h1 h2 hd

/-- **One disk of the visit.** -/
theorem cls_null (hk : flowing k) (hw : w.legal) (hb : -2 < b) (hK : IsClosed K) (hKh : K ⊆ half)
    (hT : T ∈ contacts σ c) (hT1 : T < 1) (hqT : (representative q).last ≤ T)
    (hA : MeasurableSet A)
    (h : armProd k w b σ c {Y | ends K (c.run T) (glue hc Y) ∈ A ∧
      Mid K (c.run T) (shore σ.opp) (glue hc Y)} = 0) :
    armProd k w b σ c (Cls hc K T A q) = 0 := by
  have ho := flow_ordinary hk
  have := countable_disks (σ := σ) hc
  have : ∀ i : Disks σ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm ho.1 hw hb
  have hSh : IsClosed (shore σ.opp) := isClosed_closure
  have hqpos : 0 < (representative q).last := (rep_mem q).1.1.trans_lt (rep_mem q).2.2
  set F := (bad_finite (σ := σ) hc hqpos hT1).toFinset with hF
  have hFmem : ∀ i, i ∈ F ↔ (representative q).last ≤ (representative i).first ∧
      (representative i).last ≤ T ∧ ¬Disjoint (closure (onSphere i.val)) (shore σ.opp) := fun i => by
    rw [hF, Set.Finite.mem_toFinset]; rfl
  have hDm : MeasurableSet {ζ : Curve | Disjoint ζ.trace (shore σ.opp)} :=
    N6_3Fin.measurableSet_miss hSh
  have hSm := measurableSet_cls hc (T := T) (q := q) hK hA
  refine product_steps F hSm (D := fun _ => {ζ | Disjoint ζ.trace (shore σ.opp)})
    (fun i _ => hDm) (fun i hi => ?_)
    (G := fun i => {ζ | Piece c i ζ}) (fun i _ => ae_piece ho hc hw hb i)
    (fun i hi Y hY ζ hζ => cls_update hc hK hKh hT hT1 ((hFmem i).1 hi).1 ((hFmem i).1 hi).2.1
      hY hζ) ?_
  · have hi' := (hFmem i).1 hi
    have hi0 : 0 < (representative i).first := hqpos.trans_le hi'.1
    exact arm_off hk hw hb i hSh shore_half
      (contact_far hc (first_contact i) hi0 (((rep_mem i).2.2.trans_le hi'.2.1).trans hT1))
      (contact_far hc (last_contact i) (hi0.trans (rep_mem i).2.2) (hi'.2.1.trans_lt hT1))
  · have hSm' : MeasurableSet {Y | Y ∈ Cls hc K T A q ∧
        ∀ i ∈ F, Y i ∈ {ζ : Curve | Disjoint ζ.trace (shore σ.opp)}} := by
      have e : {Y | Y ∈ Cls hc K T A q ∧
          ∀ i ∈ F, Y i ∈ {ζ : Curve | Disjoint ζ.trace (shore σ.opp)}} = Cls hc K T A q ∩
          ⋂ i ∈ F, (fun Y : Disks σ c → Curve => Y i) ⁻¹' {ζ | Disjoint ζ.trace (shore σ.opp)} := by
        ext Y; simp
      rw [e]
      exact hSm.inter (Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i hDm)
    refine product_step (μ := armLaw k w b) q hSm' h fun Y hY => ?_
    have hN : armLaw k w b q ({ζ | ends K (c.run T) (glue hc (Function.update Y q ζ)) ∈ A ∧
        Mid K (c.run T) (shore σ.opp) (glue hc (Function.update Y q ζ))} ∪
        {ζ | ¬Piece c q ζ}) = 0 := by
      refine measure_union_null ?_ (ae_piece ho hc hw hb q)
      rw [measure_eq_zero_iff_ae_notMem]
      exact hY
    have hlq : c.run (representative q).last ∉ shore σ.opp :=
      contact_far hc (last_contact q) hqpos (hqT.trans_lt hT1)
    filter_upwards [arm_move hk hw hb q hK hKh hSh shore_half hlq hN] with ζ hζ hYS
    have hζ1 : ζ.firstTime K < 1 := by simpa using hYS.1.2.1.1
    obtain ⟨ζ', hN', hoff, hthr⟩ := hζ hζ1
    have hp' : Piece c q ζ' := by
      by_contra hn
      exact hN' (Or.inr hn)
    exact hN' (Or.inl (cls_tip hc hK hKh hT hT1 hqT hYS.1
      (fun i h1 h2 h3 => hYS.2 i ((hFmem i).2 ⟨h1, h2, h3⟩)) hp' hoff hthr))

theorem cls_cover (hK : IsClosed K) (hKh : K ⊆ half) (hT : T ∈ contacts σ c)
    {Y : Disks σ c → Curve} (h1 : ends K (c.run T) (glue hc Y) ∈ A)
    (h2 : (glue hc Y).firstTime K < (glue hc Y).firstTime {c.run T}) :
    Y ∈ {Y : Disks σ c → Curve | ¬∀ i, Piece c i (Y i)} ∪
      ⋃ q : {q : Disks σ c // (representative q).last ≤ T}, Cls hc K T A q.1 := by
  by_cases hYG : ∀ i, Piece c i (Y i)
  · right
    have h2' := h2
    rw [glue_eq hc hYG] at h2'
    obtain ⟨q, hq1, hq2⟩ := front_exists hc hYG hK hKh hT h2'
    exact mem_iUnion.2 ⟨⟨q, hq2⟩, hYG, hq1, h1⟩
  · exact Or.inl hYG

theorem product_null (hk : flowing k) (hw : w.legal) (hb : -2 < b)
    (hK : IsClosed K) (hKh : K ⊆ half) (hT : T ∈ contacts σ c) (hT1 : T < 1)
    (hA : MeasurableSet A)
    (h : armProd k w b σ c {Y | ends K (c.run T) (glue hc Y) ∈ A ∧
      Mid K (c.run T) (shore σ.opp) (glue hc Y)} = 0) :
    armProd k w b σ c {Y : Disks σ c → Curve | ends K (c.run T) (glue hc Y) ∈ A ∧
      (glue hc Y).firstTime K < (glue hc Y).firstTime {c.run T}} = 0 := by
  have := countable_disks (σ := σ) hc
  have h1 : armProd k w b σ c {Y : Disks σ c → Curve | ¬∀ i, Piece c i (Y i)} = 0 :=
    ae_pieces (flow_ordinary hk) hc hw hb
  have h2 : ∀ q : {q : Disks σ c // (representative q).last ≤ T},
      armProd k w b σ c (Cls hc K T A q.1) = 0 :=
    fun q => cls_null hc hk hw hb hK hKh hT hT1 q.2 hA h
  have h3 := measure_union_null h1 (measure_iUnion_null h2)
  refine measure_mono_null ?_ h3
  intro Y hY
  exact cls_cover hc hK hKh hT hY.1 hY.2

theorem measurable_ends_at (hK : IsClosed K) (z : Sph) : Measurable (ends K z) := by
  have h := (measurable_ends hK).comp (pair_const z)
  exact h

theorem measurable_first_at (z : Sph) : Measurable fun x : Curve => x.firstTime {z} := by
  have h := N14_1.measurable_firstTime_point.comp (pair_const z)
  exact h

theorem measurableSet_mid_at (hK : IsClosed K) (z : Sph) :
    MeasurableSet {x | Mid K z (shore σ.opp) x} := by
  have h := pair_const z (measurableSet_mid hK (S := shore σ.opp) isClosed_closure)
  exact h

/-- **Changing a resampled curve between a visit and a contact.** -/
theorem holder_move (hk : flowing k) (hw : w.legal) (hb : -2 < b)
    (hK : IsClosed K) (hKh : K ⊆ half) (hT : T ∈ contacts σ c) (hT1 : T < 1)
    (hA : MeasurableSet A)
    (h : N5_3Fin.resample k w b σ hc
      {x | ends K (c.run T) x ∈ A ∧ Mid K (c.run T) (shore σ.opp) x} = 0) :
    N5_3Fin.resample k w b σ hc
      {x | ends K (c.run T) x ∈ A ∧ x.firstTime K < x.firstTime {c.run T}} = 0 := by
  have hglue := measurable_glue (σ := σ) hc
  have hE : Measurable (ends K (c.run T)) := measurable_ends_at hK _
  have hfz : Measurable fun x : Curve => x.firstTime {c.run T} := measurable_first_at _
  have hMid : MeasurableSet {x | Mid K (c.run T) (shore σ.opp) x} := measurableSet_mid_at hK _
  have hm1 : MeasurableSet {x | ends K (c.run T) x ∈ A ∧ Mid K (c.run T) (shore σ.opp) x} :=
    (hE hA).inter hMid
  have hm2 : MeasurableSet {x : Curve | ends K (c.run T) x ∈ A ∧
      x.firstTime K < x.firstTime {c.run T}} :=
    (hE hA).inter (measurableSet_lt (N2_9.measurable_firstTime hK) hfz)
  rw [N5_3Fin.resample, Measure.map_apply hglue hm1] at h
  rw [N5_3Fin.resample, Measure.map_apply hglue hm2]
  exact product_null hc hk hw hb hK hKh hT hT1 hA h

end IGBlueprint.Lib.N6_5Fin
