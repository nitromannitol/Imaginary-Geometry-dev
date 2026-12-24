import IGBlueprint.Lib.N50_2FinTmb
import IGBlueprint.Lib.N29_16FinSelect

/-!
# Node 50.2, `MeasStep`: the relation is analytic

`open_Ot`: the component outside depends lower semicontinuously on the set. `meas_co`: the projection of the intersection of a closed and an open set
along a σ-compact space is Borel. With them each condition of `OkE` is Borel (`meas_Ok`), and `RelB` is an analytic relation (`rel_analytic`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-! ### The component outside -/

/-- A small connected neighborhood with its closure in an open set. -/
theorem nb_conn {O : Set Sph} (hO : IsOpen O) {c : Sph} (hc : c ∈ O) : ∃ V, IsOpen V ∧ IsPreconnected V ∧ c ∈ V ∧ closure V ⊆ O := by
  obtain ⟨t, ht, htc, hs⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hc)
  refine ⟨connectedComponentIn (interior t) c, isOpen_interior.connectedComponentIn, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 ht), ?_⟩
  exact (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) htc).trans hs

/-- Two points of a region lie in a compact connected part. -/
theorem ex_cpt {O : Set Sph} (hO : IsOpen O) (hp : IsPreconnected O) {a c : Sph} (ha : a ∈ O) (hc : c ∈ O) :
    ∃ L, IsCompact L ∧ IsPreconnected L ∧ a ∈ L ∧ L ⊆ O ∧ L ∈ 𝓝 c := by
  let A : Set Sph := {c | ∃ L, IsCompact L ∧ IsPreconnected L ∧ a ∈ L ∧ L ⊆ O ∧ L ∈ 𝓝 c}
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun c ⟨L, h1, h2, h3, h4, h5⟩ => ?_
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 h5)] with d hd
    exact ⟨L, h1, h2, h3, h4, mem_interior_iff_mem_nhds.1 hd⟩
  refine hp.subset_of_closure_inter_subset hA ⟨a, ha, ?_⟩ ?_ hc
  · obtain ⟨V, h1, h2, h3, h4⟩ := nb_conn hO ha
    exact ⟨closure V, isClosed_closure.isCompact, h2.closure, subset_closure h3, h4, mem_of_superset (h1.mem_nhds h3) subset_closure⟩
  · rintro d ⟨hd, hdO⟩
    obtain ⟨V, h1, h2, h3, h4⟩ := nb_conn hO hdO
    obtain ⟨b, hbV, L, l1, l2, l3, l4, l5⟩ := mem_closure_iff.1 hd V h1 h3
    refine ⟨L ∪ closure V, l1.union isClosed_closure.isCompact, l2.union b (mem_of_mem_nhds l5) (subset_closure hbV) h2.closure, Or.inl l3,
      union_subset l4 h4, mem_of_superset (h1.mem_nhds h3) (subset_closure.trans subset_union_right)⟩

theorem open_Ot {X : Type} [TopologicalSpace X] {K : X → Set Sph} (hK : ∀ x, IsClosed (K x))
    (hu : ∀ L : Set Sph, IsClosed L → IsOpen {x | Disjoint (K x) L}) : IsOpen {p : X × Sph | p.2 ∈ Ot (K p.1)} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨x, c⟩ hc
  have hn : north (-1) ∈ (K x)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨c, hc⟩
  obtain ⟨L, l1, l2, l3, l4, l5⟩ := ex_cpt (hK x).isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hn) hc
  have hd : Disjoint (K x) L := disjoint_left.2 fun w hw hw' => connectedComponentIn_subset _ _ (l4 hw') hw
  filter_upwards [prod_mem_nhds ((hu L l1.isClosed).mem_nhds hd) l5] with p hp
  exact l2.subset_connectedComponentIn l3 (fun w hw hw' => disjoint_left.1 hp.1 hw' hw) hp.2

theorem open_disj {L : Set Sph} (hL : IsClosed L) : IsOpen {x : RawCurve | Disjoint (range x) L} := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := I) (Y := Sph) isCompact_univ hL.isOpen_compl
  convert h using 1
  ext x
  constructor
  · intro h t _ ht; exact disjoint_left.1 h ⟨t, rfl⟩ ht
  · intro h; exact disjoint_left.2 (by rintro _ ⟨t, rfl⟩ ht; exact h (mem_univ t) ht)

/-! ### Projections -/

theorem closed_ex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] {S : Set (X × Y)} (hS : IsClosed S) :
    IsClosed {x | ∃ y, (x, y) ∈ S} := by
  have h := isClosedMap_fst_of_compactSpace _ hS
  convert h using 1
  ext x; constructor
  · rintro ⟨y, hy⟩; exact ⟨_, hy, rfl⟩
  · rintro ⟨⟨x', y⟩, hy, rfl⟩; exact ⟨y, hy⟩

theorem open_ex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set (X × Y)} (hS : IsOpen S) : IsOpen {x | ∃ y, (x, y) ∈ S} := by
  have h := isOpenMap_fst _ hS
  convert h using 1
  ext x; constructor
  · rintro ⟨y, hy⟩; exact ⟨_, hy, rfl⟩
  · rintro ⟨⟨x', y⟩, hy, rfl⟩; exact ⟨y, hy⟩

/-- **The projection of the intersection of a closed and an open set** along a σ-compact space is Borel. -/
theorem meas_co {X Y : Type} [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [MetrizableSpace Y] [SigmaCompactSpace Y] {C O : Set (X × Y)} (hC : IsClosed C) (hO : IsOpen O) :
    MeasurableSet {x | ∃ y, (x, y) ∈ C ∧ (x, y) ∈ O} := by
  let _ := metrizableSpaceMetric (X × Y)
  obtain ⟨F, h1, -, h3, -⟩ := hO.exists_iUnion_isClosed
  have e : {x | ∃ y, (x, y) ∈ C ∧ (x, y) ∈ O} = ⋃ n, {x | ∃ y, (x, y) ∈ C ∩ F n} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, ← h3]
    constructor
    · rintro ⟨y, a, b⟩; obtain ⟨n, hn⟩ := b; exact ⟨n, y, a, hn⟩
    · rintro ⟨n, y, a, b⟩; exact ⟨y, a, n, b⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_setOfPred.2 (N29_8Plane.meas_ex (hC.inter (h1 n)))

/-! ### The spaces -/

instance met_Khf : MetrizableSpace Khf := inferInstance
instance pol_G : PolishSpace C(Khf, ℂ) := LQGMetric.polishSpace_continuousMap _ _

/-- The paths with the pairs of curves. -/
abbrev Wrb := RawCurve × (Side → RawCurve)

instance cnt_side : Countable Side := by have := finite_side; exact inferInstance

instance pol_W : PolishSpace Wrb := inferInstance
instance pol_E : PolishSpace Edg := inferInstance
instance bor_W : BorelSpace Wrb := inferInstance
instance bor_E : BorelSpace Edg := inferInstance
instance bor_WE : BorelSpace (Wrb × Edg) := inferInstance

theorem cont_cv : Continuous cvD := cvD_emb.continuous
theorem cont_G : Continuous fun p : C(Khf, ℂ) × Khf => cvD (p.1 p.2) := cont_cv.comp (by fun_prop)
theorem cont_x : Continuous fun p : Wrb × I => p.1.1 p.2 := by fun_prop
theorem cont_P (s : Side) : Continuous fun p : Wrb × I => p.1.2 s p.2 := by
  have h : Continuous fun p : Wrb × I => (p.1.2 s, p.2) := ((continuous_apply s).comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  exact (ContinuousEval.continuous_eval (F := RawCurve) (X := I) (Y := Sph)).comp h

/-! ### The conditions of a disk are Borel -/

theorem open_halfK : IsOpen {y : Khf | y.1 ∈ half} := N1_1.isOpen_half.preimage continuous_subtype_val

theorem meas_not {X : Type} [MeasurableSpace X] {p q : X → Prop} (h : MeasurableSet {x | q x}) (e : ∀ x, p x ↔ ¬ q x) : MeasurableSet {x | p x} := by
  have : {x | p x} = {x | q x}ᶜ := by ext x; exact e x
  rw [this]; exact h.compl

theorem meas_ChtG : MeasurableSet {G : C(Khf, ℂ) | ChtG G} := by
  have h1 : MeasurableSet {G : C(Khf, ℂ) | ∀ y : Khf, y.1 ∈ half → cvD (G y) ∈ half} :=
    meas_not (meas_co (C := {p : C(Khf, ℂ) × Khf | cvD (p.1 p.2) ∈ halfᶜ}) (O := {p | p.2.1 ∈ half})
      (N1_1.isOpen_half.isClosed_compl.preimage cont_G) (open_halfK.preimage continuous_snd)) fun G => by
        push Not; exact forall_congr' fun y => ⟨fun h h' hh => h' (h hh), fun h hh => by by_contra h'; exact h h' hh⟩
  have h2 : MeasurableSet {G : C(Khf, ℂ) | ∀ y y' : Khf, y ≠ y' → G y ≠ G y'} :=
    meas_not (meas_co (C := {p : C(Khf, ℂ) × (Khf × Khf) | p.1 p.2.1 = p.1 p.2.2}) (O := {p | p.2.1 ≠ p.2.2})
      (isClosed_eq (by fun_prop) (by fun_prop)) (isOpen_ne_fun (by fun_prop) (by fun_prop))) fun G => by
        push Not
        exact ⟨fun h y e hn => h y.1 y.2 hn e, fun h y y' hn e => h (y, y') e hn⟩
  have h3 : MeasurableSet {G : C(Khf, ℂ) | DifferentiableOn ℂ (N29_8Plane.ext0 (G.comp inK)) H} :=
    (N29_8Plane.isClosed_diff.preimage (ContinuousMap.continuous_precomp inK)).measurableSet
  convert (h1.inter h2).inter h3 using 1
  ext G; exact ⟨fun h => ⟨⟨h.mem, h.inj⟩, h.hol⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- The points of the chart, of the path and of the two curves, with a further variable. -/
theorem cG {Z : Type} [TopologicalSpace Z] {f : Z → Khf} (hf : Continuous f) : Continuous fun p : (Wrb × Edg) × Z => cvD (p.1.2.1 (f p.2)) :=
  cont_G.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk (hf.comp continuous_snd))
theorem cP {Z : Type} [TopologicalSpace Z] (s : Side) {f : (Wrb × Edg) × Z → I} (hf : Continuous f) :
    Continuous fun p : (Wrb × Edg) × Z => p.1.1.2 s (f p) :=
  (cont_P s).comp ((continuous_fst.comp continuous_fst).prodMk hf)
theorem cσ (s : Side) : Continuous fun v : Wrb × Edg => v.2.2.2 s := by fun_prop

theorem meas_Ok : MeasurableSet {v : Wrb × Edg | OkE v.1.1 v.1.2 v.2} := by
  have h1 : MeasurableSet {v : Wrb × Edg | ChtG v.2.1} := (continuous_fst.comp continuous_snd).measurable meas_ChtG
  have h2 : ∀ s, MeasurableSet {v : Wrb × Edg | ∀ y : Khf, y.1 ∈ half → ∀ t, cvD (v.2.1 y) ≠ v.1.2 s t} := fun s =>
    meas_not (meas_co (C := {p : (Wrb × Edg) × (Khf × I) | cvD (p.1.2.1 p.2.1) = p.1.1.2 s p.2.2}) (O := {p | p.2.1.1 ∈ half})
      (isClosed_eq (cG continuous_fst) (cP s (continuous_snd.comp continuous_snd))) (open_halfK.preimage (continuous_fst.comp continuous_snd)))
      fun v => by
        push Not
        exact ⟨fun h y e hh => h y.1 hh y.2 e, fun h y hh t e => h (y, t) e hh⟩
  have cc : ∀ y : Khf, Continuous fun v : Wrb × Edg => cvD (v.2.1 y) := fun y =>
    cont_G.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have cx : Continuous fun v : Wrb × Edg => v.1.1 v.2.2.1.1 := cont_x.comp (g := fun p : Wrb × I => p.1.1 p.2) (f := fun v : Wrb × Edg => (v.1, v.2.2.1.1)) (by fun_prop)
  have cx' : Continuous fun v : Wrb × Edg => v.1.1 v.2.2.1.2 := cont_x.comp (g := fun p : Wrb × I => p.1.1 p.2) (f := fun v : Wrb × Edg => (v.1, v.2.2.1.2)) (by fun_prop)
  have cp : ∀ s, Continuous fun v : Wrb × Edg => v.1.2 s (v.2.2.2 s).1 := fun s =>
    (cont_P s).comp (f := fun v : Wrb × Edg => (v.1, (v.2.2.2 s).1)) (continuous_fst.prodMk (continuous_fst.comp (cσ s)))
  have cp' : ∀ s, Continuous fun v : Wrb × Edg => v.1.2 s (v.2.2.2 s).2 := fun s =>
    (cont_P s).comp (f := fun v : Wrb × Edg => (v.1, (v.2.2.2 s).2)) (continuous_fst.prodMk (continuous_snd.comp (cσ s)))
  have h3 : MeasurableSet {v : Wrb × Edg | cvD (v.2.1 ifK) = v.1.1 v.2.2.1.1} := (isClosed_eq (cc _) cx).measurableSet
  have h4 : MeasurableSet {v : Wrb × Edg | cvD (v.2.1 (rlK 0)) = v.1.1 v.2.2.1.2} := (isClosed_eq (cc _) cx').measurableSet
  have h5 : MeasurableSet {v : Wrb × Edg | ∀ (y : Khf) (u : I), v.1.1 u = cvD (v.2.1 y) → v.2.2.1.1 ≤ u ∧ u ≤ v.2.2.1.2} :=
    meas_not (meas_co (C := {p : (Wrb × Edg) × (Khf × I) | p.1.1.1 p.2.2 = cvD (p.1.2.1 p.2.1)})
      (O := {p | p.2.2 < p.1.2.2.1.1} ∪ {p | p.1.2.2.1.2 < p.2.2})
      (isClosed_eq (cont_x.comp (f := fun p : (Wrb × Edg) × (Khf × I) => (p.1.1, p.2.2)) (by fun_prop)) (cG continuous_fst))
      ((isOpen_lt (by fun_prop) (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop)))) fun v => by
        push Not
        constructor
        · rintro h y e (hh | hh)
          · exact absurd (h y.1 y.2 e).1 (not_le.2 hh)
          · exact absurd (h y.1 y.2 e).2 (not_le.2 hh)
        · intro h y u e
          exact ⟨not_lt.1 fun hh => h (y, u) e (Or.inl hh), not_lt.1 fun hh => h (y, u) e (Or.inr hh)⟩
  have or : ∀ s : Side, IsOpen {r : ℝ | 0 < s.sign * r} := fun s => isOpen_lt continuous_const (by fun_prop)
  have h6 : ∀ s : Side, MeasurableSet {v : Wrb × Edg | ∀ r : ℝ, 0 < s.sign * r → ∃ t, cvD (v.2.1 (rlK r)) = v.1.2 s t} := fun s => by
    have hc : IsClosed {p : (Wrb × Edg) × ℝ | ∃ t : I, (p, t) ∈ {q : ((Wrb × Edg) × ℝ) × I | cvD (q.1.1.2.1 (rlK q.1.2)) = q.1.1.1.2 s q.2}} :=
      closed_ex (isClosed_eq ((cG rlK_cont).comp continuous_fst)
        ((cont_P s).comp (f := fun q : ((Wrb × Edg) × ℝ) × I => (q.1.1.1, q.2)) (by fun_prop)))
    refine meas_not (meas_co (C := univ) isClosed_univ (((or s).preimage continuous_snd).inter hc.isOpen_compl)) fun v => ?_
    push Not
    exact ⟨fun h r _ hh => hh.2 (h r hh.1), fun h r hr => by by_contra hn; exact h r trivial ⟨hr, hn⟩⟩
  have h7 : ∀ s : Side, MeasurableSet {v : Wrb × Edg | ∀ r : ℝ, 0 < s.sign * r → ∀ t, cvD (v.2.1 (rlK r)) ≠ v.1.2 s.opp t} := fun s =>
    meas_not (meas_co (C := {p : (Wrb × Edg) × (ℝ × I) | cvD (p.1.2.1 (rlK p.2.1)) = p.1.1.2 s.opp p.2.2})
      (isClosed_eq (cG (rlK_cont.comp continuous_fst)) (cP _ (continuous_snd.comp continuous_snd)))
      ((or s).preimage (continuous_fst.comp continuous_snd))) fun v => by
        push Not
        exact ⟨fun h y e hh => h y.1 hh y.2 e, fun h r hh t e => h (r, t) e hh⟩
  have h8 : ∀ s, MeasurableSet {v : Wrb × Edg | cvD (v.2.1 (rlK 0)) = v.1.2 s (v.2.2.2 s).1} := fun s => (isClosed_eq (cc _) (cp s)).measurableSet
  have h9 : ∀ s, MeasurableSet {v : Wrb × Edg | cvD (v.2.1 ifK) = v.1.2 s (v.2.2.2 s).2} := fun s => (isClosed_eq (cc _) (cp' s)).measurableSet
  have h0 : ∀ s, MeasurableSet {v : Wrb × Edg | ∀ u, (v.2.2.2 s).1 ≤ u → u ≤ (v.2.2.2 s).2 → ∃ y : Khf, y.1 ∉ half ∧ cvD (v.2.1 y) = v.1.2 s u} := fun s => by
    have hc : IsClosed {p : (Wrb × Edg) × I | ∃ y : Khf, (p, y) ∈ {q : ((Wrb × Edg) × I) × Khf | q.2.1 ∉ half ∧ cvD (q.1.1.2.1 q.2) = q.1.1.1.2 s q.1.2}} :=
      closed_ex ((open_halfK.isClosed_compl.preimage continuous_snd).inter (isClosed_eq
        (cont_G.comp (f := fun q : ((Wrb × Edg) × I) × Khf => (q.1.1.2.1, q.2)) (by fun_prop))
        ((cont_P s).comp (f := fun q : ((Wrb × Edg) × I) × Khf => (q.1.1.1, q.1.2)) (by fun_prop))))
    refine meas_not (meas_co (C := {p : (Wrb × Edg) × I | (p.1.2.2.2 s).1 ≤ p.2} ∩ {p | p.2 ≤ (p.1.2.2.2 s).2})
      ((isClosed_le (continuous_fst.comp ((cσ s).comp continuous_fst)) continuous_snd).inter
        (isClosed_le continuous_snd (continuous_snd.comp ((cσ s).comp continuous_fst)))) hc.isOpen_compl) fun v => ?_
    push Not
    exact ⟨fun h u hu hh => hh (h u hu.1 hu.2), fun h u a b => by by_contra hn; exact h u ⟨a, b⟩ hn⟩
  have key := ((((h1.inter (MeasurableSet.iInter h2)).inter (h3.inter h4)).inter (h5.inter (MeasurableSet.iInter h6))).inter
    ((MeasurableSet.iInter h7).inter (MeasurableSet.iInter h8))).inter ((MeasurableSet.iInter h9).inter (MeasurableSet.iInter h0))
  convert key using 1
  ext v
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨⟨⟨⟨⟨h.ch, fun s y hy t => h.off y hy s t⟩, h.ent, h.lev⟩, h.tim, h.ray⟩, h.opp, h.e0⟩, h.e1, h.cov⟩
  · rintro ⟨⟨⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩, a7, a8⟩, a9, a0⟩
    exact ⟨a1, fun y hy s t => a2 s y hy t, a3, a4, a5, a6, a7, a8, a9, a0⟩

end IGBlueprint.Lib.N50_2Fin
