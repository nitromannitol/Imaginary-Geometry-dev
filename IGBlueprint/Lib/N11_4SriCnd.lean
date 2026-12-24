import IGBlueprint.Lib.N11_4SriRds
import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.Lib.N11_4ScwWrd
import IGBlueprint.Lib.N11_4SdoPkt

/-! # Node 11.4, `CodeStep`: the other conditions on a code

`meas_thin`: the path does not run along the flank. `meas_clean`: the marks near the ends. `meas_banks`: the boundary goes to the two flanks and the path.
`region_iff`: the domain is a component. `meas_wayC`, `meas_fresh`, `meas_launch`: the conditions on the curves. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Shk (wc wc_trace meas_wc)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

theorem wnd_open (e : End) : IsOpen (wnd Φ e) := N12_2Fin.near_open _ _
theorem core_open (e : End) : IsOpen (core Φ e) := N12_2Fin.near_open _ _

/-! ### The path does not run along the flank -/

variable (Φ) in
/-- `Ready.thin` for a code. -/
def Thin (q : Cds) : Prop := ∀ v w : ℝ, v < w → (∀ r ∈ Ioo v w, fillChart q.2.2.1 (realPt r) ∈ wnd Φ Φ.a) →
  ∃ r ∈ Ioo v w, fillChart q.2.2.1 (realPt r) ∉ (wy q).trace ∩ wal Φ q.1.1.2

theorem meas_thin : MeasurableSet {q : Cds | Thin Φ q} := by
  let G : Set Tst := {z | z.2.2 ∈ wnd Φ Φ.a} ∩ (on₁ ∩ on₂)
  have hG : IsGδ G := ((wnd_open Φ.a).preimage (f := fun z : Tst => z.2.2) (by fun_prop)).isGδ.inter (closed_on₁.inter closed_on₂).isGδ
  have h := MeasurableSet.iUnion fun p : ℚ => MeasurableSet.iUnion fun q : ℚ =>
    (MeasurableSet.const (α := Cds) (p < q)).inter (meas_dP Φ (all_ray hG .right p q))
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp h.compl
  have ev : ∀ r : ℝ, tst (dP Φ x) (Side.right.sign * r) ∈ G ↔ fillChart x.2.2.1 (realPt r) ∈ wnd Φ Φ.a ∧ fillChart x.2.2.1 (realPt r) ∈ (wy x).trace ∩ wal Φ x.1.1.2 := fun r => by
    rw [show Side.right.sign * r = r by simp [Side.sign]]
    exact and_congr Iff.rfl (and_congr in_P in_W)
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h v w hvw hr
    by_contra hn
    push Not at hn
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hvw
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    refine h p q ⟨show p < q by exact_mod_cast hq1, fun r hr' => (ev r).2 ?_⟩
    have hI : r ∈ Ioo v w := ⟨hp1.trans hr'.1, hr'.2.trans hq2⟩
    exact ⟨hr r hI, hn r hI⟩
  · rintro h p q ⟨h1, h2⟩
    have h3 : (p : ℝ) < q := by exact_mod_cast (show p < q from h1)
    obtain ⟨r, hr, hn⟩ := h p q h3 fun r hr => ((ev r).1 (h2 r hr)).1
    exact hn ((ev r).1 (h2 r hr)).2

/-! ### The marks -/

variable (Φ) in
/-- `Ready.clean` and `Neat` at the point `v`. -/
def Cln (q : Cds) (v : ℝ) : Prop :=
  ((fillChart q.2.2.1 (realPt v) ∈ wnd Φ Φ.a → fillChart q.2.2.1 (realPt v) = Φ.a.turn (pt 0) ∨
    (Boxed Φ.i Φ.a Φ.u ∧ fillChart q.2.2.1 (realPt v) ∈ (wy q).trace ∩ wal Φ q.1.1.2)) ∧ fillChart q.2.2.1 (realPt v) ∉ core Φ Φ.b) ∧
  (¬Boxed Φ.i Φ.a Φ.u → fillChart q.2.2.1 (realPt v) ∈ wnd Φ Φ.a → fillChart q.2.2.1 (realPt v) = Φ.a.turn (pt 0))

theorem meas_clean : MeasurableSet {q : Cds | ∀ v ∈ q.2.1.marks, v ≠ 0 → Cln Φ q v} := by
  have p1 : Measurable fun z : Tst => z.2.2 := measurable_snd.snd
  have a1 : MeasurableSet {z : Tst | z.2.2 ∈ wnd Φ Φ.a} := p1 (wnd_open _).measurableSet
  have a2 : MeasurableSet {z : Tst | z.2.2 = Φ.a.turn (pt 0)} := p1 (measurableSet_singleton _)
  have a3 : MeasurableSet {z : Tst | z.2.2 ∉ core Φ Φ.b} := (p1 (core_open _).measurableSet).compl
  have a4 : MeasurableSet {z : Tst | Boxed Φ.i Φ.a Φ.u} := MeasurableSet.const _
  let T : Set Tst := (({z | z.2.2 ∈ wnd Φ Φ.a}ᶜ ∪ ({z | z.2.2 = Φ.a.turn (pt 0)} ∪ ({z | Boxed Φ.i Φ.a Φ.u} ∩ (on₁ ∩ on₂)))) ∩ {z | z.2.2 ∉ core Φ Φ.b}) ∩
    ({z | Boxed Φ.i Φ.a Φ.u} ∪ ({z | z.2.2 ∈ wnd Φ Φ.a}ᶜ ∪ {z | z.2.2 = Φ.a.turn (pt 0)}))
  have hT : MeasurableSet T := ((a1.compl.union (a2.union (a4.inter (closed_on₁.inter closed_on₂).measurableSet))).inter a3).inter (a4.union (a1.compl.union a2))
  have h := meas_marks (Q := Cds) (w := fun q => q.2.1) meas_w (P := {x : Cds × ℝ | tst (dP Φ x.1) x.2 ∈ T})
    ((meas_tst.comp (((meas_dP Φ).comp measurable_fst).prodMk measurable_snd)) hT)
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp h
  refine forall₃_congr fun v _ _ => ?_
  have e1 := in_P (Φ := Φ) (q := q) (v := v)
  have e2 := in_W (Φ := Φ) (q := q) (v := v)
  show ((¬_ ∨ (_ ∨ (Boxed Φ.i Φ.a Φ.u ∧ (tst (dP Φ q) v ∈ on₁ ∧ tst (dP Φ q) v ∈ on₂)))) ∧ _) ∧ (Boxed Φ.i Φ.a Φ.u ∨ (¬_ ∨ _)) ↔ _
  rw [e1, e2]
  unfold Cln
  show ((¬(fillChart q.2.2.1 (realPt v) ∈ wnd Φ Φ.a) ∨ (fillChart q.2.2.1 (realPt v) = Φ.a.turn (pt 0) ∨ _)) ∧ fillChart q.2.2.1 (realPt v) ∉ core Φ Φ.b) ∧
    (_ ∨ (¬(fillChart q.2.2.1 (realPt v) ∈ wnd Φ Φ.a) ∨ fillChart q.2.2.1 (realPt v) = Φ.a.turn (pt 0))) ↔ _
  rw [mem_inter_iff]
  tauto

/-! ### The boundary and the domain -/

variable (Φ) in
/-- The flank of a code on the side `t`. -/
def fl (t : Side) (q : Cds) : Curve := if t = Φ.s then wc Φ q.1.1.2 else q.1.1.1

theorem fl_eq (t : Side) (q : Cds) : fl Φ t q = flk Φ q.1.1.1 q.1.1.2 t := rfl

theorem meas_fl (t : Side) : Measurable (fl Φ t) := by
  unfold fl; split_ifs
  exacts [meas_wc.comp meas_y, meas_x]

variable (Φ) in
/-- `Ready.banks` for a code. -/
def Bnk (q : Cds) : Prop := ∀ t, bank (fillChart q.2.2.1) t ⊆ (flk Φ q.1.1.1 q.1.1.2 (departSide Φ.a t)).trace ∪ (wy q).trace

theorem meas_banks : MeasurableSet {q : Cds | Bnk Φ q} := by
  have cS : Countable Side := Finite.to_countable
  have h := MeasurableSet.iInter fun t : Side => ((meas_fl (Φ := Φ) (departSide Φ.a t)).prodMk (meas_wy.prodMk meas_F) :
    Measurable fun q : Cds => ((fl Φ (departSide Φ.a t) q, wy q, q.2.2.1) : Dat)) (all_line (closed_on₁.union closed_on₂) t.ray)
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp h
  rw [mem_iInter]
  refine forall_congr' fun t => ?_
  show (∀ v ∈ t.ray, _ ∨ _) ↔ _
  rw [bank, Side.physicalRay, image_image, image_subset_iff]
  exact forall₂_congr fun v _ => or_congr mem_on₁ mem_on₂

variable (Φ) in
/-- The domain misses the flanks and the path. -/
def Mis (q : Cds) : Prop := (∀ p ∈ half, fillChart q.2.2.1 p ∉ (wc Φ q.1.1.2).trace) ∧ (∀ p ∈ half, fillChart q.2.2.1 p ∉ q.1.1.1.trace) ∧
  ∀ p ∈ half, fillChart q.2.2.1 p ∉ (wy q).trace

theorem meas_mis : MeasurableSet {q : Cds | Mis Φ q} :=
  (((meas_wc.comp meas_y).prodMk meas_F : Measurable fun q : Cds => (wc Φ q.1.1.2, q.2.2.1)) all_half).inter
    (((meas_x.prodMk meas_F : Measurable fun q : Cds => (q.1.1.1, q.2.2.1)) all_half).inter
      ((meas_wy.prodMk meas_F : Measurable fun q : Cds => (wy q, q.2.2.1)) all_half))

/-- **The domain is a component.** -/
theorem region_iff {q : Cds} (hE : Extended (fillChart q.2.2.1) half (fillChart q.2.2.1 '' half)) (hs : fillChart q.2.2.1 '' half ⊆ half) (hB : Bnk Φ q)
    (hl : fillChart q.2.2.1 (pt 0) ∈ (wy q).trace) (hg : fillChart q.2.2.1 pole = Φ.b.turn (pt 0)) :
    IsComp (half \ ((⋃ t, (flk Φ q.1.1.1 q.1.1.2 t).trace) ∪ (wy q).trace)) (fillChart q.2.2.1 '' half) ↔ Mis Φ q := by
  rw [N11_4Sdo.flk_union, comp_iff hE hs]
  · rw [show (flk Φ q.1.1.1 q.1.1.2 Φ.s).trace = (wc Φ q.1.1.2).trace by rw [wc_trace]; simp [wal, flk]]
    simp only [mem_union, not_or, Mis, imp_and, forall_and, and_assoc]
  · intro p hp hn
    rcases N11_1FinSta.closed_cases hp with h | rfl | ⟨v, rfl⟩
    · exact absurd h hn
    · refine Or.inr ?_
      rw [hg]
      cases Φ.b
      · exact fun h => N15_6P.pole_not_half (absurd h (by rw [show End.bottom.turn (pt 0) = realPt 0 by rw [N7_3Fin.realPt_zero]; rfl]; exact N7_4.ZipConj.realPt_not_half 0))
      · rw [show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero]; exact N15_6P.pole_not_half
    · refine Or.inl ?_
      rcases eq_or_ne v 0 with rfl | h0
      · rw [N7_3Fin.realPt_zero]; exact Or.inr hl
      · obtain ⟨t, ht⟩ : ∃ t : Side, v ∈ t.ray := by
          rcases h0.lt_or_gt with h | h
          · exact ⟨.left, show 0 < Side.left.sign * v by simpa [Side.sign] using h⟩
          · exact ⟨.right, show 0 < Side.right.sign * v by simpa [Side.sign] using h⟩
        rcases hB t (mem_image_of_mem _ (mem_image_of_mem _ ht)) with h | h
        · refine Or.inl ?_
          rw [← N11_4Sdo.flk_union]; exact mem_iUnion.2 ⟨_, h⟩
        · exact Or.inr h

end IGBlueprint.Lib.N11_4Sri
