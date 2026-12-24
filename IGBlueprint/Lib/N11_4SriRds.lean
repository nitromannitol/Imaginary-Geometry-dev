import IGBlueprint.Lib.N11_4SriRdg
import IGBlueprint.Lib.N11_4ShkCnd
import IGBlueprint.Lib.N11_4SdgLaw
import IGBlueprint.Lib.N9_4FinRlim
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N11_4ScaLan

/-! # Node 11.4, `CodeStep`: the codes of the states, and the readings

`Cds`, `dec`: a state which is about to draw a stroke has a code: the curves, the word, the chart on the closed half plane, the kind of the stroke.
`meas_readings`: the readings of the chord are a Borel condition on the code. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Shk (Cvs wc wc_trace meas_wc)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The codes: the curves, the word, the chart, the kind of the stroke. -/
abbrev Cds := Cvs × (Word × (BankMap × Bool))

/-- The state of a code. -/
def dec (q : Cds) : Pt :=
  ⟨q.1.1.1, q.1.1.2, if q.2.2.2 = true then .fresh else .launch, q.1.2.1, q.1.2.2, ⟨q.2.1, fillChart q.2.2.1⟩⟩

/-- The path so far. -/
def wy (q : Cds) : Curve := way q.1.2.1 q.1.2.2

theorem meas_x : Measurable fun q : Cds => q.1.1.1 := measurable_fst.fst.fst
theorem meas_y : Measurable fun q : Cds => q.1.1.2 := measurable_fst.fst.snd
theorem meas_u : Measurable fun q : Cds => q.1.2.1 := measurable_fst.snd.fst
theorem meas_m : Measurable fun q : Cds => q.1.2.2 := measurable_fst.snd.snd
theorem meas_w : Measurable fun q : Cds => q.2.1 := measurable_snd.fst
theorem meas_F : Measurable fun q : Cds => q.2.2.1 := measurable_snd.snd.fst
theorem meas_wy : Measurable wy := N11_4Sdg.meas_way.comp measurable_fst.snd

theorem dec_mode (q : Cds) : (dec q).μ ≠ .idle := by unfold dec; dsimp only; split_ifs <;> decide

variable {A : Scheme} (Φ : Strand A)

/-- The path, the flank, the chart. -/
def dP (q : Cds) : Dat := (wy q, wc Φ q.1.1.2, q.2.2.1)
/-- The middle and the chart. -/
def dX (q : Cds) : Dat := (q.1.1.1, q.1.1.1, q.2.2.1)

theorem meas_dP : Measurable (dP Φ) := meas_wy.prodMk ((meas_wc.comp meas_y).prodMk meas_F)
theorem meas_dX : Measurable dX := meas_x.prodMk (meas_x.prodMk meas_F)

variable {Φ}

theorem in_P {q : Cds} {v : ℝ} : tst (dP Φ q) v ∈ on₁ ↔ fillChart q.2.2.1 (realPt v) ∈ (wy q).trace := mem_on₁
theorem in_W {q : Cds} {v : ℝ} : tst (dP Φ q) v ∈ on₂ ↔ fillChart q.2.2.1 (realPt v) ∈ wal Φ q.1.1.2 := by
  rw [← wc_trace]; exact mem_on₂

/-- The point is not inside the first curve. -/
def nin : Set Tst := on₁ᶜ ∪ ({z | z.2.2 = z.1 0} ∪ {z | z.2.2 = z.1 1})

theorem gd_nin : IsGδ nin :=
  closed_on₁.isOpen_compl.isGδ.union (((isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))).isGδ)

theorem mem_nin {q : Cds} (hx : q.1.1.1.Simple) {v : ℝ} : tst (dX q) v ∈ nin ↔ fillChart q.2.2.1 (realPt v) ∉ q.1.1.1.openTrace := by
  have e0 : q.1.1.1.rep 0 = q.1.1.1.start := N9_4Fin.rep_zero _
  have e1 : q.1.1.1.rep 1 = q.1.1.1.finish := N9_4Fin.rep_one _
  have h : tst (dX q) v ∈ nin ↔ (¬tst (dX q) v ∈ on₁) ∨ (fillChart q.2.2.1 (realPt v) = q.1.1.1.rep 0 ∨ fillChart q.2.2.1 (realPt v) = q.1.1.1.rep 1) := Iff.rfl
  rw [h, mem_on₁, N11_4Sca.ot_eq hx, e0, e1]
  show (fillChart q.2.2.1 (realPt v) ∉ q.1.1.1.trace ∨ _) ↔ _
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
  tauto

/-! ### The four readings -/

variable (Φ) in
def gF (c : ℝ) : Set Tst := on₂ᶜ ∪ (on₁ ∪ {z | rdg Φ z.2.2 ≠ c})
def gP : Set Tst := on₁ᶜ ∪ on₂
variable (Φ) in
def gB (c : ℝ) : Set Tst := {z | rdg Φ z.2.2 ≠ -2 - c}

theorem gd_gF (c : ℝ) : IsGδ (gF Φ c) :=
  closed_on₂.isOpen_compl.isGδ.union (closed_on₁.isGδ.union ((rdg_gd Φ c).preimage (f := fun z : Tst => z.2.2) (by fun_prop)))
theorem gd_gP : IsGδ gP := closed_on₁.isOpen_compl.isGδ.union closed_on₂.isGδ
theorem gd_gB (c : ℝ) : IsGδ (gB Φ c) := (rdg_gd Φ (-2 - c)).preimage (f := fun z : Tst => z.2.2) (by fun_prop)

variable (Φ) in
/-- The readings of a code. -/
structure Rds (q : Cds) : Prop where
  mid : ∀ t : Side, ∀ v ∈ t.ray, Ok {avoid Φ.k} (fun _ => nin) (dX q) (q.2.1.cum t |v|) v
  flank : ∀ t : Side, ∀ v ∈ t.ray, v ∉ q.2.1.marks → Ok (rng Φ) (gF Φ) (dP Φ q) (q.2.1.cum t |v|) v
  path : ∀ t : Side, ∀ v ∈ t.ray, Ok {0} (fun _ => gP) (dP Φ q) (q.2.1.cum t |v|) v
  both : ∀ t : Side, ∀ a b : ℝ, Ioo a b ⊆ t.ray → (∀ v ∈ Ioo a b, tst (dP Φ q) v ∈ on₁ ∩ on₂) →
    ∀ v ∈ Ioo a b, v ∉ q.2.1.marks → Ok ((fun c => -2 - c) '' rng Φ) (gB Φ) (dP Φ q) (q.2.1.cum t |v|) v

theorem rds_iff {q : Cds} (hx : q.1.1.1.Simple) (hP : (dec q).P = wy q) : Readings Φ univ (dec q) ↔ Rds Φ q := by
  have oP : ∀ {v : ℝ}, tst (dP Φ q) v ∈ on₁ ↔ (dec q).d.f (realPt v) ∈ (dec q).P.trace := fun {v} => by rw [hP]; exact in_P
  have oW : ∀ {v : ℝ}, tst (dP Φ q) v ∈ on₂ ↔ (dec q).d.f (realPt v) ∈ wal Φ (dec q).y := in_W
  have a1 : ∀ {κ v : ℝ}, Ok {avoid Φ.k} (fun _ => nin) (dX q) κ v ↔ ((dec q).d.f (realPt v) ∈ (dec q).x.openTrace → κ = avoid Φ.k) := fun {κ v} => by
    unfold Ok; simp only [mem_singleton_iff, forall_eq]; rw [mem_nin hx]
    exact ⟨fun h h1 => h.resolve_right fun h2 => h2 h1, fun h => or_iff_not_imp_right.2 fun h1 => h (not_not.1 h1)⟩
  have a3 : ∀ {κ v : ℝ}, Ok {0} (fun _ => gP) (dP Φ q) κ v ↔
      ((dec q).d.f (realPt v) ∈ (dec q).P.trace → (dec q).d.f (realPt v) ∉ wal Φ (dec q).y → κ = 0) := fun {κ v} => by
    unfold Ok; simp only [mem_singleton_iff, forall_eq]; rw [← oP, ← oW]
    show (_ ∨ (¬_ ∨ _)) ↔ _
    tauto
  have a2 : ∀ {κ v : ℝ}, Ok (rng Φ) (gF Φ) (dP Φ q) κ v ↔ ((dec q).d.f (realPt v) ∈ wal Φ (dec q).y → (dec q).d.f (realPt v) ∉ (dec q).P.trace →
      κ = rdg Φ ((dec q).d.f (realPt v))) := fun {κ v} => by
    rw [← oP, ← oW, rdg_ok]
    show (∀ c ∈ rng Φ, κ = c ∨ (¬_ ∨ (_ ∨ rdg Φ ((dec q).d.f (realPt v)) ≠ c))) ↔ _
    exact ⟨fun h h1 h2 c hc => by have := h c hc; tauto, fun h c hc => by have := fun h1 h2 => h h1 h2 c hc; tauto⟩
  have a4 : ∀ {κ v : ℝ}, Ok ((fun c => -2 - c) '' rng Φ) (gB Φ) (dP Φ q) κ v ↔ κ = -2 - rdg Φ ((dec q).d.f (realPt v)) := fun {κ v} => by
    have e : κ = -2 - rdg Φ ((dec q).d.f (realPt v)) ↔ -2 - κ = rdg Φ ((dec q).d.f (realPt v)) := by constructor <;> intro h <;> linarith
    rw [e, rdg_ok]
    show (∀ c ∈ (fun c => -2 - c) '' rng Φ, κ = c ∨ rdg Φ ((dec q).d.f (realPt v)) ≠ -2 - c) ↔ _
    rw [forall_mem_image]
    refine forall₂_congr fun c _ => or_congr ⟨fun h => by linarith, fun h => by linarith⟩ ?_
    rw [show -2 - (-2 - c) = c by ring]
  constructor
  · intro h
    exact ⟨fun t v hv => a1.2 (h.mid t v hv trivial), fun t v hv hm => a2.2 (h.flank t v hv hm trivial), fun t v hv => a3.2 (h.path t v hv trivial),
      fun t a b hab hC v hv hm => a4.2 (h.both t a b hab (fun v hv => ⟨⟨trivial, oP.1 (hC v hv).1⟩, oW.1 (hC v hv).2⟩) v hv hm)⟩
  · intro h
    exact ⟨fun t v hv _ => a1.1 (h.mid t v hv), fun t v hv hm _ => a2.1 (h.flank t v hv hm), fun t v hv _ => a3.1 (h.path t v hv),
      fun t a b hab hC v hv hm => a4.1 (h.both t a b hab (fun v hv => ⟨oP.2 (hC v hv).1.2, oW.2 (hC v hv).2⟩) v hv hm)⟩

variable (Φ) in
/-- **The readings are a Borel condition.** -/
theorem meas_readings : MeasurableSet {q : Cds | q.2.1.ordered ∧ Rds Φ q} := by
  have ho : MeasurableSet {q : Cds | q.2.1.ordered} := N42_1Fin.measurableSet_ordered meas_w
  have cS : Countable Side := Finite.to_countable
  have m1 := fun t => (meas_off meas_dX meas_w (countable_singleton (avoid Φ.k)) (fun _ => gd_nin) t).inter
    (meas_at meas_dX meas_w (countable_singleton (avoid Φ.k)) (fun _ => gd_nin) t)
  have m2 := fun t => meas_off (meas_dP Φ) meas_w (rng_ct Φ) (gd_gF (Φ := Φ)) t
  have m3 := fun t => (meas_off (meas_dP Φ) meas_w (countable_singleton (0 : ℝ)) (fun _ => gd_gP) t).inter
    (meas_at (meas_dP Φ) meas_w (countable_singleton (0 : ℝ)) (fun _ => gd_gP) t)
  have m4 := fun t => meas_both (meas_dP Φ) meas_w ((rng_ct Φ).image fun c => -2 - c) (gd_gB (Φ := Φ)) (closed_on₁.inter closed_on₂).isGδ t
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp (ho.inter ((MeasurableSet.iInter m1).inter ((MeasurableSet.iInter m2).inter
    ((MeasurableSet.iInter m3).inter (MeasurableSet.iInter m4)))))
  simp only [mem_inter_iff, mem_iInter]
  refine and_congr_right fun h => ?_
  have split : ∀ {t : Side} {X : ℝ → ℝ → Prop}, (∀ v ∈ t.ray, X (q.2.1.cum t |v|) v) ↔
      (∀ v ∈ t.ray, v ∉ q.2.1.marks → X (q.2.1.cum t |v|) v) ∧ ∀ v ∈ t.ray, v ∈ q.2.1.marks → X (q.2.1.cum t |v|) v := fun {t X} =>
    ⟨fun h => ⟨fun v hv _ => h v hv, fun v hv _ => h v hv⟩, fun h v hv => by by_cases h1 : v ∈ q.2.1.marks; exacts [h.2 v hv h1, h.1 v hv h1]⟩
  have r1 : ∀ t, (∀ v ∈ t.ray, Ok {avoid Φ.k} (fun _ => nin) (dX q) (q.2.1.cum t |v|) v) ↔ _ := fun t =>
    split.trans (and_congr (off_iff h (X := Ok {avoid Φ.k} (fun _ => nin) (dX q))) (at_iff h (X := Ok {avoid Φ.k} (fun _ => nin) (dX q))))
  have r3 : ∀ t, (∀ v ∈ t.ray, Ok {0} (fun _ => gP) (dP Φ q) (q.2.1.cum t |v|) v) ↔ _ := fun t =>
    split.trans (and_congr (off_iff h (X := Ok {0} (fun _ => gP) (dP Φ q))) (at_iff h (X := Ok {0} (fun _ => gP) (dP Φ q))))
  have r2 := fun t : Side => off_iff (t := t) h (X := Ok (rng Φ) (gF Φ) (dP Φ q))
  have r4 := fun t : Side => both_iff (t := t) h (C := fun v => tst (dP Φ q) v ∈ on₁ ∩ on₂) (X := Ok ((fun c => -2 - c) '' rng Φ) (gB Φ) (dP Φ q))
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨fun t => (r1 t).2 (a1 t), fun t => (r2 t).2 (a2 t), fun t => (r3 t).2 (a3 t), fun t => (r4 t).2 (a4 t)⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨fun t => (r1 t).1 (a1 t), fun t => (r2 t).1 (a2 t), fun t => (r3 t).1 (a3 t), fun t => (r4 t).1 (a4 t)⟩

end IGBlueprint.Lib.N11_4Sri
