import IGBlueprint.Lib.N11_4RgdSeg
import IGBlueprint.Lib.N11_4RfcLus

/-! # Node 11.4: the core lemma

`coreStep`: over a Borel family of chords the path back is a Borel function on the analytic set of the points where there is one, and the chords after it are a
Borel family. The graph is analytic: it says that there are a stage and a time (`N11_4RgdCod`); the path back is unique (`N11_4RgdSeg`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (bk evals_embedding fill_bk bk_congr imgB measurable_imgB)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The value of a chart at a point, both variable. -/
theorem meas_fill : Measurable fun x : BankMap × Sph => fillChart x.1 x.2 := by
  let E : Set (BankMap × Sph) := {x | x.2 ∈ closure half}
  have hE : MeasurableSet E := measurable_snd isClosed_closure.measurableSet
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · have e : E.domRestrict (fun x : BankMap × Sph => fillChart x.1 x.2) = fun x : E => x.1.1 ⟨x.1.2, x.2⟩ :=
      funext fun x => fill_at _ x.2
    rw [e]
    exact (show Continuous (fun w : BankMap × BankDomain => w.1 w.2) by fun_prop).measurable.comp
      (measurable_subtype_coe.fst.prodMk (measurable_subtype_coe.snd.subtype_mk))
  · have e : Eᶜ.domRestrict (fun x : BankMap × Sph => fillChart x.1 x.2) = fun _ => pole := funext fun x => dif_neg x.2
    rw [e]
    exact measurable_const

/-- A family of maps, as a Borel map into the charts. -/
theorem meas_bk {X : Type} [MeasurableSpace X] {f : X × Sph → Sph} (hf : ∀ p ∈ closure half, Measurable fun x => f (x, p)) :
    Measurable fun x => bk fun p => f (x, p) :=
  evals_embedding.measurable_invFun.comp (Measurable.of_eval fun _ => hf _ (Subtype.coe_prop _))

/-- The chart after another one. -/
def cmp (x : BankMap × BankMap) : BankMap := bk fun p => fillChart x.1 (fillChart x.2 p)

theorem meas_cmp : Measurable cmp :=
  meas_bk (f := fun y : (BankMap × BankMap) × Sph => fillChart y.1.1 (fillChart y.1.2 y.2)) fun p _ =>
    meas_fill.comp (measurable_fst.prodMk (meas_fill.comp (measurable_snd.prodMk measurable_const)))

section
variable {Q : Type} [MeasurableSpace Q] [StandardBorelSpace Q] {V : Set Q} {g : Q → ChordData}

/-- What is read after the path back: the path back, the word, the chart. -/
abbrev Out := Curve × Word × BankMap

/-- The graph of the reading. -/
def graph (V : Set Q) (g : Q → ChordData) : Set ((Q × Curve) × Out) :=
  {x | x.1.1 ∈ V ∧ Back (g x.1.1) x.1.2 x.2.1 ∧ x.2.2.1 = segWord (g x.1.1).w x.2.1 ∧ x.2.2.2 = bk ((g x.1.1).f ∘ segChart x.2.1)}

/-- **The graph is analytic.** -/
theorem ana_graph (F : ChordFam V g) : Ana (graph V g) := by
  obtain ⟨v, mv, hv⟩ := F.word
  obtain ⟨f, mf, hf⟩ := F.chart
  obtain ⟨Z, mZ, hZ⟩ := exists_zipB
  let Φ : Q → BankMap := fun q => bk fun p => f (q, p)
  have mΦ : Measurable Φ := meas_bk fun p _ => mf.comp (measurable_id.prodMk measurable_const)
  have hΦ : ∀ q ∈ V, EqOn (fillChart (Φ q)) (g q).f (closure half) := fun q hq => by
    have e : Φ q = bk (g q).f := (bk_congr (hf q hq)).symm
    rw [e]; exact fill_bk (F.good q hq).2.1.2
  let P := ((Q × Curve) × Out) × (Code × ℝ≥0)
  have mq : Measurable fun x : P => x.1.1.1 := measurable_fst.fst.fst
  have mz : Measurable fun x : P => x.1.1.2 := measurable_fst.fst.snd
  have my : Measurable fun x : P => x.1.2.1 := measurable_fst.snd.fst
  have mw : Measurable fun x : P => x.1.2.2.1 := measurable_fst.snd.snd.fst
  have mF : Measurable fun x : P => x.1.2.2.2 := measurable_fst.snd.snd.snd
  have mc : Measurable fun x : P => dec x.2.1 := meas_dec.comp measurable_snd.fst
  have mt : Measurable fun x : P => x.2.2 := measurable_snd.snd
  have mr : Measurable fun x : P => (dec x.2.1).reword (v x.1.1.1) x.2.2 :=
    N42_1Fin.measurable_reword mc (fun x => cont_dec _) mt (mv.comp mq)
  let M : Set P := {x | x.2 ∈ goodC} ∩ ({x | dec x.2.1 ∈ wordM (v x.1.1.1)} ∩
    ({x | x.1.2.1 = N42_1StageCurve.segment (dec x.2.1) x.2.2} ∩ ({x | x.1.2.1.Simple} ∩ ({x | x.1.2.1.trace ⊆ closure half} ∩
    ({x | x.1.2.2.1 = (dec x.2.1).reword (v x.1.1.1) x.2.2} ∩ ({x | x.1.2.2.1.ready} ∩
    ({x | x.1.2.2.2 = cmp (Φ x.1.1.1, Z x.2)} ∩ {x | imgB (Φ x.1.1.1, x.1.2.1) = x.1.1.2})))))))
  have mM : MeasurableSet M := by
    refine (measurable_snd meas_goodC).inter ((meas_wordM mc (fun x => cont_dec _) (mv.comp mq)).inter
      ((measurableSet_eq_fun my (N42_1StageCurve.measurable_segment.comp (mc.prodMk mt))).inter
      ((my N4_5I.measurableSet_simple).inter ((my (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).inter
      ((measurableSet_eq_fun mw mr).inter ((N42_1Fin.measurableSet_ready mw).inter
      ((measurableSet_eq_fun mF (meas_cmp.comp ((mΦ.comp mq).prodMk (mZ.comp measurable_snd)))).inter
      (measurableSet_eq_fun (measurable_imgB.comp ((mΦ.comp mq).prodMk my)) mz))))))))
  have key : graph V g = {x | x.1.1 ∈ V} ∩ {x | ∃ c, (x, c) ∈ M} := by
    ext ⟨⟨q, z⟩, y, w', F'⟩
    -- the chart after a stage
    have ch : ∀ {c : Code} {t : ℝ≥0}, q ∈ V → (c, t) ∈ goodC →
        cmp (Φ q, Z (c, t)) = bk ((g q).f ∘ segChart ((dec c).segment t)) := fun {c t} hq hc => by
      obtain ⟨m1, m2⟩ := N11_3Fin.zip_maps hc.1 hc.2
      refine bk_congr fun p hp => ?_
      show fillChart (Φ q) (fillChart (Z (c, t)) p) = _
      rw [hZ _ hc, fill_bk m2 hp, hΦ q hq (m1 hp)]
      exact congrArg (g q).f (segChart_spec hc.1 hc.2 hp).symm
    have sg : ∀ {c : Code} {t : ℝ≥0}, N42_1StageCurve.segment (dec c) t = (dec c).segment t := fun {c t} =>
      N42_1StageCurve.segment_eq _ _ (cont_dec c).2
    have im : ∀ {y : Curve}, q ∈ V → y.trace ⊆ closure half → imgB (Φ q, y) = y.map (g q).f := fun {y} hq hy =>
      (ite_eq_left hy).trans (N17_2Chart.map_congr hy (hΦ q hq))
    constructor
    · rintro ⟨hq, hB, e1, e2⟩
      obtain ⟨c, t, hc, hm, ht, e3, e4⟩ := hB.stage
      obtain ⟨c, rfl⟩ := exists_dec hc
      have hct : (c, t) ∈ goodC := ⟨hc, ht⟩
      refine ⟨hq, (c, t), hct, ?_, e4.trans sg.symm, hB.simple, hB.sub, ?_, ?_, ?_, ?_⟩
      · show dec c ∈ wordM (v q)
        rw [← hv q hq]; exact hm
      · show w' = (dec c).reword (v q) t
        rw [← hv q hq]; exact e1.trans e3
      · show w'.ready
        rw [show w' = _ from e1]; exact hB.good.1
      · show F' = cmp (Φ q, Z (c, t))
        rw [ch hq hct, ← e4]; exact e2
      · show imgB (Φ q, y) = z
        rw [im hq hB.sub, ← mapOnTrace_apply hB.sub]; exact hB.img
    · rintro ⟨hq, ⟨c, t⟩, hct, h1, h2, h3, h4, h5, h6, h7, h8⟩
      obtain rfl : y = (dec c).segment t := h2.trans sg
      have hq : q ∈ V := hq
      replace h1 : dec c ∈ wordM (g q).w := by rw [hv q hq]; exact h1
      replace h5 : w' = (dec c).reword (g q).w t := by rw [hv q hq]; exact h5
      have hB := back_of_stage (F.good q hq) hct.1 h1 hct.2 h3 h4 (h5 ▸ h6)
      have ez : ((dec c).segment t).map (g q).f = z := (im hq h4).symm.trans h8
      rw [ez] at hB
      exact ⟨hq, hB, h5.trans (reword_eq_segWord _ hct.1 h1 hct.2), h7.trans (ch hq hct)⟩
  rw [key]
  exact (F.ana.preimage measurable_fst.fst).inter mM.ana.proj

/-- **The core lemma.** -/
theorem coreStep : CoreStep := by
  intro Q _ _ V g F
  have aR := ana_graph F
  have aB : Ana (backs V g) := by
    have h := aR.proj
    convert h using 1
    ext ⟨q, z⟩
    constructor
    · rintro ⟨hq, y, hy⟩; exact ⟨(y, segWord (g q).w y, bk ((g q).f ∘ segChart y)), hq, hy, rfl, rfl⟩
    · rintro ⟨⟨y, _, _⟩, hq, hy, -, -⟩; exact ⟨hq, y, hy⟩
  let y₀ : backs V g → Curve := fun x => x.2.2.choose
  have hy₀ : ∀ x : backs V g, Back (g x.1.1) x.1.2 (y₀ x) := fun x => x.2.2.choose_spec
  let o : backs V g → Out := fun x => (y₀ x, segWord (g x.1.1).w (y₀ x), bk ((g x.1.1).f ∘ segChart (y₀ x)))
  have mo : Measurable o := by
    refine N11_4Rfc.meas_graph aB (R := {p : backs V g × Out | (p.1.1, p.2) ∈ graph V g})
      (aR.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) fun x p => ⟨?_, ?_⟩
    · obtain ⟨y, w', F'⟩ := p
      rintro ⟨hq, hy, e1, e2⟩
      obtain rfl : y = y₀ x := back_unique (F.good _ hq) hy (hy₀ x)
      exact Prod.ext rfl (Prod.ext e1 e2)
    · rintro rfl
      exact ⟨x.2.1, hy₀ x, rfl, rfl⟩
  obtain ⟨B, mB, hB⟩ : ∃ B : Q × Curve → Out, Measurable B ∧ o = B ∘ Subtype.val :=
    Measurable.exists_eq_measurable_comp mo
  have h1 : ∀ x (hx : x ∈ backs V g), B x = o ⟨x, hx⟩ := fun x hx => (congrFun hB ⟨x, hx⟩).symm
  have hb : ∀ x ∈ backs V g, Back (g x.1) x.2 (B x).1 := fun x hx => by rw [h1 x hx]; exact hy₀ ⟨x, hx⟩
  refine ⟨fun x => (B x).1, measurable_fst.comp mB, fun x hx y => ⟨fun h => back_unique (F.good _ hx.1) h (hb x hx), ?_⟩, aB,
    fun x hx => (hb x hx).good, ⟨fun x => (B x).2.1, measurable_fst.comp (measurable_snd.comp mB), fun x hx => ?_⟩,
    ⟨fun p => fillChart (B p.1).2.2 p.2, meas_fill.comp (((measurable_snd.comp measurable_snd).comp (mB.comp measurable_fst)).prodMk measurable_snd),
      fun x hx p hp => ?_⟩⟩
  · rintro rfl; exact hb x hx
  · show segWord (g x.1).w (B x).1 = (B x).2.1
    rw [h1 x hx]
  · have hg := (hb x hx).good.2.1.2
    show ((g x.1).f ∘ segChart (B x).1) p = fillChart (B x).2.2 p
    rw [h1 x hx] at hg ⊢
    exact (fill_bk hg hp).symm

end

end IGBlueprint.Lib.N11_4Rgd
