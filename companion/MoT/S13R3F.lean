import MoT.S12NC
import MoT.S03A4
import MoT.SrfGroup

/-!
# 12.E3, part F: the clause `area` of a configuration on rational rectangles (deterministic)

`qArea` is zero where the limit does not exist. So the rule for the area under all conformal maps of all windows holds exactly
if (`Reg`) on all small rational rectangles the limit exists and has the right total mass, or (`Nil`) the area is zero in
every chart. If one limit does not exist, one looks at a window with two components: the area is then zero everywhere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.S03A2

/-- The rational open rectangle with the number `q`, and its closure. -/
def box (q : ℚ × ℚ × ℚ × ℚ) : Set ℂ := {z | z.re ∈ Ioo (q.1 : ℝ) q.2.1 ∧ z.im ∈ Ioo (q.2.2.1 : ℝ) q.2.2.2}
def cbox (q : ℚ × ℚ × ℚ × ℚ) : Set ℂ := {z | z.re ∈ Icc (q.1 : ℝ) q.2.1 ∧ z.im ∈ Icc (q.2.2.1 : ℝ) q.2.2.2}

theorem box_open (q : ℚ × ℚ × ℚ × ℚ) : IsOpen (box q) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem cbox_compact (q : ℚ × ℚ × ℚ × ℚ) : IsCompact (cbox q) := by
  have h : cbox q = Icc (q.1 : ℝ) q.2.1 ×ℂ Icc (q.2.2.1 : ℝ) q.2.2.2 := rfl
  rw [h]; exact isCompact_Icc.reProdIm isCompact_Icc

theorem box_sub (q : ℚ × ℚ × ℚ × ℚ) : box q ⊆ cbox q := fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

def boxW (q : ℚ × ℚ × ℚ × ℚ) : Window := ⟨box q, box_open q⟩

/-- Rational rectangles are small neighbourhoods. -/
theorem exists_box {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) : ∃ q, z ∈ box q ∧ cbox q ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU z hz
  have h2 : 0 < ε / 2 := by positivity
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self z.re h2)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right z.re h2)
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (sub_lt_self z.im h2)
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (lt_add_of_pos_right z.im h2)
  refine ⟨(a, b, c, d), ⟨⟨ha2, hb1⟩, hc2, hd1⟩, fun w hw => hb ?_⟩
  obtain ⟨⟨h1, h2'⟩, h3, h4⟩ := hw
  simp only at h1 h2' h3 h4
  rw [Metric.mem_ball, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have e1 : |(w - z).re| < ε / 2 := by rw [Complex.sub_re, abs_lt]; constructor <;> linarith
  have e2 : |(w - z).im| < ε / 2 := by rw [Complex.sub_im, abs_lt]; constructor <;> linarith
  linarith

theorem box_inter (q q' : ℚ × ℚ × ℚ × ℚ) : ∃ q'', box q ∩ box q' = box q'' ∧ cbox q'' ⊆ cbox q := by
  refine ⟨(max q.1 q'.1, min q.2.1 q'.2.1, max q.2.2.1 q'.2.2.1, min q.2.2.2 q'.2.2.2), ?_, ?_⟩
  · ext z; simp only [box, mem_inter_iff, mem_ofPred_eq, mem_Ioo, Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff]; tauto
  · intro z hz
    simp only [cbox, mem_ofPred_eq, mem_Icc, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff] at hz ⊢; tauto

theorem box_gen : (borel ℂ) = MeasurableSpace.generateFrom (range box) := by
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun z U hz hU => ?_).borel_eq_generateFrom
  · rintro _ ⟨q, rfl⟩; exact box_open q
  · obtain ⟨q, h1, h2⟩ := exists_box hU hz
    exact ⟨_, ⟨q, rfl⟩, h1, (box_sub q).trans h2⟩

variable {γ : ℝ} {h : HField} {V W : Window} {ψ : ℂ → ℂ}

/-- The area of the field `h` in the chart `ψ` on `V`, and: it is the limit. -/
def ar (γ : ℝ) (h : HField) (V : Window) (ψ : ℂ → ℂ) : Measure ℂ := qArea γ (chg γ V ψ h)
def Lim (γ : ℝ) (h : HField) (V : Window) (ψ : ℂ → ℂ) : Prop :=
  QuantumZipper.IsVagueLimitOn (points V) (areaSeq γ (chg γ V ψ h)) (ar γ h V ψ)

theorem conf_mono (hc : Conf ψ V hWin) (hW : W ≤ V) : Conf ψ W hWin := ⟨hc.1.mono hW, hc.2.mono hW, hc.3.mono_left hW⟩

theorem chg_sub (hc : Conf ψ V hWin) (hW : W ≤ V) : chg γ W ψ h = restrictField W (chg γ V ψ h) := by
  have h1 : Conf id W V := ⟨differentiableOn_id, injOn_id _, fun _ hz => hW hz⟩
  rw [← S03S2.chg_incl γ hW, chg_comp γ hc h1]; rfl

theorem lim_mono (hc : Conf ψ V hWin) (hW : W ≤ V) (H : Lim γ h V ψ) :
    Lim γ h W ψ ∧ ar γ h W ψ = (ar γ h V ψ).restrict (points W) := by
  unfold Lim ar
  rw [chg_sub hc hW]
  exact S03A4.area_restrict hW H

theorem not_lim (H : ¬ Lim γ h V ψ) : ar γ h V ψ = 0 := by
  unfold ar qArea
  exact dite_eq_right fun ⟨μ, hμ⟩ => H (qArea_eq hμ)

theorem ar_congr {ψ' : ℂ → ℂ} (e : EqOn ψ ψ' (points V)) : ar γ h V ψ = ar γ h V ψ' ∧ (Lim γ h V ψ ↔ Lim γ h V ψ') := by
  unfold Lim ar; rw [S03S2.chg_congr' γ e h]; exact ⟨rfl, Iff.rfl⟩

/-- **The limit exists if it exists on rectangles which cover.** -/
theorem lim_glue (hc : Conf ψ V hWin) (H : ∀ z ∈ points V, ∃ q, z ∈ box q ∧ cbox q ⊆ points V ∧ Lim γ h (boxW q) ψ) : Lim γ h V ψ := by
  let f : ℕ → Option (ℚ × ℚ × ℚ × ℚ) := Encodable.decode
  let P : ℚ × ℚ × ℚ × ℚ → Prop := fun q => cbox q ⊆ points V ∧ Lim γ h (boxW q) ψ
  let T : Option (ℚ × ℚ × ℚ × ℚ) → Set ℂ := fun o => o.elim ∅ fun q => if P q then box q else ∅
  let M : Option (ℚ × ℚ × ℚ × ℚ) → Measure ℂ := fun o => o.elim 0 fun q => if P q then ar γ h (boxW q) ψ else 0
  have h0 : Vg ∅ (areaSeq γ (chg γ V ψ h)) (0 : Measure ℂ) := by
    refine ⟨by simp, by simp, fun g _ _ hg => ?_⟩
    have : g = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hg)
    simp [this]
  have hV : ∀ o, IsOpen (T o) ∧ T o ⊆ points V ∧ Vg (T o) (areaSeq γ (chg γ V ψ h)) (M o) := by
    intro o
    cases o with
    | none => exact ⟨isOpen_empty, empty_subset _, h0⟩
    | some q =>
      show IsOpen (if P q then box q else ∅) ∧ (if P q then box q else ∅) ⊆ points V ∧ Vg (if P q then box q else ∅) _ (if P q then _ else 0)
      by_cases hq : P q
      · simp only [ite_eq_left hq]
        have hW : boxW q ≤ V := (box_sub q).trans hq.1
        refine ⟨box_open q, hW, ?_⟩
        have h1 := hq.2
        unfold Lim at h1
        rw [chg_sub hc hW] at h1
        have h2 := Rep.window hW (areaS_fits γ (boxW q)) hW (area_rep γ (chg γ V ψ h)) (area_rep γ _)
        exact Vg.congr h1 fun K hK hKW => (h2 K hK hKW).mono fun j hj => hj.symm
      · simp only [ite_eq_right hq]; exact ⟨isOpen_empty, empty_subset _, h0⟩
  have hg := Vg.glue (U := points V) (V := fun n => T (f n)) (μ := fun n => M (f n)) (fun n => (hV _).1) (fun n => (hV _).2.1) (fun z hz => ?_)
    ((area_rep γ _).locFin (areaS_fits γ V)) fun n => (hV _).2.2
  · exact qArea_eq hg
  · obtain ⟨q, h1, h2, h3⟩ := H z hz
    refine mem_iUnion.2 ⟨Encodable.encode q, ?_⟩
    show z ∈ T (Encodable.decode (Encodable.encode q))
    rw [Encodable.encodek]
    show z ∈ if P q then box q else ∅
    rw [ite_eq_left ⟨h2, h3⟩]; exact h1

/-- The image measure in the chart. -/
def pul (μ : Measure ℂ) (V : Window) (ψ : ℂ → ℂ) : Measure ℂ := (μ.comap ((points V).domRestrict ψ)).map Subtype.val

theorem pul_apply (hc : Conf ψ V hWin) (μ : Measure ℂ) {B : Set ℂ} (hB : MeasurableSet B) : pul μ V ψ B = μ (ψ '' (B ∩ points V)) := by
  have he : MeasurableEmbedding ((points V).domRestrict ψ) := hc.1.continuousOn.measurableEmbedding V.isOpen.measurableSet hc.2
  rw [pul, Measure.map_apply measurable_subtype_coe hB, he.comap_apply]
  congr 1
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz, z.2⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩; exact ⟨⟨z, h⟩, hz, rfl⟩

/-- If the limit exists, the total masses of the rectangles determine the area. -/
theorem mass_ext (hc : Conf ψ V hWin) {μ : Measure ℂ}
    (H : ∀ q, cbox q ⊆ points V → ar γ h V ψ (box q) = μ (ψ '' box q)) {B : Set ℂ} (hB : MeasurableSet B) (hBV : B ⊆ points V) :
    ar γ h V ψ B = μ (ψ '' B) := by
  have hl : S12N.Loc (points V) (ar γ h V ψ) := S12N.loc_area γ _
  have h1 : ∀ q : {q // cbox q ⊆ points V}, (ar γ h V ψ).restrict (box q.1) = (pul μ V ψ).restrict (box q.1) := by
    rintro ⟨q, hq⟩
    have hm : ∀ q', MeasurableSet (box q') := fun q' => (box_open q').measurableSet
    have key : ∀ q', ar γ h V ψ (box q' ∩ box q) = pul μ V ψ (box q' ∩ box q) := by
      intro q'
      obtain ⟨q'', e, h2⟩ := box_inter q q'
      rw [inter_comm, e, pul_apply hc _ (hm _), inter_eq_left.2 ((box_sub _).trans (h2.trans hq))]
      exact H q'' (h2.trans hq)
    have : IsFiniteMeasure ((ar γ h V ψ).restrict (box q)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (box_sub q)).trans_lt (hl.2 _ (cbox_compact q) hq)⟩
    refine ext_of_generate_finite (range box) (BorelSpace.measurable_eq.trans box_gen) ?_ ?_ ?_
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
      obtain ⟨c, e, -⟩ := box_inter a b
      exact ⟨c, e.symm⟩
    · rintro _ ⟨q', rfl⟩
      rw [Measure.restrict_apply (hm _), Measure.restrict_apply (hm _)]; exact key q'
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      simpa using key q
  have h2 := (Measure.restrict_iUnion_congr (s := fun q : {q // cbox q ⊆ points V} => box q.1)).2 h1
  have h3 : B ⊆ ⋃ q : {q // cbox q ⊆ points V}, box q.1 := fun z hz => by
    obtain ⟨q, h4, h5⟩ := exists_box V.isOpen (hBV hz)
    exact mem_iUnion.2 ⟨⟨q, h5⟩, h4⟩
  have h4 := congrArg (fun m : Measure ℂ => m B) h2
  simp only [Measure.restrict_apply hB, inter_eq_left.2 h3] at h4
  rw [h4, pul_apply hc _ hB, inter_eq_left.2 hBV]

end MoT.S13R3
