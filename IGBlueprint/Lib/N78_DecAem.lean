import IGBlueprint.Lib.N78_DecCod
import IGBlueprint.Lib.N78_DecFin
import IGBlueprint.Lib.N78_DecLst
import IGBlueprint.Lib.N78_TrlFinAxt

/-! Node 78.1, the true marks: `trueDec` is almost everywhere measurable for each finite measure on the pairs of lines under which almost all pairs
are `Fine` and `Seen` (`trueDec_aem`). -/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Piece.GADisk (Maps DiskGood)

attribute [local instance] Piece.GACross.sph_borel CurveBorel.sphMetric CurveBorel.sph_secondCountable

section Tools
variable {Ω Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- An analytic condition on measurable data. -/
theorem null_ana {g : Ω → Y} (hg : AEMeasurable g μ) {R : Y → Prop} (hR : Ana R) {A : Ω → Prop} (h : ∀ᵐ ω ∂μ, (R (g ω) ↔ A ω)) :
    NullMeasurableSet {ω | A ω} μ := by
  have h1 : NullMeasurableSet (g ⁻¹' {y | R y}) μ := um_preimage (fun ν _ => hR.null ν) hg
  refine h1.congr ?_
  filter_upwards [h] with ω hω
  exact propext hω

/-- A function with an analytic relation. -/
theorem aem_rel [StandardBorelSpace Z] {g : Ω → Y} (hg : AEMeasurable g μ) {R : Y × Z → Prop} (hR : Ana R) {f : Ω → Z}
    (h : ∀ᵐ ω ∂μ, ∀ z, R (g ω, z) ↔ z = f ω) : AEMeasurable f μ := by
  refine NullMeasurable.aemeasurable fun V hV => ?_
  refine null_ana hg (R := fun y => ∃ z, R (y, z) ∧ z ∈ V)
    (Ana.ex (P := fun w : Y × Z => R w ∧ w.2 ∈ V) (hR.and (.of_meas (measurableSet_setOfPred.1 (measurable_snd hV))))) (A := fun ω => f ω ∈ V) ?_
  filter_upwards [h] with ω hω
  exact ⟨fun ⟨z, h1, h2⟩ => (hω z).1 h1 ▸ h2, fun h1 => ⟨_, (hω _).2 rfl, h1⟩⟩

end Tools

section
variable {μ : Measure (Curve × Curve)} [IsFiniteMeasure μ] {e : Exp}

theorem aem_code (h : ∀ᵐ m ∂μ, Fine e m) : AEMeasurable codeOf μ := by
  refine aem_rel (g := id) aemeasurable_id (R := fun w : (Curve × Curve) × Maps => pole ∈ Piece.GADisk.cut Prod.fst Prod.snd w.1 ∧
    DiskGood Prod.fst Prod.snd w.1 w.2) (.of_meas (measurableSet_setOfPred.1 (Piece.GADisk.measurableSet_good measurable_fst measurable_snd))) ?_
  filter_upwards [h] with m hm z
  exact ⟨fun h1 => (code_only hm z).1 h1.2, fun h1 => ⟨hm.pole_mem, (code_only hm z).2 h1⟩⟩

/-- The bits of the receiver of `j`. -/
def recBits (e : Exp) (m : Curve × Curve) (j : Bool) (cd : QQ) : Prop := RunBit e m (!e.side false) j cd.1 cd.2

theorem recv_eq {m : Curve × Curve} (h : Fine e m) (j : Bool) : receiverSet e m j = Un Prod.fst Prod.snd (recBits e m j) := by
  ext x
  rw [receiver_iff h j x]
  constructor
  · rintro ⟨c, d, h1, h2, h3⟩; exact ⟨(c, d), h3, h1, h2⟩
  · rintro ⟨⟨c, d⟩, h3, h1, h2⟩; exact ⟨c, d, h1, h2, h3⟩

theorem aem_recBits (h : ∀ᵐ m ∂μ, Fine e m) (j : Bool) : AEMeasurable (fun m => recBits e m j) μ := by
  refine aemeasurable_pi_iff.2 fun cd => aem_prop ?_
  refine null_ana (g := fun m => (m, codeOf m)) (aemeasurable_id.prodMk (aem_code h)) (ana_RunC e (!e.side false) j cd.1 cd.2) ?_
  filter_upwards [h] with m hm
  exact runC_iff hm _ j _ _

theorem aem_midAngle (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) (j : Bool) : AEMeasurable (fun m => midAngle e m j) μ := by
  refine aem_rel (g := fun m => (m, codeOf m, recBits e m j)) (aemeasurable_id.prodMk ((aem_code h).prodMk (aem_recBits h j)))
    (R := fun w : ((Curve × Curve) × Maps × (QQ → Prop)) × ℝ => w.2 ∈ Ico (0 : ℝ) fullTurn ∧ w.2 ∈ Un Prod.fst Prod.snd w.1.2.2 ∧
      (lineOf w.1.1 j).run (midTime e j) = edgeC w.1.2.1 w.2) (.of_meas ?_) ?_
  · refine (m_mem measurable_snd measurableSet_Ico).and (.and ?_ (m_eq ?_ ?_))
    · exact (measurableSet_setOfPred.1 (meas_in Prod.fst Prod.snd)).comp (measurable_fst.snd.snd.prodMk measurable_snd)
    · exact (m_line j).comp (measurable_fst.fst.prodMk measurable_const)
    · exact m_edgeC.comp (measurable_fst.snd.fst.prodMk measurable_snd)
  · filter_upwards [h, hs] with m hm hms x
    show (x ∈ Ico (0 : ℝ) fullTurn ∧ x ∈ Un Prod.fst Prod.snd (recBits e m j) ∧ (lineOf m j).run (midTime e j) = edgeC (codeOf m) x) ↔ _
    rw [← recv_eq hm j, code_edge hm]
    exact ⟨fun h1 => mid_only hm hms h1, fun h1 => h1 ▸ mid_spec hms j⟩

theorem aem_ends (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) (j : Bool) : AEMeasurable (fun m => receiverEnds e m j) μ := by
  have h1 : AEMeasurable (fun m => (recBits e m j, midAngle e m j)) μ := (aem_recBits h j).prodMk (aem_midAngle h hs j)
  refine (((measurable_endL Prod.fst Prod.snd).comp_aemeasurable h1).prodMk ((measurable_endR Prod.fst Prod.snd).comp_aemeasurable h1)).congr ?_
  filter_upwards [h] with m hm
  show (endL Prod.fst Prod.snd (recBits e m j, midAngle e m j), endR Prod.fst Prod.snd (recBits e m j, midAngle e m j)) = _
  unfold receiverEnds endL endR
  rw [recv_eq hm j]

theorem aem_offsets (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) (j : Bool) : AEMeasurable (fun m => offsets e m j) μ := by
  cases j
  · exact aemeasurable_const
  · exact (Int.measurable_floor.comp_aemeasurable (((aem_midAngle h hs false).sub (aem_midAngle h hs true)).div_const _)).add_const 1

theorem aem_base (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) (j : Bool) : AEMeasurable (fun m => baseAngle e m j) μ := by
  have h1 : Measurable fun n : ℤ => (n : ℝ) := measurable_from_top
  exact (aem_midAngle h hs j).add ((h1.comp_aemeasurable (aem_offsets h hs j)).const_mul _)

theorem aem_start (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) (j : Bool) : AEMeasurable (fun m => edgeLog e m (baseAngle e m j)) μ := by
  refine aem_rel (g := fun m => (codeOf m, baseAngle e m j)) ((aem_code h).prodMk (aem_base h hs j)) ana_ELog ?_
  filter_upwards [h, hs] with m hm hms w
  rw [elog_iff hm]
  have hp : edge e m (baseAngle e m j) ≠ pole := by
    rw [edge_base hms]
    exact hm.ne_pole j ⟨(hm.mid_mem j).1.le, (hm.mid_mem j).2⟩
  exact ⟨fun h1 => h1.2, fun h1 => ⟨hp, h1⟩⟩

/-- The index of a bit of the heights: direction, line, sheet, rational interval. -/
abbrev HI := Bool × Bool × ℤ × ℚ × ℚ
def hlo (i : HI) : ℚ := i.2.2.2.1
def hhi (i : HI) : ℚ := i.2.2.2.2
def hv (p : PairParameters) (i : HI) : ℝ := hval p i.1 i.2.1 i.2.2.1

def hBits (e : Exp) (m : Curve × Curve) (i : HI) : Prop := LogBit e m i.1 i.2.1 i.2.2.1 (hlo i) (hhi i)

theorem aem_hBits (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) : AEMeasurable (hBits e) μ := by
  refine aemeasurable_pi_iff.2 fun i => aem_prop ?_
  refine null_ana (g := fun m => (m, codeOf m, edgeLog e m (baseAngle e m i.2.1))) (aemeasurable_id.prodMk ((aem_code h).prodMk (aem_start h hs i.2.1)))
    (ana_LogC e i.1 i.2.1 i.2.2.1 (hlo i) (hhi i)) ?_
  filter_upwards [h, hs] with m hm hms
  exact logC_iff hm hms _ _ _ _ _

theorem height_eq {m : Curve × Curve} (h : Fine e m) (hs : Seen e m) (p : PairParameters) :
    IGBlueprint.E3.Datum.heightFrom p e m = hG hlo hhi (hv p) (hBits e m) := by
  have h1 : ∀ x v, Germ hlo hhi (hv p) (hBits e m) x v ↔ ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), HeightAt p e m y v := by
    intro x v
    refine exists_congr fun ε => and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ => ?_
    rw [height_iff h hs]
    constructor
    · rintro ⟨⟨dir, j, k, c, d⟩, h1, h2, h3, h4⟩; exact ⟨dir, j, k, c, d, h2, h3, h1, h4⟩
    · rintro ⟨dir, j, k, c, d, h2, h3, h1, h4⟩; exact ⟨(dir, j, k, c, d), h1, h2, h3, h4⟩
  funext x
  have h2 : {v | Germ hlo hhi (hv p) (hBits e m) x v}.Finite := by
    simp only [h1]
    exact heights_finite h hs p x
  unfold hG
  rw [ite_eq_left h2]
  unfold hF IGBlueprint.E3.Datum.heightFrom
  congr 1
  funext v
  exact propext (h1 x v).symm

theorem aem_jumps (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) (p : PairParameters) : AEMeasurable (jumps p e) μ := by
  have h1 := aem_jmp (aem_hBits h hs) (h := hG hlo hhi (hv p)) (measurable_hG hlo hhi (hv p))
  refine h1.congr ?_
  filter_upwards [h, hs] with m hm hms
  rw [jumps_eq, height_eq hm hms]

/-- **The true marks are measurable.** -/
theorem trueDec_aem (h : ∀ᵐ m ∂μ, Fine e m) (hs : ∀ᵐ m ∂μ, Seen e m) (p : PairParameters) : AEMeasurable (trueDec p e) μ :=
  (aemeasurable_pi_iff.2 (aem_ends h hs)).prodMk ((aem_jumps h hs p).prodMk (aemeasurable_pi_iff.2 (aem_offsets h hs)))

end

/-- An almost sure property of the values is almost sure for the law, without measurability of the property. -/
theorem ae_map_of_ae {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → Y} (hf : AEMeasurable f μ) {P : Y → Prop} (h : ∀ᵐ ω ∂μ, P (f ω)) : ∀ᵐ y ∂μ.map f, P y := by
  obtain ⟨g, hg, hge⟩ := hf
  rw [Measure.map_congr hge]
  have h1 : ∀ᵐ ω ∂μ, P (g ω) := by
    filter_upwards [h, hge] with ω h2 h3
    rwa [← h3]
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h2 : Ana fun y : Y => ∃ ω : Ω, g ω = y ∧ ω ∉ N :=
    Ana.ex (P := fun w : Y × Ω => g w.2 = w.1 ∧ w.2 ∉ N) (.of_meas ((m_eq (hg.comp measurable_snd) measurable_fst).and
      (measurableSet_setOfPred.1 (hNm.compl.preimage measurable_snd))))
  have h3 := (h2.null (μ.map g)).compl
  have h4 : μ.map g {y | ∃ ω : Ω, g ω = y ∧ ω ∉ N}ᶜ = 0 := by
    rw [Measure.map_apply₀ hg.aemeasurable h3]
    refine measure_mono_null (fun ω hω => ?_) hN0
    by_contra hcon
    exact hω ⟨ω, rfl, hcon⟩
  refine measure_mono_null (fun y hy => ?_) h4
  rintro ⟨ω, rfl, hω⟩
  exact hω (hN hy)

end IGBlueprint.Lib.N78_Dec
