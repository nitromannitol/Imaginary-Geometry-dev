import IGBlueprint.Lib.N78_MugSem
import IGBlueprint.Lib.N78_Kme
import IGBlueprint.Lib.N78_MhgAna

/-!
# Node 78.1: the data of the correction as an event on codes

`CodB`: the data `Cod` read with codes of the log map, of the disk angle and of the held line. `codB_iff`: this is the same. `codB_meas`: it is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg
open QuantumZipper (H)
open IGBlueprint.E3 (flowMean HeldPath canonLeave edgeHeights)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le run_meas)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk Rd Lgp lgp_ev zz bt_meas lk_meas ln_lin ln_fam)

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {D : Chamber} {x : ℂ} {f : Maps} {Ω : Type} [MeasurableSpace Ω]

/-! ### The exit in the middle -/

/-- The point `z` is reached by the chart. -/
def Hit (f : Maps) (z : Sph) : Prop := ¬ ∀ q : HP, 0 < dist (f q) z

theorem hit_iff (hf : Cht I A true f) {z : Sph} : Hit f z ↔ z ∈ closure (ch f).U := by
  have h1 : ext f '' closure half = closure (ch f).U := N78_2Mark.chart_image hf.2
  unfold Hit
  rw [← h1, not_forall]
  constructor
  · rintro ⟨q, h⟩
    refine ⟨q.1, q.2, (ext_eq f q.2).trans ?_⟩
    by_contra hn; exact h (dist_pos.2 hn)
  · rintro ⟨q, hq, e⟩
    exact ⟨⟨q, hq⟩, fun h => dist_pos.1 h ((ext_eq f hq).symm.trans e)⟩

theorem hit_meas {f : Ω → Maps} (hf : Measurable f) {z : Ω → Sph} (hz : Measurable z) : MeasurableSet {ω | Hit (f ω) (z ω)} :=
  (all_pos (F := fun ω (q : HP) => dist (f ω q) (z ω)) (fun ω => (f ω).continuous.dist continuous_const) fun q => (at_m hf q).dist hz).compl

/-- The point of the outer edge at a height. -/
def ept (m y : ℝ) : Sph := pt ((m : ℂ) + (y : ℂ) * Complex.I)

theorem ept_meas {m y : Ω → ℝ} (hm : Measurable m) (hy : Measurable y) : Measurable fun ω => ept (m ω) (y ω) :=
  Piece.GACross.continuous_pt.measurable.comp ((Complex.measurable_ofReal.comp hm).add ((Complex.measurable_ofReal.comp hy).mul_const _))

/-- The exit is the middle of the edge; `h` are the ends. -/
def Mid (m : ℝ) (f : Maps) (h : ℝ × ℝ) : Prop :=
  (Hit f (ept m h.1) ∧ Hit f (ept m h.2)) ∧ (∀ r : ℚ, ((r : ℝ) < h.1 ∨ h.2 < r) → ¬ Hit f (ept m r)) ∧ f o1 = ept m ((h.1 + h.2) / 2)

theorem heights_form (hI : I.marked) (o : I.ordered (A, B)) (hD : D ∈ I.disks A true) (h : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ c d : ℝ, c < d ∧ edgeHeights I D = Icc c d := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI (N78_Mub.sep_of hI o') A B true o'
  obtain ⟨P, -⟩ := R.pocket D hD h
  refine ⟨h₀, h₁, R.lt, ?_⟩
  ext y
  refine ⟨fun h => ?_, fun hy => IGBlueprint.Piece.far_mem_closure P hm R.lt (R.pb.bank hm) (R.pc.bank hm) ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
  have := P.heights ((I.modulus : ℂ) + (y : ℂ) * Complex.I) (by simp) h
  simpa using this

theorem mid_iff (hI : I.marked) (o : I.ordered (A, B)) (hf : Cht I A true f) (h : f o1 ∈ I.oneEdge) :
    canonLeave I (ch f) = ch f ↔ ∃ h, Mid I.modulus f h := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  have hd : ¬ Disjoint (closure (ch f).U) I.oneEdge := fun k => (off_iff hI o' hf.1).1 k h
  obtain ⟨c, d, hcd, e⟩ := heights_form hI o hf.1 (not_disjoint_iff_nonempty_inter.1 hd)
  have key : ∀ y : ℝ, Hit f (ept I.modulus y) ↔ y ∈ Icc c d := fun y => by rw [hit_iff hf, ← e]; rfl
  have e1 : canonLeave I (ch f) = ch f ↔ f o1 = ept I.modulus ((c + d) / 2) := by
    rw [canon_far hd, e, csInf_Icc hcd.le, csSup_Icc hcd.le]
    exact ⟨fun k => (congrArg Chamber.leave k).symm, fun k => by unfold ch; rw [k]; rfl⟩
  rw [e1]
  constructor
  · intro k
    refine ⟨(c, d), ⟨(key c).2 ⟨le_rfl, hcd.le⟩, (key d).2 ⟨hcd.le, le_rfl⟩⟩, fun r hr hn => ?_, k⟩
    have := (key r).1 hn
    rcases hr with hr | hr
    · exact absurd this.1 (not_le.2 hr)
    · exact absurd this.2 (not_le.2 hr)
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3, h4⟩
    have h1 := (key a).1 h1
    have h2 := (key b).1 h2
    have ea : a = c := by
      refine le_antisymm (not_lt.1 fun k => ?_) h1.1
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn k
      exact h3 r (Or.inl r2) ((key r).2 ⟨r1.le, r2.le.trans h1.2⟩)
    have eb : b = d := by
      refine le_antisymm h2.2 (not_lt.1 fun k => ?_)
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn k
      exact h3 r (Or.inr r1) ((key r).2 ⟨h2.1.trans r1.le, r2.le⟩)
    rw [← ea, ← eb]; exact h4

theorem mid_meas {m : Ω → ℝ} (hm : Measurable m) {f : Ω → Maps} (hf : Measurable f) {h : Ω → ℝ × ℝ} (hh : Measurable h) :
    Measurable fun ω => Mid (m ω) (f ω) (h ω) := by
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have a1 := P (hit_meas hf (ept_meas hm hh.fst))
  have a2 := P (hit_meas hf (ept_meas hm hh.snd))
  have a3 := fun r : ℚ => P (hit_meas hf (ept_meas hm (measurable_const (a := (r : ℝ)))))
  have a4 := fun r : ℚ => (P (measurableSet_lt (measurable_const (a := (r : ℝ))) hh.fst)).or (P (measurableSet_lt hh.snd (measurable_const (a := (r : ℝ)))))
  exact (a1.and a2).and ((Measurable.forall fun r => (a4 r).imp (a3 r).not).and
    (P (measurableSet_eq_fun (at_m hf o1) (ept_meas hm ((hh.fst.add hh.snd).div_const 2)))))

/-! ### The points -/

/-- The log map read on its code. -/
def lpt (L : Lgp) (m : ℝ) (v : ℂ) : Sph := L (projIcc 0 1 zero_le_one (v.re / m), v.im)

theorem lpt_eq {L : Lgp} (hL : Rd I L) (hm : 0 < I.modulus) {v : ℂ} (hv : v ∈ I.openStrip) : lpt L I.modulus v = I.logPoint v := by
  have h1 : v.re / I.modulus ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1.le hm.le, (div_le_one hm).2 hv.2.le⟩
  unfold lpt
  rw [hL]
  congr 1
  unfold zz
  rw [projIcc_of_mem _ h1]
  refine Complex.ext ?_ ?_
  · simp [div_mul_cancel₀ _ hm.ne']
  · simp

theorem lpt_meas {L : Ω → Lgp} (hL : Measurable L) {m : Ω → ℝ} (hm : Measurable m) {v : Ω → ℂ} (hv : Measurable v) :
    Measurable fun ω => lpt (L ω) (m ω) (v ω) :=
  lgp_ev hL ((continuous_projIcc.measurable.comp ((Complex.measurable_re.comp hv).div hm)).prodMk (Complex.measurable_im.comp hv))

theorem at_pt {f : Ω → Maps} (hf : Measurable f) {z : Ω → ℂ} (hz : Measurable z) : Measurable fun ω => ext (f ω) (pt (z ω)) := by
  have h : Measurable fun w : Maps × ℂ => ext w.1 (pt w.2) := by
    refine Continuous.measurable ?_
    show Continuous fun w : Maps × ℂ => w.1 (N77_3Fin.foldK (pt w.2))
    exact ContinuousEval.continuous_eval.comp (continuous_fst.prodMk (N77_3Fin.foldK_cont.comp (OnePoint.continuous_coe.comp continuous_snd)))
  exact h.comp (hf.prodMk hz)

theorem sub_meas {d : Ω → Curve} (hd : Measurable d) : MeasurableSet {ω | (d ω).trace ⊆ closure half} := by
  have e : {ω | (d ω).trace ⊆ closure half} = {ω | ∀ t : unitInterval, infDist ((d ω).run t) (closure half) ≤ 0} := by
    ext ω
    have hne : (closure half : Set Sph).Nonempty := ⟨_, N17_2Chart.pole_mem⟩
    have k : ∀ y : Sph, infDist y (closure half) ≤ 0 ↔ y ∈ closure half := fun y => by
      rw [isClosed_closure.mem_iff_infDist_zero hne]
      exact ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    simp only [mem_ofPred_eq, k]
    exact ⟨fun h t => h ⟨t, t.2, rfl⟩, by rintro h _ ⟨t, ht, rfl⟩; exact h ⟨t, ht⟩⟩
  rw [e]
  refine all_le (fun ω => (continuous_infDist_pt _).comp ((N17_2Window.continuous_run (d ω)).comp continuous_subtype_val)) fun t => ?_
  exact (continuous_infDist_pt _).measurable.comp (run_meas hd measurable_const)

/-- The moving path enters the chamber. -/
def Etr (f : Maps) (B : Curve) : Prop := ∃ t : ℚ, ((0 : ℝ) < t ∧ (t : ℝ) < 1) ∧ InH f (B.run t)

theorem etr_iff (hf : Cht I A true f) : (B.openTrace ∩ (ch f).U).Nonempty ↔ Etr f B := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    have ho : IsOpen (Ioo (0 : ℝ) 1 ∩ B.run ⁻¹' (ch f).U) := isOpen_Ioo.inter (hf.2.1.1.1.2.1.1.preimage (N17_2Window.continuous_run B))
    obtain ⟨r, h1⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨t, ht, h⟩
    exact ⟨r, h1.1, inH_iff.2 h1.2⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨_, ⟨t, h1, rfl⟩, inH_iff.1 h2⟩

theorem etr_meas {f : Ω → Maps} (hf : Measurable f) {B : Ω → Curve} (hB : Measurable B) : Measurable fun ω => Etr (f ω) (B ω) :=
  .exists fun _ => measurable_const.and (measurableSet_setOfPred.1 (inH_meas hf (run_meas hB measurable_const)))

end IGBlueprint.Lib.N78_Mug
