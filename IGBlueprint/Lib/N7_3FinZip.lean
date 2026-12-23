import IGBlueprint.Lib.N7_3FinFld
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N42_1FinThr
import IGBlueprint.Lib.N4_6InverseTime
import InteractingSLE.Spec.Supplement.GW2NvMeas

/-!
# Node 7.3: the pieces of a pass are measurable

`exists_zip`: the chart after a piece is a measurable function of its stage. `fitSet`: the stages that fit
a word form a universally measurable set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open QuantumZipper (fwdMapInv)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (bk Reg reg_facts measurableSet_reg const_after evals_embedding)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The explicit content of regularity. -/
theorem reg_more {a : Stage} (h : a ∈ Reg) : N42_1Fin.Cont a ∧ a.W 0 = 0 ∧ a.generated ∧ 0 < a.life ∧
    (a.life ≠ ⊤ → 0 < a.life.toNNReal ∧ (∀ t, a.life.toNNReal ≤ t → a.W t = a.W a.life.toNNReal) ∧
      ∀ z ∈ H, a.zipChart a.life.toNNReal (pt z) =
        pt (fwdMapInv (fun s : ℝ => a.W s.toNNReal) a.life.toNNReal z)) := by
  obtain ⟨hd, hg, hgen, hpos, him, hfr⟩ := h
  have hη : Continuous a.η := hg.1
  have e1 : (fun t => StrongMarkov.wP t a) = a.W := by
    funext t
    simp only [StrongMarkov.wP, ite_eq_left hd]
  have e2 : StrongMarkov.ηP a = a.η := by simp only [StrongMarkov.ηP, ite_eq_left hη]
  rw [e1, e2] at hgen
  have hG : a.generated := by
    refine ⟨hgen, fun t _ => StrongMarkov.im_nonneg_of_rat hη him t, fun t ht => ?_, fun hl => ?_⟩
    · have hl : a.life ≠ ⊤ := fun e => by rw [e] at ht; exact absurd ht (by simp)
      have hlT := ENNReal.coe_toNNReal hl
      refine const_after hη (fun q r h1 h2 => (hfr q r ?_ ?_).2) ?_
      · rw [← hlT]; exact_mod_cast h1
      · rw [← hlT]; exact_mod_cast h2
      · rw [← hlT] at ht; exact_mod_cast ht
    · have h := PathMeasurable.tendsto_of_good hg
      have hp : a.endPoint = pole := by simp [Stage.endPoint, hl]
      rw [hp] at h
      exact h
  refine ⟨⟨hd.1, hη⟩, hd.2, hG, hpos, fun hl => ?_⟩
  have hlT : a.life = a.life.toNNReal := (ENNReal.coe_toNNReal hl).symm
  have hpos' : 0 < a.life.toNNReal := ENNReal.toNNReal_pos hpos.ne' hl
  have hW : ∀ t, a.life.toNNReal ≤ t → a.W t = a.W a.life.toNNReal := fun t ht =>
    const_after hd.1.1 (fun q r h1 h2 => (hfr q r (by rw [hlT]; exact_mod_cast h1)
      (by rw [hlT]; exact_mod_cast h2)).1) ht
  obtain ⟨η, -, hF⟩ := exists_ext Word.bare hd.1.1 hd.2 hG hlT hW
  have hc := N6_4Fin.cut_of hF.good hpos'
  exact ⟨hpos', hW, fun z hz => hc.inv z hz⟩

/-- Interior points converging to a point of the closed half-plane. -/
theorem exists_approx {p : Sph} (hp : p ∈ closure half) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ H) ∧ Tendsto (fun n => pt (z n)) atTop (𝓝 p) := by
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 hp
  choose z hz hzx using hx
  exact ⟨z, hz, by simpa only [hzx] using hl⟩

def finReg : Set Stage := {a | a ∈ Reg ∧ a.life ≠ ⊤}

theorem measurableSet_finReg : MeasurableSet finReg :=
  measurableSet_reg.inter (PathMeasurable.measurable_life (measurableSet_singleton ⊤)).compl

theorem measurable_zip_at {p : Sph} (hp : p ∈ closure half) :
    Measurable fun a : finReg => a.1.zipChart a.1.life.toNNReal p := by
  obtain ⟨z, hz, hl⟩ := exists_approx hp
  have h1 : ∀ n, Measurable fun a : finReg =>
      pt (fwdMapInv (fun s : ℝ => a.1.W s.toNNReal) a.1.life.toNNReal (z n)) := fun n =>
    PathMeasurable.measurable_pt.comp (N4_6HistoryInverse.measurable_inv_at_time
      (W := fun a : finReg => a.1.W) (T := fun a : finReg => a.1.life.toNNReal)
      (fun t => ((N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive).comp measurable_subtype_coe)
      (fun a => (reg_more a.2.1).1.1.1) (fun a => (reg_more a.2.1).2.1)
      (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp measurable_subtype_coe))
      (hz n))
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun a => ?_)
  have h2 := ((reg_facts a.2.1).2 a.2.2).1
  have h3 := (h2 p hp).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hl, Eventually.of_forall fun n => subset_closure ⟨z n, hz n, rfl⟩⟩)
  refine h3.congr fun n => ?_
  exact ((reg_more a.2.1).2.2.2.2 a.2.2).2.2 (z n) (hz n)

/-- **The chart after a piece is a measurable function of its stage.** -/
theorem exists_zip : ∃ Z : Stage → BankMap, Measurable Z ∧
    ∀ a ∈ finReg, Z a = bk (a.zipChart a.life.toNNReal) := by
  have : Nonempty BankMap := ⟨bk id⟩
  refine exists_ext_on measurableSet_finReg (f := fun a => bk (a.zipChart a.life.toNNReal)) ?_
  exact evals_embedding.measurable_invFun.comp (Measurable.of_eval fun n =>
    measurable_zip_at (Subtype.coe_prop _))

def zipB : Stage → BankMap := exists_zip.choose

theorem measurable_zipB : Measurable zipB := exists_zip.choose_spec.1

theorem zipB_eq {a : Stage} (h : a ∈ Reg) (hl : a.life ≠ ⊤) : zipB a = bk (a.zipChart a.life.toNNReal) :=
  exists_zip.choose_spec.2 a ⟨h, hl⟩

/-! ### Stages that fit a word -/

def fitSet (s : Side) : Set (Word × Stage) := {p | p.2 ∈ Reg ∧ Fit s p.1 p.2}

/-- A continuous version of a stage. -/
def cv (a : Stage) : Stage := if a ∈ Reg then a else N42_1Fin.normS a

theorem cv_eq {a : Stage} (h : a ∈ Reg) : cv a = a := ite_eq_left h

theorem cont_cv (a : Stage) : N42_1Fin.Cont (cv a) := by
  unfold cv
  split_ifs with h
  · exact (reg_more h).1
  · exact N42_1Fin.cont_normS _

theorem measurable_cv : Measurable cv := Measurable.ite measurableSet_reg measurable_id N42_1Fin.measurable_normS

/-- Closed sets of curves through real points miss an interval of the line. -/
theorem thin_iff {c : Curve} : (∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ c.trace) ↔
    ∀ q r : ℚ, q < r → ∃ v : ℚ, q < v ∧ v < r ∧ realPt v ∉ c.trace := by
  have hc : IsClosed {z : ℝ | realPt z ∈ c.trace} :=
    (N9_8.isClosed_trace c).preimage N4_5ZE.continuous_realPt
  constructor
  · intro h q r hqr
    obtain ⟨m, hm1, hm2⟩ := exists_between (show (q : ℝ) < r by exact_mod_cast hqr)
    obtain ⟨m', hm1', hm2'⟩ := exists_between hm2
    obtain ⟨z, hz, hzc⟩ := h m m' hm1'
    have h1 : ∀ᶠ y in 𝓝 z, y ∈ Ioo (q : ℝ) r ∧ realPt y ∉ c.trace :=
      Filter.Eventually.and (Ioo_mem_nhds (hm1.trans_le hz.1) (hz.2.trans_lt hm2'))
        (hc.isOpen_compl.mem_nhds hzc)
    obtain ⟨v, hv⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open isOpen_interior
      ⟨z, mem_interior_iff_mem_nhds.2 h1⟩
    have hv' := interior_subset hv
    exact ⟨v, by exact_mod_cast hv'.1.1, by exact_mod_cast hv'.1.2, hv'.2⟩
  · intro h x y hxy
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq2
    obtain ⟨v, hv1, hv2, hv3⟩ := h q r (by exact_mod_cast hr1)
    exact ⟨v, ⟨(hq1.trans (by exact_mod_cast hv1)).le, (lt_trans (by exact_mod_cast hv2) hr2).le⟩, hv3⟩

theorem measurableSet_thin : MeasurableSet {c : Curve | ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ c.trace} := by
  simp_rw [thin_iff]
  refine measurableSet_setOfPred.2 (Measurable.forall fun q => Measurable.forall fun r =>
    Measurable.forall fun _ => Measurable.exists fun v => ?_)
  refine Measurable.and measurable_const (Measurable.and measurable_const ?_)
  exact measurableSet_setOfPred.1 (N17_2Ends.isClosed_mem_trace (realPt v)).measurableSet.compl

end IGBlueprint.Lib.N7_3Fin
