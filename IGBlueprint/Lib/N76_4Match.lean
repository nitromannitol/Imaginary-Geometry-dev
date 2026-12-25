import IGBlueprint.Lib.N76_4Code
import IGBlueprint.Lib.N76_4Totals
import IGBlueprint.Lib.N76_1Readings

/-! Node 76.4: a measurable code of the beads with time in a window, keeping their times and side
length measures. Two bead sequences with the same code have the same beads in the window, up to a
bijection of the indices. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Code IGBlueprint.Lib.N76_4Poisson

/-- Total mass and distribution function at the rationals. -/
abbrev LenCode := ℝ≥0∞ × (ℚ → ℝ≥0∞)

abbrev BeadCode := ℝ × (LenCode × LenCode)

def lenCode (ν : Measure ℝ) : LenCode := (ν univ, fun q => ν (Iic (q:ℝ)))

theorem lenCode_inj {ν ν' : Measure ℝ} (hν : ν univ < ⊤) (h : lenCode ν = lenCode ν') :
    ν = ν' := by
  have h1 : ν univ = ν' univ := (Prod.ext_iff.1 h).1
  haveI : IsFiniteMeasure ν := ⟨hν⟩
  refine ext_of_generate_finite (⋃ q : ℚ, {Iic (q : ℝ)})
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
    Real.isPiSystem_Iic_rat (fun s hs => ?_) h1
  obtain ⟨q, hq⟩ := mem_iUnion.1 hs
  rw [mem_singleton_iff] at hq
  subst hq
  exact congrFun (Prod.ext_iff.1 h).2 q

def beadCode (γ : ℝ) (p : ℝ × Fld quantumStrip) : BeadCode :=
  (p.1, lenCode (stripLengthLimit γ (stripShore p.2 .left)),
    lenCode (stripLengthLimit γ (stripShore p.2 .right)))

theorem measurable_beadCode (γ : ℝ) : Measurable (beadCode γ) := by
  have h : ∀ s, Measurable fun p : ℝ × Fld quantumStrip =>
      lenCode (stripLengthLimit γ (stripShore p.2 s)) := by
    intro s
    have hl : Measurable fun p : ℝ × Fld quantumStrip => stripLengthLimit γ (stripShore p.2 s) :=
      ((IGBlueprint.Lib.N76_1Readings.measurable_stripLengthLimit γ).comp
        (IGBlueprint.Lib.N76_1Readings.measurable_stripShore s)).comp measurable_snd
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hl).prodMk
      (measurable_pi_iff.2 fun q => (Measure.measurable_coe measurableSet_Iic).comp hl)
  exact measurable_fst.prodMk ((h .left).prodMk (h .right))

/-- What makes the code faithful: distinct times, positive finite side lengths, and a finite total
on the left, all in the window `J`. -/
structure GoodWindow (γ : ℝ) (J : Set ℝ) (D : BeadSequence) : Prop where
  times : InjOn (fun n => (D n).1) {n | (D n).1 ∈ J}
  side : ∀ n, (D n).1 ∈ J → ∀ s, (D n).2.length γ s univ ∈ Ioo 0 ⊤
  total : sideMass γ D .left J < ⊤

/-- The beads of `D` and `D'` with time in `J` have the same times and side length measures. -/
def Matched (γ : ℝ) (J : Set ℝ) (D D' : BeadSequence) : Prop :=
  ∃ e : {n | (D n).1 ∈ J} ≃ {n | (D' n).1 ∈ J}, ∀ n : {n | (D n).1 ∈ J},
    (D' (e n)).1 = (D n).1 ∧ ∀ s, (D' (e n)).2.length γ s = (D n).2.length γ s

private def left (k : ℕ) : Set BeadCode := {z | ((k:ℝ≥0∞)+1)⁻¹ < z.2.1.1}

private theorem measurableSet_left (k : ℕ) : MeasurableSet (left k) :=
  measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp measurable_snd))

theorem part_map (γ : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) (D : BeadSequence) :
    (part J D).map (beadCode γ) =
      counting (fun n => beadCode γ ((D n).1, (D n).2.field)) {n | (D n).1 ∈ J} := by
  refine Measure.ext fun s hs => ?_
  have hs' := (measurable_beadCode γ) hs
  have hsJ := hs'.inter (hJ.prod (MeasurableSet.univ (α := Fld quantumStrip)))
  rw [Measure.map_apply (measurable_beadCode γ) hs, part, Measure.restrict_apply hs',
    beadMeasure_apply D hsJ, counting, Measure.sum_apply _ hs]
  refine tsum_congr fun n => ?_
  by_cases h : (D n).1 ∈ J
  · rw [if_pos (show n ∈ {n | (D n).1 ∈ J} from h), Measure.dirac_apply' _ hs]
    by_cases hm : beadCode γ ((D n).1, (D n).2.field) ∈ s
    · rw [indicator_of_mem hm, indicator_of_mem
        (show ((D n).1, (D n).2.field) ∈ beadCode γ ⁻¹' s ∩ J ×ˢ univ from ⟨hm, h, mem_univ _⟩),
        Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hm, indicator_of_notMem fun h' => hm h'.1]
  · rw [if_neg (show n ∉ {n | (D n).1 ∈ J} from h), indicator_of_notMem fun h' => h h'.2.1]
    rfl

/-- A measurable code of point measures which is faithful on good windows. -/
theorem exists_window_code (γ : ℝ) :
    ∃ κ : Measure (ℝ × Fld quantumStrip) → Code, Measurable κ ∧
      ∀ J : Set ℝ, MeasurableSet J → ∀ D D' : BeadSequence, GoodWindow γ J D →
        GoodWindow γ J D' → κ (part J D) = κ (part J D') → Matched γ J D D' := by
  obtain ⟨k0, hk0, hinj⟩ := exists_code left measurableSet_left
  refine ⟨fun μ => k0 (μ.map (beadCode γ)),
    hk0.comp (Measure.measurable_map _ (measurable_beadCode γ)), ?_⟩
  intro J hJ D D' hD hD' h
  -- finiteness and support of the two images
  have len : ∀ (E : BeadSequence) n,
      (beadCode γ ((E n).1, (E n).2.field)).2.1.1 = (E n).2.length γ .left univ :=
    fun E n => rfl
  have supp : ∀ E : BeadSequence, GoodWindow γ J E →
      ((part J E).map (beadCode γ)) (⋃ k, left k)ᶜ = 0 := by
    intro E hE
    have hm : MeasurableSet (⋃ k, left k)ᶜ := (MeasurableSet.iUnion measurableSet_left).compl
    rw [part_map γ hJ, counting, Measure.sum_apply _ hm, ENNReal.tsum_eq_zero]
    intro n
    split_ifs with hn
    · rw [Measure.dirac_apply' _ hm, indicator_of_notMem]
      rw [mem_compl_iff, not_not, mem_iUnion]
      have hpos : (E n).2.length γ .left univ ≠ 0 := (hE.side n hn .left).1.ne'
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos
      refine ⟨k, lt_of_le_of_lt ?_ hk⟩
      exact ENNReal.inv_le_inv.2 le_self_add
    · rfl
  have fin : ∀ E : BeadSequence, GoodWindow γ J E → ∀ k,
      ((part J E).map (beadCode γ)) (left k) < ⊤ := by
    intro E hE k
    have h1 : ((k:ℝ≥0∞)+1)⁻¹ * ((part J E).map (beadCode γ)) (left k) ≤
        sideMass γ E .left J := by
      rw [part_map γ hJ, counting, Measure.sum_apply _ (measurableSet_left k),
        ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => ?_
      by_cases hn : (E n).1 ∈ J
      · rw [if_pos (show n ∈ {n | (E n).1 ∈ J} from hn), if_pos hn,
          Measure.dirac_apply' _ (measurableSet_left k)]
        by_cases hm : beadCode γ ((E n).1, (E n).2.field) ∈ left k
        · rw [indicator_of_mem hm, Pi.one_apply, mul_one]
          exact le_of_lt (hm.trans_eq (len E n))
        · rw [indicator_of_notMem hm, mul_zero]
          exact zero_le
      · rw [if_neg (show n ∉ {n | (E n).1 ∈ J} from hn)]
        simp
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h0 : ((k:ℝ≥0∞)+1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
    rw [htop, ENNReal.mul_top h0] at h1
    exact hE.total.ne (top_le_iff.1 h1)
  have hmu := hinj _ _ (fin D hD) (supp D hD) (supp D' hD') h
  rw [part_map γ hJ, part_map γ hJ] at hmu
  have ht : ∀ E : BeadSequence, GoodWindow γ J E →
      InjOn (fun n => (beadCode γ ((E n).1, (E n).2.field)).1) {n | (E n).1 ∈ J} :=
    fun E hE => hE.times
  obtain ⟨e, he⟩ := exists_matching Prod.fst _ _ _ _ (ht D hD) (ht D' hD') hmu
  refine ⟨e, fun n => ⟨(Prod.ext_iff.1 (he n)).1, fun s => ?_⟩⟩
  have hs := (Prod.ext_iff.1 (he n)).2
  have hfin := (hD'.side (e n) (e n).2 s).2
  cases s
  · exact lenCode_inj hfin (Prod.ext_iff.1 hs).1
  · exact lenCode_inj hfin (Prod.ext_iff.1 hs).2

end IGBlueprint.Lib.N76_4
