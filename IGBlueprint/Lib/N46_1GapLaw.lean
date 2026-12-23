import IGBlueprint.S42OccupiedData
import IGBlueprint.PlaneSwitches
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N15_5FinWeight
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_2_Carry

/-!
# The signed field in the lens of the sector (node 46.1)

The field in an occupied lens has the gap heights of the dual parameter. Raised by `π χ` and
signed, it is the field of the critical pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib

/-- The critical pair is a legal word at and above eight. -/
theorem criticalPair_legal (K : ℝ) (hK : 8 ≤ K) : (criticalPair K).legal := by
  have hc : (-2 : ℝ) < crit K := by unfold crit; linarith
  have h0 : (0 : ℝ) ≤ crit K := by unfold crit; linarith
  have hcum : ∀ s r, 0 ≤ r → (criticalPair K).cum s r = crit K := by
    intro s r hr
    cases s <;>
      simp [Word.cum, Word.atSide, criticalPair, Word.adjacent, Side.select, hr, Finset.card_univ]
    all_goals
      show ((Finset.univ : Finset (Fin 1)).card : ℝ) * crit K = crit K
      simp
  refine ⟨?_, fun s r hr => by rw [hcum s r hr]; exact hc⟩
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xL, criticalPair, Word.adjacent]
  · fin_cases i; simp [Word.xL, criticalPair, Word.adjacent]
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xR, criticalPair, Word.adjacent]

/-- The boundary value of the critical pair on the two half lines. -/
theorem critical_height (K : ℝ) (hK : 8 ≤ K) :
    lam K * (2 + crit K) = π * chi (dual K) := by
  have hK0 : 0 < K := by linarith
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
  have h16 : Real.sqrt (16 / K) = 4 / Real.sqrt K := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  show π / Real.sqrt K * (2 + (K / 2 - 4))
    = π * (2 / Real.sqrt (16 / K) - Real.sqrt (16 / K) / 2)
  rw [h16]
  field_simp
  rw [Real.sq_sqrt hK0.le]
  ring

/-- The gap heights raised by `π χ` are the outer data of the critical pair. -/
theorem gap_fits (K : ℝ) (hK : 8 ≤ K) :
    N42_2.Fits422 K (criticalPair K) ((gapHeights (dual K)).withHeight (π * chi (dual K))) := by
  have hK0 : 0 < K := by linarith
  have hdd : dual (dual K) = K := by unfold dual; field_simp
  refine ⟨criticalPair_legal K hK, fun y hy => ?_, fun y hy _ => ?_⟩
  · have hy0 : y ≠ 0 := by simpa [gapHeights, Steps.withHeight] using hy
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      have hz' : z < 0 := hz
      simp [Steps.withHeight, gapHeights, hz', h]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
      simp [Steps.withHeight, gapHeights, hz', not_lt.2 h.le]
  · have hy0 : y ≠ 0 := by simpa [gapHeights, Steps.withHeight] using hy
    have hinv : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
    have hh : (criticalPair K).heights K (-y⁻¹)
        = if -y⁻¹ < 0 then -lam K * (1 + crit K) else lam K * (1 + crit K) :=
      N15_5Fin.heights_adjacent K (crit K) (crit K) hinv
    have hc := critical_height K hK
    show ((if y < 0 then lp (dual K) else -lp (dual K)) - π * chi (dual K)) + π * chi (dual K)
      = -(criticalPair K).heights K (-y⁻¹)
        + (if y < 0 then -(-π * chi (dual K)) else (-π * chi (dual K)))
    rw [hh, show lp (dual K) = lam K by rw [lp, hdd]]
    rcases lt_or_gt_of_ne hy0 with h | h
    · have h' : ¬ -y⁻¹ < 0 := not_lt.2 (neg_nonneg.2 (inv_lt_zero.2 h).le)
      rw [if_pos h, if_neg h', if_pos h]
      linear_combination hc
    · have h' : -y⁻¹ < 0 := neg_neg_iff_pos.2 (inv_pos.2 h)
      rw [if_neg (not_lt.2 h.le), if_pos h', if_neg (not_lt.2 h.le)]
      linear_combination -hc

/-- Raising a boundary field by a constant raises its heights. -/
theorem law_withHeight {b : Steps} (hb : b.valid) (hb' : ∀ c, (b.withHeight c).valid) (c : ℝ) :
    b.law.map (fun g => shift g c) = (b.withHeight c).law := by
  set b' := b.withHeight c with hbdef
  have hm := N42_1WordField.steps_mean_spec hb
  have hm' := N42_1WordField.steps_mean_spec (b := b') (hb' c)
  have hloc : LocallyIntegrableOn b.mean (points hWin) :=
    hm.1.continuousOn.locallyIntegrableOn hWin.isOpen.measurableSet
  have h2 : InteractingSLE.IsBoundedHarmonicExtension b'.value (b'.changes : Set ℝ)
      (fun z => b.mean z + c) := by
    obtain ⟨hh, ⟨C, hC⟩, hl⟩ := hm
    refine ⟨fun z hz => (hh z hz).add (InnerProductSpace.harmonicAt_const _),
      ⟨C + |c|, fun z hz => (abs_add_le _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => ?_⟩
    exact (hl x hx).add_const c
  have heq : EqOn (fun z => b.mean z + c) b'.mean QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (b'.changes.finite_toSet) hm' h2
  have e : ∀ φ : HTest, ∫ x, b'.mean x * φ x = ∫ x, (fun z => b.mean z - (-c)) x * φ x :=
      fun φ => by
    congr 1
    funext x
    by_cases hx : x ∈ points hWin
    · have h3 : b.mean x + c = b'.mean x := heq hx
      change b'.mean x * φ x = (b.mean x - (-c)) * φ x
      rw [sub_neg_eq_add, h3]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm)
      rw [this, mul_zero, mul_zero]
  have hlaw : gffLaw hWin b'.mean = gffLaw hWin (fun z => b.mean z - (-c)) := by
    unfold gffLaw GFF
    simp_rw [e]
  change (gffLaw hWin b.mean).map (fun g => shift g c) = gffLaw hWin b'.mean
  rw [hlaw, N14_1.gffLaw_sub_const hloc (-c), neg_neg]

theorem gapHeights_valid (k : ℝ) (c : ℝ) : ((gapHeights k).withHeight c).valid := by
  intro y hy
  have hy0 : y ≠ 0 := by simpa [gapHeights, Steps.withHeight] using hy
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    have hz' : z < 0 := hz
    simp [Steps.withHeight, gapHeights, hz', h]
  · filter_upwards [Ioi_mem_nhds h] with z hz
    have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
    simp [Steps.withHeight, gapHeights, hz', not_lt.2 h.le]

/-- Piece 3 of 46.1. The signed field in the lens has the law of the field of the critical pair. -/
theorem gap_law (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (l : Lens) (J : Measure PlaneField)
    (hl : HasLawOn J (l.field p 0) (gapHeights p.q).law) :
    HasLawOn J (fun h => signedIn (dual K) (shift (l.field p 0 h) (π * chi (dual K))))
      ((criticalPair K).field K) := by
  rw [hp.2.1] at hl
  have h0 : (gapHeights (dual K)).valid := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa [gapHeights] using hy
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      have hz' : z < 0 := hz
      simp [gapHeights, hz', h]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
      simp [gapHeights, hz', not_lt.2 h.le]
  have hlaw := law_withHeight h0 (gapHeights_valid (dual K)) (π * chi (dual K))
  have hsm : Measurable fun g : HField => shift g (π * chi (dual K)) := N14_1.measurable_shift_c _
  have h1 : HasLawOn J (fun h => shift (l.field p 0 h) (π * chi (dual K)))
      ((gapHeights (dual K)).withHeight (π * chi (dual K))).law := by
    refine ⟨hsm.comp_aemeasurable hl.1, ?_⟩
    rw [← hlaw, ← hl.2, AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hl.1]
    rfl
  have hs := N42_2.signed_steps K (by linarith) (criticalPair K) _ (gap_fits K hK)
  refine ⟨(h1.2 ▸ hs.1).comp_aemeasurable h1.1, ?_⟩
  rw [← hs.2, ← h1.2, AEMeasurable.map_map_of_aemeasurable (h1.2 ▸ hs.1) h1.1]
  rfl

end IGBlueprint.Lib.N46_1
