import IGBlueprint.Lib.N1_1CapPass
import IGBlueprint.Lib.N1_1CurveLimit

/-! The unspent localization budget and the initial value of each
compensated test depend only on the observed prefix. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

open IGBlueprint
open scoped ENNReal

theorem observed_at_cut {E : Set Curve} {Φ : Curve → ℝ≥0∞} (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ w ∈ unitInterval, Φ (c.part 0 w) = capU c w)
    {c d : Curve} (hc : c ∈ E) (hd : d ∈ E) {u : ℝ≥0} (x : ℝ)
    (h : (passStop Φ u).cut c = (passStop Φ u).cut d) :
    EqOn (observed E x c) (observed E x d) (Icc 0 (u : ℝ)) := by
  intro s hs
  simp only [observed,indicator_of_mem hc,indicator_of_mem hd]
  have hle := (Real.toNNReal_le_iff_le_coe).mpr hs.2
  rcases hle.eq_or_lt with ht | ht
  · obtain ⟨hW,hV⟩ := drive_at_capacity hg he hc hd u x h
    rw [ht,hW,hV]
  obtain ⟨hs',hT,-⟩ := capacity_pass hg he hc u
  obtain ⟨hr,-⟩ := capacity_pass hg he hd u
  rw [passStop_cut,passStop_cut] at h
  have hl := (NNReal.coe_lt_coe.mpr ht).trans_eq hT.symm
  exact congrArg₂ (· - ·)
    (VE_eq_of_part hc hd (hg _ hc) (hg _ hd) (passT_mem c) hs' (passT_mem d) hr h x hl)
    (WE_eq_of_part hc hd (hg _ hc) (hg _ hd) (passT_mem c) hs' (passT_mem d) hr h hl)

variable {Ω : Type*} {X : Ω → ℝ → ℝ} {c d : Ω} {u : ℝ≥0}

theorem common_integral (h : EqOn (X c) (X d) (Icc 0 (u : ℝ)))
    (f : ℝ → ℝ) {r : ℝ≥0} (hr : r ≤ u) :
    (∫ s in (0 : ℝ)..r, f (X c s)) = ∫ s in (0 : ℝ)..r, f (X d s) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le r.coe_nonneg] at ht
  rw [h (show t ∈ Icc (0 : ℝ) u from ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.mpr hr)⟩)]

theorem exit_after_of_prefix (h : EqOn (X c) (X d) (Icc 0 (u : ℝ))) (k : ℕ)
    (hd : u ≤ exitT (control X) k d) : u ≤ exitT (control X) k c := by
  refine le_csInf ⟨(k : ℝ≥0),Or.inr rfl⟩ fun s hs => ?_
  rcases hs with hs|hs
  · by_contra! hsu
    have he : control X s c = control X s d := by
      unfold control
      rw [h (show (s : ℝ) ∈ Icc (0 : ℝ) u from ⟨s.2, NNReal.coe_le_coe.mpr hsu.le⟩),
        h (left_mem_Icc.mpr u.2),common_integral h (fun z => z⁻¹) hsu.le]
    have hle : exitT (control X) k d ≤ s := csInf_le (OrderBot.bddBelow _)
      (show s ∈ ({t | ((k : ℝ≥0) : ℝ) ≤ |control X t d|} ∪ {(k : ℝ≥0)}) from
        Or.inl (by simp only [mem_setOf_eq,← he]; exact hs))
    exact (not_le.mpr hsu) (hd.trans hle)
  · rw [mem_singleton_iff] at hs
    exact (hd.trans (exitT_le _ _ _)).trans_eq hs.symm

theorem common_test (h : EqOn (X c) (X d) (Icc 0 (u : ℝ))) (b σ : ℝ) (n : ℕ) :
    correctedTest b σ n (X c) u = correctedTest b σ n (X d) u := by
  unfold correctedTest
  rw [h (right_mem_Icc.mpr u.2),h (left_mem_Icc.mpr u.2),
    common_integral h (fun z => drift b σ ((n + 1 : ℝ) * z) / z) le_rfl]

end IGBlueprint.Lib.N1_1.GapCutoff
