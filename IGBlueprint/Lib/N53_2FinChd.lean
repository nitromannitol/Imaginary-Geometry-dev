import IGBlueprint.Lib.N50_2FinIdn
import IGBlueprint.Lib.N50_2FinHuf
import IGBlueprint.Lib.N50_2FinSpl
import IGBlueprint.Lib.N63_3FinAEdg

/-!
# Node 53.2: a cut of the chord of a cell at any time

The chord `b` is the path of a good stage. Its beginning up to any time `t` of `(0, 1)` can be cut (`cut_part`), and it has the hull of the stage at a
positive time `T` with the same tip (`exists_fits`). So the driver at the capacity of the cut goes to the tip (`tip`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_2Fin (Cut vp Fc)
open IGBlueprint.Lib.N29_4Fin (Kf)
open IGBlueprint.Lib.N50_2Fin (Fits stage_sv cut_sv)
open IGBlueprint.Lib.N36_2Fin (Sv Past usr usr_mem usr_inv)
open IGBlueprint.Lib.N16_1Fin (Nice)
open QuantumZipper (fwdHull)

local notation "I" => unitInterval

variable {b : Curve} {β : Stage} {φ : ℝ → ℝ} {t : ℝ}

theorem from_usr (x : ℝ≥0) : β.fromTime (usr x) = pt (β.η x) := by
  unfold Stage.fromTime
  rw [ite_eq_left (usr_mem x.coe_nonneg).2, usr_inv x.coe_nonneg, Real.toNNReal_coe]

theorem usr_surj {u : ℝ} (hu : u ∈ I) (hu1 : u < 1) : ∃ x : ℝ≥0, usr x = u := by
  have hd0 : 0 ≤ u / (1 - u) := div_nonneg hu.1 (by linarith)
  refine ⟨(u / (1 - u)).toNNReal, ?_⟩
  rw [Real.coe_toNNReal _ hd0]
  unfold usr
  have : (1 - u) ≠ 0 := by linarith
  field_simp
  ring

theorem usr_le {x y : ℝ≥0} (h : x ≤ y) : usr x ≤ usr y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (N36_2Fin.usr_lt x.coe_nonneg (by exact_mod_cast h)).le

/-- A time of the path before its end is a time of the stage. -/
theorem time_of (h : N17_3Fin.Clocked β.path β.fromTime φ) (ht : t ∈ I) (ht1 : t < 1) :
    ∃ T : ℝ≥0, φ (usr T) = t ∧ β.path.run t = pt (β.η T) := by
  obtain ⟨u, hu, rfl⟩ := h.surj ht
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne hu.2 fun e => ?_
    rw [e, N33_1FinHo.clock_one h] at ht1
    exact lt_irrefl _ ht1
  obtain ⟨T, rfl⟩ := usr_surj hu hu1
  exact ⟨T, rfl, (h.run _ hu).trans (from_usr T)⟩

theorem run_part {r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hr : r ∈ I) : (b.part 0 t).run r = b.run (t * r) :=
  N48_3Fin.part_run b ⟨ht.1.le, ht.2.le⟩ hr

/-- **A cut of the chord.** -/
theorem cut_part (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (ht : t ∈ Ioo (0 : ℝ) 1) : Cut (b.part 0 t) := by
  have hβ : Nice β := N16_1Fin.nice_of_goodSt hg
  subst hb
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hβ
  have hgrow : ∀ {r u : ℝ≥0}, r < u → ¬ β.η '' Icc r u ⊆ β.η '' Icc 0 r ∪ {z | z.im = 0} := fun {r u} hru =>
    N15_1.eta_grows hg.1.1 hβ.2.2.1 hβ.2.2.2 hru (by rw [hg.2.1]; exact ENNReal.coe_lt_top)
  have him : ∀ x : ℝ≥0, 0 ≤ (β.η x).im := fun x => hg.1.2.1 x (by rw [hg.2.1]; exact le_top)
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hu0 : usr ((0 : ℝ≥0) : ℝ) = 0 := by simp [usr]
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [N15_1.trace_part _ le_rfl ht.1.le ht.2.le]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨T, -, e⟩ := time_of h ⟨hr.1, hr.2.trans ht.2.le⟩ (hr.2.trans_lt ht.2)
    rw [e]
    exact ⟨N59_2Fin.pt_mem_closure (him T), OnePoint.coe_ne_infty _⟩
  · show (β.path.part 0 t).run 0 = _
    rw [run_part ht z0, mul_zero]
    have h1 := h.run 0 z0
    rw [N33_1FinHo.clock_zero h] at h1
    rw [h1, ← hu0, from_usr, hg.1.1.1]
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨a, b, ha, hb, hab, h3⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ ∀ t ∈ Icc a b, dist r t < ε := by
      rcases le_or_gt r (1/2) with h4 | h4
      · refine ⟨r, min (r + ε / 2) 1, hr.1, min_le_right _ _, lt_min (by linarith) (by linarith), fun t ht => ?_⟩
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2.trans (min_le_left _ _)]
      · refine ⟨max (r - ε / 2) 0, r, le_max_right _ _, hr.2, max_lt (by linarith) (by linarith), fun t ht => ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.2)]
        linarith [(le_max_left _ _).trans ht.1]
    have m1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → t * x ∈ I ∧ t * x < 1 := fun x hx hx' => by
      have h1 : t * x ≤ t := mul_le_of_le_one_right ht.1.le hx'
      exact ⟨⟨mul_nonneg ht.1.le hx, h1.trans ht.2.le⟩, h1.trans_lt ht.2⟩
    obtain ⟨S, hS, -⟩ := time_of h (m1 a ha (hab.le.trans hb)).1 (m1 a ha (hab.le.trans hb)).2
    obtain ⟨T, hT, -⟩ := time_of h (m1 b (ha.trans hab.le) hb).1 (m1 b (ha.trans hab.le) hb).2
    have hlt : t * a < t * b := mul_lt_mul_of_pos_left hab ht.1
    have hST : S < T := by
      by_contra hn
      have := h.mono (usr_mem T.coe_nonneg).1 (usr_mem S.coe_nonneg).1 (usr_le (not_lt.1 hn))
      rw [hS, hT] at this
      exact absurd hlt (not_lt.2 this)
    obtain ⟨x, hx, hxn⟩ := not_subset.1 (hgrow hST)
    obtain ⟨v, hv, rfl⟩ := hx
    have hxh : β.η v ∈ H := lt_of_le_of_ne (him v) fun e => hxn (Or.inr e.symm)
    have hvm := (usr_mem v.coe_nonneg).1
    have h5 : φ (usr v) ∈ Icc (t * a) (t * b) :=
      ⟨hS ▸ h.mono (usr_mem S.coe_nonneg).1 hvm (usr_le hv.1), hT ▸ h.mono hvm (usr_mem T.coe_nonneg).1 (usr_le hv.2)⟩
    have h7 : φ (usr v) / t ∈ Icc a b := ⟨by rw [le_div_iff₀ ht.1]; linarith [h5.1], by rw [div_le_iff₀ ht.1]; linarith [h5.2]⟩
    have h8 : φ (usr v) / t ∈ I := ⟨ha.trans h7.1, h7.2.trans hb⟩
    refine ⟨_, ⟨h8, ?_⟩, h3 _ h7⟩
    rw [run_part ht h8, mul_div_cancel₀ _ ht.1.ne', h.run _ hvm, from_usr]
    exact ⟨_, hxh, rfl⟩

/-- **The stage of a cut.** -/
theorem exists_fits (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ T, Fits (b.part 0 t) β T ∧ b.run t = pt (β.η T) := by
  have hA := cut_part hg hb ht
  have hβ : Nice β := N16_1Fin.nice_of_goodSt hg
  subst hb
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hβ
  obtain ⟨T, hT, e⟩ := time_of h ⟨ht.1.le, ht.2.le⟩ ht.2
  refine ⟨T, ⟨hA, hg, ?_, ?_⟩, e⟩
  · refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, show usr ((0 : ℝ≥0) : ℝ) = 0 by simp [usr], N33_1FinHo.clock_zero h] at hT
    exact ht.1.ne hT
  · ext y
    by_cases hy : y ∈ H
    · rw [cut_sv hA hy, N15_1.trace_part _ le_rfl ht.1.le ht.2.le, ← hT]
      exact (stage_sv hβ h T hy).symm
    · refine iff_of_false (fun h1 => hy ?_) fun h1 => hy ?_
      · exact h1.1
      · exact (QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1

/-- **The driver goes to the tip.** -/
theorem tip {A : Curve} {T : ℝ≥0} (F : Fits A β T) : A.hydroChart (realPt (β.W (A.halfCut.cap 1))) = pt (β.η T) := by
  have h0 : pt 0 ∈ closure half := N59_2Fin.pt_mem_closure le_rfl
  have h1 := F.chartC h0
  rw [(N50_2Fin.split_path F.good F.pos).2.2.1] at h1
  rw [F.cap, ← h1]
  show _ = A.hydroChart (translate (β.W T) (pt 0))
  congr 1
  show pt ((β.W T : ℝ) : ℂ) = pt (0 + ((β.W T : ℝ) : ℂ))
  rw [zero_add]

end IGBlueprint.Lib.N53_2Fin
