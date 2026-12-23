import IGBlueprint.Lib.N53_2FinCut
import IGBlueprint.Lib.N63_1FinHst
import IGBlueprint.Lib.N63_1FinRds
import IGBlueprint.Lib.N63_1FinMeb

/-!
# Node 53.3: the field at the two new sides of the chord of a cell

`sw_of`: the chord `b`, cut at the time at which the component of the label is born, is the stage at the swallowing time of the label.
`side_ae`: for almost every signed field, at all such cuts, the field in the half-plane of the cut has the two critical heights at the two new sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_2Fin (Cut)
open IGBlueprint.Lib.N50_2Fin (Fits stage_sv cut_sv swE)
open IGBlueprint (criticalStage)
open IGBlueprint.Lib.N36_2Fin (Sv Past usr usr_mem)
open IGBlueprint.Lib.N16_1Fin (Nice)
open QuantumZipper (fwdHull)

variable {b : Curve} {β : Stage} {t : ℝ} {q : ℂ}

/-- **The cut at the birth of the component of a label.** -/
theorem sw_of (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (ht : t ∈ Ioo (0 : ℝ) 1) (hq : q ∈ H)
    (hd : pt q ∉ b.survivor half pole t) (hn : ∀ s ∈ Ico (0 : ℝ) t, pt q ∈ b.survivor half pole s) :
    ∃ T, Fits (b.part 0 t) β T ∧ swE q β = T ∧ b.run t = pt (β.η T) := by
  have hA := N53_2Fin.cut_part hg hb ht
  have hβ : Nice β := N16_1Fin.nice_of_goodSt hg
  subst hb
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hβ
  have hs : ∀ s ∈ Icc (0 : ℝ) t, β.path.survivor half pole s = Sv (Past β.path s) pole := fun s hs => by
    show activeRegion half pole (β.path.part 0 s).trace = _
    rw [N15_1.trace_part _ le_rfl hs.1 (hs.2.trans ht.2.le)]; rfl
  obtain ⟨T, hT, -⟩ := N53_2Fin.time_of h ⟨ht.1.le, ht.2.le⟩ ht.2
  have hm : q ∈ β.toDrive.hull T := (stage_sv hβ h T hq).2 (by rw [hT, ← hs t ⟨ht.1.le, le_rfl⟩]; exact hd)
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < β.life := fun s => by rw [hβ.2.1]; exact ENNReal.coe_lt_top
  have hsw : swE q β ≤ T := sInf_le ⟨T, ⟨hlt T, hm⟩, rfl⟩
  obtain ⟨T₀, hT₀, e⟩ := N50_2Fin.swE_mem hq hβ.2.2.1 (hsw.trans_lt ENNReal.coe_lt_top).ne
  have hle : T₀ ≤ T := by rw [e] at hsw; exact_mod_cast hsw
  have h0 : 0 ≤ φ (usr T₀) := by
    have := h.mono (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ unitInterval) (usr_mem T₀.coe_nonneg).1 (usr_mem T₀.coe_nonneg).1.1
    rwa [N33_1FinHo.clock_zero h] at this
  have h1 : φ (usr T₀) ≤ t := hT ▸ h.mono (usr_mem T₀.coe_nonneg).1 (usr_mem T.coe_nonneg).1 (N53_2Fin.usr_le hle)
  have h2 : φ (usr T₀) = t := by
    refine h1.eq_or_lt.resolve_right fun hlt => ?_
    refine (stage_sv hβ h T₀ hq).1 hT₀.2 ?_
    rw [← hs _ ⟨h0, h1⟩]; exact hn _ ⟨h0, hlt⟩
  refine ⟨T₀, ⟨hA, hg, ?_, ?_⟩, e, ?_⟩
  · refine pos_iff_ne_zero.2 fun h3 => ?_
    rw [h3, show usr ((0 : ℝ≥0) : ℝ) = 0 by simp [usr], N33_1FinHo.clock_zero h] at h2
    exact ht.1.ne h2
  · ext y
    by_cases hy : y ∈ H
    · rw [cut_sv hA hy, N15_1.trace_part _ le_rfl ht.1.le ht.2.le, ← h2]
      exact (stage_sv hβ h T₀ hy).symm
    · refine iff_of_false (fun h1 => hy ?_) fun h1 => hy ?_
      · exact h1.1
      · exact (QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1
  · rw [← h2, h.run _ (usr_mem T₀.coe_nonneg).1, N53_2Fin.from_usr]

/-- The half-plane field of the cut, seen from the driver, has the two critical heights at the two new sides. -/
def Sides (K : ℝ) (g : HField) (A : Curve) (W : ℝ) : Prop :=
  boundaryValue (moveField hWin W 0 (A.hydroField K g)) (Ioo (A.endImage .left - W) 0) (-lam K) ∧
    boundaryValue (moveField hWin W 0 (A.hydroField K g)) (Ioo 0 (A.endImage .right - W)) (lam K)

theorem cum_zero {K : ℝ} {e : Side → ℝ} {s : Side} {r : ℝ} (h : r < |e s|) : (N63_1Fin.wd K e).cum s r = 0 := by
  cases s
  · show ∑ i : Fin 1, (if |e .left| ≤ r then crit K else 0) = 0
    rw [Fin.sum_univ_one, ite_eq_right (not_le.2 h)]
  · show ∑ i : Fin 1, (if |e .right| ≤ r then crit K else 0) = 0
    rw [Fin.sum_univ_one, ite_eq_right (not_le.2 h)]

theorem side_read {K : ℝ} {e : Side → ℝ} {g : HField} (hR : N62_8Fin.Reads K (N63_1Fin.wd K e) g) :
    boundaryValue g (Ioo (e .left) 0) (-lam K) ∧ boundaryValue g (Ioo 0 (e .right)) (lam K) := by
  constructor
  · rcases le_or_gt 0 (e .left) with h | h
    · rw [Ioo_eq_empty (not_lt.2 h)]; exact N63_1Fin.bv_empty _ _
    · have := hR .left (Ioo (e .left) 0) 0 ⟨isOpen_Ioo, isConnected_Ioo h, fun x hx => (by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith [hx.2]), fun x hx => cum_zero (by
        rw [abs_of_neg hx.2, abs_of_neg h]; linarith [hx.1])⟩
      simpa [Side.sign] using this
  · rcases le_or_gt (e .right) 0 with h | h
    · rw [Ioo_eq_empty (not_lt.2 h)]; exact N63_1Fin.bv_empty _ _
    · have := hR .right (Ioo 0 (e .right)) 0 ⟨isOpen_Ioo, isConnected_Ioo h, fun x hx => (by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith [hx.1]), fun x hx => cum_zero (by
        rw [abs_of_pos hx.1, abs_of_pos h]; exact hx.2)⟩
      simpa [Side.sign] using this

/-- **The two heights at all cuts.** -/
theorem side_ae {K : ℝ} (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ H,
    pt q ∉ (graphPath K (criticalPair K) g).trace → pt q ∉ (graphPath K (criticalPair K) g).survivor half pole t →
    (∀ s ∈ Ico (0 : ℝ) t, pt q ∈ (graphPath K (criticalPair K) g).survivor half pole s) →
      Sides K g ((graphPath K (criticalPair K) g).part 0 t)
        ((criticalStage K g).W (((graphPath K (criticalPair K) g).part 0 t).halfCut.cap 1)) := by
  obtain ⟨S, hS, hS1, hS2⟩ := N63_1Fin.exists_reads K
  have hm : MeasurableSet {p : (Side → ℝ) × HField | (N63_1Fin.wd K p.1, p.2) ∈ S} :=
    (((N63_1Fin.meas_wd K).comp measurable_fst).prodMk measurable_snd) hS
  filter_upwards [N63_1Fin.law_ae hK (N47_2Fin.Wal.UM.of hm) fun e he => hS1 _ (N63_1Fin.wd_ordered he), N50_2Fin.stg_ae hK.1,
    N53_2Fin.ccut_ae hK] with g h1 G h2 t ht q hq hqt hd hn
  obtain ⟨T, F, e1, e2⟩ := sw_of G.good G.path ht hq hd hn
  have hC := h2 t ht
  set A := (graphPath K (criticalPair K) g).part 0 t with hA
  have hcap : A.halfCut.cap 1 = T := F.cap
  have hne : (criticalStage K g).η T ≠ q := fun e => hqt (by
    rw [← e, ← e2]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  obtain ⟨B, hp⟩ := G.sle
  have hw := F.word hp
  have hdp : N63_1Fin.dps ((criticalStage K g).reword (criticalPair K) T) =
      fun s => A.endImage s - (criticalStage K g).W T := by rw [hw]; funext s; cases s <;> rfl
  have h3 := h1 q hq T e1 hne (by
    refine ⟨by rw [hw]; rfl, by rw [hw]; rfl, ?_⟩
    rw [hdp]
    have hd := hC.drv
    rw [hcap] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2], by linarith [hC.lt]⟩)
  rw [hdp, ← F.field] at h3
  have := side_read (hS2 _ h3)
  rw [hcap]
  exact this

end IGBlueprint.Lib.N53_3Fin
