import IGBlueprint.Lib.N53_2FinCrv
import IGBlueprint.Lib.N48_4FinCel

/-!
# Node 53.2: the shores and their tails

`shore_line`: a translate of a packed line. `side_feet`: the foot of the past on a shore, and the tail beyond the foot. `prec_tail`: the order along a tail.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk firstTime_run openTrace_simple packed_trace packed_simple lineArc_injOn lineArc_zero lineArc_one lineArc_mid)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk dk_vertex arc_deck)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig sig_lt)

variable {e : Passage} {M : ℝ → ℂ} {T : Set ℂ} {R : Set Sph} {m : ℝ}

theorem arc_sig' (M : ℝ → ℂ) (m : ℝ) : lineArc M (Real.sigmoid m) = pk (M m) := by rw [lineArc_mid (sig_mem m), lt_sig]

theorem sh_line (h : ProperLine e.pos) (j : ℤ) : ProperLine (sh e j).pos := N29_2.properLine_deck h j

theorem arc_dk (e : Passage) (j : ℤ) (t : ℝ) : pt (lineArc (sh e j).pos t) = dk j (pt (lineArc e.pos t)) := arc_deck (f := e.pos) (g := (sh e j).pos) rfl t

theorem arc_inj (h : ProperLine M) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : pt (lineArc M s) = pt (lineArc M t)) : s = t :=
  lineArc_injOn h hs ht (OnePoint.coe_injective e)

/-- The tail of a shore. -/
theorem tail_fun (h : ProperLine e.pos) (j : ℤ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    ((e.packedLine.map (packedDeck j)).between (pt (lineArc (sh e j).pos ν)) (pt 1)) = Curve.ofFun fun u => pt (lineArc (sh e j).pos (ν + u * (1 - ν))) := by
  have h1 := between_fun (sh_line h j) hν ⟨zero_le_one, le_rfl⟩ hν.2
  rw [lineArc_one] at h1
  rw [line_deck h j]; exact h1

theorem seg_mem {s t u : ℝ} (hst : s ≤ t) (hu : u ∈ Icc (0 : ℝ) 1) : s + u * (t - s) ∈ Icc s t := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

theorem seg_cont (h : ProperLine M) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    ContinuousOn (fun u : ℝ => pt (lineArc M (s + u * (t - s)))) (Icc 0 1) :=
  (arc_cont h).comp (by fun_prop) fun _ hu => ⟨hs.trans (seg_mem hst hu).1, (seg_mem hst hu).2.trans ht⟩

theorem seg_surj {s t q : ℝ} (hst : s < t) (hq : q ∈ Icc s t) : ∃ u ∈ Icc (0 : ℝ) 1, s + u * (t - s) = q := by
  have hd : 0 < t - s := sub_pos.2 hst
  exact ⟨(q - s) / (t - s), ⟨div_nonneg (by linarith [hq.1]) hd.le, (div_le_one hd).2 (by linarith [hq.2])⟩, by rw [div_mul_cancel₀ _ hd.ne']; ring⟩

/-- The trace of a tail. -/
theorem tail_trace (h : ProperLine e.pos) (j : ℤ) {ν : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) :
    ((e.packedLine.map (packedDeck j)).between (pt (lineArc (sh e j).pos ν)) (pt 1)).trace = (fun q => pt (lineArc (sh e j).pos q)) '' Icc ν 1 := by
  rw [tail_fun h j ⟨hν.1, hν.2.le⟩]
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (seg_cont (sh_line h j) hν.1 le_rfl hν.2.le)
  rw [hφ.trace]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, seg_mem hν.2.le hu, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨u, hu, rfl⟩ := seg_surj hν.2 hq
    exact ⟨u, hu, rfl⟩

theorem tail_start (h : ProperLine e.pos) (j : ℤ) {ν : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) :
    ((e.packedLine.map (packedDeck j)).between (pt (lineArc (sh e j).pos ν)) (pt 1)).start = pt (lineArc (sh e j).pos ν) := by
  rw [tail_fun h j ⟨hν.1, hν.2.le⟩]
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (seg_cont (sh_line h j) hν.1 le_rfl hν.2.le)
  rw [hφ.start, zero_mul, add_zero]

/-- **The order along a tail.** -/
theorem prec_tail (h : ProperLine e.pos) (j : ℤ) {ν q q' : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1) (hq : q ∈ Icc ν 1) (hq' : q' ∈ Icc ν 1) (hqq : q ≤ q') :
    ((e.packedLine.map (packedDeck j)).between (pt (lineArc (sh e j).pos ν)) (pt 1)).precedes
      (pt (lineArc (sh e j).pos q)) (pt (lineArc (sh e j).pos q')) := by
  have h1 := tail_trace h j hν
  refine ⟨h1 ▸ ⟨q, hq, rfl⟩, h1 ▸ ⟨q', hq', rfl⟩, ?_⟩
  rw [tail_fun h j ⟨hν.1, hν.2.le⟩]
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (seg_cont (sh_line h j) hν.1 le_rfl hν.2.le)
  have hd : 0 < 1 - ν := sub_pos.2 hν.2
  have hin : InjOn (fun u : ℝ => pt (lineArc (sh e j).pos (ν + u * (1 - ν)))) (Icc 0 1) := fun u hu v hv he => by
    have h2 := arc_inj (sh_line h j) ⟨hν.1.trans (seg_mem hν.2.le hu).1, (seg_mem hν.2.le hu).2⟩
      ⟨hν.1.trans (seg_mem hν.2.le hv).1, (seg_mem hν.2.le hv).2⟩ he
    exact mul_right_cancel₀ hd.ne' (add_left_cancel h2)
  have hs := hφ.simple hin
  obtain ⟨u, hu, rfl⟩ := seg_surj hν.2 hq
  obtain ⟨u', hu', rfl⟩ := seg_surj hν.2 hq'
  have e1 := hφ.run u hu
  have e2 := hφ.run u' hu'
  rw [← e1, ← e2, firstTime_run hs (hφ.maps hu), firstTime_run hs (hφ.maps hu')]
  exact hφ.mono hu hu' (le_of_mul_le_mul_right (by linarith) hd)

/-- **The foot and the tail of a shore.** `R` is the trace of the past, `T` its part in the logarithmic plane. -/
theorem side_feet (h : ProperLine e.pos) (hm : ∀ u, e.pos u ∈ T ↔ m ≤ u) (hR : ∀ z, pt (pk z) ∈ R ↔ z ∈ T) (h1 : pt 1 ∈ R) (h0 : pt (-1) ∉ R)
    (hP : R ⊆ Pts) (j : ℤ) :
    packedDeck j (pt (pk (e.pos m))) = pt (lineArc (sh e j).pos (Real.sigmoid m)) ∧
    packedDeck j (pt (pk (e.pos m))) ∈ (e.packedLine.map (packedDeck j)).openTrace ∧
    (e.packedLine.map (packedDeck j)).trace ∩ packedDeck j '' R =
      ((e.packedLine.map (packedDeck j)).between (packedDeck j (pt (pk (e.pos m)))) (pt 1)).trace := by
  have hs := sh_line h j
  have e0 : packedDeck j (pt (pk (e.pos m))) = pt (lineArc (sh e j).pos (Real.sigmoid m)) := by
    rw [pd_dk j (.inr (.inr ⟨_, rfl⟩)), arc_dk, arc_sig']
  have hν := sig_mem m
  refine ⟨e0, ?_, ?_⟩
  · rw [e0, line_deck h j, openTrace_simple (packed_simple hs), packed_trace hs]
    refine ⟨⟨_, ⟨_, Ioo_subset_Icc_self hν, rfl⟩, rfl⟩, ?_⟩
    rw [packed_fun hs]
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (arc_cont hs)
    rw [hφ.start, hφ.finish]
    rintro (h2 | h2)
    · exact hν.1.ne' (arc_inj hs (Ioo_subset_Icc_self hν) ⟨le_rfl, zero_le_one⟩ h2)
    · exact hν.2.ne (arc_inj hs (Ioo_subset_Icc_self hν) ⟨zero_le_one, le_rfl⟩ h2)
  · rw [e0, tail_trace h j ⟨hν.1.le, hν.2⟩, line_deck h j, packed_trace hs]
    have key : ∀ q ∈ Icc (0 : ℝ) 1, pt (lineArc e.pos q) ∈ R ↔ Real.sigmoid m ≤ q := fun q hq => by
      rcases N29_5Fin.Icc_cases hq with rfl | rfl | h2
      · rw [lineArc_zero]; exact iff_of_false h0 (not_le.2 hν.1)
      · rw [lineArc_one]; exact iff_of_true h1 hν.2.le
      · rw [lineArc_mid h2, hR, hm, ← N29_5Fin.lt_strictMono.le_iff_le hν h2, lt_sig]
    ext x
    constructor
    · rintro ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, y, hy, e1⟩
      rw [pd_dk j (hP hy), show pt (lineArc (sh e j).pos q) = _ from arc_dk e j q] at e1
      have e2 := (dk j).injective e1
      exact ⟨q, ⟨(key q hq).1 (e2 ▸ hy), hq.2⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hν.1.le.trans hq.1, hq.2⟩
      refine ⟨⟨_, ⟨q, hq', rfl⟩, rfl⟩, _, (key q hq').2 hq.1, ?_⟩
      rw [pd_dk j (arc_pts _ hq')]; exact (arc_dk e j q).symm

end IGBlueprint.Lib.N53_2Fin
