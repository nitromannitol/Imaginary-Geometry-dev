import IGBlueprint.Lib.N11_4RnoStp
import IGBlueprint.Lib.N11_4RnsTim
import IGBlueprint.Lib.N11_1RepConv

/-! # Node 11.4, `NearOrd`: the boundary values of the inverse map at one time

`standStep`: the part `StandStep` of `RimStep`. The times are those of `times`; the free values are the real points of `free_R`, `free_L`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal
open QuantumZipper (IsForwardSol fwdMapInv)
open InteractingSLE

namespace IGBlueprint.Lib.N11_4Rns

open IGBlueprint IGBlueprint.Lib.N11_4Rno
open IGBlueprint.Lib.N11_1Rep (bm bp driver_cont driver_zero bm_nonpos bp_nonneg global_trace)
open IGBlueprint.Lib.N11_1FinDefs (Fine)

/-- The free real points at one time. -/
theorem free_values {W : ℝ → ℝ} {η : ℝ → ℂ} {s : ℝ} (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hs : 0 ≤ s) :
    ∃ V : ℝ → ℝ, (∀ q ∉ Icc (bm W s) (bp W s), Tendsto (fwdMapInv W s) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝 (V q : ℂ)) ∧ ∀ u ∈ Icc 0 s, η u ≠ (V q : ℂ)) ∧
      (∀ q < bm W s, V q < 0) ∧ (∀ q, bp W s < q → 0 < V q) ∧ StrictMonoOn V (Iio (bm W s)) ∧ StrictMonoOn V (Ioi (bp W s)) := by
  have hlo := bm_nonpos hW hs
  have hhi := bp_nonneg hW hs
  have h1 : ∀ q : ℝ, ∃ y : ℝ, q ∉ Icc (bm W s) (bp W s) → (q < bm W s → y < 0) ∧ (bp W s < q → 0 < y) ∧
      ∃ v, IsForwardSol W (y : ℂ) s v ∧ v s = (q : ℂ) := fun q => by
    rcases lt_or_ge q (bm W s) with h | h
    · obtain ⟨y, a1, a2⟩ := free_L hW hs h
      exact ⟨y, fun _ => ⟨fun _ => a1, fun h' => absurd (h.trans_le (hlo.trans hhi)) (not_lt.2 h'.le), a2⟩⟩
    · rcases lt_or_ge (bp W s) q with h' | h'
      · obtain ⟨y, a1, a2⟩ := free_R hW hs h'
        exact ⟨y, fun _ => ⟨fun h2 => absurd h2 (not_lt.2 h), fun _ => a1, a2⟩⟩
      · exact ⟨0, fun h2 => absurd ⟨h, h'⟩ h2⟩
  choose V hV using h1
  have oL : ∀ q < bm W s, q ∉ Icc (bm W s) (bp W s) := fun q h h' => absurd h'.1 (not_le.2 h)
  have oR : ∀ q, bp W s < q → q ∉ Icc (bm W s) (bp W s) := fun q h h' => absurd h'.2 (not_le.2 h)
  have hsI : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  refine ⟨V, fun q hq => ?_, fun q hq => (hV q (oL q hq)).1 hq, fun q hq => (hV q (oR q hq)).2.1 hq, fun q hq q' hq' hqq => ?_, fun q hq q' hq' hqq => ?_⟩
  · obtain ⟨h1, h2, v, h3, h4⟩ := hV q hq
    have hne : V q ≠ 0 := by
      rcases lt_or_ge q (bm W s) with h | h
      · exact (h1 h).ne
      · exact (h2 (lt_of_not_ge fun h' => hq ⟨h, h'⟩)).ne'
    exact ⟨value hη hW h0 hs h3 h4, fun u hu => off_trace hη hW h0 hs hne h3 hu⟩
  · obtain ⟨h1, -, v, h3, h4⟩ := hV q (oL q hq)
    obtain ⟨h1', -, v', h3', h4'⟩ := hV q' (oL q' hq')
    rcases lt_trichotomy (V q) (V q') with h | h | h
    · exact h
    · rw [h] at h3
      have e := eqOn_of_isForwardSol hW h3 h3' hsI
      rw [h4, h4'] at e
      exact absurd (Complex.ofReal_injective e) hqq.ne
    · have e := ZhanGT4.re_lt_of_isForwardSol_neg hW h0 (h1 hq) h h3' h3 hsI
      rw [h4, h4', Complex.ofReal_re, Complex.ofReal_re] at e
      exact absurd e (not_lt.2 hqq.le)
  · obtain ⟨-, h2, v, h3, h4⟩ := hV q (oR q hq)
    obtain ⟨-, h2', v', h3', h4'⟩ := hV q' (oR q' hq')
    rcases lt_trichotomy (V q) (V q') with h | h | h
    · exact h
    · rw [h] at h3
      have e := eqOn_of_isForwardSol hW h3 h3' hsI
      rw [h4, h4'] at e
      exact absurd (Complex.ofReal_injective e) hqq.ne
    · have e := re_lt_of_isForwardSol hW h0 (h2' hq') h h3' h3 s hsI
      rw [h4, h4', Complex.ofReal_re, Complex.ofReal_re] at e
      exact absurd e (not_lt.2 hqq.le)

/-- **The boundary values of the inverse map at one time.** -/
theorem standStep : StandStep := by
  intro w a s ha hs hsl
  obtain ⟨η, hη, he, -⟩ := global_trace ha
  have hW := driver_cont ha
  have h0 := driver_zero ha
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hlo : lo a s ≤ 0 := bm_nonpos hW hs'.le
  have hhi : 0 ≤ hi a s := bp_nonneg hW hs'.le
  -- the trace and the path up to `s`
  have hea : ∀ u ∈ Icc (0 : ℝ) s, a.η u.toNNReal = η u := fun u hu => by
    have h1 : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hu.2
    rw [← he u.toNNReal ((ENNReal.coe_le_coe.2 h1).trans hsl.le), Real.coe_toNNReal u hu.1]
  have hinj : InjOn η (Icc 0 (s : ℝ)) := fun u hu u' hu' h => by
    rw [← hea u hu, ← hea u' hu'] at h
    have hm : ∀ u ∈ Icc (0 : ℝ) s, ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun u hu =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)).trans_lt hsl
    have h2 := ha.simple.1 (hm u hu) (hm u' hu') h
    rwa [Real.toNNReal_eq_toNNReal_iff hu.1 hu'.1] at h2
  obtain ⟨t, ht, mL, mR, hc⟩ := times hη hW h0 hs' hinj
  obtain ⟨V, hV, vn, vp, vL, vR⟩ := free_values hη hW h0 hs'.le
  have sL : Ioo (lo a s) 0 ⊆ Icc (lo a s) (hi a s) := fun q hq => ⟨hq.1.le, hq.2.le.trans hhi⟩
  have sR : Ioo 0 (hi a s) ⊆ Icc (lo a s) (hi a s) := fun q hq => ⟨hlo.trans hq.1.le, hq.2.le⟩
  have ins : ∀ q ∈ Ioo (lo a s) (hi a s), q ≠ 0 → 0 < t q ∧ t q < s := fun q hq hq0 => by
    rcases lt_or_gt_of_ne hq0 with h | h
    · obtain ⟨b, hb1, hb2⟩ := exists_between hq.1
      obtain ⟨c, hc1, hc2⟩ := exists_between h
      have hqI : q ∈ Ioo (lo a s) 0 := ⟨hq.1, h⟩
      have hbI : b ∈ Ioo (lo a s) 0 := ⟨hb1, hb2.trans h⟩
      have hcI : c ∈ Ioo (lo a s) 0 := ⟨hq.1.trans hc1, hc2⟩
      exact ⟨(ht b (sL hbI)).1.1.trans_lt (mL hbI hqI hb2), (mL hqI hcI hc1).trans_le (ht c (sL hcI)).1.2⟩
    · obtain ⟨b, hb1, hb2⟩ := exists_between h
      obtain ⟨c, hc1, hc2⟩ := exists_between hq.2
      have hqI : q ∈ Ioo 0 (hi a s) := ⟨h, hq.2⟩
      have hbI : b ∈ Ioo 0 (hi a s) := ⟨hb1, hb2.trans hq.2⟩
      have hcI : c ∈ Ioo 0 (hi a s) := ⟨h.trans hc1, hc2⟩
      exact ⟨(ht c (sR hcI)).1.1.trans_lt (mR hqI hcI hc1), (mR hbI hqI hb2).trans_le (ht b (sR hbI)).1.2⟩
  refine ⟨fun q => (t q).toNNReal, V, ?_, ?_, ?_, ?_, ?_, vn, vp, vL, vR, ?_⟩
  · intro q hq hq0
    have h1 := ins q hq hq0
    have h2 := ht q ⟨hq.1.le, hq.2.le⟩
    refine ⟨Real.toNNReal_pos.2 h1.1, (Real.toNNReal_lt_iff_lt_coe h1.1.le).2 h1.2, ?_⟩
    rw [hea _ h2.1]
    exact h2.2
  · intro q hq
    have hqI : q ∈ Icc (lo a s) (hi a s) := by
      rcases hq with rfl | rfl | rfl
      · exact ⟨le_rfl, hlo.trans hhi⟩
      · exact ⟨hlo, hhi⟩
      · exact ⟨hlo.trans hhi, le_rfl⟩
    have h2 := ht q hqI
    refine ⟨(t q).toNNReal, Real.toNNReal_le_iff_le_coe.2 h2.1.2, ?_⟩
    rw [hea _ h2.1]
    exact h2.2
  · intro q hq
    refine ⟨(hV q hq).1, fun u hu => ?_⟩
    rw [← he u ((ENNReal.coe_le_coe.2 hu).trans hsl.le)]
    exact (hV q hq).2 u ⟨u.coe_nonneg, NNReal.coe_le_coe.2 hu⟩
  · intro q hq q' hq' h
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (ht q (sL hq)).1.1).2 (mL hq hq' h)
  · intro q hq q' hq' h
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (ht q' (sR hq')).1.1).2 (mR hq hq' h)
  · intro x y hxy hsub
    have h1 : Ioo x y ⊆ Icc (lo a s) (hi a s) := hsub.elim (·.trans sL) (·.trans sR)
    have h2 : InjOn t (Ioo x y) := hsub.elim (fun h => mL.injOn.mono h) fun h => mR.injOn.mono h
    obtain ⟨u, hu, h3⟩ := dense_H hη hW h0 hxy (hc.mono h1) (fun u hu => (ht u (h1 hu)).1) h2
    refine ⟨u, hu, ?_⟩
    show 0 < (a.η (t u).toNNReal).im
    rw [hea _ (ht u (h1 hu)).1]
    exact h3

end IGBlueprint.Lib.N11_4Rns
