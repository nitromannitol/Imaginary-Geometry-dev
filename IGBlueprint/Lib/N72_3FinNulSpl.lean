import IGBlueprint.Lib.N72_3FinNulDefs
import IGBlueprint.Lib.N72_3FinInj
import IGBlueprint.Lib.N72_3FinClk
import IGBlueprint.Lib.N47_2FinEdgCut
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N47_2FinCovPre
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N44_2FinCas
import IGBlueprint.Lib.N64_8FinRgh

/-!
# Node 72.3, `NullStep`: a point of the lap on the left bank is a split point

Such a point is on both banks, so the lifted path visits it once and it splits the lifted path (`N47_2Fin.cut_split`). By the clause `once` of `Old` the
same holds for the path in the disc: `splitStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N47_2Fin (Whole arcF arc_def)

variable {r : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R : Curve}

namespace Old

variable (h : Old r t E W X R)
include h

theorem cont_E : ContinuousOn E (closure half) := h.ext.2

theorem lap_facts : ((linePiece 0 (-1)).map E).start = E (realPt 0) ∧ ((linePiece 0 (-1)).map E).finish = E (realPt (-1)) ∧
    ((linePiece 0 (-1)).map E).trace = E '' (realPt '' Icc (-1) 0) := by
  have h1 : (linePiece 0 (-1)).trace ⊆ closure half := by rw [Pair.lapF.1]; rintro _ ⟨y, -, rfl⟩; exact real_cl y
  obtain ⟨a, b, c⟩ := N7_4Fin.map_facts' (h.cont_E.mono h1)
  exact ⟨a.trans (congrArg E Pair.lapF.2.1), b.trans (congrArg E Pair.lapF.2.2), by rw [c, Pair.lapF.1]⟩

theorem E_inj {x y : ℝ} (e : E (realPt x) = E (realPt y)) : x = y := real_inj (h.inj (real_cl _) (real_cl _) e)

/-- A point of the lap is on the right bank. -/
theorem lap_on {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 0) : E (realPt y) ∈ (W .right).trace := by
  rw [h.right, N7_3Fin.trace_join (h.lap_facts.2.1.trans h.joint.symm), h.lap_facts.2.2]
  exact Or.inl ⟨_, ⟨y, hy, rfl⟩, rfl⟩

/-- An inner point of the lap is not the opening. -/
theorem lap_pole {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 0) : E (realPt y) ≠ X.start := fun e => by
  have hj := h.lap_facts.2.1.trans h.joint.symm
  have hs := (h.enc.1.1 .right).1
  have hf := (h.enc.1.1 .right).2.2
  rw [h.right] at hs hf
  have h1 : R.finish = X.start := (finish_join hj).symm.trans hf
  have hne : ((linePiece 0 (-1)).map E).start ≠ ((linePiece 0 (-1)).map E).finish := by
    rw [h.lap_facts.1, h.lap_facts.2.1]
    intro e1
    have := h.E_inj e1
    norm_num at this
  have hR : R.start ≠ R.finish := by
    rw [h.joint, h1, ← e]
    intro e1
    exact hy.1.ne (h.E_inj e1)
  have h2 := N44_2Fin.join_meet hj hne hR hs (q := E (realPt y)) (by rw [h.lap_facts.2.2]; exact ⟨_, ⟨y, ⟨hy.1.le, hy.2.le⟩, rfl⟩, rfl⟩)
    (by rw [e, ← h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  rw [h.lap_facts.2.1] at h2
  exact hy.1.ne' (h.E_inj h2)

theorem X_in : X.trace ⊆ W.closed := N47_2Fin.trace_closed (N47_2Fin.pre_of_ordered h.enc.1)

theorem zero_not : pt 0 ∉ W.closed := fun h1 => by
  have h2 : pt 0 ∈ W.closed ∩ E '' closure half := ⟨h1, IGBlueprint.pole, N17_2Chart.pole_mem, h.pole⟩
  rw [h.meet] at h2
  obtain ⟨_, ⟨y, -, rfl⟩, e⟩ := h2
  rw [← h.pole] at e
  exact real_ne y (h.inj (real_cl y) N17_2Chart.pole_mem e)

/-- The boundary value at a point of the lap. -/
theorem cone_lap (y : ℝ) : coneProjection (E (realPt y)) = pt (bd r t y) := by
  have h1 : coneProjection (E (realPt y)) = chartAt r t (ConeCollision.raw (realPt y)) := h.cover (real_cl y)
  rw [h1, show realPt y = pt (y : ℂ) from rfl, raw_pt]
  show pt (r.inv t (cis (r.W t) * _)) = pt (radialInv r.W t _)
  congr 2
  show cis (r.W t) * Complex.exp (fullTurn * Complex.I * (y : ℂ)) = _
  unfold cis fullTurn
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem cont_X : ContinuousOn (coneProjection ∘ X.run) (Icc 0 1) := fun s hs => by
  have h1 : X.run s ≠ pt 0 := fun e => h.zero_not (e ▸ h.X_in ⟨s, hs, rfl⟩)
  have h2 : ContinuousAt coneProjection (X.run s) := by rw [cone_eq]; exact N57_2Fin.cov_cont 1 h1
  exact h2.comp_continuousWithinAt (N1_2.continuousOn_run X s hs)

/-- **An inner point of the lap on the left bank is a split point.** -/
theorem spl (hA : AllGen r.W) (ht : 0 < t) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 0) (hl : E (realPt y) ∈ (W .left).trace) : Spl r.tip t (bd r t y) := by
  set F := coneProjection
  set z := E (realPt y) with hz
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hcon : z ∈ W.contacts := ⟨hl, h.lap_on ⟨hy.1.le, hy.2.le⟩⟩
  have hvis : X.visits z = 1 := h.enc.1.2.2.2.2.2.2.2.2.1 z hcon
  have hzX : z ∈ X.trace := (h.enc.1.2.2.2.2.2.2.1 .left).1 hl
  obtain ⟨T₀, hT₀, eT⟩ := hzX
  have honce : ∀ s ∈ Icc (0 : ℝ) 1, X.run s = z → s = T₀ := N47_2Fin.once hvis hT₀ eT
  have hz0 : z ≠ E (realPt 0) := fun e => hy.2.ne (h.E_inj e)
  have hz1 : z ≠ E (realPt (-1)) := fun e => hy.1.ne' (h.E_inj e)
  have T0 : 0 < T₀ := hT₀.1.lt_of_ne fun e => h.lap_pole hy (by rw [← hz, ← eT, ← e]; rfl)
  have T1 : T₀ < 1 := hT₀.2.lt_of_ne fun e => hz0 (by rw [← h.finish, ← eT, e]; rfl)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, X.run s ∈ W.closed := fun s hs => h.X_in ⟨s, hs, rfl⟩
  have hF : F z = pt (bd r t y) := h.cone_lap y
  -- the two clocks of the path in the disc
  obtain ⟨φ, hφ⟩ := exists_clocked h.cont_X
  have hca : ContinuousOn (arcF r t) (Icc 0 1) := (OnePoint.continuous_coe.comp (hA.tip0.comp (continuous_real_toNNReal.comp
    (continuous_const.mul continuous_id)))).continuousOn
  obtain ⟨ψ, hψ⟩ := exists_clocked hca
  have hφr : ∀ u ∈ Icc (0 : ℝ) 1, (r.arc t).run (φ u) = F (X.run u) := fun u hu => by rw [← h.lift]; exact hφ.run u hu
  have hψr : ∀ u ∈ Icc (0 : ℝ) 1, (r.arc t).run (ψ u) = pt (r.tip ((t : ℝ) * u).toNNReal) := fun u hu => by rw [arc_def]; exact hψ.run u hu
  have hψs : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun a b ha hab hb => by
    obtain ⟨s, hs, hne⟩ := N64_8Fin.tip_moves hA (p := ((t : ℝ) * a).toNNReal) (q := ((t : ℝ) * b).toNNReal)
      ((Real.toNNReal_lt_toNNReal_iff (by nlinarith)).2 (mul_lt_mul_of_pos_left hab ht'))
    have h1 : (t : ℝ) * a ≤ s := Real.toNNReal_le_iff_le_coe.1 hs.1
    have h2 : (s : ℝ) ≤ t * b := (Real.le_toNNReal_iff_coe_le (by nlinarith)).1 hs.2
    refine ⟨s / t, ⟨(le_div_iff₀ ht').2 (by linarith), (div_le_iff₀ ht').2 (by linarith)⟩, fun e => hne ?_⟩
    have := OnePoint.coe_injective e
    rwa [mul_div_cancel₀ _ ht'.ne', Real.toNNReal_coe] at this
  -- the time in the disc of a time of the lifted path
  have hψ0 : ψ 0 = 0 := hψ.toClk.zero
  have hψ1 : ψ 1 = 1 := hψ.one
  have trans : ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, φ s = ψ u ∧ F (X.run s) = pt (r.tip ((t : ℝ) * u).toNNReal) := fun u hu => by
    obtain ⟨s, hs, e⟩ := hφ.surj (hψ.maps hu)
    exact ⟨s, hs, e, by rw [← hφr s hs, ← hψr u hu, e]⟩
  have uni : ∀ s ∈ Icc (0 : ℝ) 1, F (X.run s) = F z → s = T₀ := fun s hs e => by
    rcases h.once z (by rw [← eT]; exact hin _ hT₀) _ (hin s hs) e.symm with e1 | e1
    · exact honce s hs e1.symm
    · rcases e1 with e1 | e1
      · exact absurd e1 hz0
      · exact absurd e1 hz1
  obtain ⟨u₀, hu₀, eu⟩ := hψ.surj (hφ.maps hT₀)
  have hzr : pt (r.tip ((t : ℝ) * u₀).toNNReal) = F z := by rw [← hψr u₀ hu₀, eu, hφr _ hT₀, eT]
  have huni : ∀ u ∈ Icc (0 : ℝ) 1, pt (r.tip ((t : ℝ) * u).toNNReal) = F z → u = u₀ := fun u hu e => by
    obtain ⟨s, hs, e1, e2⟩ := trans u hu
    have := uni s hs (e2.trans e)
    rw [this, ← eu] at e1
    exact (hψs.injOn hu₀ hu e1).symm
  -- the first and the last point of the lap are away from the contact
  have hU : ∀ᶠ s in 𝓝[Icc 0 1] T₀, X.run s ≠ E (realPt 0) :=
    (N1_2.continuousOn_run X T₀ hT₀).eventually_ne (by rw [eT]; exact hz0)
  obtain ⟨e, he, hUe⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set l := max 0 (T₀ - e / 2)
  set m := min 1 (T₀ + e / 2)
  have hl0 : l < T₀ := max_lt T0 (by linarith)
  have hm0 : T₀ < m := lt_min T1 (by linarith)
  have hlI : l ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hl0.le.trans hT₀.2⟩
  have hmI : m ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans hm0.le, min_le_left _ _⟩
  have hnear : ∀ s ∈ Icc l m, X.run s ≠ E (realPt 0) := fun s hs => hUe ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (T₀ - e / 2)).trans hs.1], by linarith [hs.2.trans (min_le_right 1 (T₀ + e / 2))]⟩, hlI.1.trans hs.1, hs.2.trans hmI.2⟩
  obtain ⟨a, ha, ea⟩ := hψ.surj (hφ.maps hlI)
  obtain ⟨b, hb, eb⟩ := hψ.surj (hφ.maps hmI)
  have hau : a < u₀ := by
    refine lt_of_le_of_ne ((hψs.le_iff_le ha hu₀).1 (by rw [ea, eu]; exact hφ.mono hlI hT₀ hl0.le)) fun e1 => hl0.ne (uni l hlI ?_)
    rw [← hφr l hlI, ← ea, e1, eu, hφr _ hT₀, eT]
  have hub : u₀ < b := by
    refine lt_of_le_of_ne ((hψs.le_iff_le hu₀ hb).1 (by rw [eb, eu]; exact hφ.mono hT₀ hmI hm0.le)) fun e1 => hm0.ne' (uni m hmI ?_)
    rw [← hφr m hmI, ← eb, ← e1, eu, hφr _ hT₀, eT]
  have hsep : ∀ u ∈ Ico a u₀, ∀ v ∈ Ioc u₀ b, pt (r.tip ((t : ℝ) * u).toNNReal) ≠ pt (r.tip ((t : ℝ) * v).toNNReal) := fun u hu v hv e1 => by
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu.1, hu.2.le.trans hu₀.2⟩
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hu₀.1.trans hv.1.le, hv.2.trans hb.2⟩
    have k1 : ∃ s ∈ Icc l T₀, φ s = ψ u := by
      obtain ⟨s, hs, e2, -⟩ := trans u huI
      have hsT : s ≤ T₀ := by
        by_contra! h1
        have := hφ.mono hT₀ hs h1.le
        rw [e2, ← eu] at this
        exact absurd ((hψs.le_iff_le hu₀ huI).1 this) (not_le.2 hu.2)
      rcases le_total l s with h1 | h1
      · exact ⟨s, ⟨h1, hsT⟩, e2⟩
      · refine ⟨l, ⟨le_rfl, hl0.le⟩, le_antisymm ?_ (e2 ▸ hφ.mono hs hlI h1)⟩
        rw [← ea]; exact (hψs.le_iff_le ha huI).2 hu.1
    have k2 : ∃ s ∈ Icc T₀ m, φ s = ψ v := by
      obtain ⟨s, hs, e2, -⟩ := trans v hvI
      have hsT : T₀ ≤ s := by
        by_contra! h1
        have := hφ.mono hs hT₀ h1.le
        rw [e2, ← eu] at this
        exact absurd ((hψs.le_iff_le hvI hu₀).1 this) (not_le.2 hv.1)
      rcases le_total s m with h1 | h1
      · exact ⟨s, ⟨hsT, h1⟩, e2⟩
      · refine ⟨m, ⟨hm0.le, le_rfl⟩, le_antisymm (e2 ▸ hφ.mono hmI hs h1) ?_⟩
        rw [← eb]; exact (hψs.le_iff_le hvI hb).2 hv.2
    obtain ⟨s, hs, e2⟩ := k1
    obtain ⟨s', hs', e3⟩ := k2
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hlI.1.trans hs.1, hs.2.trans hT₀.2⟩
    have hsI' : s' ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans hs'.1, hs'.2.trans hmI.2⟩
    have e4 : F (X.run s) = F (X.run s') := by
      rw [← hφr s hsI, ← hφr s' hsI', e2, e3, hψr u huI, hψr v hvI, e1]
    have n1 := hnear s ⟨hs.1, hs.2.trans hm0.le⟩
    have n2 := hnear s' ⟨hl0.le.trans hs'.1, hs'.2⟩
    have e5 : X.run s = X.run s' := by
      rcases h.once _ (hin s hsI) _ (hin s' hsI') e4 with e5 | e5 | e5
      · exact e5
      · exact absurd e5 n1
      rcases h.once _ (hin s' hsI') _ (hin s hsI) e4.symm with e6 | e6 | e6
      · exact e6.symm
      · exact absurd e6 n2
      · rw [show X.run s = _ from e5, show X.run s' = _ from e6]
    have e6 := honce s hsI (N47_2Fin.cut_split h.enc.1 hcon hT₀ eT hsI hsI' hs.2 hs'.1 e5)
    rw [e6, ← eu] at e2
    exact hu.2.ne' (hψs.injOn hu₀ huI e2)
  -- the times in the disc
  have cv : ∀ u : ℝ≥0, ((t : ℝ) * ((u : ℝ) / t)).toNNReal = u := fun u => by rw [mul_div_cancel₀ _ ht'.ne', Real.toNNReal_coe]
  have hlt : ∀ {x y : ℝ}, 0 ≤ x → x < y → ((t : ℝ) * x).toNNReal < ((t : ℝ) * y).toNNReal := fun h0 h1 =>
    (Real.toNNReal_lt_toNNReal_iff (mul_pos ht' (h0.trans_lt h1))).2 (mul_lt_mul_of_pos_left h1 ht')
  have hdl : ∀ {x : ℝ} {u : ℝ≥0}, ((t : ℝ) * x).toNNReal ≤ u → x ≤ (u : ℝ) / t := fun h1 =>
    (le_div_iff₀ ht').2 (by rw [mul_comm]; exact Real.toNNReal_le_iff_le_coe.1 h1)
  have hdg : ∀ {x : ℝ} {u : ℝ≥0}, 0 ≤ x → u ≤ ((t : ℝ) * x).toNNReal → (u : ℝ) / t ≤ x := fun h0 h1 =>
    (div_le_iff₀ ht').2 (by rw [mul_comm]; exact (Real.le_toNNReal_iff_coe_le (mul_nonneg ht'.le h0)).1 h1)
  have hc0 : u₀ < (u₀ + b) / 2 := by linarith
  have hcb : (u₀ + b) / 2 < b := by linarith
  have ht1 : ((t : ℝ) * 1).toNNReal = t := by rw [mul_one, Real.toNNReal_coe]
  refine ⟨((t : ℝ) * a).toNNReal, ((t : ℝ) * u₀).toNNReal, ((t : ℝ) * ((u₀ + b) / 2)).toNNReal, hlt ha.1 hau, hlt hu₀.1 hc0, ?_, ?_, fun u hu e1 => ?_,
    fun u hu v hv e1 => ?_⟩
  · have := hlt (x := (u₀ + b) / 2) (y := 1) (hu₀.1.trans hc0.le) (hcb.trans_le hb.2)
    rwa [ht1] at this
  · exact OnePoint.coe_injective (hzr.trans hF)
  · have h1 := huni ((u : ℝ) / t) ⟨by positivity, (div_le_one ht').2 (NNReal.coe_le_coe.2 hu)⟩ (by rw [cv, e1, hF])
    rw [← h1, cv]
  · have n1 : (u : ℝ) / t < u₀ := lt_of_le_of_ne (hdg hu₀.1 hu.2.le) fun h1 => hu.2.ne (by rw [← h1, cv])
    have n2 : u₀ < (v : ℝ) / t := lt_of_le_of_ne (hdl hv.1.le) fun h1 => hv.1.ne (by rw [h1, cv])
    exact hsep _ ⟨hdl hu.1, n1⟩ _ ⟨n2, (hdg (hu₀.1.trans hc0.le) hv.2).trans hcb.le⟩ (by rw [cv, cv, e1])

end Old

/-- **`SplitStep` holds.** -/
theorem splitStep : SplitStep := fun p hp => (sound' p hp).mono fun _ hs _ _ _ _ _ ho _ hy hl => ho.spl hs.gen hs.pos hy hl

end IGBlueprint.Lib.N72_3Fin
