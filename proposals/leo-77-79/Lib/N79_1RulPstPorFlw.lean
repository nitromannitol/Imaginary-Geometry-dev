import QuantumZipper.Proofs.Loewner.CaraR1
import QuantumZipper.Proofs.Loewner.CaraRZ
import QuantumZipper.Proofs.Loewner.ReverseFlow
import QuantumZipper.Proofs.Loewner.RealLine

/-!
# `PathOrder` (part of `ValueStep`, node 79.1): the reverse flow on the real line

`hit_zero`: at its hitting time a real point tends to the driver. `hit_revMap`: the complex reverse flow at the hitting time of a real point tends to the
driver at this point. `hit_lt_left`, `hit_lt_right`: the farther a point is from the driver, on one side of it, the later it is hit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex QuantumZipper QuantumZipper.RealLine
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1RulPstVal.Por

variable {V : ℝ → ℝ} {x x' θ : ℝ}

theorem hit_pos (hV : Continuous V) (hx : x ≠ V 0) (hθ : realHitTime V x = ENNReal.ofReal θ) : 0 < θ := by
  have := realHitTime_pos hV hx
  rw [hθ] at this
  exact ENNReal.ofReal_pos.1 this

theorem sol_before (hθ : realHitTime V x = ENNReal.ofReal θ) {q : ℝ} (hq : 0 ≤ q) (hqθ : q < θ) : ∃ u, IsRealRevSol V x q u :=
  exists_isRealRevSol_of_lt_realHitTime (by rw [hθ]; exact (ENNReal.ofReal_lt_ofReal_iff (hq.trans_lt hqθ)).2 hqθ)

/-- **At the hitting time** the real solution tends to `0`. -/
theorem hit_zero (hV : Continuous V) (hx : x ≠ V 0) (hθ : realHitTime V x = ENNReal.ofReal θ) :
    Tendsto (fun s => realRevMap V s x) (𝓝[<] θ) (𝓝 0) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hθ' : realHitTime (-V) (-x) = ENNReal.ofReal θ := by rw [CaraR.realHitTime_neg]; exact hθ
    have h1 := (CaraR.tendsto_realRevMap_hitTime hV.neg (x := -x) (by simp only [Pi.neg_apply]; linarith) hθ').neg
    rw [neg_zero] at h1
    refine h1.congr' (eventually_of_mem (Ioo_mem_nhdsLT (hit_pos hV hx hθ)) fun s hs => ?_)
    rw [CaraR.realRevMap_neg hV hs.1.le (by rw [neg_neg]; exact sol_before hθ hs.1.le hs.2), neg_neg, neg_neg]
  · exact CaraR.tendsto_realRevMap_hitTime hV h hθ

/-- **The complex flow at the hitting time.** -/
theorem hit_revMap (hV : Continuous V) (hx : x ≠ V 0) (hθ : realHitTime V x = ENNReal.ofReal θ) :
    Tendsto (fun y : ℝ => revMap V θ (x + y * I)) (𝓝[>] 0) (𝓝 0) := by
  have hθ0 := hit_pos hV hx hθ
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set κ := δ / 12 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨ρ, hρ, hosc⟩ := Metric.continuousAt_iff.1 (hV.continuousAt (x := θ)) (κ / 2) (by positivity)
  have h1 := (hit_zero hV hx hθ).eventually (Metric.ball_mem_nhds 0 hκ0)
  have h2 : Ioo (max 0 (θ - min ρ (κ ^ 2))) θ ∈ 𝓝[<] θ :=
    Ioo_mem_nhdsLT (max_lt hθ0 (by have := lt_min hρ (pow_pos hκ0 2); linarith))
  obtain ⟨q, hq1, hq2⟩ := (h1.and h2).exists
  have hq0 : 0 < q := (le_max_left _ _).trans_lt hq2.1
  have hqs : θ - min ρ (κ ^ 2) < q := (le_max_right _ _).trans_lt hq2.1
  have hqρ : θ - q < ρ := by linarith [min_le_left ρ (κ ^ 2)]
  have hqκ : θ - q < κ ^ 2 := by linarith [min_le_right ρ (κ ^ 2)]
  obtain ⟨u, hu⟩ := sol_before hθ hq0.le hq2.2
  have hu1 : |u q| < κ := by
    have : dist (realRevMap V q x) 0 < κ := hq1
    rwa [realRevMap_eq hV hu hq0.le le_rfl, Real.dist_eq, sub_zero] at this
  have h3 := (Metric.tendsto_nhds.1 (tendsto_revMap_of_isRealRevSol hV hu ⟨hq0.le, le_rfl⟩)) κ hκ0
  filter_upwards [h3, self_mem_nhdsWithin] with y hy hy0
  have hz : 0 < ((x : ℂ) + y * I).im := by simpa using hy0
  have hW' : Continuous fun r => V (q + r) - V q := (hV.comp (continuous_const.add continuous_id)).sub continuous_const
  have e : revMap V θ (x + y * I) = revMap (fun r => V (q + r) - V q) (θ - q) (revMap V q (x + y * I)) := by
    rw [← ReverseFlow.revMap_add V hV _ hz hq0.le (by linarith [hq2.2]), add_sub_cancel]
  have hzq : revMap V q (x + y * I) ∈ QuantumZipper.H := lt_of_lt_of_le hz (im_le_im_revMap V hV _ hz hq0.le)
  have hM : ∀ r ∈ Icc (0:ℝ) (θ - q), |V (q + r) - V q| ≤ κ := fun r hr => by
    have h4 := hosc (x := q + r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have h5 := hosc (x := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq2.2])
    rw [Real.dist_eq] at h4 h5
    have h6 := abs_lt.1 h4
    have h7 := abs_lt.1 h5
    rw [abs_le]; constructor <;> linarith
  have h8 := CaraR.norm_revMap_sub_self_le hW' (sub_pos.2 hq2.2) hM hzq
  have h9 : Real.sqrt (θ - q) ≤ κ := Real.sqrt_le_iff.2 ⟨hκ0.le, hqκ.le⟩
  have h10 : ‖revMap V q (x + y * I)‖ < 2 * κ := by
    rw [dist_eq_norm] at hy
    have h11 : ‖((u q : ℝ) : ℂ)‖ < κ := by rw [Complex.norm_real]; exact hu1
    have := norm_add_le (revMap V q (x + y * I) - (u q : ℂ)) (u q : ℂ)
    rw [sub_add_cancel] at this
    linarith
  rw [dist_zero_right, e]
  have h12 := norm_add_le (revMap (fun r => V (q + r) - V q) (θ - q) (revMap V q (x + y * I)) - revMap V q (x + y * I)) (revMap V q (x + y * I))
  rw [sub_add_cancel] at h12
  linarith

/-- The gap of two solutions on the left of the driver does not fall. -/
theorem gap_left (hV : Continuous V) {q : ℝ} (hq : 0 ≤ q) (hxx : x' < x) (hx : x < V 0) {u u' : ℝ → ℝ} (h : IsRealRevSol V x q u)
    (h' : IsRealRevSol V x' q u') : x - x' ≤ u q - u' q := by
  have hn := CaraR.neg_of_isRealRevSol h hq hx
  have hn' := CaraR.neg_of_isRealRevSol h' hq (hxx.trans hx)
  have hi : ∀ {w : ℝ → ℝ} {z : ℝ}, IsRealRevSol V z q w → IntervalIntegrable (fun s => 2 / w s) volume 0 q := fun {w z} hw => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hq]
    exact continuousOn_const.div hw.1 fun s hs => (hw.2 s hs).1
  have h1 : (∫ s in (0:ℝ)..q, 2 / u s) ≤ ∫ s in (0:ℝ)..q, 2 / u' s := by
    refine intervalIntegral.integral_mono_on hq (hi h) (hi h') fun s hs => ?_
    have h2 := isRealRevSol_lt hV hs.1 (isRealRevSol_restrict h' hs.2) (isRealRevSol_restrict h hs.2) hxx
    have h3 := hn s hs
    have h4 := hn' s hs
    have e : 2 / u s - 2 / u' s = 2 * (u' s - u s) / (u s * u' s) := by
      rw [div_sub_div _ _ h3.ne h4.ne]; ring
    have h5 : 2 * (u' s - u s) / (u s * u' s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos_of_neg_of_neg h3 h4).le
    linarith
  rw [(h.2 q ⟨hq, le_rfl⟩).2, (h'.2 q ⟨hq, le_rfl⟩).2]
  linarith

/-- **On the left of the driver** the farther point is hit later. -/
theorem hit_lt_left (hV : Continuous V) (hxx : x' < x) (hx : x < V 0) (hf : realHitTime V x ≠ ⊤) : realHitTime V x < realHitTime V x' := by
  by_contra hcon
  push Not at hcon
  have hf' : realHitTime V x' ≠ ⊤ := ne_top_of_le_ne_top hf hcon
  have hθ : realHitTime V x' = ENNReal.ofReal (realHitTime V x').toReal := (ENNReal.ofReal_toReal hf').symm
  have hη : realHitTime V x = ENNReal.ofReal (realHitTime V x).toReal := (ENNReal.ofReal_toReal hf).symm
  set θ := (realHitTime V x').toReal with hθd
  have hle : θ ≤ (realHitTime V x).toReal := ENNReal.toReal_mono hf hcon
  have hx' := hxx.trans hx
  have h0 := hit_pos hV hx'.ne hθ
  have h1 := (hit_zero hV hx'.ne hθ).eventually (Metric.ball_mem_nhds 0 (sub_pos.2 hxx))
  obtain ⟨q, hq, hqI⟩ := (h1.and (Ioo_mem_nhdsLT h0)).exists
  obtain ⟨u', hu'⟩ := sol_before hθ hqI.1.le hqI.2
  obtain ⟨u, hu⟩ := sol_before hη hqI.1.le (hqI.2.trans_le hle)
  have h2 := gap_left hV hqI.1.le hxx hx hu hu'
  have h3 := CaraR.neg_of_isRealRevSol hu hqI.1.le hx q ⟨hqI.1.le, le_rfl⟩
  have h4 : dist (realRevMap V q x') 0 < x - x' := hq
  rw [realRevMap_eq hV hu' hqI.1.le le_rfl, Real.dist_eq, sub_zero] at h4
  linarith [(abs_lt.1 h4).1]

/-- **On the right of the driver** the farther point is hit later. -/
theorem hit_lt_right (hV : Continuous V) (hxx : x < x') (hx : V 0 < x) (hf : realHitTime V x ≠ ⊤) : realHitTime V x < realHitTime V x' := by
  have h := hit_lt_left hV.neg (x := -x) (x' := -x') (neg_lt_neg hxx) (by simp only [Pi.neg_apply]; linarith)
    (by rw [CaraR.realHitTime_neg]; exact hf)
  rwa [CaraR.realHitTime_neg, CaraR.realHitTime_neg] at h

end IGBlueprint.Lib.N79_1RulPstVal.Por
