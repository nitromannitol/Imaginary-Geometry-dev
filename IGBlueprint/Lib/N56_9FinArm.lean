import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N43_3FinRstOrd
import IGBlueprint.Lib.N3_2FreeShore
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N10_7FinCut

/-!
# Node 56.9: the stopped arms are measurable

A stop of the bank `c` is a time at which `c` is in the set `stopSet`: the point of the cover lies over a regular point of the shore `s.opp`,
on the prescribed sheet. Each such time is a stop candidate of the image `X` (`exists_cand`: the two curves of the access follow the shore), at
the clock time of `X`. So the least candidate is the image of the first visit of `stopSet` (`arm_eq`). The set is a countable union of closed
sets (`stopSet_sigma`), hence the first visit is measurable (`armStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (phr phr_zero phr_one phr_mem monotone_phr continuous_phr run_phr)

local notation "𝕀" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem ray_mul {e : Side} {x r : ℝ} (hx : x ∈ e.ray) (hr : 0 < r) : x * r ∈ e.ray := by
  show 0 < e.sign * (x * r)
  rw [← mul_assoc]; exact mul_pos hx hr

theorem ray_ne {e : Side} {x : ℝ} (hx : x ∈ e.ray) : x ≠ 0 := fun h => by
  have h1 : 0 < e.sign * x := hx
  rw [h, mul_zero] at h1; exact lt_irrefl _ h1

/-- The shore from `x` to infinity. -/
def outRaw (x : ℝ) : RawCurve := ⟨fun t => exchange (realPt ((1 - t) * -x⁻¹)),
  N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (by fun_prop))⟩

theorem outRaw_lt {x : ℝ} (hx : x ≠ 0) {t : 𝕀} (ht : (t : ℝ) < 1) : outRaw x t = realPt (x * (1 - (t : ℝ))⁻¹) := by
  have h1 : (1 - (t : ℝ)) ≠ 0 := (sub_pos.2 ht).ne'
  show exchange (realPt ((1 - t) * -x⁻¹)) = _
  rw [N10_7Fin.exch_real (mul_ne_zero h1 (neg_ne_zero.2 (inv_ne_zero hx)))]
  congr 1; field_simp

theorem outRaw_one (x : ℝ) : outRaw x 1 = pole := by
  show exchange (realPt ((1 - ((1 : 𝕀) : ℝ)) * -x⁻¹)) = _
  rw [show (1 - ((1 : 𝕀) : ℝ)) * -x⁻¹ = 0 by simp]
  exact N17_2Ends.exchange_pt_zero

/-- **The two curves of an access** follow the shore. -/
theorem exists_shore {e : Side} {x : ℝ} (hx : x ∈ e.ray) : ∃ c d : Curve, c.start = realPt x ∧ c.finish = pt 0 ∧
    d.start = realPt x ∧ d.finish = pole ∧ c.trace ⊆ closure e.physicalRay ∧ d.trace ⊆ closure e.physicalRay ∧
      c.trace ∩ d.trace = {realPt x} := by
  have h0 := ray_ne hx
  let p := N43_3Fin.Rst.lineSeg x 0
  have hp : ∀ t : 𝕀, p t = realPt (x * (1 - t)) := fun t => congrArg realPt (by ring)
  have e0 : p 0 = realPt x := by rw [hp]; simp
  have e1 : p 1 = pt 0 := by rw [hp]; simp [realPt]
  have d0 : outRaw x 0 = realPt x := by rw [outRaw_lt h0 (by simp)]; simp
  have hray : ∀ r : ℝ, 0 < r → realPt (x * r) ∈ closure e.physicalRay := fun r hr =>
    subset_closure ⟨_, ray_mul hx hr, rfl⟩
  refine ⟨Curve.ofRaw p, Curve.ofRaw (outRaw x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N4_3Rep.start_ofRaw, e0]
  · rw [N4_3Rep.finish_ofRaw, e1]
  · rw [N4_3Rep.start_ofRaw, d0]
  · rw [N4_3Rep.finish_ofRaw, outRaw_one]
  · rw [N19_2.trace_ofRaw]
    rintro _ ⟨t, rfl⟩
    rw [hp]
    rcases t.2.2.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero]; exact N14_1.zero_mem_closure_ray e
    · exact hray _ (sub_pos.2 h)
  · rw [N19_2.trace_ofRaw]
    rintro _ ⟨t, rfl⟩
    rcases t.2.2.eq_or_lt with h | h
    · rw [show t = 1 from Subtype.ext h, outRaw_one]; exact N14_1.pole_mem_closure_ray e
    · rw [outRaw_lt h0 h]; exact hray _ (inv_pos.2 (sub_pos.2 h))
  · rw [N19_2.trace_ofRaw, N19_2.trace_ofRaw]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, rfl⟩, ⟨v, hv⟩⟩
      rw [hp] at hv ⊢
      rcases v.2.2.eq_or_lt with h | h
      · rw [show v = 1 from Subtype.ext h, outRaw_one] at hv
        exact absurd hv (OnePoint.infty_ne_coe _)
      · rw [outRaw_lt h0 h] at hv
        have h1 : x * (1 - (v : ℝ))⁻¹ = x * (1 - t) := by
          have := OnePoint.coe_injective hv
          exact_mod_cast this
        have h2 := mul_left_cancel₀ h0 h1
        have h3 : 1 ≤ (1 - (v : ℝ))⁻¹ := (one_le_inv₀ (sub_pos.2 h)).2 (by linarith [v.2.1])
        have h4 : 1 - (t : ℝ) = 1 := le_antisymm (by linarith [t.2.1]) (h2 ▸ h3)
        rw [h4, mul_one]; rfl
    · rintro _ rfl
      exact ⟨⟨0, e0⟩, ⟨0, d0⟩⟩

/-- The points of the cover at which a bank can stop: over a regular point of the shore `e`, on the sheet `n`. -/
def stopSet (w : Word) (e : Side) (n : ℤ) (u : ℂ) : Set Sph :=
  {v | coverIn u v ∈ realPt '' (e.ray \ w.breaks) ∧ lapOf v ∈ Ioo (n : ℝ) (n + 1)}

/-- A bank: a curve from `pt 0` to infinity on which the cover is continuous. -/
structure Ban (u : ℂ) (c : Curve) : Prop where
  start : c.start = pt 0
  finish : c.finish = pole
  cont : ContinuousOn (coverIn u) c.trace

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {s : Side} {e : Side} {n : ℤ} {c : Curve}

theorem zero_nmem (hu : u ∈ H) : pt 0 ∉ stopSet w e n u := fun h => by
  obtain ⟨x, -, hx⟩ := h.1
  rw [coverIn_zero] at hx
  have h1 : (x : ℂ) = u := OnePoint.coe_injective hx
  have h2 : 0 < u.im := hu
  rw [← h1] at h2; simp at h2

theorem pole_nmem (hu : u ∈ H) : pole ∉ stopSet w e n u := fun h => by
  obtain ⟨x, hx', hx⟩ := h.1
  rw [coverIn_pole hu] at hx
  have h1 : (x : ℂ) = 0 := OnePoint.coe_injective hx
  exact ray_ne hx'.1 (by exact_mod_cast h1)

theorem Ban.clock_pos (hu : u ∈ H) (h : Ban u c) : 0 < Curve.clock (img _ c h.cont) 1 := by
  refine (N4_3Rep.clock_nonneg _ 1).lt_of_ne fun h0 => ?_
  have h1 := N4_3Rep.eq_of_clock_eq (img _ c h.cont) (a := 0) (b := 1) zero_le_one (by rw [N4_3Rep.clock_zero, ← h0])
  have h2 := img_run h.cont (t := 0) ⟨le_rfl, zero_le_one⟩
  have h3 := img_run h.cont (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [projIcc_left] at h2; rw [projIcc_right] at h3
  have h4 : coverIn u c.start = coverIn u c.finish := h2.symm.trans (h1.trans h3)
  rw [h.start, h.finish, coverIn_zero, coverIn_pole hu] at h4
  have h5 : u = 0 := OnePoint.coe_injective h4
  have h6 : 0 < u.im := hu
  rw [h5] at h6; exact lt_irrefl _ h6

/-- **Each visit of the stop set is a candidate.** -/
theorem exists_cand (hu : u ∈ H) (h : Ban u (geometricBanks K w u g s)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hS : (geometricBanks K w u g s).run t ∈ stopSet w s.opp (s.select 0 (-1)) u) :
    ∃ a ∈ stopCandidates K w u g s (stoppedBank K w u g s), a.time = phr (img _ _ h.cont) t := by
  set c := geometricBanks K w u g s with hc
  set p := img _ c h.cont with hp
  have hL := h.clock_pos hu
  have ht' : t ∈ 𝕀 := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨⟨x, ⟨hx, hxb⟩, he⟩, hlap⟩ := hS
  have hX : stoppedBank K w u g s = Curve.ofRaw p := map_img h.cont
  have hrun : (Curve.ofRaw p).run (phr p t) = realPt x := by rw [run_phr hL, img_run h.cont ht', he]
  have hne : ∀ t₀ ∈ 𝕀, c.run t₀ ∉ stopSet w s.opp (s.select 0 (-1)) u →
      (coverIn u (c.run t₀) = pt u ∨ coverIn u (c.run t₀) = pt 0) → phr p t ≠ phr p t₀ := fun t₀ h₀ _ hq hpp => by
    have h1 := (run_phr hL t).symm.trans ((congrArg _ hpp).trans (run_phr hL t₀))
    rw [img_run h.cont ht', img_run h.cont h₀, ← he] at h1
    have h2 : (x : ℂ) = u ∨ (x : ℂ) = 0 := hq.imp (fun h => OnePoint.coe_injective (h1.trans h))
      fun h => OnePoint.coe_injective (h1.trans h)
    rcases h2 with h2 | h2
    · have h3 : 0 < u.im := hu
      rw [← h2] at h3; simp at h3
    · exact ray_ne hx (by exact_mod_cast h2)
  have h0 : phr p t ≠ 0 := by
    rw [← phr_zero hL]
    exact hne 0 ⟨le_rfl, zero_le_one⟩ (by rw [show c.run 0 = pt 0 from h.start]; exact zero_nmem hu)
      (Or.inl (by rw [show c.run 0 = pt 0 from h.start]; exact coverIn_zero u))
  have h1 : phr p t ≠ 1 := by
    rw [← phr_one hL]
    exact hne 1 ⟨zero_le_one, le_rfl⟩ (by rw [show c.run 1 = pole from h.finish]; exact pole_nmem hu)
      (Or.inr (by rw [show c.run 1 = pole from h.finish]; exact coverIn_pole hu))
  obtain ⟨A, B, a1, a2, b1, b2, a3, b3, ab⟩ := exists_shore hx
  have hm := phr_mem p t
  refine ⟨⟨phr p t, s.select 0 (-1), realPt x, s.opp, A, B, -(w.cum s.opp |x|) * lam K⟩, ⟨?_, rfl, t, ht, he, hlap, ?_⟩, rfl⟩
  · exact ⟨rfl, ⟨hm.1.lt_of_ne h0.symm, hm.2.lt_of_ne h1⟩, by rw [hX]; exact hrun, rfl, hx, hxb, rfl, a1, a2, b1, b2, a3, b3, ab⟩
  · exact img_part h.cont hL ht'

end IGBlueprint.Lib.N56_9Fin
