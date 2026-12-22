import IGBlueprint.Lib.N16_1FinTop
import IGBlueprint.Lib.N17_1FinRet
import IGBlueprint.Lib.N17_1FinFrame

/-!
# Node 17.1: the past on the real line

`crit_edge`: the critical path up to its visit of `-1`, read through `z ↦ -1/z - 1`: on `(-∞,-1)` its real
points are closed under going to the left, it misses `[-1,0)` and contains the positive ray.
`past_edge`: the same for the counterflow of a frame of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N16_1Fin IGBlueprint.Lib.N15_4Fin

local notation "I" => unitInterval

variable {K : ℝ}

/-- The real points of the past. -/
structure Edge (c : Curve) : Prop where
  down : ∀ x w, x ≤ w → w < -1 → realPt w ∈ c.trace → realPt x ∈ c.trace
  gap : ∀ x, -1 ≤ x → x < 0 → realPt x ∉ c.trace
  floor : ∀ x, 0 ≤ x → realPt x ∈ c.trace

/-- What is used about the critical path. -/
structure CritFacts (c : Curve) : Prop where
  half : halfChord c
  nice : ∃ a : Stage, Nice a ∧ a.path = c
  stop : ∀ t ∈ I, c.run t = pole → t = 1
  real : ∀ x, realPt x ∈ c.trace

theorem crit_facts (hK : narrow K) : ∀ᵐ c ∂adjLaw K (crit K) (crit K), CritFacts c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hd := crit_gt hK
  filter_upwards [ae_nice hK0 (N3_2.ordered_adj (crit K) (crit K)), ae_halfChord hK0 hd hd, ae_end hK0 hd hd,
    (n15_2 K _ _ hK hd hd .left).1 le_rfl, (n15_2 K _ _ hK hd hd .right).1 le_rfl] with c h1 h2 h3 h4 h5
  refine ⟨h2, h1 h2.2.1, h3, fun x => ?_⟩
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact h4 ⟨x, left_ray.2 h, rfl⟩
  · rw [N7_3Fin.realPt_zero, ← h2.1]; exact N9_8.run_mem_trace c 0
  · exact h5 ⟨x, by show 0 < (1 : ℝ) * x; linarith, rfl⟩

namespace CritFacts

variable {c : Curve}

/-- The first visit of `-1`. -/
theorem at_mark (h : CritFacts c) : c.run (c.firstTime {realPt (-1)}) = realPt (-1) := by
  obtain ⟨t, ht, he⟩ := h.real (-1)
  have h1 := rep_ft (K := {realPt (-1)}) (c := c) isClosed_singleton
    ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact he⟩
  rw [← N17_2Chart.run_coe] at h1
  exact h1

theorem run_order (h : CritFacts c) {x y : ℝ} (hxy : (x < y ∧ y < 0) ∨ (0 < y ∧ y < x))
    {s : ℝ} (hs : s ∈ I) (hsx : c.run s = realPt x) : ∃ t ∈ I, t ≤ s ∧ c.run t = realPt y := by
  obtain ⟨a, ha, rfl⟩ := h.nice
  exact ha.order hxy hs hsx (h.real y)

theorem edge (h : CritFacts c) : Edge ((c.through {realPt (-1)}).map (turn 1)) := by
  set τ := c.firstTime {realPt (-1)} with hτ
  have hτI : τ ∈ I := ft_mem _ _
  have hle : ∀ {t : ℝ}, t ∈ I → c.run t = realPt (-1) → τ ≤ t := fun ht he => firstTime_le ht he
  have htr : ((c.through {realPt (-1)}).map (turn 1)).trace = turn 1 '' (c.run '' Icc 0 τ) := by
    rw [N6_3Fin.map_trace_of (mob_turn 1).cont, trace_through]
  have hval : ∀ {y : ℝ}, y ≠ 0 → turn 1 (realPt y) = realPt (-y⁻¹ - 1) := fun hy => by
    rw [turn_real 1 hy, inv_one]
  -- a point `x` comes from the point `-(x+1)⁻¹`
  have hback : ∀ {x t : ℝ}, x ≠ -1 → turn 1 (c.run t) = realPt x → c.run t = realPt (-(x+1)⁻¹) := by
    intro x t hx he
    refine (mob_turn 1).bij.1 (he.trans ?_)
    have h1 : x + 1 ≠ 0 := fun h => hx (by linarith)
    rw [hval (neg_ne_zero.2 (inv_ne_zero h1)), inv_neg, inv_inv]
    congr 1; ring
  have hfwd : ∀ {x t : ℝ}, t ∈ Icc 0 τ → x ≠ -1 → c.run t = realPt (-(x+1)⁻¹) →
      realPt x ∈ ((c.through {realPt (-1)}).map (turn 1)).trace := by
    intro x t ht hx he
    have h1 : x + 1 ≠ 0 := fun h => hx (by linarith)
    rw [htr]
    refine ⟨_, ⟨t, ht, he⟩, ?_⟩
    rw [hval (neg_ne_zero.2 (inv_ne_zero h1)), inv_neg, inv_inv]
    congr 1; ring
  refine ⟨fun x w hxw hw hm => ?_, fun x hx1 hx0 hm => ?_, fun x hx => ?_⟩
  · rcases hxw.eq_or_lt with rfl | hxw
    · exact hm
    rw [htr] at hm
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hm
    have h1 := hback hw.ne he
    have a1 : 0 < -(w + 1) := by linarith
    have a2 : -(w + 1) < -(x + 1) := by linarith
    have a3 := (inv_lt_inv₀ (a1.trans a2) a1).2 a2
    rw [inv_neg, inv_neg] at a3
    have a4 : 0 < -(x+1)⁻¹ := by rw [← inv_neg]; exact inv_pos.2 (a1.trans a2)
    obtain ⟨s, hs, hst, hse⟩ := h.run_order (Or.inr ⟨a4, a3⟩) ⟨ht.1, ht.2.trans hτI.2⟩ h1
    exact hfwd ⟨hs.1, hst.trans ht.2⟩ (by linarith) hse
  · rw [htr] at hm
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hm
    have htI : t ∈ I := ⟨ht.1, ht.2.trans hτI.2⟩
    rcases hx1.eq_or_lt with rfl | hx1
    · have h1 : c.run t = pole := (mob_turn 1).bij.1 (he.trans (by rw [turn_pole, inv_one]))
      have h2 := h.stop t htI h1
      have h3 : τ = 1 := le_antisymm hτI.2 (h2 ▸ ht.2)
      have h4 := h.at_mark
      rw [← hτ, h3, ← h2, h1] at h4
      exact OnePoint.infty_ne_coe _ h4
    · have h1 := hback hx1.ne' he
      have a1 : 0 < x + 1 := by linarith
      have a3 : 1 < (x+1)⁻¹ := (one_lt_inv₀ a1).2 (by linarith)
      obtain ⟨s, hs, hst, hse⟩ := h.run_order (y := -1) (Or.inl ⟨by linarith, by norm_num⟩) htI h1
      have h2 : t = τ := le_antisymm ht.2 ((hle hs hse).trans hst)
      rw [h2, hτ, h.at_mark] at h1
      have := N9_8.realPt_injective h1
      linarith
  · rcases hx.eq_or_lt with rfl | hx
    · exact hfwd ⟨hτI.1, le_rfl⟩ (by norm_num) (by rw [hτ, h.at_mark]; norm_num)
    · have a1 : 0 < x + 1 := by linarith
      have a3 : (x+1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have a4 := inv_pos.2 a1
      obtain ⟨s, hs, hst, hse⟩ := h.run_order (y := -(x+1)⁻¹) (Or.inl ⟨by linarith, by linarith⟩) hτI h.at_mark
      exact hfwd ⟨hs.1, hst⟩ (by linarith) hse

end CritFacts

/-- **The past of a frame on the real line.** -/
theorem past_edge {b : Steps} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}
    (hK : narrow K) (F : Frame K b (pastWord K) P h X E) : ∀ᵐ ω ∂P, Edge ((X ω).path.map exchange) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hm : Measurable fun c : Curve => (c.through {realPt (-1)}).map (mob 1) :=
    (N61_1.measurable_cmap (continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  have := N3_2.prob_adj hK0 (crit K) (crit K)
  have h1 : ∀ᵐ c ∂chordal K (pastWord K), Edge (c.map exchange) := by
    rw [← past_law hK]
    refine AeFactor.ae_map_of_ae hm ?_
    filter_upwards [crit_facts hK] with c hc
    have h2 := hc.edge
    have e : (((c.through {realPt (-1)}).map (mob 1)).map exchange).trace =
        ((c.through {realPt (-1)}).map (turn 1)).trace := by
      rw [N6_3Fin.map_trace_of mob_exchange.cont, N6_3Fin.map_trace_of (continuous_mob _),
        N6_3Fin.map_trace_of (mob_turn 1).cont, image_image]
      unfold turn
      rw [inv_one]
    exact ⟨fun x w => by rw [e]; exact h2.down x w, fun x => by rw [e]; exact h2.gap x,
      fun x => by rw [e]; exact h2.floor x⟩
  rw [← F.law] at h1
  exact ae_of_ae_map F.meas h1

end IGBlueprint.Lib.N17_1Fin
