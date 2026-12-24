import IGBlueprint.Lib.N56_8FinDefs
import IGBlueprint.Lib.N56_8FinCrC
import IGBlueprint.Lib.N56_8FinBox

/-!
# Node 56.8: the dimension near a contact of two passages

`loc_of_gbox`: small gate pairs whose contacts have the right dimension (`gateTest`) give the local dimension at a contact with a
nonzero height. `ans_of_rule`: the contact rule and such gate pairs give `Ans` when the angle difference is not a multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N52_1Fin (Rail)
open IGBlueprint.Lib.N40_3Fin (rail_arc)
open IGBlueprint.Lib.N29_11Fin (raises_of_out)

/-- The gate pairs in legal order with the right dimension. -/
def gateTest (k : ℝ) (g : GatePair) : Set HField :=
  {h | ∀ e : Side, 0 < e.sign * (g.y - g.x) → g.height k ≠ 0 → -Real.pi * chi k < e.sign * g.height k → |g.height k| < 2 * lp k →
    GateDim k g h}

theorem typical_gateTest {k : ℝ} (hk : flowing k) : Typical k (gateTest k) := fun g hg => by
  have h1 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, 0 < e.sign * (g.y - g.x) → g.height k ≠ 0 → -Real.pi * chi k < e.sign * g.height k →
      |g.height k| < 2 * lp k → GateDim k g h := fun e => by
    by_cases hc : 0 < e.sign * (g.y - g.x) ∧ g.height k ≠ 0 ∧ -Real.pi * chi k < e.sign * g.height k ∧ |g.height k| < 2 * lp k
    · filter_upwards [ae_gateDim hk hg hc.1 hc.2.1 hc.2.2.1 hc.2.2.2] with h hh _ _ _ _ using hh
    · exact ae_of_all _ fun h h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc
  filter_upwards [h1 .left, h1 .right] with h h2 h3 e
  cases e
  exacts [h2, h3]

theorem lp_two : 2 * lp 2 = lam 2 := by
  have h1 := N52_1Fin.lp_range flowing_two
  have h2 := pi_chi_two
  linarith

section
variable {a b : Passage} {s t : ℝ} {C : GateChart} {O : Window} {v v' : Passage} {τ σ : ℝ → ℝ} {s₀ s₁ t₀ t₁ : ℝ} {d : ℝ}

/-- The common points in the box are contacts of the gate pair, seen through the chart. -/
theorem box_le (hC : C.good O) (ra : Rail C a v τ s₀ s₁) (rb : Rail C b v' σ t₀ t₁)
    (hup : dimH {z | ∃ q ∈ v.gateContacts v', v.pos q.1 = z} ≤ ENNReal.ofReal d) :
    dimH (a.pos '' Ioo s₀ s₁ ∩ b.pos '' Ioo t₀ t₁) ≤ ENNReal.ofReal d := by
  obtain ⟨-, -, hdiff, hinj, -⟩ := hC
  have hsub : a.pos '' Ioo s₀ s₁ ∩ b.pos '' Ioo t₀ t₁ ⊆ C.map '' ({z | ∃ q ∈ v.gateContacts v', v.pos q.1 = z} ∩ points C.cap) := by
    rintro _ ⟨⟨r, hr, rfl⟩, q, hq, hrq⟩
    have p1 := ra.pos r (Ioo_subset_Ioc_self hr)
    have p2 := rb.pos q (Ioo_subset_Ioc_self hq)
    have c1 := ra.cap r (Ioo_subset_Ioc_self hr)
    have c2 := rb.cap q (Ioo_subset_Ioc_self hq)
    exact ⟨_, ⟨⟨(τ r, σ q), ⟨rail_arc ra hr, rail_arc rb hq, hinj c1 c2 (by rw [p1, p2, hrq])⟩, rfl⟩, c1⟩, p1⟩
  exact (dimH_mono hsub).trans ((ExtMillerWu.dimH_image_open C.cap.isOpen hdiff inter_subset_right).trans
    ((dimH_mono inter_subset_left).trans hup))

theorem rail_onto (r : Rail C a v τ s₀ s₁) {u : ℝ} (h0 : 0 < u) (h1 : u < τ s₁) : ∃ x ∈ Ioo s₀ s₁, τ x = u :=
  intermediate_value_Ioo r.lt.le r.cont ⟨by rw [r.zero]; exact h0, h1⟩

/-- Near a contact there are as many common points as contacts of the gate pair. -/
theorem box_ge (hC : C.good O) (ra : Rail C a v τ s₀ s₁) (rb : Rail C b v' σ t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (hst : a.pos s = b.pos t)
    (hlow : ∀ p ∈ v.gateContacts v', ∀ u > p.1, ∀ w > p.2,
      ENNReal.ofReal d ≤ dimH {z | ∃ q ∈ v.gateContacts v', q.1 < u ∧ q.2 < w ∧ v.pos q.1 = z}) :
    ENNReal.ofReal d ≤ dimH (a.pos '' Ioo s₀ s₁ ∩ b.pos '' Ioo t₀ t₁) := by
  obtain ⟨-, -, hdiff, hinj, -⟩ := hC
  have key : ∀ q ∈ v.gateContacts v', q.1 < τ s₁ → q.2 < σ t₁ → ∃ r ∈ Ioo s₀ s₁, ∃ r' ∈ Ioo t₀ t₁, τ r = q.1 ∧ σ r' = q.2 :=
    fun q hq h1 h2 => by
      obtain ⟨r, hr, e⟩ := rail_onto ra hq.1.1 h1
      obtain ⟨r', hr', e'⟩ := rail_onto rb hq.2.1.1 h2
      exact ⟨r, hr, r', hr', e, e'⟩
  have hp : (τ s, σ t) ∈ v.gateContacts v' := by
    refine ⟨rail_arc ra hs, rail_arc rb ht, hinj (ra.cap s (Ioo_subset_Ioc_self hs)) (rb.cap t (Ioo_subset_Ioc_self ht)) ?_⟩
    rw [ra.pos s (Ioo_subset_Ioc_self hs), rb.pos t (Ioo_subset_Ioc_self ht), hst]
  have m1 : τ s < τ s₁ := ra.mono (Ioo_subset_Icc_self hs) (right_mem_Icc.2 ra.lt.le) hs.2
  have m2 : σ t < σ t₁ := rb.mono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 rb.lt.le) ht.2
  refine (hlow _ hp _ m1 _ m2).trans ((N52_1Fin.le_dimH_image C.cap.isOpen hdiff hinj ?_).trans (dimH_mono ?_))
  · rintro _ ⟨q, hq, h1, h2, rfl⟩
    obtain ⟨r, hr, -, -, e, -⟩ := key q hq h1 h2
    rw [← e]; exact ra.cap r (Ioo_subset_Ioc_self hr)
  · rintro _ ⟨_, ⟨q, hq, h1, h2, rfl⟩, rfl⟩
    obtain ⟨r, hr, r', hr', e, e'⟩ := key q hq h1 h2
    refine ⟨⟨r, hr, ?_⟩, r', hr', ?_⟩
    · rw [← ra.pos r (Ioo_subset_Ioc_self hr), e]
    · rw [← rb.pos r' (Ioo_subset_Ioc_self hr'), e', hq.2.2]

end

/-- **The dimension near a contact**, from small gate pairs. -/
theorem loc_of_gbox {T : GatePair → Set HField} (hT : ∀ g, T g ⊆ gateTest 2 g) {a b : Passage} {s t δ : ℝ}
    (hD : b.offset - a.offset = δ * chi 2) (h0 : twoDistance δ ≠ 0) (hst : a.pos s = b.pos t) (h : ∀ ε > 0, GBox 2 T a b s t ε) :
    Ans δ a.pos b.pos s t := by
  have key : ∀ ε > 0, ∃ (g : GatePair) (H' : HField) (C : GateChart) (O : Window) (s₀ s₁ t₀ t₁ : ℝ) (τ σ : ℝ → ℝ),
      C.good O ∧ s - ε < s₀ ∧ s₀ < s ∧ s < s₁ ∧ s₁ < s + ε ∧ t - ε < t₀ ∧ t₀ < t ∧ t < t₁ ∧ t₁ < t + ε ∧
        Rail C a (g.first 2 H') τ s₀ s₁ ∧ Rail C b (g.second 2 H') σ t₀ t₁ ∧ GateDim 2 g H' ∧ |g.height 2| = twoDistance δ ∧
        twoDistance δ < lam 2 := fun ε hε => by
    obtain ⟨e, g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, j, -, he, hH, hC, h1, h2, h3, h4, h5, h6, h7, h8, ra, rb, hr, hj⟩ := h ε hε
    have hχ := pi_chi_two
    have hs : |e.sign * g.height 2| < lam 2 := by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
    have hs' : |g.height 2| < lam 2 := by
      have : |e.sign| = 1 := by cases e <;> simp [Side.sign]
      rwa [abs_mul, this, one_mul] at hs
    have hz : g.height 2 = δ * chi 2 - ((-j : ℤ) : ℝ) * period 2 := by rw [← hj, hD]; push_cast; ring
    have hd : |g.height 2| = twoDistance δ := by
      rw [hz]; exact (twoDistance_eq (by rw [← hz]; exact hs'.le)).symm
    exact ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, hC, h1, h2, h3, h4, h5, h6, h7, h8, ra, rb,
      hT g hH e he (fun h => h0 (by rw [← hd, h, abs_zero])) hr.1 (by rw [lp_two]; exact hs'), hd, hd ▸ hs'⟩
  refine ⟨?_, ?_, fun I hI J hJ => ?_⟩
  · obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, -, -, -, -, -, -, -, -, -, -, -, -, -, h1⟩ := key 1 one_pos
    exact h1
  · obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, hC, -, h2, h3, -, -, h6, h7, -, ra, rb, hG, hd, -⟩ := key 1 one_pos
    exact ⟨_, Ioo_mem_nhds h2 h3, _, Ioo_mem_nhds h6 h7, box_le hC ra rb (hd ▸ hG.up)⟩
  · obtain ⟨ε, hε, hI'⟩ := Metric.mem_nhds_iff.1 hI
    obtain ⟨ε', hε', hJ'⟩ := Metric.mem_nhds_iff.1 hJ
    obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, hC, h1, h2, h3, h4, h5, h6, h7, h8, ra, rb, hG, hd, -⟩ := key _ (lt_min hε hε')
    have m1 := min_le_left ε ε'
    have m2 := min_le_right ε ε'
    rw [Real.ball_eq_Ioo] at hI' hJ'
    refine (box_ge hC ra rb ⟨h2, h3⟩ ⟨h6, h7⟩ hst (hd ▸ hG.low)).trans (dimH_mono (inter_subset_inter (image_mono ?_) (image_mono ?_)))
    · exact (Ioo_subset_Ioo (by linarith) (by linarith)).trans hI'
    · exact (Ioo_subset_Ioo (by linarith) (by linarith)).trans hJ'

theorem raises_zero_iff {a b : Passage} {δ : ℝ} (hD : b.offset - a.offset = δ * chi 2) (h : a.raises b 2 0) : twoDistance δ = 0 := by
  obtain ⟨j, hj⟩ := h
  have e : δ * chi 2 - ((-j : ℤ) : ℝ) * period 2 = 0 := by push_cast; linarith
  have := twoDistance_le δ (-j)
  rw [e, abs_zero] at this
  exact le_antisymm this (twoDistance_nonneg δ)

/-- **`Ans` at a contact with a height.** -/
theorem ans_of_rule {T T' : GatePair → Set HField} (hT : ∀ g, T g ⊆ gateTest 2 g) {a b : Passage} {O : Window} {H : Fld O} {s t δ : ℝ}
    (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) (hL : LocalRule 2 T' H a b s t) (hB : GBoxRule 2 T a b s t)
    (hD : b.offset - a.offset = δ * chi 2) (h0 : twoDistance δ ≠ 0) (hst : a.pos s = b.pos t) : Ans δ a.pos b.pos s t := by
  refine loc_of_gbox hT hD h0 hst (hB fun h1 => h0 (raises_zero_iff hD ?_))
  exact raises_of_out (ha.arc s hs) (hb.arc t ht) ((matchedOut_iff ha hb hs ht).1 (hL.1 h1).2)

/-- Without a height the second path runs along the first one after the contact. -/
theorem out_of_rule {T' : GatePair → Set HField} {a b : Passage} {O : Window} {H : Fld O} {s t δ : ℝ}
    (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) (hL : LocalRule 2 T' H a b s t)
    (hD : b.offset - a.offset = δ * chi 2) (h0 : twoDistance δ = 0) : Co a.pos b.pos s t := by
  have h1 : a.matchedOut b 2 s t := by
    by_cases hin : a.sameIn b s t
    · exact (hL.1 hin).2
    have hr := (hL.2.1 hin).2
    obtain ⟨e, d, hd⟩ := hr.1
    obtain ⟨h2, ⟨j, hj⟩, -, h5, -⟩ := hr.2.1 e d hd
    have hχ := pi_chi_two
    have hs : |d| < lam 2 := by
      have h3 : |e.sign * d| < lam 2 := by rw [abs_lt]; constructor <;> linarith [h2.1, h2.2]
      have : |e.sign| = 1 := by cases e <;> simp [Side.sign]
      rwa [abs_mul, this, one_mul] at h3
    have hz : d = δ * chi 2 - ((-j : ℤ) : ℝ) * period 2 := by rw [hj, hD]; push_cast; ring
    have hd0 : d = 0 := by
      rw [← abs_eq_zero, hz, ← twoDistance_eq (by rw [← hz]; exact hs.le), h0]
    exact h5.1 (by rw [hd0, mul_zero])
  obtain ⟨u, hu, σ, h2, h3⟩ := (matchedOut_iff ha hb hs ht).1 h1
  exact ⟨u, hu, σ, h2, h3.cont, h3.mono, h3.pos⟩

end IGBlueprint.Lib.N56_8Fin
