import IGBlueprint.Lib.ExtMillerWuAd
import IGBlueprint.Lib.ExtYuOrder
import InteractingSLE.Spec.RealContact.TermOrder

/-!
# Miller–Wu, intersection dimension: real points met before a contact, and passage to other data
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory Metric
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open InteractingSLE.Supp9B InteractingSLE.RealContact.Term
open InteractingSLE.RLC (StoppedAgree exitTime)

section Order
variable {R L : ℝ≥0 → ℂ} {s t u : ℝ≥0} {x : ℝ}

theorem left_hit (hR : IsProperCurve R) (hL : IsProperCurve L) (hR0 : R 0 = 0) (hL0 : L 0 = 0) (ho : range L ⊆ closedLeftSide R)
    (e : R s = L t) (hu : u ≤ t) (hx : 0 < x) (hxu : L u = x) : ∃ v ≤ s, R v = x := by
  have r0 : (R 0).im = 0 := by rw [hR0]; rfl
  have l0 : (L 0).im = 0 := by rw [hL0]; rfl
  obtain ⟨v, hv⟩ := mem_range_of_mem_closedLeftSide hR r0 (r := x) (by rw [hR0]; exact hx) (ho ⟨u, hxu⟩)
  refine ⟨v, not_lt.1 fun h => ?_, hv⟩
  exact absurd (contact_order hR hL r0 l0 (by rw [hR0, hL0]) ho e (hv.trans hxu.symm) h) (not_lt.2 hu)

theorem right_hit (hR : IsProperCurve R) (hL : IsProperCurve L) (hR0 : R 0 = 0) (hL0 : L 0 = 0) (ho : range L ⊆ closedLeftSide R)
    (e : R s = L t) (hu : u ≤ s) (hx : x < 0) (hxu : R u = x) : ∃ v ≤ t, L v = x := by
  have r0 : (R 0).im = 0 := by rw [hR0]; rfl
  have l0 : (L 0).im = 0 := by rw [hL0]; rfl
  have h1 := range_subset_closedRightSide hR hL r0 l0 (by rw [hR0, hL0]) ho
  obtain ⟨v, hv⟩ := mem_range_of_mem_closedRightSide hL l0 (r := x) (by rw [hL0]; exact hx) (h1 ⟨u, hxu⟩)
  refine ⟨v, ?_, hv⟩
  rcases hu.lt_or_eq with h | h
  · exact (contact_order hR hL r0 l0 (by rw [hR0, hL0]) ho (hxu.trans hv.symm) e h).le
  · rw [h, e] at hxu
    exact (hL.2.1 (hv.trans hxu.symm)).le
end Order

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k θ₁ θ₂ ρ : ℝ} {b bR : Steps} {h : Ω → HField}
  {R L : Ω → ℝ≥0 → ℂ} {ζR ζL : Ω → ℝ≥0∞}

/-- **Passage to other boundary data inside a window.** -/
theorem transport (hb : b.valid) (Λ : Leg k bR θ₁ θ₂ ρ) {O : Set ℝ} (hO : IsOpen O) (h0 : (0 : ℝ) ∈ O)
    (hbO : ∀ x ∈ O, b.value x = bR.value x) {V : Set ℂ} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVO : ∀ z ∈ closure V, z.im = 0 → z.re ∈ O) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hR : IsFlowLine k b.value b.changes 0 θ₁ P h R ζR) (hL : IsFlowLine k b.value b.changes 0 θ₂ P h L ζL)
    {p : HField → Prop} (hp : ∀ᵐ g ∂bR.law, p g) :
    ∀ᵐ ω ∂P, ∃ (g : HField) (α₁ α₂ : ℝ≥0 → ℂ), p g ∧ IsProperCurve α₁ ∧ α₁ 0 = 0 ∧ IsProperCurve α₂ ∧ α₂ 0 = 0 ∧
      completedTrace α₁ ⊤ = bR.line k 0 θ₁ g ∧ completedTrace α₂ ⊤ = bR.line k 0 θ₂ g ∧
      StoppedAgree V (R ω) (ζR ω) α₁ ⊤ ∧ StoppedAgree V (L ω) (ζL ω) α₂ ⊤ := by
  obtain ⟨Q, H', α₁, α₂, ζ₁, ζ₂, hQ, hPQ, -, hH', hα₁, hα₂, hS⟩ := flow_local Λ.fl.1 Λ.fl.2 θ₁ θ₂ 0 0 hb Λ.val hO h0 hbO hV hVb hVO P hh hR hL
  have h1 : ∀ᵐ ω ∂Q, p (H' ω) := ae_of_ae_map hH'.1.aemeasurable (by rw [map_field Λ.fl Λ.val hH']; exact hp)
  filter_upwards [hS, hPQ.ae_le h1, hPQ.ae_le (line_ae Λ.fl.1 hα₁), hPQ.ae_le (line_ae Λ.fl.1 hα₂),
    hPQ.ae_le (legal_proper Λ.fl Λ.val Λ.l1 hH' hα₁), hPQ.ae_le (legal_proper Λ.fl Λ.val Λ.l2 hH' hα₂)] with ω a1 a2 a3 a4 a5 a6
  have a3 : completedTrace (α₁ ω) (ζ₁ ω) = bR.line k 0 θ₁ (H' ω) := a3
  have a4 : completedTrace (α₂ ω) (ζ₂ ω) = bR.line k 0 θ₂ (H' ω) := a4
  rw [a5.1] at a1 a3
  rw [a6.1] at a1 a4
  exact ⟨H' ω, α₁ ω, α₂ ω, a2, a5.2.1, a5.2.2, a6.2.1, a6.2.2, a3, a4, a1.1, a1.2⟩

/-- **The lower bound for general data.** -/
theorem lower_general (hk : flowing k) (hb : b.valid) (S : Seeds k b θ₁ θ₂) (h1 : -2 < ρ) (h2 : ρ < k / 2 - 2)
    (ha : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2)) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hR : IsFlowLine k b.value b.changes 0 θ₁ P h R ζR) (hL : IsFlowLine k b.value b.changes 0 θ₂ P h L ζL) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (dI k ρ) ≤ dimH ((completedTrace (L ω) (ζL ω)).finiteTrace ∩
      (completedTrace (R ω) (ζR ω)).finiteTrace ∩ QuantumZipper.H) := by
  obtain ⟨δ, hδ, hn⟩ := two_near hb
  set bR := two (b.value 0) (limL b.value 0) (limR b.value 0) with hbR
  have Λ : Leg k bR θ₁ θ₂ ρ := S.leg hk h1 h2 ha
  have hprob := N42_1Fin.prob_law Λ.fl Λ.val
  have hG : ∀ᵐ g ∂bR.law, ∀ n : ℕ, g ∈ Gm k bR θ₁ θ₂ (dI k ρ - 1 / ((n : ℝ) + 1)) := ae_all_iff.2 fun n =>
    (mem_ae_iff_prob_eq_one (meas_Gm hk _ _ _ _)).2 (Gm_one Λ (sub_lt_self _ (by positivity)))
  have hcl : closure (ball (0 : ℂ) (δ / 2)) ⊆ ball 0 δ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hδ))
  filter_upwards [transport hb Λ isOpen_Ioo (O := Ioo (-δ) δ) ⟨neg_lt_zero.2 hδ, hδ⟩ hn isOpen_ball isBounded_ball
    (V := ball 0 (δ / 2)) (fun z hz _ => abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (by simpa using hcl hz))) hh hR hL hG,
    flow_regular hk hR, flow_regular hk hL] with ω ⟨g, α₁, α₂, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ r1 r2
  have h0V : (0 : ℂ) ∈ ball (0 : ℂ) (δ / 2) := mem_ball_self (half_pos hδ)
  obtain ⟨ε₁, he₁, i₁⟩ := germ a2 a3 r1 isOpen_ball h0V a8
  obtain ⟨ε₂, he₂, i₂⟩ := germ a4 a5 r2 isOpen_ball h0V a9
  rw [a6] at i₁
  rw [a7] at i₂
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min he₁ he₂)
  refine le_of_forall_lt fun c hc => ?_
  have hct : c ≠ ⊤ := ne_top_of_lt hc
  have hc' : c.toReal < dI k ρ := by
    rw [← ENNReal.ofReal_toReal hct] at hc
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 hc
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.2 hc')
  have h3 : ENNReal.ofReal (dI k ρ - 1 / ((n : ℝ) + 1)) < _ := not_le.1 (mem_iInter.1 (a1 n) m)
  have h4 : c ≤ ENNReal.ofReal (dI k ρ - 1 / ((n : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_toReal hct]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine h4.trans_lt (h3.trans_le (dimH_mono ?_))
  rintro z ⟨⟨z1, z2⟩, z3, z4⟩
  exact ⟨⟨i₂ ⟨z1, ball_subset_ball (hm.le.trans (min_le_right _ _)) z4⟩,
    i₁ ⟨z2, ball_subset_ball (hm.le.trans (min_le_left _ _)) z4⟩⟩, z3⟩

end IGBlueprint.Lib.ExtMillerWu
