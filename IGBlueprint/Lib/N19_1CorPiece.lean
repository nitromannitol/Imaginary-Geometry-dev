import IGBlueprint.Lib.N19_1CorRead

/-!
# Node 19.1, corrected: the pieces of the past given its two walks

`past_pieces`: given the walks, the pieces of the past in the gaps of its walls are independent chords, each with a
filling word which reads `crit K` at points of the arc and the old weights at rational points of the old boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.FlowLineLaw (drvPath)
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N15_1 (walksPast walk_right walk_left)
open IGBlueprint.Lib.N17_1Fin (lam_pos dual_pos' ordOf lam_shift frontier_unique chart_scale gap_common piece_eq
  chord_ext trace_of_finite measurable_drv dil_cont)

variable {K : ℝ} {w : Word} {x : ℝ}

/-- The value of an inverse chart at a real point. -/
theorem value_at {C : Chamber} (hf : StripChart C.chart C.U C.enter C.leave)
    {ch : InteractingSLE.Chart} {β : ℝ} (hβ : 0 < β)
    (hsc : ∀ z ∈ QuantumZipper.H, pt (ch.2.1 z) = C.chart (exchange (pt (β * z)))) {ξ : ℝ} (hξ : ξ ≠ 0)
    {p : ℂ} (hp : Tendsto ch.2.1 (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 p)) :
    pt p = C.chart (realPt (-(β * ξ)⁻¹)) := by
  have hne : (β : ℂ) * ξ ≠ 0 := by exact_mod_cast mul_ne_zero hβ.ne' hξ
  have := N6_6.neBot_real ξ
  have hz := N9_8.realPt_mem_closure_half
  have e : exchange (pt (β * ξ)) = realPt (-(β * ξ)⁻¹) := by
    rw [N6_3.exchange_pt hne]; congr 1; push_cast; ring
  have h1 : Tendsto (fun z : ℂ => exchange (pt (β * z))) (𝓝[QuantumZipper.H] (ξ : ℂ))
      (𝓝[closure half] (realPt (-(β * ξ)⁻¹))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← e]
      exact ((N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp
        (continuous_const.mul continuous_id))).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine subset_closure (N17_2Raw.mapsTo_exchange_half ⟨_, ?_, rfl⟩)
      show 0 < ((β : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hβ hz
  exact tendsto_nhds_unique (((OnePoint.continuous_coe.tendsto p).comp hp).congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hsc z hz)) ((hf.1.1.2 _ (hz _)).tendsto.comp h1)

/-- The word of a component, read at points whose image on the frontier is a point of the arc or a rational point of the
old boundary. -/
structure Reads (K : ℝ) (w : Word) (x : ℝ) (f : SphereMap) (v : Word) : Prop where
  fill : v.filling K
  read : ∃ J : Set ℝ, J.Finite ∧ ∀ s : Side, ∀ r ∈ s.ray, r ∉ J → ∃ p : ℂ, pt p = f (realPt r) ∧
    (p.im ≠ 0 → v.cum s |r| = crit K) ∧ ∀ q : ℚ, (q : ℝ) ≠ 0 → (q : ℝ) ∉ (pastS K w x).changes → p = ((q : ℝ) : ℂ) →
      -((q : ℝ) + x⁻¹)⁻¹ ∈ s.ray ∧ v.cum s |r| = w.cum s |-((q : ℝ) + x⁻¹)⁻¹|

/-- **The word of a component of the past.** -/
theorem comp_reads (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) {f : SphereMap} (hf : InjOn f (closure half))
    {b : Steps} (hb : b.valid) {β : ℝ} (hβ : 0 < β) {oL oR : Set ℂ} (gL gR : Set ℂ)
    (hdat : ∀ ξ : ℝ, ξ ∉ b.changes → ξ ≠ 0 → ∃ p : ℂ, pt p = f (realPt (-(β * ξ)⁻¹)) ∧
      (ξ < 0 → p ∈ gL ∧ p ∉ gR ∧ (p ∈ oL → b.value ξ = sleLambda K) ∧
        (p ∉ oL → b.value ξ = (pastS K w x).value p.re)) ∧
      (0 < ξ → p ∈ gR ∧ (p ∈ oR → b.value ξ = -sleLambda K) ∧ (p ∉ oR → b.value ξ = (pastS K w x).value p.re)))
    (hR : gR = ((↑) : ℝ → ℂ) '' Ici 0) (hoR : ∀ p ∈ oR, p = 0) (hoL : ∀ q : ℚ, (q : ℝ) ≠ 0 → ((q : ℝ) : ℂ) ∉ oL)
    (hin : ∀ p ∈ gL, p.im ≠ 0 → p ∈ oL) (hgap : ∀ u : ℝ, u < 0 → (u : ℂ) ∈ gL → u < -x⁻¹) :
    Reads K w x f (N61_1.wdil β⁻¹ (cfW K b)) := by
  have hK0 : 0 < K := by linarith
  have hl := lam_pos hK0
  have hc := crit_pos hK
  have hx' := inv_pos.2 hx
  have hreal : ∀ {p : ℂ}, p.im = 0 → p = ((p.re : ℝ) : ℂ) := fun h => Complex.ext rfl (by simpa using h)
  have hfin : {ξ : ℝ | f (realPt (-(β * ξ)⁻¹)) ∈ realPt '' ((pastS K w x).changes : Set ℝ)}.Finite := by
    refine ((Finset.finite_toSet _).image realPt).preimage fun a _ c _ h => ?_
    have h1 := N9_8.realPt_injective (hf (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h)
    exact mul_left_cancel₀ hβ.ne' (inv_injective (neg_injective h1))
  have hfill : (cfW K b).filling K := by
    refine fill_of_bounds hK0 hb ((Finset.finite_toSet b.changes).union hfin) (fun ξ hξ hn => ?_) fun ξ hξ hn => ?_
    · obtain ⟨p, -, h1, -⟩ := hdat ξ (fun h => hn (Or.inl h)) hξ.ne
      obtain ⟨h1, h2, h3, h4⟩ := h1 hξ
      by_cases ho : p ∈ oL
      · rw [h3 ho]; constructor <;> nlinarith
      · have h5 : p.im = 0 := by by_contra h5; exact ho (hin p h1 h5)
        have h6 := hreal h5
        have h7 : p.re < 0 := by
          by_contra h7
          exact h2 (by rw [hR]; exact ⟨p.re, not_lt.1 h7, h6.symm⟩)
        rw [h4 ho]
        exact far_bounds hK0 hw (hgap _ h7 (h6 ▸ h1))
    · obtain ⟨p, h0, -, h1⟩ := hdat ξ (fun h => hn (Or.inl h)) hξ.ne'
      obtain ⟨h1, h3, h4⟩ := h1 hξ
      by_cases ho : p ∈ oR
      · rw [h3 ho]; constructor <;> nlinarith
      · rw [hR] at h1
        obtain ⟨u, hu, rfl⟩ := h1
        rw [h4 ho, Complex.ofReal_re]
        refine near_bounds hK0 hw (by have : (0 : ℝ) ≤ u := hu; linarith) fun h => hn (Or.inr ⟨u, h, h0⟩)
  have hcum : ∀ (s : Side) (r : ℝ), (N61_1.wdil β⁻¹ (cfW K b)).cum s r = (cfW K b).cum s (r / β⁻¹) :=
    fun s r => N14_1.cum_wdil_div (inv_pos.2 hβ) _ s r
  have hdiv : ∀ {r : ℝ}, 0 ≤ r → 0 ≤ r / β⁻¹ := fun h => div_nonneg h (inv_pos.2 hβ).le
  refine ⟨⟨⟨N61_1.ordered_wdil (inv_pos.2 hβ) hfill.1.1, fun s r hr => by rw [hcum]; exact hfill.1.2 s _ (hdiv hr)⟩,
    fun s r hr => by rw [hcum]; exact hfill.2 s _ (hdiv hr)⟩,
    {r | β * r ∈ (retS K b).changes}, (Finset.finite_toSet _).preimage fun a _ c _ h => mul_left_cancel₀ hβ.ne' h,
    fun s r hr hn => ?_⟩
  have hs : s.sign * |r| = r := by
    cases s
    · have : 0 < -1 * r := hr
      show -1 * |r| = r
      rw [abs_of_neg (by linarith)]; ring
    · have : 0 < 1 * r := hr
      show 1 * |r| = r
      rw [abs_of_pos (by linarith)]; ring
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; have : 0 < s.sign * 0 := hr; simp at this
  have hs' : s.sign * (|r| / β⁻¹) = β * r := by rw [div_inv_eq_mul, ← mul_assoc, hs, mul_comm]
  have h1 := read_at hK0 hb s (r := |r| / β⁻¹) (div_pos (abs_pos.2 hr0) (inv_pos.2 hβ)) (by rw [hs']; exact hn)
  rw [hs', ← hcum] at h1
  set ξ := -(β * r)⁻¹ with hξ
  have hξ0 : ξ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (mul_ne_zero hβ.ne' hr0))
  obtain ⟨p, h0, h2, h3⟩ := hdat ξ (notMem_ret hn) hξ0
  have e : -(β * ξ)⁻¹ = r := by rw [hξ]; field_simp
  rw [e] at h0
  refine ⟨p, h0, fun hi => ?_, fun q hq hqJ hpq => ?_⟩
  · cases s
    · have hr' : 0 < -1 * r := hr
      have : 0 < ξ := by rw [hξ, ← inv_neg]; exact inv_pos.2 (by nlinarith)
      have h4 := (h3 this).1
      rw [hR] at h4
      obtain ⟨u, -, rfl⟩ := h4
      exact absurd (Complex.ofReal_im u) hi
    · have hr' : 0 < 1 * r := hr
      have : ξ < 0 := by rw [hξ]; exact neg_lt_zero.2 (inv_pos.2 (by nlinarith))
      obtain ⟨h4, -, h5, -⟩ := h2 this
      rw [h1, h5 (hin p h4 hi)]
      show _ - 1 * _ / _ = _
      field_simp; ring
  · subst hpq
    cases s
    · have hr' : 0 < -1 * r := hr
      have : 0 < ξ := by rw [hξ, ← inv_neg]; exact inv_pos.2 (by nlinarith)
      obtain ⟨h4, -, h5⟩ := h3 this
      rw [hR] at h4
      obtain ⟨u, hu, he⟩ := h4
      have hu' : u = q := Complex.ofReal_injective he
      have hq0 : (0 : ℝ) ≤ q := hu' ▸ hu
      have h6 : 0 < (q : ℝ) + x⁻¹ := by linarith
      have h7 := inv_pos.2 h6
      refine ⟨by show 0 < -1 * (-((q : ℝ) + x⁻¹)⁻¹); linarith, ?_⟩
      rw [h1, h5 (fun h => hq (Complex.ofReal_injective (by simpa using hoR _ h))), Complex.ofReal_re,
        past_near hK0 hw.1.1 (by linarith) hqJ, abs_neg, abs_of_pos h7]
      show _ - -1 * _ / _ = _
      field_simp; ring
    · have hr' : 0 < 1 * r := hr
      have : ξ < 0 := by rw [hξ]; exact neg_lt_zero.2 (inv_pos.2 (by nlinarith))
      obtain ⟨h4, h5, -, h6⟩ := h2 this
      have hq0 : (q : ℝ) < 0 := by
        by_contra h7
        exact h5 (by rw [hR]; exact ⟨q, not_lt.1 h7, rfl⟩)
      have h7 := hgap _ hq0 h4
      have h8 : (q + x⁻¹ : ℝ)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      refine ⟨by show 0 < 1 * (-((q : ℝ) + x⁻¹)⁻¹); linarith, ?_⟩
      rw [h1, h6 (hoL q hq), Complex.ofReal_re, past_far hK0 hw.1.1 h7, abs_of_pos (by linarith)]
      show _ - 1 * _ / _ = _
      field_simp; ring

end IGBlueprint.Lib.N19_1Cor
