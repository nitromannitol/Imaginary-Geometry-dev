import IGBlueprint.Lib.N47_2FinLawSet
import IGBlueprint.Lib.N47_2FinLawArc
import IGBlueprint.Lib.N47_2FinLawWor
import IGBlueprint.Lib.N62_1FinPol

/-!
# Node 47.2, step `LawStep`: the walks and the data on the line

`polar_at`: a chord does not hit a point of the line where the reading is above the critical weight. `ae_site`: **for almost every field
the two walks meet the line only where the data on the line permit it.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (tipPlan)
open InteractingSLE.Theorem14.WalkBdry (ordOf)

open N15_3 N62_1Fin in
/-- **A chord does not hit a real point** at which the reading is above the critical weight. -/
theorem polar_at {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) {x : ℝ} {s : Side} (hx : x ∈ s.ray) (hc : crit q < w.cum s |x|) :
    ∀ᵐ c ∂chordal q w, x ∉ c.realTrace := by
  have hf := N6_3.ae_finish_legal hq hw
  cases s
  · have h : x < 0 := by
      have : 0 < (-1 : ℝ) * x := hx
      linarith
    obtain ⟨n, hn, hlo, hhi⟩ := exists_split (f := fun i => -w.xL i) (fun i j hij => neg_le_neg (hw.1.1 hij)) (-x)
    have ha := fun i hi => neg_le_neg_iff.mp (hlo i hi)
    have hb := fun i hi => neg_le_neg_iff.mp (hhi i hi).le
    have ho := ordered_insL hw.1 hn h.le ha hb
    have he := chordal_insL hq hw.1 hn h.le ha hb
    let j : Fin (insL w n x).left.length := ⟨n, by rw [← len_insL hn]; omega⟩
    have hj : (insL w n x).xL j = x := by
      show ((insL w n x).left.get j).1 = x
      rw [get_insL_self hn]
    have hv := N15_2.novisit_left hq ho j (by rwa [hj]) (fun r hr _ => by rw [cum_insL w hn]; exact hw.2 _ r hr)
      (by rw [hj, cum_insL w hn]; exact hc)
    rw [he, hj] at hv
    filter_upwards [hv, hf] with c hv hf using hv hf
  · have h : 0 < x := by
      have : 0 < (1 : ℝ) * x := hx
      linarith
    obtain ⟨n, hn, hlo, hhi⟩ := exists_split hw.1.2.2.1 x
    have ho := ordered_insR hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    have he := chordal_insR hq hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    let j : Fin (insR w n x).right.length := ⟨n, by rw [← len_insR hn]; omega⟩
    have hj : (insR w n x).xR j = x := xR_ins_self hn x
    have hv := novisit_right hq ho j (by rwa [hj]) (fun r hr _ => by rw [cum_insR w hn]; exact hw.2 _ r hr)
      (by rw [hj, cum_insR w hn]; rwa [abs_of_pos h] at hc)
    rw [he, hj] at hv
    filter_upwards [hv, hf] with c hv hf using hv hf

variable {K : ℝ} {b : Steps} {X : HField → Stage} {E : InteractingSLE.ExplSpec → ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- The reading of the inward word is legal, so the data on the line are above a bound. -/
theorem low_of_legal (hK : 4 < K) (hb : b.valid) (hl : (b.innerWord K).legal) (s : Side) {x : ℝ} (hx : x ∈ s.ray) (hn : x ∉ b.changes) :
    -(lam K * (crit K + 3)) < s.sign * b.value x := by
  have hK0 : 0 < K := by linarith
  have hl0 : 0 < lam K := N17_1Fin.lam_pos hK0
  have hx' : 0 < s.sign * x := hx
  have h0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hx'; exact lt_irrefl _ hx'
  have h1 := inner_cum (K := K) hK0 hb hx (fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact neg_ne_zero.2 (inv_ne_zero h0) h
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      exact hn (inv_injective (neg_injective e) ▸ hy))
  have h2 := hl.2 s.opp |x|⁻¹ (by positivity)
  rw [h1] at h2
  have h3 : -(crit K + 3) < s.sign * b.value x / lam K := by linarith
  rw [lt_div_iff₀ hl0] at h3
  linarith

/-- **For almost every field the walks and the data on the line are in the position of a site.** -/
theorem ae_site (hK : 4 < K) (hb : b.valid) (ha : b.permits (dual K) tipPlan) [IsProbabilityMeasure b.law]
    (S : Setting (dual K) b.value b.changes b.law (fun ω => ω) (fun t ω => (X ω).W t) (fun ω => (X ω).life) E)
    (hP : ∀ᵐ ω ∂b.law, Pth K b X E ω) (hlaw : HasLawOn b.law (fun ω => (X ω).path) (chordal K (b.innerWord K))) :
    ∀ᵐ ω ∂b.law, ∃ A, Site K b (wks K b ω).1 (wks K b ω).2 ((X ω).path.map exchange)
      (ordOf (rn (dual K) b.value b.changes E false ω)) (ordOf (rn (dual K) b.value b.changes E true ω)) A := by
  have hK0 : 0 < K := by linarith
  have hl0 : 0 < lam K := N17_1Fin.lam_pos hK0
  have hl := N47_2Fin.Wal.inner_legal hK hb ha
  have hhigh : ∀ᵐ ω ∂b.law, ∀ s : Side, ∀ q : ℚ, (q : ℝ) ∈ s.ray → (q : ℝ) ∉ b.changes → -lam K < s.sign * b.value q →
      -(q : ℝ)⁻¹ ∉ (X ω).path.realTrace := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun q => ?_
    by_cases h1 : (q : ℝ) ∈ s.ray ∧ (q : ℝ) ∉ b.changes ∧ -lam K < s.sign * b.value q
    · obtain ⟨hx, hn, hv⟩ := h1
      have hx' : 0 < s.sign * (q : ℝ) := hx
      have h0 : (q : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at hx'; exact lt_irrefl _ hx'
      have h1 := inner_cum (K := K) hK0 hb hx (fun h => by
        rcases Finset.mem_insert.1 h with h | h
        · exact neg_ne_zero.2 (inv_ne_zero h0) h
        · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
          exact hn (inv_injective (neg_injective e) ▸ hy))
      have hr : -(q : ℝ)⁻¹ ∈ s.opp.ray := by
        have e : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
        show 0 < s.opp.sign * -(q : ℝ)⁻¹
        have : s.opp.sign * -(q : ℝ)⁻¹ = s.sign * q * ((q : ℝ)⁻¹) ^ 2 := by rw [e]; field_simp
        rw [this]; positivity
      have h2 := polar_at hK0 hl hr (by
        rw [abs_neg, abs_inv, h1]
        have : -1 < s.sign * b.value q / lam K := by rw [lt_div_iff₀ hl0]; linarith
        linarith)
      rw [← hlaw.2] at h2
      exact (ae_of_ae_map hlaw.1 h2).mono fun ω h _ _ _ => h
    · exact Eventually.of_forall fun ω h2 h3 h4 => absurd ⟨h2, h3, h4⟩ h1
  filter_upwards [hP, hhigh, ae_arcs S] with ω h1 h2 h3
  choose A hA hA' using h3
  have hfr := h1.tri.order
  have hc : IGBlueprint.Lib.N47_2Fin.Wal.Tri (wks K b ω).1 (wks K b ω).2 (X ω).path := h1.tri
  refine ⟨fun s => A (N47_2Fin.Wal.dir s), hb, hfr, fun s => ?_, fun s a ha x hx => ?_, fun s x hx hn => low_of_legal hK hb hl s hx hn,
    fun s q hq hn hm => ?_⟩
  · cases s
    · show Arcs (wks K b ω).1.finiteTrace _ (A false)
      rw [h1.lft]; exact hA false
    · show Arcs (wks K b ω).2.finiteTrace _ (A true)
      rw [h1.rgt]; exact hA true
  · cases s
    · have h4 : x ≤ 0 := hA' false a ha hx
      show 0 ≤ (-1 : ℝ) * x
      linarith
    · have h4 : 0 ≤ x := hA' true a ha hx
      show 0 ≤ (1 : ℝ) * x
      linarith
  · by_contra h4
    refine h2 s q hq hn (not_le.1 h4) ?_
    have h5 : pt ((q : ℝ) : ℂ) ∈ ((X ω).path.map exchange).trace := by
      cases s
      · exact hc.backL.1 hm
      · exact hc.backR.1 hm
    rw [N7_1C.trace_map _ N17_2Rev.continuous_exchange] at h5
    obtain ⟨p, hp, e⟩ := h5
    have h0 : ((q : ℝ) : ℂ) ≠ 0 := fun h => by
      have hx' : 0 < s.sign * (q : ℝ) := hq
      rw [Complex.ofReal_eq_zero.1 h, mul_zero] at hx'; exact lt_irrefl _ hx'
    have e2 : p = pt (-((q : ℝ) : ℂ)⁻¹) := by rw [← N6_3.exchange_pt h0, ← e, N3_2.exchange_exchange]
    show pt ((-(q : ℝ)⁻¹ : ℝ) : ℂ) ∈ (X ω).path.trace
    rw [Complex.ofReal_neg, Complex.ofReal_inv, ← e2]
    exact hp

end IGBlueprint.Lib.N47_2FinLaw
