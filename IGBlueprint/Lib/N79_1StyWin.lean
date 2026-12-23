import IGBlueprint.Lib.N79_1StyPts
import IGBlueprint.Lib.N79_1StyFre

/-!
# Second line of node 79.1: small windows at a contact

`small_winS`, `flat_winS`: `N79_1FedTsd.small_win` and `N79_1FedRwd.flat_win` for the lines of the angle `pathAngle p s₀`. Same proofs; of `N79_1FedTsd.Lines` only two fields are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw
open IGBlueprint.Lib.N79_1FedRwd (Const const_near later near_arc)
open IGBlueprint.Lib.N79_1PosSta (edgeWord jumps)
open IGBlueprint.Lib.N79_1Pos (capOut subarc_eq part_subarc)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf ae_lineIn ready_change edgeLine_rot CoverAt cover_half cover_rot markHalf small_disc through_subarc capOut_sub)

attribute [-instance] curveTopology

variable {s₀ : Bool} {p : PairParameters} {I : AnnularCut} {x : ℝ} {L : CircleWord → Measure DiskPair}

/-- Near its contacts a line runs along lines which start near the contact. -/
def CoveredAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε y : ℝ) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (I.edgeLine p s₀ c ε y h).run τ = pt (y₀ * Complex.I) → |y₀ - c| < ε ∧
    ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' - y₀| < r ∧ |(y':ℝ) - c| < ε ∧ (edgeWord p I s₀ c ε y').ready ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
        ((I.edgeLine p s₀ c ε y h).part a b).subarc ((I.edgeLine p s₀ c ε y' h).through (capOut y' r))

theorem ae_covered (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) {c ε y : ℚ} (hO : OkAt s₀ p I (mid I x) c ε y) : ∀ᵐ w ∂L (refWordAt p I s₀), ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → CoveredAt s₀ p I h c ε y := by
  have h1 : ∀ᵐ w ∂L (refWordAt p I s₀), ∀ y' : ℚ, |(y':ℝ) - c| < ε → (edgeWord p I s₀ c ε y').ready →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → InHalf c ε y' (lineIn p I s₀ c ε y' (I.edgeField p h c ε)) := by
    simp only [ae_all_iff]
    exact fun y' e1 e2 => edge_transferS hp hI hs ht hx hL s₀ hO.pos hO.small hO.lt
      (P := fun k => InHalf c ε y' (lineIn p I s₀ c ε y' k)) (ae_lineIn hp e1 e2)
  filter_upwards [h1, edge_transferS hp hI hs ht hx hL s₀ hO.pos hO.small hO.lt
    (P := fun k => CoverAt c ε (fun y' => (edgeWord p I s₀ c ε y').ready) (fun y' => lineIn p I s₀ c ε y' k) (lineIn p I s₀ c ε y k))
    (cover_half N79_1Cov.coverHalf markHalf hp hO.near hO.ready)] with w w1 w2 h hh τ hτ y₀ hy₀
  have h3 := w1 y hO.near hO.ready h hh
  have h2 := fun y' e1 e2 => w1 y' e1 e2 h hh
  rw [edgeLine_rot h3] at hy₀ ⊢
  obtain ⟨g1, g2⟩ := cover_rot h3 h2 (w2 h hh) τ hτ y₀ hy₀
  refine ⟨g1, fun r hr => ?_⟩
  obtain ⟨y', k1, k2, k3, k⟩ := g2 r hr
  exact ⟨y', k1, k2, k3, by rw [edgeLine_rot (h2 y' k2 k3)]; exact k⟩

/-- What one field must have. -/
structure LinesAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (x : ℝ) (h : Fld I.window) : Prop where
  cover : ∀ c ε y : ℚ, OkAt s₀ p I (mid I x) c ε y → CoveredAt s₀ p I h c ε y
  change : ∀ c ε c' ε' y : ℚ, OkAt s₀ p I (mid I x) c ε y → 0 < ε' → |(c':ℝ) - c| + ε' ≤ ε → |(y:ℝ) - c'| < ε' → OkAt s₀ p I (mid I x) c' ε' y ∧
    I.edgeLine p s₀ c' ε' y h = (I.edgeLine p s₀ c ε y h).through (capOut c' ε')

theorem ok_shrink (hp : p.good) {c ε c' ε' y : ℚ} (hO : OkAt s₀ p I (mid I x) c ε y) (h0 : 0 < ε') (h : |(c':ℝ) - c| + ε' ≤ ε) (hy : |(y:ℝ) - c'| < ε') :
    OkAt s₀ p I (mid I x) c' ε' y := by
  have hle : (ε':ℝ) ≤ ε := by linarith [abs_nonneg ((c':ℝ) - c)]
  have hW : (edgeWord p I s₀ c' ε' y).ready := (ready_change hp (by exact_mod_cast h0) h hy).1 hO.ready
  exact ⟨h0, by linarith [hO.small], by linarith [hO.lt], hy, hW⟩

theorem ae_linesAt (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : ∀ᵐ w ∂L (refWordAt p I s₀), ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → LinesAt s₀ p I x h := by
  have e : ∀ᵐ w ∂L (refWordAt p I s₀), ∀ c ε y : ℚ, OkAt s₀ p I (mid I x) c ε y → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → CoveredAt s₀ p I h c ε y := by
    simp only [ae_all_iff]
    exact fun c ε y hO => ae_covered hp hI hs ht hx hL hO
  have e2 : ∀ᵐ w ∂L (refWordAt p I s₀), ∀ c ε c' ε' y : ℚ, OkAt s₀ p I (mid I x) c ε y → 0 < ε' → |(c':ℝ) - c| + ε' ≤ ε → |(y:ℝ) - c'| < ε' → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        I.edgeLine p s₀ c' ε' y h = (I.edgeLine p s₀ c ε y h).through (capOut c' ε') := by
    simp only [ae_all_iff]
    intro c ε c' ε' y hO h1 h2 h3
    filter_upwards [ae_twoEdgeS hp hI hs ht hx hL hO.pos hO.small hO.lt hO.near hO.ready h1 h2 h3 (ok_shrink hp hO h1 h2 h3).ready] with w w1 h hh
    rw [(w1 h hh).sml, (w1 h hh).big]
  filter_upwards [e, e2] with w w2 w3 h hh
  exact ⟨fun c ε y hO => w2 c ε y hO h hh, fun c ε c' ε' y hO h1 h2 h3 => ⟨ok_shrink hp hO h1 h2 h3, w3 c ε c' ε' y hO h1 h2 h3 h hh⟩⟩

variable {h : Fld I.window}

/-- **A window as small as we like** at a contact of a line of the edge. -/
theorem small_winS (hh : LinesAt s₀ p I x h) {c ε y : ℚ} (hO : OkAt s₀ p I (mid I x) c ε y) {τ y₀ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hy : (I.edgeLine p s₀ c ε y h).run τ = pt (y₀ * Complex.I)) {r : ℝ} (hr : 0 < r) :
    |y₀ - c| < ε ∧ ∃ c' ε' y' : ℚ, OkAt s₀ p I (mid I x) c' ε' y' ∧ |y₀ - c'| < ε' ∧ (ε':ℝ) + |(c':ℝ) - y₀| < r ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
      ((I.edgeLine p s₀ c ε y h).part a b).subarc (I.edgeLine p s₀ c' ε' y' h) := by
  obtain ⟨hy0, hsm⟩ := hh.cover c ε y hO τ hτ y₀ hy
  refine ⟨hy0, ?_⟩
  obtain ⟨c', ε', e0, -, e2, e3, e4⟩ := small_disc hy0 hr
  obtain ⟨y', f1, f2, f3, a, b, f4, f5, f6, f7, f8⟩ := hsm (ε' / 4) (by linarith)
  have e6 : |(y':ℝ) - c'| + ε' / 4 ≤ ε' := by
    have := abs_sub_le (y':ℝ) y₀ c'
    linarith
  obtain ⟨g1, g4⟩ := hh.change c ε c' ε' y' ⟨hO.pos, hO.small, hO.lt, f2, f3⟩ (by exact_mod_cast e0) e2 (by linarith)
  refine ⟨c', ε', y', g1, by linarith, e4, a, b, f4, f5, f6, f7, N63_1Fin.subarc_trans f8 ?_⟩
  rw [g4]; exact through_subarc _ (capOut_sub e6)

/-- **A repeated contact in a small half disc with one constant.** -/
theorem flat_winS (hh : LinesAt s₀ p I x h) (hs : ∀ c ε y : ℚ, OkAt s₀ p I (mid I x) c ε y → (I.edgeLine p s₀ c ε y h).Simple) {A : Curve} (hA : A.Simple)
    {c ε y : ℚ} {a t τ : ℝ} (hR : AtRepeatAt s₀ p I x h A c ε y a t τ) (hτ : τ < 1) {y₀ : ℝ} (hy : A.run t = pt (y₀ * Complex.I)) (hj : y₀ ∉ jumps I) :
    ∃ (c' ε' y' : ℚ) (a' τ' : ℝ), Const (I.edgeSteps p c' ε') ∧ AtRepeatAt s₀ p I x h A c' ε' y' a' t τ' ∧
      ∃ O ∈ 𝓝 (A.run t), (I.edgeLine p s₀ c' ε' y' h).trace ∩ O ⊆ (I.edgeLine p s₀ c ε y h).trace := by
  obtain ⟨r, hr, hc⟩ := const_near (p := p) hj
  have eE := hR.at_time.trans hy
  obtain ⟨-, c', ε', y', hO, h1, h2, u, v, h3, h4, h5, h6, h7⟩ := small_winS hh hR.ok ⟨hR.time.1, hτ⟩ eE hr
  have hE := hs c ε y hR.ok
  have hE' := hs c' ε' y' hO
  have hε : (0:ℝ) < ε' := by exact_mod_cast hO.pos
  obtain ⟨q, τ₁, k1, k2, k3, k4⟩ := subarc_eq hA hR.pos.le hR.lt hR.lt1.le hR.sub
  obtain rfl : τ₁ = τ := hE ⟨k1.trans k2.le, k3⟩ ⟨hR.time.1.le, hR.time.2⟩ (by
    have := congrArg Curve.finish k4
    rw [N31_6.finish_part, N31_6.finish_part] at this
    exact this.trans hR.at_time.symm)
  obtain ⟨a', l1, l2, l3⟩ := later hA hE hR.pos hR.lt hR.lt1.le k1 (le_max_left q u) (max_lt k2 h4) k3 k4
  have hsub : (A.part a' t).subarc (I.edgeLine p s₀ c' ε' y' h) := by
    rw [l3]; exact N63_1Fin.subarc_trans (part_subarc _ (le_max_right q u) (max_lt k2 h4).le h5.le (h4.trans h5)) h7
  obtain ⟨q', τ', m1, m2, m3, m4⟩ := subarc_eq hA l1.le l2 hR.lt1.le hsub
  have e' : (I.edgeLine p s₀ c' ε' y' h).run τ' = A.run t := by
    have := congrArg Curve.finish m4
    rwa [N31_6.finish_part, N31_6.finish_part] at this
  refine ⟨c', ε', y', a', τ', hc _ _ hε h2, ⟨hO, l1, l2, hR.lt1, hR.base, hR.rep, hR.past, ?_, hsub, ⟨m1.trans_lt m2, m3⟩, e'⟩, ?_⟩
  · refine ⟨y₀ * Complex.I, ?_, hy.symm⟩
    rw [mem_ball_iff_norm, show (y₀ : ℂ) * Complex.I - ((c' : ℝ) : ℂ) * Complex.I = ((y₀ - c' : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real]
    exact h1
  · rw [← hR.at_time]
    exact near_arc hE hE' h3 h4 h5 h6 h7 ⟨(m1.trans_lt m2).le, m3⟩ (e'.trans hR.at_time.symm)

end IGBlueprint.Lib.N79_1Sty
