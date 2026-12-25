import MoT.S04B2F
import MoT.S04B2Def
import MoT.Anc4Def

/-!
# B2, part G: the excursion as a path on the line, and its first hit of `r`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams MoT.Anc

/-- The two-sided path `r - y` to the right and `r - z` to the left. -/
def two (r : ℝ) (p : HalfPath × HalfPath) : C(ℝ, ℝ) := ⟨fun x => r - p.1 x.toNNReal - p.2 (-x).toNNReal, by fun_prop⟩

theorem continuous_two (r : ℝ) : Continuous (two r) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (HalfPath × HalfPath) × ℝ => r - p.1.1 p.2.toNNReal - p.1.2 (-p.2).toNNReal
  fun_prop

/-- `R^{v,d}` as a point of the path space. -/
def cp (v d : ℝ) (b : Fin 3 → HalfPath) : HalfPath := ⟨condPos v d b, continuous_condPos v d b⟩

theorem toR_apply {f : ℝ → ℝ} (h : Continuous f) (x : ℝ) : toR f x = f x := by simp [toR, h]

theorem measurable_cp (v d : ℝ) : Measurable (cp v d) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (measurable_condPos v d).comp measurable_prodMk_right

theorem two_right {r : ℝ} {p : HalfPath × HalfPath} (h : p.2 0 = 0) {x : ℝ} (hx : 0 ≤ x) : two r p x = r - p.1 x.toNNReal := by
  show r - p.1 x.toNNReal - p.2 (-x).toNNReal = _
  rw [Real.toNNReal_of_nonpos (by linarith : -x ≤ 0), h, sub_zero]

theorem two_left {r : ℝ} {p : HalfPath × HalfPath} (h : p.1 0 = 0) {x : ℝ} (hx : x ≤ 0) : two r p x = r - p.2 (-x).toNNReal := by
  show r - p.1 x.toNNReal - p.2 (-x).toNNReal = _
  rw [Real.toNNReal_of_nonpos hx, h, sub_zero]

/-- The excursion is made of its halves. -/
theorem exc_eq {v c : ℝ} {b : TwoSided} {m : ℝ} (h1 : cp v c b.2.1 0 = 0) (h2 : cp v c b.2.2 0 = 0) :
    exc v c (b, m) = two m (cp v c b.2.2, cp v c b.2.1) := by
  funext x
  rcases le_or_gt 0 x with hx | hx
  · rw [two_right h1 hx, exc, hat, ite_eq_left hx]; exact (sub_eq_add_neg _ _).symm
  · rw [two_left h2 hx.le, exc, hat, ite_eq_right (not_le.2 hx)]; exact (sub_eq_add_neg _ _).symm

/-- A half path of the excursion: from zero, positive afterwards, with last visits. -/
structure GoodHalf (a : ℝ) (x : HalfPath) : Prop where
  zero : x 0 = 0
  pos : ∀ u : ℝ≥0, 0 < u → 0 < x u
  last : IsGreatest {t | x t = a} (Lev.lastVisit x a)

/-- **The first hit of `r`** is at minus the last visit of the left half to `a = m - r`, and there the excursion splits into the two parts `pt`. -/
theorem first_hit_path {m r : ℝ} {R₁ R₂ : HalfPath} (h1 : GoodHalf (m - r) R₁) (h2 : R₂ 0 = 0) :
    firstTime (two m (R₂, R₁)) r = -(Lev.lastVisit R₁ (m - r) : ℝ) ∧ IsLeast {x | two m (R₂, R₁) x = r} (firstTime (two m (R₂, R₁)) r) ∧
      ∀ x, two m (R₂, R₁) (firstTime (two m (R₂, R₁)) r + x) = two r (pt (m - r, R₁, R₂)) x := by
  set L := Lev.lastVisit R₁ (m - r) with hL
  have hLa : R₁ L = m - r := h1.last.1
  have hleast : IsLeast {x | two m (R₂, R₁) x = r} (-(L : ℝ)) := by
    constructor
    · show two m (R₂, R₁) (-(L : ℝ)) = r
      rw [two_left h2 (by simp), neg_neg, Real.toNNReal_coe]
      show m - R₁ L = r
      rw [hLa]; ring
    · intro x hx
      by_contra hlt
      have hlt : x < -(L : ℝ) := not_le.1 hlt
      have hL0 : (0 : ℝ) ≤ L := L.2
      have hx' : two m (R₂, R₁) x = r := hx
      rw [two_left h2 (by linarith)] at hx'
      have : (-x).toNNReal ∈ {t | R₁ t = m - r} := by
        show R₁ (-x).toNNReal = m - r
        have : m - R₁ (-x).toNNReal = r := hx'
        linarith
      have h3 : (-x).toNNReal ≤ L := h1.last.2 this
      have h4 := NNReal.coe_le_coe.2 h3
      rw [Real.coe_toNNReal _ (by linarith)] at h4
      linarith
  have hT : firstTime (two m (R₂, R₁)) r = -(L : ℝ) := hleast.csInf_eq
  rw [hT]
  refine ⟨rfl, hleast, fun x => ?_⟩
  have hz : (pt (m - r, R₁, R₂)).2 0 = 0 := by
    show R₁ (L + 0) - (m - r) = 0
    rw [add_zero, hLa, sub_self]
  have hy : (pt (m - r, R₁, R₂)).1 0 = 0 := by
    show R₁ (L - 0) + R₂ (0 - L) - (m - r) = 0
    rw [tsub_zero, hLa, tsub_eq_zero_of_le zero_le, h2]; ring
  rcases le_total 0 x with hx | hx
  · obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = x := ⟨⟨x, hx⟩, rfl⟩
    rw [two_right hz hx, Real.toNNReal_coe]
    show m - R₂ (-(L : ℝ) + u).toNNReal - R₁ (-(-(L : ℝ) + u)).toNNReal = r - (R₁ (L - u) + R₂ (u - L) - (m - r))
    have e1 : (-(L : ℝ) + u).toNNReal = u - L := by rw [NNReal.sub_def]; congr 1; ring
    have e2 : (-(-(L : ℝ) + u)).toNNReal = L - u := by rw [NNReal.sub_def]; congr 1; ring
    rw [e1, e2]; ring
  · obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, (u : ℝ) = -x := ⟨⟨-x, by linarith⟩, rfl⟩
    obtain rfl : x = -(u : ℝ) := by linarith
    rw [two_left hy hx, neg_neg, Real.toNNReal_coe, two_left h2 (by have := L.2; have := u.2; linarith)]
    show m - R₁ (-(-(L : ℝ) + -u)).toNNReal = r - (R₁ (L + u) - (m - r))
    have e : (-(-(L : ℝ) + -u)).toNNReal = L + u := by
      rw [show -(-(L : ℝ) + -u) = ((L + u : ℝ≥0) : ℝ) by push_cast; ring, Real.toNNReal_coe]
    rw [e]; ring

/-- Almost every half is good. -/
theorem ae_goodHalf {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : ∀ᵐ x ∂Lev.condPosLaw v c, ∀ a : ℝ, 0 < a → GoodHalf a x := by
  have ht := S04L1.ae_tendsto_atTop hv hc.le (le_refl (0 : ℝ))
  rw [condPosFrom_zero hv.le] at ht
  filter_upwards [ht, ae_condPosLaw hv hc.le] with x hx h0 a ha
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hx.eventually_gt_atTop a)
  obtain ⟨t, -, hta⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s) x.continuous.continuousOn
    ⟨by rw [h0.1]; exact ha.le, (hs s le_rfl).le⟩
  have hbd : BddAbove {t | x t = a} := ⟨s, fun u hu => by
    by_contra h
    exact absurd (hs u (not_le.1 h).le) (by rw [show x u = a from hu]; exact lt_irrefl a)⟩
  exact ⟨h0.1, h0.2, (isClosed_singleton.preimage x.continuous).csSup_mem ⟨t, hta⟩ hbd, fun u hu => le_csSup hbd hu⟩

end MoT.S04B2
