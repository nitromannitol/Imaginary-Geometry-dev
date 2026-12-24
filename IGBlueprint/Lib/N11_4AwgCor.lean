import IGBlueprint.Lib.N11_4AwgThn

/-!
# Node 11.4, the arrival gates: a chart is not thin beside a mark

`thin`: let `W` be a component over a set `O`, of the size `l` about the mark `β`; on one side of `W` the line lies over `A`, on the
other over `B`. If no small disc of the picture meets both `A` and `B`, except over `O`, then the derivative of the chart at the scale `l`
is bounded below. For if it were small, the tops of all half circles of this scale would lie over one tiny disc, and its test function would
vary by `1` on all half circles between two radii: they end over `A`, or over `B`, or they join the tops to `W`, and cannot do this over `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Awg

open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N14_1FinTrcRom (ratio hit)
open Lib.N11_4Rga (mem_cl im_cl)

/-- The half circles between two radii do not all join a tiny disc to the outside of a disc. -/
theorem vary {Ψ : SphereMap} (h : Zp Ψ) {u : ℂ → ℝ} {E v η : ℝ} (hu : Tfn u E) {q : ℂ} (h1 : ∀ z, ‖z - q‖ ≤ v → u z = 1)
    (h0 : ∀ z, η ≤ ‖z - q‖ → u z = 0) {c : ℝ} {r₁ r₂ : ℝ} (hr : 0 < r₁) (hrr : r₁ < r₂)
    (hin : ∀ r ∈ Ioo r₁ r₂, ∃ w y : ℂ, 0 ≤ w.im ∧ ‖w - c‖ = r ∧ Ψ (pt w) = pt y ∧ ‖y - q‖ ≤ v)
    (hout : ∀ r ∈ Ioo r₁ r₂, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w - c‖ = r ∧ ∀ y : ℂ, Ψ (pt w) = pt y → η ≤ ‖y - q‖) :
    Real.log (r₂ / r₁) ≤ 2 * π * E := by
  refine ratio h hu (c := (c : ℂ)) (by simp) hr hrr (c₀ := 1) (c₁ := 0) (by norm_num) (fun r hr => ?_) fun r hr => ?_
  · obtain ⟨w, y, hw, hwr, e, hy⟩ := hin r hr
    exact ⟨w, by rw [e]; exact h1 y hy, hw, hwr⟩
  · obtain ⟨w, hw, hwr, hy⟩ := hout r hr
    refine ⟨w, ?_, hw, hwr⟩
    generalize Ψ (pt w) = p at hy
    induction p using OnePoint.rec with
    | infty => rfl
    | coe y => exact h0 y (hy y rfl)

/-- `W` is a component over `O` of the size `l` about `β`. -/
structure Cmp (Ψ : SphereMap) (O : Set Sph) (β l : ℝ) (W : Set Sph) : Prop where
  conn : IsPreconnected W
  up : W ⊆ closure half
  mark : pt (β : ℂ) ∈ W
  far : ∃ m : ℂ, pt m ∈ W ∧ ‖m - β‖ = l
  size : ∀ w : ℂ, pt w ∈ W → ‖w - β‖ ≤ l
  max : ∀ D : Set Sph, IsPreconnected D → D ⊆ closure half → (D ∩ W).Nonempty → Ψ '' D ⊆ O → D ⊆ W

/-- An interval of the line of the relative length `κ` at the scale `l`, over `A`. -/
def Over (Ψ : SphereMap) (A : Set Sph) (β l κ : ℝ) : Prop :=
  ∃ x σ : ℝ, |x| ≤ 1 ∧ |σ| = 1 ∧ ∀ t ∈ Ioo 0 κ, Ψ (realPt (β + l * (x + σ * t))) ∈ A

/-- No small disc about `w` meets both `A` and `B`, except over `O`. -/
def Tri (A B O : Set Sph) (η : ℝ) (w : ℂ) : Prop :=
  (∀ z : ℂ, ‖z - w‖ < η → 0 ≤ z.im → pt z ∈ O) ∨ (∀ z : ℂ, ‖z - w‖ < η → pt z ∉ A) ∨ ∀ z : ℂ, ‖z - w‖ < η → pt z ∉ B

theorem line_norm {β l a r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    ‖((β : ℂ) + l * ((a : ℂ) + r * I)) - ((β + l * a : ℝ) : ℂ)‖ = l * r := by
  have : ((β : ℂ) + l * ((a : ℂ) + r * I)) - ((β + l * a : ℝ) : ℂ) = ((l * r : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]

theorem thin {η κ m R : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hm : 0 < m) : ∃ ε > (0 : ℝ), ∀ (Ψ : SphereMap), Zp Ψ →
    ∀ (A B O W : Set Sph) (β l : ℝ) (q : ℂ), 0 < l → m ≤ q.im → ‖q‖ ≤ R → Tri A B O η (localCoord Ψ (β + l * q)) →
      Over Ψ A β l κ → Over Ψ B β l κ → Cmp Ψ O β l W → ε ≤ ‖deriv (localCoord Ψ) (β + l * q)‖ * l := by
  set g : ℝ := min (Real.log (1 + κ)) (Real.log (Real.sqrt 5 / 2)) with hg
  have h5 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hg0 : 0 < g := lt_min (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
  have hπ := Real.pi_pos
  obtain ⟨v, hv0, hvη, hu⟩ := log_fn hη (show 0 < g / (4 * π) by positivity)
  obtain ⟨ε, hε, hsm⟩ := small_image (lt_min hm one_pos) (lt_max_of_lt_right (show (0 : ℝ) < 6 by norm_num) : 0 < max R 6) hv0
  refine ⟨ε, hε, fun Ψ h A B O W β l q hl hq hqR ht hA hB hW => not_lt.1 fun hs => ?_⟩
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have him : ∀ w : ℂ, 0 < ((β : ℂ) + (l : ℂ) * w).im ↔ 0 < w.im := fun w => by
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_pos_iff_of_pos_left hl
  have hinj : InjOn (localCoord Ψ) {z : ℂ | 0 < z.im} := fun z hz w hw e => by
    have h1 : Ψ (pt z) = Ψ (pt w) := by rw [h.pt_eq hz, h.pt_eq hw, e]
    exact OnePoint.coe_injective (h.injh ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)
  set f : ℂ → ℂ := fun w => localCoord Ψ (β + l * w) with hf
  have hfd : ∀ w : ℂ, 0 < w.im → HasDerivAt f (deriv (localCoord Ψ) (β + l * w) * l) w := fun w hw => by
    have h1 := (h.diff.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds ((him w).2 hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (β : ℂ) + (l : ℂ) * w) (l : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (l : ℂ)).const_add (β : ℂ)
    exact h1.comp w h2
  have hq0 : 0 < q.im := hm.trans_le hq
  have key := hsm f (fun w hw => (hfd w hw).differentiableAt.differentiableWithinAt)
    (fun x hx y hy e => mul_left_cancel₀ hlc (add_left_cancel (hinj ((him x).2 hx) ((him y).2 hy) e)))
    (fun w hw e => by
      have h1 : 0 < (localCoord Ψ (β + l * w)).im := R11w.Rom.coord_maps h ((him w).2 hw)
      rw [show localCoord Ψ (β + l * w) = 0 from e, zero_im] at h1
      exact lt_irrefl _ h1) q ((min_le_left _ _).trans hq) (hqR.trans (le_max_left _ _))
    (by rw [(hfd q hq0).deriv, norm_mul, norm_real, Real.norm_of_nonneg hl.le]; exact hs)
  obtain ⟨u, E, hE, hEe, h1, h0⟩ := hu (f q)
  have hEg : 2 * π * E < g := by
    calc 2 * π * E ≤ 2 * π * (g / (4 * π)) := by gcongr
      _ = g / 2 := by field_simp; ring
      _ < g := by linarith
  -- the tops of the half circles
  have top : ∀ a r : ℝ, |a| ≤ 2 → 1 ≤ r → r ≤ 4 → ∃ y : ℂ, 0 ≤ ((β : ℂ) + l * ((a : ℂ) + r * I)).im ∧
      ‖((β : ℂ) + l * ((a : ℂ) + r * I)) - ((β + l * a : ℝ) : ℂ)‖ = l * r ∧
      Ψ (pt ((β : ℂ) + l * ((a : ℂ) + r * I))) = pt y ∧ ‖y - f q‖ ≤ v := by
    intro a r ha hr hr'
    have e : ((a : ℂ) + r * I).im = r := by simp
    have h2 : 0 < ((β : ℂ) + l * ((a : ℂ) + r * I)).im := (him _).2 (by rw [e]; linarith)
    refine ⟨f ((a : ℂ) + r * I), h2.le, line_norm hl (by linarith), h.pt_eq h2, key _ ?_ ?_⟩
    · rw [e]; exact (min_le_right _ _).trans hr
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ r)]
      exact (by linarith : |a| + r ≤ 6).trans (le_max_right _ _)
  have scale : ∀ {r₁ r₂ r : ℝ}, r ∈ Ioo (l * r₁) (l * r₂) → ∃ r', r = l * r' ∧ r₁ < r' ∧ r' < r₂ := fun {r₁ r₂ r} hr =>
    ⟨r / l, by field_simp, by rw [lt_div_iff₀ hl]; linarith [hr.1], by rw [div_lt_iff₀ hl]; linarith [hr.2]⟩
  -- a line over a set which the disc does not meet
  have side : ∀ S : Set Sph, (∀ z : ℂ, ‖z - f q‖ < η → pt z ∉ S) → Over Ψ S β l κ → False := by
    rintro S hS ⟨x, σ, hx, hσ, hxS⟩
    have h6 : |x - σ| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have h7 := vary h hE h1 h0 (c := β + l * (x - σ)) (r₁ := l * 1) (r₂ := l * (1 + κ)) (by linarith) (by nlinarith)
      (fun r hr => by
        obtain ⟨r', rfl, h8, h9⟩ := scale hr
        obtain ⟨y, y1, y2, y3, y4⟩ := top (x - σ) r' h6 h8.le (by linarith)
        exact ⟨_, y, y1, y2, y3, y4⟩)
      (fun r hr => by
        obtain ⟨r', rfl, h8, h9⟩ := scale hr
        have h10 := hxS (r' - 1) ⟨by linarith, by linarith⟩
        refine ⟨((β + l * (x + σ * (r' - 1)) : ℝ) : ℂ), by simp, ?_, fun y hy => not_lt.1 fun k => ?_⟩
        · rw [← ofReal_sub, norm_real, Real.norm_eq_abs, show β + l * (x + σ * (r' - 1)) - (β + l * (x - σ)) = l * r' * σ by ring,
            abs_mul, hσ, mul_one, abs_of_pos (by nlinarith)]
        · exact hS y k (hy ▸ h10))
    rw [mul_div_mul_left _ _ hl.ne', div_one] at h7
    linarith [min_le_left (Real.log (1 + κ)) (Real.log (Real.sqrt 5 / 2))]
  rcases ht with ht | ht | ht
  · -- over `O`: the half circles join the tops to `W`
    obtain ⟨n, hn, hnl⟩ := hW.far
    obtain ⟨a, ha, hna⟩ : ∃ a : ℝ, |a| = 2 ∧ l * Real.sqrt 5 ≤ ‖n - ((β + l * a : ℝ) : ℂ)‖ := by
      have hsq : ∀ a : ℝ, |a| = 2 → a * (n.re - β) ≤ 0 → l * Real.sqrt 5 ≤ ‖n - ((β + l * a : ℝ) : ℂ)‖ := fun a ha h8 => by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        have e1 : ‖n - β‖ ^ 2 = (n.re - β) ^ 2 + n.im ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]; ring
        have e2 : ‖n - ((β + l * a : ℝ) : ℂ)‖ ^ 2 = (n.re - (β + l * a)) ^ 2 + n.im ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]; ring
        rw [hnl] at e1
        have ha2 : a ^ 2 = 4 := by rw [← sq_abs, ha]; norm_num
        rw [e2, mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [mul_nonneg hl.le (neg_nonneg.2 h8)]
      rcases le_total (n.re - β) 0 with h8 | h8
      · exact ⟨2, by norm_num, hsq 2 (by norm_num) (by linarith)⟩
      · exact ⟨-2, by norm_num, hsq (-2) (by norm_num) (by linarith)⟩
    have hs3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hβc : ‖(β : ℂ) - ((β + l * a : ℝ) : ℂ)‖ = l * 2 := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, show β - (β + l * a) = -(l * a) by ring, abs_neg, abs_mul, ha, abs_of_pos hl]
    have h7 := vary h hE h1 h0 (c := β + l * a) (r₁ := l * 2) (r₂ := l * Real.sqrt 5) (by linarith) (by nlinarith)
      (fun r hr => by
        obtain ⟨r', rfl, h8, h9⟩ := scale hr
        obtain ⟨y, y1, y2, y3, y4⟩ := top a r' ha.le (by linarith) (by linarith)
        exact ⟨_, y, y1, y2, y3, y4⟩)
      (fun r hr => by
        by_contra! hno
        obtain ⟨r', rfl, h8, h9⟩ := scale hr
        obtain ⟨D, D1, D2, D3, D4⟩ := arc_conn (β + l * a) (l * r') (by nlinarith)
        obtain ⟨w, w1, w2, w3⟩ := hit (c := ((β + l * a : ℝ) : ℂ)) hW.conn hW.up hW.mark (r := l * r') (by rw [hβc]; exact hr.1)
          (Or.inr ⟨n, hn, hr.2.trans_le hna⟩)
        have hDW := hW.max D D1 D2 ⟨pt w, D3 w w2 w3, w1⟩ (by
          rintro _ ⟨p, hp, rfl⟩
          obtain ⟨w', rfl, w4, w5⟩ := D4 p hp
          obtain ⟨y, e, hy⟩ := hno w' w4 w5
          have h10 : Ψ (pt w') ∈ closure half := h.up.closure_of_continuousOn h.cont (mem_cl w4)
          rw [e] at h10 ⊢
          exact ht y hy (im_cl h10))
        obtain ⟨y, y1, y2, -, -⟩ := top a r' ha.le (by linarith) (by linarith)
        have h11 := hW.size _ (hDW (D3 _ y1 y2))
        rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hl.le] at h11
        have h12 : ‖(a : ℂ) + r' * I‖ ≤ 1 := le_of_mul_le_mul_left (by rwa [mul_one]) hl
        have h13 := (abs_im_le_norm ((a : ℂ) + r' * I)).trans h12
        have e : ((a : ℂ) + r' * I).im = r' := by simp
        rw [e] at h13
        linarith [le_abs_self r'])
    rw [mul_div_mul_left _ _ hl.ne'] at h7
    linarith [min_le_right (Real.log (1 + κ)) (Real.log (Real.sqrt 5 / 2))]
  · exact side A ht hA
  · exact side B ht hB

end IGBlueprint.Lib.N11_4Awg
