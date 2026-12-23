import IGBlueprint.Lib.N37_4FinHtsSid
import IGBlueprint.Lib.N37_4FinLawMeaF

/-!
# Node 37.4, heights at a tip: the two banks of a view at the tip

`TipBk`: a view whose banks run back along the ray `e` from the fresh time `T`. `TipBk.right`, `TipBk.left`: the transition map to the chart
of the time `T` sends the right bank between the tip and the force, and the left bank between the force and the tip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis inv_exp inv_tip)

variable {e : PlaneRay} {T s₀ t₀ w : ℝ} {R L : ℝ → ℝ} {v : SlitView} {g : ℝ → ℝ}

/-- The banks of the view run back along the ray from the time `T`. -/
structure TipBk (e : PlaneRay) (T : ℝ) (v : SlitView) : Prop where
  ln : Ln e
  fresh : ∀ u < T, e.η u ≠ e.η T
  op : IsOpen v.I
  oc : OrdConnected v.I
  z0 : (0 : ℝ) ∈ v.I
  tip : v.f (realPt 0) = pt (e.η T)
  bank : ∀ x ∈ v.I, x ≠ 0 → v.f (realPt x) = pt 0 ∨ ∃ ρ ≤ T, v.f (realPt x) = pt (e.η ρ) ∧
    (fun t : ℝ => v.f (realPt (t * x))) '' Icc 0 1 = (fun r => pt (e.η r)) '' Icc ρ T

/-- The point of the trace at a real point of the chart. -/
theorem inv_real (h : Ln e) {y r : ℝ} {k : ℤ} (hv : Vis e T (y : ℂ)) (hP : Psi e T (y : ℂ) = deck k (e.tipLog r)) : e.inv T (cpt y) = pt (e.η r) := by
  have h1 := inv_exp h.fine.gen hv
  rw [cexp_cpt, hP, N29_5Fin.exp_deck, h.fine.exp] at h1
  exact h1

namespace Bks
variable (B : Bks e T s₀ t₀ w R L)
include B

theorem at_right (h : Ln e) {y : ℝ} (hy : y ∈ Ioo (-e.U T) w) : e.inv T (cpt y) = pt (e.η (R y)) := by
  obtain ⟨h1, h2⟩ := B.Rv y hy
  exact inv_real (k := 0) h h1 (by rw [h2]; simp [deck])

theorem at_left (h : Ln e) {y : ℝ} (hy : y ∈ Ioo w (-e.U T + 2 * π)) : e.inv T (cpt y) = pt (e.η (L y)) := by
  obtain ⟨h1, h2⟩ := B.Lv y hy
  exact inv_real h h1 h2

omit B in
theorem at_tip (h : Ln e) : e.inv T (cpt (-e.U T)) = pt (e.η T) := inv_tip h.fine.gen T

omit B in
theorem contact (h : Ln e) (La : Lst e T s₀ t₀) (h0 : 0 < s₀) : 0 < t₀ ∧ e.η (lt s₀) = e.η (lt t₀) ∧ lt s₀ ≠ lt t₀ := by
  have ht : 0 < t₀ := La.t0.1.lt_of_ne' fun h1 => h0.ne' ((La.zero_iff h).2 h1)
  have h1 := La.hit
  rw [lineArc_mid ⟨h0, La.s0.2⟩, lineArc_mid ⟨ht, La.t0.2⟩] at h1
  have h2 : e.tipLog (lt s₀) = deck 1 (e.tipLog (lt t₀)) := pk_injective h1
  refine ⟨ht, by rw [← h.fine.exp, ← h.fine.exp, h2]; exact N29_5Fin.exp_deck 1 _, fun h3 => ?_⟩
  rw [h3] at h2; exact deck_ne _ h2.symm

theorem at_force (h : Ln e) (h0 : 0 < s₀) : e.inv T (cpt w) = pt (e.η (lt s₀)) := inv_real h (B.f1 h0).1 (B.f1 h0).2

end Bks

theorem inv_shift (e : PlaneRay) (T y : ℝ) : e.inv T (cpt (y + 2 * π)) = e.inv T (cpt y) := by
  have := cpt_period y 1
  simp only [Int.cast_one, mul_one] at this
  rw [this]

/-- A value of an increasing function on the interval of the view. -/
theorem TipBk.ivt (V : TipBk e T v) (gc : ContinuousOn g v.I) {a b y : ℝ} (ha : a ∈ v.I) (hb : b ∈ v.I) (hab : a ≤ b)
    (hy : y ∈ Icc (g a) (g b)) : ∃ x ∈ Icc a b, g x = y := by
  have h1 : Icc a b ⊆ v.I := V.oc.out ha hb
  exact intermediate_value_Icc hab (gc.mono h1) hy

/-- **The right bank stays before the force.** -/
theorem TipBk.right (V : TipBk e T v) (La : Lst e T s₀ t₀) (B : Bks e T s₀ t₀ w R L) (gm : StrictMonoOn g v.I) (gc : ContinuousOn g v.I)
    (g0 : g 0 = -e.U T) (gv : ∀ x ∈ v.I, e.inv T (cpt (g x)) = v.f (realPt x)) : ∀ x ∈ v.I, 0 < x → g x ∈ Ioo (-e.U T) w := by
  have h := V.ln
  intro x hx hx0
  have h1 : -e.U T < g x := g0 ▸ gm V.z0 hx hx0
  refine ⟨h1, ?_⟩
  by_contra! hw
  obtain ⟨x₀, hx₀, e0⟩ := V.ivt gc V.z0 hx hx0.le (y := w) ⟨by rw [g0]; exact B.v1.le, hw⟩
  have hx₀I : x₀ ∈ v.I := V.oc.out V.z0 hx hx₀
  have hx₀0 : 0 < x₀ := hx₀.1.lt_of_ne fun h0 => by rw [← h0, g0] at e0; exact B.v1.ne e0
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 V.op x₀ hx₀I
  have hx' : x₀ + δ / 2 ∈ v.I := hδI (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have h2 : w < g (x₀ + δ / 2) := e0 ▸ gm hx₀I hx' (by linarith)
  -- a point after the force
  obtain ⟨y₁, hy₁, hy₁', hna⟩ : ∃ y₁, y₁ ∈ Ioo w (-e.U T + 2 * π) ∧ y₁ < g (x₀ + δ / 2) ∧ L y₁ ≠ lt t₀ := by
    obtain ⟨y₂, h3, h4⟩ := exists_between (lt_min h2 B.v2)
    obtain ⟨y₃, h5, h6⟩ := exists_between h3
    have m2 : y₂ ∈ Ioo w (-e.U T + 2 * π) := ⟨h3, h4.trans_le (min_le_right _ _)⟩
    have m3 : y₃ ∈ Ioo w (-e.U T + 2 * π) := ⟨h5, h6.trans m2.2⟩
    by_cases h7 : L y₂ = lt t₀
    · exact ⟨y₃, m3, h6.trans (h4.trans_le (min_le_left _ _)), fun h8 => (B.Lm m3 m2 h6).ne (h8.trans h7.symm)⟩
    · exact ⟨y₂, m2, h4.trans_le (min_le_left _ _), h7⟩
  obtain ⟨x₁, hx₁, e1⟩ := V.ivt gc hx₀I hx' (by linarith) (y := y₁) ⟨by rw [e0]; exact hy₁.1.le, hy₁'.le⟩
  have hx₁I : x₁ ∈ v.I := V.oc.out hx₀I hx' hx₁
  have hx₁0 : 0 < x₁ := hx₀0.trans_le hx₁.1
  have hval : v.f (realPt x₁) = pt (e.η (L y₁)) := by rw [← gv x₁ hx₁I, e1]; exact B.at_left h hy₁
  have hLi : L y₁ ∈ L '' Ioo w (-e.U T + 2 * π) := mem_image_of_mem _ hy₁
  rw [B.Li] at hLi
  rcases V.bank x₁ hx₁I hx₁0.ne' with h3 | ⟨ρ, hρ, h3, h4⟩
  · rw [hval] at h3; exact h.fine.ne _ (OnePoint.coe_injective h3)
  have hforce : e.inv T (cpt w) ∈ (fun r => pt (e.η r)) '' Icc ρ T := by
    rw [← h4]
    refine ⟨x₀ / x₁, ⟨div_nonneg hx₀0.le hx₁0.le, (div_le_one hx₁0).2 hx₁.1⟩, ?_⟩
    simp only
    rw [div_mul_cancel₀ _ hx₁0.ne', ← gv x₀ hx₀I, e0]
  rcases La.s0.1.eq_or_lt with h0 | h0
  · rw [B.f0 h0.symm] at hforce
    obtain ⟨r, -, h5⟩ := hforce
    exact h.fine.ne r (OnePoint.coe_injective h5)
  obtain ⟨ht0, hζ, hne⟩ := Bks.contact h La h0
  rw [B.at_force h h0] at hforce
  refine no_pass h La (a := lt t₀) (b := lt s₀) (κ := L y₁) (ρ := ρ) (Or.inr ⟨rfl, rfl⟩) (La.tt ht0) hne.symm hζ.symm (hLi.1 h0) hLi.2.le
    (B.Ll y₁ hy₁) hna hρ (OnePoint.coe_injective (h3.symm.trans hval)) ?_ ?_
  · obtain ⟨r, hr, h5⟩ := hforce
    exact ⟨r, hr, by rw [← hζ]; exact OnePoint.coe_injective h5⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h5 : pt (e.η r) ∈ (fun t : ℝ => v.f (realPt (t * x₁))) '' Icc 0 1 := by rw [h4]; exact ⟨r, hr, rfl⟩
    obtain ⟨t, ht, h6⟩ := h5
    have m1 : t * x₁ ∈ Icc 0 x₁ := ⟨mul_nonneg ht.1 hx₁0.le, by nlinarith [ht.2]⟩
    have m2 : t * x₁ ∈ v.I := V.oc.out V.z0 hx₁I m1
    simp only at h6
    rw [← gv _ m2] at h6
    have b1 : -e.U T ≤ g (t * x₁) := g0 ▸ gm.monotoneOn V.z0 m2 m1.1
    have b2 : g (t * x₁) ≤ y₁ := e1 ▸ gm.monotoneOn m2 hx₁I m1.2
    rcases b1.eq_or_lt with b3 | b3
    · rw [← b3, Bks.at_tip h] at h6
      exact Or.inl ⟨T, ⟨La.tt ht0, le_rfl⟩, OnePoint.coe_injective h6⟩
    rcases lt_trichotomy (g (t * x₁)) w with b4 | b4 | b4
    · rw [B.at_right h ⟨b3, b4⟩] at h6
      have h7 : R (g (t * x₁)) ∈ R '' Ioo (-e.U T) w := mem_image_of_mem _ ⟨b3, b4⟩
      rw [B.Ri] at h7
      exact Or.inl ⟨_, ⟨(h7.1 ht0).le, h7.2.le⟩, OnePoint.coe_injective h6⟩
    · rw [b4, B.at_force h h0, hζ] at h6
      exact Or.inl ⟨_, ⟨le_rfl, La.tt ht0⟩, OnePoint.coe_injective h6⟩
    · have m3 : g (t * x₁) ∈ Ioo w (-e.U T + 2 * π) := ⟨b4, b2.trans_lt hy₁.2⟩
      rw [B.at_left h m3] at h6
      have h7 : L (g (t * x₁)) ∈ L '' Ioo w (-e.U T + 2 * π) := mem_image_of_mem _ m3
      rw [B.Li] at h7
      exact Or.inr ⟨_, ⟨h7.1 h0, B.Lm.monotoneOn m3 hy₁ b2⟩, OnePoint.coe_injective h6⟩

/-- **The left bank stays after the force.** -/
theorem TipBk.left (V : TipBk e T v) (La : Lst e T s₀ t₀) (B : Bks e T s₀ t₀ w R L) (gm : StrictMonoOn g v.I) (gc : ContinuousOn g v.I)
    (g0 : g 0 = -e.U T) (gv : ∀ x ∈ v.I, e.inv T (cpt (g x)) = v.f (realPt x)) : ∀ x ∈ v.I, x < 0 → g x ∈ Ioo (w - 2 * π) (-e.U T) := by
  have h := V.ln
  intro x hx hx0
  have h1 : g x < -e.U T := g0 ▸ gm hx V.z0 hx0
  refine ⟨?_, h1⟩
  by_contra! hw
  obtain ⟨x₀, hx₀, e0⟩ := V.ivt gc hx V.z0 hx0.le (y := w - 2 * π) ⟨hw, by rw [g0]; linarith [B.v2]⟩
  have hx₀I : x₀ ∈ v.I := V.oc.out hx V.z0 hx₀
  have hx₀0 : x₀ < 0 := hx₀.2.lt_of_ne fun h0 => by rw [h0, g0] at e0; linarith [B.v2]
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 V.op x₀ hx₀I
  have hx' : x₀ - δ / 2 ∈ v.I := hδI (by rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have h2 : g (x₀ - δ / 2) < w - 2 * π := e0 ▸ gm hx' hx₀I (by linarith)
  -- a point before the force
  obtain ⟨y₁, hy₁, hy₁', hna⟩ : ∃ y₁, y₁ + 2 * π ∈ Ioo (-e.U T) w ∧ g (x₀ - δ / 2) < y₁ ∧ R (y₁ + 2 * π) ≠ lt s₀ := by
    obtain ⟨y₂, h3, h4⟩ := exists_between (max_lt h2 (show -e.U T - 2 * π < w - 2 * π by linarith [B.v1]))
    obtain ⟨y₃, h5, h6⟩ := exists_between h4
    have m2 : y₂ + 2 * π ∈ Ioo (-e.U T) w := ⟨by linarith [(le_max_right (g (x₀ - δ / 2)) (-e.U T - 2 * π)).trans_lt h3], by linarith⟩
    have m3 : y₃ + 2 * π ∈ Ioo (-e.U T) w := ⟨by linarith [m2.1], by linarith⟩
    by_cases h7 : R (y₂ + 2 * π) = lt s₀
    · exact ⟨y₃, m3, ((le_max_left _ _).trans_lt h3).trans h5, fun h8 => (B.Rm m2 m3 (by linarith)).ne (h8.trans h7.symm)⟩
    · exact ⟨y₂, m2, (le_max_left _ _).trans_lt h3, h7⟩
  obtain ⟨x₁, hx₁, e1⟩ := V.ivt gc hx' hx₀I (by linarith) (y := y₁) ⟨hy₁'.le, by rw [e0]; linarith [hy₁.2]⟩
  have hx₁I : x₁ ∈ v.I := V.oc.out hx' hx₀I hx₁
  have hx₁0 : x₁ < 0 := hx₁.2.trans_lt hx₀0
  have hval : v.f (realPt x₁) = pt (e.η (R (y₁ + 2 * π))) := by rw [← gv x₁ hx₁I, e1, ← inv_shift]; exact B.at_right h hy₁
  have hRi : R (y₁ + 2 * π) ∈ R '' Ioo (-e.U T) w := mem_image_of_mem _ hy₁
  rw [B.Ri] at hRi
  rcases V.bank x₁ hx₁I hx₁0.ne with h3 | ⟨ρ, hρ, h3, h4⟩
  · rw [hval] at h3; exact h.fine.ne _ (OnePoint.coe_injective h3)
  have hforce : e.inv T (cpt w) ∈ (fun r => pt (e.η r)) '' Icc ρ T := by
    rw [← h4]
    refine ⟨x₀ / x₁, ⟨div_nonneg_of_nonpos hx₀0.le hx₁0.le, (div_le_one_of_neg hx₁0).2 hx₁.2⟩, ?_⟩
    simp only
    rw [div_mul_cancel₀ _ hx₁0.ne, ← gv x₀ hx₀I, e0, ← inv_shift, sub_add_cancel]
  rcases La.s0.1.eq_or_lt with h0 | h0
  · rw [B.f0 h0.symm] at hforce
    obtain ⟨r, -, h5⟩ := hforce
    exact h.fine.ne r (OnePoint.coe_injective h5)
  obtain ⟨ht0, hζ, hne⟩ := Bks.contact h La h0
  rw [B.at_force h h0] at hforce
  refine no_pass h La (a := lt s₀) (b := lt t₀) (κ := R (y₁ + 2 * π)) (ρ := ρ) (Or.inl ⟨rfl, rfl⟩) (La.st h0) hne hζ (hRi.1 ht0) hRi.2.le
    (B.Rl _ hy₁) hna hρ (OnePoint.coe_injective (h3.symm.trans hval)) ?_ ?_
  · obtain ⟨r, hr, h5⟩ := hforce
    exact ⟨r, hr, OnePoint.coe_injective h5⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h5 : pt (e.η r) ∈ (fun t : ℝ => v.f (realPt (t * x₁))) '' Icc 0 1 := by rw [h4]; exact ⟨r, hr, rfl⟩
    obtain ⟨t, ht, h6⟩ := h5
    have m1 : t * x₁ ∈ Icc x₁ 0 := ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    have m2 : t * x₁ ∈ v.I := V.oc.out hx₁I V.z0 m1
    simp only at h6
    rw [← gv _ m2] at h6
    have b1 : g (t * x₁) ≤ -e.U T := g0 ▸ gm.monotoneOn m2 V.z0 m1.2
    have b2 : y₁ ≤ g (t * x₁) := e1 ▸ gm.monotoneOn hx₁I m2 m1.1
    rcases b1.eq_or_lt with b3 | b3
    · rw [b3, Bks.at_tip h] at h6
      exact Or.inl ⟨T, ⟨La.st h0, le_rfl⟩, OnePoint.coe_injective h6⟩
    rw [← inv_shift] at h6
    rcases lt_trichotomy (g (t * x₁) + 2 * π) w with b4 | b4 | b4
    · have m3 : g (t * x₁) + 2 * π ∈ Ioo (-e.U T) w := ⟨by linarith [hy₁.1], b4⟩
      rw [B.at_right h m3] at h6
      have h7 : R (g (t * x₁) + 2 * π) ∈ R '' Ioo (-e.U T) w := mem_image_of_mem _ m3
      rw [B.Ri] at h7
      exact Or.inr ⟨_, ⟨h7.1 ht0, B.Rm.antitoneOn hy₁ m3 (by linarith)⟩, OnePoint.coe_injective h6⟩
    · rw [b4, B.at_force h h0] at h6
      exact Or.inl ⟨_, ⟨le_rfl, La.st h0⟩, OnePoint.coe_injective h6⟩
    · have m3 : g (t * x₁) + 2 * π ∈ Ioo w (-e.U T + 2 * π) := ⟨b4, by linarith⟩
      rw [B.at_left h m3] at h6
      have h7 : L (g (t * x₁) + 2 * π) ∈ L '' Ioo w (-e.U T + 2 * π) := mem_image_of_mem _ m3
      rw [B.Li] at h7
      exact Or.inl ⟨_, ⟨(h7.1 h0).le, h7.2.le⟩, OnePoint.coe_injective h6⟩

end IGBlueprint.Lib.N37_4Fin
