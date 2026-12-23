import IGBlueprint.Lib.N53_2FinCut
import IGBlueprint.Lib.N48_6FinRea

/-!
# Node 53.2: the foot of the past on one wall

The path `S` runs through the lenses; `l` is one of them, and its chord is stopped at the time `τ`. `foot_wall`: on a wall `f`, seen from the side `s` of the
chord, the past of the path is the part of the wall from the foot `y₀` on. The foot is the image of the extreme real point of the cut, and the points of
the wall shortly before the foot are images of real points beyond the edge of the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk lineArc_injOn)
open IGBlueprint.Lib.N48_2Fin (Fc)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}
  {l : Lens} {P : ℝ → ℝ} {s : Side} {τ W₀ : ℝ}

theorem ss (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc]; cases s <;> simp [Side.sign]

theorem real_cl (x : ℝ) : realPt x ∈ closure half := N59_2Fin.pt_mem_closure (z := (x : ℂ)) (by simp)

/-- The chart of the chord is one to one on the closed half-plane. -/
theorem D_inj (hv : l.valid) {x y : Sph} (hx : x ∈ closure half) (hy : y ∈ closure half)
    (e : l.chart (exchange x) = l.chart (exchange y)) : x = y := by
  have h1 := hv.2.2.2.1.injOn (exch_closure hx) (exch_closure hy) e
  rw [← N3_2.exchange_exchange x, h1, N3_2.exchange_exchange]

section
variable (H : Run a c T B φ S) (W : Wal a c T f Z u w) (hl : l ∈ T)
  (hb : ∀ x : ℝ, 0 < s.sign * x → ∃ y ∈ Ioo (u l) (w l), l.chart (exchange (realPt x)) = pt (lineArc f y))
include H W hl

omit H in
theorem uw_I {y : ℝ} (hy : y ∈ Ioo (u l) (w l)) : y ∈ Icc (0 : ℝ) 1 :=
  ⟨(W.Zs (W.uZ l hl)).1.trans hy.1.le, hy.2.le.trans (W.Zs (W.wZ l hl)).2⟩

theorem inv_of {x b : ℝ} (hb0 : b ≠ 0) {y : ℝ} (e : l.chart (realPt x) = pt (lineArc f y)) (e' : l.chart (exchange (realPt b)) = pt (lineArc f y)) :
    x = -b⁻¹ := by
  rw [N9_4Fin.exch_real hb0] at e'
  have h1 := (H.inc l hl).1.2.2.2.1.injOn (real_cl x) (real_cl _) (e.trans e'.symm)
  exact Complex.ofReal_injective (OnePoint.coe_injective h1)

/-- **The order.** Points nearer to the exit are images of smaller points. -/
theorem ord_lt {y y' b b' : ℝ} (hy : u l < y) (hyy : y < y') (hy' : y' < w l) (h1 : 0 < s.sign * b) (h2 : 0 < s.sign * b')
    (e1 : l.chart (exchange (realPt b)) = pt (lineArc f y)) (e2 : l.chart (exchange (realPt b')) = pt (lineArc f y')) :
    s.sign * b' < s.sign * b := by
  obtain ⟨x, x', hx, e3, e4⟩ := W.par l hl y y' hy hyy hy'
  have hb0 : b ≠ 0 := fun e => by rw [e, mul_zero] at h1; exact lt_irrefl _ h1
  have hb0' : b' ≠ 0 := fun e => by rw [e, mul_zero] at h2; exact lt_irrefl _ h2
  have h3 := inv_of H W hl hb0 e3 e1
  have h4 := inv_of H W hl hb0' e4 e2
  have h5 : b = -x⁻¹ := by rw [h3, inv_neg, neg_neg, inv_inv]
  have h6 : b' = -x'⁻¹ := by rw [h4, inv_neg, neg_neg, inv_inv]
  cases s <;> simp only [Side.sign] at h1 h2 ⊢
  · rcases hx with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · have := (inv_lt_inv₀ (h7.trans h8) h7).2 h8
      rw [h5, h6]; linarith
    · have := inv_lt_zero.2 h8
      rw [h5] at h1; linarith
  · rcases hx with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · have := inv_pos.2 h7
      rw [h5] at h1; linarith
    · have := (inv_lt_inv_of_neg h8 (h7.trans h8)).2 h7
      rw [h5, h6]; linarith

include hb in
/-- Each point of the wall between entry and exit is an image. -/
theorem bk {y : ℝ} (hy : y ∈ Ioo (u l) (w l)) : ∃ b : ℝ, 0 < s.sign * b ∧ l.chart (exchange (realPt b)) = pt (lineArc f y) := by
  have h1 : 0 < s.sign * (s.sign * 1) := by rw [ss]; exact one_pos
  obtain ⟨y₂, hy₂, e2⟩ := hb _ h1
  have hb0 : s.sign * 1 ≠ 0 := by cases s <;> simp [Side.sign]
  have key : ∀ x : ℝ, x ≠ 0 → l.chart (realPt x) = pt (lineArc f y) → 0 < s.sign * -x⁻¹ →
      ∃ b : ℝ, 0 < s.sign * b ∧ l.chart (exchange (realPt b)) = pt (lineArc f y) := fun x hx e h => by
    refine ⟨_, h, ?_⟩
    rw [N9_4Fin.exch_real (neg_ne_zero.2 (inv_ne_zero hx)), inv_neg, neg_neg, inv_inv]; exact e
  rcases lt_trichotomy y y₂ with h | rfl | h
  · obtain ⟨x, x', hx, e3, e4⟩ := W.par l hl y y₂ hy.1 h hy₂.2
    have h3 := inv_of H W hl hb0 e4 e2
    have hx0 : x ≠ 0 := by rcases hx with h | h; exacts [h.1.ne', h.2.ne]
    refine key x hx0 e3 ?_
    cases s <;> simp only [Side.sign] at h3 ⊢
    · rcases hx with h7 | h7
      · have := inv_pos.2 h7.1; linarith
      · norm_num at h3; linarith [h7.1, h7.2]
    · rcases hx with h7 | h7
      · norm_num at h3; linarith [h7.1, h7.2]
      · have := inv_lt_zero.2 h7.2; linarith
  · exact ⟨_, h1, e2⟩
  · obtain ⟨x, x', hx, e3, e4⟩ := W.par l hl y₂ y hy₂.1 h hy.2
    have h3 := inv_of H W hl hb0 e3 e2
    have hx0 : x' ≠ 0 := by rcases hx with h | h; exacts [(h.1.trans h.2).ne', (h.1.trans h.2).ne]
    refine key x' hx0 e4 ?_
    cases s <;> simp only [Side.sign] at h3 ⊢
    · rcases hx with h7 | h7
      · have := inv_pos.2 (h7.1.trans h7.2); linarith
      · norm_num at h3; linarith [h7.1, h7.2]
    · rcases hx with h7 | h7
      · norm_num at h3; linarith [h7.1, h7.2]
      · have := inv_lt_zero.2 (h7.1.trans h7.2); linarith

include hb in
/-- **The foot on a wall.** -/
theorem foot_wall (hP : Pst T φ S f Z u w P) (hτ : τ ∈ Ioo (0 : ℝ) 1) (C : CCut ((B l).part 0 τ) W₀) :
    ∃ y₀ ∈ Ioo (u l) (w l), l.chart (exchange (realPt (s.sign * ((B l).part 0 τ).halfCut.extent s 1))) = pt (lineArc f y₀) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, (∃ r ∈ Icc 0 (Real.sigmoid (φ l τ)), stp S r = lineArc f y) ↔ y₀ ≤ y) ∧
      ∀ ρ > 0, ∃ y₁ < y₀, ∀ y ∈ Ioo y₁ y₀, ∃ v : ℝ, |v - ((B l).part 0 τ).endImage s| < ρ ∧
        l.chart (exchange (pt (Fc ((B l).part 0 τ) v))) = pt (lineArc f y) := by
  set A := (B l).part 0 τ with hA
  set e := A.halfCut.extent s 1 with he
  have hv := (H.inc l hl).1
  have he0 : 0 < s.sign * (s.sign * e) := by rw [ss]; exact C.pos s
  obtain ⟨y₀, hy₀, h0⟩ := hb _ he0
  have hτI : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  have htr : A.trace = (B l).run '' Icc 0 τ := N15_1.trace_part (B l) le_rfl hτ.1.le hτ.2.le
  have hsig : ∀ v ∈ Icc (0 : ℝ) τ, Real.sigmoid (φ l v) ≤ Real.sigmoid (φ l τ) := fun v hv => by
    rcases hv.2.eq_or_lt with h | h
    · rw [h]
    · exact (H.toBase.sig_mono hl ⟨hv.1, hv.2.trans hτ.2.le⟩ hτI h).le
  -- a point of the cut on the wall is in the past
  have mem : ∀ {b y : ℝ}, realPt b ∈ A.trace → l.chart (exchange (realPt b)) = pt (lineArc f y) →
      ∃ r ∈ Icc 0 (Real.sigmoid (φ l τ)), stp S r = lineArc f y := fun {b y} h1 h2 => by
    rw [htr] at h1
    obtain ⟨v, hv1, e1⟩ := h1
    refine ⟨_, ⟨(Real.sigmoid_pos _).le, hsig v hv1⟩, ?_⟩
    have h3 := H.stp_lens hl (v := v) ⟨hv1.1, hv1.2.trans hτ.2.le⟩
    rw [e1, h2] at h3
    exact OnePoint.coe_injective h3
  refine ⟨y₀, hy₀, h0, fun y hy => ⟨fun ⟨r, hr, h1⟩ => ?_, fun h1 => ?_⟩, fun ρ hρ => ?_⟩
  · by_contra hn
    rw [not_le] at hn
    -- a point of the wall in the lens before the foot
    obtain ⟨y', hy1, hy2, r', hr', h1'⟩ : ∃ y', u l < y' ∧ y' < y₀ ∧ ∃ r ∈ Icc 0 (Real.sigmoid (φ l τ)), stp S r = lineArc f y' := by
      rcases lt_or_ge (u l) y with h | h
      · exact ⟨y, h, hn, r, hr, h1⟩
      · obtain ⟨y', h2, h3⟩ := exists_between hy₀.1
        obtain ⟨r', hr', h4, h5⟩ := H.order W hP hy.1 (h.trans_lt h2) (uw_I W hl ⟨h2, h3.trans hy₀.2⟩).2 ⟨hr.1, hr.2.trans (Real.sigmoid_le_one _)⟩ h1
        exact ⟨y', h2, h3, r', ⟨hr'.1, h4.le.trans hr.2⟩, h5⟩
    have hyw : y' ∈ Ioo (u l) (w l) := ⟨hy1, hy2.trans hy₀.2⟩
    obtain ⟨v, hv1, rfl⟩ := H.wall_time W hl hyw ⟨hr'.1, hr'.2.trans (Real.sigmoid_le_one _)⟩ h1'
    have hvI := Ioo_subset_Icc_self hv1
    have hvτ : v ≤ τ := by
      by_contra h
      exact absurd (H.toBase.sig_mono hl hτI hvI (not_le.1 h)) (not_lt.2 hr'.2)
    obtain ⟨b, hb1, hb2⟩ := bk H W hl hb hyw
    have h3 := H.stp_lens hl hvI
    rw [h1', ← hb2] at h3
    have h4 : realPt b = (B l).run v := D_inj hv (real_cl b) ((H.ch l hl).sub ⟨v, hvI, rfl⟩) h3
    have h5 : realPt b ∈ A.trace := by rw [htr, h4]; exact ⟨v, ⟨hv1.1.le, hvτ⟩, rfl⟩
    have h6 := (C.ray s b hb1).1 h5
    have h7 := ord_lt H W hl hy1 hy2 hy₀.2 hb1 he0 hb2 h0
    rw [ss] at h7
    exact absurd h6 (not_le.2 h7)
  · have h2 := mem ((C.ray s _ he0).2 (by rw [ss])) h0
    rcases h1.eq_or_lt with rfl | h1
    · exact h2
    obtain ⟨r, hr, h3⟩ := h2
    obtain ⟨r', hr', h4, h5⟩ := H.order W hP (uw_I W hl hy₀).1 h1 hy.2 ⟨hr.1, hr.2.trans (Real.sigmoid_le_one _)⟩ h3
    exact ⟨r', ⟨hr'.1, h4.le.trans hr.2⟩, h5⟩
  · obtain ⟨δ, hδ, hn⟩ := C.near s ρ hρ
    have h1 : 0 < s.sign * (s.sign * (e + δ / 2)) := by rw [ss]; have := C.pos s; linarith
    obtain ⟨y₁, hy₁, e1⟩ := hb _ h1
    refine ⟨y₁, ?_, fun y hy => ?_⟩
    · by_contra hn'
      rcases (not_lt.1 hn').eq_or_lt with h2 | h2
      · rw [← h2, ← h0] at e1
        have h3 := D_inj hv (real_cl _) (real_cl _) e1
        have h4 : s.sign * (e + δ / 2) = s.sign * e := Complex.ofReal_injective (OnePoint.coe_injective h3)
        have h5 := congrArg (s.sign * ·) h4
        simp only [ss] at h5
        linarith
      · have := ord_lt H W hl hy₀.1 h2 hy₁.2 he0 h1 h0 e1
        rw [ss, ss] at this
        linarith
    · have hyw : y ∈ Ioo (u l) (w l) := ⟨hy₁.1.trans hy.1, hy.2.trans hy₀.2⟩
      obtain ⟨b, hb1, hb2⟩ := bk H W hl hb hyw
      have h2 := ord_lt H W hl hyw.1 hy.2 hy₀.2 hb1 he0 hb2 h0
      have h3 := ord_lt H W hl hy₁.1 hy.1 hyw.2 h1 hb1 e1 hb2
      rw [ss] at h2 h3
      obtain ⟨v, hv1, hv2⟩ := hn b h2 (by linarith)
      exact ⟨v, hv1, by rw [hv2]; exact hb2⟩

end
end IGBlueprint.Lib.N53_2Fin
