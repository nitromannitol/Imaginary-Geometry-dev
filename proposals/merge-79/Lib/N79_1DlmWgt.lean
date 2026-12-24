import IGBlueprint.Lib.N79_1DlmStg
import IGBlueprint.Lib.N79_1ConMeetJoin
import IGBlueprint.Lib.N79_1DkxArc

/-!
# Node 79.1, a contact with line 1: the weights of the stage at the contact

`cum_const`: a small edge line of line 2 has the same weight at every point of its side. `side_weight`: at a visit of the inner edge on the side of the force
mark the edge is, seen from line 2, an arc above a tip (on the right) or below a tip (on the left), and its weight is more than `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin IGBlueprint.Root79Line2
open InteractingSLE

theorem cum_const (p : PairParameters) (J : AnnularCut) (hp : p.good) {c ε y : ℝ} (hε : 0 < ε)
    (hz : ∀ z ∈ Icc (c - 2*ε) (c + 2*ε), ∀ n : ℤ, z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n) {y₀ : ℝ} (hy : y₀ ∈ Icc (c - 2*ε) (c + 2*ε))
    (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (eW p J true c ε y).cum s r = s.sign * (J.leftHeight p y₀ + π * chi p.q / 2 + p.d) / lam p.q - 1 := by
  have hk : (0:ℝ) < p.q := hp.1.1
  have hl : lam p.q ≠ 0 := (N14_1.lam_pos' hk).ne'
  have hb := edgeSteps_spec p J c hε
  set b := J.edgeSteps p c ε with hbd
  set C : ℝ := J.leftHeight p y₀ + π * chi p.q / 2 with hC
  have val : ∀ x ∉ b.changes, b.value x = C := by
    intro x hx
    rw [hb.2 x hx, hC, leftHeight_window p J hz ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩ hy]
  have R : ∀ z, InteractingSLE.PiecewiseConstantBoundaryData.rightLim b.value z = C := fun z =>
    InteractingSLE.Sec4.rightLim_eq_of_forall_notMem b.changes (lt_add_one z) fun u _ hu => val u hu
  have L : ∀ z, InteractingSLE.PiecewiseConstantBoundaryData.leftLim b.value z = C := fun z =>
    InteractingSLE.Sec4.leftLim_eq_of_forall_notMem b.changes (sub_one_lt z) fun u _ hu => val u hu
  have hθ : pathAngle p true * QuantumZipper.chiC p.q = p.d := by
    have := N79_1PosSta.angle_turn hp true
    exact this
  cases s
  · show (b.word p.q (-y) (pathAngle p true)).cum .left r = _
    rw [N5_2.left_cum_height hk hb.1 (-y) (pathAngle p true) hr, L, hθ]
    show -(C + p.d) / lam p.q - 1 = (-1 : ℝ) * (C + p.d) / lam p.q - 1
    rw [neg_one_mul]
  · show (b.word p.q (-y) (pathAngle p true)).cum .right r = _
    rw [N5_2.right_cum_height hk hb.1 (-y) (pathAngle p true) hr, R, hθ]
    show (C + p.d) / lam p.q - 1 = (1 : ℝ) * (C + p.d) / lam p.q - 1
    rw [one_mul]

/-- An open interval on the side `s` where the weight is `q`. -/
theorem reading_of {w : Word} {s : Side} {q a b : ℝ} (h : ∀ r, 0 ≤ r → w.cum s r = q) (hab : a < b) (hs : Ioo a b ⊆ s.ray) : OpenReading w s (Ioo a b) q :=
  ⟨isOpen_Ioo, isConnected_Ioo hab, hs, fun x _ => h _ (abs_nonneg x)⟩

/-- **The arcs which line 2 can meet.** -/
theorem side_weight (p : PairParameters) (J : AnnularCut) (hp : p.good) (hs : J.separated) {S : Set Sample} {c ε y y₀ : ℝ} (hε : 0 < ε)
    (hz : ∀ z ∈ Icc (c - 2*ε) (c + 2*ε), ∀ n : ℤ, z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n) (hy : y₀ ∈ Icc (c - 2*ε) (c + 2*ε))
    {X : Stage} {g : HField} (hGC : StageGoodD p.q S (eW p J true c ε y) X g) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : realPt (y - y₀) = X.path.run t)
    (side : 0 < (y - y₀) * (J.force - y₀)) :
    ∃ q > -2, (0 < y - y₀ ∧ (∃ m : ℤ, y₀ ∈ Ioo (J.driver + fullTurn * m) (J.force + fullTurn * m)) ∧
        ∀ r, 0 ≤ r → (eW p J true c ε y).cum .right r = q) ∨
      (y - y₀ < 0 ∧ (∃ m : ℤ, y₀ ∈ Ioo (J.force + fullTurn * m) (J.driver + fullTurn * (m + 1))) ∧
        ∀ r, 0 ≤ r → (eW p J true c ε y).cum .left r = q) := by
  have hl : 0 < lam p.q := N14_1.lam_pos' hp.1.1
  have hd := hp.2.1
  have hdr := hp.2.2
  have hf : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hav : avoid p.q ≤ 0 := by have := hp.1.2; unfold avoid; linarith
  have cum := fun s r hr => cum_const p J hp (y := y) hε hz hy s (r := r) hr
  -- a side on which the weight is not negative is not met
  have bad : ∀ (s : Side) (q : ℝ), 0 ≤ q → (∀ r, 0 ≤ r → (eW p J true c ε y).cum s r = q) → 0 < s.sign * (y - y₀) → False := by
    intro s q hq hc hsx
    have h1 : ∃ a b : ℝ, a < y - y₀ ∧ y - y₀ < b ∧ Ioo a b ⊆ s.ray := by
      cases s
      · exact ⟨y - y₀ - 1, 0, by linarith, by simp only [Side.sign] at hsx; linarith, fun x hx => by
          show 0 < (-1 : ℝ) * x; linarith [hx.2]⟩
      · exact ⟨0, y - y₀ + 1, by simp only [Side.sign] at hsx; linarith, by linarith, fun x hx => by
          show 0 < (1 : ℝ) * x; linarith [hx.1]⟩
    obtain ⟨a, b, ha, hb, hab⟩ := h1
    have := weight_low hGC (reading_of hc (ha.trans hb) hab) ht ⟨ha, hb⟩ hx
    linarith
  have arcs := N79_1Dkx.arcs hs y₀
  rcases arcs with ⟨⟨n, b⟩, h⟩ | ⟨m, h | h⟩
  · have := hz y₀ hy n
    cases b
    · exact absurd (by simpa using h.symm) this.1
    · exact absurd (by simpa using h.symm) this.2
  · have hL := N79_1Dkx.height_low p hs m h
    rw [hL] at cum
    rcases lt_or_ge y₀ J.force with hF | hF
    · have hyy : 0 < y - y₀ := pos_of_mul_pos_left side (by linarith)
      have hm : (m : ℝ) ≤ 0 := by
        by_contra hn
        have h1 : 0 < m := by exact_mod_cast not_le.1 hn
        have : (1 : ℝ) ≤ m := by exact_mod_cast h1
        nlinarith [h.1, hs.2]
      refine ⟨_, ?_, Or.inl ⟨hyy, ⟨m, h⟩, fun r hr => cum .right r hr⟩⟩
      have : 0 < (p.d - m * p.r) / lam p.q := div_pos (by nlinarith) hl
      have e : Side.right.sign * (-(π * chi p.q / 2) - lam p.q - m * p.r + π * chi p.q / 2 + p.d) / lam p.q - 1 = (p.d - m * p.r) / lam p.q - 2 := by
        simp only [Side.sign]; field_simp; ring
      rw [e]; linarith
    · exfalso
      have hF' : J.force < y₀ := lt_of_le_of_ne hF fun e => by rw [← e, sub_self, mul_zero] at side; exact lt_irrefl _ side
      have hyy : y - y₀ < 0 := by
        by_contra hn
        have := mul_nonneg (not_lt.1 hn) (sub_nonneg.2 hF'.le)
        nlinarith
      have hm : (1 : ℝ) ≤ m := by
        have : (0 : ℝ) < m := by
          by_contra hn
          nlinarith [h.2]
        have h1 : 0 < m := by exact_mod_cast this
        exact_mod_cast h1
      refine bad .left _ ?_ (fun r hr => cum .left r hr) (by simp only [Side.sign]; linarith)
      have e : Side.left.sign * (-(π * chi p.q / 2) - lam p.q - m * p.r + π * chi p.q / 2 + p.d) / lam p.q - 1 = (m * p.r - p.d) / lam p.q := by
        simp only [Side.sign]; field_simp; ring
      rw [e]
      exact div_nonneg (by nlinarith) hl.le
  · have hL := N79_1Dkx.height_high p hs m h
    rw [hL] at cum
    rcases lt_or_ge y₀ J.force with hF | hF
    · exfalso
      have hyy : 0 < y - y₀ := pos_of_mul_pos_left side (by linarith)
      have hm : (m : ℝ) + 1 ≤ 0 := by
        have : (m : ℝ) < 0 := by
          by_contra hn
          nlinarith [h.1]
        have : m < 0 := by exact_mod_cast this
        exact_mod_cast Int.add_one_le_iff.2 this
      refine bad .right _ ?_ (fun r hr => cum .right r hr) (by simp only [Side.sign]; linarith)
      have e : Side.right.sign * (-(π * chi p.q / 2) + lam p.q - (m + 1) * p.r + π * chi p.q / 2 + p.d) / lam p.q - 1 = (p.d - (m + 1) * p.r) / lam p.q := by
        simp only [Side.sign]; field_simp; ring
      rw [e]
      exact div_nonneg (by nlinarith) hl.le
    · have hF' : J.force < y₀ := lt_of_le_of_ne hF fun e => by rw [← e, sub_self, mul_zero] at side; exact lt_irrefl _ side
      have hyy : y - y₀ < 0 := by
        by_contra hn
        have := mul_nonneg (not_lt.1 hn) (sub_nonneg.2 hF'.le)
        nlinarith
      have hm : (0 : ℝ) ≤ m := by
        by_contra hn
        have : m < 0 := by exact_mod_cast not_le.1 hn
        have : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.2 this
        nlinarith [h.2, hs.1]
      refine ⟨_, ?_, Or.inr ⟨hyy, ⟨m, h⟩, fun r hr => cum .left r hr⟩⟩
      have : 0 < ((m + 1) * p.r - p.d) / lam p.q := div_pos (by nlinarith) hl
      have e : Side.left.sign * (-(π * chi p.q / 2) + lam p.q - (m + 1) * p.r + π * chi p.q / 2 + p.d) / lam p.q - 1 = ((m + 1) * p.r - p.d) / lam p.q - 2 := by
        simp only [Side.sign]; field_simp; ring
      rw [e]; linarith

end IGBlueprint.Lib.N79_1Dlm
