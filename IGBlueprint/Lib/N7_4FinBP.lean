import IGBlueprint.Lib.N7_4FinBN
import IGBlueprint.Lib.N7_4FinBO
import IGBlueprint.Lib.N7_4FinTVA

/-!
# Node 7.4: the facts at both cuts hold almost surely, in both orders

`base_of`: the weights near the origin. `ok_both`: for small radii the four cuts are as required.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj aff_realPt)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (farSet isClosed_farSet pt_mem_farSet)

variable {k : ℝ} {s : Side} {w : Word}

/-- **The weights near the origin.** -/
theorem base_of (hk : 0 < k) (h : St k s w 0) : ∃ X r : ℝ, 0 < X ∧ -2 < r ∧ r ≤ 0 ∧ Base k s w X r ∧
    Base k s.opp (oword k s w 0) X r := by
  have hlam := lam_pos hk
  set v := oword k s w 0 with hv
  have hb := stp_up (k := k) (s := s) w
  have e2 : lam k * (1 + avoid k) = -lam k + 2 * lp k := by rw [lp_eq hk]; unfold avoid; ring
  have e1 : s.sign * hh k s = -(2 * lp k) := by unfold hh; rw [mul_neg, ← mul_assoc, sign_sq, one_mul]
  -- the heights near the origin
  have h1 : ∀ d : Side, ∀ᶠ z in 𝓝[>] (0 : ℝ), d.sign * w.heights k (d.sign * z) = lam k * (1 + w.cum d 0) ∧
      d.sign * (w.heights k (d.sign * z) + hh k s) = lam k * (1 + v.cum d 0) := fun d => by
    have h2 := near_word hk (stp_heights k w) 0 d le_rfl
    have h3 := near_word hk hb 0 d le_rfl
    rw [← can_eq, h.can] at h2
    rw [← oword_eq, ← hv] at h3
    filter_upwards [h2, h3] with z h4 h5
    beta_reduce at h5
    rw [add_zero] at h4 h5
    rw [h5, h4]
    constructor
    · rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul]
    · rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul]
  have h2 := h1 s
  have h3 := h1 s.opp
  obtain ⟨X, hX, hXs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2.and h3)
  have hX' : 0 < X := hX
  set r : ℝ := min (min (w.cum s.opp 0) (v.cum s 0)) 0 with hr
  have c1 := N8_1Fin.cum_of_ready h.rdy s.opp
  have c2 := N8_1Fin.cum_of_ready h.out s
  have r1 : r ≤ w.cum s.opp 0 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ v.cum s 0 := (min_le_left _ _).trans (min_le_right _ _)
  have hz : ∀ (d : Side) (z : ℝ), 0 < d.sign * z → |z| < X → d.sign * z ∈ Ioo 0 X ∧ d.sign * (d.sign * z) = z :=
    fun d z h4 h5 => by
      have h6 : |z| = d.sign * z := by
        rw [← abs_of_pos h4, abs_mul]; cases d <;> simp [Side.sign]
      exact ⟨⟨h4, h6 ▸ h5⟩, by rw [← mul_assoc, sign_sq, one_mul]⟩
  obtain ⟨S, hS, hSv⟩ := oword_heights hk s w 0
  refine ⟨X, r, hX', lt_min (lt_min c1 c2) (by norm_num), min_le_right _ _, ⟨∅, finite_empty, fun z _ hzX =>
    ⟨fun h4 => ?_, fun h4 => ?_⟩⟩, ⟨S, hS, fun z hzS hzX => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩⟩
  · obtain ⟨h5, h6⟩ := hz s z h4 hzX
    have h7 := (hXs h5).1.2
    rw [h6, mul_add, e1] at h7
    rw [e2]
    nlinarith
  · have h4' : 0 < s.opp.sign * z := by rw [sign_opp, neg_mul]; linarith
    obtain ⟨h5, h6⟩ := hz s.opp z h4' hzX
    have h7 := (hXs h5).2.1
    rw [h6] at h7
    rw [h7]
    exact mul_le_mul_of_nonneg_left (by linarith) hlam.le
  · obtain ⟨h5, h6⟩ := hz s.opp z h4 hzX
    have h7 := (hXs h5).2.1
    rw [h6] at h7
    rw [hv, hSv z hzS]
    beta_reduce
    have h8 : s.opp.sign * hh k s = 2 * lp k := by rw [sign_opp, neg_mul, e1, neg_neg]
    rw [add_zero, e2, mul_add (s.opp.sign), h7, h8]
    nlinarith
  · have h4' : 0 < s.sign * z := by rw [sign_opp, neg_mul] at h4; linarith
    obtain ⟨h5, h6⟩ := hz s z h4' hzX
    have h7 := (hXs h5).1.2
    rw [h6] at h7
    rw [hv, hSv z hzS, opp_opp]
    beta_reduce
    rw [add_zero, h7]
    exact mul_le_mul_of_nonneg_left (by linarith) hlam.le

/-- The outside of the ball, as the first line sees it after the exit of the second one. -/
def fB (s : Side) (R : ℝ) (b : Stage) : Set Sph := closure half ∩ yC s 0 b (cT (farSet R) b) ⁻¹' farSet R

/-- The facts at the exits, the first line first. -/
structure OkA (k : ℝ) (s : Side) (w : Word) (R : ℝ) : Prop where
  cl₁ : ∀ᵐ a ∂stageLaw k w, Cl (farSet R) s a
  ok₁ : ∀ᵐ a ∂stageLaw k w, Ok₁ s w R a
  st₁ : ∀ᵐ a ∂stageLaw k w, 0 < s.sign * eA s R a ∧ St k s (wA k w R a) (eA s R a)
  fcl : ∀ᵐ a ∂stageLaw k w, IsClosed (fA s R a) ∧ pt 0 ∉ fA s R a
  cl₂ : ∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), Cl (fA s R a) s.opp b
  ok₂ : ∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), Ok₂ k s w R a b

/-- The facts at the exits, the second line first. -/
structure OkB (k : ℝ) (s : Side) (w : Word) (R : ℝ) : Prop where
  cl₁ : ∀ᵐ b ∂stageLaw k (oword k s w 0), Cl (farSet R) s.opp b
  ok₁ : ∀ᵐ b ∂stageLaw k (oword k s w 0), Slt s.opp (oword k s w 0) b (cT (farSet R) b) ∧
    (b.segment (cT (farSet R) b)).finish ∈ half
  st₁ : ∀ᵐ b ∂stageLaw k (oword k s w 0), 0 < s.sign * yE s 0 b (cT (farSet R) b) ∧
    St k s (yW k s w 0 b (cT (farSet R) b)) (yE s 0 b (cT (farSet R) b))
  fcl : ∀ᵐ b ∂stageLaw k (oword k s w 0), IsClosed (fB s R b) ∧ pt 0 ∉ fB s R b
  cl₂ : ∀ᵐ b ∂stageLaw k (oword k s w 0), ∀ᵐ a ∂stageLaw k (yW k s w 0 b (cT (farSet R) b)), Cl (fB s R b) s a
  ok₂ : ∀ᵐ b ∂stageLaw k (oword k s w 0), ∀ᵐ a ∂stageLaw k (yW k s w 0 b (cT (farSet R) b)),
    Slt s (yW k s w 0 b (cT (farSet R) b)) a (cT (fB s R b) a) ∧ (a.segment (cT (fB s R b) a)).finish ∈ half

theorem zero_not_far {R : ℝ} (hR : 0 < R) : pt 0 ∉ farSet R := fun h => by
  rw [pt_mem_farSet, norm_zero] at h; linarith

/-- The set seen through a chart. -/
theorem seen_far {R : ℝ} (hR : 0 < R) {f : SphereMap} (hf : ContinuousOn f (closure half)) (h0 : f (pt 0) = pt 0) :
    IsClosed (closure half ∩ f ⁻¹' farSet R) ∧ pt 0 ∉ closure half ∩ f ⁻¹' farSet R ∧
      ∀ p ∈ closure half, p ∈ closure half ∩ f ⁻¹' farSet R ↔ f p ∈ farSet R :=
  ⟨hf.preimage_isClosed_of_isClosed isClosed_closure (isClosed_farSet R),
    fun h => zero_not_far hR (h0 ▸ h.2), fun _ hp => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩⟩

/-- **The cuts, the first line first.** -/
theorem okA_of (hk : ordinary k) (h : St k s w 0) {X r R : ℝ} (hB : Base k s w X r)
    (hB' : Base k s.opp (oword k s w 0) X r) (hr2 : -2 < r) (hr : r ≤ 0) (hR : 0 < R) (hX : 1000 * R ≤ X) :
    OkA k s w R := by
  have hF := isClosed_farSet R
  have h0 := zero_not_far hR
  have a1 := ok_cut hk (At.triv (s := s) h.can) h.rdy hB hr2 hr hR (by linarith) hF fun p _ => Iff.rfl
  have cl₁ : ∀ᵐ a ∂stageLaw k w, Cl (farSet R) s a := a1.mono fun a ha => ha.1
  have ok₁ : ∀ᵐ a ∂stageLaw k w, Ok₁ s w R a := by
    filter_upwards [a1, ae_slt hk h.rdy hF h0 cl₁] with a h1 h2
    exact ⟨h2, h1.2.1⟩
  have st₁ := m_state hk (by simp) h hF h0 cl₁
  have key : ∀ᵐ a ∂stageLaw k w, (IsClosed (fA s R a) ∧ pt 0 ∉ fA s R a) ∧
      ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), Cl (fA s R a) s.opp b ∧ Ok₂ k s w R a b := by
    filter_upwards [cl₁, ok₁, st₁] with a c1 c2 c3
    have hn := near_of hR (show a ∈ N10_6Fin.ES (N10_7Fin.exitS R) from c1.1)
    have h1 := stA₁ hk.1 h.can c2 (ε := 5 * R) hn.drv
    have hE : |eA s R a| ≤ 24 * (5 * R) + 8 * √(cT (farSet R) a) := by
      have := h1.near_real (u := eA s R a) (x := 0) (by
        rw [h1.tipY.1, N42_1Fin.finish_const, realPt_zero])
      rwa [zero_sub, abs_neg] at this
    have hT : √(cT (farSet R) a : ℝ) ≤ R := hn.time
    have h2 := h1.swap hk.1
    obtain ⟨g1, g2, g3⟩ := seen_far hR (f := cA s R a) h2.pre.cont
      (h2.tipM.1.trans (N42_1Fin.finish_const _))
    refine ⟨⟨g1, g2⟩, ?_⟩
    have hrd : (oword k s (wA k w R a) (eA s R a)).ready := c3.2.out
    have h3 := ok_cut hk h2 hrd hB' hr2 hr hR (by linarith) g1 g3
    filter_upwards [h3, ae_slt hk hrd g1 g2 (h3.mono fun b hb => hb.1)] with b h4 h5
    exact ⟨h4.1, h5, h4.2.1⟩
  exact ⟨cl₁, ok₁, st₁, key.mono fun a ha => ha.1, key.mono fun a ha => ha.2.mono fun b hb => hb.1,
    key.mono fun a ha => ha.2.mono fun b hb => hb.2⟩

/-- **The cuts, the second line first.** -/
theorem okB_of (hk : ordinary k) (h : St k s w 0) {X r R : ℝ} (hB : Base k s w X r)
    (hB' : Base k s.opp (oword k s w 0) X r) (hr2 : -2 < r) (hr : r ≤ 0) (hR : 0 < R) (hX : 1000 * R ≤ X) :
    OkB k s w R := by
  have hF := isClosed_farSet R
  have h0 := zero_not_far hR
  have hv : N7_4Fin.can k (oword k s w 0) = oword k s w 0 := by rw [oword_eq]; exact can_wdOf hk.1 (stp_up w) 0
  have a1 := ok_cut hk (At.triv (s := s.opp) hv) h.out hB' hr2 hr hR (by linarith) hF fun p _ => Iff.rfl
  have cl₁ : ∀ᵐ b ∂stageLaw k (oword k s w 0), Cl (farSet R) s.opp b := a1.mono fun a ha => ha.1
  have ok₁ : ∀ᵐ b ∂stageLaw k (oword k s w 0), Slt s.opp (oword k s w 0) b (cT (farSet R) b) ∧
      (b.segment (cT (farSet R) b)).finish ∈ half := by
    filter_upwards [a1, ae_slt hk h.out hF h0 cl₁] with a h1 h2
    exact ⟨h2, h1.2.1⟩
  have st₁ := y_state hk (by simp) h hF h0 cl₁
  have key : ∀ᵐ b ∂stageLaw k (oword k s w 0), (IsClosed (fB s R b) ∧ pt 0 ∉ fB s R b) ∧
      ∀ᵐ a ∂stageLaw k (yW k s w 0 b (cT (farSet R) b)), Cl (fB s R b) s a ∧
        Slt s (yW k s w 0 b (cT (farSet R) b)) a (cT (fB s R b) a) ∧
        (a.segment (cT (fB s R b) a)).finish ∈ half := by
    filter_upwards [cl₁, ok₁, st₁] with b c1 c2 c3
    have hn := near_of hR (show b ∈ N10_6Fin.ES (N10_7Fin.exitS R) from c1.1)
    set T := cT (farSet R) b with hTd
    have h2 := stB₁ hk.1 h.can c2.1 c2.2 (ε := 5 * R) hn.drv
    have hT : √(T : ℝ) ≤ R := hn.time
    have hE : |mE s.opp (-0) b T| ≤ 24 * (5 * R) + 8 * √(T : ℝ) := by
      have h1 := (At.triv (s := s.opp) hv).first hk.1 c2.1 c2.2 (ε := 5 * R) hn.drv
      rw [zero_add] at h1
      have := h1.near_real (u := mE s.opp 0 b T) (x := 0) (by
        rw [h1.tipY.1, N42_1Fin.finish_const, realPt_zero])
      rwa [zero_sub, abs_neg, ← neg_zero] at this
    obtain ⟨g1, g2, g3⟩ := seen_far hR (f := yC s 0 b T) h2.pre.cont
      (h2.tipM.1.trans (N42_1Fin.finish_const _))
    refine ⟨⟨g1, g2⟩, ?_⟩
    have h3 := ok_cut hk h2 c3.2.rdy hB hr2 hr hR (by linarith) g1 g3
    filter_upwards [h3, ae_slt hk c3.2.rdy g1 g2 (h3.mono fun b hb => hb.1)] with a h4 h5
    exact ⟨h4.1, h5, h4.2.1⟩
  exact ⟨cl₁, ok₁, st₁, key.mono fun a ha => ha.1, key.mono fun a ha => ha.2.mono fun b hb => hb.1,
    key.mono fun a ha => ha.2.mono fun b hb => hb.2⟩

/-- **For small radii the cuts are as required, in both orders.** -/
theorem ok_both (hk : ordinary k) (h : St k s w 0) : ∃ X : ℝ, 0 < X ∧ ∀ R, 0 < R → R < X →
    OkA k s w R ∧ OkB k s w R := by
  obtain ⟨X, r, hX, h1, h2, h3, h4⟩ := base_of hk.1 h
  refine ⟨X / 1000, by positivity, fun R hR hRX => ?_⟩
  have h5 : 1000 * R ≤ X := by linarith
  exact ⟨okA_of hk h h3 h4 h1 h2 hR h5, okB_of hk h h3 h4 h1 h2 hR h5⟩

end IGBlueprint.Lib.N7_4Fin
