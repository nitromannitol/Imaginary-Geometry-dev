import IGBlueprint.Lib.N79_1PosStaLch
import IGBlueprint.Lib.N79_1PosStaEdg
import IGBlueprint.Lib.N79_1PosIds
import IGBlueprint.Lib.N42_1FinWalkP
import IGBlueprint.Lib.N5_2FinC

/-!
# Step 1a of 79.1, `StartStep`: the two words match near the mark

`exists_scale`: at a small scale the only mark of either word is 0, and the heights of the steps of the edge, seen from the mark with
the angle of the line, are the heights of the word of the band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Pos (turn band)

variable {I : AnnularCut} {p : PairParameters}

/-- The word of the line from the height `y`. -/
def edgeWord (p : PairParameters) (I : AnnularCut) (j : Bool) (c ε y : ℝ) : Word := (I.edgeSteps p c ε).word p.q (-y) (pathAngle p j)

theorem chi_ne (hp : p.good) : chi p.q ≠ 0 := by
  have h1 := hp.1.1
  have h2 := hp.1.2
  have h3 : 0 < Real.sqrt p.q := Real.sqrt_pos.2 h1
  have h4 : Real.sqrt p.q < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  show 2 / Real.sqrt p.q - Real.sqrt p.q / 2 ≠ 0
  have h5 : 1 < 2 / Real.sqrt p.q := by rw [lt_div_iff₀ h3]; linarith
  linarith

theorem angle_turn (hp : p.good) (j : Bool) : pathAngle p j * chi p.q = turn p j := by
  cases j
  · simp [pathAngle, turn]
  · simp [pathAngle, turn, div_mul_cancel₀ _ (chi_ne hp)]

theorem avoid_finite (S : Finset ℝ) (a : ℝ) : ∃ δ > 0, ∀ X : ℝ, |X| < δ → X ≠ 0 → X + a ∉ S := by
  have h : IsClosed ((S : Set ℝ) \ {a}) := (S.finite_toSet.subset sdiff_subset).isClosed
  obtain ⟨δ, h0, h1⟩ := Metric.isOpen_iff.1 h.isOpen_compl a fun h => h.2 rfl
  refine ⟨δ, h0, fun X hX hX0 hS => ?_⟩
  refine h1 (show X + a ∈ ball a δ from ?_) ⟨hS, fun e => hX0 ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hX
  · have e' : X + a = a := e
    linarith

theorem edge_word (hp : p.good) (I : AnnularCut) (j : Bool) {c ε y : ℝ} (hy : |y - c| < ε) : ∃ δ > 0, ∀ X : ℝ, |X| < δ → X ≠ 0 →
    X ∉ (edgeWord p I j c ε y).marks ∧
      (edgeWord p I j c ε y).heights p.q X = I.leftHeight p (y - X) + turn p j + chi p.q * (π / 2) := by
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  obtain ⟨δ, h0, h1⟩ := avoid_finite (I.edgeSteps p c ε).changes (-y)
  have hε : 0 < ε := (abs_nonneg _).trans_lt hy
  refine ⟨min δ ε, lt_min h0 hε, fun X hX hX0 => ?_⟩
  have h2 := h1 X (hX.trans_le (min_le_left _ _)) hX0
  have h3 := N5_2Fin.lim_eq_of_notMem hv h2
  have hm : X ∉ (edgeWord p I j c ε y).marks := by
    unfold edgeWord
    rw [N5_2Fin.word_marks hv, not_or, not_not]
    exact ⟨hX0, h3.1.trans h3.2.symm⟩
  refine ⟨hm, ?_⟩
  have hX' := abs_lt.1 (hX.trans_le (min_le_right _ _))
  have hy' := abs_lt.1 hy
  unfold edgeWord at hm ⊢
  rw [N5_2Fin.word_heights hp.1.1 hv _ _ hm, h3.2, hval _ h2, angle_turn hp, show -(X + -y) = y - X by ring,
    min_eq_right (by linarith [hX'.1, hy'.2]), max_eq_right (by linarith [hX'.2, hy'.1])]
  ring

theorem exists_scale (hp : p.good) {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : N79_1Pos.Tube} (hT : T.fits p I m η j) {c ε y s₀ s₁ : ℝ}
    (hy : |y - c| < ε) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) {G₀ : ℂ → ℂ} (hG₀ : Flat T.chart s₀ y G₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ s₁ ∧ s ≤ s₀ ∧ ∃ G, Flat T.chart s y G ∧
      (∀ x : ℝ, |x| < 4 → x ≠ 0 → s * x ∉ (edgeWord p I j c ε y).marks) ∧ (∀ x : ℝ, |x| < 4 → x ≠ 0 → (G x).re ∉ T.word.marks) ∧
        ∀ x : ℝ, |x| < 4 → x ≠ 0 → (edgeWord p I j c ε y).heights p.q (s * x) = T.word.heights p.q (G x).re := by
  obtain ⟨δ, hδ, hW⟩ := edge_word hp I j hy
  obtain ⟨δ', hδ', hb⟩ := avoid_finite T.word.breaks 0
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 4 := mem_ball_self (by norm_num)
  have hc : Tendsto (fun x : ℂ => |(G₀ x).re|) (𝓝 0) (𝓝 0) := by
    have := (hG₀.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds m0))
    have h2 := (continuous_abs.comp Complex.continuous_re).continuousAt.comp (f := G₀) this
    have h3 : Tendsto (fun x : ℂ => |(G₀ x).re|) (𝓝 0) (𝓝 |(G₀ 0).re|) := h2
    rwa [hG₀.zero, Complex.zero_re, abs_zero] at h3
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually_lt_const hδ')
  set r := min (min (ρ / 4) 1) (min (s₁ / s₀) (δ / (4 * s₀))) with hr
  have r0 : 0 < r := lt_min (lt_min (by positivity) one_pos) (lt_min (by positivity) (by positivity))
  have r1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have r2 : r * 4 ≤ ρ := by
    have h : r ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have r3 : r * s₀ ≤ s₁ := (le_div_iff₀ hs₀).1 ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r * s₀ * 4 ≤ δ := by
    have := (le_div_iff₀ (by positivity)).1 (((min_le_right _ _).trans (min_le_right _ _) : r ≤ δ / (4 * s₀)))
    linarith
  have hG := hG₀.scale r0 r1
  have hs := mul_pos r0 hs₀
  have hsx : ∀ x : ℝ, |x| < 4 → |r * s₀ * x| < δ := fun x hx => by
    rw [abs_mul, abs_of_pos hs]; exact (mul_lt_mul_of_pos_left hx hs).trans_le r4
  have hre : ∀ x : ℝ, |x| < 4 → x ≠ 0 → (G₀ (r * x)).re ∉ T.word.breaks := fun x hx hx0 => by
    have h1 : ((r : ℂ) * x) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos r0]
      exact (mul_lt_mul_of_pos_left hx r0).trans_le r2
    have hx4 : x ∈ Ioo (-4 : ℝ) 4 := abs_lt.1 hx
    have h2 : (G₀ (r * x)).re ≠ 0 := fun h => by
      have h3 : G₀ ((r : ℂ) * x) = 0 := Complex.ext h (hG.real x hx4)
      have h4 := hG.inj (show (x : ℂ) ∈ ball (0 : ℂ) 4 by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx) m0
        (h3.trans hG.zero.symm)
      exact hx0 (Complex.ofReal_eq_zero.1 h4)
    have := hb _ (hρ' _ h1) h2
    rwa [add_zero] at this
  refine ⟨r * s₀, hs, r3, mul_le_of_le_one_left hs₀.le r1, _, hG, fun x hx hx0 => (hW _ (hsx x hx) (mul_ne_zero hs.ne' hx0)).1,
    fun x hx hx0 h => hre x hx hx0 (N42_1Fin.breaks_iff.2 h), fun x hx hx0 => ?_⟩
  rw [(hW _ (hsx x hx) (mul_ne_zero hs.ne' hx0)).2]
  refine ((hT.2.2.2.2 _ (hre x hx hx0)).1 (y - r * s₀ * x) ?_).symm
  have hx4 : x ∈ Ioo (-4 : ℝ) 4 := abs_lt.1 hx
  have e1 : realPt (G₀ (r * x)).re = pt (G₀ ((r : ℂ) * x)) := congrArg pt (Complex.ext rfl (hG.real x hx4).symm)
  rw [e1, hG.back x (by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx) (by simp)]
  exact congrArg pt (Complex.ext (by rw [spin_re]; simp) (by rw [spin_im]; simp))

end IGBlueprint.Lib.N79_1PosSta
