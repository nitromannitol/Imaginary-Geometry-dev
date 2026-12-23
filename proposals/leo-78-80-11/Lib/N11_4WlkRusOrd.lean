import IGBlueprint.Lib.N11_4WlkRusKeep
import IGBlueprint.Lib.N10_7Cover
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the order along a flank

`flank_order`: two points of the shore of one side are separated by two closed sets which meet, on the shore and the
flank, in the one of them which is nearer to the end.

Copy of `N11_4RusOrd` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rus

open IGBlueprint.Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {P : Set Sph} {k : Key}

/-- In the turned coordinates a physical ray runs on one ray from the end. -/
theorem turn_ray (e : End) (t : Side) : ∃ t' : Side, ∀ q ∈ closure t.physicalRay, q ≠ e.turn pole →
    ∃ w : ℝ, 0 ≤ t'.sign * w ∧ e.turn q = realPt w := by
  cases e
  · refine ⟨t, fun q hq hne => ?_⟩
    rcases N10_7.closure_physicalRay_sub t hq with rfl | ⟨w, hw, rfl⟩
    · exact absurd rfl hne
    · exact ⟨w, hw, rfl⟩
  · refine ⟨t.opp, fun q hq hne => ?_⟩
    rcases N10_7.closure_physicalRay_sub t hq with rfl | ⟨w, hw, rfl⟩
    · refine ⟨0, by rw [mul_zero], ?_⟩
      show pt (((-1 : ℝ) : ℂ) * 0) = realPt 0
      simp [realPt]
    · have hw0 : w ≠ 0 := by
        rintro rfl
        refine hne ?_
        show realPt 0 = pt (((-1 : ℝ) : ℂ) * 0)
        simp [realPt]
      refine ⟨-w⁻¹, ?_, ?_⟩
      · have h1 : 0 ≤ t.sign * w := hw
        have h2 : 0 < w * w := mul_self_pos.2 hw0
        have e1 : t.opp.sign * -w⁻¹ = (t.sign * w) / (w * w) := by
          cases t <;> simp only [Side.opp, Side.sign] <;> field_simp
        rw [e1]
        exact div_nonneg h1 h2.le
      · show dilation (-1) (invert (realPt w)) = _
        have e2 : invert (realPt w) = pt ((w : ℂ))⁻¹ := ite_eq_right (by exact_mod_cast hw0)
        rw [e2]
        show pt (((-1 : ℝ) : ℂ) * (w : ℂ)⁻¹) = pt ((-w⁻¹ : ℝ) : ℂ)
        push_cast
        ring_nf

theorem same_abs {t : Side} {v w : ℝ} (hv : 0 ≤ t.sign * v) (hw : 0 ≤ t.sign * w) (h : |v| = |w|) : v = w := by
  cases t
  · simp only [Side.sign, neg_mul, one_mul, Left.nonneg_neg_iff] at hv hw
    rw [abs_of_nonpos hv, abs_of_nonpos hw] at h
    linarith
  · simp only [Side.sign, one_mul] at hv hw
    rwa [abs_of_nonneg hv, abs_of_nonneg hw] at h

/-- `p` is nearer to the end than `p'`. -/
def Before (J : Junction) (Z : Set Sph) (p p' : Sph) : Prop :=
  ∃ A B : Set Sph, IsClosed A ∧ IsClosed B ∧ Z ⊆ A ∪ B ∧ J.e.turn (pt 0) ∈ A ∧ p' ∈ B ∧ ∀ q ∈ Z, q ∈ A → q ∈ B → q = p

/-- A connected set from the end to the farther point goes through the nearer one. -/
theorem Before.pass {Z E : Set Sph} {p p' : Sph} (h : Before J Z p p') (hE : IsPreconnected E) (hEZ : E ⊆ Z)
    (h0 : J.e.turn (pt 0) ∈ E) (h1 : p' ∈ E) : p ∈ E := by
  obtain ⟨A, B, hA, hB, hZ, h2, h3, h4⟩ := h
  obtain ⟨q, hq, h5, h6⟩ := meet_both hE hA hB (hEZ.trans hZ) ⟨_, h0, h2⟩ ⟨_, h1, h3⟩
  exact h4 q (hEZ hq) h5 h6 ▸ hq

theorem before_arc {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (h0 : γ 0 = J.e.turn (pt 0)) {c c' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) (h : c < c') :
    Before J (γ '' Icc 0 1) (γ c) (γ c') := by
  refine ⟨γ '' Icc 0 c, γ '' Icc c 1, (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_right hc.2))).isClosed,
    (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_left hc.1))).isClosed, ?_,
    h0 ▸ mem_image_of_mem _ ⟨le_rfl, hc.1⟩, mem_image_of_mem _ ⟨h.le, hc'.2⟩, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc hc.1 hc.2]
  · rintro _ - ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    have h1 := hγi ⟨hc.1.trans hv.1, hv.2⟩ ⟨hu.1, hu.2.trans hc.2⟩ e
    rw [le_antisymm hu.2 (h1 ▸ hv.1)]

theorem before_wall {Z : Set Sph} {t t' : Side}
    (ht' : ∀ q ∈ closure t.physicalRay, q ≠ J.e.turn pole → ∃ w : ℝ, 0 ≤ t'.sign * w ∧ J.e.turn q = realPt w)
    (hZ : Z ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay) {p p' : Sph} (hp : p ∈ J.e.near (-(20 * J.L)))
    {w w' : ℝ} (hw : 0 ≤ t'.sign * w) (e : J.e.turn p = realPt w) (e' : J.e.turn p' = realPt w') (h : |w| < |w'|) :
    Before J Z p p' := by
  have hc := (turnHomeo J.e).continuous
  have hop : IsOpen (pt '' Metric.ball (0 : ℂ) |w|) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hcl : IsClosed (pt '' Metric.closedBall (0 : ℂ) |w|) :=
    ((isCompact_closedBall (0 : ℂ) |w|).image OnePoint.continuous_coe).isClosed
  have hinv : ∀ q, J.e.turn (J.e.turn q) = q := (turnHomeo J.e).left_inv
  refine ⟨turnHomeo J.e ⁻¹' (pt '' Metric.closedBall (0 : ℂ) |w|), turnHomeo J.e ⁻¹' (pt '' Metric.ball (0 : ℂ) |w|)ᶜ,
    hcl.preimage hc, hop.isClosed_compl.preimage hc, fun q _ => ?_, ?_, ?_, ?_⟩
  · by_cases hq : turnHomeo J.e q ∈ pt '' Metric.ball (0 : ℂ) |w|
    · exact Or.inl (image_mono Metric.ball_subset_closedBall hq)
    · exact Or.inr hq
  · show J.e.turn (J.e.turn (pt 0)) ∈ pt '' Metric.closedBall (0 : ℂ) |w|
    rw [hinv]
    exact mem_image_of_mem _ (Metric.mem_closedBall_self (abs_nonneg _))
  · show J.e.turn p' ∉ pt '' Metric.ball (0 : ℂ) |w|
    rw [e']
    rintro ⟨z, hz, h1⟩
    obtain rfl := OnePoint.coe_injective h1
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
    exact lt_asymm h hz
  · intro q hqZ hq1 hq2
    obtain ⟨z, hz, h1⟩ := hq1
    have hz1 : ‖z‖ ≤ |w| := mem_closedBall_zero_iff.1 hz
    have hz2 : ‖z‖ = |w| := le_antisymm hz1 (not_lt.1 fun hlt => hq2 ⟨z, mem_ball_zero_iff.2 hlt, h1⟩)
    have hwb : |w| < Real.exp (20 * J.L) := by
      rw [near_eq_preimage, neg_neg] at hp
      obtain ⟨y, hy, h2⟩ := hp
      have h3 : y = (w : ℂ) := OnePoint.coe_injective (h2.trans e)
      rwa [h3, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hy
    have hqn : q ∈ J.e.near (-(20 * J.L)) := by
      rw [near_eq_preimage, neg_neg]
      exact ⟨z, mem_ball_zero_iff.2 (hz2 ▸ hwb), h1⟩
    have hqp : q ≠ J.e.turn pole := fun h => goal_out J.e _ (h ▸ hqn)
    obtain ⟨y, hy, h2⟩ := ht' q (hZ ⟨hqZ, hqn⟩) hqp
    have h3 : z = (y : ℂ) := OnePoint.coe_injective (h1.trans h2)
    rw [h3, Complex.norm_real, Real.norm_eq_abs] at hz2
    have h4 := same_abs hy hw hz2
    rw [← hinv q, h2, h4, ← e, hinv]

/-- **Two points of a shore are in order.** -/
theorem flank_order (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x) (t : Side) {p p' : Sph}
    (hp : p ∈ shoreOf J (x.key J) t) (hp' : p' ∈ shoreOf J (x.key J) t) (hW : p ∈ Win J) (hW' : p' ∈ Win J) (hne : p ≠ p') :
    Before J (flk J x t ∪ shoreOf J (x.key J) t) p p' ∨ Before J (flk J x t ∪ shoreOf J (x.key J) t) p' p := by
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · rw [shore_wall ht] at hp hp' ⊢
    obtain ⟨t', ht'⟩ := turn_ray J.e t
    have hZ : (flk J x t ∪ closure t.physicalRay) ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay := by
      rintro q ⟨h | h, hn⟩
      · exact (hf.wall t ht).1 ⟨h, hn⟩
      · exact h
    obtain ⟨w, hw, e⟩ := ht' p hp fun h => goal_out J.e _ (h ▸ hW)
    obtain ⟨w', hw', e'⟩ := ht' p' hp' fun h => goal_out J.e _ (h ▸ hW')
    rcases lt_trichotomy |w| |w'| with h | h | h
    · exact Or.inl (before_wall ht' hZ (win_sub hJ hW) hw e e' h)
    · refine absurd ((turnHomeo J.e).injective ?_) hne
      show J.e.turn p = J.e.turn p'
      rw [e, e', same_abs hw hw' h]
    · exact Or.inr (before_wall ht' hZ (win_sub hJ hW') hw' e' e h)
  · obtain ⟨γ, β, h1, h2, h3, h4, h5, h6, -, -⟩ := bar_arc ok hf hJ ht
    have hsub : γ '' Icc 0 β ⊆ γ '' Icc 0 1 := image_mono (Icc_subset_Icc_right h5.2)
    rw [shore_shield ht, h6] at hp hp' ⊢
    rw [← h3, union_eq_self_of_subset_right hsub]
    obtain ⟨c, hc, rfl⟩ := hsub hp
    obtain ⟨c', hc', rfl⟩ := hsub hp'
    rcases lt_trichotomy c c' with h | rfl | h
    · exact Or.inl (before_arc h1 h2 h4 hc hc' h)
    · exact absurd rfl hne
    · exact Or.inr (before_arc h1 h2 h4 hc' hc h)

end Lib.N11_4Wlk.Rus
end IGBlueprint
