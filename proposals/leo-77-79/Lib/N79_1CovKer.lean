import IGBlueprint.Lib.N79_1CovBas
import IGBlueprint.Lib.N79_1Angle

/-!
# The corner at the exit of a pocket: under the conditional law

`exit_kernel`: under a law of the field for which the field of the pocket `p` is the Gaussian field of node 4.5, when the data near the exit are a
constant `C` between the two critical heights: for base points `s ρ n` with `ρ n → ∞`, almost surely for each `R` the line of the field from
one of these points reaches the open arc of the pocket, and stays in the image of `{‖ζ‖ > R}` until then.

The property is one of the field of the pocket off a ball. There this field and the field with constant data have the same null sets
(`ext_equiv`), and for constant data it is `ae_far_base`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor)

local notation "I" => unitInterval

variable {p : Pocket} {c : Curve} {k C : ℝ}

/-- The curve `d`, seen from `y`, reaches the open arc of the pocket and stays in the image of `{‖ζ‖ > R}` until then. -/
def Rch (p : Pocket) (y R : ℝ) (d : Curve) : Prop :=
  ∃ s ∈ I, translate y (d.run s) ∈ bank p.chart p.side.opp ∧
    ∀ u ∈ Icc 0 s, ∃ ζ : ℂ, pt ζ ∈ closure half ∧ R < ‖ζ‖ ∧ translate y (d.run u) = p.chart (pt ζ)

/-- The law of the field of the pocket. -/
theorem law_pocket (hp : p.ofChord c) (w : Word) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights w k) (p.changes w)) :
    Measurable (p.inPocket k) ∧ μ.map (p.inPocket k) = (pst hp w k).law := by
  refine ⟨hG.1, ?_⟩
  have hv := pst_valid hp w k
  have hG' : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (pst hp w k).value ((pst hp w k).changes : Set ℝ) := by
    rw [show ((pst hp w k).changes : Set ℝ) = p.changes w from (N4_5J.changes_finite hp w).coe_toFinset]; exact hG
  have hm := N42_1WordField.steps_mean_spec hv
  have he := InteractingSLE.Exist.map_eq_of_isGFFWithBoundaryData hG' (N42_1WordField.gffLaw_boundary (pst hp w k).changes.finite_toSet hm) hm
  rw [Measure.map_id] at he
  exact he

theorem exit_kernel (hp : p.ofChord c) (hk : flowing k) (h41 : Local41 k) {b : Steps} (hb : b.valid) {u θ M : ℝ} (hM : 0 < M)
    (hC : C ≠ p.side.sign * lam k) (hF : FlankWord p.side.opp 1 (wor p.side k C))
    (hconst : ∀ x ∈ p.side.ray, M < |x| → (pst hp (b.word k u θ) k).value x = C)
    {ρ v : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop atTop) (hy : ∀ n, p.atReal (p.side.sign * ρ n) = v n - u)
    (hvr : ∀ n, (b.word k (v n) θ).ready) (Φ : ∀ n, Fam k (b.word k (v n) θ)) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights (b.word k u θ) k) (p.changes (b.word k u θ)))
    (hgood : ∀ n, ∀ᵐ h ∂μ, (Φ n).good (shiftField (v n - u) h)) :
    ∀ᵐ h ∂μ, ∀ R : ℝ, ∃ n, Rch p (v n - u) R (graphPath k (b.word k (v n) θ) (shiftField (v n - u) h)) := by
  have hk0 := hk.1
  suffices H : ∀ m : ℕ, ∀ᵐ h ∂μ, ∃ n, Rch p (v n - u) (m + M + 1) (graphPath k (b.word k (v n) θ) (shiftField (v n - u) h)) by
    filter_upwards [ae_all_iff.2 H] with h hh R
    obtain ⟨m, hm⟩ := exists_nat_gt R
    obtain ⟨n, s, hs, h1, h2⟩ := hh m
    refine ⟨n, s, hs, h1, fun r hr => ?_⟩
    obtain ⟨ζ, a1, a2, a3⟩ := h2 r hr
    exact ⟨ζ, a1, by linarith, a3⟩
  intro m
  set R : ℝ := m + M + 1 with hRd
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hMR : M < R := by linarith
  set d := fla p.side C (lam k) with hdd
  have hdv : d.valid := fla_valid _ _ _
  choose G hK hsur S hS1 hS2 using fun n (hn : R < ρ n) => one_base hp hk h41 hb hM hMR hn hC hF hconst (hy n) (hvr n) (Φ n)
  -- the property of the field off the ball
  let Q : Fld (offW R) → Prop := fun X => ∃ n, ∃ hn : R < ρ n, ∃ e : Curve, Exi p.side (ρ n) (R + 1) e ∧ e.run 0 = pt 0 ∧ e.trace ⊆ closure half ∧
    ∀ m, S n hn m X e
  have hgeo : ∀ n, ∀ᵐ g ∂d.law, (graphPath k (d.word k (p.side.sign * ρ n) 0) (shiftField (p.side.sign * ρ n) g)).start = pt 0 ∧
      (graphPath k (d.word k (p.side.sign * ρ n) 0) (shiftField (p.side.sign * ρ n) g)).trace ⊆ closure half := fun n => by
    have hwo := N5_2.word_ordered d k (p.side.sign * ρ n) 0
    have h1 := ae_graph hk0 hwo (N4_1.ae_paired_geom hk0 hwo)
    rw [← (N62_6Fin.Qk.law_mvf hk hdv (p.side.sign * ρ n) 0).2] at h1
    filter_upwards [ae_of_ae_map (N62_6Fin.Qk.law_mvf hk hdv (p.side.sign * ρ n) 0).1 h1] with g hg
    rw [mvf_zero] at hg; exact hg
  have hQ0 : ∀ᵐ g ∂d.law, Q (restrictField (offW R) g) := by
    have h1 : ∀ᵐ g ∂d.law, ∀ n, ∀ hn : R < ρ n, ∀ m, S n hn m (restrictField (offW R) g)
        (graphPath k (d.word k (p.side.sign * ρ n) 0) (shiftField (p.side.sign * ρ n) g)) :=
      ae_all_iff.2 fun n => by
        by_cases hn : R < ρ n
        · filter_upwards [hS1 n hn] with g hg _ using hg
        · exact Eventually.of_forall fun g hn' => absurd hn' hn
    filter_upwards [h1, ae_all_iff.2 hgeo, ae_far_base hk hC hF hρ0 hρ] with g g1 g2 g3
    obtain ⟨n, hn, he⟩ := g3 (R + 1)
    have hn' : R < ρ n := by linarith
    exact ⟨n, hn', _, he, (g2 n).1, (g2 n).2, g1 n hn'⟩
  have hdP : IsProbabilityMeasure d.law := N42_1Fin.prob_law hk hdv
  have hrm : Measurable (restrictField (offW R) : HField → Fld (offW R)) := N2_3R.measurable_restrictField (offW_le R)
  have hQ1 : ∀ᵐ X ∂d.law.map (restrictField (offW R)), Q X := N79_1Angle.ae_map_of_ae hrm hQ0
  obtain ⟨hHm, hlaw⟩ := law_pocket hp (b.word k u θ) hG
  have heq := ext_equiv (M := M) (R := R) (pst_valid hp (b.word k u θ) k) hdv hM hMR fun x hx => by
    by_cases h : x ∈ p.side.ray
    · exact (hconst x h hx).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  have hQ2 : ∀ᵐ h ∂μ, Q (restrictField (offW R) (p.inPocket k h)) := by
    have h1 := ae_of_ae_map hrm.aemeasurable (heq.1.ae_le hQ1)
    rw [← hlaw] at h1
    exact ae_of_ae_map hHm.aemeasurable h1
  filter_upwards [hQ2, ae_all_iff.2 hgood] with h ⟨n, hn, e, he, he0, het, hSe⟩ hg
  exact ⟨n, exit_det hp (hρ0 n) (hK n hn) (hsur n hn) (rad_mono one_pos) (fun x hx => rad_exists hx) he0 het he
    fun m => hS2 n hn h e m (hg n) he0 het (hSe m)⟩

end IGBlueprint.Lib.N79_1Cov
