import IGBlueprint.Lib.N79_1CovKer

/-!
# `ReachStep` of node 79.1: a corner, read as the exit of a pocket

`corner_kernel` is `N79_1Cov.exit_kernel` with a weaker hypothesis on the law: only the field of the pocket near the exit (off some ball in the coordinate of
the pocket) has to be absolutely continuous with respect to the field with constant data. So the pocket may be an auxiliary one, whose flank is an arc
near the exit only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor)
open IGBlueprint.Lib.N79_1Cov

variable {p : Pocket} {c : Curve} {k C : ℝ}

theorem corner_kernel (hp : p.ofChord c) (hk : flowing k) (h41 : Local41 k) {b : Steps} (hb : b.valid) {u θ M : ℝ} (hM : 0 < M)
    (hC : C ≠ p.side.sign * lam k) (hF : FlankWord p.side.opp 1 (wor p.side k C))
    (hconst : ∀ x ∈ p.side.ray, M < |x| → (pst hp (b.word k u θ) k).value x = C)
    {ρ v : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop atTop) (hy : ∀ n, p.atReal (p.side.sign * ρ n) = v n - u)
    (hvr : ∀ n, (b.word k (v n) θ).ready) (Φ : ∀ n, Fam k (b.word k (v n) θ)) {μ : Measure HField}
    (hHm : AEMeasurable (p.inPocket k) μ)
    (hG : ∀ R, M < R → μ.map (fun h => restrictField (offW R) (p.inPocket k h)) ≪ (fla p.side C (lam k)).law.map (restrictField (offW R)))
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
  have hQ2 : ∀ᵐ h ∂μ, Q (restrictField (offW R) (p.inPocket k h)) :=
    ae_of_ae_map (hrm.comp_aemeasurable hHm) ((hG R hMR).ae_le hQ1)
  filter_upwards [hQ2, ae_all_iff.2 hgood] with h ⟨n, hn, e, he, he0, het, hSe⟩ hg
  exact ⟨n, exit_det hp (hρ0 n) (hK n hn) (hsur n hn) (rad_mono one_pos) (fun x hx => rad_exists hx) he0 het he
    fun m => hS2 n hn h e m (hg n) he0 het (hSe m)⟩

end IGBlueprint.Lib.N79_1FedRch
