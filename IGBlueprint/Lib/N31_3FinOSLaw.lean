import IGBlueprint.Lib.N31_3FinOSGeo
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N26_1Final

/-!
# Node 31.3, one seed: the field at one exit

`exit_split`: under the law of a flow line stopped at the exit from `A`, the field on a test of mass one in an annulus about
the seed is a function `B` of the stopped trace, plus the period times the index times a factor `u` which depends on the trace
only and is close to one, plus an error with a small second moment.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

variable {k : ℝ} {W A : Window} {m : ℂ → ℝ}

theorem unique_exit (hk : flowing k) (hD : properData W m) (hA : exitWindow A W) : UniqueExit (sd k) W m A :=
  fun _ _ h h' => ((IGBlueprint.n22_1 (sd k) W m (flow_good k hk) hD).1 A hA).1.unique h h'

/-- The separators are passive up to the exit. -/
theorem passive_exit (hk : flowing k) (hD : properData W m) (hA : exitWindow A W) :
    ∀ᵐ x ∂exitJoint (sd k) m A W, x.1.passiveTo (x.1.exitTime A) := by
  have hp := flow_good k hk
  have hent : IsEntrance (sd k) (entrance (sd k)) := Classical.epsilon_spec (IGBlueprint.n21_2 _ hp).2
  obtain ⟨O, hO, hAO⟩ := exists_outer hD hA
  exact passive_of_existsExit hp hent.1.1 hA hO (existsExit _ hp W m hD A O hA hO hAO) (unique_exit hk hD hA)

/-- The trace leaves no room for circles about the seed inside `A`: the Green variance of an annulus test. -/
theorem ae_green_annulus (hD : properData W m) (hA : exitWindow A W) {p : Seed}
    (hJ : ExitPrescription p m A (exitJoint p m A W)) (q : LQGMetric.TestC) {a b : ℝ} (ha : 0 < a)
    (hq : tsupport (q : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a b}) (hb : closedBall 0 b ⊆ points A) :
    ∀ᵐ x ∂exitJoint p m A W, IsClosed (x.1.exitPath A).finiteTrace ∧
      greenCov (points W \ (x.1.exitPath A).finiteTrace) q q ≤ (2 * π) ^ 3 * N26_3Fin.wsq q 0 := by
  filter_upwards [ae_adm hJ] with x hx
  have hs := N26_3Fin.starts_of_adm hx
  rw [show (x.1.exitPath A).finiteTrace = _ from finiteTrace_prefix (hx.geometricTo_le le_rfl)]
  set T := x.1.exitTime A
  have hc := N26_3Fin.compact_trace hs T
  have hsub := hx.trace_subset hA.1 le_rfl
  refine ⟨hc.isClosed, ?_⟩
  have hne : ((sv W (x.1.trace T) hc.isClosed : Window) : Set ℂ).Nonempty := by
    by_contra hno
    have h1 : points W ⊆ x.1.trace T := fun z hz => by
      by_contra hzT
      exact hno ⟨z, hz, hzT⟩
    have h2 : points W = x.1.trace T := h1.antisymm (hsub.trans hA.2.2.2)
    have h3 : IsClopen (points W) := ⟨h2 ▸ hc.isClosed, W.isOpen⟩
    exact hD.2.2.2.1 (TopologicalSpace.Opens.ext (h3.eq_univ ⟨0, hD.2.2.1⟩))
  refine N26_3Fin.green_annulus (A := sv W (x.1.trace T) hc.isClosed) (anch_of_adm (adm_mono hD.1.2 (sv_le _)) hne) hne q ha
    (by simpa only [sub_zero] using hq) fun ρ hρ => ?_
  obtain ⟨w, hw, hwK⟩ := N30_2AnnulusSequence.exists_sphere_mem_of_connected
    (trace_isConnected hx.tendsto hx.continuous_η.continuousOn (t := T)).isPreconnected (mem_insert _ _) (R := b)
    ⟨x.1.η T, mem_insert_of_mem _ ⟨T, mem_Iic.2 le_rfl, rfl⟩, by
      by_contra h
      exact hx.leaves.1 (hb (mem_closedBall.2 (not_le.1 h).le))⟩ (ha.trans hρ.1).le hρ.2.le
  exact ⟨w, hw, fun h => h.2 hwK⟩

/-- **The field at one exit.** -/
theorem exit_split (hk : flowing k) (hD : properData W m) (hA : exitWindow A W) {g : ℂ → ℝ}
    (hg : plateau (closure (points A)) W g 1) (q : LQGMetric.TestC) {a b : ℝ} (ha : 0 < a)
    (hq : tsupport (q : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a b}) (hb : closedBall 0 b ⊆ points A) (hq1 : ∫ w, q w = 1)
    (φ : Test W) (hφ : ∀ w, φ w = q w) :
    ∃ (D : ExitPair W → ℝ) (B u : Curve → ℝ), AEMeasurable D (exitJoint (sd k) m A W) ∧
      eLpNorm D 2 (exitJoint (sd k) m A W) ≤ ENNReal.ofReal (err q) ∧
      ∀ᵐ x ∂exitJoint (sd k) m A W, |u (x.1.exitPath A) - 1| ≤ err q * Real.sqrt (energy univ g) ∧
        x.2 φ = B (x.1.exitPath A) + period k * (x.1.index (x.1.exitTime A) : ℝ) * u (x.1.exitPath A) + D x := by
  have hp := flow_good k hk
  have hJ : ExitPrescription (sd k) m A (exitJoint (sd k) m A W) :=
    exitJoint_spec ((IGBlueprint.n22_1 (sd k) W m hp hD).1 A hA).1.exists
  set μ := exitJoint (sd k) m A W with hμ
  have hprob := hJ.1.1
  have hqφ : (φ : ℂ → ℝ) = q := funext hφ
  obtain ⟨gM, hgM, hGG, hturn⟩ := base hD hA hp.1 hJ (unique_exit hk hD hA) (passive_exit hk hD hA)
    (label_exit hA hJ hA.1 Subset.rfl)
  have htr := ae_green_annulus hD hA hJ q ha hq hb
  rw [← hqφ] at htr
  have hcg := N26_3Fin.cg_green (N21_3.readSigma_le _ _) hD.1.2 measurable_snd.aemeasurable (htr.mono fun _ h => h.1) hGG φ
  have hmom := N26_3Fin.moment_le (N21_3.readSigma_le _ _) hcg (htr.mono fun _ h => h.2)
  have hw : 0 ≤ (2 * π) ^ 3 * N26_3Fin.wsq q 0 := mul_nonneg (by positivity) (N26_3Fin.wsq_nonneg _ _)
  refine ⟨_, fun Z => gM (Z, 0) φ, fun Z => plateU W Z.finiteTrace g φ, hcg.meas,
    N26_3Fin.eLp_le_of_sq (Real.sqrt_nonneg _) (by rw [err, Real.sq_sqrt hw, hqφ]) hmom, ?_⟩
  filter_upwards [htr, ae_all_iff.2 (hturn g hg)] with x h1 h2
  constructor
  · refine abs_plate_le ⟨0, hD.2.2.1⟩ hD.1.2 h1.1 (zs_plateau hg) φ (by simpa only [hφ] using hq1) (fun w hw => ?_)
      (by simpa only [hqφ] using h1.2)
    obtain ⟨V, -, hV, h3⟩ := hg.2.2.2
    rw [hqφ] at hw
    exact h3 (hV (subset_closure (hb (mem_closedBall_zero_iff.2 (show ‖w‖ ∈ Ioo a b from hq hw).2.le))))
  · have h3 := h2 (-(x.1.index (x.1.exitTime A)))
    rw [add_neg_cancel, show (sd k).r = period k from flow_r k hk] at h3
    have h4 := congrArg (fun T : Fld W => T φ) h3
    have h5 : gM (x.1.exitPath A, 0) φ = gM (x.1.exitPath A, x.1.index (x.1.exitTime A)) φ +
        ((-(x.1.index (x.1.exitTime A)) : ℤ) * period k) * plateU W (x.1.exitPath A).finiteTrace g φ := h4
    show x.2 φ = gM (x.1.exitPath A, 0) φ + _ + (x.2 φ - gM (x.1.exitPath A, x.1.index (x.1.exitTime A)) φ)
    rw [h5]
    push_cast
    ring

end IGBlueprint.Lib.N31_3Fin
