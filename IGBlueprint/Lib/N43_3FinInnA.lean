import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N43_2FinLand
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N23_1SimplePrefix

/-!
# Node 43.3, the first arc: the level curves of a proper ray are simple for `k ≤ 8/3`

`ae_exit_simple`: transfer from the plane ray to the exit pair of a proper domain. `ae_level_simple`: the rays `halfRay`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem ae_entrance_simple (hk : flowing k) (hk' : k ≤ 8 / 3) :
    ∀ᵐ y ∂entrance (sd k), ∀ T, (y.1.prefixTo T).Simple := by
  have hav : avoid (sd k).q ≤ (sd k).ρ := by
    rw [rho_flow]
    show k / 2 - 2 ≤ 2 - k
    linarith
  have h1 := N23_1.ae_simple_lift_of_avoid (good hk) hk.2 hav
  rw [← N24_5.Closed.map_fst_entrance (good hk)] at h1
  filter_upwards [ae_nice (good hk) hk.2, ae_of_ae_map measurable_fst.aemeasurable h1] with y h2 h3 T
  exact (N23_1.prefix_simple_and_complement h3.1 h2.top (N23_1.path_simple_of_tip_inj h3.1 h2.top h3.2.2.1 h3.2.1) T).1

/-- **The stopped trace in a proper domain is simple.** -/
theorem ae_exit_simple (hk : flowing k) (hk' : k ≤ 8 / 3) {V O U : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) (hO : exitWindow O U) (hVO : insideCompactly V O) :
    ∀ᵐ x ∂exitJoint (sd k) m V U, (x.1.exitPath V).Simple := by
  have hac := N22_1Fin.exit_transfer (sd k) U m (good hk) hk.2 hU V O hV hO hVO
  have hent := N24_5.Closed.map_fst_entrance (good hk)
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  have hJ := E.pres V hV
  have hmeas : MeasurableSet {z : ModField O (sd k).r × Curve | z.2.Simple} := measurable_snd N4_5I.measurableSet_simple
  have hx : AEMeasurable (fun x : PlanePair (sd k) => x.1.exitPath V) (entrance (sd k)) :=
    ⟨fun x => N22_1Fin.exitCurve V x.1, (N22_1Fin.measurable_exitCurve V).comp measurable_fst,
      (N22_1Fin.ae_entrance_starts (good hk) hent).mono fun x hx => (N22_1Fin.exitCurve_eq V hx.1).symm⟩
  have hA : AEMeasurable (fun x : PlanePair (sd k) => x.2.part O) (entrance (sd k)) :=
    ((N22_1Fin.measurable_part (N21_2.seed_r_pos (good hk)) O).comp measurable_snd).aemeasurable
  have h1 : ∀ᵐ z ∂(entrance (sd k)).map (fun x : PlanePair (sd k) => (x.2.part O, x.1.exitPath V)), z.2.Simple :=
    (ae_map_iff (hA.prodMk hx) hmeas).2 ((ae_entrance_simple hk hk').mono fun x h => h _)
  have h9 : Measurable fun x : ExitPair U => reduceField (sd k).r (restrictField O x.2) :=
    (N22_1Fin.measurable_reduceField (sd k).r).comp ((N2_3R.measurable_restrictField hOU).comp measurable_snd)
  have hJr : AEMeasurable (fun x : ExitPair U => (reduceField (sd k).r (restrictField O x.2), x.1.exitPath V))
      (exitJoint (sd k) m V U) :=
    h9.aemeasurable.prodMk ⟨fun x => N22_1Fin.exitCurve V x.1, (N22_1Fin.measurable_exitCurve V).comp measurable_fst,
      (N22_1Fin.ae_adm hJ).mono fun x hx => (N22_1Fin.exitCurve_eq V (N22_1Fin.starts_of hx.good hx.tendsto)).symm⟩
  exact ae_of_ae_map hJr (hac.ae_le h1)

/-- **The level curves of the ray are simple.** -/
theorem ae_level_simple (hk : flowing k) (hk' : k ≤ 8 / 3) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ n, (Ray.code (around hWin z) (halfRay k θ b z h) n).Simple := by
  have hs := (N43_2Fin.version (θ := θ) hk hb hz).2
  have h1 := N43_1Fin.sample_proper (h := id) N43_1Fin.half_greenian.2.1 hs
  have hE := N43_1Fin.exitLaws_around hk N43_1Fin.half_greenian.1 N43_1Fin.half_greenian.2.1 N43_1Fin.half_greenian.2.2.1
    (N25_6Fin.mean_spec hb).1 hz (θ * (sd k).σ)
  have h2 : ∀ᵐ y ∂maximal (sd k) (around hWin z) (fun w => b.mean (w + z) + θ * (sd k).σ), ∀ n,
      (Ray.code (around hWin z) y.1 n).Simple := ae_all_iff.2 fun n => by
    have h3 := ae_exit_simple hk hk' hE.data (hE.ex.1 n).1 (hE.ex.1 (n + 1)).1 (hE.ex.1 n).2
    rw [← (hE.max.2.2 n).2] at h3
    exact ae_of_ae_map (hE.max.2.2 n).1 h3
  rw [← h1.2] at h2
  exact ae_of_ae_map h1.1 h2

end IGBlueprint.Lib.N43_3Fin
