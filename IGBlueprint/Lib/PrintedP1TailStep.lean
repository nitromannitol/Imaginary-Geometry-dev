import IGBlueprint.Lib.PrintedP1TailMoment
import IGBlueprint.Lib.PrintedIV1_1UniqueLaw

/-!
# The change of the grounded mean between two stops of one window

The path is stopped at two stopping times, the first not after the second and equal to the exit of a
smaller window read from the path up to the second. The field given either stopped lifted path has a
grounded mean, and on an event read from the first record the mean square of the difference of the two
means on a test is at most the drop of the Green form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N22_1 (liftRay)
open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.UpTo

variable {U : Window}

theorem good_liftRay_noLift {e : PlaneRay} (he : e ∈ Good) (t : ℝ) (n : ℤ) :
    liftRay (e.noLift t) n ∈ Good := by
  obtain ⟨hU, hη, hX⟩ := he
  refine ⟨?_, hη.comp (continuous_const.min continuous_id),
    hX.comp (continuous_const.min continuous_id)⟩
  show Continuous fun s => (fracTurn (e.U t) + (e.U (min s t) - e.U t)) + (n : ℝ) * fullTurn
  fun_prop

/-- A test against the field, with the Green form of an open subset of the window, after scaling. -/
theorem chars_of_greenGiven (hU : ZBAdmissible U) {J : Measure (ExitPair U)}
    {F : ExitPair U → ℝ × PlaneRay} {M : ExitPair U → Fld U} {A : ExitPair U → Set ℂ}
    (hG : GreenGiven J (readSigma J F) Prod.snd M A) (hA : ∀ᵐ x ∂J, IsOpen (A x) ∧ A x ⊆ points U)
    (ρ : Test U) (q : ℚ) :
    J[fun x => cis ((q : ℝ) * x.2 ρ)|readSigma J F] =ᵐ[J] fun x => charGaussian ((q : ℝ) * M x ρ)
      ((q : ℝ) ^ 2 * if IsOpen (A x) ∧ A x ⊆ points U then greenCov (A x) ρ ρ else 0) := by
  have h := hG.2.2 ((q : ℝ) • ρ)
  refine (show _ =ᵐ[J] _ from ?_).trans (h.trans ?_)
  · refine condExp_congr_ae (Eventually.of_forall fun x => ?_)
    show cis ((q : ℝ) * x.2 ρ) = cis (x.2 ((q : ℝ) • ρ))
    rw [map_smul, smul_eq_mul]
  · filter_upwards [hA] with x hx
    have hsm : greenCov (A x) (((q : ℝ) • ρ) : Test U) (((q : ℝ) • ρ) : Test U) =
        (q : ℝ) ^ 2 * greenCov (A x) ρ ρ := by
      let B : Window := ⟨_, hx.1⟩
      have hle : B ≤ U := hx.2
      show greenCov (points B) (((q : ℝ) • ρ) : Test U) (((q : ℝ) • ρ) : Test U) =
        (q : ℝ) ^ 2 * greenCov (points B) ρ ρ
      rw [IGBlueprint.Lib.N26_1Fin.greenCov_smul_left hU hle,
        IGBlueprint.Lib.N26_1Fin.greenCov_comm hU hle ρ (((q : ℝ) • ρ) : Test U),
        IGBlueprint.Lib.N26_1Fin.greenCov_smul_left hU hle]
      ring
    show charGaussian (M x ((q : ℝ) • ρ)) _ = charGaussian ((q : ℝ) * M x ρ) _
    rw [map_smul, smul_eq_mul, hsm, ite_eq_left hx]

/-- **The mean square of the change of the grounded mean between two stops.** -/
theorem two_stop_bound (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (V : Window) (hV : exitWindow V U) (J : Measure (ExitPair U))
    (hJ : PrintedExitPrescription p m V J) (V' : Window) (τ1 τ2 : PlaneRay → ℝ)
    (r1 : RecordStop (J.map Prod.fst) PlaneRay.past τ1)
    (r2 : RecordStop (J.map Prod.fst) PlaneRay.past τ2)
    (l1 : ∀ᵐ x ∂J, τ1 x.1 ≤ x.1.exitTime V) (l2 : ∀ᵐ x ∂J, τ2 x.1 ≤ x.1.exitTime V)
    (h12 : ∀ᵐ x ∂J, τ1 x.1 ≤ τ2 x.1)
    (hex : ∀ᵐ x ∂J, (x.1.absolute (τ2 x.1)).exitTime V' = τ1 x.1) :
    ∃ (N1 N2 : ExitPair U → ℤ) (M1 M2 : ExitPair U → Fld U),
      let e1 := fun x : ExitPair U => liftRay (x.1.noLift (τ1 x.1)) (N1 x)
      let e2 := fun x : ExitPair U => liftRay (x.1.noLift (τ2 x.1)) (N2 x)
      LiftAt p m J τ1 N1 ∧ LiftAt p m J τ2 N2 ∧
      (∀ᵐ x ∂J, (e2 x).absolute (τ1 x.1) = e1 x) ∧
      (∀ᵐ x ∂J, (e1 x).grounded p m (τ1 x.1) (M1 x)) ∧
      (∀ᵐ x ∂J, (e2 x).grounded p m (τ2 x.1) (M2 x)) ∧
      AEMeasurable M1 J ∧ AEMeasurable M2 J ∧
      ∀ (ρ : Test U) (S : Set (ℝ × PlaneRay)), MeasurableSet S → ∀ C : ℝ, 0 ≤ C →
        (∀ᵐ x ∂J, (τ1 x.1, e1 x) ∈ S →
          greenCov (points U \ x.1.trace (τ1 x.1)) ρ ρ
            ≤ greenCov (points U \ x.1.trace (τ2 x.1)) ρ ρ + C) →
        ∫⁻ x in {x | (τ1 x.1, e1 x) ∈ S}, ENNReal.ofReal ((M2 x ρ - M1 x ρ) ^ 2) ∂J
          ≤ ENNReal.ofReal C * J {x | (τ1 x.1, e1 x) ∈ S} := by
  have hJ' := hJ
  obtain ⟨hGFF, hadm, -⟩ := hJ'
  have : IsProbabilityMeasure J := hGFF.1
  have hbase : ∀ᵐ x ∂J, x.1 ∈ IGBlueprint.Lib.N20_0.planeCont ∧ x.1.stoppedAt V ∧
      x.1.geometricTo (x.1.exitTime V) := by
    filter_upwards [hadm] with x hx
    exact ⟨IGBlueprint.Lib.N22_1.continuous_stopped_plane hx.1 hx.2.1, hx.1, hx.2.1.1⟩
  have hPr : ∀ᵐ a ∂J.map Prod.fst, a ∈ IGBlueprint.Lib.N20_0.planeCont ∧ a.stoppedAt V ∧
      Tendsto a.η atBot (𝓝 0) := by
    refine IGBlueprint.Lib.N22_1.ae_fst_pred
      (A := fun a : PlaneRay => a ∈ IGBlueprint.Lib.N20_0.planeCont ∧ a.stoppedAt V ∧
        Tendsto a.η atBot (𝓝 0)) ?_
    filter_upwards [hbase] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hT := IGBlueprint.PrintedIV.Same.recordStop_exit_past hV.1 hPr
  obtain ⟨N1, hN1⟩ := lift_law p hp U m hU V hV J hJ τ1 r1 l1
  obtain ⟨N2, hN2⟩ := lift_law p hp U m hU V hV J hJ τ2 r2 l2
  obtain ⟨NT, hNT⟩ := lift_law p hp U m hU V hV J hJ _ hT (Eventually.of_forall fun _ => le_rfl)
  have s1 := IGBlueprint.PrintedIV.Same.lift_same_of_law lift_law p hp U m hU V hV J hJ τ1 r1 l1
    N1 NT hN1 hNT
  have s2 := IGBlueprint.PrintedIV.Same.lift_same_of_law lift_law p hp U m hU V hV J hJ τ2 r2 l2
    N2 NT hN2 hNT
  set e1 := fun x : ExitPair U => liftRay (x.1.noLift (τ1 x.1)) (N1 x) with he1
  set e2 := fun x : ExitPair U => liftRay (x.1.noLift (τ2 x.1)) (N2 x) with he2
  have back : ∀ᵐ x ∂J, (e2 x).absolute (τ1 x.1) = e1 x := by
    filter_upwards [s1, s2, h12] with x a b c
    change e1 x = _ at a
    change e2 x = _ at b
    rw [a, b, UpTo.absolute_absolute, min_eq_right c]
  have l1' := hN1
  have l2' := hN2
  obtain ⟨hF1, M1, g1, G1⟩ := hN1
  obtain ⟨hF2, M2, g2, G2⟩ := hN2
  refine ⟨N1, N2, M1, M2, l1', l2', back, g1, g2, G1.1, G2.1, fun ρ S hS C hC hd => ?_⟩
  set F1 : ExitPair U → ℝ × PlaneRay := fun x => (τ1 x.1, e1 x) with hF1d
  set F2 : ExitPair U → ℝ × PlaneRay := fun x => (τ2 x.1, e2 x) with hF2d
  change AEMeasurable F1 J at hF1
  change AEMeasurable F2 J at hF2
  change GreenGiven J (readSigma J F1) Prod.snd M1 (fun x => points U \ x.1.trace (τ1 x.1)) at G1
  change GreenGiven J (readSigma J F2) Prod.snd M2 (fun x => points U \ x.1.trace (τ2 x.1)) at G2
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := by
    filter_upwards [hbase] with x hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2⟩
  set H2 := hF2.mk F2 with hH2
  have mH2 : Measurable H2 := hF2.measurable_mk
  have eH2 : F2 =ᵐ[J] H2 := hF2.ae_eq_mk
  have mE : Measurable fun x => (H2 x).2 := measurable_snd.comp mH2
  set ν : Measure PlaneRay := J.map fun x => (H2 x).2 with hν
  have νgood : ∀ᵐ e ∂ν, e ∈ Good := by
    refine (ae_map_iff mE.aemeasurable measurableSet_good).2 ?_
    filter_upwards [hgood, eH2] with x hx h
    rw [← h]
    exact good_liftRay_noLift hx _ _
  have mg := aemeasurable_exitTime νgood V'
  set g := mg.mk _ with hg
  have mh := aemeasurable_absolute νgood (τ := g) mg.measurable_mk.aemeasurable
  set h := mh.mk _ with hh
  set ψ : ℝ × PlaneRay → ℝ × PlaneRay := fun y => (g y.2, h y.2) with hψ
  have mψ : Measurable ψ := (mg.measurable_mk.comp measurable_snd).prodMk
    (mh.measurable_mk.comp measurable_snd)
  set H1 : ExitPair U → ℝ × PlaneRay := fun x => ψ (H2 x) with hH1
  have mH1 : Measurable H1 := mψ.comp mH2
  have eH1 : F1 =ᵐ[J] H1 := by
    filter_upwards [ae_of_ae_map mE.aemeasurable mg.ae_eq_mk,
      ae_of_ae_map mE.aemeasurable mh.ae_eq_mk, eH2, back, hex] with x a b c d f
    change (H2 x).2.exitTime V' = g (H2 x).2 at a
    change (H2 x).2.absolute (g (H2 x).2) = h (H2 x).2 at b
    have e : (H2 x).2 = e2 x := by rw [← c]
    have a' : g (H2 x).2 = τ1 x.1 := by
      rw [← a, e, ← f]
      exact exitTime_of_eta rfl V'
    show (τ1 x.1, e1 x) = (g (H2 x).2, h (H2 x).2)
    rw [← b, a', e, d]
  have hA : ∀ (τ : PlaneRay → ℝ), ∀ᵐ x ∂J,
      IsOpen (points U \ x.1.trace (τ x.1)) ∧ points U \ x.1.trace (τ x.1) ⊆ points U := by
    intro τ
    filter_upwards [hbase] with x hx
    exact ⟨U.isOpen.sdiff (IGBlueprint.PrintedIV.Same.isCompact_trace_cont hx.1.1.2 hx.2.2.1
      _).isClosed, sdiff_subset⟩
  set v1 : ExitPair U → ℝ := fun x =>
    if IsOpen (points U \ x.1.trace (τ1 x.1)) ∧ points U \ x.1.trace (τ1 x.1) ⊆ points U then
      greenCov (points U \ x.1.trace (τ1 x.1)) ρ ρ else 0 with hv1
  set v2 : ExitPair U → ℝ := fun x =>
    if IsOpen (points U \ x.1.trace (τ2 x.1)) ∧ points U \ x.1.trace (τ2 x.1) ⊆ points U then
      greenCov (points U \ x.1.trace (τ2 x.1)) ρ ρ else 0 with hv2
  have v0 : ∀ (B : Set ℂ), 0 ≤ if IsOpen B ∧ B ⊆ points U then greenCov B ρ ρ else 0 := fun B => by
    split_ifs with hB
    · exact IGBlueprint.Lib.N26_1Fin.greenCov_nonneg (A := ⟨B, hB.1⟩) hU.1.2 hB.2 ρ
    · exact le_rfl
  have vle : ∀ (B : Set ℂ), IsOpen B ∧ B ⊆ points U →
      (if IsOpen B ∧ B ⊆ points U then greenCov B ρ ρ else 0) ≤ greenCov (points U) ρ ρ :=
    fun B hB => by
      rw [ite_eq_left hB]
      exact IGBlueprint.Lib.N26_1Fin.greenCov_le (A := ⟨B, hB.1⟩) hU.1.2 hB.2 ρ
  have c1 : ∀ q : ℚ, J[fun x => cis ((q : ℝ) * x.2 ρ)|readSigma J H1] =ᵐ[J]
      fun x => charGaussian ((q : ℝ) * M1 x ρ) ((q : ℝ) ^ 2 * v1 x) := fun q => by
    rw [← IGBlueprint.Lib.N22_1Fin.readSigma_congr eH1]
    exact chars_of_greenGiven hU.1.2 G1 (hA τ1) ρ q
  have c2 : ∀ q : ℚ, J[fun x => cis ((q : ℝ) * x.2 ρ)|readSigma J H2] =ᵐ[J]
      fun x => charGaussian ((q : ℝ) * M2 x ρ) ((q : ℝ) ^ 2 * v2 x) := fun q => by
    rw [← IGBlueprint.Lib.N22_1Fin.readSigma_congr eH2]
    exact chars_of_greenGiven hU.1.2 G2 (hA τ2) ρ q
  have mX : Measurable fun x : ExitPair U => x.2 ρ :=
    (LQGMetric.measurable_distOn_apply ρ).comp measurable_snd
  have key := sq_mean_drop (P := J) (H1 := H1) (H2 := H2) mH1 mH2 mψ
    (Eventually.of_forall fun _ => rfl) (X := fun x => x.2 ρ) (M1 := fun x => M1 x ρ)
    (M2 := fun x => M2 x ρ) (v1 := v1) (v2 := v2) mX (fun x => v0 _) (fun x => v0 _) c1 c2
    (K := greenCov (points U) ρ ρ) (C := C) ((hA τ1).mono fun x hx => vle _ hx)
    ((hA τ2).mono fun x hx => vle _ hx) hS (by
      filter_upwards [hd, eH1, hA τ1, hA τ2] with x a b c d hx
      rw [← b] at hx
      have := a hx
      simp only [hv1, hv2]
      rwa [ite_eq_left c, ite_eq_left d])
  have sets : ({x | F1 x ∈ S} : Set (ExitPair U)) =ᵐ[J] (H1 ⁻¹' S : Set (ExitPair U)) := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [eH1] with x hx
    show F1 x ∈ S ↔ H1 x ∈ S
    rw [hx]
  change ∫⁻ x in {x | F1 x ∈ S}, _ ∂J ≤ ENNReal.ofReal C * J {x | F1 x ∈ S}
  rw [setLIntegral_congr sets, measure_congr sets]
  exact key

end IGBlueprint.PrintedIV.Tail
