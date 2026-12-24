import IGBlueprint.Lib.N29_12FinRead
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.N26_1ModeRecovery
import IGBlueprint.Lib.N26_1FinLabel
import IGBlueprint.Lib.N22_1KernShift
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N30_2PlateProjection
import IGBlueprint.S28Graph

/-!
# IG IV 1.7: the exit coupling with a tilted field

For a proper domain: the coupling of the exit ray and the field, tilted by a compactly
supported test `θ`. The exit path is read from the field near the disc. The conditional law of
the field given the exit path and the number of turns of the ray is Gaussian.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N30_2PlateProjection
  IGBlueprint.Lib.N30_2AmbientCov IGBlueprint.Lib.N30_2EnergyDistribution

theorem coupled {k : ℝ} (hk : flowing k) {V C O D : Window} {m : ℂ → ℝ} (hD : properData D m)
    (hPr : Pr V C) (hO : properData O fun _ => 0) (hCO : insideCompactly C O)
    (hOD : insideCompactly O D) {G : ModField C (sd k).r → Curve} (hG : Spc k V C O G)
    (θ : zsSub (D : Set ℂ)) :
    ∃ (Q : Measure (ExitPair D)) (n : ExitPair D → ℤ) (g₀ : Curve × ℤ → Fld D)
      (rec : Curve → ℝ × PlaneRay),
      IsProbabilityMeasure Q ∧ N22_1Fin.StdAe Q ∧
      Q.map Prod.snd = (gffLaw D m).map (fun g => g + regular D θ.1) ∧
      Measurable n ∧ Measurable g₀ ∧ Measurable rec ∧
      (∀ᵐ x ∂Q, let t := x.1.exitTime V
        let Y := G (reduceField (sd k).r (restrictField C x.2))
        Y = x.1.exitPath V ∧ rec Y = (t, x.1.noLift t) ∧ n x = x.1.index t ∧
          N22_1Fin.Adm (sd k) V x.1 ∧ x.1.passiveTo t ∧ ∃ M₀ : Fld D, x.1.grounded (sd k) m t M₀ ∧
            ∀ φ : Test D, g₀ (Y, n x) φ
              = M₀ φ + greenCov (points D \ x.1.trace t) (cmTestOn θ) φ) ∧
      ∀ (φ : Test D) (B : Set Curve), MeasurableSet B →
        ∫ x in (fun x : ExitPair D => G (reduceField (sd k).r (restrictField C x.2))) ⁻¹' B,
            cis (x.2 φ) ∂Q
          = ∫ x in (fun x : ExitPair D => G (reduceField (sd k).r (restrictField C x.2))) ⁻¹' B,
            charGaussian (g₀ (G (reduceField (sd k).r (restrictField C x.2)), n x) φ)
              (greenCov (points D \ x.1.trace (x.1.exitTime V)) φ φ) ∂Q := by
  -- the windows
  have hCO' : C ≤ O := subset_closure.trans hCO.2
  have hOD' : O ≤ D := subset_closure.trans hOD.2
  have hCD : C ≤ D := hCO'.trans hOD'
  have hVC : insideCompactly V C := hPr.2.2.2.1
  have hVexit : exitWindow V D := ⟨hPr.1, hPr.2.1, hVC.1, hVC.2.trans hCD⟩
  have hCexit : exitWindow C D :=
    ⟨hVC.2 (subset_closure hPr.1), hPr.2.2.1, hCO.1, hCO.2.trans hOD'⟩
  have hVO : exitWindow V O := ⟨hPr.1, hPr.2.1, hVC.1, hVC.2.trans hCO'⟩
  have hgood : (sd k).good := N26_1.flow_seed_good hk
  have H22 : N25_1Fin.H22 := N22_1Fin.n22_1_of
  have hUniq : N26_1.ExitUniquePremise (sd k) D m := fun W hW =>
    ((H22 _ _ _ hgood hD).1 W hW).1
  -- the coupling
  set J := exitJoint (sd k) m V D with hJdef
  have hJ : ExitPrescription (sd k) m V J := N26_1.exitJoint_spec_of_premise hUniq hVexit
  have hJp : IsProbabilityMeasure J := hJ.1.1
  have hUz : ZBAdmissible D := hD.1.2
  have hml : LocallyIntegrableOn m (points D) := N22_1Fin.locallyIntegrableOn_of_proper hD
  have hPass : ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V) :=
    N26_1.exitJoint_passive_ae hgood hD hVexit hCexit hVC hUniq
  have hτs : exitStop V J fun e => e.exitTime V :=
    N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hJ)
  obtain ⟨M₀, hgr, hGG⟩ := hJ.2.2 _ hτs
  obtain ⟨-, rec, hrec, hrecae⟩ := N26_1.recovers_noLift_of_prefix hJ hPass hτs
  have hadm := N22_1Fin.ae_adm hJ
  -- the number of turns
  have hidx : AEMeasurable (fun x : ExitPair D => x.1.index (x.1.exitTime V)) J :=
    (N26_1Fin.aemeasurable_index hJ
      (N22_1Fin.aemeasurable_exitTime (N26_1Fin.ae_ray hJ) V)).comp_aemeasurable
      measurable_fst.aemeasurable
  obtain ⟨n, hn, hne⟩ : ∃ n : ExitPair D → ℤ, Measurable n ∧
      ∀ᵐ x ∂J, x.1.index (x.1.exitTime V) = n x :=
    ⟨hidx.mk _, hidx.measurable_mk, hidx.ae_eq_mk⟩
  -- the path read from the field
  set Y : ExitPair D → Curve :=
    fun x => G (reduceField (sd k).r (restrictField C x.2)) with hYdef
  have hred : Measurable fun H : Fld C => G (reduceField (sd k).r H) :=
    hG.1.comp (N22_1Fin.measurable_reduceField _)
  have hY : Measurable Y := hred.comp ((N2_3R.measurable_restrictField hCD).comp measurable_snd)
  have hJsnd : J.map Prod.snd = gffLaw D m := N22_1Fin.gff_map_eq hD hJ.1
  have hL : ∀ᵐ x ∂J, Y x = x.1.exitPath V := by
    set l := N28_4Fin.lg hk (n28_3 k 0 0 hk (by linarith [chi_pos' hk])).2.2.1 V C with hl
    have hlg := spc_lg hk (n28_3 k 0 0 hk (by linarith [chi_pos' hk])).2.2.1 hPr hO hCO
    have h1 : ∀ᵐ H ∂(gffLaw O fun _ => 0).map (restrictField (U := O) C),
        G (reduceField (sd k).r H) = l (reduceField (sd k).r H) := by
      have hJO := (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hgood hO).pres V hVO
      have hA : MeasurableSet {H : Fld C |
          G (reduceField (sd k).r H) = l (reduceField (sd k).r H)} :=
        measurableSet_eq_fun hred (hlg.1.comp (N22_1Fin.measurable_reduceField _))
      rw [← N22_1Fin.gff_map_eq hO hJO.1,
        Measure.map_map (N2_3R.measurable_restrictField hCO') measurable_snd]
      refine (ae_map_iff
        ((N2_3R.measurable_restrictField hCO').comp measurable_snd).aemeasurable hA).2 ?_
      filter_upwards [hG.2, hlg.2] with x h h'
      exact h.trans h'.symm
    have h2 := (N25_2.proper_equiv_ref (U := D) (W := O) (V := C) hUz hD.2.2.2.2 hOD' hCO.1
      hCO.2 ⟨0, hO.2.2.1⟩).1.ae_le h1
    rw [← hJsnd, Measure.map_map (N2_3R.measurable_restrictField hCD) measurable_snd] at h2
    have h3 := ae_of_ae_map
      ((N2_3R.measurable_restrictField hCD).comp measurable_snd).aemeasurable h2
    have h4 := N28_4Fin.ae_exit_local hk (n28_3 k 0 0 hk (by linarith [chi_pos' hk])).2.2.1 hD hPr
      (hCexit.2.2 : insideCompactly C D)
    filter_upwards [h3, h4] with x h3 h4
    exact h3.trans h4
  -- the tilt
  set Q := J.withDensity fun x => ENNReal.ofReal (N26_1Fin.dens m θ 1 x.2) with hQdef
  have hQp : IsProbabilityMeasure Q := N26_1Fin.isProb_dens hUz hml hJ.1 θ 1
  have hQJ : Q ≪ J := withDensity_absolutelyContinuous _ _
  have hdm : Measurable fun g : Fld D => ENNReal.ofReal (N26_1Fin.dens m θ 1 g) :=
    ENNReal.measurable_ofReal.comp (N22_1Kern.measurable_dens _ _)
  have hJQ : J ≪ Q := by
    refine withDensity_absolutelyContinuous' (hdm.comp measurable_snd).aemeasurable
      (ae_of_all _ fun x => ?_)
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have hQsnd : Q.map Prod.snd = (gffLaw D m).map fun g => g + regular D θ.1 := by
    have e1 : Q.map Prod.snd
        = (gffLaw D m).withDensity fun g => ENNReal.ofReal (N26_1Fin.dens m θ 1 g) := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply measurable_snd hs, hQdef,
        withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs, ← hJsnd,
        setLIntegral_map hs hdm measurable_snd]
    have e2 := N22_1Kern.tilt_map hD (N25_2.gff_gffLaw hUz hml) θ 1
    rw [e1]
    conv_rhs => rw [← e2]
    rw [Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
    have e3 : (fun g : Fld D => g + regular D θ.1) ∘
        (fun g : Fld D => g + (-(1 : ℝ)) • regular D θ.1) = id := by
      funext g
      show g + (-(1 : ℝ)) • regular D θ.1 + regular D θ.1 = g
      rw [neg_one_smul, neg_add_cancel_right]
    rw [e3, Measure.map_id]
  -- the Gaussian conditional law under the tilt
  set H : ExitPair D → ℝ × PlaneRay :=
    fun x => (x.1.exitTime V, x.1.absolute (x.1.exitTime V)) with hHdef
  have hle : readSigma J H ≤ (inferInstance : MeasurableSpace (ExitPair D)) := N21_3.readSigma_le J H
  set N : ExitPair D → Fld D := fun x => M₀ x + (1 : ℝ) •
    plateProj D (x.1.trace (x.1.exitTime V)) θ.1 with hNdef
  have hNφ : ∀ᵐ x ∂J, ∀ φ : Test D, N x φ = M₀ x φ
      + greenCov (points D \ x.1.trace (x.1.exitTime V)) (cmTestOn θ) φ := by
    filter_upwards [hadm] with x hx φ
    have hK := N21_3.isClosed_trace x.1 (x.1.exitTime V) hx.tendsto hx.continuous_η.continuousOn
    show M₀ x φ + (1 : ℝ) * plateProj D
      (x.1.trace (x.1.exitTime V)) θ.1 φ = _
    rw [one_mul, N30_2PlateProjection.plateProj_apply hD.1.1 hUz hK, N26_1Fin.coe_cmTestOn]
  have h1 : GreenGiven Q (readSigma J H) Prod.snd N
      fun x => points D \ x.1.trace (x.1.exitTime V) := by
    refine N26_1Fin.greenGiven_tilt (N := N) hle measurable_snd hUz
      (N26_1Fin.holes_trace hadm fun e => e.exitTime V) hGG (cmTestOn θ)
      (N26_1Fin.gff_exp hJ.1 _) 1 _ hQp ?_
    filter_upwards [hNφ] with x hx φ
    rw [one_mul]
    exact hx φ
  -- the history is the path with the number of turns
  set F : ExitPair D → Curve × ℤ := fun x => (Y x, n x) with hFdef
  have hsig : readSigma J H = readSigma Q F := by
    rw [← N26_1.readSigma_prefix_index_eq hJ hPass hτs]
    refine Eq.trans (N26_1.readSigma_congr ?_) (N26_1Fin.readSigma_equiv hQJ hJQ _).symm
    filter_upwards [hL, hne] with x hx hx'
    exact Prod.ext hx.symm hx'
  obtain ⟨g₀, hg₀, hNg⟩ : ∃ g₀ : Curve × ℤ → Fld D, Measurable g₀ ∧
      ∀ᵐ x ∂Q, N x = g₀ (F x) := by
    have : Nonempty (Fld D) := ⟨0⟩
    have : StandardBorelSpace (Fld D) := LQGMetric.standardBorelSpace_distOn D
    refine N22_1Fin.known_factor (P := Q) fun B hB => ?_
    have h := h1.2.1 B hB
    rw [hsig] at h
    exact N22_1Fin.known_read h
  refine ⟨Q, n, g₀, rec, hQp, N22_1Fin.stdAe_pair (hQJ.ae_le (N22_1Fin.ae_good hJ)), hQsnd,
    hn, hg₀, hrec, ?_, fun φ B hB => ?_⟩
  · filter_upwards [hQJ.ae_le hL, hQJ.ae_le hrecae, hQJ.ae_le hne, hQJ.ae_le hadm,
      hQJ.ae_le hgr, hQJ.ae_le hNφ, hNg, hQJ.ae_le hPass] with x a b c d e f g h'
    refine ⟨a, ?_, c.symm, d, h', M₀ x, e, fun φ => ?_⟩
    · show rec (Y x) = _
      rw [a]
      exact b
    · show g₀ (F x) φ = _
      rw [← g]
      exact f φ
  · have hS : MeasurableSet[readSigma J H] (Y ⁻¹' B) := by
      rw [hsig]
      refine MeasurableSpace.measurableSet_generateFrom ⟨hY hB, F ⁻¹' (Prod.fst ⁻¹' B), ?_,
        ae_of_all _ fun x => Iff.rfl⟩
      exact MeasurableSpace.measurableSet_comap.2 ⟨_, measurable_fst hB, rfl⟩
    have hint : Integrable (fun x : ExitPair D => cis (x.2 φ)) Q := by
      refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
      · have : Measurable fun x : ExitPair D => x.2 φ :=
          (measurable_distOn_apply φ).comp measurable_snd
        unfold cis
        fun_prop
      · unfold cis
        exact (Complex.norm_exp_ofReal_mul_I _).le
    rw [← setIntegral_condExp hle hint hS]
    refine setIntegral_congr_ae (hY hB) ?_
    filter_upwards [h1.2.2 φ, hNg] with x hx hx' _
    refine hx.trans ?_
    rw [hx']

end IGBlueprint.PrintedP5
