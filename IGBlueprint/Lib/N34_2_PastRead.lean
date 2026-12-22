import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N21_1PairCode

/-!
Borel reads of the domain at a fixed radial time: containment of a compact set and the Green
energy of a test supported in the domain, as functions of the coded driving path.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N34_2
open IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode)

/-- A compact set lies in the radial domain at time `r`: a Borel condition on the coded path. -/
theorem measurableSet_compact_radialDomain (r : ℝ≥0) (K : Set ℂ) (hK : IsCompact K) :
    MeasurableSet {c : PCode | K ⊆ radialDomain (decodeAngle c) r} := by
  by_cases hKne : K.Nonempty
  · haveI : Nonempty K := hKne.to_subtype
    obtain ⟨K0, hK0_dense⟩ := TopologicalSpace.exists_dense_seq K
    let ρ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hρ_pos (k : ℕ) : 0 < ρ k := by
      dsimp only [ρ]
      have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hρ_lt (k : ℕ) : ρ k < 1 := by
      dsimp only [ρ]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hBne (k : ℕ) : (Metric.closedBall (0 : ℂ) (ρ k)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (hρ_pos k).le⟩
    have hQ (k : ℕ) : ∃ Q : ℕ → Metric.closedBall (0 : ℂ) (ρ k), DenseRange Q := by
      haveI : Nonempty (Metric.closedBall (0 : ℂ) (ρ k)) := (hBne k).to_subtype
      exact TopologicalSpace.exists_dense_seq _
    choose Q hQ_dense using hQ
    have heq : {c : PCode | K ⊆ radialDomain (decodeAngle c) r} =
        ⋃ k : ℕ, ⋂ j : ℕ, ⋂ n : ℕ, ⋃ m : ℕ,
          {c : PCode | dist (K0 j : ℂ) (diskInvRead (c, r, (Q k m : ℂ))) < 1 / ((n : ℝ) + 1)} := by
      ext c
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
      have hWc := IGBlueprint.Lib.RadSew.contW (continuous_decodeAngle c) r
      have hinv_cont : ContinuousOn (radialInv (decodeAngle c) r) D :=
        (radialInv_differentiableOn hWc).continuousOn
      have hQ_eq (k m : ℕ) : diskInvRead (c, r, (Q k m : ℂ)) =
          radialInv (decodeAngle c) r (Q k m : ℂ) := by
        have hD : (Q k m : ℂ) ∈ D := by
          change (Q k m : ℂ) ∈ Metric.ball (0 : ℂ) 1
          rw [Metric.mem_ball, dist_zero_right]
          exact (mem_closedBall_zero_iff.1 (Q k m).2).trans_lt (hρ_lt k)
        unfold diskInvRead; exact if_pos hD
      constructor
      · intro hsub
        have hcomp : IsCompact ((radialMap (decodeAngle c) r) '' K) :=
          hK.image_of_continuousOn
            ((radialMap_conformal hWc).1.continuousOn.mono hsub)
        have hsubD : (radialMap (decodeAngle c) r) '' K ⊆ D := by
          rintro _ ⟨z, hz, rfl⟩; exact radialMap_mem (hsub hz)
        obtain ⟨R0, hR0_lt, hR0_sub⟩ : ∃ R0 < (1 : ℝ),
            (radialMap (decodeAngle c) r) '' K ⊆ Metric.closedBall 0 R0 := by
          obtain ⟨w, hwK, hmax⟩ :=
            hcomp.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
          refine ⟨‖w‖, ?_, fun u hu => mem_closedBall_zero_iff.2 (hmax hu)⟩
          have := hsubD hwK
          rwa [D, Metric.mem_ball, dist_zero_right] at this
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - R0))
        have hR0_le : R0 ≤ ρ k := by
          dsimp only [ρ]
          have h1 : 1 / (1 - R0) < (k : ℝ) + 2 := hk.trans (by linarith)
          have h2 : 1 / ((k : ℝ) + 2) < 1 - R0 := by
            rw [div_lt_iff₀ (by linarith)] at h1
            rw [div_lt_iff₀ (by positivity)]
            linarith
          linarith
        refine ⟨k, fun j n => ?_⟩
        have hw_mem : radialMap (decodeAngle c) r (K0 j : ℂ) ∈ Metric.closedBall (0 : ℂ) (ρ k) :=
          Metric.closedBall_subset_closedBall hR0_le (hR0_sub ⟨(K0 j : ℂ), (K0 j).2, rfl⟩)
        have hcont_at : ContinuousWithinAt (radialInv (decodeAngle c) r)
            (Metric.closedBall 0 (ρ k)) (radialMap (decodeAngle c) r (K0 j : ℂ)) :=
          (hinv_cont _ (hsubD ⟨(K0 j : ℂ), (K0 j).2, rfl⟩)).mono
            (fun u hu => by
              change u ∈ Metric.ball (0 : ℂ) 1
              rw [Metric.mem_ball, dist_zero_right]
              exact (mem_closedBall_zero_iff.1 hu).trans_lt (hρ_lt k))
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 (hcont_at.tendsto.eventually
          (Metric.ball_mem_nhds _ hε))
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ : ∃ y ∈ range (Q k),
            dist (⟨_, hw_mem⟩ : Metric.closedBall (0 : ℂ) (ρ k)) y < δ :=
          Metric.mem_closure_iff.1 (hQ_dense k ⟨_, hw_mem⟩) δ hδ
        refine ⟨m, ?_⟩
        rw [hQ_eq k m]
        have hdist_w : dist (Q k m : ℂ) (radialMap (decodeAngle c) r (K0 j : ℂ)) < δ := by
          rw [dist_comm]
          exact hm
        have hval := hδb ⟨hdist_w, (Q k m).2⟩
        have hinv : radialInv (decodeAngle c) r (radialMap (decodeAngle c) r (K0 j : ℂ)) =
            (K0 j : ℂ) := (RadGen.invOn_radial hWc).2 (hsub (K0 j).2)
        have h' : dist (radialInv (decodeAngle c) r (Q k m : ℂ))
            (radialInv (decodeAngle c) r (radialMap (decodeAngle c) r (K0 j : ℂ))) <
            1 / ((n : ℝ) + 1) := hval
        rw [hinv, dist_comm] at h'
        exact h'
      · rintro ⟨k, hall⟩
        have hBsubD : Metric.closedBall (0 : ℂ) (ρ k) ⊆ D := fun u hu => by
          change u ∈ Metric.ball (0 : ℂ) 1
          rw [Metric.mem_ball, dist_zero_right]
          exact (mem_closedBall_zero_iff.1 hu).trans_lt (hρ_lt k)
        have himg_cl : IsClosed
            ((radialInv (decodeAngle c) r) '' Metric.closedBall (0 : ℂ) (ρ k)) :=
          ((isCompact_closedBall (0 : ℂ) (ρ k)).image_of_continuousOn
            (hinv_cont.mono hBsubD)).isClosed
        have hK0_mem : ∀ j : ℕ,
            (K0 j : ℂ) ∈ (radialInv (decodeAngle c) r) '' Metric.closedBall (0 : ℂ) (ρ k) := by
          intro j
          rw [← himg_cl.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨m, hm⟩ := hall j n
          rw [hQ_eq k m] at hm
          exact ⟨radialInv (decodeAngle c) r (Q k m : ℂ), ⟨(Q k m : ℂ), (Q k m).2, rfl⟩,
            hm.trans hn⟩
        intro z hzK
        have hz_img : z ∈ (radialInv (decodeAngle c) r) '' Metric.closedBall (0 : ℂ) (ρ k) := by
          rw [← himg_cl.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨_, ⟨j, rfl⟩, hj⟩ : ∃ y ∈ range K0, dist (⟨z, hzK⟩ : K) y < ε :=
            Metric.mem_closure_iff.1 (hK0_dense ⟨z, hzK⟩) ε hε
          exact ⟨(K0 j : ℂ), hK0_mem j, hj⟩
        obtain ⟨w, hwB, rfl⟩ := hz_img
        exact (RadGen.bijOn_radialInv hWc).mapsTo (hBsubD hwB)
    rw [heq]
    refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun n =>
      MeasurableSet.iUnion fun m => ?_
    have hm : Measurable fun c : PCode => diskInvRead (c, r, (Q k m : ℂ)) :=
      measurable_diskInvRead.comp (measurable_id.prodMk measurable_const)
    exact measurableSet_lt (measurable_const.dist hm) measurable_const
  · rw [not_nonempty_iff_eq_empty] at hKne
    simp [hKne]

/-- The Poisson kernel of the radial flow read from the coded path. -/
noncomputable def poissonRead (p : DiskFlowInput) : ℝ :=
  if p.2.2 ∈ radialDomain (decodeAngle p.1) p.2.1 then
    (radQ (diskMapRead p * cis (-decodeAngle p.1 p.2.1))).re else 0

theorem measurable_poissonRead : Measurable poissonRead := by
  have hW : Measurable fun p : DiskFlowInput => decodeAngle p.1 p.2.1 :=
    measurable_decodeAngle_eval.comp (measurable_fst.prodMk measurable_snd.fst)
  have hc : Measurable fun p : DiskFlowInput => cis (-decodeAngle p.1 p.2.1) := by
    have h : Continuous cis := by unfold cis; fun_prop
    exact h.measurable.comp hW.neg
  have hw : Measurable fun p : DiskFlowInput => diskMapRead p * cis (-decodeAngle p.1 p.2.1) :=
    measurable_diskMapRead.mul hc
  refine Measurable.ite measurableSet_diskSurvives ?_ measurable_const
  unfold radQ
  exact Complex.measurable_re.comp
    ((measurable_const.add hw).div (measurable_const.sub hw))

/-- The Green energy of a test in the domain at time `t`, read from the coded path. -/
noncomputable def energyRead (t : ℝ≥0) (φ : DiskTest) (c : PCode) : ℝ :=
  greenCov D φ φ -
    ∫ s in Ioc (0 : ℝ) t, (∫ z, poissonRead (c, s.toNNReal, z) * φ z) ^ 2

theorem measurable_energyRead (t : ℝ≥0) (φ : DiskTest) : Measurable (energyRead t φ) := by
  have h1 : Measurable fun q : (PCode × ℝ) × ℂ =>
      poissonRead (q.1.1, q.1.2.toNNReal, q.2) * φ q.2 :=
    (measurable_poissonRead.comp (measurable_fst.fst.prodMk
      ((measurable_real_toNNReal.comp measurable_fst.snd).prodMk measurable_snd))).mul
      (φ.continuous.measurable.comp measurable_snd)
  have h2 : StronglyMeasurable fun q : PCode × ℝ =>
      ∫ z, poissonRead (q.1, q.2.toNNReal, z) * φ z :=
    h1.stronglyMeasurable.integral_prod_right' (ν := volume)
  have h3 : StronglyMeasurable fun c : PCode =>
      ∫ s in Ioc (0 : ℝ) t, (∫ z, poissonRead (c, s.toNNReal, z) * φ z) ^ 2 :=
    (h2.pow 2).integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
  exact measurable_const.sub h3.measurable

/-- The read is the Green energy of the domain when the test lies in it. -/
theorem energyRead_eq {c : PCode} {t : ℝ≥0} {φ : DiskTest}
    (h : tsupport φ ⊆ radialDomain (decodeAngle c) t) :
    energyRead t φ c = greenCov (radialDomain (decodeAngle c) t) φ φ := by
  set r : Radial := ⟨decodeAngle c, fun _ => 0, ⊤⟩ with hr
  have hd : tsupport φ ⊆ r.dom t := h
  have hv := radial_survivor_variance (r := r) (continuous_decodeAngle c) t φ hd
  have he : ∀ s : ℝ, ∀ z : ℂ, poissonRead (c, s.toNNReal, z) = r.poisson s.toNNReal z := by
    intro s z
    unfold poissonRead Radial.poisson
    by_cases hz : z ∈ radialDomain (decodeAngle c) s.toNNReal
    · have hz' : z ∈ r.dom s.toNNReal := hz
      rw [if_pos hz, if_pos hz']
      have hm : diskMapRead (c, s.toNNReal, z) = radialMap (decodeAngle c) s.toNNReal z :=
        if_pos hz
      rw [hm]
      rfl
    · have hz' : z ∉ r.dom s.toNNReal := hz
      rw [if_neg hz, if_neg hz']
  have hI : (∫ s in Ioc (0 : ℝ) t, (∫ z, poissonRead (c, s.toNNReal, z) * φ z) ^ 2) =
      ∫ s in (0 : ℝ)..t, (against (r.poisson s.toNNReal) φ) ^ 2 := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    unfold against
    simp only [he]
  change _ = greenCov (r.dom t) φ φ
  unfold energyRead
  rw [hI, ← hv]
  ring

end IGBlueprint.Lib.N34_2
