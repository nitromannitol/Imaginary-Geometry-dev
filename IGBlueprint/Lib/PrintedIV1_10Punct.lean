import IGBlueprint.Lib.PrintedIV1_10Dom
import IGBlueprint.Lib.N39_4Fin

/-!
# Imaginary Geometry IV, Theorem 1.10 at kappa = 2: punctured domains

Here the domain may have single point components in the complement of its closure in the sphere,
but not the one through infinity. The mean is assumed bounded, which the print does not say.

The domain is exhausted by the bounded domains obtained from disks. Traces of bounded capacity stay
in one disk; on a smaller disk the field of the domain is absolutely continuous with respect to the
field of the bounded domain, where the bounded-domain statement applies.

The divergence of capacities (first clause) is not printed; it is the step from which the
determination follows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint

/-- The component of the spherical complement through infinity has more than one point. -/
def thickAtInfinity (U : Window) : Prop :=
  ∀ A, IsComp (onSphere U)ᶜ A → pole ∈ A → A.Nontrivial

end IGBlueprint

namespace IGBlueprint.Lib.PrintedIV1_10

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N39_4Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- Restricting twice is restricting once. -/
theorem restrict_restrict {U B W : Window} (hWB : W ≤ B) (hBU : B ≤ U) (h : Fld U) :
    restrictField W (restrictField B h) = restrictField W h := by
  refine DFunLike.ext _ _ fun φ => ?_
  have e : ⇑(asTest B φ) = ⇑φ := by
    rw [N2_3R.asTest_eq hWB]
    funext z
    simp [N2_3R.incl, TestFunction.monoCLM_apply, hWB]
  rw [N2_3R.restrictField_apply hWB, N2_3R.restrictField_apply hBU,
    N2_3R.restrictField_apply (hWB.trans hBU), e]

/-- A ray of bounded capacity is low, in any domain. -/
theorem geo_low {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (m : ℂ → ℝ) (θ : ℝ)
    (h : Ω → Fld U) (hm : properMean U m) (z : ℂ) (γ : Ω → Ray)
    (hs : ordinarySample P (.proper U m) 2 z θ h γ) :
    ∀ᵐ x ∂P, ¬ Low θ U z (h x) →
      Tendsto (fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop := by
  have hl : HasLawOn P h (gffLaw U m) := by
    have := hs.2.1
    rwa [show (Background.proper U m).law = gffLaw U m from ite_eq_right hm.2.1] at this
  filter_upwards [ae_tr hm hl hs.2.2] with x H hL
  have hz : z ∈ points U := hs.2.2.1
  have hc := fun k => N30_5FinMov.geo_cont H.rg hz k
  have hmono : Monotone fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace := fun i j hij =>
    capacity_mono (hc j).1 (hc j).2.2.2 (N30_5FinMov.geo_mono H.rg hij)
  refine tendsto_atTop_atTop_of_monotone hmono fun M => ?_
  by_contra hcon
  push Not at hcon
  refine hL ⟨M, fun L hLU hL => ?_⟩
  obtain ⟨n, T, h1, h2⟩ := H.esc hL hLU
  refine ⟨_, (H.seen_iff hz).2 ⟨T, ⟨n, h1.le⟩, rfl⟩, ?_, h2⟩
  refine (capacity_mono (hc n).1 (hc n).2.2.2 ?_).trans (hcon n).le
  rw [N30_5FinMov.geo_eq H.rg]
  exact (H.mono (T := Ray.endTime (around U z) (γ x) n) ⟨n, le_rfl⟩ h1.le).2

/-- A plateau of bounded energy bounds the capacity of every subset. -/
theorem capacity_le_of_plateau {U : Window} {K F : Set ℂ} {g : ℂ → ℝ} {E : ℝ}
    (hg : plateau F U g 1) (hE : energy (points U) g ≤ E) (hKF : K ⊆ F) : capacity U K ≤ E := by
  obtain ⟨h1, h2, h3, W, h4, h5, h6⟩ := hg
  refine (csInf_le (s := {c | ∃ g, plateau K U g 1 ∧ c = energy (points U) g}) ⟨0, ?_⟩
    ⟨g, ⟨h1, h2, h3, W, h4, hKF.trans h5, h6⟩, rfl⟩).trans hE
  rintro c ⟨f, -, rfl⟩
  exact N39_1.energy_nonneg _ _

/-- **No ray of bounded capacity**, in a domain which is thick at infinity, with a bounded mean. -/
theorem ae_not_low {U : Window} {m : ℂ → ℝ} (θ : ℝ) (hi : thickAtInfinity U) (hu : properMean U m)
    (hm : ∃ C, ∀ v ∈ points U, |m v| ≤ C) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ h ∂gffLaw U m, ¬ Low θ U z h := by
  obtain ⟨O, o1, -, o3, o4⟩ := exists_exh hu hz
  have key : ∀ M : ℕ, gffLaw U m (⋂ n, Al θ U z M (O n)) = 0 := by
    intro M
    obtain ⟨R₀, hR₀, hbar⟩ := barrier_infty (U := U) hi (x := z) (M + 1)
    set R := max R₀ (‖z‖ + 1) with hR
    have hR0 : 0 < R := lt_of_lt_of_le hR₀ (le_max_left _ _)
    have hzR : z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    -- the bounded domain `V` and the window `B` inside it
    set V : Window := ⟨connectedComponentIn (points U ∩ ball 0 (4 * R)) z,
      (U.isOpen.inter isOpen_ball).connectedComponentIn⟩ with hVd
    set B : Window := ⟨connectedComponentIn (points U ∩ ball 0 R) z,
      (U.isOpen.inter isOpen_ball).connectedComponentIn⟩ with hBd
    have hVsub : points V ⊆ points U ∩ ball 0 (4 * R) := connectedComponentIn_subset _ _
    have hBsub : points B ⊆ points U ∩ ball 0 R := connectedComponentIn_subset _ _
    have hVU : V ≤ U := fun w hw => (hVsub hw).1
    have hsmall : points U ∩ ball 0 R ⊆ points U ∩ ball 0 (4 * R) :=
      inter_subset_inter_right _ (ball_subset_ball (by linarith))
    have hzV : z ∈ points V := mem_connectedComponentIn (hsmall ⟨hz, hzR⟩)
    have hBV : B ≤ V := fun w hw => by
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (show z ∈ points U ∩ ball 0 R from ⟨hz, hzR⟩))
        ((connectedComponentIn_subset _ _).trans hsmall) hw
    have hBU : B ≤ U := hBV.trans hVU
    have hVm : properMean V m := by
      refine ⟨⟨⟨z, hzV⟩, InteractingSLE.GFF.zbAdmissible_mono hVU hu.1.2⟩, fun e => hu.2.1 (top_le_iff.1 (e ▸ hVU)),
        isConnected_connectedComponentIn_iff.2 (hsmall ⟨hz, hzR⟩), hu.2.2.2.mono hVU⟩
    have hVb : Bornology.IsBounded (points V) :=
      isBounded_ball.subset (hVsub.trans inter_subset_right)
    have hmV : ∃ C, ∀ v ∈ points V, |m v| ≤ C := by
      obtain ⟨C, hC⟩ := hm
      exact ⟨C, fun v hv => hC v (hVU hv)⟩
    -- the two cutoffs
    set χ : ContDiffBump (0 : ℂ) := ⟨R, 2 * R, hR0, by linarith⟩ with hχ
    set ψ : ContDiffBump (0 : ℂ) := ⟨R, 4 * R, hR0, by linarith⟩ with hψ
    have hψpos : {w : ℂ | 0 < ψ w} = ball 0 (4 * R) := by
      ext w
      refine ⟨fun hw => ?_, fun hw => ψ.pos_of_mem_ball hw⟩
      have : w ∈ Function.support ψ := (show (0:ℝ) < ψ w from hw).ne'
      rwa [ψ.support_eq] at this
    have hclo : IsOpen ((points U ∩ ball 0 (4 * R)) \ points V) := by
      refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
      refine ⟨connectedComponentIn (points U ∩ ball 0 (4 * R)) w, fun v hv => ?_,
        (U.isOpen.inter isOpen_ball).connectedComponentIn, mem_connectedComponentIn hw.1⟩
      refine ⟨connectedComponentIn_subset _ _ hv, fun hvV => hw.2 ?_⟩
      show w ∈ connectedComponentIn (points U ∩ ball 0 (4 * R)) z
      rw [connectedComponentIn_eq (show v ∈ connectedComponentIn (points U ∩ ball 0 (4 * R)) z from hvV),
        ← connectedComponentIn_eq hv]
      exact mem_connectedComponentIn hw.1
    have hVψ : points V ⊆ {w : ℂ | 0 < ψ w} := by
      rw [hψpos]
      exact fun w hw => (hVsub hw).2
    have hclo' : IsOpen ((points U ∩ {w : ℂ | 0 < ψ w}) \ points V) := by
      rw [hψpos]
      exact hclo
    have hac : (gffLaw U m).map (restrictField B) ≪ (gffLaw V m).map (restrictField B) := by
      refine ac_window hu.1.2 hu.2.2.2 hVU hBV (ψ := ψ) ψ.contDiff
        (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)) (fun w hw => ?_) hVψ hclo' ⟨z, hzV⟩
      exact ψ.one_of_mem_closedBall (ball_subset_closedBall (hBsub hw).2)
    obtain ⟨C, hC⟩ := capacity_cut (U := U) (V := V) (Y := ball 0 (4 * R)) hVsub hclo (χ := χ)
      χ.contDiff χ.hasCompactSupport
      (fun w => by rw [abs_le]; exact ⟨by linarith [χ.nonneg' w], χ.le_one⟩)
      (by rw [χ.tsupport_eq]; exact closedBall_subset_ball (show 2 * R < 4 * R by linarith))
    -- the event, read in the window `B`
    set E : Set (Fld B) := ⋂ n, ⋃ i ∈ {i : Rx | Wide U M i ∧ cw i.2 ≤ B},
      restrictField (cw i.2) ⁻¹' rq θ z (O n) i with hE
    have hEm : MeasurableSet E := MeasurableSet.iInter fun n =>
      MeasurableSet.biUnion (to_countable _) fun i hi =>
        N25_2.measurable_restrictField hi.2 (meas_rq (o1 n) i)
    have hV0 : properMean V 0 := mean_zero hVm
    have hnl := meanStep θ V m hVb hVm hmV z hzV (zero_low entryStep pathStep θ V hVb hV0 z hzV)
    have hVE : gffLaw V m (restrictField B ⁻¹' E) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hnl, exists_tr θ hVm hzV] with k hk ⟨γ, H⟩ hkE
      refine hk ⟨π ^ 2 / 2 * M + C, fun L hLV hL => ?_⟩
      obtain ⟨n, hn⟩ := o4 L (hLV.trans hVU) hL
      obtain ⟨i, hi, Y, hY, hYO⟩ := mem_iUnion₂.1 (mem_iInter.1 hkE n)
      rw [restrict_restrict hi.2 hBV] at hY
      obtain ⟨hT, hfr, hfO⟩ := (H.rd_iff i.1 (hi.2.trans hBV) (fun S => ¬ S ⊆ O n)).1 ⟨Y, hY, hYO⟩
      refine ⟨_, (H.seen_iff hzV).2 ⟨i.1, hT, rfl⟩, ?_, fun h => hfO (h.trans hn)⟩
      obtain ⟨-, g, hg, hgE⟩ := hi.1
      have h1 : capacity U (fr V z γ i.1) ≤ M :=
        capacity_le_of_plateau hg hgE (hfr.trans subset_closure)
      have h2 := hC (fr V z γ i.1) (ball 0 R) (H.cpt _).1 (H.sub hzV hT) isOpen_ball
        (fun w hw => (hBsub (hi.2 (hfr hw))).2)
        (fun w hw => χ.one_of_mem_closedBall (ball_subset_closedBall hw))
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ π ^ 2 / 2 by positivity)
      linarith
    have hUE : gffLaw U m (restrictField B ⁻¹' E) = 0 := by
      have h1 : (gffLaw V m).map (restrictField B) E = 0 := by
        rw [Measure.map_apply (N25_2.measurable_restrictField hBV) hEm]
        exact hVE
      have h2 := hac h1
      rwa [Measure.map_apply (N25_2.measurable_restrictField hBU) hEm] at h2
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hUE, exists_tr θ hu hz] with k hk ⟨γ, H⟩ hkA
    refine hk (mem_iInter.2 fun n => ?_)
    obtain ⟨i, hi, Y, hY, hYO⟩ := mem_iUnion₂.1 (mem_iInter.1 hkA n)
    obtain ⟨hT, hfr, hfO⟩ := (H.rd_iff i.1 hi.1 (fun S => ¬ S ⊆ O n)).1 ⟨Y, hY, hYO⟩
    obtain ⟨-, g, hg, hgE⟩ := hi
    have hcap : capacity U (fr U z γ i.1) ≤ M :=
      capacity_le_of_plateau hg hgE (hfr.trans subset_closure)
    have hKR : fr U z γ i.1 ⊆ ball 0 R :=
      (hbar _ (H.cpt _).1 (H.sub hz hT) (H.cpt _).2.isPreconnected (H.mem hT)
        (lt_of_le_of_lt hcap (lt_add_one _))).trans (ball_subset_ball (le_max_left _ _))
    have hKB : fr U z γ i.1 ⊆ points B :=
      (H.cpt _).2.isPreconnected.subset_connectedComponentIn (H.mem hT)
        (subset_inter (H.sub hz hT) hKR)
    obtain ⟨s, s1, -, s3⟩ := exists_cw (O := points B ∩ points (cw i.2)) (H.cpt _).1 (H.cpt _).2
      (B.isOpen.inter (cw i.2).isOpen) (subset_inter hKB hfr)
    have hsB : cw s ≤ B := fun w hw => (s3 (subset_closure hw)).1
    have hsi : closure (points (cw s)) ⊆ closure (points (cw i.2)) :=
      (s3.trans inter_subset_right).trans subset_closure
    obtain ⟨Y', hY', hYO'⟩ := (H.rd_iff i.1 (hsB.trans hBU) (fun S => ¬ S ⊆ O n)).2 ⟨hT, s1, hfO⟩
    refine mem_iUnion₂.2 ⟨(i.1, s), ⟨⟨hsB.trans hBU, g, ?_, hgE⟩, hsB⟩, Y', ?_, hYO'⟩
    · obtain ⟨g1, g2, g3, W, g4, g5, g6⟩ := hg
      exact ⟨g1, g2, g3, W, g4, hsi.trans g5, g6⟩
    · rw [restrict_restrict hsB hBU]
      exact hY'
  filter_upwards [exists_tr θ hu hz, ae_all_iff.2 fun M => measure_eq_zero_iff_ae_notMem.1 (key M)]
    with h ⟨γ, H⟩ hM hL
  obtain ⟨M, hM'⟩ := (H.low_iff hz o3 o4).1 hL
  exact hM M (mem_iInter.2 hM')

end IGBlueprint.Lib.PrintedIV1_10

namespace IGBlueprint

open IGBlueprint.Lib IGBlueprint.Lib.PrintedIV1_10

/-- Punctures allowed away from infinity: the mean is bounded. -/
theorem p6a {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hi : thickAtInfinity U) (hu : properMean U m)
    (hm : ∃ C, ∀ v ∈ points U, |m v| ≤ C) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, Tendsto (fun i => capacity U
        (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  have div : ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, Tendsto (fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop := by
    intro z γ hs
    have h1 := ae_not_low θ hi hu hm hs.2.2.1
    have h2 : HasLawOn P h (gffLaw U m) := by
      have := hs.2.1
      rwa [show (Background.proper U m).law = gffLaw U m from ite_eq_right hu.2.1] at this
    rw [← h2.2] at h1
    filter_upwards [ae_of_ae_map h2.1 h1, geo_low P U m θ h hu z γ hs] with x h3 h4
    exact h4 h3
  refine ⟨div, fun z γ hd => ?_⟩
  obtain ⟨-, hl, hS⟩ := hd
  obtain ⟨-, h1, -, h2, h3⟩ := id hS
  refine (N26_3Fin.n26_3_of N21_2Fin.n21_2 N22_1Fin.n22_1_of (N26_1Fin.n26_1_of N21_2Fin.n21_2)
    (.proper U m) 2 P z θ h γ hl hS).1 (Or.inr ?_)
  exact ae_all_iff.2 fun i => div (z i) (fun x => γ x i) ⟨h1, h2, h3 i⟩

end IGBlueprint
