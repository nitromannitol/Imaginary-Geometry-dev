import IGBlueprint.Lib.N26_3FinPlane
import IGBlueprint.Lib.N26_3FinPropRec

/-!
# Node 26.3: recovery of the normalized plane field

* `rd_zero`: pairings with tests of mass zero are read from the traces. A translate of a profile
  near a seed is compared with one fixed profile in a far annulus about the origin, which the same
  ray crosses.
* `rd_unit`: the phase of the pairing with the unit test is read near one seed; the normalization
  of the lift in `[0, r)` then gives the pairing itself.
* `recovers_plane`: the geometric traces determine the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {z : ℕ → ℂ} {θ : ℕ → ℝ}
  {h : Ω → PlaneField} {γ : Ω → ℕ → Ray}

/-- the geometric traces are measurable -/
theorem aem_plane (h21 : H21) (hp : (Seed.flow k 0 0).good)
    (hs : SameField (Background.plane (Seed.flow k 0 0).r) k P z θ h γ) :
    AEMeasurable (fun x => geometries ⊤ z (γ x)) P := by
  refine aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => ?_
  have hJ : IsEntrance (Seed.flow k 0 0) (entrance (Seed.flow k 0 0)) :=
    Classical.epsilon_spec (h21 _ hp).2
  obtain ⟨-, -, hray⟩ := hs.2.2.2.2 i
  rw [ite_eq_left (show (Background.plane (Seed.flow k 0 0).r).U = ⊤ from rfl)] at hray
  obtain ⟨e, he, hγ⟩ := hray
  set V : Window := exhauster ⊤ j with hVdef
  have hleave := leaves_ray hp (N29_1.exhauster_top.1 j).1
  have h1 : ∀ᵐ x ∂P, e x ∈ Starts ∧ Leaves V (e x) := by
    rw [← hJ.1.1, ← he.2] at hleave
    exact ae_of_ae_map he.1 (ae_of_ae_map measurable_fst.aemeasurable hleave)
  have h2 : AEMeasurable (fun x => (exitCurve V (e x)).map (translate (z i))) P :=
    ((measurable_mapCurve (N30_2Trace.continuous_translate _)).comp
      (measurable_exitCurve V)).comp_aemeasurable (measurable_fst.comp_aemeasurable he.1)
  refine h2.congr ?_
  filter_upwards [h1, hγ] with x hx hx'
  obtain ⟨n', -, hn'⟩ := hx'
  show _ = ((γ x i j).exitPath (exhauster (around ⊤ (z i)) j)).map (translate (z i))
  rw [show around ⊤ (z i) = ⊤ from ite_eq_left rfl]
  have h4 : γ x i j = ((e x).addIndex n').exitRay V := congrFun hn' j
  rw [h4, ← hVdef, exitPath_sequence hx.2, exitCurve_eq V hx.1]

theorem green_two {p : Seed} {J : Measure (PlanePair p)} (hJ : IsEntrance p J) {V : Window}
    (φ ψ : TestC) {C D : ℝ}
    (hC : ∀ᵐ x ∂J, greenCov (x.1.outside (x.1.exitTime V)) φ φ ≤ C)
    (hD : ∀ᵐ x ∂J, greenCov (x.1.outside (x.1.exitTime V)) ψ ψ ≤ D) :
    ∀ᵐ x ∂J, greenCov (x.1.outside (x.1.exitTime V)) (φ - ψ : TestC) (φ - ψ : TestC) ≤
      2 * C + 2 * D := by
  filter_upwards [hC, hD, hJ.2.1.2.2.1] with x h1 h2 h3
  have hpit := pit_outside h3 (x.1.exitTime V)
  have h4 := gc_add_le (A := hpit.op) hpit.anch hpit.ne φ (-ψ)
  rw [gc_neg hpit.anch hpit.ne, ← sub_eq_add_neg] at h4
  change greenCov (x.1.outside (x.1.exitTime V)) _ _ ≤
    2 * greenCov (x.1.outside (x.1.exitTime V)) _ _ +
      2 * greenCov (x.1.outside (x.1.exitTime V)) _ _ at h4
  linarith

theorem mass_translate {φ ψ : TestC} {a : ℂ} (h : ∀ w, φ w = ψ (w - a)) : mass φ = mass ψ := by
  unfold mass
  simp only [h]
  exact integral_sub_right_eq_self (fun w => ψ w) a

/-- **Mass zero.** -/
theorem rd_zero (h21 : H21) (hp : (Seed.flow k 0 0).good) (hP : IsProbabilityMeasure P)
    (hs : SameField (Background.plane (Seed.flow k 0 0).r) k P z θ h γ) (hd : denseList ⊤ z)
    (f : PlaneTest) (hf : mass f = 0) :
    Rd P (fun x => geometries ⊤ z (γ x)) fun x => h x f := by
  have hlaw := hs.2.2.2.1
  have hZ := aem_plane h21 hp hs
  have hJ : IsEntrance (Seed.flow k 0 0) (entrance (Seed.flow k 0 0)) :=
    Classical.epsilon_spec (h21 _ hp).2
  obtain ⟨K, hK, -, hnet⟩ := exists_net (U := ⊤) hd.2 f
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hsmall⟩ := plane_small (N21_2.seed_r_pos hp) hlaw hP hK
  refine rd_of_combination hZ hlaw.1 (A := ∫ w, |f w|) fun ε hε => ?_
  have hs0 : 0 < ε / (C + 1) := by positivity
  obtain ⟨r, hr, hcomb⟩ := hnet _ hs0
  set η : ℝ := ε ^ 2 / (4 * (2 * π) ^ 3) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨a, ha, har, p, hp1, hp2, hp3, hp4⟩ := exists_profile hη0 hr
  set R₁ : ℝ := max R 0 + 1 with hR₁
  have hR₁0 : 0 < R₁ := by positivity
  obtain ⟨R', hR', s, hs1, hs2, hs3, hs4⟩ := exists_far_profile hη0 hR₁0
  have hvar : 2 * ((2 * π) ^ 3 * wsq p 0) + 2 * ((2 * π) ^ 3 * wsq s 0) ≤ ε ^ 2 := by
    have h1 : (2 * π) ^ 3 * wsq p 0 ≤ (2 * π) ^ 3 * η := by gcongr
    have h2 : (2 * π) ^ 3 * wsq s 0 ≤ (2 * π) ^ 3 * η := by gcongr
    have h3 : (2 * π) ^ 3 * η = ε ^ 2 / 4 := by rw [hη]; field_simp
    linarith
  obtain ⟨J, c, φ, h1, h2, h3, h4, h5⟩ := hcomb p hp2 hp3 fun w hw =>
    (show ‖w‖ ∈ Ioo a r from hp1 (subset_tsupport _ hw)).2.le
  have hsum : ∑ j ∈ J, c j • (φ j - (s : PlaneTest)) = ∑ j ∈ J, c j • φ j := by
    simp only [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h2, show ∫ w, f w = 0 from hf, zero_smul,
      sub_zero]
  have hY : ∀ j, ∃ Y : Ω → ℝ, j ∈ J → Rd P (fun x => geometries ⊤ z (γ x)) Y ∧
      eLpNorm (fun x => h x (φ j - (s : PlaneTest)) - Y x) 2 P ≤ ENNReal.ofReal ε := fun j => by
    by_cases hj : j ∈ J
    · have hzj : ‖-(z j)‖ ≤ R₁ := by
        rw [norm_neg]
        have h6 := hR ((h3 j hj).1 (mem_closedBall_self hr.le))
        rw [mem_closedBall_zero_iff] at h6
        linarith [le_max_left R 0]
      obtain ⟨q, hq⟩ := translated ⊤ s (r := R') (fun w hw =>
        (show ‖w‖ ∈ Ioo R₁ R' from hs1 (subset_tsupport _ hw)).2.le) (-(z j)) (subset_univ _)
      have hqt : tsupport (q : ℂ → ℝ) ⊆ {w | ‖w - -(z j)‖ ∈ Ioo R₁ R'} := by
        have hsub : tsupport (q : ℂ → ℝ) ⊆ (fun w => w - -(z j)) ⁻¹' tsupport (s : ℂ → ℝ) := by
          refine closure_minimal (fun w hw => subset_tsupport _ ?_)
            ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
          have hw' : q w ≠ 0 := hw
          rw [hq] at hw'
          exact hw'
        exact fun w hw => hs1 (hsub hw)
      obtain ⟨l, hl⟩ := N29_1.exists_exhauster_of_isCompact
        (isCompact_closedBall (0 : ℂ) (max (r + ‖(0 : ℂ)‖) (R' + ‖-(z j)‖)))
      have hleave := leaves_ray hp (N29_1.exhauster_top.1 l).1
      have g1 := plane_annulus hJ hleave p (c₀ := 0) ha (by rw [norm_zero]; exact ha.le)
        (by simpa only [sub_zero] using hp1)
        ((closedBall_subset_closedBall (le_max_left _ _)).trans hl)
      have g2 := plane_annulus hJ hleave q (c₀ := -(z j)) hR₁0 hzj hqt
        ((closedBall_subset_closedBall (le_max_right _ _)).trans hl)
      have hw2 : wsq q (-(z j)) = wsq s 0 := by
        rw [← wsq_translate s (-(z j))]
        exact congrArg (fun F : ℂ → ℝ => wsq F (-(z j))) (funext hq)
      rw [hw2] at g2
      have hm : mass (p - q) = 0 := by
        rw [mass_sub', mass_translate hq, show mass p = 1 from hp3, show mass s = 1 from hs3,
          sub_self]
      obtain ⟨Y, n, hY1, hY2⟩ := near_plane h21 hp hs j l (p - q) (green_two hJ p q g1 g2)
        (φ j - (s : PlaneTest)) fun w => by
          show φ j (w + z j) - s (w + z j) = p w - q w
          rw [(h3 j hj).2, hq, add_sub_cancel_right, sub_neg_eq_add]
      refine ⟨Y, fun _ => ⟨hY1, eLp_le_of_sq hε.le hvar ?_⟩⟩
      simpa only [hm, mul_zero, sub_zero] using hY2
    · exact ⟨0, fun h => absurd h hj⟩
  choose Y hY using hY
  refine ⟨J, c, fun j => φ j - (s : PlaneTest), Y, hY, h1, ?_⟩
  rw [hsum]
  have hg0 : mass (f - ∑ j ∈ J, c j • φ j) = 0 := by
    have e : mass (∑ j ∈ J, c j • φ j : TestC) = ∑ j ∈ J, c j * mass (φ j) := by
      classical
      have hmz : mass (0 : TestC) = 0 := by unfold mass; simp
      clear hsum hY h1 h2 h3 h4 h5
      induction J using Finset.induction_on with
      | empty => simpa using hmz
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mass_add, mass_smul', ih]
    rw [mass_sub', e, hf, zero_sub, neg_eq_zero, ← hf]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h2
    rw [mass_translate (h3 j hj).2, show mass p = 1 from hp3, mul_one]
  exact eLp_le_of_sq hε.le (mesh hC) (hsmall _ hg0 h4 _ hs0.le h5)

end IGBlueprint.Lib.N26_3Fin
