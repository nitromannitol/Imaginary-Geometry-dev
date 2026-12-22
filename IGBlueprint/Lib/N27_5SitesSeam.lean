import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.N22_1ProperRetainedReconstruct
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1FixedSeamKernels
import IGBlueprint.Lib.N22_1FixedSeamTransport
import IGBlueprint.Lib.N22_1PlaneLocal
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N27_1Fields
import LQGMetric.Field.StandardBorelRange

/-! Node 27.5, sites: one Borel kernel on a retained window reads the exit
path for every proper domain containing the observation window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)

/-- The retained window depends only on the compact set and the observation window. -/
theorem exists_seam_radius {O : Window} {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKO : K ⊆ points O) :
    ∃ r : ℝ, 0 < r ∧ ∀ U : Window, O ≤ U → ∃ G : ExitSeamSetup U O K, G.r = r := by
  obtain ⟨r,hr,hXne,hYne,hXB,hYC,hBC,hbounded,hBCne,hAW,hWO,hKA,hYA,hXA,hBW,hCW,hKB,hKC⟩ :=
    exists_exit_seam_windows hK hKne hKO
  refine ⟨r, hr, fun U hOU => ?_⟩
  let B := collarWindow K (r/2) (4*r)
  let C := collarWindow K (9*r/2) (8*r)
  let W : Window := ⟨thickening (9*r) K,isOpen_thickening⟩
  obtain ⟨I⟩ := exists_seam_collar_data (d:=3*r) hK hKne hr (by linarith)
  obtain ⟨J⟩ := exists_seam_collar_data (d:=7*r) hK hKne (by positivity : 0<5*r) (by linarith)
  have hWU : insideCompactly W U := ⟨hWO.1,hWO.2.trans hOU⟩
  have hW : thickening (9*r) K⊆points U := subset_closure.trans hWU.2
  obtain ⟨ψ,hψ,hψone,hψsup⟩ := exists_supported_seam_plateau hK subset_rfl
    (by positivity : 0<7*r) (by linarith : 7*r<9*r) hW
  have hSmall : thickening r K⊆points U := (thickening_mono (by linarith : r≤9*r) K).trans hW
  obtain ⟨θ,hθ,_,hθsup⟩ := exists_supported_seam_plateau hK subset_rfl
    (by positivity : 0<r/2) (by linarith : r/2<r) hSmall
  exact ⟨⟨r,hr,I,J,B,C,W,hXne,hYne,hXB,hYC,hBC,hbounded,hBCne,hAW,hWO,hWU,hKA,hBW,hCW,hKB,hKC,
    ψ,θ,hψ,hψone,hθ,hθsup.trans (thickening_subset_cthickening _ _)⟩, rfl⟩

/-- A large disc is proper data for the zero mean. -/
theorem disc_data {R : ℝ} (hR : 0 < R) :
    properData ⟨ball (0 : ℂ) R, isOpen_ball⟩ (fun _ => 0) := by
  set U : Window := ⟨ball (0 : ℂ) R, isOpen_ball⟩ with hU
  have h0 : (0 : ℂ) ∈ points U := mem_ball_self hR
  have htop : U ≠ ⊤ := by
    intro h
    have h1 : (R : ℂ) ∈ points U := by rw [h]; exact Set.mem_univ _
    have h2 : (R : ℂ) ∈ ball (0 : ℂ) R := h1
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.le] at h2
    exact lt_irrefl _ h2
  have hG : Greenian U := by
    refine ⟨⟨0, h0⟩, zbAdmissible_of_disjoint_ball (c := ((3 * R : ℝ) : ℂ)) hR ?_⟩
    change Disjoint (ball (0 : ℂ) R) (ball ((3 * R : ℝ) : ℂ) R)
    refine ball_disjoint_ball ?_
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact ⟨hG, (convex_ball (0 : ℂ) R).isConnected (nonempty_ball.2 hR), h0, htop,
    fun _ _ => InnerProductSpace.harmonicAt_const 0⟩

/-- Weighting the source law of a disintegration weights the product. -/
theorem withDensity_compProd_fst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ] {g : X → ℝ≥0∞}
    (hg : Measurable g) [SFinite (μ.withDensity g)] :
    (μ.withDensity g) ⊗ₘ κ = (μ ⊗ₘ κ).withDensity (fun z => g z.1) := by
  have hg' : Measurable fun z : X × Y => g z.1 := hg.comp measurable_fst
  refine Measure.ext fun s hs => ?_
  have hm : Measurable fun a => κ a (Prod.mk a ⁻¹' s) := Kernel.measurable_kernel_prodMk_left hs
  rw [Measure.compProd_apply hs, lintegral_withDensity_eq_lintegral_mul _ hg hm,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_compProd (hg'.indicator hs)]
  refine lintegral_congr fun a => ?_
  have e : (fun b => s.indicator (fun z : X × Y => g z.1) (a, b)) =
      (Prod.mk a ⁻¹' s).indicator (fun _ => g a) := by
    funext b
    by_cases h : (a, b) ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (show b ∈ Prod.mk a ⁻¹' s from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show b ∉ Prod.mk a ⁻¹' s from h)]
  rw [e, lintegral_indicator_const (measurable_prodMk_left hs)]
  rfl

/-- Weighting by a function of the second coordinate commutes with the swap. -/
theorem swap_withDensity {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ Prod.snd)).map Prod.swap =
      (μ.map Prod.swap).withDensity (fun z => g z.1) := by
  have hg' : Measurable fun z : Y × X => g z.1 := hg.comp measurable_fst
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    withDensity_apply _ hs, setLIntegral_map hs hg' measurable_swap]
  rfl

/-- Transport of a weighted retained identity along equal windows. -/
theorem move_window {U A1 A2 Y1 Y2 : Window} (unp : Measure PlaneField) (Q : Measure (Fld U))
    (S : Measure (PlaneRay × PlaneField)) (J : Measure (ExitPair U)) (hA : A1 = A2)
    (hY : Y1 = Y2)
    (h : (S.map (fun z => (z.1, restrictDist A1 z.2))).withDensity
        ((((Q.map (restrictDist Y1)).rnDeriv (unp.map (restrictDist Y1))) ∘
          (restrictDist Y1 : Fld A1 → Fld Y1)) ∘ Prod.snd) =
      J.map (fun z => (z.1, restrictDist A1 z.2))) :
    (S.map (fun z => (z.1, restrictDist A2 z.2))).withDensity
        ((fun a : Fld A2 => ((Q.map (restrictDist Y2)).rnDeriv (unp.map (restrictDist Y2)))
          (restrictDist Y2 a)) ∘ Prod.snd) =
      J.map (fun z => (z.1, restrictDist A2 z.2)) := by
  subst hA hY
  exact h

/-- Gluing back gives the retained field when the exterior sample agrees with
it on the collar. -/
theorem restrict_glue {U A E Y : Window} (hAU : A ≤ U) (hYA : Y ≤ A) (hYE : Y ≤ E)
    {g : ℂ → ℝ} (hg : smooth g) (hA : points U ∩ tsupport g ⊆ points A)
    (hE : points U ∩ tsupport (fun z => 1 - g z) ⊆ points E)
    (hcomp : points A ∩ tsupport (fun z => 1 - g z) ⊆ points Y)
    (T : Fld A × Fld E) (hT : restrictDist Y T.2 = restrictDist Y T.1) :
    restrictDist A (glue_field hg hA hE T) = T.1 := by
  apply fld_ext
  intro φ
  let φY : LQGMetric.TestOn Y :=
    ⟨fun z => φ z * (1 - g z), φ.contDiff.mul (contDiff_const.sub hg),
      φ.hasCompactSupport.mul_right, by
        intro z hz
        have h1 : z ∈ tsupport (φ : ℂ → ℝ) := tsupport_mul_subset_left hz
        have h2 : z ∈ tsupport (fun w => 1 - g w) := tsupport_mul_subset_right hz
        exact hcomp ⟨φ.tsupport_subset h1, h2⟩⟩
  change T.1 (cutoff_test_to_window hg hA (testIncl A U φ)) +
    T.2 (cutoff_test_to_window (contDiff_const.sub hg) hE (testIncl A U φ)) = T.1 φ
  have h2 : cutoff_test_to_window (contDiff_const.sub hg) hE (testIncl A U φ) =
      testIncl Y E φY := by
    ext z
    change (testIncl A U φ) z * (1 - g z) = (testIncl Y E φY) z
    rw [show (testIncl A U φ) z = φ z from congrFun (coe_testIncl hAU _) z,
      show (testIncl Y E φY) z = φY z from congrFun (coe_testIncl hYE _) z]
    rfl
  have h3 : T.2 (testIncl Y E φY) = T.1 (testIncl Y A φY) :=
    congrArg (fun S : Fld Y => S φY) hT
  have h4 : cutoff_test_to_window hg hA (testIncl A U φ) + testIncl Y A φY = φ := by
    ext z
    change (testIncl A U φ) z * g z + (testIncl Y A φY) z = φ z
    rw [show (testIncl A U φ) z = φ z from congrFun (coe_testIncl hAU _) z,
      show (testIncl Y A φY) z = φY z from congrFun (coe_testIncl hYA _) z]
    change φ z * g z + φ z * (1 - g z) = φ z
    ring
  rw [h2, h3, ← map_add, h4]

/-- One kernel on a retained window reads the exit path for every proper domain. -/
theorem local_kernel {p : Seed} (hp : p.good) {B O : Window} (hB : 0 ∈ points B)
    (hBc : IsConnected (points B)) (hBO : insideCompactly B O)
    (hOb : Bornology.IsBounded (points O)) :
    ∃ A : Window, insideCompactly A O ∧ B ≤ A ∧
      ∃ κ : Kernel (Fld A) PlaneRay, IsMarkovKernel κ ∧ (∀ a, ∀ᵐ e ∂κ a, e ∈ planeCont) ∧
        ∀ (U : Window) (m : ℂ → ℝ), properData U m → O ≤ U →
          Given (exitJoint p m B U) Prod.snd Prod.fst (fun f => κ (restrictDist A f)) := by
  set K := closure (points B) with hKdef
  have hK : IsCompact K := hBO.1
  have hKne : K.Nonempty := ⟨0, subset_closure hB⟩
  have hKO : K ⊆ points O := hBO.2
  obtain ⟨r, hr, hG⟩ := exists_seam_radius hK hKne hKO
  obtain ⟨R, hR, hOR⟩ : ∃ R : ℝ, 0 < R ∧ closure (points O) ⊆ ball (0 : ℂ) R := by
    obtain ⟨R, hR⟩ := hOb.closure.subset_ball (0 : ℂ)
    exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR.trans (ball_subset_ball (le_max_left _ _))⟩
  set U0 : Window := ⟨ball (0 : ℂ) R, isOpen_ball⟩ with hU0def
  have hU0 : properData U0 (fun _ => 0) := disc_data hR
  have hOU0 : O ≤ U0 := fun z hz => hOR (subset_closure hz)
  have hV0 : exitWindow B U0 := ⟨hB, hBc, hBO.1, hKO.trans (subset_closure.trans hOR)⟩
  obtain ⟨G0, hr0⟩ := hG U0 hOU0
  set A : Window := G0.A with hAdef
  refine ⟨A, G0.AO, fun z hz => G0.KA (subset_closure hz), ?_⟩
  have hGA : ∀ {U : Window} (G : ExitSeamSetup U O K), G.r = r → G.A = A := by
    intro U G h
    rw [hAdef]
    refine TopologicalSpace.Opens.ext ?_
    change thickening (7 * G.r) K = thickening (7 * G0.r) K
    rw [h, hr0]
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  set unp := (P.prod volume).map (model 1 h) with hunp
  set W := unp.map (restrictDist A) with hW
  have hJ0 : ExitPrescription p (fun _ => 0) B (exitJoint p (fun _ => 0) B U0) :=
    Classical.epsilon_spec (local_exit_unique p hp hU0 hV0).exists
  set J0 := exitJoint p (fun _ => 0) B U0 with hJ0def
  obtain ⟨S0, hS0, hF0, _, hD0⟩ := reverse_absolute_exit_retained hh hU0 hV0 G0 hJ0
  haveI := hS0.1
  have hGA0 := hGA G0 hr0
  -- the retained law and its common unweighted form
  let prj : PlaneRay × PlaneField → PlaneRay × Fld A := fun z => (z.1, restrictDist A z.2)
  have hprj : Measurable prj :=
    measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  set T := S0.map prj with hT
  have hTsnd : T.map Prod.snd = W := by
    rw [hT, hW, hunp, ← hF0, Measure.map_map measurable_snd hprj,
      Measure.map_map (measurable_restrictDist A) measurable_snd]
    rfl
  set Y : Window := G0.Y with hYdef
  set d0 : Fld A → ℝ≥0∞ := fun a =>
    (((gffLaw U0 (fun _ => 0)).map (restrictDist Y)).rnDeriv (unp.map (restrictDist Y)))
      (restrictDist Y a) with hd0def
  have hd0m : Measurable d0 := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist Y)
  have hcomp : ∀ (U : Window) (m : ℂ → ℝ) (M : Measure (Fld U)) (M' : Measure PlaneField),
      A ≤ U → True := fun _ _ _ _ _ => trivial
  clear hcomp
  have hYA : Y ≤ A := by
    rw [← hGA0]
    exact G0.Y_A
  have hmapY : ∀ (U : Window) (M : Measure (Fld U)), A ≤ U →
      (M.map (restrictDist A)).map (restrictDist Y) = M.map (restrictDist Y) := by
    intro U M hAU
    rw [Measure.map_map (measurable_restrictDist Y) (measurable_restrictDist A),
      show (restrictDist Y : Fld A → Fld Y) ∘ (restrictDist A : Fld U → Fld A) = restrictDist Y from
        funext (InteractingSLE.GFF.restrictDist_restrictDist hYA hAU)]
  have hmapYW : W.map (restrictDist Y) = unp.map (restrictDist Y) := by
    rw [hW]
    exact hmapY ⊤ unp le_top
  have hDensity : ∀ {U : Window} {m : ℂ → ℝ} (G : ExitSeamSetup U O K), G.r = r →
      ∀ S : Measure (PlaneRay × PlaneField), ∀ J : Measure (ExitPair U),
      let W' := unp.map (restrictDist G.A)
      let Q' := (gffLaw U m).map (restrictDist G.A)
      let d := ((Q'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y))) ∘
        restrictDist G.Y
      (S.map (fun z => (z.1, restrictDist G.A z.2))).withDensity (d ∘ Prod.snd) =
        J.map (fun z => (z.1, restrictDist G.A z.2)) →
      (S.map prj).withDensity ((fun a : Fld A =>
        (((gffLaw U m).map (restrictDist Y)).rnDeriv (unp.map (restrictDist Y)))
          (restrictDist Y a)) ∘ Prod.snd) = J.map (fun z => (z.1, restrictDist A z.2)) := by
    intro U m G hGr S J W' Q' d hEq
    have hA' := hGA G hGr
    have hY' : G.Y = Y := by
      rw [hYdef]
      refine TopologicalSpace.Opens.ext ?_
      change thickening (7 * G.r) K ∩ (cthickening (5 * G.r) K)ᶜ =
        thickening (7 * G0.r) K ∩ (cthickening (5 * G0.r) K)ᶜ
      rw [hGr, hr0]
    have hAU : G.A ≤ U := G.A_U
    have e1 : W'.map (restrictDist G.Y) = unp.map (restrictDist G.Y) := by
      change (unp.map (restrictDist G.A)).map (restrictDist G.Y) = _
      rw [Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist G.A),
        show (restrictDist G.Y : Fld G.A → Fld G.Y) ∘
          (restrictDist G.A : PlaneField → Fld G.A) = restrictDist G.Y from
          funext (InteractingSLE.GFF.restrictDist_restrictDist G.Y_A le_top)]
    have e2 : Q'.map (restrictDist G.Y) = (gffLaw U m).map (restrictDist G.Y) := by
      change ((gffLaw U m).map (restrictDist G.A)).map (restrictDist G.Y) = _
      rw [Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist G.A),
        show (restrictDist G.Y : Fld G.A → Fld G.Y) ∘
          (restrictDist G.A : Fld U → Fld G.A) = restrictDist G.Y from
          funext (InteractingSLE.GFF.restrictDist_restrictDist G.Y_A hAU)]
    simp only [d, e1, e2] at hEq
    exact move_window unp (gffLaw U m) S J hA' hY' hEq
  have hE0 : T.withDensity (d0 ∘ Prod.snd) = J0.map (fun z => (z.1, restrictDist A z.2)) :=
    hDensity (m := fun _ => 0) G0 hr0 S0 J0 hD0
  -- the reference density is positive and finite
  haveI hSF : SigmaFinite (unp.map (restrictDist Y)) := by
    rw [hunp]
    have hYne : (points Y).Nonempty := G0.Yne
    exact sigmaFinite_local_unpinned hh.1.measurable hYne
  have hYU0 : insideCompactly Y U0 := by
    have hYO : insideCompactly Y O := by
      have hAO : insideCompactly A O := G0.AO
      exact ⟨hAO.1.of_isClosed_subset isClosed_closure (closure_mono hYA),
        (closure_mono hYA).trans hAO.2⟩
    exact ⟨hYO.1, hYO.2.trans hOU0⟩
  have hU0b : Bornology.IsBounded (points U0) := isBounded_ball
  have hEqv := unpinned_local_equiv hU0b ⟨0, mem_ball_self hR⟩ hYU0 hh.1
  haveI : IsProbabilityMeasure (gffLaw U0 (fun _ => 0)) :=
    isProbabilityMeasure_gffLaw hU0.1.2 locallyIntegrableOn_zero
  have hd0 : ∀ᵐ a ∂W, d0 a ≠ 0 ∧ d0 a ≠ ∞ := by
    have h1 := (Measure.rnDeriv_pos' hEqv.1).mono fun _ hx => hx.ne'
    have h2 := Measure.rnDeriv_ne_top ((gffLaw U0 (fun _ => 0)).map (restrictDist Y))
      (unp.map (restrictDist Y))
    have h3 := h1.and h2
    rw [← hmapYW] at h3
    have h4 := ae_of_ae_map (measurable_restrictDist Y).aemeasurable h3
    rw [hmapYW] at h4
    exact h4
  have hd0T : ∀ᵐ z ∂T, d0 z.2 ≠ 0 ∧ d0 z.2 ≠ ∞ :=
    ae_of_ae_map measurable_snd.aemeasurable (hTsnd.symm ▸ hd0)
  -- the kernel, read from the reference law
  haveI := hJ0.1.1
  set Jprj := J0.map (fun z => (z.1, restrictDist A z.2)) with hJprj
  have hρ0 : Measurable fun z : ExitPair U0 => (z.1, restrictDist A z.2) :=
    measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  haveI : IsProbabilityMeasure Jprj :=
    (Measure.isProbabilityMeasure_map_iff hρ0.aemeasurable).2 inferInstance
  haveI : Nonempty PlaneCode := ⟨encodePlane ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
  let c : PlaneRay × Fld A → Fld A × PlaneCode := fun z => (z.2, encodePlane z.1)
  have hcm : Measurable c :=
    measurable_snd.prodMk (measurable_encodePlane.comp measurable_fst)
  set ρ := Jprj.map c with hρ
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hcm.aemeasurable).2
    inferInstance
  set κ1 := ρ.condKernel.map decodePlane with hκ1
  haveI : IsMarkovKernel κ1 := Kernel.IsMarkovKernel.map _ measurable_decodePlane
  set κ := κ1.map planeContinuous with hκ
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_planeContinuous
  have hκc : ∀ a, ∀ᵐ e ∂κ a, e ∈ planeCont := by
    intro a
    rw [hκ, Kernel.map_apply _ measurable_planeContinuous]
    exact (ae_map_iff measurable_planeContinuous.aemeasurable measurableSet_planeCont).2
      (ae_of_all _ planeContinuous_cont)
  have hswapm : Measurable (Prod.swap : PlaneRay × Fld A → Fld A × PlaneRay) := measurable_swap
  have hJc0 : ∀ᵐ z ∂Jprj, z.1 ∈ planeCont :=
    (ae_map_iff hρ0.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2
      (exit_continuous hJ0)
  have hbase : (Jprj.map Prod.snd) ⊗ₘ κ = Jprj.map Prod.swap := by
    have hfst : ρ.fst = Jprj.map Prod.snd := by
      rw [hρ, Measure.fst, Measure.map_map measurable_fst hcm]
      rfl
    have h1 : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
    have hf : Measurable fun e => planeContinuous (decodePlane e) :=
      measurable_planeContinuous.comp measurable_decodePlane
    have h2 : κ = ρ.condKernel.map (fun e => planeContinuous (decodePlane e)) := by
      rw [hκ, hκ1, ← Kernel.map_comp_right _ measurable_decodePlane measurable_planeContinuous]
      rfl
    rw [← hfst, h2, Measure.compProd_map hf, h1, hρ,
      Measure.map_map (measurable_id.prodMap hf) hcm]
    refine Measure.map_congr (hJc0.mono fun z hz => ?_)
    change (z.2, planeContinuous (decodePlane (encodePlane z.1))) = (z.2, z.1)
    rw [decodePlane_encode hz, show planeContinuous z.1 = z.1 from if_pos hz]
  refine ⟨κ, inferInstance, hκc, fun U m hU hOU => ?_⟩
  have hV : exitWindow B U := ⟨hB, hBc, hBO.1, hKO.trans hOU⟩
  obtain ⟨G, hGr⟩ := hG U hOU
  have hJ : ExitPrescription p m B (exitJoint p m B U) :=
    Classical.epsilon_spec (local_exit_unique p hp hU hV).exists
  set J := exitJoint p m B U with hJdef
  haveI := hJ.1.1
  have hUne : (points U).Nonempty := ⟨0, hU.2.2.1⟩
  haveI : IsProbabilityMeasure (gffLaw U m) := isProbabilityMeasure_gffLaw hU.1.2
    ((continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet)
  obtain ⟨S, hS, hF, _, hD⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  have hSS : S = S0 := absolute_exit_unique hh.1 hp hV0 hS hS0 hF hF0
  subst hSS
  have hAU : A ≤ U := by
    rw [← hGA G hGr]
    exact G.A_U
  set dU : Fld A → ℝ≥0∞ := fun a =>
    (((gffLaw U m).map (restrictDist Y)).rnDeriv (unp.map (restrictDist Y)))
      (restrictDist Y a) with hdUdef
  have hdUm : Measurable dU := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist Y)
  have hEU : T.withDensity (dU ∘ Prod.snd) = J.map (fun z => (z.1, restrictDist A z.2)) :=
    hDensity G hGr S J hD
  set g : Fld A → ℝ≥0∞ := fun a => (d0 a)⁻¹ * dU a with hgdef
  have hgm : Measurable g := hd0m.inv.mul hdUm
  set JU := J.map (fun z => (z.1, restrictDist A z.2)) with hJU
  have hρm : Measurable fun z : ExitPair U => (z.1, restrictDist A z.2) :=
    measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  haveI : IsProbabilityMeasure JU :=
    (Measure.isProbabilityMeasure_map_iff hρm.aemeasurable).2 inferInstance
  have hweight : Jprj.withDensity (g ∘ Prod.snd) = JU := by
    rw [← hE0, ← hEU, ← withDensity_mul _ (f := d0 ∘ Prod.snd) (g := g ∘ Prod.snd)
      (hd0m.comp measurable_snd) (hgm.comp measurable_snd)]
    refine withDensity_congr_ae (hd0T.mono fun z hz => ?_)
    change d0 z.2 * ((d0 z.2)⁻¹ * dU z.2) = dU z.2
    rw [← mul_assoc, ENNReal.mul_inv_cancel hz.1 hz.2, one_mul]
  have hsnd : JU.map Prod.snd = (gffLaw U m).map (restrictDist A) := by
    rw [hJU, Measure.map_map measurable_snd hρm,
      show (Prod.snd ∘ fun z : ExitPair U => (z.1, restrictDist A z.2)) =
        restrictDist A ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_restrictDist A) measurable_snd]
    congr 2
    exact N27_1.map_eq_gffLaw_of hU.1.2
      ((continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet) hJ.1
  have hdis : (JU.map Prod.snd) ⊗ₘ κ = JU.map Prod.swap := by
    have hs : JU.map Prod.swap = (Jprj.map Prod.swap).withDensity (fun z => g z.1) := by
      rw [← hweight]
      exact swap_withDensity Jprj hgm
    have h1 : JU.map Prod.snd = (Jprj.map Prod.snd).withDensity g := by
      have h2 : (Jprj.withDensity (g ∘ Prod.snd)).map Prod.snd = (Jprj.map Prod.snd).withDensity g := by
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs),
          withDensity_apply _ hs, setLIntegral_map hs hgm measurable_snd]
        rfl
      rwa [hweight] at h2
    haveI : IsProbabilityMeasure (JU.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    haveI : SFinite ((Jprj.map Prod.snd).withDensity g) := by rw [← h1]; infer_instance
    rw [hs, ← hbase, h1]
    exact withDensity_compProd_fst _ _ hgm
  -- reattach the exterior
  obtain ⟨Lw, hLw, Lp, hLp, hLwG, hLpG⟩ :=
    exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  have hRec := proper_retained_reconstruct hh hU hV G Lw hLwG Lp hLpG hJ
  have hA' := hGA G hGr
  set L := G.properGlue Lp with hLdef
  -- the glued field restricts to the retained field
  have hYE : G.Y ≤ G.EU := by
    intro z hz
    refine ⟨G.A_U hz.1, ?_⟩
    exact hz.2
  have hAY : ∀ᵐ a ∂(gffLaw U m).map (restrictDist G.A),
      ∀ᵐ e ∂Lp (restrictDist G.Y a), restrictDist G.Y e = restrictDist G.Y a := by
    have hY : ∀ᵐ y ∂(gffLaw U m).map (restrictDist G.Y),
        ∀ᵐ e ∂Lp y, restrictDist G.Y e = y := by
      haveI : MeasurableEq (Fld G.Y) := by
        letI := upgradeStandardBorel (Fld G.Y)
        infer_instance
      have hset : MeasurableSet {z : Fld G.Y × Fld G.EU | restrictDist G.Y z.2 = z.1} :=
        measurableSet_eq_fun ((measurable_restrictDist G.Y).comp measurable_snd) measurable_fst
      have hmY : Measurable (restrictDist G.Y : Fld U → Fld G.Y) := measurable_restrictDist G.Y
      have hmE : Measurable (restrictDist G.EU : Fld U → Fld G.EU) := measurable_restrictDist G.EU
      haveI : IsProbabilityMeasure ((gffLaw U m).map (restrictDist G.Y)) :=
        (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).2 inferInstance
      have hprod : (gffLaw U m).map (fun f => (restrictDist G.Y f, restrictDist G.EU f)) =
          (gffLaw U m).map (restrictDist G.Y) ⊗ₘ Lp := by
        refine Measure.ext_prod fun {s} {t} hs ht => ?_
        rw [Measure.map_apply (hmY.prodMk hmE) (hs.prod ht), Measure.compProd_apply_prod hs ht,
          setLIntegral_map hs (Lp.measurable_coe ht) hmY]
        exact hLpG.2.2.2.2 s t hs ht
      have hae : ∀ᵐ z ∂(gffLaw U m).map (restrictDist G.Y) ⊗ₘ Lp,
          restrictDist G.Y z.2 = z.1 := by
        rw [← hprod]
        refine (ae_map_iff (hmY.prodMk hmE).aemeasurable hset).2 (ae_of_all _ fun f => ?_)
        exact InteractingSLE.GFF.restrictDist_restrictDist hYE inf_le_left f
      exact Measure.ae_ae_of_ae_compProd hae
    have hm : (((gffLaw U m).map (restrictDist G.A)).map (restrictDist G.Y)) =
        (gffLaw U m).map (restrictDist G.Y) := by
      rw [Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist G.A),
        show (restrictDist G.Y : Fld G.A → Fld G.Y) ∘
          (restrictDist G.A : Fld U → Fld G.A) = restrictDist G.Y from
          funext (InteractingSLE.GFF.restrictDist_restrictDist G.Y_A G.A_U)]
    rw [← hm] at hY
    exact ae_of_ae_map (measurable_restrictDist G.Y).aemeasurable hY
  have hglue : ∀ᵐ a ∂(gffLaw U m).map (restrictDist G.A),
      ∀ᵐ f ∂L a, restrictDist G.A f = a := by
    refine hAY.mono fun a ha => ?_
    have hmg := measurable_glue_field G.J.ψsmooth
      (U := U) (A := G.A) (E := G.EU)
      (inter_subset_right.trans (G.J.ψside.trans G.J.Binner))
      (fun z hz => ⟨hz.1, G.J.ψcomplement hz.2⟩)
    have hLa : L a = (Lp (restrictDist G.Y a)).map (fun e => glue_field G.J.ψsmooth
        (U := U) (A := G.A) (E := G.EU)
        (inter_subset_right.trans (G.J.ψside.trans G.J.Binner))
        (fun z hz => ⟨hz.1, G.J.ψcomplement hz.2⟩) (a, e)) := by
      rw [hLdef]
      unfold ExitSeamSetup.properGlue
      rw [Kernel.map_apply _ hmg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hmg measurable_prodMk_left, Kernel.comap_apply]
      rfl
    rw [hLa]
    have hme : Measurable fun e => glue_field G.J.ψsmooth
        (U := U) (A := G.A) (E := G.EU)
        (inter_subset_right.trans (G.J.ψside.trans G.J.Binner))
        (fun z hz => ⟨hz.1, G.J.ψcomplement hz.2⟩) (a, e) := hmg.comp measurable_prodMk_left
    haveI : MeasurableEq (Fld G.A) := by
      letI := upgradeStandardBorel (Fld G.A)
      infer_instance
    have hsetA : MeasurableSet {f : Fld U | restrictDist G.A f = a} :=
      measurableSet_eq_fun (measurable_restrictDist G.A) measurable_const
    refine (ae_map_iff hme.aemeasurable hsetA).2 (ha.mono fun e he => ?_)
    exact restrict_glue G.A_U G.Y_A hYE G.J.ψsmooth _ _ (fun z hz => ⟨hz.1, G.J.ψcomplement hz.2⟩)
      (a, e) he
  haveI : IsMarkovKernel L := by rw [hLdef]; infer_instance
  have gen : ∀ A1 : Window, G.A = A1 → ∃ L' : Kernel (Fld A1) (Fld U), IsMarkovKernel L' ∧
      J = ((J.map (fun z => (z.1, restrictDist A1 z.2))) ⊗ₘ
        L'.comap Prod.snd measurable_snd).map (fun z => (z.1.1, z.2)) ∧
      ∀ᵐ a ∂(gffLaw U m).map (restrictDist A1), ∀ᵐ f ∂L' a, restrictDist A1 f = a := by
    intro A1 h1
    subst h1
    exact ⟨L, inferInstance, hRec, hglue⟩
  obtain ⟨L', hL', hRec', hglue'⟩ := gen A hA'
  haveI := hL'
  -- the rectangle identity
  set M := JU ⊗ₘ L'.comap Prod.snd measurable_snd with hM
  let I : (PlaneRay × Fld A) × Fld U → ExitPair U := fun z => (z.1.1, z.2)
  have hI : Measurable I := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hJM : J = M.map I := hRec'
  have hκm : Measurable fun f : Fld U => κ (restrictDist A f) :=
    κ.measurable.comp (measurable_restrictDist A)
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hκm.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun s C hs hC => ?_⟩
  have hLs : Measurable fun a => L' a s := L'.measurable_coe hs
  have hκC : Measurable fun a => κ a C := κ.measurable_coe hC
  have hsw : ∀ᵐ a ∂JU.map Prod.snd, ∀ᵐ f ∂L' a, restrictDist A f = a := hsnd.symm ▸ hglue'
  have hsw' : ∀ᵐ y ∂JU, ∀ᵐ f ∂L' y.2, restrictDist A f = y.2 :=
    ae_of_ae_map measurable_snd.aemeasurable hsw
  have hL : J {x | x.2 ∈ s ∧ x.1 ∈ C} = ∫⁻ a, L' a s * κ a C ∂(JU.map Prod.snd) := by
    have hm : MeasurableSet {x : ExitPair U | x.2 ∈ s ∧ x.1 ∈ C} :=
      (measurable_snd hs).inter (measurable_fst hC)
    have h1 : J {x | x.2 ∈ s ∧ x.1 ∈ C} =
        ∫⁻ y, ((Prod.fst ⁻¹' C).indicator (fun y => L' y.2 s)) y ∂JU := by
      rw [hJM, Measure.map_apply hI hm, hM, Measure.compProd_apply (hI hm)]
      refine lintegral_congr fun y => ?_
      rw [Kernel.comap_apply]
      by_cases hy : y.1 ∈ C
      · rw [indicator_of_mem (show y ∈ Prod.fst ⁻¹' C from hy)]
        congr 1
        ext f
        exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
      · rw [indicator_of_notMem (show y ∉ Prod.fst ⁻¹' C from hy)]
        refine measure_mono_null (fun f h => ?_) measure_empty
        exact hy h.2
    have hF : Measurable fun z : Fld A × PlaneRay => (Prod.snd ⁻¹' C).indicator
        (fun z => L' z.1 s) z := (hLs.comp measurable_fst).indicator (measurable_snd hC)
    have h2 : (∫⁻ y, ((Prod.fst ⁻¹' C).indicator (fun y => L' y.2 s)) y ∂JU) =
        ∫⁻ z, (Prod.snd ⁻¹' C).indicator (fun z => L' z.1 s) z ∂(JU.map Prod.swap) := by
      rw [lintegral_map hF measurable_swap]
      rfl
    rw [h1, h2, ← hdis, Measure.lintegral_compProd hF]
    refine lintegral_congr fun a => ?_
    have e : (fun b => (Prod.snd ⁻¹' C).indicator (fun z : Fld A × PlaneRay => L' z.1 s) (a, b)) =
        C.indicator (fun _ => L' a s) := by
      funext b
      by_cases h : b ∈ C
      · rw [indicator_of_mem h, indicator_of_mem (show (a, b) ∈ Prod.snd ⁻¹' C from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show (a, b) ∉ Prod.snd ⁻¹' C from h)]
    rw [e, lintegral_indicator_const hC]
  have hR : (∫⁻ x in Prod.snd ⁻¹' s, κ (restrictDist A x.2) C ∂J) =
      ∫⁻ a, L' a s * κ a C ∂(JU.map Prod.snd) := by
    have hF : Measurable fun x : ExitPair U => κ (restrictDist A x.2) C :=
      (hκC.comp (measurable_restrictDist A)).comp measurable_snd
    have hF' := hF.indicator (measurable_snd hs : MeasurableSet (Prod.snd ⁻¹' s : Set (ExitPair U)))
    rw [← lintegral_indicator (measurable_snd hs)]
    conv_lhs => rw [hJM]
    rw [lintegral_map hF' hI, hM, Measure.lintegral_compProd
      (f := fun w => (Prod.snd ⁻¹' s).indicator
        (fun x : ExitPair U => κ (restrictDist A x.2) C) (I w)) (hF'.comp hI),
      lintegral_map (f := fun a => L' a s * κ a C) (hLs.mul hκC) measurable_snd]
    refine lintegral_congr_ae (hsw'.mono fun y hy => ?_)
    dsimp only
    rw [Kernel.comap_apply]
    have e : (fun f => (Prod.snd ⁻¹' s).indicator
          (fun x : ExitPair U => κ (restrictDist A x.2) C) (I (y, f)))
        =ᵐ[L' y.2] s.indicator (fun _ => κ y.2 C) := by
      refine hy.mono fun f hf => ?_
      beta_reduce
      by_cases h : f ∈ s
      · rw [indicator_of_mem h,
          indicator_of_mem (show I (y, f) ∈ Prod.snd ⁻¹' s from h)]
        show κ (restrictDist A f) C = κ y.2 C
        rw [hf]
      · rw [indicator_of_notMem h,
          indicator_of_notMem (show I (y, f) ∉ Prod.snd ⁻¹' s from h)]
    exact (lintegral_congr_ae e).trans (by rw [lintegral_indicator_const hs, mul_comm])
  rw [hL, hR]

end IGBlueprint.Lib.N27_5
