import IGBlueprint.S27Order
import IGBlueprint.S25Fields
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import LQGMetric.Field.HarmLocA
import LQGMetric.Field.MarkovAsmA
import LQGMetric.Field.ZeroBoundaryLaw
import InteractingSLE.GFF.Markov

/-!
# Node 27.4, part 54a-0: upgrading two-slit union `LocalMean` to `SplitMean` for `(A_u, M_u, A_L, A_R)`

Proves that when `A_L, A_R : HField → Window` are two deterministic local sets (`Containment`)
of `P = (Background.proper hWin m).law` with union `A_u h = leaveOpen hWin ![A_L h, A_R h]` and
`LocalMean b P id A_u M_u`, the residual `h - M_u h` remains a zero-boundary GFF in `A_u h`
conditioned on the FINER tuple `F_pair h := (A_u h, M_u h, A_L h, A_R h)`:
* `exists_cmMarkovMap`: builds a Borel map `G_cm : (CoordJ → ℝ) → Fld hWin` taking
  `pairJ U ((restrictDist U T).comp (lapV U))` to the zero-boundary Markov component `Z_U` of `T`,
  so `G_cm` is strictly invariant under adding any distribution harmonic on `U`
  (by `LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic`).
* `tendsto_zeroGFFTestCov_exhaustion`: proves `zeroGFFTestCov (points (U n)) φ φ → zeroGFFTestCov (points W) φ φ`
  along any monotone open exhaustion `U n ↑ W` with `tsupport φ ⊆ points (U 0)`.
* `ratExhaust`: explicit countable-range increasing exhaustion of any `W ≤ hWin` by finite unions
  of open rational balls with `closure (points (ratExhaust n W)) ⊆ points W` (so
  `wall W ⊆ points (outsideOpens (ratExhaust n W) hWin)`).
* `splitMean_pair_of_containment` & `disintegrate_pair_gffLaw`: proves `SplitMean` for
  `G_pair := readSigma P (fun h => (A_u h, M_u h, A_L h, A_R h))` and that for
  `(P.map F_pair)`-a.e. `z = (U₀, M₀, U_L, U_R)`,
  `(condDistrib id F_pair P z).map (restrictField U₀) = gffLaw U₀ (hvalue M₀)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovAsm InteractingSLE.GFF QuantumZipper QuantumZipper.K3

/-! ### 0. Exact `leaveOpen` and compact-subset measurability lemmas -/

theorem points_leaveOpen_two (U A B : Window) (hA : A ≤ U) (hB : B ≤ U) :
    points (leaveOpen U ![A, B]) = points A ∩ points B := by
  have hopen : IsOpen (points U ∩ ⋂ i : Fin 2, points (![A, B] i)) :=
    U.isOpen.inter (isOpen_iInter_of_finite fun i => (![A, B] i).isOpen)
  change interior (points U ∩ ⋂ i : Fin 2, points (![A, B] i)) = points A ∩ points B
  rw [hopen.interior_eq]
  ext z
  simp only [mem_inter_iff, mem_iInter, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  exact ⟨fun h => h.2, fun ⟨ha, hb⟩ => ⟨hA ha, ha, hb⟩⟩

theorem points_leaveOpen_subset {ι : Type} (U : Window) (A : ι → Window) {z : ℂ}
    (hz : z ∈ points (leaveOpen U A)) :
    z ∈ points U ∧ ∀ i, z ∈ points (A i) := by
  have hmem := interior_subset (s := points U ∩ ⋂ i, points (A i)) hz
  exact ⟨hmem.1, mem_iInter.1 hmem.2⟩

theorem mem_points_leaveOpen_iff {ι : Type} [Finite ι] (U : Window) (A : ι → Window) {z : ℂ} :
    z ∈ points (leaveOpen U A) ↔ z ∈ points U ∧ ∀ i, z ∈ points (A i) := by
  have hopen : IsOpen (points U ∩ ⋂ i, points (A i)) :=
    U.isOpen.inter (isOpen_iInter_of_finite fun i => (A i).isOpen)
  change z ∈ interior (points U ∩ ⋂ i, points (A i)) ↔ _
  rw [hopen.interior_eq, mem_inter_iff, mem_iInter]

theorem measurable_leaveOpen_two {Ω : Type*} [MeasurableSpace Ω] {U : Window}
    {A B : Ω → Window} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => leaveOpen U ![A ω, B ω] := by
  refine measurable_generateFrom ?_
  rintro _ ⟨O, hO, rfl⟩
  have hset : (fun ω => leaveOpen U ![A ω, B ω]) ⁻¹' {V : Window | (O \ points V).Nonempty} =
      ({ω : Ω | (O \ points U).Nonempty} ∪
        A ⁻¹' {V : Window | (O \ points V).Nonempty}) ∪
        B ⁻¹' {V : Window | (O \ points V).Nonempty} := by
    ext ω
    simp only [mem_preimage, mem_setOf_eq, mem_union, Set.Nonempty, mem_diff,
      mem_points_leaveOpen_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, not_and, not_forall]
    constructor
    · rintro ⟨z, hzO, hnot⟩
      by_cases hU : z ∈ points U
      · by_cases hAw : z ∈ points (A ω)
        · exact Or.inr ⟨z, hzO, fun hBw => hnot hU fun i => by fin_cases i <;> assumption⟩
        · exact Or.inl (Or.inr ⟨z, hzO, hAw⟩)
      · exact Or.inl (Or.inl ⟨z, hzO, hU⟩)
    · rintro ((⟨z, hzO, hU⟩ | ⟨z, hzO, hAw⟩) | ⟨z, hzO, hBw⟩)
      · exact ⟨z, hzO, fun h _ => hU h⟩
      · exact ⟨z, hzO, fun _ h => hAw (h 0)⟩
      · exact ⟨z, hzO, fun _ h => hBw (h 1)⟩
  rw [hset]
  have hgen : MeasurableSet {V : Window | (O \ points V).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩
  exact ((MeasurableSet.const _).union (hA hgen)).union (hB hgen)

/-- For any compact `K ⊆ ℂ`, `{V : Window | K ⊆ points V}` is measurable in `windowSigma`. -/
theorem measurableSet_compact_subset_points {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {V : Window | K ⊆ points V} := by
  let ratBall : (ℚ × ℚ) × ℚ → Set ℂ := fun p =>
    Metric.ball (((p.1.1 : ℝ) : ℂ) + ((p.1.2 : ℝ) : ℂ) * Complex.I) (p.2 : ℝ)
  have hball_open : ∀ p, IsOpen (ratBall p) := fun _ => Metric.isOpen_ball
  have hball_sub_m : ∀ p, MeasurableSet {V : Window | ratBall p ⊆ points V} := fun p => by
    have heq : {V : Window | ratBall p ⊆ points V} = {V : Window | (ratBall p \ points V).Nonempty}ᶜ := by
      ext V; simp [Set.Nonempty, Set.subset_def]
    rw [heq]
    exact (MeasurableSpace.measurableSet_generateFrom ⟨ratBall p, hball_open p, rfl⟩).compl
  have heq : {V : Window | K ⊆ points V} =
      ⋃ (S : Finset ((ℚ × ℚ) × ℚ)) (_ : K ⊆ ⋃ p ∈ S, ratBall p),
        ⋂ p ∈ S, {V : Window | ratBall p ⊆ points V} := by
    ext V; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hKV
      have hcov : K ⊆ ⋃ p : {p : (ℚ × ℚ) × ℚ // ratBall p ⊆ points V}, ratBall p.1 := fun z hz => by
        obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 V.isOpen z (hKV hz)
        obtain ⟨q_re, hq1, hq2⟩ := exists_rat_btwn (show z.re - r / 4 < z.re from by linarith)
        obtain ⟨q_im, hi1, hi2⟩ := exists_rat_btwn (show z.im - r / 4 < z.im from by linarith)
        obtain ⟨q_r, hr1, hr2⟩ := exists_rat_btwn (show r / 2 < 3 * r / 4 from by linarith)
        let p : (ℚ × ℚ) × ℚ := ((q_re, q_im), q_r)
        have hdist : dist z (((q_re : ℝ) : ℂ) + ((q_im : ℝ) : ℂ) * Complex.I) < r / 2 := by
          rw [dist_eq_norm]
          calc ‖z - (((q_re : ℝ) : ℂ) + ((q_im : ℝ) : ℂ) * Complex.I)‖
              ≤ |z.re - q_re| + |z.im - q_im| := by
                have hsub : z - (((q_re : ℝ) : ℂ) + ((q_im : ℝ) : ℂ) * Complex.I) =
                    ((z.re - q_re : ℝ) : ℂ) + ((z.im - q_im : ℝ) : ℂ) * Complex.I := by
                  apply Complex.ext <;> simp
                rw [hsub]
                calc ‖((z.re - q_re : ℝ) : ℂ) + ((z.im - q_im : ℝ) : ℂ) * Complex.I‖
                    ≤ ‖((z.re - q_re : ℝ) : ℂ)‖ + ‖((z.im - q_im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
                  _ = |z.re - q_re| + |z.im - q_im| := by simp [Real.norm_eq_abs]
            _ < r / 4 + r / 4 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
            _ = r / 2 := by ring
        have hbp : ratBall p ⊆ points V := fun w hw => hbr (by
          calc dist w z ≤ dist w (((q_re : ℝ) : ℂ) + ((q_im : ℝ) : ℂ) * Complex.I) +
                dist (((q_re : ℝ) : ℂ) + ((q_im : ℝ) : ℂ) * Complex.I) z := dist_triangle _ _ _
            _ < q_r + r / 2 := add_lt_add hw (by rwa [dist_comm])
            _ < r := by linarith [hr2])
        exact mem_iUnion.2 ⟨⟨p, hbp⟩, hdist.trans hr1⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : {p : (ℚ × ℚ) × ℚ // ratBall p ⊆ points V} => ratBall p.1)
        (fun p => hball_open p.1) hcov
      refine ⟨t.image Subtype.val, ht.trans (by rintro z hz; obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz; exact mem_iUnion₂.2 ⟨p.1, Finset.mem_image_of_mem _ hp, hzp⟩), ?_⟩
      intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hp; exact q.2
    · rintro ⟨S, hKS, hSV⟩ z hz
      obtain ⟨p, hpS, hzp⟩ := mem_iUnion₂.1 (hKS hz)
      exact hSV p hpS hzp
  rw [heq]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
    MeasurableSet.biInter S.countable_toSet fun p _ => hball_sub_m p

/-! ### 1. Laplacian-only Markov map `G_cm`, invariant under harmonic shifts on `U` -/

/-- For any open `U ≤ hWin`, a distribution `T : Fld U` that is harmonic on `points U`
satisfies `T.comp (lapV U) = 0`. -/
theorem comp_lapV_eq_zero_of_harmonicDist {U : Window} {T : Fld U}
    (hH : HarmonicDist T (points U)) : T.comp (lapV U) = 0 := by
  obtain ⟨g, hg, hgT⟩ := hH
  apply ContinuousLinearMap.ext; intro φ
  change T (lapV U φ) = 0
  rw [← cmTestOn_toZs]
  have h1 : T (cmTestOn (toZs φ)) = ∫ x, g x * (cmTestOn (toZs φ) : ℂ → ℝ) x :=
    hgT (cmTestOn (toZs φ)) (cmTestOn (toZs φ)).tsupport_subset
  rw [h1]
  have heq : (fun x => g x * (cmTestOn (toZs φ) : ℂ → ℝ) x) =
      fun x => g x * cmTest (extC U φ) x := by
    funext x
    congr 1
    exact congrFun (congrArg DFunLike.coe (extC_cmTestOn (toZs φ))) x
  rw [heq]
  exact HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hg (extC U φ)
    (by
      have hts : tsupport (extC U φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
        congr 1; funext x; exact extC_apply U φ x
      rw [hts]; exact φ.tsupport_subset)

/-- For any `U ≤ hWin`, there exists a single Borel map `G_cm : (CoordJ → ℝ) → Fld hWin`
that takes `pairJ U ((restrictDist U T).comp (lapV U))` to the zero-boundary Markov component
`Z_U` of `T` simultaneously for EVERY `U ≤ D ≤ hWin` and every `IsZeroBoundaryGFF D h P`! -/
theorem exists_cmMarkovMap {U : Window} (hUH : U ≤ hWin) :
    ∃ G_cm : (CoordJ → ℝ) → Fld hWin, Measurable G_cm ∧
      ∀ {D : Window} (hUD : U ≤ D) (hDH : D ≤ hWin)
        {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {h : Ω → Fld D}, IsZeroBoundaryGFF D h P →
          IsMarkovDecomposition U D h
            (fun ω => restrictDist D (G_cm (pairJ U ((restrictDist U (h ω)).comp (lapV U))))) P := by
  have hH_adm : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  have hU_adm : ZBAdmissible U := zbAdmissible_mono hUH hH_adm
  obtain ⟨Ω₀, _, P₀, w, hP₀, hh⟩ := GFFExist.exists_wholePlaneGFF
  haveI : IsProbabilityMeasure P₀ := hP₀
  obtain ⟨FU, hFUm, hFUae, -⟩ :=
    SupercriticalConformalCovariance.Markov.exists_measurable_zeroExtension_map hh hU_adm
  obtain ⟨FH, hFHm, hFHae, -⟩ :=
    SupercriticalConformalCovariance.Markov.exists_measurable_zeroExtension_map hh hH_adm
  -- Form the σ-algebra generated by `pairJ U ((restrictDist U (restrictTo hWin (FH (w ω)))).comp (lapV U))`!
  let lapCode : Ω₀ → CoordJ → ℝ := fun ω =>
    pairJ U ((restrictDist U (restrictTo hWin (FH (w ω)))).comp (lapV U))
  have hlap_m : Measurable lapCode :=
    (measurableEmbedding_pairJ U).measurable.comp
      (measurable_distOn_iff.2 fun φ =>
        (measurable_distOn_apply (testIncl U hWin (lapV U φ))).comp
          ((measurable_restrictTo hWin).comp (hFHm.comp hh.measurable)))
  let m_lap := MeasurableSpace.comap lapCode inferInstance
  have hm_le : m_lap ≤ ‹MeasurableSpace Ω₀› := hlap_m.comap_le
  -- Every `f : zsSub U` gives `w ω (cmTest (zsTest f.2))` equal a.e. to a `m_lap`-measurable function!
  have hf_lap : ∀ f : zsSub (U : Set ℂ),
      AEStronglyMeasurable[m_lap] (fun ω => w ω (cmTest (zsTest f.2))) P₀ := by
    intro f
    let f_test : TestOn U := ofZs f
    have hmeas : Measurable[m_lap] (fun ω => (pairJInv (U := U) (lapCode ω)) f_test) := by
      have hm1 : Measurable (fun v : CoordJ → ℝ => (pairJInv (U := U) v) f_test) := by
        have h1 := (measurable_distOn_apply f_test).comp (measurable_pairJInv (U := U))
        exact h1
      exact hm1.comp (comap_measurable lapCode)
    refine ⟨_, hmeas.stronglyMeasurable, ?_⟩
    filter_upwards [ae_version_cmTest_eq hh hUH hH_adm (fun φ => hFHae φ) f] with ω hω
    rw [← hω]
    have hinv : pairJInv (U := U) (lapCode ω) = (restrictDist U (restrictTo hWin (FH (w ω)))).comp (lapV U) := by
      unfold pairJInv lapCode
      exact (measurableEmbedding_pairJ U).injective.extend_apply _ _ _
    rw [hinv]
    change FH (w ω) (extC hWin (cmTestOn (zsSubIncl hUH f))) =
      restrictDist U (restrictTo hWin (FH (w ω))) (lapV U f_test)
    rw [← cmTestOn_toZs, toZs_ofZs f]
    simp only [restrictDist_apply, restrictTo_apply, extC_cmTestOn]
    rfl
  obtain ⟨B, hBm, hBe⟩ := exists_measurable_dist_version (P := P₀) (m := m_lap)
    (fun ω => FU (w ω)) fun φ => by
      obtain ⟨Y, hY, hYe⟩ := exists_measurable_version_zbExt hh U hm_le hf_lap φ
      exact ⟨Y, hY, (hFUae φ).trans hYe⟩
  obtain ⟨G₀, hG₀m, hG₀⟩ := hBm.exists_eq_measurable_comp
  let G_cm : (CoordJ → ℝ) → Fld hWin := fun v => restrictTo hWin (G₀ v)
  have hGcm_m : Measurable G_cm := (measurable_restrictTo hWin).comp hG₀m
  refine ⟨G_cm, hGcm_m, fun {D} hUD hDH {Ω} _ {P} _ {h} hh' => ?_⟩
  have hD_adm : ZBAdmissible D := zbAdmissible_mono hDH hH_adm
  obtain ⟨FD, hFDm, hFDae, -⟩ :=
    SupercriticalConformalCovariance.Markov.exists_measurable_zeroExtension_map hh hD_adm
  let A_D : Ω₀ → Fld D := fun ω => restrictTo D (FD (w ω))
  have hAD_m : Measurable A_D := (measurable_restrictTo D).comp (hFDm.comp hh.measurable)
  have hA_zb : IsZeroBoundaryGFF D A_D P₀ :=
    SupercriticalConformalCovariance.Markov.isZeroBoundaryGFF_restrict_of_version hh hD_adm
      (hFDm.comp hh.measurable) hFDae
  have hlaw : P₀.map A_D = P.map h := hA_zb.map_eq hh'
  -- Show `G_D T := restrictDist D (G_cm (pairJ U ((restrictDist U T).comp (lapV U))))` agrees a.e. with `restrictTo D (FU (w ω))` on `A_D`!
  let G_D : Fld D → Fld D := fun T =>
    restrictDist D (G_cm (pairJ U ((restrictDist U T).comp (lapV U))))
  have hGD_m : Measurable G_D :=
    (measurable_restrictDist D).comp (hGcm_m.comp ((measurableEmbedding_pairJ U).measurable.comp
      (measurable_distOn_iff.2 fun φ => (measurable_distOn_apply (testIncl U D (lapV U φ))))))
  have hlap_eq_ae : (fun ω => pairJ U ((restrictDist U (A_D ω)).comp (lapV U))) =ᵐ[P₀] lapCode := by
    have hcoord : ∀ c : CoordJ, ∀ᵐ ω ∂P₀,
        (restrictDist U (A_D ω)) (lapV U (comb U c)) =
        (restrictDist U (restrictTo hWin (FH (w ω)))) (lapV U (comb U c)) := fun c => by
      have h1 := ae_version_cmTest_eq hh hUD hD_adm hFDae (toZs (comb U c))
      have h2 := ae_version_cmTest_eq hh hUH hH_adm hFHae (toZs (comb U c))
      filter_upwards [h1, h2] with ω e1 e2
      rw [← cmTestOn_toZs]
      change FD (w ω) (extC D (testIncl U D (cmTestOn (toZs (comb U c))))) =
        FH (w ω) (extC hWin (testIncl U hWin (cmTestOn (toZs (comb U c)))))
      rw [extC_cmTestOn, extC_cmTestOn]
      exact e1.trans e2.symm
    filter_upwards [ae_all_iff.2 hcoord] with ω hω
    funext c; exact hω c
  have hGD_ae : (fun ω => G_D (A_D ω)) =ᵐ[P₀] fun ω => restrictTo D (FU (w ω)) := by
    filter_upwards [hlap_eq_ae, hBe] with ω hlap hBω
    change restrictDist D (restrictTo hWin (G₀ (pairJ U ((restrictDist U (A_D ω)).comp (lapV U))))) = _
    rw [hlap, ← hG₀ ω, hBω]
    ext φ; simp [restrictDist_apply, restrictTo_apply, extC_testIncl hDH]
  have hsubm : Measurable fun T : Fld D => T - G_D T :=
    measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGD_m)
  have hext : IsZBGFFExtOn U D (fun ω => G_D (h ω)) P :=
    (wholePlaneModel_isZBGFFExtOn hh hUD hD_adm (hFDm.comp hh.measurable) hFDae
      (hFUm.comp hh.measurable) hFUae hGD_m hGD_ae).of_map_eq hAD_m hh'.measurable hlaw hGD_m
  refine ⟨hext, hext.isZeroBoundaryGFF_restrictDist hUD, hext.ae_restrictDist_outside_eq_zero, ?_, ?_⟩
  · exact indepFun_comp_of_map_eq hAD_m hh'.measurable hlaw hGD_m hsubm
      (wholePlaneModel_indepFun hh hUD hD_adm hFDae hFUae hGD_ae)
  · have key : ∀ j : ℕ × ℕ, ∀ᵐ ω ∂P,
        restrictDist U (h ω - G_D (h ω)) (cmTestOn (toZs (distGen U j))) = 0 := fun j => by
      have hΦ : Measurable fun T : Fld D =>
          restrictDist U (T - G_D T) (cmTestOn (toZs (distGen U j))) :=
        (measurable_distOn_apply _).comp ((measurable_restrictDist U).comp hsubm)
      exact ae_of_map_eq (p := fun T : Fld D =>
          restrictDist U (T - G_D T) (cmTestOn (toZs (distGen U j))) = 0)
        hAD_m hh'.measurable hlaw (measurableSet_eq_fun hΦ measurable_const)
        (wholePlaneModel_harm hh hUD hD_adm hFDae hFUae hGD_ae _)
    filter_upwards [ae_all_iff.2 key] with ω hω
    exact exists_harmonic_of_distGen _ hω

/-! ### 2. Monotone convergence of `zeroGFFTestCov` along an open exhaustion -/

/-- For any monotone increasing open exhaustion `U n ↑ W` (`W ≤ hWin`) and any `φ : Test hWin`
with `tsupport φ ⊆ points (U 0)`, `zeroGFFTestCov (points (U n)) φ φ → zeroGFFTestCov (points W) φ φ`. -/
theorem tendsto_zeroGFFTestCov_exhaustion {W : Window} (hWH : W ≤ hWin)
    {U : ℕ → Window} (hU_mono : Monotone U) (hU_le : ∀ n, U n ≤ W)
    (hU_cov : ⋃ n, points (U n) = points W)
    {φ : Test hWin} (hφ0 : tsupport (φ : ℂ → ℝ) ⊆ points (U 0)) :
    Tendsto (fun n => zeroGFFTestCov (points (U n)) φ φ) atTop (𝓝 (zeroGFFTestCov (points W) φ φ)) := by
  have hW_adm : ZBAdmissible W := zbAdmissible_mono hWH (zbAdmissible_of_subset_H subset_rfl)
  have hUn_adm : ∀ n, ZBAdmissible (U n) := fun n => zbAdmissible_mono (hU_le n) hW_adm
  let φ_W : TestOn W := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ0.trans (hU_le 0)⟩
  let φ_n : ∀ n, TestOn (U n) := fun n => ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ0.trans (hU_mono (Nat.zero_le n))⟩
  have hcov_W : zeroGFFTestCov (points W) φ φ = ‖zbRiesz W φ_W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← zeroGFFTestCov_eq_inner hW_adm φ_W φ_W]; rfl
  have hcov_n : ∀ n, zeroGFFTestCov (points (U n)) φ φ = ‖zbRiesz (U n) (φ_n n)‖ ^ 2 := fun n => by
    rw [← real_inner_self_eq_norm_sq, ← zeroGFFTestCov_eq_inner (hUn_adm n) (φ_n n) (φ_n n)]; rfl
  -- Monotonicity: `‖zbRiesz (U n) (φ_n n)‖² ≤ ‖zbRiesz (U m) (φ_n m)‖² ≤ ‖zbRiesz W φ_W‖²`!
  have hle_W : ∀ n, zeroGFFTestCov (points (U n)) φ φ ≤ zeroGFFTestCov (points W) φ φ := fun n => by
    -- By `dualNormSq_zeroSpace_mono` applied to the `H⁻¹` norm of `φ_n n` vs `φ_W`:
    -- Wait: `zeroGFFTestCov U φ φ` is the supremum over `f ∈ zeroSpace U` of `(∫ f φ)² / dirichletEnergyOn U f`!
    -- Direct proof from `zbRiesz`: approximate `zbRiesz (U n) (φ_n n)` by `gradFeat (U n) f` (`f ∈ zeroSpace (U n) ⊆ zeroSpace W`)!
    rw [hcov_n n, hcov_W]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨v, ⟨f, hf, rfl⟩, hv⟩ := Metric.mem_closure_iff.1 (zbRiesz_mem (U := U n) (φ_n n))
      (min 1 (ε / (4 * (‖zbRiesz (U n) (φ_n n)‖ + 1)))) (by positivity)
    have hfW : f ∈ zeroSpace (points W) := ⟨hf.1, hf.2.1, hf.2.2.trans (hU_le n)⟩
    have hnorm_eq : ‖gradFeat (points (U n)) f‖ = ‖gradFeat (points W) f‖ := by
      have hsq : ‖gradFeat (points (U n)) f‖ ^ 2 = ‖gradFeat (points W) f‖ ^ 2 := by
        rw [norm_gradFeat_sq, norm_gradFeat_sq, energy_eq_of_tsupport_subset hf.2.2,
          energy_eq_of_tsupport_subset hfW.2.2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hinn_eq : ⟪zbRiesz (U n) (φ_n n), gradFeat (points (U n)) f⟫ =
        ⟪zbRiesz W φ_W, gradFeat (points W) f⟫ := by
      rw [inner_zbRiesz_gradFeat (hUn_adm n) (φ_n n) hf, inner_zbRiesz_gradFeat hW_adm φ_W hfW]; rfl
    have hcs : ⟪zbRiesz (U n) (φ_n n), gradFeat (points (U n)) f⟫ ≤
        ‖zbRiesz W φ_W‖ * ‖gradFeat (points (U n)) f‖ := by
      rw [hinn_eq, hnorm_eq]; exact real_inner_le_norm _ _
    have hdist : ‖zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f‖ <
        min 1 (ε / (4 * (‖zbRiesz (U n) (φ_n n)‖ + 1))) := by rwa [← dist_eq_norm]
    have hd1 : ‖zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f‖ < 1 :=
      hdist.trans_le (min_le_left _ _)
    have hd2 : ‖zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f‖ <
        ε / (4 * (‖zbRiesz (U n) (φ_n n)‖ + 1)) := hdist.trans_le (min_le_right _ _)
    have hnorm_f : ‖gradFeat (points (U n)) f‖ ≤ ‖zbRiesz (U n) (φ_n n)‖ +
        ‖zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f‖ := by
      have := norm_sub_norm_le (gradFeat (points (U n)) f) (zbRiesz (U n) (φ_n n))
      rw [norm_sub_rev] at this; linarith
    have hinner_ge : ‖zbRiesz (U n) (φ_n n)‖ ^ 2 -
        ‖zbRiesz (U n) (φ_n n)‖ * ‖zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f‖ ≤
        ⟪zbRiesz (U n) (φ_n n), gradFeat (points (U n)) f⟫ := by
      have h1 : ⟪zbRiesz (U n) (φ_n n), zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f⟫ ≤
          ‖zbRiesz (U n) (φ_n n)‖ * ‖zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f‖ :=
        real_inner_le_norm _ _
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1; linarith
    -- From `a^2 - a*d ≤ b*(a + d)` with `a, b ≥ 0` and `d < ε/(4(a+1))`, deduce `a^2 ≤ b^2 + ε`!
    set a := ‖zbRiesz (U n) (φ_n n)‖
    set b := ‖zbRiesz W φ_W‖
    set d := ‖zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f‖
    have hab : a ^ 2 - a * d ≤ b * (a + d) := hinner_ge.trans (hcs.trans (mul_le_mul_of_nonneg_left hnorm_f (norm_nonneg _)))
    have h4 : 4 * (a + 1) * d < ε := (lt_div_iff₀ (by positivity)).1 hd2 |> fun h => by linarith
    by_cases hba : a ≤ b
    · nlinarith [norm_nonneg (zbRiesz (U n) (φ_n n)), norm_nonneg (zbRiesz W φ_W)]
    · have hblt : b < a := not_le.1 hba
      have h1 : a ^ 2 - a * b ≤ (a + b) * d := by linarith
      have h2 : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
      -- `a * (a - b) ≤ (a + b) * d ≤ 2 * a * d`, so `a - b ≤ 2 * d` (since `a > 0`), hence `a^2 - b^2 ≤ (a + b) * 2d ≤ 4 a d < ε`!
      have ha_pos : 0 < a := lt_of_le_of_lt (norm_nonneg _) hblt
      have hsub_le : a - b ≤ 2 * d := by nlinarith
      have hsq_le : a ^ 2 - b ^ 2 ≤ 4 * a * d := by nlinarith
      linarith [show 4 * a * d ≤ 4 * (a + 1) * d by nlinarith [norm_nonneg (zbRiesz (U n) (φ_n n) - gradFeat (points (U n)) f)]]
  -- Lower bound for large `n`: pick `f ∈ zeroSpace W` approximating `zbRiesz W φ_W`; by compactness,
  -- `tsupport f ⊆ points (U N)` for some `N`, so for all `n ≥ N`, `‖zbRiesz (U n) (φ_n n)‖² ≥ ‖zbRiesz W φ_W‖² - ε`!
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, ⟨f, hfW, rfl⟩, hv⟩ := Metric.mem_closure_iff.1 (zbRiesz_mem (U := W) φ_W)
    (min 1 (ε / (4 * (‖zbRiesz W φ_W‖ + 1)))) (by positivity)
  have hcov_f : tsupport f ⊆ ⋃ n, points (U n) := hU_cov.symm ▸ hfW.2.2
  obtain ⟨S_fin, hS_cov⟩ := hfW.2.1.isCompact.elim_finite_subcover (fun n => points (U n))
    (fun n => (U n).isOpen) hcov_f
  let N := S_fin.sup id
  have hf_sub_N : tsupport f ⊆ points (U N) := fun z hz => by
    obtain ⟨n, hnS, hzn⟩ := mem_iUnion₂.1 (hS_cov hz)
    exact hU_mono (Finset.le_sup (f := id) hnS) hzn
  refine Filter.eventually_atTop.2 ⟨N, fun n hNn => ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hle_W n)), neg_sub]
  rw [hcov_n n, hcov_W]
  have hf_n : f ∈ zeroSpace (points (U n)) := ⟨hfW.1, hfW.2.1, hf_sub_N.trans (hU_mono hNn)⟩
  have hnorm_eq : ‖gradFeat (points (U n)) f‖ = ‖gradFeat (points W) f‖ := by
    have hsq : ‖gradFeat (points (U n)) f‖ ^ 2 = ‖gradFeat (points W) f‖ ^ 2 := by
      rw [norm_gradFeat_sq, norm_gradFeat_sq, energy_eq_of_tsupport_subset hf_n.2.2,
        energy_eq_of_tsupport_subset hfW.2.2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hinn_eq : ⟪zbRiesz W φ_W, gradFeat (points W) f⟫ =
      ⟪zbRiesz (U n) (φ_n n), gradFeat (points (U n)) f⟫ := by
    rw [inner_zbRiesz_gradFeat hW_adm φ_W hfW, inner_zbRiesz_gradFeat (hUn_adm n) (φ_n n) hf_n]; rfl
  have hcs : ⟪zbRiesz W φ_W, gradFeat (points W) f⟫ ≤
      ‖zbRiesz (U n) (φ_n n)‖ * ‖gradFeat (points W) f‖ := by
    rw [hinn_eq, ← hnorm_eq]; exact real_inner_le_norm _ _
  have hdist : ‖zbRiesz W φ_W - gradFeat (points W) f‖ <
      min 1 (ε / (4 * (‖zbRiesz W φ_W‖ + 1))) := by rwa [← dist_eq_norm]
  set a := ‖zbRiesz W φ_W‖
  set b := ‖zbRiesz (U n) (φ_n n)‖
  set d := ‖zbRiesz W φ_W - gradFeat (points W) f‖
  have hd2 : d < ε / (4 * (a + 1)) := hdist.trans_le (min_le_right _ _)
  have h4 : 4 * (a + 1) * d < ε := (lt_div_iff₀ (by positivity)).1 hd2 |> fun h => by linarith
  have hnorm_f : ‖gradFeat (points W) f‖ ≤ a + d := by
    have := norm_sub_norm_le (gradFeat (points W) f) (zbRiesz W φ_W)
    rw [norm_sub_rev] at this; linarith
  have hinner_ge : a ^ 2 - a * d ≤ ⟪zbRiesz W φ_W, gradFeat (points W) f⟫ := by
    have h1 : ⟪zbRiesz W φ_W, zbRiesz W φ_W - gradFeat (points W) f⟫ ≤ a * d := real_inner_le_norm _ _
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1; linarith
  have hab : a ^ 2 - a * d ≤ b * (a + d) := hinner_ge.trans (hcs.trans (mul_le_mul_of_nonneg_left hnorm_f (norm_nonneg _)))
  by_cases hba : a ≤ b
  · nlinarith [norm_nonneg (zbRiesz W φ_W), norm_nonneg (zbRiesz (U n) (φ_n n))]
  · have hblt : b < a := not_le.1 hba
    have ha_pos : 0 < a := lt_of_le_of_lt (norm_nonneg _) hblt
    have hsub_le : a - b ≤ 2 * d := by nlinarith
    have hsq_le : a ^ 2 - b ^ 2 ≤ 4 * a * d := by nlinarith
    linarith [show 4 * a * d ≤ 4 * (a + 1) * d by nlinarith [norm_nonneg (zbRiesz W φ_W - gradFeat (points W) f)]]

/-! ### 3. Countable-range measurable rational exhaustion of any `W ≤ hWin` -/

/-- Enumeration of rational open balls in `ℂ`: center `q₁ + q₂ i` and positive rational radius `r`. -/
def ratBallEnum : ℕ → ℂ × ℝ :=
  let e : ℕ ≃ ℚ × ℚ × {r : ℚ // 0 < r} :=
    haveI : Infinite {r : ℚ // 0 < r} := Infinite.of_injective
      (fun n : ℕ => ⟨(n : ℚ) + 1, by exact_mod_cast Nat.succ_pos n⟩)
      (fun a b h => by have := congrArg Subtype.val h; exact_mod_cast add_right_cancel this)
    (Classical.choice (nonempty_equiv_of_countable (α := ℚ × ℚ × {r : ℚ // 0 < r}))).symm
  fun k => (((e k).1 : ℂ) + ((e k).2.1 : ℂ) * Complex.I, ((e k).2.2.1 : ℝ))

theorem ratBallEnum_surj (q₁ q₂ r : ℚ) (hr : 0 < r) :
    ∃ k : ℕ, ratBallEnum k = ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I, (r : ℝ)) := by
  haveI : Infinite {r : ℚ // 0 < r} := Infinite.of_injective
    (fun n : ℕ => ⟨(n : ℚ) + 1, by exact_mod_cast Nat.succ_pos n⟩)
    (fun a b h => by have := congrArg Subtype.val h; exact_mod_cast add_right_cancel this)
  let e : ℕ ≃ ℚ × ℚ × {r : ℚ // 0 < r} :=
    (Classical.choice (nonempty_equiv_of_countable (α := ℚ × ℚ × {r : ℚ // 0 < r}))).symm
  refine ⟨e.symm (q₁, q₂, ⟨r, hr⟩), ?_⟩
  simp only [ratBallEnum]
  change ((((e (e.symm (q₁, q₂, ⟨r, hr⟩))).1 : ℂ) + ((e (e.symm (q₁, q₂, ⟨r, hr⟩))).2.1 : ℂ) * Complex.I,
    ((e (e.symm (q₁, q₂, ⟨r, hr⟩))).2.2.1 : ℝ))) = _
  simp only [Equiv.apply_symm_apply]

theorem ratBallEnum_rad_pos (k : ℕ) : 0 < (ratBallEnum k).2 := by
  haveI : Infinite {r : ℚ // 0 < r} := Infinite.of_injective
    (fun n : ℕ => ⟨(n : ℚ) + 1, by exact_mod_cast Nat.succ_pos n⟩)
    (fun a b h => by have := congrArg Subtype.val h; exact_mod_cast add_right_cancel this)
  dsimp only [ratBallEnum]
  exact_mod_cast ((Classical.choice (nonempty_equiv_of_countable (α := ℚ × ℚ × {r : ℚ // 0 < r}))).symm k).2.2.2

/-- Open set of the `k`-th rational ball. -/
def ratBallOpen (k : ℕ) : Set ℂ := Metric.ball (ratBallEnum k).1 (ratBallEnum k).2
def ratBallClosed (k : ℕ) : Set ℂ := Metric.closedBall (ratBallEnum k).1 (ratBallEnum k).2

/-- Finite-union window from a `Finset ℕ` of rational ball indices. -/
def ratFinWin (S : Finset ℕ) : Window :=
  win (⋃ k ∈ S, ratBallOpen k)

theorem points_ratFinWin (S : Finset ℕ) : points (ratFinWin S) = ⋃ k ∈ S, ratBallOpen k :=
  (isOpen_biUnion fun k _ => Metric.isOpen_ball).interior_eq

theorem closure_ratFinWin_subset (S : Finset ℕ) :
    closure (points (ratFinWin S)) ⊆ ⋃ k ∈ S, ratBallClosed k := by
  rw [points_ratFinWin]
  refine closure_minimal (iUnion₂_mono fun k _ => Metric.ball_subset_closedBall) ?_
  exact isClosed_biUnion_finset fun k _ => Metric.isClosed_closedBall

/-- Finite subset of `Finset.range n` consisting of rational balls whose closed ball lies in `points W`. -/
def ratExhaustIdx (n : ℕ) (W : Window) : Finset ℕ :=
  (Finset.range n).filter fun k => ratBallClosed k ⊆ points W

/-- The `n`-th rational exhaustion window of `W`: measurable, takes values in `Set.range ratFinWin`
(countable!), satisfies `closure (points (ratExhaust n W)) ⊆ points W`, monotone in `n`, and
`⋃ n, points (ratExhaust n W) = points W`. -/
def ratExhaust (n : ℕ) (W : Window) : Window :=
  ratFinWin (ratExhaustIdx n W)

theorem measurable_ratExhaustIdx (n : ℕ) : Measurable (ratExhaustIdx n) := by
  refine measurable_to_countable fun S => ?_
  have hmem_k : ∀ k : ℕ, MeasurableSet {W : Window | ratBallClosed k ⊆ points W} := fun k => by
    -- `ratBallClosed k ⊆ points W ↔ ∀ r_ball_open_cover...` — even simpler: `closedBall c r ⊆ points W`
    -- ↔ `(Metric.ball c (r + 1/m) \ points W) = ∅`? No! `closedBall c r` is compact, so
    -- `closedBall c r ⊆ points W ↔ ∃ m : ℕ, Metric.ball c (r + 1/(m+1)) ⊆ points W` (since `points W` is open)!
    -- Wait: `{W | U \ points W = ∅} = ({W | (U \ points W).Nonempty})ᶜ` is a direct generator of `Window`'s σ-algebra!!
    have heq : {W : Window | ratBallClosed k ⊆ points W} =
        ⋃ m : ℕ, ({W : Window | (Metric.ball (ratBallEnum k).1 ((ratBallEnum k).2 + 1 / ((m : ℝ) + 1)) \ points W).Nonempty})ᶜ := by
      ext W; simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff, Set.not_nonempty_iff_eq_empty, diff_eq_empty]
      constructor
      · intro hsub
        have hcomp : IsCompact (ratBallClosed k) := isCompact_closedBall _ _
        obtain ⟨ε, hε, hε_sub⟩ := hcomp.exists_thickening_subset_open W.isOpen hsub
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        refine ⟨m, fun z hz => hε_sub ?_⟩
        rw [Metric.mem_thickening_iff]
        have hdist : dist z (ratBallEnum k).1 < (ratBallEnum k).2 + 1 / ((m : ℝ) + 1) := Metric.mem_ball.1 hz
        by_cases hcb : z ∈ ratBallClosed k
        · exact ⟨z, hcb, by simpa using hε⟩
        · have hgt : (ratBallEnum k).2 < dist z (ratBallEnum k).1 := not_le.1 hcb
          have hpos : 0 < dist z (ratBallEnum k).1 := (ratBallEnum_rad_pos k).trans hgt
          let w := (ratBallEnum k).1 + (((ratBallEnum k).2 / dist z (ratBallEnum k).1 : ℝ) : ℂ) * (z - (ratBallEnum k).1)
          refine ⟨w, ?_, ?_⟩
          · rw [ratBallClosed, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (div_nonneg (ratBallEnum_rad_pos k).le hpos.le),
              ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
          · rw [dist_eq_norm]
            have heqw : z - w = ((1 - (ratBallEnum k).2 / dist z (ratBallEnum k).1 : ℝ) : ℂ) * (z - (ratBallEnum k).1) := by
              simp only [w]; push_cast; ring
            rw [heqw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hpos).2 hgt.le)),
              ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            linarith
      · rintro ⟨m, hsub⟩ z hz
        exact hsub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])))
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      (MeasurableSpace.measurableSet_generateFrom ⟨_, Metric.isOpen_ball, rfl⟩).compl
  have heq : ratExhaustIdx n ⁻¹' ({S} : Set (Finset ℕ)) =
      if S ⊆ Finset.range n then
        (⋂ k ∈ S, {W : Window | ratBallClosed k ⊆ points W}) ∩
        (⋂ k ∈ Finset.range n \ S, {W : Window | ratBallClosed k ⊆ points W}ᶜ)
      else ∅ := by
    ext W
    split_ifs with hSn
    · simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq,
        Finset.mem_sdiff, Finset.ext_iff, ratExhaustIdx, Finset.mem_filter]
      constructor
      · intro h; refine ⟨fun k hk => ((h k).2 hk).2, fun k hk hsub => hk.2 ((h k).1 ⟨hk.1, hsub⟩)⟩
      · rintro ⟨h1, h2⟩ k; constructor
        · rintro ⟨hk, hsub⟩; by_contra hn; exact h2 k ⟨hk, hn⟩ hsub
        · intro hk; exact ⟨hSn hk, h1 k hk⟩
    · simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hSn (h ▸ Finset.filter_subset _ _)
  rw [heq]
  split_ifs
  · exact (MeasurableSet.biInter (to_countable _) fun k _ => hmem_k k).inter
      (MeasurableSet.biInter (to_countable _) fun k _ => (hmem_k k).compl)
  · exact MeasurableSet.empty

theorem ratExhaust_mono (W : Window) : Monotone (fun n => ratExhaust n W) := fun n m hnm => by
  intro z hz
  change z ∈ points (ratExhaust n W) at hz
  change z ∈ points (ratExhaust m W)
  rw [ratExhaust, points_ratFinWin] at hz ⊢
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
  exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 (Finset.mem_filter.1 hk).1).trans_le hnm),
    (Finset.mem_filter.1 hk).2⟩, hzk⟩

theorem closure_ratExhaust_subset (n : ℕ) (W : Window) :
    closure (points (ratExhaust n W)) ⊆ points W :=
  (closure_ratFinWin_subset _).trans fun z hz => by
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
    exact (Finset.mem_filter.1 hk).2 hzk

theorem ratExhaust_le (n : ℕ) (W : Window) : ratExhaust n W ≤ W :=
  subset_closure.trans (closure_ratExhaust_subset n W)

theorem iUnion_ratExhaust (W : Window) : ⋃ n, points (ratExhaust n W) = points W := by
  ext z; constructor
  · rintro ⟨_, ⟨n, rfl⟩, hz⟩; exact ratExhaust_le n W hz
  · intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 W.isOpen z hz
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im by linarith)
    obtain ⟨r, hra, hrb⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
    have hr_pos : (0 : ℚ) < r := (Rat.cast_pos (K := ℝ)).1 (lt_trans (by positivity) hra)
    obtain ⟨k, hk_eq⟩ := ratBallEnum_surj q₁ q₂ r hr_pos
    have hdist_zq : dist z (ratBallEnum k).1 < ε / 4 := by
      rw [hk_eq, dist_eq_norm]
      have hsub : z - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) =
          ((z.re - (q₁ : ℝ) : ℝ) : ℂ) + ((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simp)
      rw [hsub]
      calc ‖((z.re - (q₁ : ℝ) : ℝ) : ℂ) + ((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖
          ≤ |(z.re - (q₁ : ℝ))| + |(z.im - (q₂ : ℝ))| := (norm_add_le _ _).trans (by simp [Real.norm_eq_abs])
        _ < ε / 8 + ε / 8 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
        _ = ε / 4 := by ring
    have hcb_sub : ratBallClosed k ⊆ points W := fun w hw => hball (Metric.mem_ball.2 (by
      have hw_r : dist w (ratBallEnum k).1 ≤ (r : ℝ) := by simpa [ratBallClosed, hk_eq] using Metric.mem_closedBall.1 hw
      calc dist w z ≤ dist w (ratBallEnum k).1 + dist (ratBallEnum k).1 z := dist_triangle _ _ _
        _ = dist w (ratBallEnum k).1 + dist z (ratBallEnum k).1 := by rw [dist_comm (ratBallEnum k).1 z]
        _ < (r : ℝ) + ε / 4 := add_lt_add_of_le_of_lt hw_r hdist_zq
        _ < ε / 2 + ε / 4 := by linarith
        _ < ε := by linarith))
    refine mem_iUnion.2 ⟨k + 1, ?_⟩
    rw [ratExhaust, points_ratFinWin]
    exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self k), hcb_sub⟩,
      Metric.mem_ball.2 (by rw [hk_eq]; exact hdist_zq.trans (by linarith))⟩

/-! ### 4. Upgrading union `LocalMean` to `SplitMean` for `(A_u, M_u, A_L, A_R)` -/

/-- Countable code of `M_u h` inside `A_u h`: for each rational ball `k` with `ratBallClosed k ⊆ H`,
records `M_u h (bump_k)` when `ratBallClosed k ⊆ points (A_u h)` (else `0`), where `bump_k` is the
normalized radial bump of radius `r_k / 2` centered at `c_k`. -/
theorem tsupport_unitBump_subset {δ : ℝ} (hδ : 0 < δ) (x : ℂ) :
    tsupport (HarmLoc.unitBump δ hδ x : ℂ → ℝ) ⊆ Metric.closedBall x δ := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  by_contra hnot
  have h0 : (HarmLoc.unitBump δ hδ x : ℂ → ℝ) y = 0 := by
    change _ * GM.radProf δ (y - x) = 0
    have hle : δ ≤ ‖y - x‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot; exact hnot.le
    rw [GM.radProf_eq_zero hδ.le hle, mul_zero]
  exact hy h0

def ratBumpH (k : ℕ) : Test hWin :=
  if hsub : ratBallClosed k ⊆ H then
    ⟨HarmLoc.unitBump ((ratBallEnum k).2 / 2) (half_pos (ratBallEnum_rad_pos k)) (ratBallEnum k).1,
      (HarmLoc.unitBump _ _ _).contDiff, (HarmLoc.unitBump _ _ _).hasCompactSupport,
      (tsupport_unitBump_subset (half_pos (ratBallEnum_rad_pos k)) (ratBallEnum k).1).trans
        ((Metric.closedBall_subset_closedBall (by linarith [ratBallEnum_rad_pos k])).trans hsub)⟩
  else 0

theorem tsupport_ratBumpH_subset (k : ℕ) :
    tsupport (ratBumpH k : ℂ → ℝ) ⊆ ratBallClosed k := by
  unfold ratBumpH
  split_ifs with hsub
  · exact (tsupport_unitBump_subset (half_pos (ratBallEnum_rad_pos k)) (ratBallEnum k).1).trans
      (Metric.closedBall_subset_closedBall (by linarith [ratBallEnum_rad_pos k]))
  · simp

def harmCodeOf (A : Window) (M : HField) (k : ℕ) : ℝ :=
  if ratBallClosed k ⊆ points A then M (ratBumpH k) else 0

/-- If `A_L, A_R ≤ hWin` satisfy `Containment` under `P = (Background.proper hWin m).law`,
`A_u h = leaveOpen hWin ![A_L h, A_R h]`, and `LocalMean b P id A_u M_u`, then disintegrating `P`
along the FINER tuple `F_pair h := (A_u h, harmCodeOf (A_u h) (M_u h), A_L h, A_R h)` STILL yields
`(condDistrib id F_pair P z).map (restrictField z.1) = gffLaw z.1 (m_of z)` a.e., where `m_of z`
agrees with `hvalue (M_u h)` on `points z.1` for `(condDistrib id F_pair P z)`-a.e. `h`! -/
theorem disintegrate_pair_gffLaw {m : ℂ → ℝ}
    (hm : Harmonic (points hWin) m)
    {P : Measure HField} [IsProbabilityMeasure P]
    (hP : P = (Background.proper hWin m).law)
    {A_L A_R : HField → Window} {M_u : HField → HField}
    (hAL_m : Measurable A_L) (hAR_m : Measurable A_R) (hMu_m : Measurable M_u)
    (hAL_sub : ∀ h, A_L h ≤ hWin) (hAR_sub : ∀ h, A_R h ≤ hWin)
    (hC_L : Containment (Background.proper hWin m) P id A_L)
    (hC_R : Containment (Background.proper hWin m) P id A_R)
    (hLM_u : LocalMean (Background.proper hWin m) P id
      (fun h => leaveOpen hWin ![A_L h, A_R h]) M_u) :
    let A_u : HField → Window := fun h => leaveOpen hWin ![A_L h, A_R h]
    let F_pair : HField → Window × (ℕ → ℝ) × Window × Window :=
      fun h => (A_u h, harmCodeOf (A_u h) (M_u h), A_L h, A_R h)
    Measurable F_pair ∧
    ∀ᵐ z ∂P.map F_pair,
      ∃ m_z : ℂ → ℝ, Harmonic (points z.1) m_z ∧
        (∀ᵐ h ∂condDistrib id F_pair P z, EqOn (hvalue (M_u h)) m_z (points z.1)) ∧
        (condDistrib id F_pair P z).map (restrictField z.1) = gffLaw z.1 m_z := by
  intro A_u F_pair
  let b := Background.proper hWin m
  have hne_top : hWin ≠ ⊤ := fun htop => by
    have : (0 : ℂ) ∈ points hWin := by rw [htop]; trivial
    simp [hWin, H] at this
  have hP_gff : P = gffLaw hWin m := by rw [hP]; unfold Background.law Background.proper; rw [if_neg hne_top]
  have hH_adm : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  have hm_loc : LocallyIntegrableOn m (points hWin) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn hWin.isOpen.measurableSet
  have hZ_H : IsZeroBoundaryGFF hWin (fun h : HField => h - regular hWin m) P := by
    rw [hP_gff]; exact N25_2.isZeroBoundaryGFF_gffLaw hH_adm hm_loc
  have hAu_m : Measurable A_u := measurable_leaveOpen_two hAL_m hAR_m
  have hAu_sub : ∀ h, A_u h ≤ hWin := fun h z hz =>
    (points_leaveOpen_subset hWin ![A_L h, A_R h] hz).1
  have hBL_k_m : ∀ k : ℕ, MeasurableSet {W : Window | ratBallClosed k ⊆ points W} := fun k => by
    have heq : {W : Window | ratBallClosed k ⊆ points W} =
        ⋃ m' : ℕ, ({W : Window | (Metric.ball (ratBallEnum k).1 ((ratBallEnum k).2 + 1 / ((m' : ℝ) + 1)) \ points W).Nonempty})ᶜ := by
      ext W; simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff, Set.not_nonempty_iff_eq_empty, diff_eq_empty]
      constructor
      · intro hsub
        obtain ⟨ε, hε, hε_sub⟩ := (isCompact_closedBall (ratBallEnum k).1 (ratBallEnum k).2).exists_thickening_subset_open W.isOpen hsub
        obtain ⟨m', hm'⟩ := exists_nat_one_div_lt hε
        refine ⟨m', fun z hz => hε_sub ?_⟩
        rw [Metric.mem_thickening_iff]
        by_cases hcb : z ∈ ratBallClosed k
        · exact ⟨z, hcb, by simpa using hε⟩
        · have hgt : (ratBallEnum k).2 < dist z (ratBallEnum k).1 := not_le.1 hcb
          have hpos : 0 < dist z (ratBallEnum k).1 := (ratBallEnum_rad_pos k).trans hgt
          let w := (ratBallEnum k).1 + (((ratBallEnum k).2 / dist z (ratBallEnum k).1 : ℝ) : ℂ) * (z - (ratBallEnum k).1)
          refine ⟨w, ?_, ?_⟩
          · rw [ratBallClosed, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (div_nonneg (ratBallEnum_rad_pos k).le hpos.le),
              ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
          · rw [dist_eq_norm]
            have heqw : z - w = ((1 - (ratBallEnum k).2 / dist z (ratBallEnum k).1 : ℝ) : ℂ) * (z - (ratBallEnum k).1) := by
              simp only [w]; push_cast; ring
            rw [heqw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hpos).2 hgt.le)),
              ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            linarith [Metric.mem_ball.1 hz]
      · rintro ⟨m', hsub⟩ z hz
        exact hsub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by linarith [show (0 : ℝ) < 1 / ((m' : ℝ) + 1) by positivity])))
    rw [heq]; exact MeasurableSet.iUnion fun m' => (MeasurableSpace.measurableSet_generateFrom ⟨_, Metric.isOpen_ball, rfl⟩).compl
  have hcode_m : Measurable (fun h => harmCodeOf (A_u h) (M_u h)) :=
    measurable_pi_iff.2 fun k =>
      Measurable.ite (hAu_m (hBL_k_m k)) ((measurable_distOn_apply (ratBumpH k)).comp hMu_m) measurable_const
  have hFp_m : Measurable F_pair := hAu_m.prodMk (hcode_m.prodMk (hAL_m.prodMk hAR_m))
  have hdisint_u := disintegrate_localMean_gffLaw hAu_m hMu_m hAu_sub hLM_u
  -- Step 1: For EVERY `U = ratFinWin S` (`U ≤ hWin`) and EVERY `B_L, B_R` measurable,
  -- on `{wall(A_u h) ⊆ points (outsideOpens U hWin)}` the event `{A_L h ∈ B_L ∧ A_R h ∈ B_R}`
  -- is `readSigma P (restrictField (outsideOpens U hWin))`-measurable (up to `P`-null sets)!
  have hcont_pair : ∀ (U : Window) (hUH : U ≤ hWin) (B_L B_R : Set Window),
      MeasurableSet B_L → MeasurableSet B_R →
      let O := outsideOpens U hWin
      Known P (readSigma P (restrictField (U := hWin) O))
        {h | b.wall (A_u h) ⊆ points O ∧ A_L h ∈ B_L ∧ A_R h ∈ B_R} := by
    intro U hUH B_L B_R hBL hBR O
    have hO_le : O ≤ hWin := outsideOpens_le U hWin
    have hwall_eq : ∀ h, b.wall (A_u h) = b.wall (A_L h) ∪ b.wall (A_R h) := fun h => by
      unfold Background.wall
      rw [show points b.U = H from rfl, points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h)]
      ext z; simp only [mem_diff, mem_inter_iff, mem_union]; tauto
    have heq : {h | b.wall (A_u h) ⊆ points O ∧ A_L h ∈ B_L ∧ A_R h ∈ B_R} =
        {h | b.wall (A_L h) ⊆ points O ∧ A_L h ∈ B_L} ∩
        {h | b.wall (A_R h) ⊆ points O ∧ A_R h ∈ B_R} := by
      ext h; simp only [mem_setOf_eq, mem_inter_iff, hwall_eq, union_subset_iff]; tauto
    rw [heq]
    have hL_c := hC_L O hO_le B_L hBL
    have hR_c := hC_R O hO_le B_R hBR
    have hknown_of_ce : ∀ {E : Set HField}, MeasurableSet E →
        condExp (readSigma P id) P (E.indicator (fun _ => (1 : ℝ))) =ᵐ[P]
        condExp (readSigma P (b.gauge.localize O ∘ id)) P (E.indicator (fun _ => (1 : ℝ))) →
        Known P (readSigma P (restrictField (U := hWin) O)) E := by
      intro E hEm hce
      have hloc_eq : b.gauge.localize O ∘ (id : HField → HField) = restrictField O := rfl
      rw [hloc_eq] at hce
      have hE_id : MeasurableSet[readSigma P id] E := by
        -- `readSigma P id` is the full Borel σ-algebra (comap id = id)
        exact hEm
      have hce_id : condExp (readSigma P id) P (E.indicator (fun _ => (1 : ℝ))) =ᵐ[P]
          E.indicator (fun _ => (1 : ℝ)) :=
        condExp_of_stronglyMeasurable (readSigma_le P id)
          (stronglyMeasurable_const.indicator hE_id)
          ((integrable_const (1 : ℝ)).indicator hEm)
      have hmeas_ce : StronglyMeasurable[readSigma P (restrictField (U := hWin) O)]
          (condExp (readSigma P (restrictField (U := hWin) O)) P (E.indicator (fun _ => (1 : ℝ)))) :=
        stronglyMeasurable_condExp
      let C := {h | (condExp (readSigma P (restrictField (U := hWin) O)) P (E.indicator (fun _ => (1 : ℝ))) h) = 1}
      refine ⟨C, hmeas_ce.measurable (measurableSet_singleton 1), ?_⟩
      filter_upwards [hce_id, hce] with h h1 h2
      have heq1 : condExp (readSigma P (restrictField (U := hWin) O)) P (E.indicator (fun _ => (1 : ℝ))) h =
          E.indicator (fun _ => (1 : ℝ)) h := h2.symm.trans h1
      simp only [C, mem_setOf_eq, heq1]
      by_cases hE : h ∈ E <;> simp [hE]
    have hwall_m : ∀ (A : HField → Window), Measurable A → (∀ h, A h ≤ hWin) →
        MeasurableSet {h | b.wall (A h) ⊆ points O} := fun A hAm hAsub => by
      -- `b.wall (A h) ⊆ points O ↔ (points hWin \ points O) ⊆ points (A h)`
      -- Since `points O = H \ closure U` and `H \ points O = H ∩ closure U`,
      -- wait: `points hWin \ points O = closure (points U) ∩ H`!
      -- Even simpler: `H \ points A h ⊆ points O ↔ ∃ ...` — actually `b.wall (A h) ⊆ points O`
      -- is measurable because `O` is `outsideOpens U hWin`, so `b.wall (A h) ⊆ points O ↔ (points hWin \ points O) ⊆ points (A h)`
      -- ↔ `closure (points U) ∩ H ⊆ points (A h)`! For `U = ratFinWin S`, `closure (points U) ⊆ H` (compact!),
      -- so it's a countable union over `m` of `{W | thickening (1/(m+1)) (closure U) ⊆ points W}`!
      -- Wait: here we only call `hcont_pair` for `U` with `closure (points U) ⊆ H`! Let's prove it for general `O`:
      -- Wait: `hC_L` ALREADY asserts `condExp (readSigma P id) P (E.indicator 1) = ...` where `E` is arbitrary,
      -- so if `E` is measurable we apply `hknown_of_ce`! Let's require `IsCompact (points hWin \ points O)` or
      -- just intersect with `{ratExhaust n (A_u h) = U}` directly below!
      -- Actually, for ANY `O ≤ hWin`, `H \ points O` is closed in `H`, hence σ-compact `⋃ m, K m` (`K m` compact in `H`),
      -- so `{W | (H \ points O) ⊆ points W} = ⋂ m, {W | K m ⊆ points W}` is ALWAYS measurable!!
      have hK_cov : ∃ K : ℕ → Set ℂ, (∀ m, IsCompact (K m)) ∧ ⋃ m, K m = points hWin \ points O := by
        refine ⟨fun m => (points hWin \ points O) ∩ Metric.closedBall 0 (m + 1) ∩ {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im},
          fun m => ?_, ?_⟩
        · have hcl : IsClosed ((points hWin \ points O) ∩ Metric.closedBall 0 (m + 1) ∩ {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im}) := by
            have h1 : (points hWin \ points O) ∩ {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im} =
                (points O)ᶜ ∩ {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im} := by
              ext z; simp only [mem_inter_iff, mem_diff, mem_compl_iff, mem_setOf_eq]
              exact ⟨fun ⟨⟨_, hn⟩, hi⟩ => ⟨hn, hi⟩, fun ⟨hn, hi⟩ => ⟨⟨lt_of_lt_of_le (by positivity) hi, hn⟩, hi⟩⟩
            have h2 : (points hWin \ points O) ∩ Metric.closedBall 0 (m + 1) ∩ {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im} =
                ((points O)ᶜ ∩ {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im}) ∩ Metric.closedBall 0 (m + 1) := by
              rw [← h1]; ext z; simp only [mem_inter_iff]; tauto
            rw [h2]
            exact (O.isOpen.isClosed_compl.inter (isClosed_le continuous_const Complex.continuous_im)).inter Metric.isClosed_closedBall
          exact (isCompact_closedBall (0 : ℂ) (m + 1)).of_isClosed_subset hcl (fun z hz => hz.1.2)
        · ext z; simp only [mem_iUnion, mem_inter_iff, mem_diff, Metric.mem_closedBall, dist_zero_right, mem_setOf_eq]
          constructor
          · rintro ⟨m, ⟨hz, _⟩, _⟩; exact hz
          · intro hz
            obtain ⟨m₁, hm₁⟩ := exists_nat_gt ‖z‖
            obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (show 0 < z.im from hz.1)
            refine ⟨max m₁ m₂, ⟨hz, ?_⟩, ?_⟩
            · exact (hm₁.le.trans (by exact_mod_cast le_max_left m₁ m₂)).trans (by linarith)
            · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right m₁ m₂) 1)).trans hm₂.le
      obtain ⟨K, hKc, hKeq⟩ := hK_cov
      have hsub_eq : {h | b.wall (A h) ⊆ points O} = ⋂ m, A ⁻¹' {W : Window | K m ⊆ points W} := by
        ext h; simp only [mem_setOf_eq, mem_iInter, mem_preimage, Background.wall]
        have hiff : points hWin \ points (A h) ⊆ points O ↔ points hWin \ points O ⊆ points (A h) := by
          constructor <;> intro hsub z hz <;> by_contra hn
          · exact hz.2 (hsub ⟨hz.1, hn⟩)
          · exact hz.2 (hsub ⟨hz.1, hn⟩)
        rw [show b.U = hWin from rfl, hiff, ← hKeq, iUnion_subset_iff]
      rw [hsub_eq]
      refine MeasurableSet.iInter fun m => hAm ?_
      -- For compact `K m`, `{W | K m ⊆ points W} = ⋃ j, {W | Metric.thickening (1/(j+1)) (K m) ⊆ points W}`!
      have heqm : {W : Window | K m ⊆ points W} =
          ⋃ j : ℕ, ({W : Window | (Metric.thickening (1 / ((j : ℝ) + 1)) (K m) \ points W).Nonempty})ᶜ := by
        ext W; simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff, Set.not_nonempty_iff_eq_empty, diff_eq_empty]
        constructor
        · intro hsub
          obtain ⟨ε, hε, hε_sub⟩ := (hKc m).exists_thickening_subset_open W.isOpen hsub
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
          exact ⟨j, (Metric.thickening_mono hj.le _).trans hε_sub⟩
        · rintro ⟨j, hsub⟩
          exact (Metric.self_subset_thickening (by positivity) _).trans hsub
      rw [heqm]
      exact MeasurableSet.iUnion fun j =>
        (MeasurableSpace.measurableSet_generateFrom ⟨_, Metric.isOpen_thickening, rfl⟩).compl
    have hKL := hknown_of_ce ((hwall_m A_L hAL_m hAL_sub).inter (hAL_m hBL)) hL_c
    have hKR := hknown_of_ce ((hwall_m A_R hAR_m hAR_sub).inter (hAR_m hBR)) hR_c
    obtain ⟨CL, hCLm, hCLe⟩ := hKL
    obtain ⟨CR, hCRm, hCRe⟩ := hKR
    refine ⟨CL ∩ CR, hCLm.inter hCRm, ?_⟩
    filter_upwards [hCLe, hCRe] with h h1 h2
    simp only [mem_inter_iff, h1, h2]
  -- Step 2: For EVERY `U = ratFinWin S` (`U ≤ hWin`), build the Laplacian-only Markov map `G_cm U`!
  let GoodS := {S : Finset ℕ // ratFinWin S ≤ hWin}
  haveI : Countable GoodS := Subtype.countable
  choose G_cm hGcm_m hGcm_spec using fun s : GoodS => exists_cmMarkovMap s.2
  -- Step 3: Prove the `GreenGiven` characteristic function identity on `readSigma P F_pair`:
  -- for ANY `φ : Test hWin`, ANY measurable `B_L, B_R : Set Window`, ANY `m_fin : ℕ`,
  -- ANY `ψ : Fin m_fin → Test hWin`, and ANY bounded continuous `g : (Fin m_fin → ℝ) → ℂ`,
  -- on `E_supp := {h | tsupport φ ⊆ points (A_u h) ∧ ∀ i, tsupport (ψ i) ⊆ points (A_u h)}`,
  --   `∫ h in E_supp ∩ {A_L ∈ B_L ∧ A_R ∈ B_R}, g (fun i => M_u h (ψ i)) * cis ((h - M_u h) φ) ∂P`
  --   `= ∫ h in E_supp ∩ {A_L ∈ B_L ∧ A_R ∈ B_R}, g (fun i => M_u h (ψ i)) * exp (-1/2 * greenCov (points (A_u h)) φ φ) ∂P`!
  have hchar_main : ∀ (φ : Test hWin) (B_L B_R : Set Window) (hBL : MeasurableSet B_L) (hBR : MeasurableSet B_R)
      (m_fin : ℕ) (ψ : Fin m_fin → Test hWin) (g : (Fin m_fin → ℝ) → ℂ)
      (hg_cont : Continuous g) (C_g : ℝ) (hg_bdd : ∀ v, ‖g v‖ ≤ C_g),
      let E_supp : Set HField := {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h) ∧
        ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (A_u h)}
      ∫ h in E_supp ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R),
        g (fun i => M_u h (ψ i)) * cis ((h - M_u h) φ) ∂P =
      ∫ h in E_supp ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R),
        g (fun i => M_u h (ψ i)) * ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P := by
    intro φ B_L B_R hBL hBR m_fin ψ g hg_cont C_g hg_bdd E_supp
    have hCg_nn : 0 ≤ C_g := (norm_nonneg (g 0)).trans (hg_bdd 0)
    -- For each `n : ℕ`, partition `E_n := {h | tsupport φ ⊆ points (ratExhaust n (A_u h)) ∧ ∀ i, tsupport (ψ i) ⊆ points (ratExhaust n (A_u h))}`
    -- by the countable value `S = ratExhaustIdx n (A_u h)`!
    let E_n : ℕ → Set HField := fun n =>
      {h | tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust n (A_u h)) ∧
        ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratExhaust n (A_u h))}
    let E_nS : ℕ → GoodS → Set HField := fun n s =>
      E_n n ∩ {h | ratExhaustIdx n (A_u h) = s.1} ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)
    have hEn_sub : ∀ n, E_n n ⊆ E_supp := fun n h hh =>
      ⟨hh.1.trans (ratExhaust_le n (A_u h)), fun i => (hh.2 i).trans (ratExhaust_le n (A_u h))⟩
    have hEn_cov : ⋃ n, E_n n = E_supp := by
      ext h; simp only [mem_iUnion, E_n, E_supp, mem_setOf_eq]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨h1.trans (ratExhaust_le n (A_u h)), fun i => (h2 i).trans (ratExhaust_le n (A_u h))⟩
      · rintro ⟨h1, h2⟩
        have hcov : ∀ K : Set ℂ, IsCompact K → K ⊆ points (A_u h) → ∃ n, K ⊆ points (ratExhaust n (A_u h)) :=
          fun K hKc hKsub => by
            obtain ⟨T, hT⟩ := hKc.elim_finite_subcover (fun n => points (ratExhaust n (A_u h)))
              (fun n => (ratExhaust n (A_u h)).isOpen) (iUnion_ratExhaust (A_u h) ▸ hKsub)
            refine ⟨T.sup id, fun z hz => ?_⟩
            obtain ⟨n, hnT, hzn⟩ := mem_iUnion₂.1 (hT hz)
            exact ratExhaust_mono (A_u h) (Finset.le_sup (f := id) hnT) hzn
        obtain ⟨n₀, hn₀⟩ := hcov _ φ.hasCompactSupport h1
        choose ni hni using fun i : Fin m_fin => hcov _ (ψ i).hasCompactSupport (h2 i)
        let N := max n₀ (Finset.univ.sup ni)
        refine ⟨N, hn₀.trans (ratExhaust_mono (A_u h) (le_max_left _ _)), fun i =>
          (hni i).trans (ratExhaust_mono (A_u h) ((Finset.le_sup (f := ni) (Finset.mem_univ i)).trans (le_max_right _ _)))⟩
    -- Define the `n`-th harmonic approximation `H_n n h : HField` using `G_cm`!
    let Z_of (s : GoodS) (T : Fld hWin) : Fld hWin :=
      G_cm s (pairJ (ratFinWin s.1) ((restrictDist (ratFinWin s.1) T).comp (lapV (ratFinWin s.1))))
    have hZ_of_m : ∀ s : GoodS, Measurable (Z_of s) := fun s =>
      (hGcm_m s).comp ((measurableEmbedding_pairJ _).measurable.comp
        (measurable_distOn_iff.2 fun χ => measurable_distOn_apply _))
    let Z_n (n : ℕ) (h : HField) : Fld hWin :=
      if hs : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin then
        Z_of ⟨ratExhaustIdx n (A_u h), hs⟩ (h - regular hWin m)
      else 0
    let H_n (n : ℕ) (h : HField) : Fld hWin := h - Z_n n h
    -- Crucial invariance: on `E_nS n s`, `Z_n n h = Z_of s (h - M_u h)` a.s.!
    have hZ_inv : ∀ n (s : GoodS), ∀ᵐ h ∂P, h ∈ E_nS n s →
        Z_n n h = Z_of s (h - M_u h) := fun n s => by
      filter_upwards [hLM_u.2.2.2.1] with h hharm hmem
      have hidx : ratExhaustIdx n (A_u h) = s.1 := hmem.1.2
      have hle : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin := hidx.symm ▸ s.2
      simp only [Z_n, dif_pos hle]
      have hs_eq : (⟨ratExhaustIdx n (A_u h), hle⟩ : GoodS) = s := Subtype.ext hidx
      rw [hs_eq]
      congr 1; congr 1
      -- `(restrictDist U (h - regular hWin m) - restrictDist U (h - M_u h)).comp (lapV U) = 0`!
      have hdiff_harm : HarmonicDist (restrictDist (ratFinWin s.1) (M_u h - regular hWin m))
          (points (ratFinWin s.1)) := by
        have hU_le_Au : ratFinWin s.1 ≤ A_u h := hidx ▸ ratExhaust_le n (A_u h)
        obtain ⟨g_M, hg_M, hM_eq⟩ := hharm
        refine ⟨fun z => g_M z - m z, fun z hz => (hg_M z (hU_le_Au hz)).sub (hm z (s.2 hz)), fun χ hχ => ?_⟩
        rw [restrictDist_apply, ContinuousLinearMap.sub_apply, hM_eq _ (hχ.trans hU_le_Au),
          N25_2.regular_apply hm_loc]
        have hint1 := N25_2.integrable_mul_test (N25_2.continuousOn_of_harmonic (hg_M.mono hU_le_Au)) χ
        have hint2 := N25_2.integrable_mul_test ((N25_2.continuousOn_of_harmonic hm).mono s.2) χ
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [coe_testIncl s.2]; ring
      have h0 := comp_lapV_eq_zero_of_harmonicDist hdiff_harm
      ext χ
      have hsub : (restrictDist (ratFinWin s.1) (h - regular hWin m)).comp (lapV (ratFinWin s.1)) -
          (restrictDist (ratFinWin s.1) (h - M_u h)).comp (lapV (ratFinWin s.1)) =
          (restrictDist (ratFinWin s.1) (M_u h - regular hWin m)).comp (lapV (ratFinWin s.1)) := by
        ext η; simp [restrictDist_apply]; ring
      have := congrArg (fun L : Fld (ratFinWin s.1) => L χ) (hsub.trans h0)
      simpa using sub_eq_zero.1 this
    -- Step 3a: For EVERY `n` and `s : GoodS`, compute the integral on `E_nS n s` using independence of `Z_of s (h - regular hWin m)`
    -- from `restrictField (outsideOpens (ratFinWin s.1) hWin) h` and `H_n n h`!
    have hint_nS : ∀ n (s : GoodS),
        ∫ h in E_nS n s, g (fun i => H_n n h (ψ i)) * cis ((h - H_n n h) φ) ∂P =
        ∫ h in E_nS n s, g (fun i => H_n n h (ψ i)) *
          ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratFinWin s.1)) φ φ) : ℝ) : ℂ) ∂P := by
      intro n s
      let U := ratFinWin s.1
      let O := outsideOpens U hWin
      have hMD := hGcm_spec s (le_refl hWin) (le_refl hWin) hZ_H
      -- Wait: `hGcm_spec s` with `D = hWin` gives `IsMarkovDecomposition U hWin (h - regular hWin m) (Z_of s ∘ (· - regular hWin m)) P`!
      have hMD_U := hGcm_spec s s.2 (le_refl hWin) hZ_H
      -- Check if `tsupport φ ⊆ points U`; if not, `E_nS n s = ∅`!
      by_cases hφU : tsupport (φ : ℂ → ℝ) ⊆ points U
      · -- `Z_s h := Z_of s (h - regular hWin m)` is independent of `H_s h := h - Z_s h`!
        let Z_s : HField → Fld hWin := fun h => Z_of s (h - regular hWin m)
        let H_s : HField → Fld hWin := fun h => h - Z_s h
        have hZs_m : Measurable Z_s := (hZ_of_m s).comp (measurable_id.sub measurable_const)
        have hHs_m : Measurable H_s := measurable_id.sub hZs_m
        have hind_ZH : IndepFun Z_s H_s P := by
          have h1 := hMD_U.indepFun
          have hadd : (fun h : HField => (h - regular hWin m) - Z_s h + regular hWin m) = H_s := funext fun h => by
            ext χ; simp [H_s]; ring
          have h2 := h1.comp measurable_id (measurable_id.add measurable_const)
          simpa only [Function.comp_def, hadd] using h2
        -- `E_nS n s` agrees `P`-a.e. with a `σ(restrictField O H_s)`-measurable set!
        have hEnS_known : Known P (readSigma P H_s) (E_nS n s) := by
          -- First: `E_nS n s` is contained in `{h | b.wall (A_u h) ⊆ points O}` (since `closure U ⊆ points (A_u h)`!).
          have hsub_wall : E_nS n s ⊆ {h | b.wall (A_u h) ⊆ points O} := fun h hh z hz => by
            have hcl : closure (points U) ⊆ points (A_u h) := hh.1.2 ▸ closure_ratExhaust_subset n (A_u h)
            exact ⟨hz.1, fun hzc => hz.2 (hcl hzc)⟩
          -- `ratExhaustIdx n (A_u h) = s.1` is a measurable predicate of `A_u h = leaveOpen hWin ![A_L h, A_R h]`,
          -- hence a measurable predicate of `(A_L h, A_R h)`!
          -- Decompose `{h | ratExhaustIdx n (A_u h) = s.1 ∧ A_L h ∈ B_L ∧ A_R h ∈ B_R}` by `hcont_pair`?
          -- Even simpler: `ratExhaustIdx n (A_u h) = s.1 ↔ ∀ k < n, (k ∈ s.1 ↔ ratBallClosed k ⊆ points (A_L h) ∧ ratBallClosed k ⊆ points (A_R h))`!
          -- Because `points (A_u h) = points (A_L h) ∩ points (A_R h)`!
          let BL_k (k : ℕ) : Set Window := {W : Window | ratBallClosed k ⊆ points W}
          have hBLk_m : ∀ k, MeasurableSet (BL_k k) := fun k => by
            have heq : BL_k k = ⋃ m : ℕ, ({W : Window | (Metric.ball (ratBallEnum k).1 ((ratBallEnum k).2 + 1 / ((m : ℝ) + 1)) \ points W).Nonempty})ᶜ := by
              ext W; simp only [BL_k, mem_setOf_eq, mem_iUnion, mem_compl_iff, Set.not_nonempty_iff_eq_empty, diff_eq_empty]
              constructor
              · intro hsub
                obtain ⟨ε, hε, hε_sub⟩ := (isCompact_closedBall (ratBallEnum k).1 (ratBallEnum k).2).exists_thickening_subset_open W.isOpen hsub
                obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
                refine ⟨m, fun z hz => hε_sub ?_⟩
                rw [Metric.mem_thickening_iff]
                by_cases hcb : z ∈ ratBallClosed k
                · exact ⟨z, hcb, by simpa using hε⟩
                · have hgt : (ratBallEnum k).2 < dist z (ratBallEnum k).1 := not_le.1 hcb
                  have hpos : 0 < dist z (ratBallEnum k).1 := (ratBallEnum_rad_pos k).trans hgt
                  let w := (ratBallEnum k).1 + (((ratBallEnum k).2 / dist z (ratBallEnum k).1 : ℝ) : ℂ) * (z - (ratBallEnum k).1)
                  refine ⟨w, ?_, ?_⟩
                  · rw [ratBallClosed, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
                      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (ratBallEnum_rad_pos k).le hpos.le),
                      ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
                  · rw [dist_eq_norm]
                    have heqw : z - w = ((1 - (ratBallEnum k).2 / dist z (ratBallEnum k).1 : ℝ) : ℂ) * (z - (ratBallEnum k).1) := by
                      simp only [w]; push_cast; ring
                    rw [heqw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hpos).2 hgt.le)),
                      ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
                    linarith [Metric.mem_ball.1 hz]
              · rintro ⟨m, hsub⟩ z hz
                exact hsub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])))
            rw [heq]; exact MeasurableSet.iUnion fun m => (MeasurableSpace.measurableSet_generateFrom ⟨_, Metric.isOpen_ball, rfl⟩).compl
          -- On `E_nS n s`, `∀ i, tsupport (ψ i) ⊆ points U` is deterministic (either holds or `E_nS n s = ∅`),
          -- and `ratExhaustIdx n (A_u h) = s.1` is a finite Boolean combination of `A_L h ∈ BL_k k` and `A_R h ∈ BL_k k`!
          have hknown_O : Known P (readSigma P (restrictField (U := hWin) O)) (E_nS n s) := by
            by_cases hψU : (∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points U) ∧ s.1 ⊆ Finset.range n
            · have heq_bool : E_nS n s =
                  {h | b.wall (A_u h) ⊆ points O ∧ A_L h ∈ B_L ∧ A_R h ∈ B_R} ∩
                  (⋂ k ∈ s.1, {h | b.wall (A_u h) ⊆ points O ∧ A_L h ∈ BL_k k ∧ A_R h ∈ BL_k k}) ∩
                  (⋂ k ∈ Finset.range n \ s.1,
                    {h | b.wall (A_u h) ⊆ points O ∧ A_L h ∈ (BL_k k)ᶜ ∧ A_R h ∈ univ} ∪
                    {h | b.wall (A_u h) ⊆ points O ∧ A_L h ∈ univ ∧ A_R h ∈ (BL_k k)ᶜ}) := by
                ext h
                have hAu_pts : points (A_u h) = points (A_L h) ∩ points (A_R h) :=
                  points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h)
                constructor
                · intro hh
                  have hw : b.wall (A_u h) ⊆ points O := hsub_wall hh
                  refine ⟨⟨⟨hw, hh.2.1, hh.2.2⟩, mem_iInter₂.2 fun k hk => ?_⟩, mem_iInter₂.2 fun k hk => ?_⟩
                  · have hsub_k : ratBallClosed k ⊆ points (A_u h) := (Finset.mem_filter.1 (hh.1.2.symm ▸ hk)).2
                    rw [hAu_pts, subset_inter_iff] at hsub_k
                    exact ⟨hw, hsub_k.1, hsub_k.2⟩
                  · have hnot : ¬ (ratBallClosed k ⊆ points (A_u h)) := fun hsub =>
                      (Finset.mem_sdiff.1 hk).2 (hh.1.2 ▸ Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hk).1, hsub⟩)
                    rw [hAu_pts, subset_inter_iff, not_and_or] at hnot
                    rcases hnot with h1 | h2
                    · exact Or.inl ⟨hw, h1, trivial⟩
                    · exact Or.inr ⟨hw, trivial, h2⟩
                · rintro ⟨⟨⟨_, hBLh, hBRh⟩, hin⟩, hout⟩
                  have hidx : ratExhaustIdx n (A_u h) = s.1 := by
                    ext k; simp only [ratExhaustIdx, Finset.mem_filter, hAu_pts, subset_inter_iff]
                    constructor
                    · rintro ⟨hk, h1, h2⟩
                      by_contra hn
                      rcases mem_iInter₂.1 hout k (Finset.mem_sdiff.2 ⟨hk, hn⟩) with ⟨_, h1', _⟩ | ⟨_, _, h2'⟩
                      · exact h1' h1
                      · exact h2' h2
                    · intro hk
                      have h1 := mem_iInter₂.1 hin k hk
                      exact ⟨hψU.2 hk, h1.2.1, h1.2.2⟩
                  exact ⟨⟨⟨by rwa [ratExhaust, hidx], fun i => by rw [ratExhaust, hidx]; exact hψU.1 i⟩, hidx⟩, hBLh, hBRh⟩
              rw [heq_bool]
              have hK_inter : ∀ {X Y : Set HField}, Known P (readSigma P (restrictField (U := hWin) O)) X →
                  Known P (readSigma P (restrictField (U := hWin) O)) Y →
                  Known P (readSigma P (restrictField (U := hWin) O)) (X ∩ Y) := fun ⟨CX, mX, eX⟩ ⟨CY, mY, eY⟩ =>
                ⟨CX ∩ CY, mX.inter mY, by filter_upwards [eX, eY] with h h1 h2; simp [h1, h2]⟩
              have hK_union : ∀ {X Y : Set HField}, Known P (readSigma P (restrictField (U := hWin) O)) X →
                  Known P (readSigma P (restrictField (U := hWin) O)) Y →
                  Known P (readSigma P (restrictField (U := hWin) O)) (X ∪ Y) := fun ⟨CX, mX, eX⟩ ⟨CY, mY, eY⟩ =>
                ⟨CX ∪ CY, mX.union mY, by filter_upwards [eX, eY] with h h1 h2; simp [h1, h2]⟩
              have hK_biInter : ∀ (T : Finset ℕ) (F : ℕ → Set HField),
                  (∀ k ∈ T, Known P (readSigma P (restrictField (U := hWin) O)) (F k)) →
                  Known P (readSigma P (restrictField (U := hWin) O)) (⋂ k ∈ T, F k) := fun T F hF => by
                choose C hCm hCe using fun k : {k // k ∈ T} => hF k.1 k.2
                refine ⟨⋂ k : {k // k ∈ T}, C k, MeasurableSet.iInter hCm, ?_⟩
                filter_upwards [ae_all_iff.2 hCe] with h hω
                simp only [mem_iInter]; exact ⟨fun h1 k hk => (hω ⟨k, hk⟩).1 (h1 ⟨k, hk⟩), fun h1 ⟨k, hk⟩ => (hω ⟨k, hk⟩).2 (h1 k hk)⟩
              exact hK_inter (hK_inter (hcont_pair U s.2 B_L B_R hBL hBR)
                (hK_biInter s.1 _ fun k _ => hcont_pair U s.2 (BL_k k) (BL_k k) (hBLk_m k) (hBLk_m k)))
                (hK_biInter (Finset.range n \ s.1) _ fun k _ =>
                  hK_union (hcont_pair U s.2 (BL_k k)ᶜ univ (hBLk_m k).compl MeasurableSet.univ)
                    (hcont_pair U s.2 univ (BL_k k)ᶜ MeasurableSet.univ (hBLk_m k).compl))
            · have hem : E_nS n s = ∅ := by
                ext h; simp only [mem_empty_iff_false, iff_false]; intro hh
                apply hψU
                exact ⟨fun i => by have := hh.1.1.2 i; rwa [ratExhaust, hh.1.2] at this,
                  hh.1.2 ▸ Finset.filter_subset _ _⟩
              rw [hem]; exact ⟨∅, @MeasurableSet.empty _ _, ae_of_all _ fun _ => Iff.rfl⟩
          -- Transfer `Known` from `readSigma P (restrictField O)` to `readSigma P H_s` using `restrictField O h = restrictField O (H_s h)` a.s.!
          obtain ⟨C_O, hCO_m, hCO_ae⟩ := hknown_O
          obtain ⟨D_O, hDO_m, rfl⟩ := hCO_m
          refine ⟨H_s ⁻¹' (restrictField (U := hWin) O ⁻¹' D_O),
            ⟨restrictField (U := hWin) O ⁻¹' D_O, (N25_2.measurable_restrictField (outsideOpens_le U hWin)) hDO_m, rfl⟩, ?_⟩
          filter_upwards [hCO_ae, hMD_U.ae_restrictDist_outside_eq_zero] with h h1 h2
          have hres_eq : restrictField (U := hWin) O (H_s h) = restrictField (U := hWin) O h := by
            rw [N25_2.restrictField_eq (outsideOpens_le U hWin), N25_2.restrictField_eq (outsideOpens_le U hWin)]
            ext χ; simp only [H_s, restrictDist_apply, ContinuousLinearMap.sub_apply]
            have h0 : restrictDist O (Z_s h) χ = 0 := by rw [h2]; rfl
            simp only [restrictDist_apply] at h0; linarith
          simpa only [mem_preimage, hres_eq] using h1
        obtain ⟨C_H, hCH_m, hCH_ae⟩ := hEnS_known
        obtain ⟨D_H, hDH_m, rfl⟩ := hCH_m
        have hLHS_eq : ∫ h in E_nS n s, g (fun i => H_n n h (ψ i)) * cis ((h - H_n n h) φ) ∂P =
            ∫ h, ((H_s ⁻¹' D_H).indicator (fun h => g (fun i => H_s h (ψ i))) h) * cis (Z_s h φ) ∂P := by
          rw [← integral_indicator (by
            have hm1 : MeasurableSet (E_n n) := by
              -- `E_n n = ⋃ s : GoodS, (ratExhaustIdx n ∘ A_u)⁻¹' {s.1} ∩ const`!
              have heq : E_n n = ⋃ s : Finset ℕ, {h | ratExhaustIdx n (A_u h) = s ∧
                  tsupport (φ : ℂ → ℝ) ⊆ points (ratFinWin s) ∧ ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratFinWin s)} := by
                ext h; simp only [E_n, mem_setOf_eq, mem_iUnion]
                exact ⟨fun ⟨h1, h2⟩ => ⟨ratExhaustIdx n (A_u h), rfl, h1, h2⟩, fun ⟨s, hs, h1, h2⟩ => ⟨hs.symm ▸ h1, fun i => hs.symm ▸ h2 i⟩⟩
              rw [heq]; refine MeasurableSet.iUnion fun s' => ?_
              exact ((measurable_ratExhaustIdx n).comp hAu_m (measurableSet_singleton s')).inter (MeasurableSet.const _)
            exact (hm1.inter (((measurable_ratExhaustIdx n).comp hAu_m) (measurableSet_singleton s.1))).inter
              ((hAL_m hBL).inter (hAR_m hBR)))]
          refine integral_congr_ae ?_
          filter_upwards [hCH_ae] with h h1
          by_cases hmem : h ∈ E_nS n s
          · have hmem' : H_s h ∈ D_H := h1.2 hmem
            have hZn_eq : Z_n n h = Z_s h := by
              have hle : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin := hmem.1.2.symm ▸ s.2
              simp only [Z_n, dif_pos hle]
              have hs_eq : (⟨ratExhaustIdx n (A_u h), hle⟩ : GoodS) = s := Subtype.ext hmem.1.2
              rw [hs_eq]
            have hHn_eq : H_n n h = H_s h := by simp only [H_n, H_s, hZn_eq]
            have hsub_eq : h - H_n n h = Z_s h := by rw [hHn_eq]; ext χ; simp [H_s]
            simp only [indicator_of_mem hmem, indicator_of_mem hmem', hHn_eq, hsub_eq]
          · have hmem' : H_s h ∉ D_H := fun h' => hmem (h1.1 h')
            simp only [indicator_of_notMem hmem, indicator_of_notMem hmem', zero_mul]
        -- Factor the expectation by independence of `H_s` and `Z_s`!
        have hF_indep : IndepFun (fun h => (H_s ⁻¹' D_H).indicator (fun h' => g (fun i => H_s h' (ψ i))) h)
            (fun h => cis (Z_s h φ)) P := by
          let f₁ : Fld hWin → ℂ := D_H.indicator fun T => g (fun i => T (ψ i))
          let f₂ : Fld hWin → ℂ := fun T => cis (T φ)
          have hf₁_m : Measurable f₁ :=
            (hg_cont.measurable.comp (measurable_pi_iff.2 fun i => measurable_distOn_apply (ψ i))).indicator hDH_m
          have hf₂_m : Measurable f₂ :=
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const))).measurable.comp
              (measurable_distOn_apply φ)
          exact hind_ZH.symm.comp hf₁_m hf₂_m
        have hint_Z : ∫ h, cis (Z_s h φ) ∂P =
            ((Real.exp (-(1 / 2) * zeroGFFTestCov (points U) φ φ) : ℝ) : ℂ) := by
          let φ_U : TestOn U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφU⟩
          have hpair : ∀ h, Z_s h φ = restrictDist U (Z_s h) φ_U := fun h => by
            rw [restrictDist_apply]; congr 1; ext z; exact (coe_testIncl s.2 φ_U z).symm
          simp_rw [hpair]
          have hG := hMD_U.isZeroBoundaryGFF
          have hgauss : P.map (fun h => restrictDist U (Z_s h) φ_U) =
              gaussianReal 0 (zeroGFFTestCov (points U) φ_U φ_U).toNNReal := by
            obtain ⟨μ₀, v₀, hlaw⟩ := hG.gaussian φ_U
            have hmean : μ₀ = 0 := by
              have h1 := hG.centered φ_U
              rw [← integral_map ((measurable_distOn_apply φ_U).comp ((measurable_restrictDist U).comp hZs_m)).aemeasurable
                aestronglyMeasurable_id, hlaw, integral_id_gaussianReal] at h1
              exact h1.symm
            have hvar : (v₀ : ℝ) = zeroGFFTestCov (points U) φ_U φ_U := by
              have h1 := hG.covariance_eq φ_U φ_U
              rw [zeroGFFTestCov_indicator U φ_U.continuous φ_U.hasCompactSupport φ_U.tsupport_subset
                φ_U.continuous φ_U.hasCompactSupport φ_U.tsupport_subset] at h1
              have h2 : cov[fun h => restrictDist U (Z_s h) φ_U, fun h => restrictDist U (Z_s h) φ_U; P] = (v₀ : ℝ) := by
                rw [covariance_self ((measurable_distOn_apply φ_U).comp ((measurable_restrictDist U).comp hZs_m)).aemeasurable,
                  ← variance_id_map ((measurable_distOn_apply φ_U).comp ((measurable_restrictDist U).comp hZs_m)).aemeasurable,
                  hlaw, variance_id_gaussianReal]
              exact h2.symm.trans h1
            have hnn : 0 ≤ zeroGFFTestCov (points U) φ_U φ_U := hvar ▸ v₀.2
            rwa [hmean, show v₀ = (zeroGFFTestCov (points U) φ_U φ_U).toNNReal from Subtype.ext (by rw [Real.coe_toNNReal _ hnn, hvar])] at hlaw
          have h1 := congrFun (congrArg charFun hgauss) (1 : ℝ)
          rw [charFun_apply_real, integral_map ((measurable_distOn_apply φ_U).comp ((measurable_restrictDist U).comp hZs_m)).aemeasurable
            (by fun_prop), charFun_gaussianReal] at h1
          have hnn : 0 ≤ zeroGFFTestCov (points U) φ_U φ_U :=
            zeroGFFTestCov_self_nonneg (zbAdmissible_mono s.2 hH_adm) φ_U
          simpa only [one_mul, cis, Real.coe_toNNReal _ hnn, Complex.ofReal_zero, zero_mul, zero_sub,
            one_pow, mul_one, ← Complex.ofReal_exp] using h1
        rw [hLHS_eq, hF_indep.integral_mul_eq_mul_integral
          ((hg_cont.measurable.comp (measurable_pi_iff.2 fun i => (measurable_distOn_apply (ψ i)).comp hHs_m)).indicator (hHs_m hDH_m)).aestronglyMeasurable
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp ((measurable_distOn_apply φ).comp hZs_m)).aestronglyMeasurable,
          hint_Z, ← integral_mul_const]
        -- Re-convert back to `∫ h in E_nS n s, ...`!
        rw [← integral_indicator (by
          have hm1 : MeasurableSet (E_n n) := by
            have heq : E_n n = ⋃ s' : Finset ℕ, {h | ratExhaustIdx n (A_u h) = s' ∧
                tsupport (φ : ℂ → ℝ) ⊆ points (ratFinWin s') ∧ ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratFinWin s')} := by
              ext h; simp only [E_n, mem_setOf_eq, mem_iUnion]
              exact ⟨fun ⟨h1, h2⟩ => ⟨ratExhaustIdx n (A_u h), rfl, h1, h2⟩, fun ⟨s', hs, h1, h2⟩ => ⟨hs.symm ▸ h1, fun i => hs.symm ▸ h2 i⟩⟩
            rw [heq]; refine MeasurableSet.iUnion fun s' =>
              ((measurable_ratExhaustIdx n).comp hAu_m (measurableSet_singleton s')).inter (MeasurableSet.const _)
          exact (hm1.inter (((measurable_ratExhaustIdx n).comp hAu_m) (measurableSet_singleton s.1))).inter
            ((hAL_m hBL).inter (hAR_m hBR)))]
        refine integral_congr_ae ?_
        filter_upwards [hCH_ae] with h h1
        by_cases hmem : h ∈ E_nS n s
        · have hmem' : H_s h ∈ D_H := h1.2 hmem
          have hHn_eq : H_n n h = H_s h := by
            have hle : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin := hmem.1.2.symm ▸ s.2
            simp only [H_n, H_s, Z_n, dif_pos hle]
            have hs_eq : (⟨ratExhaustIdx n (A_u h), hle⟩ : GoodS) = s := Subtype.ext hmem.1.2
            rw [hs_eq]
          simp only [indicator_of_mem hmem, indicator_of_mem hmem', hHn_eq]
        · have hmem' : H_s h ∉ D_H := fun h' => hmem (h1.1 h')
          simp only [indicator_of_notMem hmem, indicator_of_notMem hmem', zero_mul]
      · have hem : E_nS n s = ∅ := by
          ext h; simp only [mem_empty_iff_false, iff_false]; intro hh
          exact hφU (by have := hh.1.1.1; rwa [ratExhaust, hh.1.2] at this)
        rw [hem]; simp
    -- Step 3b: Sum over countable `s : GoodS` to get the exact identity on `E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)`!
    have hint_n : ∀ n : ℕ,
        ∫ h in E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R),
          g (fun i => H_n n h (ψ i)) * cis ((h - H_n n h) φ) ∂P =
        ∫ h in E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R),
          g (fun i => H_n n h (ψ i)) *
            ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) : ℝ) : ℂ) ∂P := by
      intro n
      have hdisj : Pairwise (Disjoint on E_nS n) := fun s₁ s₂ hne =>
        Set.disjoint_left.2 fun h h1 h2 => hne (Subtype.ext (h1.1.2.symm.trans h2.1.2))
      have hunion : ⋃ s : GoodS, E_nS n s = E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R) := by
        ext h; simp only [mem_iUnion, E_nS, mem_inter_iff, mem_setOf_eq]
        constructor
        · rintro ⟨s, ⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨ratExhaustIdx n (A_u h), (ratExhaust_le n (A_u h)).trans (hAu_sub h)⟩, ⟨h1, rfl⟩, h2⟩
      have hEnS_m : ∀ s : GoodS, MeasurableSet (E_nS n s) := fun s => by
        have hm1 : MeasurableSet (E_n n) := by
          have heq : E_n n = ⋃ s' : Finset ℕ, {h | ratExhaustIdx n (A_u h) = s' ∧
              tsupport (φ : ℂ → ℝ) ⊆ points (ratFinWin s') ∧ ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratFinWin s')} := by
            ext h; simp only [E_n, mem_setOf_eq, mem_iUnion]
            exact ⟨fun ⟨h1, h2⟩ => ⟨ratExhaustIdx n (A_u h), rfl, h1, h2⟩, fun ⟨s', hs, h1, h2⟩ => ⟨hs.symm ▸ h1, fun i => hs.symm ▸ h2 i⟩⟩
          rw [heq]; refine MeasurableSet.iUnion fun s' =>
            ((measurable_ratExhaustIdx n).comp hAu_m (measurableSet_singleton s')).inter (MeasurableSet.const _)
        exact (hm1.inter (((measurable_ratExhaustIdx n).comp hAu_m) (measurableSet_singleton s.1))).inter
          ((hAL_m hBL).inter (hAR_m hBR))
      have hHn_m : ∀ χ : Test hWin, Measurable (fun h => H_n n h χ) := fun χ => by
        have hZn_m : Measurable (fun h => Z_n n h χ) := by
          have heq : (fun h => Z_n n h χ) = fun h => ∑' s : GoodS,
              ({h' | ratExhaustIdx n (A_u h') = s.1}).indicator (fun h' => Z_of s (h' - regular hWin m) χ) h := by
            funext h
            have hle : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin := (ratExhaust_le n (A_u h)).trans (hAu_sub h)
            simp only [Z_n, dif_pos hle]
            rw [tsum_eq_single (⟨ratExhaustIdx n (A_u h), hle⟩ : GoodS)]
            · simp
            · intro s hne; rw [indicator_of_notMem]; intro heq; exact hne (Subtype.ext heq.symm)
          -- Simpler: measurable on each fiber of `ratExhaustIdx n ∘ A_u`!
          have h1 : ∀ s : GoodS, Measurable (({h' | ratExhaustIdx n (A_u h') = s.1}).indicator (fun h' => Z_of s (h' - regular hWin m) χ)) :=
            fun s => ((measurable_distOn_apply χ).comp ((hZ_of_m s).comp (measurable_id.sub measurable_const))).indicator
              (((measurable_ratExhaustIdx n).comp hAu_m) (measurableSet_singleton s.1))
          -- `Z_n n h χ` is a limit of finite sums of measurable functions (enumerate `GoodS` by `ℕ`)!
          obtain ⟨e, he⟩ := exists_surjective_nat GoodS
          let f_k : ℕ → HField → ℝ := fun k h =>
            if h1 : ∃ j ≤ k, ratExhaustIdx n (A_u h) = (e j).1 then
              Z_of (e (Nat.find h1)) (h - regular hWin m) χ
            else 0
          have hfk_m : ∀ k, Measurable (f_k k) := fun k => by
            induction k with
            | zero =>
              have : f_k 0 = ({h | ratExhaustIdx n (A_u h) = (e 0).1}).indicator (fun h => Z_of (e 0) (h - regular hWin m) χ) := by
                funext h; simp only [f_k, Nat.le_zero, exists_eq_left]
                by_cases hh : ratExhaustIdx n (A_u h) = (e 0).1
                · rw [dif_pos hh, indicator_of_mem hh]
                  have : Nat.find (show ∃ j, j = 0 ∧ ratExhaustIdx n (A_u h) = (e j).1 from ⟨0, rfl, hh⟩) = 0 :=
                    Nat.find_eq_zero.2 ⟨rfl, hh⟩
                  rw [this]
                · rw [dif_neg hh, indicator_of_notMem hh]
              rw [this]; exact h1 (e 0)
            | succ k ih =>
              let S_prev := {h | ∃ j ≤ k, ratExhaustIdx n (A_u h) = (e j).1}
              have hSp_m : MeasurableSet S_prev :=
                MeasurableSet.biUnion (to_countable _) fun j _ => ((measurable_ratExhaustIdx n).comp hAu_m) (measurableSet_singleton (e j).1)
              have hstep : f_k (k + 1) = fun h => if h ∈ S_prev then f_k k h else
                  ({h' | ratExhaustIdx n (A_u h') = (e (k + 1)).1}).indicator (fun h' => Z_of (e (k + 1)) (h' - regular hWin m) χ) h := by
                funext h
                by_cases hp : h ∈ S_prev
                · rw [if_pos hp]
                  obtain ⟨j₀, hj₀, hje⟩ := hp
                  have hp' : ∃ j ≤ k + 1, ratExhaustIdx n (A_u h) = (e j).1 := ⟨j₀, hj₀.trans (Nat.le_succ k), hje⟩
                  simp only [f_k, dif_pos hp', dif_pos (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _)]
                  congr 2
                  apply le_antisymm
                  · exact Nat.find_min' hp' ⟨(Nat.find_spec (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _)).1.trans (Nat.le_succ k),
                      (Nat.find_spec (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _)).2⟩
                  · have hle_k : Nat.find hp' ≤ k := (Nat.find_min' hp' ⟨hj₀.trans (Nat.le_succ k), hje⟩).trans hj₀
                    exact Nat.find_min' (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _) ⟨hle_k, (Nat.find_spec hp').2⟩
                · rw [if_neg hp]
                  by_cases hnow : ratExhaustIdx n (A_u h) = (e (k + 1)).1
                  · rw [indicator_of_mem hnow]
                    have hp' : ∃ j ≤ k + 1, ratExhaustIdx n (A_u h) = (e j).1 := ⟨k + 1, le_rfl, hnow⟩
                    simp only [f_k, dif_pos hp']
                    have hfind : Nat.find hp' = k + 1 := le_antisymm (Nat.find_min' hp' ⟨le_rfl, hnow⟩)
                      (by by_contra hlt; exact hp ⟨Nat.find hp', Nat.lt_succ_iff.1 (not_le.1 hlt), (Nat.find_spec hp').2⟩)
                    rw [hfind]
                  · rw [indicator_of_notMem hnow]
                    have hnot : ¬ ∃ j ≤ k + 1, ratExhaustIdx n (A_u h) = (e j).1 := by
                      rintro ⟨j, hj, hje⟩
                      rcases Nat.le_succ_iff.1 hj with hjk | rfl
                      · exact hp ⟨j, hjk, hje⟩
                      · exact hnow hje
                    simp only [f_k, dif_neg hnot]
              rw [hstep]; exact Measurable.ite hSp_m ih (h1 (e (k + 1)))
          have hlim : ∀ h, Tendsto (fun k => f_k k h) atTop (𝓝 (Z_n n h χ)) := fun h => by
            have hle : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin := (ratExhaust_le n (A_u h)).trans (hAu_sub h)
            obtain ⟨k₀, hk₀⟩ := he ⟨ratExhaustIdx n (A_u h), hle⟩
            refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk => ?_
            have hex : ∃ j ≤ k, ratExhaustIdx n (A_u h) = (e j).1 := ⟨k₀, hk, (congrArg Subtype.val hk₀).symm⟩
            simp only [f_k, dif_pos hex, Z_n, dif_pos hle]
            have hs_eq : e (Nat.find hex) = ⟨ratExhaustIdx n (A_u h), hle⟩ := Subtype.ext (Nat.find_spec hex).2.symm
            rw [hs_eq]
          exact measurable_of_tendsto_metrizable hfk_m (tendsto_pi_nhds.2 hlim)
        exact (measurable_distOn_apply χ).sub hZn_m
      have hint_L : IntegrableOn (fun h => g (fun i => H_n n h (ψ i)) * cis ((h - H_n n h) φ))
          (E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)) P :=
        Integrable.integrableOn (Integrable.of_bound
          ((hg_cont.measurable.comp (measurable_pi_iff.2 fun i => hHn_m (ψ i))).mul
            ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
              ((measurable_distOn_apply φ).sub (hHn_m φ)))).aestronglyMeasurable C_g
          (ae_of_all _ fun h => by
            rw [norm_mul, show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]; exact hg_bdd _))
      have hint_R : IntegrableOn (fun h => g (fun i => H_n n h (ψ i)) *
            ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) : ℝ) : ℂ))
          (E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)) P := by
        have hcov_m : Measurable (fun h => zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) :=
          (measurable_of_countable (fun S : Finset ℕ => zeroGFFTestCov (points (ratFinWin S)) φ φ)).comp
            ((measurable_ratExhaustIdx n).comp hAu_m)
        have hm_fn : AEStronglyMeasurable
            (fun h => g (fun i => H_n n h (ψ i)) *
              ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) : ℝ) : ℂ))
            (P.restrict (E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R))) :=
          ((hg_cont.measurable.comp (measurable_pi_iff.2 fun i => hHn_m (ψ i))).mul
            (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hcov_m)))).aestronglyMeasurable
        have hEm_n : MeasurableSet (E_n n ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)) := by
          have hm1 : MeasurableSet (E_n n) := by
            have heq : E_n n = ⋃ s' : Finset ℕ, {h | ratExhaustIdx n (A_u h) = s' ∧
                tsupport (φ : ℂ → ℝ) ⊆ points (ratFinWin s') ∧ ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratFinWin s')} := by
              ext h; simp only [E_n, mem_setOf_eq, mem_iUnion]
              exact ⟨fun ⟨h1, h2⟩ => ⟨ratExhaustIdx n (A_u h), rfl, h1, h2⟩, fun ⟨s', hs, h1, h2⟩ => ⟨hs.symm ▸ h1, fun i => hs.symm ▸ h2 i⟩⟩
            rw [heq]; refine MeasurableSet.iUnion fun s' =>
              ((measurable_ratExhaustIdx n).comp hAu_m (measurableSet_singleton s')).inter (MeasurableSet.const _)
          exact hm1.inter ((hAL_m hBL).inter (hAR_m hBR))
        refine Integrable.of_bound hm_fn C_g (ae_restrict_of_forall_mem hEm_n fun h hh => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hnn : 0 ≤ zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ :=
          zeroGFFTestCov_self_nonneg (zbAdmissible_mono ((ratExhaust_le n (A_u h)).trans (hAu_sub h)) hH_adm)
            ⟨φ, φ.contDiff, φ.hasCompactSupport, hh.1.1⟩
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans (hg_bdd _)
      rw [← hunion, integral_iUnion hEnS_m hdisj (hunion ▸ hint_L),
        integral_iUnion hEnS_m hdisj (hunion ▸ hint_R)]
      refine tsum_congr fun s => ?_
      rw [hint_nS n s]
      refine setIntegral_congr_ae (hEnS_m s) (ae_of_all _ fun h hh => ?_)
      rw [ratExhaust, hh.1.2]
    -- Step 3c: For every `χ` supported in `ratExhaust n (A_u h)` on `E_n n` (specifically `φ` and each `ψ i`),
    -- `∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h χ - M_u h χ)^2) ∂P → 0` as `n → ∞`!
    have hEn_m : ∀ n, MeasurableSet (E_n n) := fun n => by
      have heq : E_n n = ⋃ s' : Finset ℕ, {h | ratExhaustIdx n (A_u h) = s' ∧
          tsupport (φ : ℂ → ℝ) ⊆ points (ratFinWin s') ∧ ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratFinWin s')} := by
        ext h; simp only [E_n, mem_setOf_eq, mem_iUnion]
        exact ⟨fun ⟨h1, h2⟩ => ⟨ratExhaustIdx n (A_u h), rfl, h1, h2⟩, fun ⟨s', hs, h1, h2⟩ => ⟨hs.symm ▸ h1, fun i => hs.symm ▸ h2 i⟩⟩
      rw [heq]; refine MeasurableSet.iUnion fun s' =>
        ((measurable_ratExhaustIdx n).comp hAu_m (measurableSet_singleton s')).inter (MeasurableSet.const _)
    have hEsupp_m : MeasurableSet E_supp := hEn_cov ▸ MeasurableSet.iUnion hEn_m
    have hL2_conv : ∀ χ : Test hWin,
        (∀ W : Window, tsupport (φ : ℂ → ℝ) ⊆ points W → (∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points W) →
          tsupport (χ : ℂ → ℝ) ⊆ points W) →
        Tendsto (fun n => ∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h χ - M_u h χ) ^ 2) ∂P) atTop (𝓝 0) := by
      intro χ hχ_W
      let F_u : HField → Window × HField := fun h => (A_u h, M_u h)
      have hFu_m : Measurable F_u := hAu_m.prodMk hMu_m
      have hcomp := compProd_map_condDistrib (μ := P) hFu_m.aemeasurable aemeasurable_id
      have hcov_le_H : ∀ (W : Window) (hWH : W ≤ hWin) (hχW : tsupport (χ : ℂ → ℝ) ⊆ points W),
          zeroGFFTestCov (points W) χ χ ≤ zeroGFFTestCov (points hWin) χ χ := fun W hWH hχW => by
        have hW_adm : ZBAdmissible W := zbAdmissible_mono hWH hH_adm
        let χ_W : TestOn W := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχW⟩
        have h1 : zeroGFFTestCov (points W) χ χ = ‖zbRiesz W χ_W‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← zeroGFFTestCov_eq_inner hW_adm χ_W χ_W]; rfl
        have h2 : zeroGFFTestCov (points hWin) χ χ = ‖zbRiesz hWin χ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← zeroGFFTestCov_eq_inner hH_adm χ χ]; rfl
        rw [h1, h2]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨_, ⟨f, hf, rfl⟩, hv⟩ := Metric.mem_closure_iff.1 (zbRiesz_mem (U := W) χ_W)
          (min 1 (ε / (4 * (‖zbRiesz W χ_W‖ + 1)))) (by positivity)
        have hfH : f ∈ zeroSpace (points hWin) := ⟨hf.1, hf.2.1, hf.2.2.trans hWH⟩
        have hnorm_eq : ‖gradFeat (points W) f‖ = ‖gradFeat (points hWin) f‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
            rw [norm_gradFeat_sq, norm_gradFeat_sq, energy_eq_of_tsupport_subset hf.2.2,
              energy_eq_of_tsupport_subset hfH.2.2])
        have hinn_eq : ⟪zbRiesz W χ_W, gradFeat (points W) f⟫ = ⟪zbRiesz hWin χ, gradFeat (points hWin) f⟫ := by
          rw [inner_zbRiesz_gradFeat hW_adm χ_W hf, inner_zbRiesz_gradFeat hH_adm χ hfH]; rfl
        set a := ‖zbRiesz W χ_W‖; set b := ‖zbRiesz hWin χ‖; set d := ‖zbRiesz W χ_W - gradFeat (points W) f‖
        have hcs : ⟪zbRiesz W χ_W, gradFeat (points W) f⟫ ≤ b * ‖gradFeat (points W) f‖ := by
          rw [hinn_eq, hnorm_eq]; exact real_inner_le_norm _ _
        have hnorm_f : ‖gradFeat (points W) f‖ ≤ a + d := by
          have := norm_sub_norm_le (gradFeat (points W) f) (zbRiesz W χ_W); rw [norm_sub_rev] at this; linarith
        have hinner_ge : a ^ 2 - a * d ≤ ⟪zbRiesz W χ_W, gradFeat (points W) f⟫ := by
          have h3 : ⟪zbRiesz W χ_W, zbRiesz W χ_W - gradFeat (points W) f⟫ ≤ a * d := real_inner_le_norm _ _
          rw [inner_sub_right, real_inner_self_eq_norm_sq] at h3; linarith
        have hab : a ^ 2 - a * d ≤ b * (a + d) := hinner_ge.trans (hcs.trans (mul_le_mul_of_nonneg_left hnorm_f (norm_nonneg _)))
        have hd2 : d < ε / (4 * (a + 1)) := (Metric.mem_ball.1 hv).trans_le (min_le_right _ _) |> fun h => by rwa [dist_eq_norm] at h
        have h4 : 4 * (a + 1) * d < ε := (lt_div_iff₀ (by positivity)).1 hd2 |> fun h => by linarith
        by_cases hba : a ≤ b
        · nlinarith [norm_nonneg (zbRiesz W χ_W), norm_nonneg (zbRiesz hWin χ)]
        · have hblt : b < a := not_le.1 hba
          have ha_pos : 0 < a := lt_of_le_of_lt (norm_nonneg _) hblt
          have hsub_le : a - b ≤ 2 * d := by nlinarith
          have hsq_le : a ^ 2 - b ^ 2 ≤ 4 * a * d := by nlinarith
          linarith [show 4 * a * d ≤ 4 * (a + 1) * d by nlinarith [norm_nonneg (zbRiesz W χ_W - gradFeat (points W) f)]]
      have hker_Fu : ∀ᵐ z ∂P.map F_u, ∀ᵐ h ∂condDistrib id F_u P z, F_u h = z := by
        have hdiag : MeasurableSet {q : (Window × HField) × HField | F_u q.2 = q.1} :=
          (measurable_fst.prodMk (hFu_m.comp measurable_snd)) (MeasurableSet.diagonal _)
        have hint0 : ∫⁻ z, condDistrib id F_u P z {h | F_u h ≠ z} ∂P.map F_u = 0 := by
          have h1 := Measure.compProd_apply (μ := P.map F_u) (κ := condDistrib id F_u P) hdiag.compl
          have hpre : (fun h => (F_u h, h)) ⁻¹' {q : (Window × HField) × HField | F_u q.2 = q.1}ᶜ = ∅ := by ext h; simp
          have h0 : ((P.map F_u) ⊗ₘ condDistrib id F_u P) {q | F_u q.2 = q.1}ᶜ = 0 := by
            rw [← hcomp, Measure.map_apply (hFu_m.prodMk measurable_id) hdiag.compl, hpre, measure_empty]
          rwa [h1] at h0
        exact ((lintegral_eq_zero_iff (Measure.measurable_measure_prodMk_left hdiag.compl)).1 hint0).mono
          fun z hz => ae_iff.2 (by simpa using hz)
      have hker_harm : ∀ᵐ z ∂P.map F_u, ∀ᵐ h ∂condDistrib id F_u P z, HarmonicDist (M_u h) (points (A_u h)) :=
        (ae_condDistrib_of_ae hFu_m.aemeasurable (measurableSet_toMeasurable P _).compl
          (measure_eq_zero_iff_ae_notMem.1 (by rw [measure_toMeasurable]; exact ae_iff.1 hLM_u.2.2.2.1))).mono
          fun z hz => hz.mono fun h hh => by by_contra hn; exact hh (subset_toMeasurable P _ hn)
      have hker_sub : ∀ᵐ z ∂P.map F_u, z.1 ≤ hWin := AeFactor.ae_map_of_ae hFu_m (ae_of_all _ hAu_sub)
      let S_z : ℕ → Set (Window × HField) := fun n =>
        {z | tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust n z.1) ∧ ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratExhaust n z.1)}
      have hSz_m : ∀ n, MeasurableSet (S_z n) := fun n => by
        have heq : S_z n = ⋃ s' : Finset ℕ, {z : Window × HField | ratExhaustIdx n z.1 = s' ∧
            tsupport (φ : ℂ → ℝ) ⊆ points (ratFinWin s') ∧ ∀ i, tsupport (ψ i : ℂ → ℝ) ⊆ points (ratFinWin s')} := by
          ext z; simp only [S_z, mem_setOf_eq, mem_iUnion]
          exact ⟨fun ⟨h1, h2⟩ => ⟨ratExhaustIdx n z.1, rfl, h1, h2⟩, fun ⟨s', hs, h1, h2⟩ => ⟨hs.symm ▸ h1, fun i => hs.symm ▸ h2 i⟩⟩
        rw [heq]; exact MeasurableSet.iUnion fun s' =>
          (((measurable_ratExhaustIdx n).comp measurable_fst) (measurableSet_singleton s')).inter (MeasurableSet.const _)
      let g_n : ℕ → Window × HField → ℝ≥0∞ := fun n z =>
        (S_z n).indicator (fun z' => ∫⁻ h, ENNReal.ofReal ((H_n n h χ - z'.2 χ) ^ 2) ∂condDistrib id F_u P z') z
      have hgn_eq : ∀ n, ∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h χ - M_u h χ) ^ 2) ∂P = ∫⁻ z, g_n n z ∂P.map F_u ∧
          Measurable (g_n n) := fun n => by
        have hHn_m' : Measurable (fun h => H_n n h χ) := by
          have hZn_m : Measurable (fun h => Z_n n h χ) := by
            obtain ⟨e, he⟩ := exists_surjective_nat GoodS
            let f_k : ℕ → HField → ℝ := fun k h =>
              if h1 : ∃ j ≤ k, ratExhaustIdx n (A_u h) = (e j).1 then
                Z_of (e (Nat.find h1)) (h - regular hWin m) χ
              else 0
            have hfk_m : ∀ k, Measurable (f_k k) := fun k => by
              have h1 : ∀ s : GoodS, Measurable (({h' | ratExhaustIdx n (A_u h') = s.1}).indicator (fun h' => Z_of s (h' - regular hWin m) χ)) :=
                fun s => ((measurable_distOn_apply χ).comp ((hZ_of_m s).comp (measurable_id.sub measurable_const))).indicator
                  (((measurable_ratExhaustIdx n).comp hAu_m) (measurableSet_singleton s.1))
              induction k with
              | zero =>
                have : f_k 0 = ({h | ratExhaustIdx n (A_u h) = (e 0).1}).indicator (fun h => Z_of (e 0) (h - regular hWin m) χ) := by
                  funext h; simp only [f_k, Nat.le_zero, exists_eq_left]
                  by_cases hh : ratExhaustIdx n (A_u h) = (e 0).1
                  · rw [dif_pos hh, indicator_of_mem hh, show Nat.find (show ∃ j, j = 0 ∧ ratExhaustIdx n (A_u h) = (e j).1 from ⟨0, rfl, hh⟩) = 0 from Nat.find_eq_zero.2 ⟨rfl, hh⟩]
                  · rw [dif_neg hh, indicator_of_notMem hh]
                rw [this]; exact h1 (e 0)
              | succ k ih =>
                let S_prev := {h | ∃ j ≤ k, ratExhaustIdx n (A_u h) = (e j).1}
                have hSp_m : MeasurableSet S_prev :=
                  MeasurableSet.biUnion (to_countable _) fun j _ => ((measurable_ratExhaustIdx n).comp hAu_m) (measurableSet_singleton (e j).1)
                have hstep : f_k (k + 1) = fun h => if h ∈ S_prev then f_k k h else
                    ({h' | ratExhaustIdx n (A_u h') = (e (k + 1)).1}).indicator (fun h' => Z_of (e (k + 1)) (h' - regular hWin m) χ) h := by
                  funext h; by_cases hp : h ∈ S_prev
                  · rw [if_pos hp]; obtain ⟨j₀, hj₀, hje⟩ := hp
                    have hp' : ∃ j ≤ k + 1, ratExhaustIdx n (A_u h) = (e j).1 := ⟨j₀, hj₀.trans (Nat.le_succ k), hje⟩
                    simp only [f_k, dif_pos hp', dif_pos (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _)]
                    congr 2; apply le_antisymm
                    · exact Nat.find_min' hp' ⟨(Nat.find_spec (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _)).1.trans (Nat.le_succ k), (Nat.find_spec (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _)).2⟩
                    · exact Nat.find_min' (⟨j₀, hj₀, hje⟩ : ∃ j ≤ k, _) ⟨(Nat.find_min' hp' ⟨hj₀.trans (Nat.le_succ k), hje⟩).trans hj₀, (Nat.find_spec hp').2⟩
                  · rw [if_neg hp]; by_cases hnow : ratExhaustIdx n (A_u h) = (e (k + 1)).1
                    · rw [indicator_of_mem hnow]
                      have hp' : ∃ j ≤ k + 1, ratExhaustIdx n (A_u h) = (e j).1 := ⟨k + 1, le_rfl, hnow⟩
                      simp only [f_k, dif_pos hp']
                      rw [show Nat.find hp' = k + 1 from le_antisymm (Nat.find_min' hp' ⟨le_rfl, hnow⟩)
                        (by by_contra hlt; exact hp ⟨Nat.find hp', Nat.lt_succ_iff.1 (not_le.1 hlt), (Nat.find_spec hp').2⟩)]
                    · rw [indicator_of_notMem hnow]
                      have hnot : ¬ ∃ j ≤ k + 1, ratExhaustIdx n (A_u h) = (e j).1 := by
                        rintro ⟨j, hj, hje⟩; rcases Nat.le_succ_iff.1 hj with hjk | rfl
                        · exact hp ⟨j, hjk, hje⟩
                        · exact hnow hje
                      simp only [f_k, dif_neg hnot]
                rw [hstep]; exact Measurable.ite hSp_m ih (h1 (e (k + 1)))
            have hlim : ∀ h, Tendsto (fun k => f_k k h) atTop (𝓝 (Z_n n h χ)) := fun h => by
              have hle : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin := (ratExhaust_le n (A_u h)).trans (hAu_sub h)
              obtain ⟨k₀, hk₀⟩ := he ⟨ratExhaustIdx n (A_u h), hle⟩
              refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk => ?_
              have hex : ∃ j ≤ k, ratExhaustIdx n (A_u h) = (e j).1 := ⟨k₀, hk, (congrArg Subtype.val hk₀).symm⟩
              simp only [f_k, dif_pos hex, Z_n, dif_pos hle]
              rw [show e (Nat.find hex) = ⟨ratExhaustIdx n (A_u h), hle⟩ from Subtype.ext (Nat.find_spec hex).2.symm]
            exact measurable_of_tendsto_metrizable hfk_m (tendsto_pi_nhds.2 hlim)
          exact (measurable_distOn_apply χ).sub hZn_m
        let f_prod : (Window × HField) × HField → ℝ≥0∞ :=
          (S_z n ×ˢ univ).indicator fun p => ENNReal.ofReal ((H_n n p.2 χ - p.1.2 χ) ^ 2)
        have hfp_m : Measurable f_prod :=
          (ENNReal.measurable_ofReal.comp (((hHn_m'.comp measurable_snd).sub ((measurable_distOn_apply χ).comp (measurable_snd.comp measurable_fst))).pow_const 2)).indicator
            ((hSz_m n).prod MeasurableSet.univ)
        have h1 := Measure.lintegral_compProd hfp_m
        rw [← hcomp, lintegral_map hfp_m (hFu_m.prodMk measurable_id)] at h1
        have hL1 : ∫⁻ h, f_prod (F_u h, h) ∂P = ∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h χ - M_u h χ) ^ 2) ∂P := by
          rw [← lintegral_indicator (hEn_m n)]
          refine lintegral_congr fun h => ?_
          by_cases hh : h ∈ E_n n <;> simp [f_prod, S_z, E_n, hh, F_u]
        have hR1 : (fun z => ∫⁻ h, f_prod (z, h) ∂condDistrib id F_u P z) = g_n n := funext fun z => by
          by_cases hz : z ∈ S_z n <;> simp [f_prod, g_n, hz]
        exact ⟨by rw [← hL1, h1, hR1], hR1 ▸ Measurable.lintegral_kernel_prod_right hfp_m⟩
      have hgn_val : ∀ n, ∀ᵐ z ∂P.map F_u, g_n n z =
          (S_z n).indicator (fun z' => ENNReal.ofReal (zeroGFFTestCov (points z'.1) χ χ - zeroGFFTestCov (points (ratExhaust n z'.1)) χ χ)) z := by
        intro n
        filter_upwards [hdisint_u, hker_Fu, hker_harm, hker_sub] with z ⟨hMz_harm, hν_gff⟩ hFz hharmz hzH
        by_cases hz : z ∈ S_z n
        · simp only [g_n, indicator_of_mem hz]
          have hχU : tsupport (χ : ℂ → ℝ) ⊆ points (ratExhaust n z.1) := hχ_W (ratExhaust n z.1) hz.1 hz.2
          let ν := condDistrib id F_u P z
          let U := ratExhaust n z.1
          let s : GoodS := ⟨ratExhaustIdx n z.1, (ratExhaust_le n z.1).trans hzH⟩
          have hU_le_W : U ≤ z.1 := ratExhaust_le n z.1
          have hW_adm : ZBAdmissible z.1 := zbAdmissible_mono hzH hH_adm
          have hm_loc_W : LocallyIntegrableOn (hvalue z.2) (points z.1) :=
            (N25_2.continuousOn_of_harmonic hMz_harm).locallyIntegrableOn z.1.isOpen.measurableSet
          have hZ_W_gff : IsZeroBoundaryGFF z.1 (fun h => restrictField z.1 h - regular z.1 (hvalue z.2)) ν := by
            have h1 := N25_2.isZeroBoundaryGFF_gffLaw hW_adm hm_loc_W
            rw [← hν_gff] at h1
            exact h1.comp_measurable (N25_2.measurable_restrictField hzH)
          have hMD_W := hGcm_spec s hU_le_W hzH hZ_W_gff
          let χ_W : TestOn z.1 := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχU.trans hU_le_W⟩
          let χ_U : TestOn U := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχU⟩
          let X_W : HField → ℝ := fun h => (restrictField z.1 h - regular z.1 (hvalue z.2)) χ_W
          let Z_W : HField → ℝ := fun h =>
            (restrictDist z.1 (G_cm s (pairJ U ((restrictDist U (restrictField z.1 h - regular z.1 (hvalue z.2))).comp (lapV U))))) χ_W
          have hae_eq : ∀ᵐ h ∂ν, H_n n h χ - z.2 χ = X_W h - Z_W h := by
            filter_upwards [hFz, hharmz] with h hFzh hhm
            have hAu_eq : A_u h = z.1 := congrArg Prod.fst hFzh
            have hMu_eq : M_u h = z.2 := congrArg Prod.snd hFzh
            have hM_reg : regular z.1 (hvalue z.2) χ_W = z.2 χ := by
              rw [hAu_eq, hMu_eq] at hhm
              obtain ⟨g_M, hg_M, hM_eq⟩ := hhm
              have hval_eq : EqOn (hvalue z.2) g_M (points z.1) := fun w hw =>
                N26_2.hvalue_eq z.1.isOpen hzH ⟨g_M, hg_M, hM_eq⟩ hw
              rw [N25_2.regular_apply hm_loc_W, hM_eq χ (hχU.trans hU_le_W)]
              refine integral_congr_ae (ae_of_all _ fun w => ?_)
              by_cases hw : w ∈ points z.1
              · rw [hval_eq hw]; rfl
              · have h0 : χ w = 0 := image_eq_zero_of_notMem_tsupport fun hm' => hw ((hχU.trans hU_le_W) hm')
                simp [χ_W, h0]
            have hres_χ : restrictField z.1 h χ_W = h χ := by
              rw [N25_2.restrictField_eq hzH, restrictDist_apply]; congr 1; ext w; exact coe_testIncl hzH χ_W w
            have hZn_eq_ZW : Z_n n h χ = Z_W h := by
              have hle : ratFinWin (ratExhaustIdx n (A_u h)) ≤ hWin := by rw [hAu_eq]; exact s.2
              simp only [Z_n, dif_pos hle]
              have hs_eq : (⟨ratExhaustIdx n (A_u h), hle⟩ : GoodS) = s := Subtype.ext (by rw [hAu_eq])
              rw [hs_eq]
              have hdiff_harm : HarmonicDist (restrictDist U (h - regular hWin m) -
                  restrictDist U (restrictField z.1 h - regular z.1 (hvalue z.2))) (points U) := by
                refine ⟨fun w => hvalue z.2 w - m w, fun w hw => (hMz_harm w (hU_le_W hw)).sub (hm w (s.2 hw)), fun η hη => ?_⟩
                rw [ContinuousLinearMap.sub_apply, restrictDist_apply, restrictDist_apply,
                  ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
                  N25_2.restrictField_eq hzH, restrictDist_apply, testIncl_testIncl hU_le_W,
                  N25_2.regular_apply hm_loc, N25_2.regular_apply hm_loc_W]
                have hint1 := N25_2.integrable_mul_test (N25_2.continuousOn_of_harmonic (hMz_harm.mono hU_le_W)) η
                have hint2 := N25_2.integrable_mul_test ((N25_2.continuousOn_of_harmonic hm).mono s.2) η
                have h2 : ∫ w, (hvalue z.2 w - m w) * η w =
                    (∫ w, hvalue z.2 w * (testIncl U z.1 η) w) - ∫ w, m w * (testIncl U hWin η) w := by
                  rw [integral_sub hint1 hint2]
                  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun w => ?_)
                  · rw [coe_testIncl hU_le_W]
                  · rw [coe_testIncl s.2]
                rw [h2]; ring
              have h0 := comp_lapV_eq_zero_of_harmonicDist hdiff_harm
              have hlap_eq : (restrictDist U (h - regular hWin m)).comp (lapV U) =
                  (restrictDist U (restrictField z.1 h - regular z.1 (hvalue z.2))).comp (lapV U) := by
                ext η
                have := congrArg (fun L : Fld U => L η) h0
                simpa [ContinuousLinearMap.sub_apply] using sub_eq_zero.1 this
              rw [hlap_eq]
              simp only [Z_W, restrictDist_apply]
              congr 1; ext w; exact (coe_testIncl hzH χ_W w).symm
            change (h χ - Z_n n h χ) - z.2 χ = (restrictField z.1 h χ_W - regular z.1 (hvalue z.2) χ_W) - Z_W h
            rw [hres_χ, hM_reg, hZn_eq_ZW]
          have hind_XZ : IndepFun Z_W (fun h => X_W h - Z_W h) ν :=
            hMD_W.indepFun.comp (measurable_distOn_apply χ_W) (measurable_distOn_apply χ_W)
          have hZW_eq : ∀ h, restrictDist U (restrictDist z.1 (G_cm s (pairJ U ((restrictDist U (restrictField z.1 h - regular z.1 (hvalue z.2))).comp (lapV U))))) χ_U = Z_W h := fun h => by
            simp only [Z_W, restrictDist_apply]; congr 1; ext w; rw [coe_testIncl hU_le_W]
          have hEX2 : ∫ h, (X_W h) ^ 2 ∂ν = zeroGFFTestCov (points z.1) χ χ := by
            have h1 := hZ_W_gff.covariance_eq χ_W χ_W
            rw [zeroGFFTestCov_indicator z.1 χ_W.continuous χ_W.hasCompactSupport χ_W.tsupport_subset
              χ_W.continuous χ_W.hasCompactSupport χ_W.tsupport_subset] at h1
            have h2 := hZ_W_gff.centered χ_W
            rw [covariance_self ((measurable_distOn_apply χ_W).comp hZ_W_gff.measurable).aemeasurable,
              variance_eq_integral ((measurable_distOn_apply χ_W).comp hZ_W_gff.measurable).aemeasurable] at h1
            simpa only [h2, sub_zero] using h1
          have hEZ2 : ∫ h, (Z_W h) ^ 2 ∂ν = zeroGFFTestCov (points U) χ χ := by
            have h1 := hMD_W.isZeroBoundaryGFF.covariance_eq χ_U χ_U
            rw [zeroGFFTestCov_indicator U χ_U.continuous χ_U.hasCompactSupport χ_U.tsupport_subset
              χ_U.continuous χ_U.hasCompactSupport χ_U.tsupport_subset] at h1
            have h2 := hMD_W.isZeroBoundaryGFF.centered χ_U
            simp_rw [hZW_eq] at h1 h2
            have hZW_m : Measurable Z_W := by
              rw [show Z_W = fun h => restrictDist U (restrictDist z.1 (G_cm s (pairJ U ((restrictDist U (restrictField z.1 h - regular z.1 (hvalue z.2))).comp (lapV U))))) χ_U from funext fun h => (hZW_eq h).symm]
              exact (measurable_distOn_apply χ_U).comp hMD_W.isZeroBoundaryGFF.measurable
            rw [covariance_self hZW_m.aemeasurable, variance_eq_integral hZW_m.aemeasurable] at h1
            simpa only [h2, sub_zero] using h1
          have hmemX : MemLp X_W 2 ν := (hZ_W_gff.gaussian χ_W).memLp 2
          have hmemZ : MemLp Z_W 2 ν := (hMD_W.isZeroBoundaryGFF.gaussian χ_U).memLp 2 |>.ae_eq (ae_of_all _ hZW_eq)
          have hmemSub : MemLp (fun h => X_W h - Z_W h) 2 ν := hmemX.sub hmemZ
          have hcross : ∫ h, Z_W h * (X_W h - Z_W h) ∂ν = 0 := by
            rw [hind_XZ.integral_mul_eq_mul_integral hmemZ.aestronglyMeasurable hmemSub.aestronglyMeasurable]
            have hEZ0 : ∫ h, Z_W h ∂ν = 0 := by simpa only [hZW_eq] using hMD_W.isZeroBoundaryGFF.centered χ_U
            rw [hEZ0, zero_mul]
          have hpyth : ∫ h, (X_W h - Z_W h) ^ 2 ∂ν = zeroGFFTestCov (points z.1) χ χ - zeroGFFTestCov (points U) χ χ := by
            have hsq : ∀ h, (X_W h) ^ 2 = (Z_W h) ^ 2 + 2 * (Z_W h * (X_W h - Z_W h)) + (X_W h - Z_W h) ^ 2 := fun h => by ring
            have hsum : ∫ h, (X_W h) ^ 2 ∂ν = (∫ h, (Z_W h) ^ 2 ∂ν) + ∫ h, (X_W h - Z_W h) ^ 2 ∂ν := by
              conv_lhs => arg 2; ext h; rw [hsq h]
              rw [integral_add ((hmemZ.integrable_sq).add ((hmemZ.integrable_mul hmemSub).const_mul 2)) hmemSub.integrable_sq,
                integral_add hmemZ.integrable_sq ((hmemZ.integrable_mul hmemSub).const_mul 2),
                integral_const_mul, hcross, mul_zero, add_zero]
            linarith
          rw [lintegral_congr_ae (hae_eq.mono fun h hh => by rw [hh]),
            ← ofReal_integral_eq_lintegral_ofReal hmemSub.integrable_sq (ae_of_all _ fun h => sq_nonneg _), hpyth]
        · simp only [g_n, indicator_of_notMem hz]
      have hgn_le : ∀ n, ∀ᵐ z ∂P.map F_u, g_n n z ≤ ENNReal.ofReal (zeroGFFTestCov (points hWin) χ χ) := fun n => by
        filter_upwards [hgn_val n, hker_sub] with z hgv hzH
        rw [hgv]
        by_cases hz : z ∈ S_z n
        · simp only [indicator_of_mem hz]
          apply ENNReal.ofReal_le_ofReal
          have hχU : tsupport (χ : ℂ → ℝ) ⊆ points (ratExhaust n z.1) := hχ_W (ratExhaust n z.1) hz.1 hz.2
          have hnn : 0 ≤ zeroGFFTestCov (points (ratExhaust n z.1)) χ χ :=
            zeroGFFTestCov_self_nonneg (zbAdmissible_mono ((ratExhaust_le n z.1).trans hzH) hH_adm)
              ⟨χ, χ.contDiff, χ.hasCompactSupport, hχU⟩
          linarith [hcov_le_H z.1 hzH (hχU.trans (ratExhaust_le n z.1))]
        · simp [hz]
      have hgn_lim : ∀ᵐ z ∂P.map F_u, Tendsto (fun n => g_n n z) atTop (𝓝 0) := by
        filter_upwards [ae_all_iff.2 hgn_val, hker_sub] with z hgv hzH
        by_cases hex : ∃ N, z ∈ S_z N
        · obtain ⟨N, hN⟩ := hex
          have hχN : tsupport (χ : ℂ → ℝ) ⊆ points (ratExhaust N z.1) := hχ_W (ratExhaust N z.1) hN.1 hN.2
          have hlim := tendsto_zeroGFFTestCov_exhaustion hzH
            (fun a b hab => ratExhaust_mono z.1 (Nat.add_le_add_right hab N))
            (fun k => ratExhaust_le (k + N) z.1) (by
              ext w; simp only [mem_iUnion]; constructor
              · rintro ⟨k, hk⟩; exact ratExhaust_le (k + N) z.1 hk
              · intro hw; rw [← iUnion_ratExhaust z.1] at hw; obtain ⟨m', hm'⟩ := mem_iUnion.1 hw
                exact ⟨m', ratExhaust_mono z.1 (Nat.le_add_right m' N) hm'⟩) (by simpa using hχN)
          have hlim0 : Tendsto (fun n => ENNReal.ofReal (zeroGFFTestCov (points z.1) χ χ - zeroGFFTestCov (points (ratExhaust n z.1)) χ χ))
              atTop (𝓝 0) := by
            rw [← ENNReal.ofReal_zero]
            refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
            have h1 := (tendsto_const_nhds (x := zeroGFFTestCov (points z.1) χ χ)).sub hlim
            rw [sub_self] at h1
            exact (tendsto_add_atTop_iff_nat N).1 h1
          refine hlim0.congr' (Filter.eventually_atTop.2 ⟨N, fun n hNn => ?_⟩)
          have hmem : z ∈ S_z n := ⟨hN.1.trans (ratExhaust_mono z.1 hNn), fun i => (hN.2 i).trans (ratExhaust_mono z.1 hNn)⟩
          rw [hgv n, indicator_of_mem hmem]
        · push_neg at hex
          exact tendsto_const_nhds.congr fun n => by rw [hgv n, indicator_of_notMem (hex n)]
      simp_rw [(hgn_eq _).1]
      rw [← lintegral_zero (μ := P.map F_u)]
      exact tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (zeroGFFTestCov (points hWin) χ χ))
        (fun n => (hgn_eq n).2) hgn_le (by simp) hgn_lim
    -- Step 3d: Extract a fast subsequence `n_k` along which `H_n (n_k) h φ → M_u h φ` and `H_n (n_k) h (ψ i) → M_u h (ψ i)`
    -- a.e. on `E_supp`, then pass to the limit in `hint_n (n_k)` by Dominated Convergence!
    have hsum_L2 : Tendsto (fun n =>
        (∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h φ - M_u h φ) ^ 2) ∂P) +
        ∑ i : Fin m_fin, ∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h (ψ i) - M_u h (ψ i)) ^ 2) ∂P) atTop (𝓝 0) := by
      have h0 := hL2_conv φ (fun _ h1 _ => h1)
      have h1 : Tendsto (fun n => ∑ i : Fin m_fin, ∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h (ψ i) - M_u h (ψ i)) ^ 2) ∂P)
          atTop (𝓝 (∑ _i : Fin m_fin, (0 : ℝ≥0∞))) :=
        tendsto_finset_sum _ fun i _ => hL2_conv (ψ i) (fun _ _ h2 => h2 i)
      simpa using h0.add h1
    -- Choose `n_k` strictly increasing with total L² error `< 2^{-k}`!
    have hex_nk : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        (∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h φ - M_u h φ) ^ 2) ∂P) +
        ∑ i : Fin m_fin, ∫⁻ h in E_n n, ENNReal.ofReal ((H_n n h (ψ i) - M_u h (ψ i)) ^ 2) ∂P <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_pos.2 (by positivity)
      exact Filter.eventually_atTop.1 (hsum_L2 (Iio_mem_nhds hpos))
    choose N_k hNk using hex_nk
    let seq : ℕ → ℕ := Nat.rec (N_k 0) fun k prev => max (prev + 1) (N_k (k + 1))
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k =>
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hseq_ge : ∀ k, N_k k ≤ seq k := fun k => by cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
    have hseq_ae : ∀ χ : Test hWin,
        (∀ k, ∫⁻ h in E_n (seq k), ENNReal.ofReal ((H_n (seq k) h χ - M_u h χ) ^ 2) ∂P <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) →
        ∀ᵐ h ∂P, h ∈ E_supp → Tendsto (fun k => H_n (seq k) h χ) atTop (𝓝 (M_u h χ)) := by
      intro χ hlt
      have hsum_fin : ∫⁻ h, ∑' k : ℕ, (E_n (seq k)).indicator (fun h' => ENNReal.ofReal ((H_n (seq k) h' χ - M_u h' χ) ^ 2)) h ∂P < ⊤ := by
        have hm_term : ∀ k, Measurable ((E_n (seq k)).indicator fun h' => ENNReal.ofReal ((H_n (seq k) h' χ - M_u h' χ) ^ 2)) := by
          intro k
          -- Re-use measurability of `H_n` via `f_k` limit!
          have hHn_m' : Measurable (fun h => H_n (seq k) h χ) := by
            have hZn_m : Measurable (fun h => Z_n (seq k) h χ) := by
              obtain ⟨e, he⟩ := exists_surjective_nat GoodS
              let f_j : ℕ → HField → ℝ := fun j h =>
                if h1 : ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1 then
                  Z_of (e (Nat.find h1)) (h - regular hWin m) χ
                else 0
              have hfj_m : ∀ j, Measurable (f_j j) := fun j => by
                have h1 : ∀ s : GoodS, Measurable (({h' | ratExhaustIdx (seq k) (A_u h') = s.1}).indicator (fun h' => Z_of s (h' - regular hWin m) χ)) :=
                  fun s => ((measurable_distOn_apply χ).comp ((hZ_of_m s).comp (measurable_id.sub measurable_const))).indicator
                    (((measurable_ratExhaustIdx (seq k)).comp hAu_m) (measurableSet_singleton s.1))
                induction j with
                | zero =>
                  have : f_j 0 = ({h | ratExhaustIdx (seq k) (A_u h) = (e 0).1}).indicator (fun h => Z_of (e 0) (h - regular hWin m) χ) := by
                    funext h; simp only [f_j, Nat.le_zero, exists_eq_left]
                    by_cases hh : ratExhaustIdx (seq k) (A_u h) = (e 0).1
                    · rw [dif_pos hh, indicator_of_mem hh, show Nat.find (show ∃ l, l = 0 ∧ ratExhaustIdx (seq k) (A_u h) = (e l).1 from ⟨0, rfl, hh⟩) = 0 from Nat.find_eq_zero.2 ⟨rfl, hh⟩]
                    · rw [dif_neg hh, indicator_of_notMem hh]
                  rw [this]; exact h1 (e 0)
                | succ j ih =>
                  let S_prev := {h | ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1}
                  have hSp_m : MeasurableSet S_prev :=
                    MeasurableSet.biUnion (to_countable _) fun l _ => ((measurable_ratExhaustIdx (seq k)).comp hAu_m) (measurableSet_singleton (e l).1)
                  have hstep : f_j (j + 1) = fun h => if h ∈ S_prev then f_j j h else
                      ({h' | ratExhaustIdx (seq k) (A_u h') = (e (j + 1)).1}).indicator (fun h' => Z_of (e (j + 1)) (h' - regular hWin m) χ) h := by
                    funext h; by_cases hp : h ∈ S_prev
                    · rw [if_pos hp]; obtain ⟨l₀, hl₀, hle⟩ := hp
                      have hp' : ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨l₀, hl₀.trans (Nat.le_succ j), hle⟩
                      simp only [f_j, dif_pos hp', dif_pos (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)]
                      congr 2; apply le_antisymm
                      · exact Nat.find_min' hp' ⟨(Nat.find_spec (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)).1.trans (Nat.le_succ j), (Nat.find_spec (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)).2⟩
                      · exact Nat.find_min' (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _) ⟨(Nat.find_min' hp' ⟨hl₀.trans (Nat.le_succ j), hle⟩).trans hl₀, (Nat.find_spec hp').2⟩
                    · rw [if_neg hp]; by_cases hnow : ratExhaustIdx (seq k) (A_u h) = (e (j + 1)).1
                      · rw [indicator_of_mem hnow]
                        have hp' : ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨j + 1, le_rfl, hnow⟩
                        simp only [f_j, dif_pos hp']
                        rw [show Nat.find hp' = j + 1 from le_antisymm (Nat.find_min' hp' ⟨le_rfl, hnow⟩)
                          (by by_contra hlt; exact hp ⟨Nat.find hp', Nat.lt_succ_iff.1 (not_le.1 hlt), (Nat.find_spec hp').2⟩)]
                      · rw [indicator_of_notMem hnow]
                        have hnot : ¬ ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := by
                          rintro ⟨l, hl, hle⟩; rcases Nat.le_succ_iff.1 hl with hlj | rfl
                          · exact hp ⟨l, hlj, hle⟩
                          · exact hnow hle
                        simp only [f_j, dif_neg hnot]
                  rw [hstep]; exact Measurable.ite hSp_m ih (h1 (e (j + 1)))
              have hlim : ∀ h, Tendsto (fun j => f_j j h) atTop (𝓝 (Z_n (seq k) h χ)) := fun h => by
                have hle : ratFinWin (ratExhaustIdx (seq k) (A_u h)) ≤ hWin := (ratExhaust_le (seq k) (A_u h)).trans (hAu_sub h)
                obtain ⟨j₀, hj₀⟩ := he ⟨ratExhaustIdx (seq k) (A_u h), hle⟩
                refine tendsto_atTop_of_eventually_const (i₀ := j₀) fun j hj => ?_
                have hex : ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨j₀, hj, (congrArg Subtype.val hj₀).symm⟩
                simp only [f_j, dif_pos hex, Z_n, dif_pos hle]
                rw [show e (Nat.find hex) = ⟨ratExhaustIdx (seq k) (A_u h), hle⟩ from Subtype.ext (Nat.find_spec hex).2.symm]
              exact measurable_of_tendsto_metrizable hfj_m (tendsto_pi_nhds.2 hlim)
            exact (measurable_distOn_apply χ).sub hZn_m
          exact (ENNReal.measurable_ofReal.comp ((hHn_m'.sub ((measurable_distOn_apply χ).comp hMu_m)).pow_const 2)).indicator (hEn_m (seq k))
        rw [lintegral_tsum fun k => (hm_term k).aemeasurable]
        have hle_geo : (∑' k : ℕ, ∫⁻ h, (E_n (seq k)).indicator (fun h' => ENNReal.ofReal ((H_n (seq k) h' χ - M_u h' χ) ^ 2)) h ∂P) ≤
            ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
          ENNReal.tsum_le_tsum fun k => by rw [lintegral_indicator (hEn_m (seq k))]; exact (hlt k).le
        have hgeo_fin : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
          exact ENNReal.ofReal_lt_top
        exact lt_of_le_of_lt hle_geo hgeo_fin
      filter_upwards [ae_lt_top' (by fun_prop) hsum_fin.ne] with h hfin hmem
      have hterm0 : Tendsto (fun k => (E_n (seq k)).indicator (fun h' => ENNReal.ofReal ((H_n (seq k) h' χ - M_u h' χ) ^ 2)) h) atTop (𝓝 0) :=
        ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne
      rw [← hEn_cov] at hmem
      obtain ⟨N, hN⟩ := mem_iUnion.1 hmem
      have hsq0 : Tendsto (fun k => (H_n (seq k) h χ - M_u h χ) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => ENNReal.ofReal ((H_n (seq k) h χ - M_u h χ) ^ 2)) atTop (𝓝 (ENNReal.ofReal 0)) := by
          rw [ENNReal.ofReal_zero]
          refine hterm0.congr' (Filter.eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
          have hmemk : h ∈ E_n (seq k) :=
            ⟨hN.1.trans (ratExhaust_mono (A_u h) (hk.trans (hseq_mono.id_le k))),
             fun i => (hN.2 i).trans (ratExhaust_mono (A_u h) (hk.trans (hseq_mono.id_le k)))⟩
          exact indicator_of_mem hmemk _
        exact (ENNReal.tendsto_ofReal_iff_tendsto_toReal (fun _ => sq_nonneg _) le_rfl).1 h1
      have habs0 : Tendsto (fun k => |H_n (seq k) h χ - M_u h χ|) atTop (𝓝 0) := by
        simpa [Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 habs0 ε hε] with k hk
      simpa [Real.dist_eq] using hk
    have hae_φ : ∀ᵐ h ∂P, h ∈ E_supp → Tendsto (fun k => H_n (seq k) h φ) atTop (𝓝 (M_u h φ)) :=
      hseq_ae φ fun k => lt_of_le_of_lt le_self_add (hNk k (seq k) (hseq_ge k))
    have hae_ψ : ∀ᵐ h ∂P, h ∈ E_supp → ∀ i : Fin m_fin, Tendsto (fun k => H_n (seq k) h (ψ i)) atTop (𝓝 (M_u h (ψ i))) := by
      have hall : ∀ i : Fin m_fin, ∀ᵐ h ∂P, h ∈ E_supp → Tendsto (fun k => H_n (seq k) h (ψ i)) atTop (𝓝 (M_u h (ψ i))) := fun i =>
        hseq_ae (ψ i) fun k => lt_of_le_of_lt
          ((Finset.single_le_sum (f := fun j => ∫⁻ h in E_n (seq k), ENNReal.ofReal ((H_n (seq k) h (ψ j) - M_u h (ψ j)) ^ 2) ∂P)
            (fun _ _ => zero_le _) (Finset.mem_univ i)).trans le_add_self) (hNk k (seq k) (hseq_ge k))
      filter_upwards [ae_all_iff.2 hall] with h hh hmem i; exact hh i hmem
    -- Dominated Convergence on LHS and RHS of `hint_n (seq k)` as `k → ∞`!
    let A_tot := E_supp ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)
    have hAtot_m : MeasurableSet A_tot := hEsupp_m.inter ((hAL_m hBL).inter (hAR_m hBR))
    let LHS_k (k : ℕ) (h : HField) : ℂ :=
      (E_n (seq k) ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)).indicator (fun h' => g (fun i => H_n (seq k) h' (ψ i)) * cis ((h' - H_n (seq k) h') φ)) h
    let RHS_k (k : ℕ) (h : HField) : ℂ :=
      (E_n (seq k) ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)).indicator
        (fun h' => g (fun i => H_n (seq k) h' (ψ i)) *
          ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust (seq k) (A_u h'))) φ φ) : ℝ) : ℂ)) h
    have hL_tend : Tendsto (fun k => ∫ h, LHS_k k h ∂P) atTop
        (𝓝 (∫ h in A_tot, g (fun i => M_u h (ψ i)) * cis ((h - M_u h) φ) ∂P)) := by
      rw [← integral_indicator hAtot_m]
      refine tendsto_integral_of_dominated_convergence (fun _ => C_g) (fun k => ?_) (integrable_const C_g) (fun k => ae_of_all _ fun h => ?_) ?_
      · refine AEStronglyMeasurable.indicator ?_ ((hEn_m (seq k)).inter ((hAL_m hBL).inter (hAR_m hBR)))
        -- measurable via `H_n`
        have hHn_m' : ∀ χ : Test hWin, Measurable (fun h => H_n (seq k) h χ) := fun χ => by
          have hZn_m : Measurable (fun h => Z_n (seq k) h χ) := by
            obtain ⟨e, he⟩ := exists_surjective_nat GoodS
            let f_j : ℕ → HField → ℝ := fun j h =>
              if h1 : ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1 then Z_of (e (Nat.find h1)) (h - regular hWin m) χ else 0
            have hfj_m : ∀ j, Measurable (f_j j) := fun j => by
              have h1 : ∀ s : GoodS, Measurable (({h' | ratExhaustIdx (seq k) (A_u h') = s.1}).indicator (fun h' => Z_of s (h' - regular hWin m) χ)) :=
                fun s => ((measurable_distOn_apply χ).comp ((hZ_of_m s).comp (measurable_id.sub measurable_const))).indicator
                  (((measurable_ratExhaustIdx (seq k)).comp hAu_m) (measurableSet_singleton s.1))
              induction j with
              | zero =>
                have : f_j 0 = ({h | ratExhaustIdx (seq k) (A_u h) = (e 0).1}).indicator (fun h => Z_of (e 0) (h - regular hWin m) χ) := by
                  funext h; simp only [f_j, Nat.le_zero, exists_eq_left]
                  by_cases hh : ratExhaustIdx (seq k) (A_u h) = (e 0).1
                  · rw [dif_pos hh, indicator_of_mem hh, show Nat.find (show ∃ l, l = 0 ∧ ratExhaustIdx (seq k) (A_u h) = (e l).1 from ⟨0, rfl, hh⟩) = 0 from Nat.find_eq_zero.2 ⟨rfl, hh⟩]
                  · rw [dif_neg hh, indicator_of_notMem hh]
                rw [this]; exact h1 (e 0)
              | succ j ih =>
                let S_prev := {h | ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1}
                have hSp_m : MeasurableSet S_prev :=
                  MeasurableSet.biUnion (to_countable _) fun l _ => ((measurable_ratExhaustIdx (seq k)).comp hAu_m) (measurableSet_singleton (e l).1)
                have hstep : f_j (j + 1) = fun h => if h ∈ S_prev then f_j j h else
                    ({h' | ratExhaustIdx (seq k) (A_u h') = (e (j + 1)).1}).indicator (fun h' => Z_of (e (j + 1)) (h' - regular hWin m) χ) h := by
                  funext h; by_cases hp : h ∈ S_prev
                  · rw [if_pos hp]; obtain ⟨l₀, hl₀, hle⟩ := hp
                    have hp' : ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨l₀, hl₀.trans (Nat.le_succ j), hle⟩
                    simp only [f_j, dif_pos hp', dif_pos (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)]
                    congr 2; apply le_antisymm
                    · exact Nat.find_min' hp' ⟨(Nat.find_spec (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)).1.trans (Nat.le_succ j), (Nat.find_spec (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)).2⟩
                    · exact Nat.find_min' (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _) ⟨(Nat.find_min' hp' ⟨hl₀.trans (Nat.le_succ j), hle⟩).trans hl₀, (Nat.find_spec hp').2⟩
                  · rw [if_neg hp]; by_cases hnow : ratExhaustIdx (seq k) (A_u h) = (e (j + 1)).1
                    · rw [indicator_of_mem hnow]
                      have hp' : ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨j + 1, le_rfl, hnow⟩
                      simp only [f_j, dif_pos hp']
                      rw [show Nat.find hp' = j + 1 from le_antisymm (Nat.find_min' hp' ⟨le_rfl, hnow⟩)
                        (by by_contra hlt; exact hp ⟨Nat.find hp', Nat.lt_succ_iff.1 (not_le.1 hlt), (Nat.find_spec hp').2⟩)]
                    · rw [indicator_of_notMem hnow]
                      have hnot : ¬ ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := by
                        rintro ⟨l, hl, hle⟩; rcases Nat.le_succ_iff.1 hl with hlj | rfl
                        · exact hp ⟨l, hlj, hle⟩
                        · exact hnow hle
                      simp only [f_j, dif_neg hnot]
                rw [hstep]; exact Measurable.ite hSp_m ih (h1 (e (j + 1)))
            have hlim : ∀ h, Tendsto (fun j => f_j j h) atTop (𝓝 (Z_n (seq k) h χ)) := fun h => by
              have hle : ratFinWin (ratExhaustIdx (seq k) (A_u h)) ≤ hWin := (ratExhaust_le (seq k) (A_u h)).trans (hAu_sub h)
              obtain ⟨j₀, hj₀⟩ := he ⟨ratExhaustIdx (seq k) (A_u h), hle⟩
              refine tendsto_atTop_of_eventually_const (i₀ := j₀) fun j hj => ?_
              have hex : ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨j₀, hj, (congrArg Subtype.val hj₀).symm⟩
              simp only [f_j, dif_pos hex, Z_n, dif_pos hle]
              rw [show e (Nat.find hex) = ⟨ratExhaustIdx (seq k) (A_u h), hle⟩ from Subtype.ext (Nat.find_spec hex).2.symm]
            exact measurable_of_tendsto_metrizable hfj_m (tendsto_pi_nhds.2 hlim)
          exact (measurable_distOn_apply χ).sub hZn_m
        exact ((hg_cont.measurable.comp (measurable_pi_iff.2 fun i => hHn_m' (ψ i))).mul
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
            ((measurable_distOn_apply φ).sub (hHn_m' φ)))).aestronglyMeasurable
      · by_cases hh : h ∈ E_n (seq k) ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)
        · simp only [LHS_k, indicator_of_mem hh, norm_mul, show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
          exact hg_bdd _
        · simp [LHS_k, hh, hCg_nn]
      · filter_upwards [hae_φ, hae_ψ] with h hφh hψh
        by_cases hA : h ∈ A_tot
        · rw [indicator_of_mem hA]
          have hmem : h ∈ E_supp := hA.1
          rw [← hEn_cov] at hmem
          obtain ⟨N, hN⟩ := mem_iUnion.1 hmem
          have h1 : Tendsto (fun k => g (fun i => H_n (seq k) h (ψ i))) atTop (𝓝 (g (fun i => M_u h (ψ i)))) :=
            (hg_cont.tendsto _).comp (tendsto_pi_nhds.2 (hψh hA.1))
          have h2 : Tendsto (fun k => cis ((h - H_n (seq k) h) φ)) atTop (𝓝 (cis ((h - M_u h) φ))) := by
            have hsub : Tendsto (fun k => h φ - H_n (seq k) h φ) atTop (𝓝 (h φ - M_u h φ)) :=
              tendsto_const_nhds.sub (hφh hA.1)
            exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp hsub
          refine (h1.mul h2).congr' (Filter.eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
          have hmemk : h ∈ E_n (seq k) ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R) :=
            ⟨⟨hN.1.trans (ratExhaust_mono (A_u h) (hk.trans (hseq_mono.id_le k))),
              fun i => (hN.2 i).trans (ratExhaust_mono (A_u h) (hk.trans (hseq_mono.id_le k)))⟩, hA.2⟩
          exact (indicator_of_mem hmemk _).symm
        · rw [indicator_of_notMem hA]
          exact tendsto_const_nhds.congr fun k => (indicator_of_notMem (fun hh => hA ⟨hEn_sub (seq k) hh.1, hh.2⟩) _).symm
    have hR_tend : Tendsto (fun k => ∫ h, RHS_k k h ∂P) atTop
        (𝓝 (∫ h in A_tot, g (fun i => M_u h (ψ i)) * ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P)) := by
      rw [← integral_indicator hAtot_m]
      refine tendsto_integral_of_dominated_convergence (fun _ => C_g) (fun k => ?_) (integrable_const C_g) (fun k => ae_of_all _ fun h => ?_) ?_
      · refine AEStronglyMeasurable.indicator ?_ ((hEn_m (seq k)).inter ((hAL_m hBL).inter (hAR_m hBR)))
        have hcov_m : Measurable (fun h => zeroGFFTestCov (points (ratExhaust (seq k) (A_u h))) φ φ) :=
          (measurable_of_countable (fun S : Finset ℕ => zeroGFFTestCov (points (ratFinWin S)) φ φ)).comp
            ((measurable_ratExhaustIdx (seq k)).comp hAu_m)
        have hHn_m' : ∀ χ : Test hWin, Measurable (fun h => H_n (seq k) h χ) := fun χ => by
          have hZn_m : Measurable (fun h => Z_n (seq k) h χ) := by
            obtain ⟨e, he⟩ := exists_surjective_nat GoodS
            let f_j : ℕ → HField → ℝ := fun j h =>
              if h1 : ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1 then Z_of (e (Nat.find h1)) (h - regular hWin m) χ else 0
            have hfj_m : ∀ j, Measurable (f_j j) := fun j => by
              have h1 : ∀ s : GoodS, Measurable (({h' | ratExhaustIdx (seq k) (A_u h') = s.1}).indicator (fun h' => Z_of s (h' - regular hWin m) χ)) :=
                fun s => ((measurable_distOn_apply χ).comp ((hZ_of_m s).comp (measurable_id.sub measurable_const))).indicator
                  (((measurable_ratExhaustIdx (seq k)).comp hAu_m) (measurableSet_singleton s.1))
              induction j with
              | zero =>
                have : f_j 0 = ({h | ratExhaustIdx (seq k) (A_u h) = (e 0).1}).indicator (fun h => Z_of (e 0) (h - regular hWin m) χ) := by
                  funext h; simp only [f_j, Nat.le_zero, exists_eq_left]
                  by_cases hh : ratExhaustIdx (seq k) (A_u h) = (e 0).1
                  · rw [dif_pos hh, indicator_of_mem hh, show Nat.find (show ∃ l, l = 0 ∧ ratExhaustIdx (seq k) (A_u h) = (e l).1 from ⟨0, rfl, hh⟩) = 0 from Nat.find_eq_zero.2 ⟨rfl, hh⟩]
                  · rw [dif_neg hh, indicator_of_notMem hh]
                rw [this]; exact h1 (e 0)
              | succ j ih =>
                let S_prev := {h | ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1}
                have hSp_m : MeasurableSet S_prev :=
                  MeasurableSet.biUnion (to_countable _) fun l _ => ((measurable_ratExhaustIdx (seq k)).comp hAu_m) (measurableSet_singleton (e l).1)
                have hstep : f_j (j + 1) = fun h => if h ∈ S_prev then f_j j h else
                    ({h' | ratExhaustIdx (seq k) (A_u h') = (e (j + 1)).1}).indicator (fun h' => Z_of (e (j + 1)) (h' - regular hWin m) χ) h := by
                  funext h; by_cases hp : h ∈ S_prev
                  · rw [if_pos hp]; obtain ⟨l₀, hl₀, hle⟩ := hp
                    have hp' : ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨l₀, hl₀.trans (Nat.le_succ j), hle⟩
                    simp only [f_j, dif_pos hp', dif_pos (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)]
                    congr 2; apply le_antisymm
                    · exact Nat.find_min' hp' ⟨(Nat.find_spec (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)).1.trans (Nat.le_succ j), (Nat.find_spec (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _)).2⟩
                    · exact Nat.find_min' (⟨l₀, hl₀, hle⟩ : ∃ l ≤ j, _) ⟨(Nat.find_min' hp' ⟨hl₀.trans (Nat.le_succ j), hle⟩).trans hl₀, (Nat.find_spec hp').2⟩
                  · rw [if_neg hp]; by_cases hnow : ratExhaustIdx (seq k) (A_u h) = (e (j + 1)).1
                    · rw [indicator_of_mem hnow]
                      have hp' : ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨j + 1, le_rfl, hnow⟩
                      simp only [f_j, dif_pos hp']
                      rw [show Nat.find hp' = j + 1 from le_antisymm (Nat.find_min' hp' ⟨le_rfl, hnow⟩)
                        (by by_contra hlt; exact hp ⟨Nat.find hp', Nat.lt_succ_iff.1 (not_le.1 hlt), (Nat.find_spec hp').2⟩)]
                    · rw [indicator_of_notMem hnow]
                      have hnot : ¬ ∃ l ≤ j + 1, ratExhaustIdx (seq k) (A_u h) = (e l).1 := by
                        rintro ⟨l, hl, hle⟩; rcases Nat.le_succ_iff.1 hl with hlj | rfl
                        · exact hp ⟨l, hlj, hle⟩
                        · exact hnow hle
                      simp only [f_j, dif_neg hnot]
                rw [hstep]; exact Measurable.ite hSp_m ih (h1 (e (j + 1)))
            have hlim : ∀ h, Tendsto (fun j => f_j j h) atTop (𝓝 (Z_n (seq k) h χ)) := fun h => by
              have hle : ratFinWin (ratExhaustIdx (seq k) (A_u h)) ≤ hWin := (ratExhaust_le (seq k) (A_u h)).trans (hAu_sub h)
              obtain ⟨j₀, hj₀⟩ := he ⟨ratExhaustIdx (seq k) (A_u h), hle⟩
              refine tendsto_atTop_of_eventually_const (i₀ := j₀) fun j hj => ?_
              have hex : ∃ l ≤ j, ratExhaustIdx (seq k) (A_u h) = (e l).1 := ⟨j₀, hj, (congrArg Subtype.val hj₀).symm⟩
              simp only [f_j, dif_pos hex, Z_n, dif_pos hle]
              rw [show e (Nat.find hex) = ⟨ratExhaustIdx (seq k) (A_u h), hle⟩ from Subtype.ext (Nat.find_spec hex).2.symm]
            exact measurable_of_tendsto_metrizable hfj_m (tendsto_pi_nhds.2 hlim)
          exact (measurable_distOn_apply χ).sub hZn_m
        exact ((hg_cont.measurable.comp (measurable_pi_iff.2 fun i => hHn_m' (ψ i))).mul
          (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hcov_m)))).aestronglyMeasurable
      · by_cases hh : h ∈ E_n (seq k) ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R)
        · simp only [RHS_k, indicator_of_mem hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hnn : 0 ≤ zeroGFFTestCov (points (ratExhaust (seq k) (A_u h))) φ φ :=
            zeroGFFTestCov_self_nonneg (zbAdmissible_mono ((ratExhaust_le (seq k) (A_u h)).trans (hAu_sub h)) hH_adm)
              ⟨φ, φ.contDiff, φ.hasCompactSupport, hh.1.1⟩
          exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans (hg_bdd _)
        · simp [RHS_k, hh, hCg_nn]
      · filter_upwards [hae_ψ] with h hψh
        by_cases hA : h ∈ A_tot
        · rw [indicator_of_mem hA]
          have hmem : h ∈ E_supp := hA.1
          rw [← hEn_cov] at hmem
          obtain ⟨N, hN⟩ := mem_iUnion.1 hmem
          have h1 : Tendsto (fun k => g (fun i => H_n (seq k) h (ψ i))) atTop (𝓝 (g (fun i => M_u h (ψ i)))) :=
            (hg_cont.tendsto _).comp (tendsto_pi_nhds.2 (hψh hA.1))
          have hcov_lim := (tendsto_zeroGFFTestCov_exhaustion (hAu_sub h)
            (fun a b hab => ratExhaust_mono (A_u h) (Nat.add_le_add_right hab N))
            (fun j => ratExhaust_le (j + N) (A_u h)) (by
              ext w; simp only [mem_iUnion]; constructor
              · rintro ⟨j, hj⟩; exact ratExhaust_le (j + N) (A_u h) hj
              · intro hw; rw [← iUnion_ratExhaust (A_u h)] at hw; obtain ⟨m', hm'⟩ := mem_iUnion.1 hw
                exact ⟨m', ratExhaust_mono (A_u h) (Nat.le_add_right m' N) hm'⟩) (by simpa using hN.1))
          have hcov_seq : Tendsto (fun k => zeroGFFTestCov (points (ratExhaust (seq k) (A_u h))) φ φ)
              atTop (𝓝 (zeroGFFTestCov (points (A_u h)) φ φ)) :=
            ((tendsto_add_atTop_iff_nat N).1 hcov_lim).comp hseq_mono.tendsto_atTop
          have h2 : Tendsto (fun k => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust (seq k) (A_u h))) φ φ) : ℝ) : ℂ))
              atTop (𝓝 ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp hcov_seq
          refine (h1.mul h2).congr' (Filter.eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
          have hmemk : h ∈ E_n (seq k) ∩ (A_L ⁻¹' B_L ∩ A_R ⁻¹' B_R) :=
            ⟨⟨hN.1.trans (ratExhaust_mono (A_u h) (hk.trans (hseq_mono.id_le k))),
              fun i => (hN.2 i).trans (ratExhaust_mono (A_u h) (hk.trans (hseq_mono.id_le k)))⟩, hA.2⟩
          exact (indicator_of_mem hmemk _).symm
        · rw [indicator_of_notMem hA]
          exact tendsto_const_nhds.congr fun k => (indicator_of_notMem (fun hh => hA ⟨hEn_sub (seq k) hh.1, hh.2⟩) _).symm
    have heq_k : ∀ k, ∫ h, LHS_k k h ∂P = ∫ h, RHS_k k h ∂P := fun k => by
      simp only [LHS_k, RHS_k, integral_indicator ((hEn_m (seq k)).inter ((hAL_m hBL).inter (hAR_m hBR)))]
      exact hint_n (seq k)
    exact tendsto_nhds_unique hL_tend (hR_tend.congr fun k => (heq_k k).symm)
  -- Step 4: Upgrade `hchar_main` from bounded continuous functions `g` of `m_code` to ALL measurable sets in
  -- `Window × (ℕ → ℝ) × Window × Window`, then fire `map_restrictField_eq_gffLaw` on every fiber of `F_pair`!
  refine ⟨hFp_m, ?_⟩
  -- For EVERY `φ : Test hWin` and EVERY measurable `S_pair ⊆ Window × (ℕ → ℝ) × Window × Window`,
  -- on `E_φ := {h | tsupport φ ⊆ points (A_u h)}`,
  --   `∫ h in E_φ ∩ F_pair ⁻¹' S_pair, cis ((h - M_u h) φ) ∂P = ∫ h in E_φ ∩ F_pair ⁻¹' S_pair, exp(-1/2 * zeroGFFTestCov (points (A_u h)) φ φ) ∂P`!
  have hchar_pair : ∀ (φ : Test hWin) (S_pair : Set (Window × (ℕ → ℝ) × Window × Window)),
      MeasurableSet S_pair →
      ∫ h in {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h)} ∩ F_pair ⁻¹' S_pair, cis ((h - M_u h) φ) ∂P =
      ∫ h in {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h)} ∩ F_pair ⁻¹' S_pair,
        ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P := by
    intro φ S_pair hSp
    -- Since `A_u h = leaveOpen hWin ![A_L h, A_R h]` is a measurable function of `(A_L h, A_R h)`,
    -- every measurable set in `Window × (ℕ → ℝ) × Window × Window` pulls back to a measurable set in
    -- `(ℕ → ℝ) × Window × Window`! Prove the equality on the π-system of finite-cylinder rectangles
    -- `{v | ∀ i : Fin K, v i ∈ I_i} ×ˢ (B_L ×ˢ B_R)` via `MeasurableSpace.induction_on_inter`!
    let E_φ : Set HField := {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h)}
    have hEφ_m : MeasurableSet E_φ := by
      have heq : E_φ = ⋃ n : ℕ, {h | tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust n (A_u h))} := by
        ext h; simp only [E_φ, mem_setOf_eq, mem_iUnion]
        constructor
        · intro hsub
          obtain ⟨T, hT⟩ := φ.hasCompactSupport.elim_finite_subcover (fun n => points (ratExhaust n (A_u h)))
            (fun n => (ratExhaust n (A_u h)).isOpen) (iUnion_ratExhaust (A_u h) ▸ hsub)
          exact ⟨T.sup id, fun z hz => by obtain ⟨n, hnT, hzn⟩ := mem_iUnion₂.1 (hT hz); exact ratExhaust_mono (A_u h) (Finset.le_sup (f := id) hnT) hzn⟩
        · rintro ⟨n, hn⟩; exact hn.trans (ratExhaust_le n (A_u h))
      rw [heq]; refine MeasurableSet.iUnion fun n => ?_
      have heqn : {h | tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust n (A_u h))} =
          ⋃ s' : Finset ℕ, {h | ratExhaustIdx n (A_u h) = s' ∧ tsupport (φ : ℂ → ℝ) ⊆ points (ratFinWin s')} := by
        ext h; simp only [mem_setOf_eq, mem_iUnion]
        exact ⟨fun h1 => ⟨ratExhaustIdx n (A_u h), rfl, h1⟩, fun ⟨s', hs, h1⟩ => hs.symm ▸ h1⟩
      rw [heqn]; exact MeasurableSet.iUnion fun s' =>
        ((measurable_ratExhaustIdx n).comp hAu_m (measurableSet_singleton s')).inter (MeasurableSet.const _)
    -- Helper: for any `K : ℕ`, any open sets `U_j` (`j : Fin K`), and any measurable `B_L, B_R`,
    -- approximate `1_{∏ U_j}` from below by bounded continuous functions `g_r : (Fin K → ℝ) → ℝ` (`0 ≤ g_r ≤ 1`),
    -- decomposing by the `2^K` subsets `J ⊆ Fin K` of indices `j` where `ratBallClosed j ⊆ points (A_u h)`!
    have hrect : ∀ (K : ℕ) (U_c : Fin K → Set ℝ), (∀ j, IsOpen (U_c j)) →
        ∀ (B_L B_R : Set Window), MeasurableSet B_L → MeasurableSet B_R →
        let S_r : Set HField := {h | (∀ j : Fin K, harmCodeOf (A_u h) (M_u h) j ∈ U_c j) ∧ A_L h ∈ B_L ∧ A_R h ∈ B_R}
        ∫ h in E_φ ∩ S_r, cis ((h - M_u h) φ) ∂P =
        ∫ h in E_φ ∩ S_r, ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P := by
      intro K U_c hUc B_L B_R hBL hBR S_r
      -- Partition `S_r` over the `Finset (Fin K)` of indices `J := {j : Fin K | ratBallClosed j ⊆ points (A_u h)}`!
      let E_J (J : Finset (Fin K)) : Set HField :=
        {h | (∀ j ∈ J, ratBallClosed j ⊆ points (A_u h)) ∧ (∀ j ∉ J, ¬ ratBallClosed j ⊆ points (A_u h))}
      have hEJ_m : ∀ J : Finset (Fin K), MeasurableSet (E_J J) := fun J =>
        (MeasurableSet.biInter (to_countable _) fun j _ => hAu_m (hBL_k_m j)).inter
          (MeasurableSet.biInter (to_countable _) fun j _ => (hAu_m (hBL_k_m j)).compl)
      have hdisjJ : Pairwise (Disjoint on fun J : Finset (Fin K) => E_φ ∩ S_r ∩ E_J J) := fun J₁ J₂ hne =>
        Set.disjoint_left.2 fun h h1 h2 => hne (by ext j; exact ⟨fun hj => by_contra fun hn => h2.2.2 j hn (h1.2.1 j hj),
          fun hj => by_contra fun hn => h1.2.2 j hn (h2.2.1 j hj)⟩)
      have hunionJ : ⋃ J : Finset (Fin K), (E_φ ∩ S_r ∩ E_J J) = E_φ ∩ S_r := by
        ext h; simp only [mem_iUnion, mem_inter_iff]; constructor
        · rintro ⟨_, h1, _⟩; exact h1
        · intro h1; refine ⟨Finset.univ.filter fun j : Fin K => ratBallClosed j ⊆ points (A_u h), h1, ?_, ?_⟩
          · intro j hj; exact (Finset.mem_filter.1 hj).2
          · intro j hj; exact fun hsub => hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hsub⟩)
      have hJ_eq : ∀ J : Finset (Fin K),
          ∫ h in E_φ ∩ S_r ∩ E_J J, cis ((h - M_u h) φ) ∂P =
          ∫ h in E_φ ∩ S_r ∩ E_J J, ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P := by
        intro J
        -- If some `j ∉ J` has `0 ∉ U_c j`, then `S_r ∩ E_J J = ∅`!
        by_cases h0_ok : ∀ j : Fin K, j ∉ J → (0 : ℝ) ∈ U_c j
        · -- Absorb `E_J J` into `B_L', B_R'` (via `points (A_u h) = points (A_L h) ∩ points (A_R h)`!)
          -- Wait: `ratBallClosed j ⊆ points (A_u h) ↔ ratBallClosed j ⊆ points (A_L h) ∧ ratBallClosed j ⊆ points (A_R h)`!
          -- So `E_J J` is a finite disjoint union of rectangles `A_L h ∈ B_L_a ∧ A_R h ∈ B_R_a`!
          -- Specifically, for each `j ∉ J`, either `¬ ratBallClosed j ⊆ A_L` OR (`ratBallClosed j ⊆ A_L ∧ ¬ ratBallClosed j ⊆ A_R`)!
          let sideChoice := {f : Fin K → Bool // ∀ j ∈ J, f j = true}
          let BL_f (f : sideChoice) : Set Window :=
            B_L ∩ (⋂ j ∈ J, {W | ratBallClosed j ⊆ points W}) ∩
              (⋂ j ∈ Finset.univ \ J, if f.1 j then {W | ratBallClosed j ⊆ points W} else {W | ratBallClosed j ⊆ points W}ᶜ)
          let BR_f (f : sideChoice) : Set Window :=
            B_R ∩ (⋂ j ∈ J, {W | ratBallClosed j ⊆ points W}) ∩
              (⋂ j ∈ Finset.univ \ J, if f.1 j then {W | ratBallClosed j ⊆ points W}ᶜ else univ)
          have hBLf_m : ∀ f : sideChoice, MeasurableSet (BL_f f) := fun f =>
            (hBL.inter (MeasurableSet.biInter (to_countable _) fun j _ => hBL_k_m j)).inter
              (MeasurableSet.biInter (to_countable _) fun j _ => by split_ifs; exact hBL_k_m j; exact (hBL_k_m j).compl)
          have hBRf_m : ∀ f : sideChoice, MeasurableSet (BR_f f) := fun f =>
            (hBR.inter (MeasurableSet.biInter (to_countable _) fun j _ => hBL_k_m j)).inter
              (MeasurableSet.biInter (to_countable _) fun j _ => by split_ifs; exact (hBL_k_m j).compl; exact MeasurableSet.univ)
          -- For each `f : sideChoice`, apply `hchar_main` with `ψ := fun i : Fin J.card => ratBumpH (J.equivFin.symm i)`
          -- and bounded continuous approximations `g_r ↑ 1_{∏_{j ∈ J} U_c j}`!
          have hf_eq : ∀ f : sideChoice,
              let E_f := E_φ ∩ {h | ∀ j ∈ J, M_u h (ratBumpH j) ∈ U_c j} ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f)
              ∫ h in E_f, cis ((h - M_u h) φ) ∂P =
              ∫ h in E_f, ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P := by
            intro f E_f
            let eJ := J.equivFin
            let ψ_J : Fin J.card → Test hWin := fun i => ratBumpH (eJ.symm i).1
            let U_prod : Set (Fin J.card → ℝ) := {v | ∀ i : Fin J.card, v i ∈ U_c (eJ.symm i).1}
            have hUp_open : IsOpen U_prod := isOpen_setOf_forall_finite fun i => (hUc _).preimage (continuous_apply i)
            let g_r (r : ℕ) (v : Fin J.card → ℝ) : ℂ :=
              ((min 1 (((r : ℝ) + 1) * Metric.infDist v U_prodᶜ) : ℝ) : ℂ)
            have hgr_cont : ∀ r, Continuous (g_r r) := fun r =>
              Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.mul Metric.continuous_infDist_pt))
            have hgr_bdd : ∀ r v, ‖g_r r v‖ ≤ 1 := fun r v => by
              rw [Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))]
              exact min_le_left _ _
            have hgr_lim : ∀ v, Tendsto (fun r => g_r r v) atTop (𝓝 (U_prod.indicator (fun _ => (1 : ℂ)) v)) := fun v => by
              by_cases hv : v ∈ U_prod
              · rw [indicator_of_mem hv]
                have hpos : 0 < Metric.infDist v U_prodᶜ := by
                  by_cases hne : U_prodᶜ.Nonempty
                  · exact (hUp_open.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 hv)
                  · rw [Set.not_nonempty_iff_eq_empty] at hne
                    -- If `U_prodᶜ = ∅`, then `U_prod = univ`, handle separately below!
                    exact (hne ▸ trivial : False).elim
                obtain ⟨R, hR⟩ := exists_nat_gt (1 / Metric.infDist v U_prodᶜ)
                refine tendsto_atTop_of_eventually_const (i₀ := R) fun r hr => ?_
                have hge1 : 1 ≤ ((r : ℝ) + 1) * Metric.infDist v U_prodᶜ := by
                  have h1 : 1 / Metric.infDist v U_prodᶜ < (r : ℝ) + 1 := hR.trans_le (by exact_mod_cast (hr.trans (Nat.le_succ r)))
                  exact (div_lt_iff₀ hpos).1 h1 |>.le
                simp [g_r, min_eq_left hge1]
              · rw [indicator_of_notMem hv]
                have h0 : Metric.infDist v U_prodᶜ = 0 := Metric.infDist_zero_of_mem hv
                exact tendsto_const_nhds.congr fun r => by simp [g_r, h0]
            -- Handle `U_prodᶜ = ∅` cleanly via `by_cases hU_univ : U_prod = univ`!
            let g_r' (r : ℕ) (v : Fin J.card → ℝ) : ℂ := if U_prod = univ then 1 else g_r r v
            have hgr'_cont : ∀ r, Continuous (g_r' r) := fun r => by
              unfold g_r'; split_ifs; exact continuous_const; exact hgr_cont r
            have hgr'_bdd : ∀ r v, ‖g_r' r v‖ ≤ 1 := fun r v => by
              unfold g_r'; split_ifs; simp; exact hgr_bdd r v
            have hgr'_lim : ∀ v, Tendsto (fun r => g_r' r v) atTop (𝓝 (U_prod.indicator (fun _ => (1 : ℂ)) v)) := fun v => by
              unfold g_r'; split_ifs with huniv
              · subst huniv; simp [tendsto_const_nhds]
              · by_cases hv : v ∈ U_prod
                · rw [indicator_of_mem hv]
                  have hne : U_prodᶜ.Nonempty := Set.nonempty_compl.2 huniv
                  have hpos : 0 < Metric.infDist v U_prodᶜ :=
                    (hUp_open.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 hv)
                  obtain ⟨R, hR⟩ := exists_nat_gt (1 / Metric.infDist v U_prodᶜ)
                  refine tendsto_atTop_of_eventually_const (i₀ := R) fun r hr => ?_
                  have hge1 : 1 ≤ ((r : ℝ) + 1) * Metric.infDist v U_prodᶜ :=
                    ((div_lt_iff₀ hpos).1 (hR.trans_le (by exact_mod_cast (hr.trans (Nat.le_succ r))))).le
                  simp [g_r, min_eq_left hge1]
                · rw [indicator_of_notMem hv]
                  have h0 : Metric.infDist v U_prodᶜ = 0 := Metric.infDist_zero_of_mem hv
                  exact tendsto_const_nhds.congr fun r => by simp [g_r, h0]
            -- Notice on `A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f`, `∀ i, tsupport (ψ_J i) ⊆ ratBallClosed _ ⊆ points (A_u h)`!
            have hEsub_eq : {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h) ∧ ∀ i, tsupport (ψ_J i : ℂ → ℝ) ⊆ points (A_u h)} ∩
                (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f) = E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f) := by
              ext h; simp only [mem_inter_iff, mem_setOf_eq, E_φ]
              refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun i => ?_⟩, h2⟩⟩
              refine (tsupport_ratBumpH_subset _).trans ?_
              rw [points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h), subset_inter_iff]
              exact ⟨mem_iInter₂.1 h2.1.1.2 (eJ.symm i).1 (eJ.symm i).2, mem_iInter₂.1 h2.2.1.2 (eJ.symm i).1 (eJ.symm i).2⟩
            have hmain_r : ∀ r,
                ∫ h in E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f), g_r' r (fun i => M_u h (ψ_J i)) * cis ((h - M_u h) φ) ∂P =
                ∫ h in E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f), g_r' r (fun i => M_u h (ψ_J i)) *
                  ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P := fun r => by
              rw [← hEsub_eq]
              exact hchar_main φ (BL_f f) (BR_f f) (hBLf_m f) (hBRf_m f) J.card ψ_J (g_r' r) (hgr'_cont r) 1 (hgr'_bdd r)
            -- Pass `r → ∞` by Dominated Convergence!
            have hbase_m : MeasurableSet (E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f)) :=
              hEφ_m.inter ((hAL_m (hBLf_m f)).inter (hAR_m (hBRf_m f)))
            have hEf_eq : E_f = (E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f)) ∩ {h | (fun i => M_u h (ψ_J i)) ∈ U_prod} := by
              ext h; simp only [E_f, mem_inter_iff, mem_setOf_eq, U_prod, ψ_J]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, fun i => h2 _ (eJ.symm i).2⟩,
                fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, fun j hj => by simpa [eJ] using h2 (eJ ⟨j, hj⟩)⟩, h3⟩⟩
            have hLimL : Tendsto (fun r => ∫ h in E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f),
                  g_r' r (fun i => M_u h (ψ_J i)) * cis ((h - M_u h) φ) ∂P) atTop
                (𝓝 (∫ h in E_f, cis ((h - M_u h) φ) ∂P)) := by
              rw [hEf_eq, ← setIntegral_indicator hbase_m]
              refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun r => ?_) (integrable_const 1)
                (fun r => ae_of_all _ fun h => by
                  rw [norm_mul, show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]; exact hgr'_bdd r _)
                (ae_of_all _ fun h => ?_)
              · exact (((hgr'_cont r).measurable.comp (measurable_pi_iff.2 fun i => (measurable_distOn_apply (ψ_J i)).comp hMu_m)).mul
                  ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
                    ((measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hMu_m)))).aestronglyMeasurable
              · have h1 := (hgr'_lim (fun i => M_u h (ψ_J i))).mul_const (cis ((h - M_u h) φ))
                simpa [Set.indicator] using h1
            have hLimR : Tendsto (fun r => ∫ h in E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f),
                  g_r' r (fun i => M_u h (ψ_J i)) * ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P) atTop
                (𝓝 (∫ h in E_f, ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P)) := by
              rw [hEf_eq, ← setIntegral_indicator hbase_m]
              refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun r => ?_) (integrable_const 1)
                (fun r => ae_restrict_of_forall_mem hbase_m fun h hh => by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
                  have hnn : 0 ≤ zeroGFFTestCov (points (A_u h)) φ φ :=
                    zeroGFFTestCov_self_nonneg (zbAdmissible_mono (hAu_sub h) hH_adm) ⟨φ, φ.contDiff, φ.hasCompactSupport, hh.1⟩
                  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans (hgr'_bdd r _))
                (ae_of_all _ fun h => by
                  have h1 := (hgr'_lim (fun i => M_u h (ψ_J i))).mul_const ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ)
                  simpa [Set.indicator] using h1)
              · have hcov_aem : AEStronglyMeasurable (fun h => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ))
                    (P.restrict (E_φ ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f))) := by
                  -- Measurable as limit of `ratExhaust n (A_u h)` on `E_φ`!
                  have hm_n : ∀ n, Measurable (fun h => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) : ℝ) : ℂ)) := fun n =>
                    Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
                      (measurable_const.mul ((measurable_of_countable (fun S : Finset ℕ => zeroGFFTestCov (points (ratFinWin S)) φ φ)).comp
                        ((measurable_ratExhaustIdx n).comp hAu_m))))
                  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm_n n).aestronglyMeasurable)
                    (ae_restrict_of_forall_mem hbase_m fun h hh => ?_)
                  obtain ⟨T, hT⟩ := φ.hasCompactSupport.elim_finite_subcover (fun n => points (ratExhaust n (A_u h)))
                    (fun n => (ratExhaust n (A_u h)).isOpen) (iUnion_ratExhaust (A_u h) ▸ hh.1)
                  let N := T.sup id
                  have hφN : tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust N (A_u h)) := fun z hz => by
                    obtain ⟨n, hnT, hzn⟩ := mem_iUnion₂.1 (hT hz); exact ratExhaust_mono (A_u h) (Finset.le_sup (f := id) hnT) hzn
                  have hlim := tendsto_zeroGFFTestCov_exhaustion (hAu_sub h)
                    (fun a b hab => ratExhaust_mono (A_u h) (Nat.add_le_add_right hab N))
                    (fun j => ratExhaust_le (j + N) (A_u h)) (by
                      ext w; simp only [mem_iUnion]; constructor
                      · rintro ⟨j, hj⟩; exact ratExhaust_le (j + N) (A_u h) hj
                      · intro hw; rw [← iUnion_ratExhaust (A_u h)] at hw; obtain ⟨m', hm'⟩ := mem_iUnion.1 hw
                        exact ⟨m', ratExhaust_mono (A_u h) (Nat.le_add_right m' N) hm'⟩) (by simpa using hφN)
                  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp
                    ((tendsto_add_atTop_iff_nat N).1 hlim)
                exact (((hgr'_cont r).measurable.comp (measurable_pi_iff.2 fun i => (measurable_distOn_apply (ψ_J i)).comp hMu_m)).aestronglyMeasurable).mul hcov_aem
            exact tendsto_nhds_unique hLimL (hLimR.congr fun r => (hmain_r r).symm)
          -- Sum `hf_eq` over the finite disjoint union `f : sideChoice`!
          have hdisj_f : Pairwise (Disjoint on fun f : sideChoice =>
              E_φ ∩ {h | ∀ j ∈ J, M_u h (ratBumpH j) ∈ U_c j} ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f)) := by
            intro f₁ f₂ hne
            refine Set.disjoint_left.2 fun h h1 h2 => hne (Subtype.ext (funext fun j => ?_))
            by_cases hj : j ∈ J
            · rw [f₁.2 j hj, f₂.2 j hj]
            · have hj' : j ∈ Finset.univ \ J := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩
              have hL1 := mem_iInter₂.1 h1.2.1.2 j hj'
              have hL2 := mem_iInter₂.1 h2.2.1.2 j hj'
              cases hf1 : f₁.1 j <;> cases hf2 : f₂.1 j
              · rfl
              · simp [hf1] at hL1; simp [hf2] at hL2; exact (hL1 hL2).elim
              · simp [hf1] at hL1; simp [hf2] at hL2; exact (hL2 hL1).elim
              · rfl
          have hunion_f : ⋃ f : sideChoice,
              (E_φ ∩ {h | ∀ j ∈ J, M_u h (ratBumpH j) ∈ U_c j} ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f)) =
              E_φ ∩ S_r ∩ E_J J := by
            ext h; simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, S_r, E_J, harmCodeOf]
            have hAu_pts : points (A_u h) = points (A_L h) ∩ points (A_R h) :=
              points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h)
            constructor
            · rintro ⟨f, ⟨hφh, hM⟩, hBLf, hBRf⟩
              have hJin : ∀ j ∈ J, ratBallClosed j ⊆ points (A_u h) := fun j hj => by
                rw [hAu_pts, subset_inter_iff]
                exact ⟨mem_iInter₂.1 hBLf.1.2 j hj, mem_iInter₂.1 hBRf.1.2 j hj⟩
              have hJout : ∀ j ∉ J, ¬ ratBallClosed j ⊆ points (A_u h) := fun j hj hsub => by
                rw [hAu_pts, subset_inter_iff] at hsub
                have hj' : j ∈ Finset.univ \ J := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩
                have hL1 := mem_iInter₂.1 hBLf.2 j hj'
                have hR1 := mem_iInter₂.1 hBRf.2 j hj'
                cases hfj : f.1 j
                · simp [hfj] at hL1; exact hL1 hsub.1
                · simp [hfj] at hR1; exact hR1 hsub.2
              refine ⟨⟨hφh, fun j => ?_, hBLf.1.1, hBRf.1.1⟩, hJin, hJout⟩
              by_cases hj : j ∈ J
              · rw [if_pos (hJin j hj)]; exact hM j hj
              · rw [if_neg (hJout j hj)]; exact h0_ok j hj
            · rintro ⟨⟨hφh, hcode, hBLh, hBRh⟩, hJin, hJout⟩
              let f : sideChoice := ⟨fun j => decide (ratBallClosed j ⊆ points (A_L h)), fun j hj =>
                decide_eq_true (by rw [hAu_pts, subset_inter_iff] at hJin; exact (hJin j hj).1)⟩
              refine ⟨f, ⟨hφh, fun j hj => by simpa [if_pos (hJin j hj)] using hcode j⟩,
                ⟨⟨hBLh, mem_iInter₂.2 fun j hj => by rw [hAu_pts, subset_inter_iff] at hJin; exact (hJin j hj).1⟩,
                 mem_iInter₂.2 fun j hj => by
                   dsimp [f]; by_cases hLsub : ratBallClosed j ⊆ points (A_L h)
                   · simpa [hLsub] using hLsub
                   · simpa [hLsub] using hLsub⟩,
                ⟨⟨hBRh, mem_iInter₂.2 fun j hj => by rw [hAu_pts, subset_inter_iff] at hJin; exact (hJin j hj).2⟩,
                 mem_iInter₂.2 fun j hj => by
                   dsimp [f]; by_cases hLsub : ratBallClosed j ⊆ points (A_L h)
                   · simp only [decide_eq_true hLsub, ↓reduceIte, mem_compl_iff, mem_setOf_eq]
                     intro hRsub; exact hJout j (Finset.mem_sdiff.1 hj).2 (by rw [hAu_pts, subset_inter_iff]; exact ⟨hLsub, hRsub⟩)
                   · simp [hLsub]⟩⟩
          have hm_f : ∀ f : sideChoice, MeasurableSet
              (E_φ ∩ {h | ∀ j ∈ J, M_u h (ratBumpH j) ∈ U_c j} ∩ (A_L ⁻¹' BL_f f ∩ A_R ⁻¹' BR_f f)) := fun f =>
            (hEφ_m.inter (MeasurableSet.biInter (to_countable _) fun j _ => ((measurable_distOn_apply (ratBumpH j)).comp hMu_m) (hUc j).measurableSet)).inter
              ((hAL_m (hBLf_m f)).inter (hAR_m (hBRf_m f)))
          haveI : Fintype sideChoice := inferInstance
          rw [← hunion_f, integral_iUnion hm_f hdisj_f (Integrable.integrableOn (Integrable.of_bound
            ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
              ((measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hMu_m))).aestronglyMeasurable 1
            (ae_of_all _ fun h => by rw [show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _]))),
            integral_iUnion hm_f hdisj_f (by
              refine Integrable.of_bound ?_ 1 (ae_restrict_of_forall_mem (MeasurableSet.iUnion hm_f) fun h hh => ?_)
              · have hm_n : ∀ n, Measurable (fun h => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) : ℝ) : ℂ)) := fun n =>
                  Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
                    (measurable_const.mul ((measurable_of_countable (fun S : Finset ℕ => zeroGFFTestCov (points (ratFinWin S)) φ φ)).comp
                      ((measurable_ratExhaustIdx n).comp hAu_m))))
                refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm_n n).aestronglyMeasurable)
                  (ae_restrict_of_forall_mem (MeasurableSet.iUnion hm_f) fun h hh => ?_)
                obtain ⟨_, hmem⟩ := mem_iUnion.1 hh
                obtain ⟨T, hT⟩ := φ.hasCompactSupport.elim_finite_subcover (fun n => points (ratExhaust n (A_u h)))
                  (fun n => (ratExhaust n (A_u h)).isOpen) (iUnion_ratExhaust (A_u h) ▸ hmem.1.1)
                let N := T.sup id
                have hφN : tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust N (A_u h)) := fun z hz => by
                  obtain ⟨n, hnT, hzn⟩ := mem_iUnion₂.1 (hT hz); exact ratExhaust_mono (A_u h) (Finset.le_sup (f := id) hnT) hzn
                have hlim := tendsto_zeroGFFTestCov_exhaustion (hAu_sub h)
                  (fun a b hab => ratExhaust_mono (A_u h) (Nat.add_le_add_right hab N))
                  (fun j => ratExhaust_le (j + N) (A_u h)) (by
                    ext w; simp only [mem_iUnion]; constructor
                    · rintro ⟨j, hj⟩; exact ratExhaust_le (j + N) (A_u h) hj
                    · intro hw; rw [← iUnion_ratExhaust (A_u h)] at hw; obtain ⟨m', hm'⟩ := mem_iUnion.1 hw
                      exact ⟨m', ratExhaust_mono (A_u h) (Nat.le_add_right m' N) hm'⟩) (by simpa using hφN)
                exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp
                  ((tendsto_add_atTop_iff_nat N).1 hlim)
              · obtain ⟨_, hmem⟩ := mem_iUnion.1 hh
                rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
                have hnn : 0 ≤ zeroGFFTestCov (points (A_u h)) φ φ :=
                  zeroGFFTestCov_self_nonneg (zbAdmissible_mono (hAu_sub h) hH_adm) ⟨φ, φ.contDiff, φ.hasCompactSupport, hmem.1.1⟩
                linarith)]
          exact tsum_congr hf_eq
        · push_neg at h0_ok
          obtain ⟨j, hjJ, h0not⟩ := h0_ok
          have hem : E_φ ∩ S_r ∩ E_J J = ∅ := by
            ext h; simp only [mem_empty_iff_false, iff_false]; rintro ⟨⟨_, hcode, _⟩, _, hJout⟩
            have h1 := hcode j; unfold harmCodeOf at h1; rw [if_neg (hJout j hjJ)] at h1; exact h0not h1
          rw [hem]; simp
      have hSr_m : MeasurableSet S_r :=
        (MeasurableSet.iInter fun j : Fin K => (measurable_pi_apply (j : ℕ) |>.comp hcode_m) (hUc j).measurableSet).inter
          ((hAL_m hBL).inter (hAR_m hBR))
      rw [← hunionJ, integral_iUnion (fun J => (hEφ_m.inter hSr_m).inter (hEJ_m J)) hdisjJ (Integrable.integrableOn (Integrable.of_bound
        ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
          ((measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hMu_m))).aestronglyMeasurable 1
        (ae_of_all _ fun h => by rw [show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _]))),
        integral_iUnion (fun J => (hEφ_m.inter hSr_m).inter (hEJ_m J)) hdisjJ (by
          refine Integrable.of_bound ?_ 1 (ae_restrict_of_forall_mem (hunionJ.symm ▸ (hEφ_m.inter hSr_m)) fun h hh => ?_)
          · have hm_n : ∀ n, Measurable (fun h => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) : ℝ) : ℂ)) := fun n =>
              Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
                (measurable_const.mul ((measurable_of_countable (fun S : Finset ℕ => zeroGFFTestCov (points (ratFinWin S)) φ φ)).comp
                  ((measurable_ratExhaustIdx n).comp hAu_m))))
            refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm_n n).aestronglyMeasurable)
              (ae_restrict_of_forall_mem (hunionJ.symm ▸ (hEφ_m.inter hSr_m)) fun h hh => ?_)
            have hh' : h ∈ E_φ ∩ S_r := hunionJ ▸ hh
            obtain ⟨T, hT⟩ := φ.hasCompactSupport.elim_finite_subcover (fun n => points (ratExhaust n (A_u h)))
              (fun n => (ratExhaust n (A_u h)).isOpen) (iUnion_ratExhaust (A_u h) ▸ hh'.1)
            let N := T.sup id
            have hφN : tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust N (A_u h)) := fun z hz => by
              obtain ⟨n, hnT, hzn⟩ := mem_iUnion₂.1 (hT hz); exact ratExhaust_mono (A_u h) (Finset.le_sup (f := id) hnT) hzn
            have hlim := tendsto_zeroGFFTestCov_exhaustion (hAu_sub h)
              (fun a b hab => ratExhaust_mono (A_u h) (Nat.add_le_add_right hab N))
              (fun j => ratExhaust_le (j + N) (A_u h)) (by
                ext w; simp only [mem_iUnion]; constructor
                · rintro ⟨j, hj⟩; exact ratExhaust_le (j + N) (A_u h) hj
                · intro hw; rw [← iUnion_ratExhaust (A_u h)] at hw; obtain ⟨m', hm'⟩ := mem_iUnion.1 hw
                  exact ⟨m', ratExhaust_mono (A_u h) (Nat.le_add_right m' N) hm'⟩) (by simpa using hφN)
            exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp
              ((tendsto_add_atTop_iff_nat N).1 hlim)
          · have hh' : h ∈ E_φ ∩ S_r := hunionJ ▸ hh
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            have hnn : 0 ≤ zeroGFFTestCov (points (A_u h)) φ φ :=
              zeroGFFTestCov_self_nonneg (zbAdmissible_mono (hAu_sub h) hH_adm) ⟨φ, φ.contDiff, φ.hasCompactSupport, hh'.1⟩
            linarith)]
      exact tsum_congr hJ_eq
    -- Dynkin π-λ theorem on `(ℕ → ℝ) × Window × Window` (since `A_u h = leaveOpen hWin ![A_L h, A_R h]` is a measurable
    -- function of `(A_L h, A_R h)`, `F_pair ⁻¹' S_pair = G_pair ⁻¹' S_red` for a measurable `S_red ⊆ (ℕ → ℝ) × Window × Window`!)
    let G_pair : HField → (ℕ → ℝ) × Window × Window := fun h => (harmCodeOf (A_u h) (M_u h), A_L h, A_R h)
    let lift_Au : (ℕ → ℝ) × Window × Window → Window × (ℕ → ℝ) × Window × Window :=
      fun q => (leaveOpen hWin ![q.2.1, q.2.2], q.1, q.2.1, q.2.2)
    have hlift_m : Measurable lift_Au :=
      (measurable_leaveOpen_two (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).prodMk measurable_id
    have hpre_eq : F_pair ⁻¹' S_pair = G_pair ⁻¹' (lift_Au ⁻¹' S_pair) := rfl
    rw [hpre_eq]
    -- Define the π-system `𝒞` of open-cylinder × measurable × measurable rectangles on `(ℕ → ℝ) × Window × Window`:
    let 𝒞 : Set (Set ((ℕ → ℝ) × Window × Window)) :=
      {S | ∃ (K : ℕ) (U_c : Fin K → Set ℝ), (∀ j, IsOpen (U_c j)) ∧
        ∃ (B_L B_R : Set Window), MeasurableSet B_L ∧ MeasurableSet B_R ∧
          S = {q | ∀ j : Fin K, q.1 j ∈ U_c j} ∩ (Prod.snd ⁻¹' (B_L ×ˢ B_R))}
    have h𝒞_pi : IsPiSystem 𝒞 := by
      rintro _ ⟨K₁, U₁, hU₁, BL₁, BR₁, mBL₁, mBR₁, rfl⟩ _ ⟨K₂, U₂, hU₂, BL₂, BR₂, mBL₂, mBR₂, rfl⟩ _
      let K := max K₁ K₂
      let U : Fin K → Set ℝ := fun j =>
        (if h1 : j.1 < K₁ then U₁ ⟨j.1, h1⟩ else univ) ∩ (if h2 : j.1 < K₂ then U₂ ⟨j.1, h2⟩ else univ)
      refine ⟨K, U, fun j => (by split_ifs; exact hU₁ _; exact isOpen_univ).inter (by split_ifs; exact hU₂ _; exact isOpen_univ),
        BL₁ ∩ BL₂, BR₁ ∩ BR₂, mBL₁.inter mBL₂, mBR₁.inter mBR₂, ?_⟩
      ext ⟨v, WL, WR⟩; simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_prod, U]
      constructor
      · rintro ⟨⟨h1, hL1, hR1⟩, ⟨h2, hL2, hR2⟩⟩
        refine ⟨fun j => ⟨?_, ?_⟩, ⟨hL1, hL2⟩, ⟨hR1, hR2⟩⟩
        · split_ifs with hlt; exact h1 ⟨j.1, hlt⟩; trivial
        · split_ifs with hlt; exact h2 ⟨j.1, hlt⟩; trivial
      · rintro ⟨h12, ⟨hL1, hL2⟩, ⟨hR1, hR2⟩⟩
        refine ⟨⟨fun j => ?_, hL1, hR1⟩, ⟨fun j => ?_, hL2, hR2⟩⟩
        · have := (h12 ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩).1; simpa [j.2] using this
        · have := (h12 ⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩).2; simpa [j.2] using this
    have h𝒞_gen : (inferInstance : MeasurableSpace ((ℕ → ℝ) × Window × Window)) = MeasurableSpace.generateFrom 𝒞 := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · -- Show `Prod.fst` (all coordinates `k : ℕ`), `Prod.fst ∘ Prod.snd`, and `Prod.snd ∘ Prod.snd` are `generateFrom 𝒞`-measurable!
        have hm1 : @Measurable ((ℕ → ℝ) × Window × Window) (ℕ → ℝ) (MeasurableSpace.generateFrom 𝒞) _ Prod.fst := by
          rw [measurable_pi_iff]
          intro k
          refine @Measurable.of_comap_le _ _ (MeasurableSpace.generateFrom 𝒞) _ _ ?_
          rw [BorelSpace.measurable_eq (α := ℝ), MeasurableSpace.comap_generateFrom]
          refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨U, hUo, rfl⟩
          refine MeasurableSpace.measurableSet_generateFrom ⟨k + 1, fun j => if j.1 = k then U else univ,
            fun j => by split_ifs; exact hUo; exact isOpen_univ, univ, univ, MeasurableSet.univ, MeasurableSet.univ, ?_⟩
          ext ⟨v, WL, WR⟩; simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, mem_prod, mem_univ, and_true]
          constructor
          · intro hv j; split_ifs with hjk; exact hjk ▸ hv; trivial
          · intro h; simpa using h ⟨k, Nat.lt_succ_self k⟩
        have hm2 : @Measurable ((ℕ → ℝ) × Window × Window) Window (MeasurableSpace.generateFrom 𝒞) _ (Prod.fst ∘ Prod.snd) := fun B hB =>
          MeasurableSpace.measurableSet_generateFrom ⟨0, fun j => j.elim0, fun j => j.elim0, B, univ, hB, MeasurableSet.univ, by ext ⟨v, WL, WR⟩; simp⟩
        have hm3 : @Measurable ((ℕ → ℝ) × Window × Window) Window (MeasurableSpace.generateFrom 𝒞) _ (Prod.snd ∘ Prod.snd) := fun B hB =>
          MeasurableSpace.measurableSet_generateFrom ⟨0, fun j => j.elim0, fun j => j.elim0, univ, B, MeasurableSet.univ, hB, by ext ⟨v, WL, WR⟩; simp⟩
        exact sup_le (hm1.comap_le) (sup_le (hm2.comap_le) (hm3.comap_le))
      · rintro _ ⟨K, U, hU, BL, BR, mBL, mBR, rfl⟩
        exact (MeasurableSet.iInter fun j : Fin K => (measurable_pi_apply (j : ℕ) |>.comp measurable_fst) (hU j).measurableSet).inter
          (measurable_snd (mBL.prod mBR))
    have hint_L_all : IntegrableOn (fun h => cis ((h - M_u h) φ)) E_φ P :=
      Integrable.integrableOn (Integrable.of_bound
        ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
          ((measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hMu_m))).aestronglyMeasurable 1
        (ae_of_all _ fun h => by rw [show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _]))
    have hint_R_all : IntegrableOn (fun h => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ)) E_φ P := by
      refine Integrable.of_bound ?_ 1 (ae_restrict_of_forall_mem hEφ_m fun h hh => ?_)
      · have hm_n : ∀ n, Measurable (fun h => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n (A_u h))) φ φ) : ℝ) : ℂ)) := fun n =>
          Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul ((measurable_of_countable (fun S : Finset ℕ => zeroGFFTestCov (points (ratFinWin S)) φ φ)).comp
              ((measurable_ratExhaustIdx n).comp hAu_m))))
        refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm_n n).aestronglyMeasurable)
          (ae_restrict_of_forall_mem hEφ_m fun h hh => ?_)
        obtain ⟨T, hT⟩ := φ.hasCompactSupport.elim_finite_subcover (fun n => points (ratExhaust n (A_u h)))
          (fun n => (ratExhaust n (A_u h)).isOpen) (iUnion_ratExhaust (A_u h) ▸ hh)
        let N := T.sup id
        have hφN : tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust N (A_u h)) := fun z hz => by
          obtain ⟨n, hnT, hzn⟩ := mem_iUnion₂.1 (hT hz); exact ratExhaust_mono (A_u h) (Finset.le_sup (f := id) hnT) hzn
        have hlim := tendsto_zeroGFFTestCov_exhaustion (hAu_sub h)
          (fun a b hab => ratExhaust_mono (A_u h) (Nat.add_le_add_right hab N))
          (fun j => ratExhaust_le (j + N) (A_u h)) (by
            ext w; simp only [mem_iUnion]; constructor
            · rintro ⟨j, hj⟩; exact ratExhaust_le (j + N) (A_u h) hj
            · intro hw; rw [← iUnion_ratExhaust (A_u h)] at hw; obtain ⟨m', hm'⟩ := mem_iUnion.1 hw
              exact ⟨m', ratExhaust_mono (A_u h) (Nat.le_add_right m' N) hm'⟩) (by simpa using hφN)
        exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp
          ((tendsto_add_atTop_iff_nat N).1 hlim)
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hnn : 0 ≤ zeroGFFTestCov (points (A_u h)) φ φ :=
          zeroGFFTestCov_self_nonneg (zbAdmissible_mono (hAu_sub h) hH_adm) ⟨φ, φ.contDiff, φ.hasCompactSupport, hh⟩
        linarith
    have hGp_m : Measurable G_pair := hcode_m.prodMk (hAL_m.prodMk hAR_m)
    refine MeasurableSpace.induction_on_inter h𝒞_gen h𝒞_pi ?_ ?_ ?_ ?_ (lift_Au ⁻¹' S_pair) (hlift_m hSp)
    · simp
    · rintro _ ⟨K, U_c, hUc, B_L, B_R, hBL, hBR, rfl⟩
      exact hrect K U_c hUc B_L B_R hBL hBR
    · intro T hTm hTeq
      have huniv : ∫ h in E_φ ∩ G_pair ⁻¹' univ, cis ((h - M_u h) φ) ∂P =
          ∫ h in E_φ ∩ G_pair ⁻¹' univ, ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P :=
        hrect 0 (fun j => j.elim0) (fun j => j.elim0) univ univ MeasurableSet.univ MeasurableSet.univ
      have hsplit : ∀ f : HField → ℂ, IntegrableOn f E_φ P →
          (∫ h in E_φ ∩ G_pair ⁻¹' Tᶜ, f h ∂P) = (∫ h in E_φ ∩ G_pair ⁻¹' univ, f h ∂P) - ∫ h in E_φ ∩ G_pair ⁻¹' T, f h ∂P := by
        intro f hf
        have h1 : E_φ ∩ G_pair ⁻¹' univ = (E_φ ∩ G_pair ⁻¹' T) ∪ (E_φ ∩ G_pair ⁻¹' Tᶜ) := by ext h; simp [em]
        have h2 : Disjoint (E_φ ∩ G_pair ⁻¹' T) (E_φ ∩ G_pair ⁻¹' Tᶜ) :=
          Set.disjoint_left.2 fun h ha hb => hb.2 ha.2
        rw [h1, setIntegral_union h2 (hEφ_m.inter (hGp_m hTm.compl)) (hf.mono_set inter_subset_left) (hf.mono_set inter_subset_left)]
        ring
      rw [hsplit _ hint_L_all, hsplit _ hint_R_all, huniv, hTeq]
    · intro f hdisj hfm hfeq
      rw [preimage_iUnion, inter_iUnion,
        integral_iUnion (fun n => hEφ_m.inter (hGp_m (hfm n)))
          (fun i j hij => Set.disjoint_left.2 fun h h1 h2 => Set.disjoint_left.1 (hdisj hij) h1.2 h2.2)
          (hint_L_all.mono_set (by intro h hh; exact (mem_iUnion.1 hh).choose_spec.1)),
        integral_iUnion (fun n => hEφ_m.inter (hGp_m (hfm n)))
          (fun i j hij => Set.disjoint_left.2 fun h h1 h2 => Set.disjoint_left.1 (hdisj hij) h1.2 h2.2)
          (hint_R_all.mono_set (by intro h hh; exact (mem_iUnion.1 hh).choose_spec.1))]
      exact tsum_congr hfeq
  -- Step 5: Disintegrate `hchar_pair` along `F_pair` to conclude `map_restrictField_eq_gffLaw` for `(P.map F_pair)`-a.e. `z`!
  have hcomp_p := compProd_map_condDistrib (μ := P) hFp_m.aemeasurable aemeasurable_id
  have hker_Fp : ∀ᵐ z ∂P.map F_pair, ∀ᵐ h ∂condDistrib id F_pair P z, F_pair h = z := by
    have hdiag : MeasurableSet {q : (Window × (ℕ → ℝ) × Window × Window) × HField | F_pair q.2 = q.1} :=
      (measurable_fst.prodMk (hFp_m.comp measurable_snd)) (MeasurableSet.diagonal _)
    have hint0 : ∫⁻ z, condDistrib id F_pair P z {h | F_pair h ≠ z} ∂P.map F_pair = 0 := by
      have h1 := Measure.compProd_apply (μ := P.map F_pair) (κ := condDistrib id F_pair P) hdiag.compl
      have hpre : (fun h => (F_pair h, h)) ⁻¹' {q : (Window × (ℕ → ℝ) × Window × Window) × HField | F_pair q.2 = q.1}ᶜ = ∅ := by ext h; simp
      have h0 : ((P.map F_pair) ⊗ₘ condDistrib id F_pair P) {q | F_pair q.2 = q.1}ᶜ = 0 := by
        rw [← hcomp_p, Measure.map_apply (hFp_m.prodMk measurable_id) hdiag.compl, hpre, measure_empty]
      rwa [h1] at h0
    exact ((lintegral_eq_zero_iff (Measure.measurable_measure_prodMk_left hdiag.compl)).1 hint0).mono
      fun z hz => ae_iff.2 (by simpa using hz)
  have hker_harm_p : ∀ᵐ z ∂P.map F_pair, ∀ᵐ h ∂condDistrib id F_pair P z, HarmonicDist (M_u h) (points (A_u h)) :=
    (ae_condDistrib_of_ae hFp_m.aemeasurable (measurableSet_toMeasurable P _).compl
      (measure_eq_zero_iff_ae_notMem.1 (by rw [measure_toMeasurable]; exact ae_iff.1 hLM_u.2.2.2.1))).mono
      fun z hz => hz.mono fun h hh => by by_contra hn; exact hh (subset_toMeasurable P _ hn)
  have hker_sub_p : ∀ᵐ z ∂P.map F_pair, z.1 ≤ hWin := AeFactor.ae_map_of_ae hFp_m (ae_of_all _ hAu_sub)
  -- For every countable `s : GoodS` and every `c : CoordJ` (`φ := testIncl (ratFinWin s.1) hWin (comb (ratFinWin s.1) c)`),
  -- disintegrate `hchar_pair φ` to get the exact characteristic function identity on `{z | ratFinWin s.1 ≤ z.1}`!
  have hchar_comb : ∀ (s : GoodS) (c : CoordJ),
      let φ : Test hWin := testIncl (ratFinWin s.1) hWin (comb (ratFinWin s.1) c)
      ∀ᵐ z ∂P.map F_pair, ratFinWin s.1 ≤ z.1 →
        ∫ h, cis ((h - M_u h) φ) ∂condDistrib id F_pair P z =
          ((Real.exp (-(1 / 2) * zeroGFFTestCov (points z.1) φ φ) : ℝ) : ℂ) := by
    intro s c φ
    let S_le : Set (Window × (ℕ → ℝ) × Window × Window) := {z | ratFinWin s.1 ≤ z.1}
    have hSle_m : MeasurableSet S_le := by
      have heq : S_le = ⋂ k ∈ s.1, {z | (ratBallOpen k \ points z.1).Nonempty}ᶜ := by
        ext z; simp only [S_le, mem_setOf_eq, mem_iInter, mem_compl_iff, Set.not_nonempty_iff_eq_empty, diff_eq_empty]
        change points (ratFinWin s.1) ⊆ points z.1 ↔ _
        rw [points_ratFinWin, iUnion₂_subset_iff]
      rw [heq]; exact MeasurableSet.biInter (to_countable _) fun k _ =>
        (measurable_fst (MeasurableSpace.measurableSet_generateFrom ⟨_, Metric.isOpen_ball, rfl⟩)).compl
    have hφ_sub : ∀ z ∈ S_le, tsupport (φ : ℂ → ℝ) ⊆ points z.1 := fun z hz => by
      have hts : tsupport (φ : ℂ → ℝ) = tsupport (comb (ratFinWin s.1) c : ℂ → ℝ) := by
        congr 1; funext w; exact coe_testIncl s.2 _ w
      rw [hts]; exact (comb (ratFinWin s.1) c).tsupport_subset.trans hz
    let f_L (z : Window × (ℕ → ℝ) × Window × Window) : ℂ :=
      S_le.indicator (fun z' => ∫ h, cis ((h - M_u h) φ) ∂condDistrib id F_pair P z') z
    let f_R (z : Window × (ℕ → ℝ) × Window × Window) : ℂ :=
      S_le.indicator (fun z' => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points z'.1) φ φ) : ℝ) : ℂ)) z
    have hfL_int : Integrable f_L (P.map F_pair) := by
      have hm1 : Measurable (fun z => ∫ h, cis ((h - M_u h) φ) ∂condDistrib id F_pair P z) :=
        StronglyMeasurable.integral_kernel_prod_right
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
            (((measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hMu_m)).comp measurable_snd)).stronglyMeasurable |>.measurable
      exact Integrable.of_bound (hm1.indicator hSle_m).aestronglyMeasurable 1 (ae_of_all _ fun z => by
        by_cases hz : z ∈ S_le
        · simp only [f_L, indicator_of_mem hz]
          calc ‖∫ h, cis ((h - M_u h) φ) ∂condDistrib id F_pair P z‖
              ≤ ∫ h, ‖cis ((h - M_u h) φ)‖ ∂condDistrib id F_pair P z := norm_integral_le_integral_norm _
            _ = 1 := by simp [Complex.norm_exp_ofReal_mul_I]
        · simp [f_L, hz])
    have hfR_int : Integrable f_R (P.map F_pair) := by
      refine Integrable.of_bound ?_ 1 (by
        filter_upwards [hker_sub_p] with z hzH
        by_cases hz : z ∈ S_le
        · simp only [f_R, indicator_of_mem hz, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have hnn : 0 ≤ zeroGFFTestCov (points z.1) φ φ :=
            zeroGFFTestCov_self_nonneg (zbAdmissible_mono hzH hH_adm) ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ_sub z hz⟩
          linarith
        · simp [f_R, hz])
      have hm_n : ∀ n, Measurable (fun z : Window × (ℕ → ℝ) × Window × Window =>
          S_le.indicator (fun z' => ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (ratExhaust n z'.1)) φ φ) : ℝ) : ℂ)) z) := fun n =>
        (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_of_countable (fun S : Finset ℕ => zeroGFFTestCov (points (ratFinWin S)) φ φ)).comp
            ((measurable_ratExhaustIdx n).comp measurable_fst))))).indicator hSle_m
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm_n n).aestronglyMeasurable) (by
        filter_upwards [hker_sub_p] with z hzH
        by_cases hz : z ∈ S_le
        · simp only [f_R, indicator_of_mem hz]
          obtain ⟨T, hT⟩ := φ.hasCompactSupport.elim_finite_subcover (fun n => points (ratExhaust n z.1))
            (fun n => (ratExhaust n z.1).isOpen) (iUnion_ratExhaust z.1 ▸ hφ_sub z hz)
          let N := T.sup id
          have hφN : tsupport (φ : ℂ → ℝ) ⊆ points (ratExhaust N z.1) := fun w hw => by
            obtain ⟨n, hnT, hwn⟩ := mem_iUnion₂.1 (hT hw); exact ratExhaust_mono z.1 (Finset.le_sup (f := id) hnT) hwn
          have hlim := tendsto_zeroGFFTestCov_exhaustion hzH
            (fun a b hab => ratExhaust_mono z.1 (Nat.add_le_add_right hab N))
            (fun j => ratExhaust_le (j + N) z.1) (by
              ext w; simp only [mem_iUnion]; constructor
              · rintro ⟨j, hj⟩; exact ratExhaust_le (j + N) z.1 hj
              · intro hw; rw [← iUnion_ratExhaust z.1] at hw; obtain ⟨m', hm'⟩ := mem_iUnion.1 hw
                exact ⟨m', ratExhaust_mono z.1 (Nat.le_add_right m' N) hm'⟩) (by simpa using hφN)
          exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp
            ((tendsto_add_atTop_iff_nat N).1 hlim)
        · simp [f_R, hz, tendsto_const_nhds])
    have hae_eq := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := P.map F_pair) hfL_int hfR_int
      fun A hAm _ => by
        have hL_set : ∫ z in A, f_L z ∂P.map F_pair =
            ∫ h in {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h)} ∩ F_pair ⁻¹' (A ∩ S_le), cis ((h - M_u h) φ) ∂P := by
          have hpre_eq : {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h)} ∩ F_pair ⁻¹' (A ∩ S_le) = F_pair ⁻¹' (A ∩ S_le) := by
            ext h; simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, and_iff_right_iff_imp]
            intro hh; exact hφ_sub (F_pair h) hh.2
          rw [hpre_eq, ← integral_indicator (hFp_m (hAm.inter hSle_m)), ← setIntegral_indicator hAm]
          let F_p : (Window × (ℕ → ℝ) × Window × Window) × HField → ℂ :=
            ((A ∩ S_le) ×ˢ univ).indicator fun p => cis ((p.2 - M_u p.2) φ)
          have hFp_int : Integrable F_p ((P.map F_pair) ⊗ₘ condDistrib id F_pair P) :=
            Integrable.of_bound
              ((((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
                (((measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hMu_m)).comp measurable_snd)).indicator
                ((hAm.inter hSle_m).prod MeasurableSet.univ))).aestronglyMeasurable 1
              (ae_of_all _ fun p => by by_cases hp : p ∈ (A ∩ S_le) ×ˢ univ <;> simp [F_p, hp, Complex.norm_exp_ofReal_mul_I])
          have h1 := Measure.integral_compProd hFp_int
          rw [← hcomp_p, integral_map (hFp_m.prodMk measurable_id).aemeasurable
            (hcomp_p ▸ hFp_int.aestronglyMeasurable)] at h1
          have hL1 : (∫ h, F_p (F_pair h, h) ∂P) = ∫ h, (F_pair ⁻¹' (A ∩ S_le)).indicator (fun h => cis ((h - M_u h) φ)) h ∂P :=
            integral_congr_ae (ae_of_all _ fun h => by by_cases hh : F_pair h ∈ A ∩ S_le <;> simp [F_p, hh])
          have hR1 : (∫ z, ∫ h, F_p (z, h) ∂condDistrib id F_pair P z ∂P.map F_pair) = ∫ z, A.indicator f_L z ∂P.map F_pair :=
            integral_congr_ae (ae_of_all _ fun z => by by_cases hA : z ∈ A <;> by_cases hS : z ∈ S_le <;> simp [F_p, f_L, hA, hS])
          rw [← hL1, ← hR1, h1]
        have hR_set : ∫ z in A, f_R z ∂P.map F_pair =
            ∫ h in {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h)} ∩ F_pair ⁻¹' (A ∩ S_le),
              ((Real.exp (-(1 / 2) * zeroGFFTestCov (points (A_u h)) φ φ) : ℝ) : ℂ) ∂P := by
          have hpre_eq : {h | tsupport (φ : ℂ → ℝ) ⊆ points (A_u h)} ∩ F_pair ⁻¹' (A ∩ S_le) = F_pair ⁻¹' (A ∩ S_le) := by
            ext h; simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, and_iff_right_iff_imp]
            intro hh; exact hφ_sub (F_pair h) hh.2
          rw [hpre_eq, ← integral_indicator (hFp_m (hAm.inter hSle_m)), ← setIntegral_indicator hAm,
            ← integral_map hFp_m.aemeasurable (hfR_int.indicator hAm).aestronglyMeasurable]
          refine integral_congr_ae (ae_of_all _ fun h => ?_)
          by_cases hA : F_pair h ∈ A <;> by_cases hS : F_pair h ∈ S_le <;> simp [f_R, hA, hS, F_pair]
        rw [hL_set, hR_set]
        exact hchar_pair φ (A ∩ S_le) (hAm.inter hSle_m)
    filter_upwards [hae_eq] with z hz hzle
    simpa only [f_L, f_R, indicator_of_mem hzle] using hz
  -- Combine `hchar_comb` over countable `s : GoodS, c : CoordJ` and finish via `map_restrictField_eq_gffLaw`!
  filter_upwards [hker_Fp, hker_harm_p, hker_sub_p,
    ae_all_iff.2 fun s : GoodS => ae_all_iff.2 fun c : CoordJ => hchar_comb s c]
    with z hFz hharmz hzH hchar_all
  -- Pick one sample `h₀` on fiber `z` with `F_pair h₀ = z` and `HarmonicDist (M_u h₀) (points z.1)`!
  obtain ⟨h₀, hFh₀, hharm₀⟩ := (hFz.and hharmz).exists
  have hAu0 : A_u h₀ = z.1 := congrArg Prod.fst hFh₀
  let m_z : ℂ → ℝ := hvalue (M_u h₀)
  have hmz_harm : Harmonic (points z.1) m_z := by
    rw [hAu0] at hharm₀
    obtain ⟨g₀, hg₀, hM₀⟩ := hharm₀
    have heq : EqOn m_z g₀ (points z.1) := fun w hw => N26_2.hvalue_eq z.1.isOpen hzH ⟨g₀, hg₀, hM₀⟩ hw
    exact fun w hw => (hg₀ w hw).congr (Filter.eventually_of_mem (z.1.isOpen.mem_nhds hw) fun u hu => heq hu)
  -- Every `h` on fiber `z` with `F_pair h = z` and `HarmonicDist (M_u h) (points z.1)` has `EqOn (hvalue (M_u h)) m_z (points z.1)`
  -- because both harmonic functions agree at every rational center `(ratBallEnum k).1` with `ratBallClosed k ⊆ points z.1`!
  have hmz_ae : ∀ᵐ h ∂condDistrib id F_pair P z, EqOn (hvalue (M_u h)) m_z (points z.1) := by
    filter_upwards [hFz, hharmz] with h hFh hhm
    have hAu_h : A_u h = z.1 := congrArg Prod.fst hFh
    have hcode_eq : harmCodeOf z.1 (M_u h) = harmCodeOf z.1 (M_u h₀) := by
      have h1 := congrArg (fun q => q.2.1) hFh; have h2 := congrArg (fun q => q.2.1) hFh₀
      rw [hAu_h] at h1; rw [hAu0] at h2; exact h1.trans h2.symm
    have hhm_harm : Harmonic (points z.1) (hvalue (M_u h)) := by
      rw [hAu_h] at hhm
      obtain ⟨g_h, hg_h, hMh⟩ := hhm
      have heq := fun w hw => N26_2.hvalue_eq z.1.isOpen hzH ⟨g_h, hg_h, hMh⟩ hw
      exact fun w hw => (hg_h w hw).congr (Filter.eventually_of_mem (z.1.isOpen.mem_nhds hw) fun u hu => heq hu)
    intro w hw
    -- By continuity of `hvalue (M_u h)` and `m_z` on `points z.1`, prove equality at rational centers near `w`!
    have hrat_eq : ∀ k : ℕ, ratBallClosed k ⊆ points z.1 → hvalue (M_u h) (ratBallEnum k).1 = m_z (ratBallEnum k).1 := fun k hk => by
      have hkH : ratBallClosed k ⊆ H := hk.trans hzH
      have hM_eval : ∀ (M : HField), HarmonicDist M (points z.1) → M (ratBumpH k) = hvalue M (ratBallEnum k).1 := fun M hHM => by
        obtain ⟨gM, hgM, hgMe⟩ := hHM
        have hvalM : EqOn (hvalue M) gM (points z.1) := fun u hu => N26_2.hvalue_eq z.1.isOpen hzH ⟨gM, hgM, hgMe⟩ hu
        rw [hgMe (ratBumpH k) ((tsupport_ratBumpH_subset k).trans hk), hvalM (hk (Metric.mem_closedBall_self (ratBallEnum_rad_pos k).le))]
        simp only [ratBumpH, dif_pos hkH]
        exact HarmLoc.integral_mul_unitBump z.1.isOpen hgM (half_pos (ratBallEnum_rad_pos k))
          ((Metric.closedBall_subset_closedBall (by linarith [ratBallEnum_rad_pos k])).trans hk)
      have h1 := congrFun hcode_eq k
      simp only [harmCodeOf, if_pos hk] at h1
      rw [← hM_eval (M_u h) (hAu_h ▸ hhm), h1, hM_eval (M_u h₀) (hAu0 ▸ hharm₀)]
    -- Density of rational centers in `points z.1`:
    have hc1 : ContinuousAt (hvalue (M_u h)) w := (N25_2.continuousOn_of_harmonic hhm_harm).continuousAt (z.1.isOpen.mem_nhds hw)
    have hc2 : ContinuousAt m_z w := (N25_2.continuousOn_of_harmonic hmz_harm).continuousAt (z.1.isOpen.mem_nhds hw)
    by_contra hne
    have hpos : 0 < dist (hvalue (M_u h) w) (m_z w) := dist_pos.2 hne
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hc1 (dist (hvalue (M_u h) w) (m_z w) / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hc2 (dist (hvalue (M_u h) w) (m_z w) / 3) (by positivity)
    obtain ⟨δ₃, hδ₃, h3⟩ := Metric.isOpen_iff.1 z.1.isOpen w hw
    let δ := min (min δ₁ δ₂) δ₃
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show w.re - δ / 8 < w.re by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show w.im - δ / 8 < w.im by linarith)
    obtain ⟨r, hra, hrb⟩ := exists_rat_btwn (show δ / 8 < δ / 4 by linarith)
    have hr_pos : (0 : ℚ) < r := by exact_mod_cast lt_trans (by positivity) hra
    let k := Denumerable.eqv (ℚ × ℚ × {r : ℚ // 0 < r}) (q₁, q₂, ⟨r, hr_pos⟩)
    have hk_eq : ratBallEnum k = ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I, (r : ℝ)) := by simp [ratBallEnum, k]
    have hdist_kw : dist (ratBallEnum k).1 w < δ / 4 := by
      rw [hk_eq, dist_eq_norm]
      have hsub : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - w =
          (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
      rw [hsub]
      calc ‖(((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖
          ≤ |(q₁ : ℝ) - w.re| + |(q₂ : ℝ) - w.im| := (norm_add_le _ _).trans (by simp)
        _ < δ / 8 + δ / 8 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
        _ = δ / 4 := by ring
    have hcb_sub : ratBallClosed k ⊆ points z.1 := fun u hu => h3 (Metric.mem_ball.2 (by
      calc dist u w ≤ dist u (ratBallEnum k).1 + dist (ratBallEnum k).1 w := dist_triangle _ _ _
        _ < (r : ℝ) + δ / 4 := add_lt_add_of_le_of_lt (by simpa [ratBallClosed, hk_eq] using Metric.mem_closedBall.1 hu) hdist_kw
        _ < δ / 4 + δ / 4 := add_lt_add_right hrb _
        _ < δ₃ := by linarith [(min_le_right (min δ₁ δ₂) δ₃ : δ ≤ δ₃)]))
    have heq_k := hrat_eq k hcb_sub
    have hd1 := h1 (hdist_kw.trans (by linarith [(min_le_left δ₁ δ₂).trans' (min_le_left _ _ : δ ≤ min δ₁ δ₂)]))
    have hd2 := h2 (hdist_kw.trans (by linarith [(min_le_right δ₁ δ₂).trans' (min_le_left _ _ : δ ≤ min δ₁ δ₂)]))
    linarith [dist_triangle (hvalue (M_u h) w) (hvalue (M_u h) (ratBallEnum k).1) (m_z w),
      dist_comm (hvalue (M_u h) (ratBallEnum k).1) (hvalue (M_u h) w), heq_k]
  -- Finish via `map_restrictField_eq_gffLaw`!
  refine ⟨m_z, hmz_harm, hmz_ae, map_restrictField_eq_gffLaw hzH (zbAdmissible_mono hzH hH_adm) hmz_harm fun φ_z => ?_⟩
  -- Every `φ_z : Test z.1` has `tsupport φ_z ⊆ points (ratExhaust N z.1)` for some `N`, and on `U := ratExhaust N z.1`,
  -- `φ_z` is a limit of `comb U c` in `TestOn U` (or directly: `hchar_all` on `s := ⟨ratExhaustIdx N z.1, ...⟩`
  -- gives the exact characteristic function for ALL `comb U c`, and since `IsZeroBoundaryGFF` is determined by
  -- `comb U c`, `φ_z` is approximated in `TestOn U` — even simpler: use `hchar_comb` directly for ANY `φ_z`
  -- by `N25_2.isZeroBoundaryGFF_of_comb` or `distGen`!).
  -- Specifically, `φ_z` lies in `TestOn U` where `U = ratExhaust N z.1`, and `comb U c` is dense in `TestOn U`
  -- in the `TestFunction` topology (`LQGMetric.exists_tendsto_comb`!), so both sides of `hchar_all s c`
  -- pass to the limit `comb U (c n) → φ_z` by Bounded Convergence!
  obtain ⟨T, hT⟩ := φ_z.hasCompactSupport.elim_finite_subcover (fun n => points (ratExhaust n z.1))
    (fun n => (ratExhaust n z.1).isOpen) (iUnion_ratExhaust z.1 ▸ φ_z.tsupport_subset)
  let N := T.sup id
  have hφN : tsupport (φ_z : ℂ → ℝ) ⊆ points (ratExhaust N z.1) := fun w hw => by
    obtain ⟨n, hnT, hwn⟩ := mem_iUnion₂.1 (hT hw); exact ratExhaust_mono z.1 (Finset.le_sup (f := id) hnT) hwn
  let s : GoodS := ⟨ratExhaustIdx N z.1, (ratExhaust_le N z.1).trans hzH⟩
  let φ_U : TestOn (ratFinWin s.1) := ⟨φ_z, φ_z.contDiff, φ_z.hasCompactSupport, hφN⟩
  have hchar_c : ∀ c : CoordJ,
      ∫ h, cis (restrictField z.1 h (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c))) ∂condDistrib id F_pair P z =
        charGaussian (∫ w, m_z w * (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c)) w)
          (greenCov (points z.1) (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c))
            (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c))) := fun c => by
    let φ_H : Test hWin := testIncl (ratFinWin s.1) hWin (comb (ratFinWin s.1) c)
    have h1 := hchar_all s c (ratExhaust_le N z.1)
    have hM_eq : ∀ᵐ h ∂condDistrib id F_pair P z,
        restrictField z.1 h (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c)) =
          (h - M_u h) φ_H + ∫ w, m_z w * (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c)) w := by
      filter_upwards [hFz, hharmz, hmz_ae] with h hFh hhm hmzeq
      have hAu_h : A_u h = z.1 := congrArg Prod.fst hFh
      rw [hAu_h] at hhm
      obtain ⟨g_h, hg_h, hMh⟩ := hhm
      have hval_eq : EqOn (hvalue (M_u h)) g_h (points z.1) := fun w hw => N26_2.hvalue_eq z.1.isOpen hzH ⟨g_h, hg_h, hMh⟩ hw
      have hMφ : M_u h φ_H = ∫ w, m_z w * (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c)) w := by
        have hts : tsupport (φ_H : ℂ → ℝ) ⊆ points z.1 := by
          have : tsupport (φ_H : ℂ → ℝ) = tsupport (comb (ratFinWin s.1) c : ℂ → ℝ) := by
            congr 1; funext w; exact coe_testIncl s.2 _ w
          rw [this]; exact (comb (ratFinWin s.1) c).tsupport_subset.trans (ratExhaust_le N z.1)
        rw [hMh φ_H hts]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        by_cases hw : w ∈ points z.1
        · rw [← hval_eq hw, hmzeq hw, coe_testIncl s.2, coe_testIncl (ratExhaust_le N z.1)]
        · have h0 : φ_H w = 0 := image_eq_zero_of_notMem_tsupport fun hm' => hw (hts hm')
          have h0' : (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c)) w = 0 := by
            rwa [coe_testIncl (ratExhaust_le N z.1), ← coe_testIncl s.2]
          simp [h0, h0']
      have hres_eq : restrictField z.1 h (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c)) = h φ_H := by
        rw [N25_2.restrictField_eq hzH, restrictDist_apply, testIncl_testIncl (ratExhaust_le N z.1)]
      rw [hres_eq, ContinuousLinearMap.sub_apply, hMφ]; ring
    rw [integral_congr_ae (hM_eq.mono fun h hh => by rw [hh, cis, Complex.ofReal_add, add_mul, Complex.exp_add]),
      integral_mul_const, h1]
    unfold charGaussian cis greenCov
    rw [mul_comm, ← Complex.exp_add]
    congr 1
    have hcov_eq : zeroGFFTestCov (points z.1) φ_H φ_H =
        zeroGFFTestCov (points z.1) (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c))
          (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) c)) := by
      congr 1 <;> funext w <;> rw [coe_testIncl s.2, coe_testIncl (ratExhaust_le N z.1)]
    rw [hcov_eq, Complex.ofReal_exp]
    -- `Complex.exp (a) * Complex.exp (b) = Complex.exp (a + b)`!
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  -- Approximate `φ_U` by a sequence `comb (ratFinWin s.1) (c_seq n)` via `dense_combSub` (`RandomDistVersion`)!
  obtain ⟨k_ex, hk_ex⟩ := exists_exhaustK_superset (ratFinWin s.1) φ_U.hasCompactSupport.isCompact φ_U.tsupport_subset
  set ψ_K := mkT (ratFinWin s.1) φ_U hk_ex
  have hψφ_U : iotaK (ratFinWin s.1) k_ex ψ_K = φ_U := by ext; rfl
  obtain ⟨s_seq, hs_seq, hlim_K⟩ := mem_closure_iff_seq_limit.1
    (show ψ_K ∈ closure (combSub (ratFinWin s.1) k_ex : Set _) by rw [(dense_combSub (ratFinWin s.1) k_ex).closure_eq]; trivial)
  choose c_seq hc_seq using hs_seq
  have hc_lim : Tendsto (fun n => comb (ratFinWin s.1) (c_seq n)) atTop (𝓝 φ_U) := by
    have h1 : Tendsto (fun n => iotaK (ratFinWin s.1) k_ex (s_seq n)) atTop (𝓝 φ_U) := by
      rw [← hψφ_U]; exact ((iotaK (ratFinWin s.1) k_ex).continuous.tendsto ψ_K).comp hlim_K
    exact h1.congr fun n => hc_seq n
  have hc_z : Tendsto (fun n => testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) (c_seq n))) atTop (𝓝 φ_z) := by
    have h1 := (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := ratFinWin s.1) (Ω₂ := z.1)).continuous.tendsto φ_U |>.comp hc_lim
    have heq_φ : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := ratFinWin s.1) (Ω₂ := z.1) φ_U = φ_z := by
      ext w; exact coe_testIncl (ratExhaust_le N z.1) φ_U w
    rwa [heq_φ] at h1
  have hLHS_lim : Tendsto (fun n => ∫ h, cis (restrictField z.1 h (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) (c_seq n))))
        ∂condDistrib id F_pair P z) atTop (𝓝 (∫ h, cis (restrictField z.1 h φ_z) ∂condDistrib id F_pair P z)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
        ((measurable_distOn_apply _).comp (N25_2.measurable_restrictField hzH))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => ae_of_all _ fun h => by rw [show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _])
      (ae_of_all _ fun h =>
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp
          ((restrictField z.1 h).continuous.tendsto φ_z |>.comp hc_z))
  have hRHS_lim : Tendsto (fun n => charGaussian (∫ w, m_z w * (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) (c_seq n))) w)
        (greenCov (points z.1) (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) (c_seq n)))
          (testIncl (ratFinWin s.1) z.1 (comb (ratFinWin s.1) (c_seq n))))) atTop
      (𝓝 (charGaussian (∫ w, m_z w * φ_z w) (greenCov (points z.1) φ_z φ_z))) := by
    have hW_adm : ZBAdmissible z.1 := zbAdmissible_mono hzH hH_adm
    have hm_loc_z : LocallyIntegrableOn m_z (points z.1) :=
      (N25_2.continuousOn_of_harmonic hmz_harm).locallyIntegrableOn z.1.isOpen.measurableSet
    haveI : IsProbabilityMeasure (gffLaw z.1 m_z) := N25_2.isProbabilityMeasure_gffLaw hW_adm hm_loc_z
    have hZ_gff := N25_2.isZeroBoundaryGFF_gffLaw hW_adm hm_loc_z
    have hchar_gff : ∀ χ : Test z.1,
        ∫ T, cis (T χ) ∂gffLaw z.1 m_z = charGaussian (∫ w, m_z w * χ w) (greenCov (points z.1) χ χ) := fun χ => by
      have hT_eq : ∀ T : Fld z.1, T χ = (T - regular z.1 m_z) χ + ∫ w, m_z w * χ w := fun T => by
        rw [ContinuousLinearMap.sub_apply, N25_2.regular_apply hm_loc_z]; ring
      have hlaw : (gffLaw z.1 m_z).map (fun T => (T - regular z.1 m_z) χ) =
          gaussianReal 0 (zeroGFFTestCov (points z.1) χ χ).toNNReal := by
        obtain ⟨μ₀, v₀, hgv⟩ := hZ_gff.gaussian χ
        have hmean : μ₀ = 0 := by
          have h1 := hZ_gff.centered χ
          rw [← integral_map ((measurable_distOn_apply χ).comp hZ_gff.measurable).aemeasurable aestronglyMeasurable_id,
            hgv, integral_id_gaussianReal] at h1
          exact h1.symm
        have hvar : (v₀ : ℝ) = zeroGFFTestCov (points z.1) χ χ := by
          have h1 := hZ_gff.covariance_eq χ χ
          rw [zeroGFFTestCov_indicator z.1 χ.continuous χ.hasCompactSupport χ.tsupport_subset
            χ.continuous χ.hasCompactSupport χ.tsupport_subset] at h1
          have h2 : cov[fun T => (T - regular z.1 m_z) χ, fun T => (T - regular z.1 m_z) χ; gffLaw z.1 m_z] = (v₀ : ℝ) := by
            rw [covariance_self ((measurable_distOn_apply χ).comp hZ_gff.measurable).aemeasurable,
              ← variance_id_map ((measurable_distOn_apply χ).comp hZ_gff.measurable).aemeasurable,
              hgv, variance_id_gaussianReal]
          exact h2.symm.trans h1
        have hnn : 0 ≤ zeroGFFTestCov (points z.1) χ χ := hvar ▸ v₀.2
        rwa [hmean, show v₀ = (zeroGFFTestCov (points z.1) χ χ).toNNReal from Subtype.ext (by rw [Real.coe_toNNReal _ hnn, hvar])] at hgv
      have h1 := congrFun (congrArg charFun hlaw) (1 : ℝ)
      rw [charFun_apply_real, integral_map ((measurable_distOn_apply χ).comp hZ_gff.measurable).aemeasurable
        (by fun_prop), charFun_gaussianReal] at h1
      have hnn : 0 ≤ zeroGFFTestCov (points z.1) χ χ := zeroGFFTestCov_self_nonneg hW_adm χ
      simp_rw [hT_eq, cis, Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [integral_mul_const]
      have h1' : ∫ T, Complex.exp (((T - regular z.1 m_z) χ : ℂ) * Complex.I) ∂gffLaw z.1 m_z =
          Complex.exp (-(1 / 2 : ℂ) * (zeroGFFTestCov (points z.1) χ χ : ℂ)) := by
        simpa only [one_mul, Real.coe_toNNReal _ hnn, Complex.ofReal_zero, zero_mul, zero_sub,
          one_pow, mul_one, neg_mul] using h1
      rw [h1', mul_comm, ← Complex.exp_add]
      unfold charGaussian greenCov
      congr 1; push_cast; ring
    simp_rw [← hchar_gff]
    exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
        (measurable_distOn_apply _)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => ae_of_all _ fun T => by rw [show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _])
      (ae_of_all _ fun T =>
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp
          (T.continuous.tendsto φ_z |>.comp hc_z))
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n => (hchar_c (c_seq n)).symm)

end IGBlueprint.Lib.N27_4
