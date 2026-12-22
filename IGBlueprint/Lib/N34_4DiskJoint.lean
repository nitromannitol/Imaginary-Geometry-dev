import IGBlueprint.Lib.N34_4JointMeas
import IGBlueprint.Lib.N34_4MovingGauss
import IGBlueprint.Lib.N34_4PushCov
import IGBlueprint.Lib.N34_4DiskFactorSums
import IGBlueprint.Lib.N34_4NoiseSplit
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N30_2KnownMean
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Node 34.4, `bandNoise`: the joint characteristic function on the disk

`disk_joint`: given the walls, a test in the disk lens has the plain characteristic function
up to the phase of a mean which is a measurable function of the walls, also jointly with the
field off the disk. The test is pushed to the window of the lens, where the factorization of
the plane field is known for fixed tests; the walls are sorted by the compacts that hold the
pushed test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical Distributions
open TopologicalSpace (Opens Compacts)

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC
open IGBlueprint.Lib.N34_3 (rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

local instance (K : Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := borel _
local instance (K : Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := ⟨rfl⟩

local instance : BorelSpace IGBlueprint.Sph := ⟨rfl⟩

/-- The decoding of the points of a lens chart is measurable. -/
private theorem measurable_unpack_chart : Measurable IGBlueprint.unpack := by
  have hp : Continuous packed := by
    unfold packed squeeze pt
    exact OnePoint.continuous_coe.comp (by fun_prop)
  have hinj : Injective packed := IGBlueprint.Lib.N34_3.packed_injective
  have he : MeasurableEmbedding packed := hp.measurableEmbedding hinj
  have h : IGBlueprint.unpack
      = extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hinj.extend_apply, IGBlueprint.Lib.N34_3.unpack_packed]
      rfl
    · rw [extend_apply' _ _ _ hx]
      unfold IGBlueprint.unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

/-- A disk lens chosen on a contour whose disks are mapped injectively is a lens, and the
exponential is injective on its domain. -/
theorem rightLens_good (k : ℝ) (z w : ℂ) (L R : Ω → Ray) (x : Ω) (c : Contour)
    (hg : c.onDisks k (wallData L R x) z .right)
    (hw : w ∈ points (c.openSide z .right)) :
    (rightLens k z w L R x).valid ∧
      InjOn (fun u => Complex.exp u + z) (points (rightLens k z w L R x).dom) := by
  set V := points (c.openSide z .right) with hV
  obtain ⟨l, hl, hs, hwin⟩ := hg.2.1 (connectedComponentIn V w) ⟨w, hw, rfl⟩
  have hmem : w ∈ points (l.window z) := by
    rw [hwin]
    exact mem_connectedComponentIn hw
  have hphys : w - z ∈ l.physical := by
    have h1 : w ∈ (fun x => x + z) '' l.physical := interior_subset hmem
    obtain ⟨u, hu, rfl⟩ := h1
    simpa using hu
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w - z ∈ l.physical :=
    ⟨l, hl, hs, hphys⟩
  have hspec : (rightLens k z w L R x).atWalls k (wallData L R x) .right :=
    (Classical.epsilon_spec hex).1
  have hinc := hspec.1
  refine ⟨hinc.1, ?_⟩
  obtain ⟨y, -, hU⟩ := hinc.2.1
  refine hg.1.injOn.mono ?_
  rw [hU]
  exact connectedComponentIn_subset _ _

/-- The characteristic function of the plain field of the disk. -/
theorem plain_char (K : ℝ) (φ : HTest) :
    ∫ g, cis (g φ) ∂(plainHeights K).law
      = charGaussian (IGBlueprint.regular hWin (plainHeights K).mean φ)
          (greenCov (points hWin) φ φ) := by
  have valid : (plainHeights K).valid := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa [plainHeights] using hy
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      have hz' : z < 0 := hz
      simp [plainHeights, hz', h]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
      simp [plainHeights, hz', not_lt.2 h.le]
  have hm := N42_1WordField.steps_mean_spec valid
  have hloc : LocallyIntegrableOn (plainHeights K).mean (points hWin) :=
    hm.1.continuousOn.locallyIntegrableOn hWin.isOpen.measurableSet
  have hZ : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl
  rw [IGBlueprint.Lib.N25_2.regular_apply hloc]
  exact IGBlueprint.Lib.N27_4.integral_cis_gffLaw hZ hloc φ

/-- A field read at a test which depends measurably on a parameter. -/
theorem measurable_eval_planeTest {W : Type} [MeasurableSpace W] (K : Compacts ℂ)
    (N : W → PlaneField) (hN : Measurable N) (τ : W → 𝓓^{⊤}_{K}(ℂ, ℝ)) (hτ : Measurable τ) :
    Measurable fun d => N d (planeTest K (τ d)) := by
  have h : Measurable
      (Function.uncurry fun (p : 𝓓^{⊤}_{K}(ℂ, ℝ)) (d : W) => N d (planeTest K p)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun d => (N d).continuous.comp (TestFunction.continuous_ofSupportedIn (subset_univ _)))
      (fun p => (LQGMetric.measurable_distOn_apply (planeTest K p)).comp hN)
  exact h.comp (hτ.prodMk measurable_id)

/-- The window of a lens is the translated exponential image of its domain. -/
theorem points_window_lens (l : Lens) (z : ℂ) :
    points (l.window z) = (fun x => x + z) '' (Complex.exp '' points l.dom) :=
  ((Homeomorph.addRight z).isOpenMap _
    (Complex.isOpenMap_exp _ l.dom.isOpen)).interior_eq

/-- **The joint characteristic function on the disk.** -/
theorem disk_joint (k : ℝ) (hk : flowing k) (P : Measure Ω) [IsProbabilityMeasure P]
    (z w : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hl : ordinarySample P (.plane (period k)) k z (π / 2) h L)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (hb : Recovers (rightEvent k P z h w) (wallData L R)
      (fun x => (rightLens k z w L R x).chartCode))
    (hdisj : ∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
      (points ((ordinaryContour k (h x)).openSide z .right))) :
    DiskJointAt k P z h L R w := by
  set J := rightEvent k P z h w with hJdef
  set F := wallData L R with hFdef
  set u : Ω → PlaneField := wallSection k L h with hudef
  have hJP : J ≪ P := by
    rw [hJdef]
    exact Measure.restrict_le_self.absolutelyContinuous
  have hJfin : IsFiniteMeasure J := by
    rw [hJdef]
    unfold rightEvent
    infer_instance
  have hF : AEMeasurable F J := hb.1
  have hh : AEMeasurable u P := aemeasurable_wallSection k (π / 2) P z h L hk hl
  have huJ : AEMeasurable u J := hh.mono_ac hJP
  obtain ⟨M0, hM0, hMk, key⟩ := disk_factor_sums k P z w h L R hh hg hs hb hdisj
  have hM0J : AEMeasurable M0 J := hM0.mono_ac hJP
  obtain ⟨δ', hδ', hδae'⟩ := exists_offWindow k z w L R u hb
  have hpair := aemeasurable_walls_offDisk k P z w h L R hh hF ⟨δ', hδ', hδae'⟩
  -- the event
  have hwJ : ∀ᵐ x ∂J, w ∈ points ((ordinaryContour k (h x)).openSide z .right) := by
    obtain ⟨hFP, g, hgm, hgae⟩ := hs.1 Side.right
    rw [hJdef]
    unfold rightEvent
    have hn : NullMeasurableSet
        {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} P := by
      have hm : MeasurableSet (g ⁻¹' {d : Window | ({w} : Set ℂ) ⊆ points d}) :=
        hgm (measurableSet_window_contains isCompact_singleton)
      refine (hFP.nullMeasurableSet_preimage hm).congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hgae] with x hx
      show ({w} : Set ℂ) ⊆ points (g (F x)) ↔ _
      rw [hx, singleton_subset_iff]
      rfl
    exact ae_restrict_mem₀ hn
  have hgood : ∀ᵐ x ∂J, (rightLens k z w L R x).valid ∧
      InjOn (fun u => Complex.exp u + z) (points (rightLens k z w L R x).dom) := by
    filter_upwards [hwJ, hJP.ae_le hg] with x h1 h2
    exact rightLens_good k z w L R x _ (h2 .right) h1
  -- the chart of the lens, read from the walls
  obtain ⟨-, f, hf, hae⟩ := id hb
  set δ : Walls → Window := fun d => (f d).1 with hδdef
  set Φ : Walls → ℂ → ℂ := fun d y => unpack ((f d).2.1 (pt y)) with hΦdef
  set a : Walls → ℝ := fun d => (f d).2.2 with hadef
  have hδ : Measurable δ := measurable_fst.comp hf
  have ha : Measurable a := measurable_snd.comp (measurable_snd.comp hf)
  have hΦ : ∀ y, Measurable fun d => Φ d y := fun y =>
    measurable_unpack_chart.comp
      ((measurable_pi_apply (pt y)).comp (measurable_fst.comp (measurable_snd.comp hf)))
  have hcode : ∀ᵐ x ∂J, δ (F x) = (rightLens k z w L R x).dom ∧
      EqOn (Φ (F x)) (rightLens k z w L R x).liftMap (closure H \ {0}) ∧
      a (F x) = (rightLens k z w L R x).argument Complex.I := by
    filter_upwards [hae] with x hx
    refine ⟨congrArg Prod.fst hx, fun y hy => ?_, congrArg (fun c => c.2.2) hx⟩
    have hpt : pt y ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨y, hy.1, rfl⟩
    have h2 := congrArg (fun c => c.2.1 (pt y)) hx
    have h3 : (f (F x)).2.1 (pt y) = (rightLens k z w L R x).chart (pt y) :=
      h2.trans (if_pos hpt)
    show unpack ((f (F x)).2.1 (pt y)) = unpack ((rightLens k z w L R x).chart (pt y))
    rw [h3]
  -- the compacts
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  set K : ℕ → Compacts ℂ := fun n =>
    ⟨IGBlueprint.Lib.N2_3.kSet (e n), IGBlueprint.Lib.N2_3.isCompact_kSet (e n)⟩ with hKdef
  set E : HTest → ℕ → Set Walls := fun φ n => pushSet Φ δ z φ (K n) with hEdef
  have hE : ∀ φ n, MeasurableSet (E φ n) := fun φ n =>
    measurableSet_pushSet Φ δ z φ hΦ hδ (K n)
  choose τ hτm hτ using fun (φ : HTest) (n : ℕ) => exists_pushTau Φ z φ hΦ (K n)
  have hcov : ∀ φ, ∀ᵐ x ∂J, ∃ n, F x ∈ E φ n := by
    intro φ
    filter_upwards [hgood, hcode] with x h1 h2
    obtain ⟨s, hs'⟩ := exists_pushSet Φ δ z φ h1.1 h1.2 h2.2.1 h2.1
    obtain ⟨n, hn⟩ := he s
    subst hn
    exact ⟨n, hs'⟩
  have hKwin : ∀ φ n, ∀ᵐ x ∂J, F x ∈ E φ n →
      (K n : Set ℂ) ⊆ points ((rightLens k z w L R x).window z) := by
    intro φ n
    filter_upwards [hcode] with x h2 hx
    rw [points_window_lens, ← h2.1]
    exact hx.2
  -- the pushed test on a part
  have hread : ∀ φ n, ∀ᵐ x ∂J, F x ∈ E φ n → ∀ T : PlaneField,
      (rightLens k z w L R x).unsigned k z T φ
        = T (planeTest (K n) (τ φ n (F x))) + driftRead Φ a k φ (F x) := by
    intro φ n
    filter_upwards [hgood, hcode] with x h1 h2 hx T
    rw [lens_unsigned_apply h1.1 k z h1.2 T φ, driftRead_eq h1.1 h2.2.1 h2.2.2 k φ,
      pushSet_read Φ z φ h1.1 h1.2 h2.2.1 (K n) hx.1 (τ φ n (F x)) (hτ φ n (F x))]
  have hvar : ∀ φ n, ∀ᵐ x ∂J, F x ∈ E φ n →
      greenCov (points ((rightLens k z w L R x).window z))
        (planeTest (K n) (τ φ n (F x))) (planeTest (K n) (τ φ n (F x)))
        = greenCov (points hWin) φ φ := by
    intro φ n
    filter_upwards [hgood, hcode] with x h1 h2 hx
    rw [pushSet_read Φ z φ h1.1 h1.2 h2.2.1 (K n) hx.1 (τ φ n (F x)) (hτ φ n (F x))]
    have hc : ⇑(asTest ⊤ (confPushTest (lens_conformal h1.1 z h1.2) φ))
        = ⇑(confPushTest (lens_conformal h1.1 z h1.2) φ) :=
      IGBlueprint.Lib.N2_3.coe_asTest _ fun _ _ => trivial
    rw [hc]
    exact greenCov_push h1.1 z h1.2 φ
  -- one measurable function for the pairing with the pushed test
  have htot : ∀ (φ : HTest) (d : Walls), ∃ n, d ∈ E φ n ∨ ((∀ m, d ∉ E φ m) ∧ n = 0) := by
    intro φ d
    by_cases h : ∃ n, d ∈ E φ n
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr ⟨fun m hm => h ⟨m, hm⟩, rfl⟩⟩
  set Ξ : HTest → PlaneField × Walls → ℝ := fun φ q =>
    q.1 (planeTest (K (Nat.find (htot φ q.2))) (τ φ (Nat.find (htot φ q.2)) q.2))
      + driftRead Φ a k φ q.2 with hΞdef
  have hΞ : ∀ φ, Measurable (Ξ φ) := by
    intro φ
    exact Measurable.find
      (f := fun n (q : PlaneField × Walls) =>
        q.1 (planeTest (K n) (τ φ n q.2)) + driftRead Φ a k φ q.2)
      (p := fun n (q : PlaneField × Walls) => q.2 ∈ E φ n ∨ ((∀ m, q.2 ∉ E φ m) ∧ n = 0))
      (fun n => (measurable_eval_planeTest (K n) (fun q : PlaneField × Walls => q.1)
          measurable_fst (fun q => τ φ n q.2) ((hτm φ n).comp measurable_snd)).add
        ((measurable_driftRead Φ a hΦ ha k φ).comp measurable_snd))
      (fun n => by
        have h1 : MeasurableSet {d : Walls | d ∈ E φ n ∨ ((∀ m, d ∉ E φ m) ∧ n = 0)} := by
          have h2 : MeasurableSet {d : Walls | ∀ m, d ∉ E φ m} := by
            rw [setOf_forall]
            exact MeasurableSet.iInter fun m => (hE φ m).compl
          exact (hE φ n).union (h2.inter (MeasurableSet.const (n = 0)))
        exact measurable_snd h1)
      (fun q => htot φ q.2)
  have hΞread : ∀ φ, ∀ᵐ x ∂J, ∀ T : PlaneField,
      Ξ φ (T, F x) = (rightLens k z w L R x).unsigned k z T φ := by
    intro φ
    filter_upwards [hcov φ, ae_all_iff.2 (hread φ)] with x h1 h2 T
    have hmem : F x ∈ E φ (Nat.find (htot φ (F x))) := by
      rcases Nat.find_spec (htot φ (F x)) with h | ⟨hno, -⟩
      · exact h
      · exact absurd h1 (not_exists.2 hno)
    exact (h2 _ hmem T).symm
  -- the mean, as a function of the walls
  have hfac : ∀ ψ : Test (⊤ : Window), ∃ g : Walls → ℝ, Measurable g ∧
      ∀ᵐ x ∂J, M0 x ψ = g (F x) := by
    intro ψ
    have hkn : ∀ q : ℚ, Known P (observed F) {x | M0 x ψ < (q : ℝ)} := by
      intro q
      obtain ⟨B, hB, hBae⟩ := hMk {T : PlaneField | T ψ < (q : ℝ)}
        (measurableSet_lt (LQGMetric.measurable_distOn_apply ψ) measurable_const)
      obtain ⟨C, hC, hCae⟩ := IGBlueprint.Lib.N21_3.known_of_readSigma P F hB
      refine ⟨C, hC, ?_⟩
      filter_upwards [hBae, hCae] with x h1 h2
      exact h1.trans h2
    obtain ⟨g, hg1, hgae⟩ := IGBlueprint.Lib.N30_2KnownMean.exists_measurable_of_known_cuts hkn
    obtain ⟨g', hg', hgg⟩ := hg1.exists_eq_measurable_comp
    refine ⟨g', hg', (show ∀ᵐ x ∂J, M0 x ψ = g x from hJP.ae_le hgae).mono fun x hx => ?_⟩
    rw [hx, hgg]
    rfl
  obtain ⟨N, hN, hNae⟩ := exists_field_factor J F M0 hfac
  set m0 : HField := IGBlueprint.regular hWin (plainHeights (dual k)).mean with hm0
  set Y : Ω → HField := fun x => (rightLens k z w L R x).unsigned k z (M0 x) - m0 with hYdef
  have hY : ∀ φ : HTest, ∃ g : Walls → ℝ, Measurable g ∧ ∀ᵐ x ∂J, Y x φ = g (F x) := by
    intro φ
    refine ⟨fun d => Ξ φ (N d, d) - m0 φ,
      ((hΞ φ).comp (hN.prodMk measurable_id)).sub measurable_const, ?_⟩
    filter_upwards [hΞread φ, hNae] with x h1 h2
    show (rightLens k z w L R x).unsigned k z (M0 x) φ - m0 φ = Ξ φ (N (F x), F x) - m0 φ
    rw [h2, h1]
  obtain ⟨M, hM, hMae⟩ := exists_field_factor J F Y hY
  refine ⟨M, hM, hpair, ⟨δ', hδ', hδae'⟩, fun φ I t A hA => ?_⟩
  set b : Ω → ℂ := fun x => cis (∑ χ ∈ I, t χ *
    (offDisk (rightLens k z w L R x) z (u x)).read χ) with hbdef
  have hcis : Continuous fun r : ℝ => cis r := by
    unfold cis
    fun_prop
  have hc1 : ∀ r : ℝ, ‖cis r‖ ≤ 1 := fun r => by
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  have hreadm : ∀ χ : PlaneTest,
      AEMeasurable (fun x => (offDisk (rightLens k z w L R x) z (u x)).read χ) J := by
    intro χ
    have hr : Measurable fun p : Patch => p.read χ :=
      (measurable_pi_apply χ).comp
        (measurable_snd.comp (comap_measurable fun p : Patch => (p.dom, p.read)))
    exact hr.comp_aemeasurable (measurable_snd.comp_aemeasurable hpair)
  have hbm : AEStronglyMeasurable b J := by
    have hsm : AEMeasurable (fun x => ∑ χ ∈ I, t χ *
        (offDisk (rightLens k z w L R x) z (u x)).read χ) J := by
      have := Finset.aemeasurable_sum I fun χ (_ : χ ∈ I) => (hreadm χ).const_mul (t χ)
      simpa only [Finset.sum_fn] using this
    exact hcis.comp_aestronglyMeasurable hsm.aestronglyMeasurable
  have hb1 : ∀ x, ‖b x‖ ≤ 1 := fun x => hc1 _
  set pc : ℂ := ∫ g, cis (g φ) ∂(plainHeights (dual k)).law with hpc
  have hpcv : pc = charGaussian (m0 φ) (greenCov (points hWin) φ φ) :=
    plain_char (dual k) φ
  set fL : Ω → ℂ := fun x => cis ((rightLens k z w L R x).unsigned k z (u x) φ) * b x with hfL
  set gR : Ω → ℂ := fun x => pc * (cis (M (F x) φ) * b x) with hgR
  have hfi : Integrable fL J := by
    have hm : AEMeasurable (fun x => Ξ φ (u x, F x)) J :=
      (hΞ φ).comp_aemeasurable (huJ.prodMk hF)
    have hm' : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (u x) φ) J :=
      hm.congr ((hΞread φ).mono fun x hx => hx (u x))
    refine Integrable.of_bound
      ((hcis.comp_aestronglyMeasurable hm'.aestronglyMeasurable).mul hbm) 1
      (Eventually.of_forall fun x => ?_)
    show ‖cis _ * b x‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (hc1 _) (norm_nonneg _) (hb1 x)
  have hgi : Integrable gR J := by
    have hm : AEMeasurable (fun x => M (F x) φ) J :=
      ((LQGMetric.measurable_distOn_apply φ).comp hM).comp_aemeasurable hF
    refine (Integrable.of_bound
      ((hcis.comp_aestronglyMeasurable hm.aestronglyMeasurable).mul hbm) 1
      (Eventually.of_forall fun x => ?_)).const_mul pc
    show ‖cis _ * b x‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (hc1 _) (norm_nonneg _) (hb1 x)
  -- the variance of the plane field at a test of a compact of the window
  obtain ⟨M1, hM1, -⟩ := hs.2
  have hG : readSigma P F ≤ (inferInstance : MeasurableSpace Ω) :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hpiece : ∀ n, ∀ A' : Set Walls, MeasurableSet A' → A' ⊆ E φ n →
      ∫ x in F ⁻¹' A', fL x ∂J = ∫ x in F ⁻¹' A', gR x ∂J := by
    intro n A' hA' hA'E
    have hsupp : ∀ p : 𝓓^{⊤}_{(K n)}(ℂ, ℝ), tsupport (planeTest (K n) p : ℂ → ℝ)
        ⊆ (K n : Set ℂ) := fun p => p.tsupport_subset
    have hV : ∀ᵐ x ∂J, F x ∈ E φ n →
        (K n : Set ℂ) ⊆ points ((rightLens k z w L R x).window z) ∧
          ZBAdmissible ((rightLens k z w L R x).window z) := by
      filter_upwards [hKwin φ n, hgood] with x h1 h2 hx
      exact ⟨h1 hx, admissible_window h2.1 z h2.2⟩
    have hvm : ∀ p : 𝓓^{⊤}_{(K n)}(ℂ, ℝ), AEMeasurable
        (fun x => greenCov (points ((rightLens k z w L R x).window z))
          (planeTest (K n) p) (planeTest (K n) p)) (J.restrict (F ⁻¹' E φ n)) := by
      intro p
      have hT : ∀ᵐ x ∂(J.restrict (F ⁻¹' E φ n)),
          IsOpen (points ((rightLens k z w L R x).window z)) ∧
          IsOpen ((points ((ordinaryContour k (h x)).openSide z .left) ∪
              points ((ordinaryContour k (h x)).openSide z .right)) \
            points ((rightLens k z w L R x).window z)) ∧
          points ((rightLens k z w L R x).window z)
            ⊆ points ((ordinaryContour k (h x)).openSide z .left) ∪
              points ((ordinaryContour k (h x)).openSide z .right) ∧
          (points ((rightLens k z w L R x).window z)).Nonempty ∧
          tsupport (planeTest (K n) p : ℂ → ℝ) ⊆ points ((rightLens k z w L R x).window z) := by
        filter_upwards [ae_restrict_of_ae hwJ, ae_restrict_of_ae (hJP.ae_le hg),
          ae_restrict_of_ae (hJP.ae_le hdisj), ae_restrict_of_ae (hKwin φ n),
          ae_restrict_mem₀ (hF.nullMeasurableSet_preimage (hE φ n))] with x h1 h2 h3 h4 h5
        have hcomp := rightLens_isComp k z w L R x (ordinaryContour k (h x)) (h2 .right) h1
        have hsp := isComp_split ((ordinaryContour k (h x)).openSide z .right).isOpen
          ((ordinaryContour k (h x)).openSide z .left).isOpen h3 hcomp
        exact ⟨hsp.1, hsp.2.2.1, hsp.2.1, hsp.2.2.2, (hsupp p).trans (h4 h5)⟩
      exact (aemeasurable_windowVar (readSigma P F) hG hJP hM1 (planeTest (K n) p) hT).1
    have hv0 : ∀ᵐ x ∂J, F x ∈ E φ n → ∀ p : 𝓓^{⊤}_{(K n)}(ℂ, ℝ),
        0 ≤ greenCov (points ((rightLens k z w L R x).window z))
          (planeTest (K n) p) (planeTest (K n) p) := by
      filter_upwards [hKwin φ n, hgood] with x h1 h2 hx p
      have hsub := (hsupp p).trans (h1 hx)
      have h0 := greenCov_image_nonneg (lens_conformal h2.1 z h2.2)
        (asTest _ (planeTest (K n) p))
      rwa [IGBlueprint.Lib.N2_3.coe_asTest (planeTest (K n) p) hsub] at h0
    have hkey : ∀ p : 𝓓^{⊤}_{(K n)}(ℂ, ℝ), ∀ B : Set Walls, MeasurableSet B → B ⊆ E φ n →
        ∫ x in F ⁻¹' B, cis (u x (planeTest (K n) p)) * b x ∂J
          = ∫ x in F ⁻¹' B, charGaussian (M0 x (planeTest (K n) p))
              (greenCov (points ((rightLens k z w L R x).window z))
                (planeTest (K n) p) (planeTest (K n) p)) * b x ∂J := by
      intro p B hB hBE
      have hset : (F ⁻¹' B ∩ {x | tsupport (planeTest (K n) p : ℂ → ℝ)
          ⊆ points ((rightLens k z w L R x).window z)} : Set Ω) =ᵐ[J] F ⁻¹' B := by
        refine eventuallyEqSet_iff.2 ?_
        filter_upwards [hKwin φ n] with x hx
        exact ⟨fun h => h.1, fun h => ⟨h, (hsupp p).trans (hx (hBE h))⟩⟩
      rw [← setIntegral_congr_set hset, ← setIntegral_congr_set hset]
      exact key (planeTest (K n) p) I t B hB
    letI : MeasurableSpace 𝓓^{⊤}_{(K n)}(ℂ, ℝ) := borel _
    haveI : BorelSpace 𝓓^{⊤}_{(K n)}(ℂ, ℝ) := ⟨rfl⟩
    have hmv := moving_gauss J F hF u M0 huJ hM0J
      (fun x => (rightLens k z w L R x).window z) b hbm hb1 (K n) (E φ n) (hE φ n)
      hV hvm hv0 hkey (τ φ n) (hτm φ n) (driftRead Φ a k φ)
      (measurable_driftRead Φ a hΦ ha k φ) A' hA' hA'E
    have hmem : ∀ᵐ x ∂(J.restrict (F ⁻¹' A')), F x ∈ E φ n :=
      (ae_restrict_mem₀ (hF.nullMeasurableSet_preimage hA')).mono fun x hx => hA'E hx
    refine Eq.trans ?_ (hmv.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [hmem, ae_restrict_of_ae (hread φ n)] with x h1 h2
      show cis _ * b x = cis _ * b x
      rw [h2 h1 (u x)]
    · refine integral_congr_ae ?_
      filter_upwards [hmem, ae_restrict_of_ae (hread φ n), ae_restrict_of_ae (hvar φ n),
        ae_restrict_of_ae hMae] with x h1 h2 h3 h4
      show _ * b x = pc * (cis (M (F x) φ) * b x)
      have hm : M (F x) φ + m0 φ
          = M0 x (planeTest (K n) (τ φ n (F x))) + driftRead Φ a k φ (F x) := by
        rw [h4, ← h2 h1 (M0 x)]
        show ((rightLens k z w L R x).unsigned k z (M0 x) φ - m0 φ) + m0 φ = _
        ring
      rw [h3 h1, ← hm, hpcv, ← mul_assoc]
      congr 1
      unfold charGaussian cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hfin := setIntegral_of_pieces J F hF fL gR hfi hgi (E φ) (hE φ) (hcov φ) hpiece A hA
  rw [hfin]
  show ∫ x in F ⁻¹' A, pc * (cis (M (F x) φ) * b x) ∂J = pc * ∫ x in F ⁻¹' A, _ ∂J
  rw [integral_const_mul]

end IGBlueprint.Lib.N34_4
