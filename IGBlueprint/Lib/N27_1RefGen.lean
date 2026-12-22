import IGBlueprint.Lib.N27_1RefTail
import IGBlueprint.Lib.N27_1TailZeroOne

/-! Node 27.1 (board draft, igc-c2): **Part B, reference tail: generation up to null sets and the
reference divergence.**

better/27.1 step 6 closes the boundary-cap argument under the half-plane reference law:

* `exists_dirSigma_version`: each field test `X ψ` is a.e. equal to a function of the Dirichlet
  coordinates `X (cmTestOn f)`, `f ∈ C_c^∞(H)`. The Dirichlet vectors `gradFeat f` are dense in
  the zero-boundary Cameron–Martin space, `X` is an isometry on it, and the coordinate functions
  form a closed subspace of `L²`.
* `exists_dirSigma_ae_eq`: therefore every event of the field is a.e. equal to an event of the
  Dirichlet coordinates.
* `indep_coord_near`: a finite list of coordinates is independent of the field near any set on
  which the coordinates vanish (`RefTail.indepFun_coords`).
* `exists_vanish_on`: a test function with compact support in `H` vanishes near the bank. So a
  finite list of coordinates vanishes on all late sets `D n` (`D n` inside heights `< δ` for
  large `n`).
* **`ae_tsum_eq_top_ref`**: for success probabilities `p n ≤ 1` that are measurable with respect
  to the field near `D n`, with means at least `c > 0` under the reference law, `Σ p n = ∞`
  holds a.s. for every law `μ ≪ P`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace RefGen

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss RefTail

/-- **Generators that are a.e. measurable for `M` generate only events that are a.e. in `M`.** -/
theorem exists_ae_eq_of_measurableSet_iSup {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {M : MeasurableSpace Ω} {J : Type} (g : J → Ω → ℝ)
    (hg : ∀ j, ∃ g' : Ω → ℝ, Measurable[M] g' ∧ g j =ᵐ[μ] g')
    {t : Set Ω} (ht : MeasurableSet[⨆ j, MeasurableSpace.comap (g j) inferInstance] t) :
    ∃ t', MeasurableSet[M] t' ∧ t' =ᵐ[μ] t := by
  let C : MeasurableSpace Ω :=
    { MeasurableSet' := fun s => ∃ s', MeasurableSet[M] s' ∧ s' =ᵐ[μ] s
      measurableSet_empty := ⟨∅, M.measurableSet_empty, ae_eq_refl _⟩
      measurableSet_compl := fun s ⟨s', hs', he⟩ => ⟨s'ᶜ, M.measurableSet_compl s' hs', he.compl⟩
      measurableSet_iUnion := fun f hf => by
        choose s' hs' he using hf
        exact ⟨⋃ i, s' i, M.measurableSet_iUnion s' hs', EventuallyEqSet.countable_iUnion he⟩ }
  have hle : (⨆ j, MeasurableSpace.comap (g j) inferInstance) ≤ C := by
    refine iSup_le fun j => ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨g', hg', he⟩ := hg j
    refine ⟨g' ⁻¹' B, hg' hB, Eventually.set_eq ?_⟩
    filter_upwards [he] with ω hω
    rw [mem_preimage, mem_preimage, hω]
  exact hle t ht

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : TestOn hWin → Ω → ℝ}

theorem memLp_two (hX : IsZBGFFProcess hWin X P) (φ : TestOn hWin) : MemLp (X φ) 2 P :=
  (hX.gaussian.hasGaussianLaw_eval φ).memLp_two

/-- **`X` is an isometry from the Riesz vectors to `L²`.** -/
theorem norm_toLp_sub (hX : IsZBGFFProcess hWin X P) (φ ψ : TestOn hWin) :
    ‖(memLp_two hX φ).toLp (X φ) - (memLp_two hX ψ).toLp (X ψ)‖ =
      ‖zbRiesz hWin φ - zbRiesz hWin ψ‖ := by
  have key : ∀ a b : TestOn hWin, ⟪(memLp_two hX a).toLp (X a), (memLp_two hX b).toLp (X b)⟫ =
      ⟪zbRiesz hWin a, zbRiesz hWin b⟫ := fun a b => by
    rw [inner_toLp_eq_cov (memLp_two hX a) (memLp_two hX b) (hX.centered a), hX.covariance_eq,
      zeroGFFTestCov_eq_inner hWin_adm]
  have e1 : ‖(memLp_two hX φ).toLp (X φ) - (memLp_two hX ψ).toLp (X ψ)‖ ^ 2 =
      ⟪zbRiesz hWin φ, zbRiesz hWin φ⟫ - 2 * ⟪zbRiesz hWin φ, zbRiesz hWin ψ⟫ +
        ⟪zbRiesz hWin ψ, zbRiesz hWin ψ⟫ := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, key, key,
      key]
  have e2 : ‖zbRiesz hWin φ - zbRiesz hWin ψ‖ ^ 2 =
      ⟪zbRiesz hWin φ, zbRiesz hWin φ⟫ - 2 * ⟪zbRiesz hWin φ, zbRiesz hWin ψ⟫ +
        ⟪zbRiesz hWin ψ, zbRiesz hWin ψ⟫ := by
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (e1.trans e2.symm)

/-- **Each field test is an `L²` limit of Dirichlet coordinates.** -/
theorem toLp_mem_closure (hX : IsZBGFFProcess hWin X P) (ψ : TestOn hWin) :
    (memLp_two hX ψ).toLp (X ψ) ∈ closure (range fun f : zsSub (hWin : Set ℂ) =>
      (memLp_two hX (cmTestOn f)).toLp (X (cmTestOn f))) := by
  obtain ⟨Ω₀, m₀, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (denseRange_gradLin hWin)
    ⟨zbRiesz hWin ψ, zbRiesz_mem ψ⟩ ε hε
  refine ⟨f, ?_⟩
  rw [dist_eq_norm, norm_toLp_sub hX, zbRiesz_cmTestOn hh₀ hWin_adm f]
  rw [Subtype.dist_eq, dist_eq_norm] at hf
  exact hf

/-- the σ-algebra of all Dirichlet coordinates -/
def dirSigma (X : TestOn hWin → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ f : zsSub (hWin : Set ℂ), MeasurableSpace.comap (X (cmTestOn f)) inferInstance

/-- the σ-algebra of the whole field -/
def fullSigma (X : TestOn hWin → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ ψ : TestOn hWin, MeasurableSpace.comap (X ψ) inferInstance

/-- the σ-algebra of a finite list of Dirichlet coordinates -/
def coordSigma (X : TestOn hWin → Ω → ℝ) (s : Finset (zsSub (hWin : Set ℂ))) :
    MeasurableSpace Ω :=
  ⨆ f ∈ s, MeasurableSpace.comap (X (cmTestOn f)) inferInstance

/-- the σ-algebra of the field near `D`: tests vanishing off `D` -/
def nearSigma (X : TestOn hWin → Ω → ℝ) (D : Set ℂ) : MeasurableSpace Ω :=
  ⨆ (ψ : TestOn hWin) (_ : ∀ x, x ∉ D → ψ x = 0), MeasurableSpace.comap (X ψ) inferInstance

theorem dirSigma_le (hX : IsZBGFFProcess hWin X P) : dirSigma X ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun f => (hX.measurable _).comap_le

theorem coordSigma_le (hX : IsZBGFFProcess hWin X P) (s : Finset (zsSub (hWin : Set ℂ))) :
    coordSigma X s ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun f _ => (hX.measurable _).comap_le

theorem nearSigma_le (hX : IsZBGFFProcess hWin X P) (D : Set ℂ) :
    nearSigma X D ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun ψ _ => (hX.measurable ψ).comap_le

theorem nearSigma_mono {D D' : Set ℂ} (h : D ⊆ D') : nearSigma X D ≤ nearSigma X D' :=
  iSup₂_le fun ψ hψ => le_iSup₂_of_le (f := fun (ψ : TestOn hWin)
    (_ : ∀ x, x ∉ D' → ψ x = 0) => MeasurableSpace.comap (X ψ) inferInstance) ψ
    (fun x hx => hψ x fun hD => hx (h hD)) le_rfl

theorem nearSigma_le_fullSigma (D : Set ℂ) : nearSigma X D ≤ fullSigma X :=
  iSup₂_le fun ψ _ => le_iSup (fun ψ : TestOn hWin => MeasurableSpace.comap (X ψ) inferInstance) ψ

theorem dirSigma_le_iSup_coordSigma : dirSigma X ≤ ⨆ s, coordSigma X s :=
  iSup_le fun f => le_iSup_of_le {f} (le_iSup₂_of_le (f := fun (g : zsSub (hWin : Set ℂ))
    (_ : g ∈ ({f} : Finset _)) => MeasurableSpace.comap (X (cmTestOn g)) inferInstance) f
    (Finset.mem_singleton_self f) le_rfl)

theorem monotone_coordSigma : Monotone (coordSigma X) := fun _ _ h =>
  biSup_mono fun _ hf => h hf

/-- **Each field test has a version measurable in the Dirichlet coordinates.** -/
theorem exists_dirSigma_version (hX : IsZBGFFProcess hWin X P) (ψ : TestOn hWin) :
    ∃ g : Ω → ℝ, Measurable[dirSigma X] g ∧ X ψ =ᵐ[P] g := by
  have hS : IsClosed {v : Lp ℝ 2 P | AEStronglyMeasurable[dirSigma X] v P} :=
    isClosed_aestronglyMeasurable (dirSigma_le hX)
  have hsub : (range fun f : zsSub (hWin : Set ℂ) =>
      (memLp_two hX (cmTestOn f)).toLp (X (cmTestOn f))) ⊆
      {v : Lp ℝ 2 P | AEStronglyMeasurable[dirSigma X] v P} := by
    rintro _ ⟨f, rfl⟩
    have hm : Measurable[dirSigma X] (X (cmTestOn f)) :=
      Measurable.of_comap_le (le_iSup (fun f : zsSub (hWin : Set ℂ) =>
        MeasurableSpace.comap (X (cmTestOn f)) inferInstance) f)
    exact ⟨X (cmTestOn f), hm.stronglyMeasurable, (memLp_two hX _).coeFn_toLp⟩
  have hv : AEStronglyMeasurable[dirSigma X] ((memLp_two hX ψ).toLp (X ψ)) P :=
    hS.closure_subset_iff.2 hsub (toLp_mem_closure hX ψ)
  obtain ⟨g, hg, hfg⟩ := hv
  exact ⟨g, hg.measurable, (memLp_two hX ψ).coeFn_toLp.symm.trans hfg⟩

/-- **Every field event is a.e. an event of the Dirichlet coordinates.** -/
theorem exists_dirSigma_ae_eq (hX : IsZBGFFProcess hWin X P) {t : Set Ω}
    (ht : MeasurableSet[fullSigma X] t) : ∃ t', MeasurableSet[dirSigma X] t' ∧ t' =ᵐ[P] t :=
  exists_ae_eq_of_measurableSet_iSup X (fun ψ => exists_dirSigma_version hX ψ) ht

/-- **Finitely many coordinates are independent of the field where they vanish.** -/
theorem indep_coord_near (hX : IsZBGFFProcess hWin X P) (s : Finset (zsSub (hWin : Set ℂ)))
    {D : Set ℂ} (hd : ∀ f ∈ s, ∀ x ∈ D, (f : ℂ → ℝ) x = 0) :
    Indep (coordSigma X s) (nearSigma X D) P := by
  have h := indepFun_coords hX (S := s) (fun f => f.1)
    (B := {ψ : TestOn hWin // ∀ x, x ∉ D → ψ x = 0}) (fun ψ => ψ.1) (fun f ψ x => by
      by_cases hx : x ∈ D
      · rw [hd f.1 f.2 x hx, zero_mul]
      · rw [ψ.2 x hx, mul_zero])
  rw [IndepFun_iff_Indep] at h
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · refine iSup₂_le fun f hf => ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨(fun g : s → ℝ => g ⟨f, hf⟩) ⁻¹' A, measurable_pi_apply _ hA, rfl⟩
  · refine iSup₂_le fun ψ hψ => ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨(fun g : {ψ : TestOn hWin // ∀ x, x ∉ D → ψ x = 0} → ℝ => g ⟨ψ, hψ⟩) ⁻¹' A,
      measurable_pi_apply _ hA, rfl⟩

/-- **A test function with compact support in `H` vanishes near the bank.** -/
theorem exists_im_vanish (f : zsSub (hWin : Set ℂ)) :
    ∃ δ > 0, ∀ z : ℂ, z.im < δ → (f : ℂ → ℝ) z = 0 := by
  obtain ⟨_, hcs, hsub⟩ := f.2
  rcases (tsupport (f : ℂ → ℝ)).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z _ => image_eq_zero_of_notMem_tsupport ?_⟩
    rw [he]
    exact notMem_empty z
  · obtain ⟨w, hw, hmin⟩ := hcs.isCompact.exists_isMinOn hne Complex.continuous_im.continuousOn
    refine ⟨w.im, (hsub hw : 0 < w.im), fun z hz => image_eq_zero_of_notMem_tsupport fun hzK => ?_⟩
    exact absurd (isMinOn_iff.1 hmin z hzK) (not_le.2 hz)

/-- **Finitely many coordinates vanish on all late sets.** -/
theorem exists_vanish_on {D : ℕ → Set ℂ} (hDa : Antitone D)
    (hD : ∀ δ > 0, ∃ n, ∀ z ∈ D n, z.im < δ) (s : Finset (zsSub (hWin : Set ℂ))) :
    ∃ n, ∀ f ∈ s, ∀ z ∈ D n, (f : ℂ → ℝ) z = 0 := by
  choose δ hδ hv using exists_im_vanish
  choose N hN using fun f => hD (δ f) (hδ f)
  exact ⟨s.sup N, fun f hf z hz => hv f z (hN f z (hDa (Finset.le_sup hf) hz))⟩

/-- **The reference divergence (better/27.1 step 6).** Success probabilities that are functions of
the field near the late sets `D n` and have means at least `c > 0` under the zero-boundary
reference law have divergent sum, a.s. for every law `μ ≪ P`. -/
theorem ae_tsum_eq_top_ref (hX : IsZBGFFProcess hWin X P) {D : ℕ → Set ℂ} (hDa : Antitone D)
    (hD : ∀ δ > 0, ∃ n, ∀ z ∈ D n, z.im < δ)
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable[nearSigma X (D n)] (p n))
    (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂P)
    {μ : Measure Ω} (hac : μ ≪ P) :
    ∀ᵐ ω ∂μ, ∑' n, p n ω = ∞ := by
  have hTa : Antitone fun n => nearSigma X (D n) := fun _ _ h => nearSigma_mono (hDa h)
  have hgen : ∃ t', MeasurableSet[⨆ s, coordSigma X s] t' ∧
      t' =ᵐ[P] {ω | ∑' n, p n ω = ∞} := by
    have ht := TailZeroOne.measurableSet_tail_tsum hTa hpm hp1
    have ht0 : MeasurableSet[fullSigma X] {ω | ∑' n, p n ω = ∞} :=
      nearSigma_le_fullSigma (D 0) _ (iInf_le (fun n => nearSigma X (D n)) 0 _ ht)
    obtain ⟨t', ht', he⟩ := exists_dirSigma_ae_eq hX ht0
    exact ⟨t', dirSigma_le_iSup_coordSigma _ ht', he⟩
  exact TailZeroOne.ae_tsum_eq_top_of_ac_ae monotone_coordSigma.directed_le (coordSigma_le hX)
    (fun n => nearSigma_le hX (D n)) hTa
    (fun s => (exists_vanish_on hDa hD s).imp fun n hn => indep_coord_near hX s hn)
    hpm hp1 hgen hc0 hc hac

end RefGen

end IGBlueprint.Lib.N27_1
