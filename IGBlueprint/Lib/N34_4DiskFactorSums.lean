import IGBlueprint.Lib.N34_4DiskFactorWalls
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.N2_3Restrict

/-! Node 34.4, `bandNoise`, `disk_joint`: the factorization of the disk test with all finite
sums of observations of the field off the disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The lens domains whose window closure is missed by a fixed test form a measurable set. -/
theorem measurableSet_disk_off (z : ℂ) (χ : PlaneTest) :
    MeasurableSet {d : Window |
      Disjoint (tsupport χ) (closure ((fun x => x + z) '' (Complex.exp '' points d)))} := by
  have e : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
    have e0 : ((0 : PlaneTest) : ℂ → ℝ) = 0 := rfl
    rw [e0, tsupport_zero]
  have h := measurableSet_disk_event z (0 : PlaneTest) χ
  simpa only [e, empty_subset, true_and] using h

/-- The variance of a test in a clopen part of the observed domain has a measurable
version, and is not negative, on the event where the test lies in that part. -/
theorem aemeasurable_windowVar (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P J : Measure Ω} (hG : G ≤ mΩ) (hJ : J ≪ P) {h M : Ω → PlaneField}
    {B C : Ω → Set ℂ} (hM : GreenGiven (mΩ := mΩ) P G h M B) (φ : PlaneTest) {T : Set Ω}
    (hT : ∀ᵐ x ∂(J.restrict T), IsOpen (C x) ∧ IsOpen (B x \ C x) ∧ C x ⊆ B x ∧
      (C x).Nonempty ∧ tsupport φ ⊆ C x) :
    AEMeasurable (fun x => greenCov (C x) φ φ) (J.restrict T) ∧
      ∀ᵐ x ∂(J.restrict T), 0 ≤ greenCov (C x) φ φ := by
  have hc : StronglyMeasurable[G] (condExp G P (fun ω => cis (h ω φ))) :=
    stronglyMeasurable_condExp
  have hm : Measurable fun x => -2 * Real.log ‖condExp G P (fun ω => cis (h ω φ)) x‖ :=
    measurable_const.mul (Real.measurable_log.comp (hc.mono hG).measurable.norm)
  have hbd : ∀ᵐ x ∂P, ‖condExp G P (fun ω => cis (h ω φ)) x‖ ≤ 1 := by
    refine ae_bdd_norm_condExp_of_ae_bdd_norm (Eventually.of_forall fun x => ?_)
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  have hB : ∀ᵐ x ∂(J.restrict T),
      condExp G P (fun ω => cis (h ω φ)) x
        = charGaussian (M x φ) (greenCov (B x) φ φ) :=
    ae_restrict_of_ae (hJ.ae_le (hM.2.2 φ))
  have key : ∀ᵐ x ∂(J.restrict T),
      ‖condExp G P (fun ω => cis (h ω φ)) x‖ = Real.exp (-greenCov (C x) φ φ / 2) := by
    filter_upwards [hB, hT] with x h1 h2
    have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
      have e0 : ((0 : PlaneTest) : ℂ → ℝ) = 0 := rfl
      rw [e0, tsupport_zero]
    have s := greenCov_add_of_split h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 φ 0 φ h2.2.2.2.2
      (by rw [h0]; exact empty_disjoint _) (fun u => (add_zero _).symm)
    rw [greenCov_zero, add_zero] at s
    rw [h1, norm_charGaussian, s]
  refine ⟨⟨_, hm, ?_⟩, ?_⟩
  · filter_upwards [key] with x hx
    rw [hx, Real.log_exp]
    ring
  · filter_upwards [key, ae_restrict_of_ae (hJ.ae_le hbd)] with x h1 h2
    rw [h1, Real.exp_le_one_iff] at h2
    linarith

/-- The factorization of the disk test with any finite sum of observations off the disk. -/
theorem disk_factor_sums (k : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (z w : ℂ)
    (h : Ω → PlaneField) (L R : Ω → Ray)
    (hh : AEMeasurable (wallSection k L h) P)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (hb : Recovers (rightEvent k P z h w) (wallData L R)
      (fun x => (rightLens k z w L R x).chartCode))
    (hdisj : ∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
      (points ((ordinaryContour k (h x)).openSide z .right))) :
    ∃ M : Ω → PlaneField, AEMeasurable M P ∧
      (∀ B, MeasurableSet B → Known P (readSigma P (wallData L R)) (M ⁻¹' B)) ∧
      ∀ (φ : PlaneTest) (I : Finset PlaneTest) (t : PlaneTest → ℝ) (A : Set Walls),
        MeasurableSet A →
        ∫ x in wallData L R ⁻¹' A ∩
            {x | tsupport φ ⊆ points ((rightLens k z w L R x).window z)},
            cis (wallSection k L h x φ) *
            cis (∑ χ ∈ I, t χ *
              (offDisk (rightLens k z w L R x) z (wallSection k L h x)).read χ)
            ∂(rightEvent k P z h w)
          = ∫ x in wallData L R ⁻¹' A ∩
              {x | tsupport φ ⊆ points ((rightLens k z w L R x).window z)},
            charGaussian (M x φ) (greenCov (points ((rightLens k z w L R x).window z)) φ φ) *
            cis (∑ χ ∈ I, t χ *
              (offDisk (rightLens k z w L R x) z (wallSection k L h x)).read χ)
            ∂(rightEvent k P z h w) := by
  obtain ⟨M, hM, hMk, key⟩ := disk_factor_walls k P z w h L R hh hg hs hb hdisj
  refine ⟨M, hM, hMk, fun φ I t A hA => ?_⟩
  obtain ⟨-, f, hf, hae⟩ := hb
  obtain ⟨hF, g, hgm, hgae⟩ := hs.1 Side.right
  obtain ⟨M0, hM0, -⟩ := hs.2
  set F := wallData L R with hFdef
  set J := rightEvent k P z h w with hJdef
  set u : Ω → PlaneField := wallSection k L h with hu
  set F' := hF.mk F with hF'def
  have hF' : Measurable F' := hF.measurable_mk
  have hJP : J ≪ P := by
    rw [hJdef]
    exact Measure.restrict_le_self.absolutelyContinuous
  have hFF : F =ᵐ[J] F' := hJP.ae_le hF.ae_eq_mk
  have hJfin : IsFiniteMeasure J := by
    rw [hJdef]
    unfold rightEvent
    infer_instance
  -- the window on the event
  have hC : ∀ᵐ x ∂J, points ((rightLens k z w L R x).window z)
      = (fun x => x + z) '' (Complex.exp '' points (f (F' x)).1) := by
    filter_upwards [hae, hFF] with x h1 h2
    rw [← h2, h1]
    exact ((Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _
      (rightLens k z w L R x).dom.isOpen)).interior_eq
  set img : Walls → Set ℂ := fun q => (fun x => x + z) '' (Complex.exp '' points (f q).1)
    with himg
  set S : Set Walls := {q | tsupport φ ⊆ img q} with hSdef
  have hfm : Measurable fun q => (f q).1 := measurable_fst.comp hf
  have hS : MeasurableSet S := by
    have h1 := hfm (measurableSet_disk_event z φ (0 : PlaneTest))
    have e : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
      have e0 : ((0 : PlaneTest) : ℂ → ℝ) = 0 := rfl
      rw [e0, tsupport_zero]
    simpa only [preimage_setOf_eq, e, empty_disjoint, and_true] using h1
  set D : PlaneTest → Set Walls := fun χ => {q | Disjoint (tsupport χ) (closure (img q))}
    with hDdef
  have hD : ∀ χ, MeasurableSet (D χ) := fun χ => hfm (measurableSet_disk_off z χ)
  set E : Finset PlaneTest → Set Walls := fun K => {q | ∀ χ ∈ I, (χ ∈ K ↔ q ∈ D χ)} with hEdef
  have hE : ∀ K, MeasurableSet (E K) := by
    intro K
    have e : E K = ⋂ χ ∈ I, {q | χ ∈ K ↔ q ∈ D χ} := by
      ext q
      simp [hEdef]
    rw [e]
    refine Finset.measurableSet_biInter _ fun χ _ => ?_
    by_cases hK : χ ∈ K
    · have e' : {q | χ ∈ K ↔ q ∈ D χ} = D χ := by
        ext q
        simp [hK]
      rw [e']
      exact hD χ
    · have e' : {q | χ ∈ K ↔ q ∈ D χ} = (D χ)ᶜ := by
        ext q
        simp [hK]
      rw [e']
      exact (hD χ).compl
  set ψ : Finset PlaneTest → PlaneTest := fun K => ∑ χ ∈ K, t χ • χ with hψdef
  have hψsupp : ∀ (K : Finset PlaneTest) (V : Set ℂ),
      (∀ χ ∈ K, Disjoint (tsupport χ) V) → Disjoint (tsupport (ψ K)) V := by
    intro K V hK
    have hc : IsClosed (⋃ χ ∈ K, tsupport (χ : ℂ → ℝ)) :=
      K.finite_toSet.isClosed_biUnion fun χ _ => isClosed_tsupport _
    have hsub : tsupport (ψ K) ⊆ ⋃ χ ∈ K, tsupport (χ : ℂ → ℝ) := by
      refine closure_minimal (fun y hy => ?_) hc
      by_contra hn
      simp only [mem_iUnion, not_exists] at hn
      refine hy ?_
      have e : (ψ K) y = ∑ χ ∈ K, t χ * χ y := by
        have h1 : (ψ K : ℂ → ℝ) = ∑ χ ∈ K, ((t χ • χ : PlaneTest) : ℂ → ℝ) :=
          map_sum (⟨⟨fun a : PlaneTest => (a : ℂ → ℝ), rfl⟩, fun _ _ => rfl⟩ :
            PlaneTest →+ (ℂ → ℝ)) (fun χ => t χ • χ) K
        rw [h1, Finset.sum_apply]
        rfl
      rw [e]
      refine Finset.sum_eq_zero fun χ hχ => ?_
      rw [image_eq_zero_of_notMem_tsupport (hn χ hχ), mul_zero]
    refine Disjoint.mono_left hsub ?_
    rw [disjoint_iUnion₂_left]
    exact hK
  -- the sum on a piece
  have hsum : ∀ K ⊆ I, ∀ᵐ x ∂J, F' x ∈ E K →
      ∑ χ ∈ I, t χ * (offDisk (rightLens k z w L R x) z (u x)).read χ = u x (ψ K) := by
    intro K hK
    filter_upwards [hC] with x hx hxE
    have hr : ∀ χ ∈ I, (offDisk (rightLens k z w L R x) z (u x)).read χ
        = if χ ∈ K then u x χ else 0 := by
      intro χ hχ
      set B := win (closure (points ((rightLens k z w L R x).window z)))ᶜ with hB
      have hpB : points B = (closure (img (F' x)))ᶜ := by
        show interior (closure (points ((rightLens k z w L R x).window z)))ᶜ = _
        rw [hx, isClosed_closure.isOpen_compl.interior_eq]
      have hiff : tsupport χ ⊆ points B ↔ χ ∈ K := by
        rw [hpB, subset_compl_iff_disjoint_right]
        exact (hxE χ hχ).symm
      show (if tsupport χ ⊆ points B then (restrictField B (u x)) (asTest B χ) else 0) = _
      by_cases hχK : χ ∈ K
      · have hsub := hiff.2 hχK
        rw [if_pos hsub, if_pos hχK,
          IGBlueprint.Lib.N2_3R.restrictField_apply (U := ⊤) le_top]
        have e : asTest ⊤ (asTest B χ) = χ := by
          have h1 := IGBlueprint.Lib.N2_3.coe_asTest χ hsub
          have h2 : tsupport (asTest B χ : ℂ → ℝ) ⊆ points (⊤ : Window) :=
            fun _ _ => trivial
          have h3 := IGBlueprint.Lib.N2_3.coe_asTest (asTest B χ) h2
          exact DFunLike.coe_injective (h3.trans h1)
        rw [e]
      · rw [if_neg (fun hsub => hχK (hiff.1 hsub)), if_neg hχK]
    rw [Finset.sum_congr rfl fun χ hχ => by rw [hr χ hχ]]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hK]
    show _ = u x (∑ χ ∈ K, t χ • χ)
    rw [map_sum]
    exact Finset.sum_congr rfl fun χ _ => by rw [map_smul, smul_eq_mul]
  -- the pieces
  set T : Finset PlaneTest → Set Ω := fun K => F' ⁻¹' (A ∩ S ∩ E K) with hTdef
  have hT : ∀ K, MeasurableSet (T K) := fun K => hF' ((hA.inter hS).inter (hE K))
  have hTdisj : Set.Pairwise (I.powerset : Set (Finset PlaneTest))
      (Function.onFun Disjoint T) := by
    intro K hK K' hK' hne
    refine Set.disjoint_left.2 fun x h1 h2 => hne ?_
    have s1 := Finset.mem_powerset.1 hK
    have s2 := Finset.mem_powerset.1 hK'
    ext χ
    constructor
    · intro hχ
      exact (h2.2 χ (s1 hχ)).2 ((h1.2 χ (s1 hχ)).1 hχ)
    · intro hχ
      exact (h1.2 χ (s2 hχ)).2 ((h2.2 χ (s2 hχ)).1 hχ)
  have hTU : F' ⁻¹' (A ∩ S) = ⋃ K ∈ I.powerset, T K := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hx
      refine ⟨I.filter (fun χ => F' x ∈ D χ),
        Finset.mem_powerset.2 (Finset.filter_subset _ _), hx, fun χ hχ => ?_⟩
      simp [hχ]
    · rintro ⟨K, -, hx⟩
      exact hx.1
  have hT0 : (F ⁻¹' A ∩ {x | tsupport φ ⊆ points ((rightLens k z w L R x).window z)} : Set Ω)
      =ᵐ[J] F' ⁻¹' (A ∩ S) := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [hC, hFF] with x h1 h2
    show (F x ∈ A ∧ _) ↔ (F' x ∈ A ∧ tsupport φ ⊆ img (F' x))
    rw [h2]
    show (_ ∧ tsupport φ ⊆ points ((rightLens k z w L R x).window z)) ↔ _
    rw [h1]
  have hTK : ∀ K ⊆ I, (F ⁻¹' (A ∩ E K) ∩
      {x | tsupport φ ⊆ points ((rightLens k z w L R x).window z) ∧
        Disjoint (tsupport (ψ K))
          (closure (points ((rightLens k z w L R x).window z)))} : Set Ω) =ᵐ[J] T K := by
    intro K hK
    refine eventuallyEq_set.2 ?_
    filter_upwards [hC, hFF] with x h1 h2
    show (F x ∈ A ∩ E K ∧ (tsupport φ ⊆ points ((rightLens k z w L R x).window z) ∧
      Disjoint (tsupport (ψ K)) (closure (points ((rightLens k z w L R x).window z)))))
      ↔ (F' x ∈ A ∩ S ∩ E K)
    rw [h1, h2]
    constructor
    · rintro ⟨⟨ha, he⟩, hφ, -⟩
      exact ⟨⟨ha, hφ⟩, he⟩
    · rintro ⟨⟨ha, hφ⟩, he⟩
      exact ⟨⟨ha, he⟩, hφ, hψsupp K _ fun χ hχ => (he χ (hK hχ)).1 hχ⟩
  rw [setIntegral_congr_set hT0, setIntegral_congr_set hT0]
  set a : Ω → ℂ := fun x => cis (u x φ) with ha
  set c : Ω → ℂ := fun x => charGaussian (M x φ)
    (greenCov (points ((rightLens k z w L R x).window z)) φ φ) with hc
  set b : Ω → ℂ := fun x => cis (∑ χ ∈ I, t χ *
    (offDisk (rightLens k z w L R x) z (u x)).read χ) with hb'
  show ∫ x in F' ⁻¹' (A ∩ S), a x * b x ∂J = ∫ x in F' ⁻¹' (A ∩ S), c x * b x ∂J
  have hcis : Continuous fun r : ℝ => cis r := by
    unfold cis
    fun_prop
  have huJ : AEMeasurable u J := hh.mono_ac hJP
  have huφ : ∀ ρ : PlaneTest, AEMeasurable (fun x => u x ρ) J := fun ρ =>
    (LQGMetric.measurable_distOn_apply ρ).comp_aemeasurable huJ
  have ham : AEStronglyMeasurable a J :=
    hcis.comp_aestronglyMeasurable (huφ φ).aestronglyMeasurable
  have hbm : ∀ K ⊆ I, AEStronglyMeasurable b (J.restrict (T K)) := by
    intro K hK
    refine (hcis.comp_aestronglyMeasurable
      (huφ (ψ K)).aestronglyMeasurable.restrict).congr ?_
    filter_upwards [ae_restrict_of_ae (hsum K hK), ae_restrict_mem (hT K)] with x h1 h2
    exact congrArg cis (h1 h2.2).symm
  have hc1 : ∀ r : ℝ, ‖cis r‖ ≤ 1 := fun r => by
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  have hnorm : ∀ x, ‖a x‖ ≤ 1 ∧ ‖b x‖ ≤ 1 := fun x => ⟨hc1 _, hc1 _⟩
  have hint : ∀ K ⊆ I, ∀ v : Ω → ℂ, AEStronglyMeasurable v (J.restrict (T K)) →
      (∀ᵐ x ∂(J.restrict (T K)), ‖v x‖ ≤ 1) → IntegrableOn (fun x => v x * b x) (T K) J := by
    intro K hK v hv hv1
    refine Integrable.of_bound (hv.mul (hbm K hK)) 1 (hv1.mono fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) (hnorm x).2
  have hcm : ∀ K ⊆ I, AEStronglyMeasurable c (J.restrict (T K)) ∧
      ∀ᵐ x ∂(J.restrict (T K)), ‖c x‖ ≤ 1 := by
    intro K hK
    have hgood : ∀ᵐ x ∂(J.restrict (T K)),
        IsOpen (points ((rightLens k z w L R x).window z)) ∧
        IsOpen ((points ((ordinaryContour k (h x)).openSide z .left) ∪
          points ((ordinaryContour k (h x)).openSide z .right)) \
            points ((rightLens k z w L R x).window z)) ∧
        points ((rightLens k z w L R x).window z)
          ⊆ points ((ordinaryContour k (h x)).openSide z .left) ∪
            points ((ordinaryContour k (h x)).openSide z .right) ∧
        (points ((rightLens k z w L R x).window z)).Nonempty ∧
        tsupport φ ⊆ points ((rightLens k z w L R x).window z) := by
      have hw : ∀ᵐ x ∂J, w ∈ points ((ordinaryContour k (h x)).openSide z .right) := by
        rw [hJdef]
        unfold rightEvent
        have hn : NullMeasurableSet
            {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} P := by
          have hm : MeasurableSet (g ⁻¹' {d : Window | ({w} : Set ℂ) ⊆ points d}) :=
            hgm (measurableSet_window_contains isCompact_singleton)
          refine (hF.nullMeasurableSet_preimage hm).congr (eventuallyEq_set.2 ?_)
          filter_upwards [hgae] with x hx
          show ({w} : Set ℂ) ⊆ points (g (F x)) ↔ _
          rw [hx, singleton_subset_iff]
          rfl
        exact ae_restrict_mem₀ hn
      have hg' := hJP.ae_le hg
      have hdisj' := hJP.ae_le hdisj
      filter_upwards [ae_restrict_of_ae hw, ae_restrict_of_ae hg', ae_restrict_of_ae hdisj',
        ae_restrict_of_ae hC, ae_restrict_mem (hT K)] with x h1 h2 h3 h4 h5
      have hcomp := rightLens_isComp k z w L R x (ordinaryContour k (h x)) (h2 .right) h1
      have hsp := isComp_split ((ordinaryContour k (h x)).openSide z .right).isOpen
        ((ordinaryContour k (h x)).openSide z .left).isOpen h3 hcomp
      refine ⟨hsp.1, hsp.2.2.1, hsp.2.1, hsp.2.2.2, ?_⟩
      rw [h4]
      exact h5.1.2
    have hG : readSigma P F ≤ (inferInstance : MeasurableSpace Ω) :=
      MeasurableSpace.generateFrom_le fun _ h => h.1
    have hv := aemeasurable_windowVar (readSigma P F) hG hJP hM0 φ hgood
    have hm : AEMeasurable (fun x => M x φ) (J.restrict (T K)) :=
      ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable (hM.mono_ac hJP)).restrict
    have hcg : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
      unfold charGaussian
      fun_prop
    exact ⟨(hcg.measurable.comp_aemeasurable (hm.prodMk hv.1)).aestronglyMeasurable,
      hv.2.mono fun x hx => norm_charGaussian_le _ _ hx⟩
  have hpiece : ∀ K ⊆ I, ∫ x in T K, a x * b x ∂J = ∫ x in T K, c x * b x ∂J := by
    intro K hK
    have e1 : ∀ v : Ω → ℂ, ∫ x in T K, v x * b x ∂J
        = ∫ x in T K, v x * cis (u x (ψ K)) ∂J := by
      intro v
      refine setIntegral_congr_ae (hT K) ?_
      filter_upwards [hsum K hK] with x h1 h2
      exact congrArg (fun r => v x * cis r) (h1 h2.2)
    rw [e1 a, e1 c, ← setIntegral_congr_set (hTK K hK), ← setIntegral_congr_set (hTK K hK)]
    exact key φ (ψ K) (A ∩ E K) (hA.inter (hE K))
  rw [hTU,
    integral_biUnion_finset _ (fun K _ => hT K) hTdisj
      (fun K hK => hint K (Finset.mem_powerset.1 hK) a ham.restrict
        (Eventually.of_forall fun x => (hnorm x).1)),
    integral_biUnion_finset _ (fun K _ => hT K) hTdisj
      (fun K hK => hint K (Finset.mem_powerset.1 hK) c (hcm K (Finset.mem_powerset.1 hK)).1
        (hcm K (Finset.mem_powerset.1 hK)).2)]
  exact Finset.sum_congr rfl fun K hK => hpiece K (Finset.mem_powerset.1 hK)

end IGBlueprint.Lib.N34_4
