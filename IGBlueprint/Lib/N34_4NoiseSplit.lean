import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_4GivenShift
import IGBlueprint.Lib.N34_4CharShift
import IGBlueprint.Lib.N34_4CharRead
import IGBlueprint.Lib.N34_4SideRead

/-!
# The splitting of the noise of node 34.4

`noise_split`: given the walls, the disk field of the right lens is Gaussian and
uncorrelated with the field off the disk; if its law is already the plain one, it is
independent of the walls and of the field off the disk. One input is not proved here and
is carried as a hypothesis, `DiskJointAt`: the joint characteristic function of the walls,
the field off the disk and a test in the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The joint characteristic function of the walls, the field off the disk and a test
in the disk: that of the plain law times the phase of a mean which depends on the walls,
and the window of the disk lens is a function of the walls. -/
def DiskJointAt (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (w : ℂ) : Prop :=
    ∃ M : Walls → HField, Measurable M ∧
      AEMeasurable (fun x => (wallData L R x,
        offDisk (rightLens k z w L R x) z (wallSection k L h x))) (rightEvent k P z h w) ∧
      (∃ δ : Walls → Window, Measurable δ ∧ ∀ᵐ x ∂(rightEvent k P z h w),
        (offDisk (rightLens k z w L R x) z (wallSection k L h x)).dom
          = δ (wallData L R x)) ∧
      ∀ (φ : HTest) (I : Finset PlaneTest) (t : PlaneTest → ℝ) (A : Set Walls),
        MeasurableSet A →
        ∫ x in wallData L R ⁻¹' A,
            cis ((rightLens k z w L R x).unsigned k z (wallSection k L h x) φ) *
            cis (∑ χ ∈ I, t χ *
              (offDisk (rightLens k z w L R x) z (wallSection k L h x)).read χ)
            ∂(rightEvent k P z h w)
          = (∫ g, cis (g φ) ∂(plainHeights (dual k)).law) *
            ∫ x in wallData L R ⁻¹' A,
              cis (M (wallData L R x) φ) *
              cis (∑ χ ∈ I, t χ *
                (offDisk (rightLens k z w L R x) z (wallSection k L h x)).read χ)
              ∂(rightEvent k P z h w)

/-- The off-disk patch is conditioned on as a whole. -/
theorem disk_char (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : Recovers (rightEvent k P z h w) (wallData L R)
      (fun x => (rightLens k z w L R x).chartCode))
    (hF : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
      (rightEvent k P z h w))
    (hdisj : ∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
      (points ((ordinaryContour k (h x)).openSide z .right)))
    (hJ : DiskJointAt k P z h L R w) :
    ∃ M : Walls × Patch → HField, Measurable M ∧
      AEMeasurable (fun x => (wallData L R x,
        offDisk (rightLens k z w L R x) z (wallSection k L h x))) (rightEvent k P z h w) ∧
      ∀ (φ : HTest) (A : Set (Walls × Patch)), MeasurableSet A →
        ∫ x in (fun x => (wallData L R x,
              offDisk (rightLens k z w L R x) z (wallSection k L h x))) ⁻¹' A,
            cis ((rightLens k z w L R x).unsigned k z (wallSection k L h x) φ)
            ∂(rightEvent k P z h w)
          = (∫ g, cis (g φ) ∂(plainHeights (dual k)).law) *
            ∫ x in (fun x => (wallData L R x,
                offDisk (rightLens k z w L R x) z (wallSection k L h x))) ⁻¹' A,
              cis (M (wallData L R x,
                offDisk (rightLens k z w L R x) z (wallSection k L h x)) φ)
              ∂(rightEvent k P z h w) := by
  obtain ⟨M, hM, hX, ⟨δ, hδ, hdom⟩, hc⟩ := hJ
  have : IsProbabilityMeasure P := hp
  have : IsFiniteMeasure (rightEvent k P z h w) := by
    unfold IGBlueprint.Lib.N34_3.rightEvent
    infer_instance
  refine ⟨fun q => M q.1, hM.comp measurable_fst, hX, fun φ A hA => ?_⟩
  set J := rightEvent k P z h w with hJ
  set W : Ω → Walls := wallData L R with hW
  set O : Ω → Patch := fun x => offDisk (rightLens k z w L R x) z (wallSection k L h x)
    with hO
  set F : Ω → HField := fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x)
    with hFF
  set c := ∫ g, cis (g φ) ∂(plainHeights (dual k)).law with hcdef
  have hOd : Measurable fun p : Patch => (p.dom, p.read) := comap_measurable _
  have hWm : AEMeasurable W J := hX.fst
  have hRm : AEMeasurable (fun x => (O x).read) J :=
    (measurable_snd.comp hOd).comp_aemeasurable hX.snd
  have hV : AEMeasurable (fun x => (W x, (O x).read)) J := hWm.prodMk hRm
  set V := hV.mk _ with hVdef
  have hVm : Measurable V := hV.measurable_mk
  have hVe : (fun x => (W x, (O x).read)) =ᵐ[J] V := hV.ae_eq_mk
  have hcm := measurable_cis_field φ
  set d : Ω → ℂ := fun x => cis (F x φ) - c * cis (M (W x) φ) with hd
  have hFc : AEStronglyMeasurable (fun x => cis (F x φ)) J :=
    (hcm.comp_aemeasurable hF).aestronglyMeasurable
  have hMc : AEStronglyMeasurable (fun x => cis (M (W x) φ)) J :=
    ((hcm.comp hM).comp_aemeasurable hWm).aestronglyMeasurable
  have hi1 : Integrable (fun x => cis (F x φ)) J :=
    Integrable.of_bound hFc 1 (ae_of_all _ fun x => (norm_cis _).le)
  have hi2 : Integrable (fun x => c * cis (M (W x) φ)) J :=
    (Integrable.of_bound hMc 1 (ae_of_all _ fun x => (norm_cis _).le)).const_mul c
  have hdi : Integrable d J := hi1.sub hi2
  have hzero : ∀ (I : Finset PlaneTest) (t : PlaneTest → ℝ) (B : Set Walls),
      MeasurableSet B → ∫ x in (fun x => (V x).1) ⁻¹' B,
        d x * cis (∑ χ ∈ I, t χ * (V x).2 χ) ∂J = 0 := by
    intro I t B hB
    have hset : (fun x => (V x).1) ⁻¹' B =ᵐ[J] W ⁻¹' B := by
      filter_upwards [hVe] with x e
      show ((V x).1 ∈ B) = (W x ∈ B)
      rw [← e]
    set S : Ω → ℂ := fun x => cis (∑ χ ∈ I, t χ * (O x).read χ) with hS
    have hSm : AEStronglyMeasurable S J := by
      have hs : Measurable fun r : PlaneTest → ℝ => ∑ χ ∈ I, t χ * r χ :=
        Finset.measurable_sum _ fun χ _ => (measurable_pi_apply χ).const_mul _
      have : Measurable fun r : PlaneTest → ℝ => cis (∑ χ ∈ I, t χ * r χ) := by
        unfold cis
        exact Complex.measurable_exp.comp
          ((Complex.measurable_ofReal.comp hs).mul_const _)
      exact (this.comp_aemeasurable hRm).aestronglyMeasurable
    have hbd : ∀ u : Ω → ℂ, Integrable u J → Integrable (fun x => u x * S x) J := by
      intro u hu
      refine Integrable.mono' hu.norm (hu.1.mul hSm) (ae_of_all _ fun x => ?_)
      rw [norm_mul, hS, norm_cis, mul_one]
    have e1 : ∫ x in (fun x => (V x).1) ⁻¹' B, d x * cis (∑ χ ∈ I, t χ * (V x).2 χ) ∂J
        = ∫ x in W ⁻¹' B, d x * S x ∂J := by
      rw [Measure.restrict_congr_set hset]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hVe] with x e
      simp only [hS, ← e]
    have e2 : (fun x => d x * S x)
        = fun x => cis (F x φ) * S x - c * (cis (M (W x) φ) * S x) := by
      funext x
      simp only [hd]
      ring
    have hMi : Integrable (fun x => cis (M (W x) φ)) J :=
      Integrable.of_bound hMc 1 (ae_of_all _ fun x => (norm_cis _).le)
    rw [e1, e2, integral_sub (hbd _ hi1).integrableOn
      ((hbd _ hMi).const_mul c).integrableOn, integral_const_mul, sub_eq_zero]
    exact hc φ I t B hB
  have hmA : ∃ B' : Set (Walls × (Window × (PlaneTest → ℝ))), MeasurableSet B' ∧
      (Prod.map id fun p : Patch => (p.dom, p.read)) ⁻¹' B' = A := by
    have hid : @Measurable (Walls × Patch) (Walls × Patch)
        (MeasurableSpace.comap (Prod.map id fun p : Patch => (p.dom, p.read)) inferInstance)
        _ id := by
      letI m : MeasurableSpace (Walls × Patch) :=
        MeasurableSpace.comap (Prod.map id fun p : Patch => (p.dom, p.read)) inferInstance
      have hg : Measurable (Prod.map (id : Walls → Walls) fun p : Patch => (p.dom, p.read)) :=
        comap_measurable _
      have h1 := (measurable_fst (α := Walls) (β := Window × (PlaneTest → ℝ))).comp hg
      have h2 := (measurable_snd (α := Walls) (β := Window × (PlaneTest → ℝ))).comp hg
      exact h1.prodMk (measurable_comap_iff.2 h2)
    exact hid hA
  obtain ⟨B', hB', rfl⟩ := hmA
  set ψ : Walls × (PlaneTest → ℝ) → Walls × (Window × (PlaneTest → ℝ)) :=
    fun q => (q.1, (δ q.1, q.2)) with hψ
  have hψm : Measurable ψ := measurable_fst.prodMk
    ((hδ.comp measurable_fst).prodMk measurable_snd)
  have hset : (fun x => (W x, O x)) ⁻¹'
      ((Prod.map id fun p : Patch => (p.dom, p.read)) ⁻¹' B') =ᵐ[J] V ⁻¹' (ψ ⁻¹' B') := by
    filter_upwards [hVe, hdom] with x e ed
    show ((W x, ((O x).dom, (O x).read)) ∈ B') = (ψ (V x) ∈ B')
    rw [← e]
    simp only [hψ]
    rw [show (O x).dom = δ (W x) from ed]
  have h0 := setIntegral_eq_zero_of_char hVm hdi hzero (ψ ⁻¹' B') (hψm hB')
  rw [← Measure.restrict_congr_set hset] at h0
  rw [integral_sub hi1.integrableOn hi2.integrableOn, integral_const_mul, sub_eq_zero] at h0
  exact h0

/-- The conditional law of the disk field: the plain law shifted by a mean. -/
theorem disk_gauss (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : Recovers (rightEvent k P z h w) (wallData L R)
      (fun x => (rightLens k z w L R x).chartCode))
    (hF : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
      (rightEvent k P z h w))
    (hdisj : ∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
      (points ((ordinaryContour k (h x)).openSide z .right)))
    (hJ : DiskJointAt k P z h L R w) :
    ∃ M : Walls × Patch → HField, Measurable M ∧
      Given (rightEvent k P z h w)
        (fun x => (wallData L R x,
          offDisk (rightLens k z w L R x) z (wallSection k L h x)))
        (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
        (fun q => (plainHeights (dual k)).law.map (fun g => g + M q)) := by
  obtain ⟨M, hM, hX, hc⟩ := disk_char k P z h L R hk hp hl hr hg hs w hb hF hdisj hJ
  have : IsProbabilityMeasure P := hp
  have : IsFiniteMeasure (rightEvent k P z h w) := by
    unfold IGBlueprint.Lib.N34_3.rightEvent
    infer_instance
  have := (plain_isProbability (dual k)).1
  exact ⟨M, hM, given_of_char hM hX hF hc⟩

/-- Given the walls the disk field is Gaussian, uncorrelated with the field off the
disk; if its law is already the plain one, it is independent of both. -/
theorem noise_split (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : Recovers (rightEvent k P z h w) (wallData L R)
      (fun x => (rightLens k z w L R x).chartCode))
    (hF : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
      (rightEvent k P z h w))
    (hlaw : (rightEvent k P z h w).map
        (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x)) =
      (rightEvent k P z h w) univ • (plainHeights (dual k)).law)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hJ : (∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
        (points ((ordinaryContour k (h x)).openSide z .right))) →
      DiskJointAt k P z h L R w) :
    Given (rightEvent k P z h w)
      (fun x => (wallData L R x,
        offDisk (rightLens k z w L R x) z (wallSection k L h x)))
      (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
      (fun _ => (plainHeights (dual k)).law) := by
  have hdisj : ∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
      (points ((ordinaryContour k (h x)).openSide z .right)) := by
    filter_upwards [ae_atArea k hk P z h L (π/2) h32_2 hl] with x hx
    exact openSides_disjoint hx z
  obtain ⟨M, hM, h1⟩ := disk_gauss k P z h L R hk hp hl hr hg hs w hb hF hdisj (hJ hdisj)
  have : IsProbabilityMeasure P := hp
  have : IsFiniteMeasure (rightEvent k P z h w) := by
    unfold IGBlueprint.Lib.N34_3.rightEvent
    infer_instance
  obtain ⟨hμ, hne⟩ := plain_isProbability (dual k)
  exact given_of_shift hM h1 hlaw hne

end IGBlueprint.Lib.N34_4
