import IGBlueprint.S72Cone
import IGBlueprint.S24Coordinate
import IGBlueprint.Lib.N72_8FinKnw
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N42_4FinChd
import IGBlueprint.Lib.N27_3ShoreTests
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N66_3FinSpl
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N46_1GapLaw
import IGBlueprint.Lib.N11_4FreeModel
import IGBlueprint.Lib.N72_5FinArg
import IGBlueprint.Lib.N72_6FinFib

/-!
# Imaginary Geometry IV, Theorems 4.1 and 4.6: the law of the counterflow line given its two sides

The print: given the two sides, the counterflow line is, independently in each component between them which
does not trace the boundary of the domain and which it visits, a chordal SLE_κ'(κ'/2-4; κ'/2-4), from the
last point of the component boundary traced by the left side to the first.

`n72_1` says this through `ConeProfile.componentLaw`. The theorems below write it out. The parameter `p.K`
is κ'. The sides run from the singular point to the opening, so in a chamber `C` the line goes from the
later contact `C.enter` to the earlier contact `C.leave`.

What Theorems 4.1 and 4.6 say beyond P10a, P10b and these statements:
* a side is the flow line of its angle only up to its first hit of the circle (in a Jordan domain: up to the
  first exit from every compact window). Afterwards it follows walks of that angle (`ConeProfile.Graph`);
* the boundary data are those of the words of `ConeProfile.good`, not of every field whose counterflow line
  is fully branchable;
* the names of the angles are exchanged: the print gives the left side the angle π/2, here `Side.left` carries
  -π/2 and `Side.right` carries π/2;
* the conditioning is on the sides in the cover (`p.banks`), not on their images in the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-- The chart boundary of a chamber has an interval which goes to the circle. -/
def TracesCircle (f : SphereMap) : Prop :=
  (interior {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc}).Nonempty

/-- Chordal SLE_K(K/2-4; K/2-4) in the upper half-plane from `0` to `∞`, the two force points beside `0`. -/
def criticalLaw (K : ℝ) : Measure Curve := (paired K (criticalPair K)).map Prod.fst

/-! ### Facts used by all three -/

/-- An almost sure property of the two sides holds for almost every value under their law. It is
read off a conditional law of the disk pair given the sides. -/
private theorem sides_law {P : Measure DiskPair} [IsFiniteMeasure P] {F : DiskPair → BankPair}
    {κ : BankPair → Measure DiskPair} (h : Given P F id κ) {Q : BankPair → Prop}
    (hQ : ∀ᵐ x ∂P, Q (F x)) : ∀ᵐ Z ∂P.map F, Q Z := by
  obtain ⟨hF, -, hκ, hprob, hdis⟩ := h
  set g := hF.mk F with hg
  have hgm : Measurable g := hF.measurable_mk
  have hmap : P.map F = P.map g := Measure.map_congr hF.ae_eq_mk
  rw [hmap] at hκ hprob ⊢
  set k := hκ.mk κ with hk
  have hkm : Measurable k := hκ.measurable_mk
  have hkk : ∀ᵐ Z ∂P.map g, κ Z = k Z := hκ.ae_eq_mk
  have hQg : ∀ᵐ x ∂P, Q (g x) := by
    filter_upwards [hQ, hF.ae_eq_mk] with x a b
    rwa [← show F x = g x from b]
  -- the measurable hull of the failure set
  set N := toMeasurable P {x | ¬Q (g x)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hQg
  have key : ∀ B : Set DiskPair, MeasurableSet B → ∀ A : Set BankPair, MeasurableSet A →
      P (g ⁻¹' A ∩ B) = ∫⁻ Z in A, k Z B ∂P.map g := by
    intro B hB A hA
    have h1 := hdis A B hA hB
    have h2 : P {ω | F ω ∈ A ∧ id ω ∈ B} = P (g ⁻¹' A ∩ B) := by
      refine measure_congr ?_
      filter_upwards [hF.ae_eq_mk] with x e
      show (F x ∈ A ∧ x ∈ B) = (g x ∈ A ∧ x ∈ B)
      rw [show F x = g x from e]
    have e1 : ∫⁻ Z in A, k Z B ∂P.map g = ∫⁻ x in g ⁻¹' A, k (g x) B ∂P :=
      setLIntegral_map hA (show Measurable (fun Z => k Z B) from (Measure.measurable_coe hB).comp hkm) hgm
    rw [← h2, h1, e1]
    have h3 : (F ⁻¹' A : Set DiskPair) =ᵐ[P] g ⁻¹' A := by
      filter_upwards [hF.ae_eq_mk] with x e
      show (F x ∈ A) = (g x ∈ A)
      rw [show F x = g x from e]
    rw [setLIntegral_congr h3]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hF.ae_eq_mk, ae_of_ae_map hgm.aemeasurable hkk] with x e e'
    rw [show F x = g x from e, e']
  have h0 : ∀ᵐ Z ∂P.map g, k Z N = 0 := by
    have h1 := key N hNm univ MeasurableSet.univ
    rw [preimage_univ, univ_inter, hN0, setLIntegral_univ] at h1
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hNm).comp hkm)).1 h1.symm
  -- the disk pair given the sides lies over these sides
  have hfib : ∀ᵐ Z ∂P.map g, k Z (g ⁻¹' {Z}ᶜ) = 0 := by
    have hdiag : MeasurableSet {q : BankPair × DiskPair | g q.2 ≠ q.1} :=
      (measurableSet_eq_fun (hgm.comp measurable_snd) measurable_fst).compl
    have hpair : Measurable (fun x : DiskPair => (g x, x)) := hgm.prodMk measurable_id
    have hsub : ∀ A : Set BankPair, MeasurableSet A → ∀ B : Set DiskPair, MeasurableSet B →
        (P.map (fun x => (g x, x))) (A ×ˢ B) = ∫⁻ Z in A, k Z B ∂P.map g := by
      intro A hA B hB
      rw [Measure.map_apply hpair (hA.prod hB)]
      exact key B hB A hA
    have hprobk : ∀ᵐ Z ∂P.map g, IsProbabilityMeasure (k Z) := by
      filter_upwards [hprob, hkk] with Z a b
      rwa [← b]
    -- a version of the kernel which is a probability everywhere
    let k' : Kernel BankPair DiskPair :=
      ⟨fun Z => if k Z univ = 1 then k Z else P.map (fun x => x) , by
        refine Measurable.ite ?_ hkm measurable_const
        exact ((Measure.measurable_coe MeasurableSet.univ).comp hkm) (measurableSet_singleton 1)⟩
    have hk' : ∀ᵐ Z ∂P.map g, k' Z = k Z := by
      filter_upwards [hprobk] with Z a
      show (if k Z univ = 1 then k Z else _) = k Z
      rw [ite_eq_left a.measure_univ]
    have : IsSFiniteKernel k' := by
      have : IsFiniteKernel k' := by
        refine ⟨⟨max 1 (P univ), max_lt ENNReal.one_lt_top (measure_lt_top _ _), fun Z => ?_⟩⟩
        show (if k Z univ = 1 then k Z else P.map (fun x => x)) univ ≤ _
        split_ifs with e
        · rw [e]; exact le_max_left _ _
        · rw [show (fun x : DiskPair => x) = id from rfl, Measure.map_id]; exact le_max_right _ _
      infer_instance
    have hcomp : P.map (fun x => (g x, x)) = (P.map g) ⊗ₘ k' := by
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [hsub A hA B hB, Measure.compProd_apply_prod hA hB]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hk'] with Z e
      rw [e]
    have h1 : (P.map (fun x => (g x, x))) {q | g q.2 ≠ q.1} = 0 := by
      rw [Measure.map_apply hpair hdiag]
      simp
    rw [hcomp, Measure.compProd_apply hdiag] at h1
    have h2 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hdiag)).1 h1
    filter_upwards [h2, hk'] with Z a b
    rw [b] at a
    exact a
  have hprobk : ∀ᵐ Z ∂P.map g, IsProbabilityMeasure (k Z) := by
    filter_upwards [hprob, hkk] with Z a b
    rwa [← b]
  filter_upwards [h0, hfib, hprobk] with Z a b c
  have h1 : k Z (N ∪ g ⁻¹' {Z}ᶜ) = 0 := measure_union_null a b
  obtain ⟨x, hx⟩ : (N ∪ g ⁻¹' {Z}ᶜ)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro e
    rw [e, measure_univ] at h1
    exact one_ne_zero h1
  rw [compl_union] at hx
  have h2 : g x = Z := by simpa using hx.2
  have h3 : Q (g x) := by
    by_contra h
    exact hx.1 (subset_toMeasurable _ _ h)
  rwa [h2] at h3

private theorem sides_shape (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂p.markedLaw, p.shape x (p.banks x) :=
  ((n72_1 p hp hr).2.1 (fun _ _ => univ) (fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _)).mono
    fun _ hx => hx.1

private theorem injective_neg : Function.Injective (dilation (-1)) := by
  intro x y h
  have key : ∀ u : Sph, dilation (-1) (dilation (-1) u) = u := fun u => by
    show OnePoint.map _ (OnePoint.map _ u) = u
    rw [← Function.comp_apply (f := OnePoint.map _), ← OnePoint.map_comp]
    have e : ((fun z : ℂ => ((-1 : ℝ) : ℂ) * z) ∘ fun z : ℂ => ((-1 : ℝ) : ℂ) * z) = id := by
      funext z; simp
    rw [e, OnePoint.map_id, id]
  rw [← key x, ← key y, h]

private theorem neg_disc : dilation (-1) '' disc = disc := by
  have key : ∀ y ∈ disc, dilation (-1) y ∈ disc := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨((-1 : ℝ) : ℂ) * z, ?_, rfl⟩
    simpa [D] using hz
  have inv : ∀ y ∈ disc, dilation (-1) (dilation (-1) y) = y := by
    rintro _ ⟨z, -, rfl⟩
    show pt (((-1 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * z)) = pt z
    congr 1
    simp
  refine Subset.antisymm (image_subset_iff.2 key) fun y hy => ?_
  exact ⟨dilation (-1) y, key y hy, inv y hy⟩

/-- A component stays a component under a map which is continuous and one-to-one on a compact set. -/
private theorem comp_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [T2Space X] {h : X → Y} {K A U : Set X} (hK : IsCompact K) (hc : ContinuousOn h K) (hi : InjOn h K)
    (hA : A ⊆ K) (hU : IsComp A U) : IsComp (h '' A) (h '' U) := by
  obtain ⟨w, hw, rfl⟩ := hU
  have : Nonempty X := ⟨w⟩
  refine ⟨h w, mem_image_of_mem _ hw, Subset.antisymm ?_ ?_⟩
  · exact (isPreconnected_connectedComponentIn.image h
      (hc.mono ((connectedComponentIn_subset _ _).trans hA))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hw))
      (image_mono (connectedComponentIn_subset _ _))
  · set g := Function.invFunOn h K
    have hg : ∀ x ∈ K, g (h x) = x := fun x hx => hi.leftInvOn_invFunOn hx
    have hgc : ContinuousOn g (h '' K) := by
      rw [continuousOn_iff_isClosed]
      intro t ht
      refine ⟨h '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        rw [mem_preimage, hg x hx] at hy
        exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, x, hx, rfl⟩
      · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, -⟩
        exact ⟨by rw [mem_preimage, hg x hx]; exact hxt, x, hx, rfl⟩
    set V := connectedComponentIn (h '' A) (h w)
    have hVA : V ⊆ h '' A := connectedComponentIn_subset _ _
    have h1 : g '' V ⊆ connectedComponentIn A w := by
      refine (isPreconnected_connectedComponentIn.image g
        (hgc.mono (hVA.trans (image_mono hA)))).subset_connectedComponentIn ?_ ?_
      · exact ⟨h w, mem_connectedComponentIn (mem_image_of_mem _ hw), hg w (hA hw)⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hVA hy
        rwa [hg x (hA hx)]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hVA hy
    refine ⟨x, ?_, rfl⟩
    have := h1 ⟨h x, hy, rfl⟩
    rwa [hg x (hA hx)] at this

private theorem cone_maps : MapsTo coneProjection (closure half) (closure disc) := by
  intro y hy
  rw [Lib.N46_1.closure_disc]
  rcases Lib.N29_5.closure_half ▸ hy with rfl | ⟨w, hw, rfl⟩
  · rw [Lib.N72_7Fin.cone_pole]
    exact ⟨1, by simp, rfl⟩
  · by_cases h0 : w = 0
    · subst h0
      rw [Lib.N72_5Fin.cone_zero]
      exact ⟨0, by simp, rfl⟩
    · rw [Lib.N72_6Fin.cone_pt h0]
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
      have h4 : (coverTurn w).re = -w.im / Complex.normSq w := by
        simp [coverTurn, Complex.div_re, neg_div]
      rw [h4]
      exact div_nonpos_of_nonpos_of_nonneg (by simpa using hw) (Complex.normSq_nonneg _)

/-- What the two sides have almost surely, in the projected picture. -/
private structure Sides (Z : BankPair) : Prop where
  closed : Z.closed ⊆ closure half
  isClosed : IsClosed Z.closed
  cont : ContinuousOn coneProjection Z.closed
  inj : InjOn coneProjection Z.occupied
  chamber : ∀ C ∈ Z.disks, C.U ⊆ half ∧ IsComp (disc \ coneProjection '' Z.rim) (coneProjection '' C.U)

private theorem sides_of_shape (p : ConeProfile) {x : DiskPair} {Z : BankPair} (h : p.shape x Z) :
    Sides Z := by
  obtain ⟨-, -, henc, hcont, hinj, hcomp, -⟩ := h
  obtain ⟨hord, -, hsub, hhalf⟩ := henc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -, -⟩ := hord
  refine ⟨hsub, hcl, Lib.N17_2Rev.continuous_dilation_neg_one.comp_continuousOn hcont,
    injective_neg.comp_injOn hinj, fun C hC => ⟨hhalf C hC, ?_⟩⟩
  have h1 := comp_image (h := dilation (-1)) (K := univ) isCompact_univ
    Lib.N17_2Rev.continuous_dilation_neg_one.continuousOn injective_neg.injOn (subset_univ (disc \ coverDisk Complex.I '' Z.rim)) (hcomp C hC)
  rw [image_sdiff injective_neg, neg_disc, ← image_comp, ← image_comp] at h1
  exact h1

/-- The law of the line in every chamber, read off the law of the disks. -/
private theorem pieces (p : ConeProfile) (hK : 4 < p.K) {Z : BankPair} {J : Measure DiskPair}
    (h : p.componentLaw Z J) :
    ∃ f : Chamber → SphereMap, ∃ γ : Chamber → DiskPair → Curve,
      (∀ C ∈ Z.disks, Z.fits C (f C) ∧
        (¬TracesCircle (f C) →
          HasLawOn J (γ C) (criticalLaw p.K) ∧
          ∀ᵐ x ∂J, (γ C x).trace ⊆ closure half ∧
            C.piece (p.lift x) = (γ C x).map (f C ∘ exchange))) ∧
      iIndepFun (fun C : {C : Chamber // C ∈ Z.disks ∧ ¬TracesCircle (f C)} => γ C.val) J := by
  have hK0 : 0 < p.K := by linarith
  obtain ⟨d, hd, hind⟩ := h
  have hw : (criticalPair p.K).legal := Lib.N42_4Fin.crit_legal hK
  have hG := Lib.N15_6.fieldGraph_graphPath hK0 hw.1
  refine ⟨fun C => (d C).f, fun C x => graphPath p.K (criticalPair p.K) (p.cellField (d C) x),
    fun C hC => ?_, ?_⟩
  · obtain ⟨hfit, -, -, hcrit, hlaw, hae⟩ := hd C hC
    refine ⟨hfit, fun ht => ?_⟩
    have hc := hcrit (not_nonempty_iff_eq_empty.1 ht)
    have hg : graphPath p.K ((d C).b.innerWord p.K) = graphPath p.K (criticalPair p.K) := by
      unfold graphPath FieldGraph
      rw [hc.2]
    rw [hc.2] at hlaw
    have hm : AEMeasurable (fun x => p.cellField (d C) x) J := hlaw.1.snd
    have hfield : J.map (fun x => p.cellField (d C) x) = (criticalPair p.K).field p.K := by
      rw [← Lib.N4_1.paired_snd' hK0 hw.1, ← hlaw.2,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.1]
      rfl
    refine ⟨⟨hG.1.comp_aemeasurable hm, ?_⟩, ?_⟩
    · show J.map (graphPath p.K (criticalPair p.K) ∘ fun x => p.cellField (d C) x) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hG.1.aemeasurable hm, hfield]
      show _ = (paired p.K (criticalPair p.K)).map Prod.fst
      rw [Lib.N27_3.paired_eq_map_graph hK0 hw.1]
      exact (Measure.map_map measurable_fst (hG.1.prodMk measurable_id)).symm
    · have h1 : ∀ᵐ g ∂(criticalPair p.K).field p.K,
          (graphPath p.K (criticalPair p.K) g).trace ⊆ closure half := by
        filter_upwards [Lib.N66_3Fin.graph_joint hK0 hw, Lib.N47_2FinLaw.graph_half hK0 hw] with g a1 a2
        rw [a1]; exact a2
      rw [← hfield] at h1
      rw [hg] at hae
      filter_upwards [ae_of_ae_map hm h1, hae] with x a1 a2
      exact ⟨a1, a2⟩
  · have h1 := hind.precomp (g := fun C : {C : Chamber // C ∈ Z.disks ∧ ¬TracesCircle (d C).f} =>
      (⟨C.1, C.2.1⟩ : Z.disks)) (fun a b e => Subtype.ext (congrArg (fun u : Z.disks => u.1) e))
    exact h1.comp (fun _ q => graphPath p.K (criticalPair p.K) q.2) fun _ => hG.1.comp measurable_snd

/-- The components. A chamber of the two sides projects to a component of the disk without the two sides,
the projection is one-to-one on the chambers, and the lifted line lies in the closed chambers and on the sides.
The lifted line projects to the line. -/
theorem p10c_components (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂p.markedLaw,
      let Z := p.banks x
      (∀ C ∈ Z.disks, C.U ⊆ half ∧ IsComp (disc \ coneProjection '' Z.rim) (coneProjection '' C.U)) ∧
      InjOn coneProjection Z.occupied ∧ (p.lift x).trace ⊆ Z.occupied ∪ Z.rim ∧
      ContinuousOn coneProjection (p.lift x).trace ∧ (p.lift x).map coneProjection = x.1.path := by

  filter_upwards [sides_shape p hp hr] with x hx
  have hS := sides_of_shape p hx
  obtain ⟨⟨-, -, -, -, hco, hmap⟩, -, henc, -⟩ := hx
  have htr : (p.lift x).trace ⊆ (p.banks x).closed := by
    rw [henc.2.1]
    exact fun y hy hmem => connectedComponentIn_subset _ _ hmem hy
  have hneg := Lib.N17_2Rev.continuous_dilation_neg_one
  refine ⟨hS.chamber, hS.inj, htr, hS.cont.mono htr, ?_⟩
  have e1 := Lib.N67_1Fin.map_map' (c := p.lift x) (F := coverDisk Complex.I) (G := dilation (-1))
    hco hneg.continuousOn
  have e2 := Lib.N67_1Fin.map_map' (c := x.1.path) (F := dilation (-1)) (G := dilation (-1))
    hneg.continuousOn hneg.continuousOn
  have e3 : dilation (-1) ∘ dilation (-1) = (id : SphereMap) := by
    funext u
    exact injective_neg (injective_neg (by
      show dilation (-1) (dilation (-1) (dilation (-1) (dilation (-1) u))) = dilation (-1) (dilation (-1) u)
      have key : ∀ v : Sph, dilation (-1) (dilation (-1) v) = v := fun v => by
        show OnePoint.map _ (OnePoint.map _ v) = v
        rw [← Function.comp_apply (f := OnePoint.map _), ← OnePoint.map_comp]
        have e : ((fun z : ℂ => ((-1 : ℝ) : ℂ) * z) ∘ fun z : ℂ => ((-1 : ℝ) : ℂ) * z) = id := by
          funext z; simp
        rw [e, OnePoint.map_id, id]
      rw [key, key]))
  rw [show coneProjection = dilation (-1) ∘ coverDisk Complex.I from rfl, ← e1, hmap, e2, e3,
    Lib.N1_1.map_id]

/-- **The conditional law of the counterflow line given its two sides.** In every chamber whose boundary
does not trace the circle, the piece of the line is the image of a chordal SLE_κ'(κ'/2-4; κ'/2-4) under a
chart of the chamber which sends `0` to `C.enter` and `∞` to `C.leave`. The pieces of different chambers
are independent. -/
theorem p10c (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    AEMeasurable p.banks p.markedLaw ∧
    Conditional p.markedLaw p.banks id fun Z J =>
      ∃ f : Chamber → SphereMap, ∃ γ : Chamber → DiskPair → Curve,
        (∀ C ∈ Z.disks, Z.fits C (f C) ∧
          (¬TracesCircle (f C) →
            HasLawOn J (γ C) (criticalLaw p.K) ∧
            ∀ᵐ x ∂J, (γ C x).trace ⊆ closure half ∧
              C.piece (p.lift x) = (γ C x).map (f C ∘ exchange))) ∧
        iIndepFun (fun C : {C : Chamber // C ∈ Z.disks ∧ ¬TracesCircle (f C)} => γ C.val) J := by

  obtain ⟨hm, -, κ, hκ, hae⟩ := n72_1 p hp hr
  exact ⟨hm, κ, hκ, hae.mono fun Z h => pieces p hp.1 h⟩

/-- The same in a Jordan domain `D = V + z`, the chart of P10b: `Φ` carries the chamber to a component of
`D` without the two sides, `G = Φ ∘ f ∘ exchange` is a conformal map of the half-plane onto it, and the
piece of the line is the image of the SLE under `G`. `Φ` is continuous along the piece and `G` along the SLE,
so the two curves in the last equality are the true images. -/
theorem p10c_jordan (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (F : SphereMap) (hF : Extended F disc (onSphere V)) (hFi : InjOn F (closure disc))
    (hFf : EqOn F (atInfinity f) disc) (z : ℂ) :
    let Φ : SphereMap := translate z ∘ F ∘ coneProjection
    let D : Region := translate z '' onSphere V
    Conditional p.markedLaw p.banks id fun Z J =>
      ∃ h : Chamber → SphereMap, ∃ γ : Chamber → DiskPair → Curve,
        (∀ C ∈ Z.disks, Z.fits C (h C) ∧
          (¬TracesCircle (h C) →
            let G : SphereMap := Φ ∘ h C ∘ exchange
            IsComp (D \ Φ '' Z.rim) (Φ '' C.U) ∧ IsUniformization G half (Φ '' C.U) ∧
            G (pt 0) = Φ C.enter ∧ G pole = Φ C.leave ∧
            HasLawOn J (γ C) (criticalLaw p.K) ∧
            ∀ᵐ x ∂J, (γ C x).trace ⊆ closure half ∧ ContinuousOn Φ (C.piece (p.lift x)).trace ∧
              ContinuousOn G (γ C x).trace ∧ (C.piece (p.lift x)).map Φ = (γ C x).map G)) ∧
        iIndepFun (fun C : {C : Chamber // C ∈ Z.disks ∧ ¬TracesCircle (h C)} => γ C.val) J := by

  intro Φ D
  obtain ⟨-, -, κ, hκ, hae⟩ := n72_1 p hp hr
  refine ⟨κ, hκ, ?_⟩
  have : IsProbabilityMeasure p.markedLaw := Lib.N72_8Fin.prob hp (Lib.N72_8Fin.low hp hr)
  filter_upwards [hae, sides_law hκ ((sides_shape p hp hr).mono fun x hx => sides_of_shape p hx)]
    with Z hZ hS
  obtain ⟨h, γ, hf, hind⟩ := pieces p hp.1 hZ
  refine ⟨h, γ, fun C hC => ⟨(hf C hC).1, fun ht => ?_⟩, hind⟩
  intro G
  obtain ⟨hlaw, hae⟩ := (hf C hC).2 ht
  obtain ⟨⟨⟨⟨hhalf, hCU, hbij, hfc, hfd⟩, hfcl⟩, hf0, hf1⟩, hfinj⟩ := (hf C hC).1.1
  -- the chart of the disk followed by the translation
  set Ψ : SphereMap := translate z ∘ F with hΨ
  have hHc : ContinuousOn Ψ (closure disc) :=
    (Lib.N30_2Trace.continuous_translate z).comp_continuousOn hF.2
  have htinj : Function.Injective (translate z) := by
    intro u v h
    exact (Option.map_injective (add_left_injective z)) h
  have hHi : InjOn Ψ (closure disc) := htinj.comp_injOn hFi
  have hΦ : Φ = Ψ ∘ coneProjection := rfl
  have hD : D = Ψ '' disc := by
    show translate z '' onSphere V = _
    rw [hΨ, image_comp, hF.1.2.2.1.image_eq]
  have hmapsΦ : MapsTo coneProjection Z.closed (closure disc) := fun y hy => cone_maps (hS.closed hy)
  have hΦc : ContinuousOn Φ Z.closed := by
    rw [hΦ]; exact hHc.comp hS.cont hmapsΦ
  have hUcl : C.U ⊆ Z.closed := fun y hy => Or.inl (mem_biUnion hC hy)
  have hex := Lib.N17_2Raw.mapsTo_exchange
  have hexh := Lib.N17_2Raw.mapsTo_exchange_half
  have hgc : ContinuousOn (h C ∘ exchange) (closure half) :=
    hfcl.comp Lib.N17_2Rev.continuous_exchange.continuousOn hex
  have hgh : MapsTo (h C ∘ exchange) half C.U := fun ζ hζ => hbij.mapsTo (hexh hζ)
  have hgcl : MapsTo (h C ∘ exchange) (closure half) Z.closed := fun ζ hζ =>
    closure_minimal hUcl hS.isClosed (hgh.closure_of_continuousOn hgc hζ)
  have hGdef : G = Φ ∘ (h C ∘ exchange) := rfl
  have hGc : ContinuousOn G (closure half) := by
    rw [hGdef]; exact hΦc.comp hgc hgcl
  -- the disk components
  have hcU : coneProjection '' C.U ⊆ disc := by
    obtain ⟨w, -, e⟩ := (hS.chamber C hC).2
    rw [e]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hrim : coneProjection '' Z.rim ⊆ closure disc :=
    image_subset_iff.2 fun y hy => hmapsΦ (Or.inr hy)
  have hΦim : ∀ A : Set Sph, Φ '' A = Ψ '' (coneProjection '' A) := fun A => by
    rw [hΦ, image_comp]
  have hcomp : IsComp (D \ Φ '' Z.rim) (Φ '' C.U) := by
    have h1 := comp_image (h := Ψ) (K := closure disc) isClosed_closure.isCompact hHc hHi
      (sdiff_subset.trans subset_closure) (hS.chamber C hC).2
    have e : Ψ '' (disc \ coneProjection '' Z.rim) = D \ Φ '' Z.rim := by
      rw [hD, hΦim]
      ext y
      constructor
      · rintro ⟨u, ⟨hu, hn⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hu, ?_⟩
        rintro ⟨v, hv, e⟩
        exact hn (hHi (hrim hv) (subset_closure hu) e ▸ hv)
      · rintro ⟨⟨u, hu, rfl⟩, hn⟩
        exact ⟨u, ⟨hu, fun hm => hn (mem_image_of_mem _ hm)⟩, rfl⟩
    rwa [e, ← hΦim] at h1
  -- the map onto the component
  have hΦinj : InjOn Φ C.U := by
    intro a ha b hb e
    exact hS.inj (mem_biUnion hC ha) (mem_biUnion hC hb)
      (hHi (subset_closure (hcU (mem_image_of_mem _ ha))) (subset_closure (hcU (mem_image_of_mem _ hb))) e)
  have hGbij : BijOn G half (Φ '' C.U) := by
    refine ⟨fun ζ hζ => mem_image_of_mem _ (hgh hζ), fun a ha b hb e => ?_, ?_⟩
    · have h1 := hΦinj (hgh ha) (hgh hb) e
      have h2 := hfinj (subset_closure (hexh ha)) (subset_closure (hexh hb)) h1
      exact Lib.N7_1C.exchange_injective h2
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hbij.surjOn hu
      exact ⟨exchange v, hexh hv, by rw [hGdef]; simp [Lib.N3_2.exchange_exchange]⟩
  have hGopen : IsOpen (Φ '' C.U) := by
    have hrimc : IsClosed (Φ '' Z.rim) := by
      have h1 : IsCompact Z.rim :=
        (Lib.N4_1.isCompact_trace (Z .left)).union (Lib.N4_1.isCompact_trace (Z .right))
      exact (h1.image_of_continuousOn (hΦc.mono fun y hy => Or.inr hy)).isClosed
    have hDo : IsOpen D := by
      have h1 : IsOpen (onSphere V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen
      have h2 : translate z '' onSphere V = translate (-z) ⁻¹' onSphere V := by
        have key : ∀ (a : ℂ) (u : Sph), translate (-a) (translate a u) = u := fun a u => by
          show OnePoint.map _ (OnePoint.map _ u) = u
          rw [← Function.comp_apply (f := OnePoint.map _), ← OnePoint.map_comp]
          have e : ((fun w : ℂ => w + -a) ∘ fun w : ℂ => w + a) = id := by
            funext w; simp
          rw [e, OnePoint.map_id, id]
        refine Subset.antisymm ?_ fun u hu => ⟨translate (-z) u, hu, ?_⟩
        · rintro _ ⟨u, hu, rfl⟩
          show translate (-z) (translate z u) ∈ onSphere V
          rwa [key]
        · have := key (-z) u
          rwa [neg_neg] at this
      show IsOpen (translate z '' onSphere V)
      rw [h2]
      exact h1.preimage (Lib.N30_2Trace.continuous_translate (-z))
    have : LocallyConnectedSpace Sph := inferInstance
    obtain ⟨w, -, e⟩ := hcomp
    rw [e]
    exact (hDo.sdiff hrimc).connectedComponentIn
  have hGcon : IsConnected (Φ '' C.U) := by
    rw [← hGbij.image_eq]
    exact hhalf.2.image _ (hGc.mono subset_closure)
  have hGdiff : ∀ ζ, pt ζ ∈ half → G (pt ζ) ≠ pole → DifferentiableAt ℂ (localCoord G) ζ := by
    intro ζ hζ _
    have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have hmemH : ∀ ξ : ℂ, pt ξ ∈ half ↔ ξ ∈ QuantumZipper.H := fun ξ =>
      ⟨fun ⟨a, ha, e⟩ => OnePoint.coe_injective e ▸ ha, fun h => ⟨ξ, h, rfl⟩⟩
    have hne : ∀ ξ ∈ QuantumZipper.H, ξ ≠ 0 := fun ξ hξ h => by
      rw [h] at hξ
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hξ)
    have hneg : ∀ ξ ∈ QuantumZipper.H, -ξ⁻¹ ∈ QuantumZipper.H := fun ξ hξ => by
      have h1 := hexh ((hmemH ξ).2 hξ)
      rw [Lib.N11_4F.exchange_pt (hne ξ hξ)] at h1
      exact (hmemH _).1 h1
    set w : ℂ → ℂ := fun ξ => localCoord (h C) (-ξ⁻¹) with hw
    have hfpt : ∀ ξ ∈ QuantumZipper.H, h C (pt (-ξ⁻¹)) = pt (w ξ) ∧ w ξ ∈ QuantumZipper.H := by
      intro ξ hξ
      obtain ⟨a, ha, e⟩ := (hS.chamber C hC).1 (hbij.mapsTo ((hmemH _).2 (hneg ξ hξ)))
      have e' : w ξ = a := by
        show value (h C (pt (-ξ⁻¹))) = a
        rw [← e]; rfl
      exact ⟨by rw [e', e], e' ▸ ha⟩
    have hq : ∀ v ∈ QuantumZipper.H, Complex.exp (coverTurn v) ∈ Metric.ball (0 : ℂ) 1 := by
      intro v hv
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
      have h4 : (coverTurn v).re = -v.im / Complex.normSq v := by
        simp [coverTurn, Complex.div_re, neg_div]
      rw [h4]
      have hv' : 0 < v.im := hv
      exact div_neg_of_neg_of_pos (neg_lt_zero.2 hv') (Complex.normSq_pos.2 (hne v hv))
    have hdisc : ∀ q ∈ Metric.ball (0 : ℂ) 1, pt q ∈ disc := fun q hq =>
      ⟨q, by simpa [IGBlueprint.D] using hq, rfl⟩
    have hFpt : ∀ q ∈ Metric.ball (0 : ℂ) 1, F (pt q) = pt (f q) := fun q hq => by
      rw [hFf (hdisc q hq)]; rfl
    have heq : localCoord G =ᶠ[𝓝 ζ] fun ξ => f (Complex.exp (coverTurn (w ξ))) + z := by
      filter_upwards [hHo.mem_nhds ((hmemH ζ).1 hζ)] with ξ hξ
      obtain ⟨e, hwξ⟩ := hfpt ξ hξ
      have h1 : G (pt ξ) = translate z (F (coneProjection (pt (w ξ)))) := by
        show translate z (F (coneProjection (h C (exchange (pt ξ))))) = _
        rw [Lib.N11_4F.exchange_pt (hne ξ hξ), e]
      show value (G (pt ξ)) = _
      rw [h1, Lib.N72_6Fin.cone_pt (hne _ hwξ), hFpt _ (hq _ hwξ)]
      rfl
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    have hζ0 : ζ ∈ QuantumZipper.H := (hmemH ζ).1 hζ
    have hwd : DifferentiableAt ℂ w ζ := by
      have h1 : DifferentiableAt ℂ (localCoord (h C)) (-ζ⁻¹) := by
        refine hfd _ ((hmemH _).2 (hneg ζ hζ0)) ?_
        rw [(hfpt ζ hζ0).1]
        exact OnePoint.coe_ne_infty _
      have h2 : DifferentiableAt ℂ (fun ξ : ℂ => -ξ⁻¹) ζ := (differentiableAt_inv (hne ζ hζ0)).neg
      exact DifferentiableAt.comp (f := fun ξ : ℂ => -ξ⁻¹) (g := localCoord (h C)) ζ h1 h2
    have hwH := (hfpt ζ hζ0).2
    have htd : DifferentiableAt ℂ (fun ξ => Complex.exp (coverTurn (w ξ))) ζ :=
      (((differentiableAt_const _).div hwd (hne _ hwH))).cexp
    have hfq : DifferentiableAt ℂ f (Complex.exp (coverTurn (w ζ))) := by
      have hq0 := hq _ hwH
      have h1 : DifferentiableAt ℂ (localCoord F) (Complex.exp (coverTurn (w ζ))) := by
        refine hF.1.2.2.2.2 _ (hdisc _ hq0) ?_
        rw [hFpt _ hq0]
        exact OnePoint.coe_ne_infty _
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hq0] with q hq'
      show f q = value (F (pt q))
      rw [hFpt q hq']; rfl
    exact (hfq.comp ζ htd).add_const z
  refine ⟨hcomp, ⟨hhalf, ⟨hGopen, hGcon⟩, hGbij, hGc.mono subset_closure, hGdiff⟩, ?_, ?_, hlaw, ?_⟩
  · show Φ (h C (exchange (pt 0))) = _
    rw [Lib.N17_2Ends.exchange_pt_zero, hf1]
  · have e : exchange pole = pt 0 := by
      have h1 := Lib.N3_2.exchange_exchange (pt 0)
      rwa [Lib.N17_2Ends.exchange_pt_zero] at h1
    show Φ (h C (exchange pole)) = _
    rw [e, hf0]
  · filter_upwards [hae] with x hx
    obtain ⟨htr, hpc⟩ := hx
    have hg1 : ContinuousOn (h C ∘ exchange) (γ C x).trace := hgc.mono htr
    have hptr : (C.piece (p.lift x)).trace = (h C ∘ exchange) '' (γ C x).trace := by
      rw [hpc, Lib.N62_6Fin.trace_map' hg1]
    have hin : (h C ∘ exchange) '' (γ C x).trace ⊆ Z.closed :=
      image_subset_iff.2 fun y hy => hgcl (htr hy)
    refine ⟨htr, hptr ▸ hΦc.mono hin, hGc.mono htr, ?_⟩
    rw [hpc, hGdef]
    exact Lib.N67_1Fin.map_map' hg1 (hΦc.mono hin)

end IGBlueprint.PrintedIV

