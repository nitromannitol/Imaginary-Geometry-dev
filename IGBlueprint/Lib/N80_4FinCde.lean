import IGBlueprint.Lib.N80_4FinBse
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N4_6Transfer

/-!
# Node 80.4, `FieldExtension`: the code of the field on the window of a cut, and kernels

Taken over from the other group (`proposals/open-pieces/80.4/P37_fieldExtension.lean`); text and names unchanged.
-/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross

/-- The window of the punctured domain, on which the extended field lives. -/
noncomputable abbrev Uinf (M : OuterObservation) : Window := win (pt ⁻¹' (M.region \ {pt 0}))

/-- The part of a code that belongs to the blocks inside the window `V`. -/
noncomputable def mask (V : Window) (c : Code) : Code := fun j =>
  if (block j.1 : Set ℂ) ⊆ V then c j else 0

/-- The open window inside a block. -/
def bwin (l : List Disc) : Window := ⟨interior (block l), isOpen_interior⟩

/-- A block fits in the window of a cut whose outer observation is `M`: it lies in the region of `M` and in the
component of the pole in the complement of the stub. -/
def Fit (M : OuterObservation) (l : List Disc) : Set AnnularCut :=
  {J | pt '' (block l : Set ℂ) ⊆ M.region ∧ pt '' (block l : Set ℂ) ⊆ connectedComponentIn J.stub.traceᶜ pole}

/-- The mask of a code by the window of a cut, written with the measurable condition `Fit`. -/
noncomputable def maskF (M : OuterObservation) (J : AnnularCut) (c : Code) : Code := fun j =>
  if J ∈ Fit M j.1 then c j else 0

/-- A code is good for a cut if it vanishes off the blocks that fit, and its part on each fitting block is the code
of a field. -/
def GoodF (M : OuterObservation) (J : AnnularCut) (c : Code) : Prop :=
  (∀ j : Index, J ∉ Fit M j.1 → c j = 0) ∧ ∀ l, J ∈ Fit M l → mask (bwin l) c ∈ range (code (bwin l))

/-- The almost sure description of a chain of cuts. -/
def ChainAE (M : OuterObservation) (s : ℕ → ℝ) (I : ℕ → AnnularCut) : Prop :=
  (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
    (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub

/-! ### General measure theory -/

/-- An almost sure property along a measurable map between standard Borel spaces holds almost everywhere under
the image measure, measurable or not. -/
theorem ae_map_of_ae {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (Q : Measure Ω) [SFinite Q] {f : Ω → Y} (hf : Measurable f) {P : Y → Prop}
    (h : ∀ᵐ ω ∂Q, P (f ω)) : ∀ᵐ y ∂Q.map f, P y := by
  have h' : ∀ᵐ y ∂Q.toFinite.map f, P y :=
    IGBlueprint.Lib.N4_6.ae_map_of_injOn hf measurable_id MeasurableSet.univ (injOn_id _)
      (ae_of_all _ fun _ => mem_univ _) (by rw [ae_toFinite]; exact h)
  exact ((absolutelyContinuous_toFinite Q).map hf).ae_le h'

/-- A measure-valued map that is almost everywhere measurable and almost everywhere a probability agrees almost
everywhere with a Markov kernel. -/
theorem exists_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (μ : Measure X) (f : X → Measure Y) (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (f x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂μ, κ x = f x := by
  set g := hf.mk f
  have hgm : Measurable g := hf.measurable_mk
  have hS : MeasurableSet {x | g x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hgm) (measurableSet_singleton 1)
  let κ : Kernel X Y := ⟨fun x => if g x univ = 1 then g x else Measure.dirac (Classical.arbitrary Y),
    Measurable.ite hS hgm measurable_const⟩
  refine ⟨κ, ⟨fun x => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (if g x univ = 1 then g x else _)
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  · filter_upwards [hf.ae_eq_mk, hp] with x h1 h2
    show (if g x univ = 1 then g x else _) = f x
    have h3 : g x = f x := h1.symm
    have h4 : g x univ = 1 := by rw [h3]; exact measure_univ
    rw [if_pos h4, h3]

/-- Disintegration along a map whose image measure is σ-finite. -/
theorem exists_disint {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] (R : Measure Ω) (F : Ω → X) (hF : Measurable F) [SigmaFinite (R.map F)] :
    ∃ K : Kernel X Ω, IsMarkovKernel K ∧ ∀ G : X × Ω → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (F ω, ω) ∂R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map F) := by
  obtain ⟨g, hg0, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite (R.map F) one_ne_zero
  have hgm' : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  have hFid : Measurable fun ω => (F ω, ω) := hF.prodMk measurable_id
  set w : Ω → ℝ≥0∞ := fun ω => (g (F ω) : ℝ≥0∞) with hw
  have hwm : Measurable w := hgm'.comp hF
  set ρ : Measure (X × Ω) := (R.withDensity w).map fun ω => (F ω, ω) with hρ
  have hfin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [hρ, Measure.map_apply hFid MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hw, ← lintegral_map hgm' hF]
    exact hgi.trans ENNReal.one_lt_top
  have hfst : ρ.fst = (R.withDensity w).map F := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hFid]; rfl
  refine ⟨ρ.condKernel, inferInstance, fun G hG => ?_⟩
  have hinv : Measurable fun x : X => ((g x : ℝ≥0∞))⁻¹ := hgm'.inv
  have hfm : Measurable fun z : X × Ω => G z * ((g z.1 : ℝ≥0∞))⁻¹ := hG.mul (hinv.comp measurable_fst)
  have key : ∫⁻ x, ∫⁻ ω, G (x, ω) * ((g x : ℝ≥0∞))⁻¹ ∂ρ.condKernel x ∂ρ.fst =
      ∫⁻ z, G z * ((g z.1 : ℝ≥0∞))⁻¹ ∂ρ := Measure.lintegral_condKernel hfm
  have hψ : Measurable fun x : X => ∫⁻ ω, G (x, ω) ∂ρ.condKernel x :=
    Measurable.lintegral_kernel_prod_right' (κ := ρ.condKernel) hG
  have hφ : Measurable fun x : X => (∫⁻ ω, G (x, ω) ∂ρ.condKernel x) * ((g x : ℝ≥0∞))⁻¹ := hψ.mul hinv
  have hcancel : ∀ x : X, ∀ a : ℝ≥0∞, (g x : ℝ≥0∞) * (a * ((g x : ℝ≥0∞))⁻¹) = a := fun x a => by
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (hg0 x).ne') ENNReal.coe_ne_top,
      mul_one]
  have hL : ∫⁻ x, ∫⁻ ω, G (x, ω) * ((g x : ℝ≥0∞))⁻¹ ∂ρ.condKernel x ∂ρ.fst =
      ∫⁻ x, ∫⁻ ω, G (x, ω) ∂ρ.condKernel x ∂(R.map F) := by
    calc _ = ∫⁻ x, (∫⁻ ω, G (x, ω) ∂ρ.condKernel x) * ((g x : ℝ≥0∞))⁻¹ ∂ρ.fst :=
          lintegral_congr fun x => lintegral_mul_const _ (hG.comp measurable_prodMk_left)
      _ = ∫⁻ x, (∫⁻ ω, G (x, ω) ∂ρ.condKernel x) * ((g x : ℝ≥0∞))⁻¹ ∂(R.withDensity w).map F := by
          rw [hfst]
      _ = ∫⁻ ω, (∫⁻ ω', G (F ω, ω') ∂ρ.condKernel (F ω)) * ((g (F ω) : ℝ≥0∞))⁻¹ ∂R.withDensity w :=
          lintegral_map hφ hF
      _ = ∫⁻ ω, w ω * ((∫⁻ ω', G (F ω, ω') ∂ρ.condKernel (F ω)) * ((g (F ω) : ℝ≥0∞))⁻¹) ∂R :=
          lintegral_withDensity_eq_lintegral_mul R hwm (hφ.comp hF)
      _ = ∫⁻ ω, ∫⁻ ω', G (F ω, ω') ∂ρ.condKernel (F ω) ∂R :=
          lintegral_congr fun ω => hcancel _ _
      _ = _ := (lintegral_map hψ hF).symm
  have hR : ∫⁻ z, G z * ((g z.1 : ℝ≥0∞))⁻¹ ∂ρ = ∫⁻ ω, G (F ω, ω) ∂R := by
    calc _ = ∫⁻ ω, G (F ω, ω) * ((g (F ω) : ℝ≥0∞))⁻¹ ∂R.withDensity w := by
          rw [hρ]; exact lintegral_map hfm hFid
      _ = ∫⁻ ω, w ω * (G (F ω, ω) * ((g (F ω) : ℝ≥0∞))⁻¹) ∂R :=
          lintegral_withDensity_eq_lintegral_mul R hwm (hfm.comp hFid)
      _ = _ := lintegral_congr fun ω => hcancel _ _
  exact hR.symm.trans (key.symm.trans hL)

/-- Two Markov kernels with the same integrals against a σ-finite measure agree almost everywhere. -/
theorem ae_eq_of_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [SigmaFinite μ] (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ G : X × Y → ℝ≥0∞, Measurable G →
      ∫⁻ x, ∫⁻ y, G (x, y) ∂κ x ∂μ = ∫⁻ x, ∫⁻ y, G (x, y) ∂η x ∂μ) :
    ∀ᵐ x ∂μ, κ x = η x := by
  obtain ⟨g, hg0, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hgm' : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  have hfin : IsFiniteMeasure (μ.withDensity fun x => (g x : ℝ≥0∞)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgi.trans ENNReal.one_lt_top⟩
  have he : ∀ (k : Kernel X Y) [IsMarkovKernel k] (s : Set (X × Y)), MeasurableSet s →
      ((μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ k) s =
        ∫⁻ x, ∫⁻ y, (g x : ℝ≥0∞) * s.indicator 1 (x, y) ∂k x ∂μ := by
    intro k _ s hs
    rw [Measure.compProd_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ hgm' (Kernel.measurable_kernel_prodMk_left (κ := k) hs)]
    refine lintegral_congr fun x => ?_
    have e : ∫⁻ y, s.indicator 1 (x, y) ∂k x = k x (Prod.mk x ⁻¹' s) := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hs)]; rfl
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, e]
    rfl
  have hc : (μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ κ = (μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ η := by
    ext s hs
    rw [he κ s hs, he η s hs]
    exact h _ ((hgm'.comp measurable_fst).mul (measurable_one.indicator hs))
  have hae := Kernel.ae_eq_of_compProd_eq hc
  exact (withDensity_absolutelyContinuous' hgm'.aemeasurable
    (ae_of_all _ fun x => ENNReal.coe_ne_zero.2 (hg0 x).ne')).ae_le hae

/-- The kernel that maps the law `K x` by the section `Φ (x, ·)`. -/
noncomputable def kmap {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsSFiniteKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) : Kernel X Y :=
  ⟨fun x => (K x).map fun ω => Φ (x, ω), by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have e : (fun x => ((K x).map fun ω => Φ (x, ω)) t) = fun x => K x (Prod.mk x ⁻¹' (Φ ⁻¹' t)) := by
      funext x
      rw [Measure.map_apply (f := fun ω => Φ (x, ω)) (hΦ.comp measurable_prodMk_left) ht]
      rfl
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (hΦ ht)⟩

theorem kmap_apply {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsSFiniteKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) (x : X) :
    kmap K Φ hΦ x = (K x).map fun ω => Φ (x, ω) := rfl

instance {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsMarkovKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) :
    IsMarkovKernel (kmap K Φ hΦ) :=
  ⟨fun x => by rw [kmap_apply]; infer_instance⟩

theorem lintegral_kmap {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : Kernel X Ω) [IsSFiniteKernel K] (Φ : X × Ω → Y) (hΦ : Measurable Φ) (x : X) (G : Y → ℝ≥0∞)
    (hG : Measurable G) : ∫⁻ y, G y ∂kmap K Φ hΦ x = ∫⁻ ω, G (Φ (x, ω)) ∂K x := by
  have hs : Measurable fun ω => Φ (x, ω) := hΦ.comp measurable_prodMk_left
  rw [kmap_apply]
  exact lintegral_map hG hs

/-- A disintegration formula for all measurable functions gives the conditional law in the sense of `Given`. -/
theorem given_of_disint {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (R : Measure Ω) (F : Ω → X)
    (hF : Measurable F) (K : Kernel X Ω) [IsMarkovKernel K]
    (hKR : ∀ G : X × Ω → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (F ω, ω) ∂R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map F)) :
    Given R F id ⇑K := by
  refine ⟨hF.aemeasurable, aemeasurable_id, K.measurable.aemeasurable, ae_of_all _ fun _ => inferInstance,
    fun A B hA hB => ?_⟩
  have hG : Measurable fun z : X × Ω => A.indicator (1 : X → ℝ≥0∞) z.1 * B.indicator (1 : Ω → ℝ≥0∞) z.2 :=
    ((measurable_one.indicator hA).comp measurable_fst).mul ((measurable_one.indicator hB).comp measurable_snd)
  have hS : MeasurableSet (F ⁻¹' A ∩ B) := (hF hA).inter hB
  have e1 : ∀ ω, (F ⁻¹' A ∩ B).indicator (1 : Ω → ℝ≥0∞) ω =
      A.indicator (1 : X → ℝ≥0∞) (F ω) * B.indicator (1 : Ω → ℝ≥0∞) ω := fun ω => by
    by_cases h1 : F ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  have e2 : ∀ x, ∫⁻ ω, A.indicator (1 : X → ℝ≥0∞) x * B.indicator (1 : Ω → ℝ≥0∞) ω ∂K x =
      A.indicator (fun x => K x B) x := fun x => by
    rw [lintegral_const_mul' _ _ (by by_cases h1 : x ∈ A <;> simp [h1]), lintegral_indicator_one hB]
    by_cases h1 : x ∈ A <;> simp [h1]
  calc R {ω | F ω ∈ A ∧ id ω ∈ B} = R (F ⁻¹' A ∩ B) := rfl
    _ = ∫⁻ ω, (F ⁻¹' A ∩ B).indicator 1 ω ∂R := (lintegral_indicator_one hS).symm
    _ = ∫⁻ ω, A.indicator (1 : X → ℝ≥0∞) (F ω) * B.indicator (1 : Ω → ℝ≥0∞) ω ∂R := lintegral_congr e1
    _ = ∫⁻ x, ∫⁻ ω, A.indicator (1 : X → ℝ≥0∞) x * B.indicator (1 : Ω → ℝ≥0∞) ω ∂K x ∂(R.map F) :=
        hKR _ hG
    _ = ∫⁻ x, A.indicator (fun x => K x B) x ∂(R.map F) := lintegral_congr e2
    _ = ∫⁻ ω, A.indicator (fun x => K x B) (F ω) ∂R :=
        lintegral_map ((Kernel.measurable_coe K hB).indicator hA) hF
    _ = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂R := by
        rw [← lintegral_indicator (hF hA)]; rfl

/-! ### Codes and windows -/

open scoped Distributions in
/-- A test function supported in a compact set, read in a larger window, is the same test function. -/
theorem asTest_supp {U V : Window} {K : TopologicalSpace.Compacts ℂ} (hKU : (K : Set ℂ) ⊆ U)
    (hKV : (K : Set ℂ) ⊆ V) (σ : 𝓓^{⊤}_{K}(ℂ, ℝ)) :
    asTest U (TestFunction.ofSupportedIn hKV σ) = TestFunction.ofSupportedIn hKU σ := by
  have hex : ∃ ψ : Test U, ∀ z, ψ z = (TestFunction.ofSupportedIn hKV σ : Test V) z :=
    ⟨TestFunction.ofSupportedIn hKU σ, fun z => rfl⟩
  have hs := Classical.epsilon_spec hex
  ext z
  exact hs z

/-- The code of a restricted field is the masked code. -/
theorem code_restrict {V U : Window} (hVU : V ≤ U) (h : Fld U) :
    code V (restrictField V h) = mask V (code U h) := by
  funext j
  by_cases hj : (block j.1 : Set ℂ) ⊆ V
  · have hjU : (block j.1 : Set ℂ) ⊆ U := hj.trans (SetLike.coe_subset_coe.2 hVU)
    simp only [code, mask, dif_pos hj, if_pos hj, dif_pos hjU]
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply hVU, asTest_supp hjU hj]
  · simp only [code, mask, dif_neg hj, if_neg hj]

theorem isCompact_trace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)

/-- The region of a cut is open. -/
theorem isOpen_region (J : AnnularCut) : IsOpen (pt ⁻¹' J.region) := by
  have h1 : IsOpen J.outer.region := by
    unfold OuterObservation.region
    exact (((isCompact_trace _).union (isCompact_trace _)).isClosed.isOpen_compl).connectedComponentIn
  have h2 : IsOpen (connectedComponentIn J.stub.traceᶜ pole) :=
    ((isCompact_trace _).isClosed.isOpen_compl).connectedComponentIn
  have e : J.region = J.outer.region ∩ connectedComponentIn J.stub.traceᶜ pole := by
    simp only [AnnularCut.region, AnnularCut.fill, Set.sdiff_compl]
  rw [e]
  exact IGBlueprint.Lib.SphereTopology.isOpen_preimage_pt (h1.inter h2)

/-- A block fits exactly when it lies in the window of the cut. -/
theorem fit_iff {M : OuterObservation} {J : AnnularCut} (hJ : J.outer = M) (l : List Disc) :
    J ∈ Fit M l ↔ (block l : Set ℂ) ⊆ J.window := by
  have e : J.region = M.region ∩ connectedComponentIn J.stub.traceᶜ pole := by
    rw [← hJ]; simp only [AnnularCut.region, AnnularCut.fill, Set.sdiff_compl]
  show _ ↔ (block l : Set ℂ) ⊆ interior (pt ⁻¹' J.region)
  rw [(isOpen_region J).interior_eq, e, preimage_inter, subset_inter_iff, ← image_subset_iff,
    ← image_subset_iff]
  exact Iff.rfl

theorem maskF_eq {M : OuterObservation} {J : AnnularCut} (hJ : J.outer = M) : maskF M J = mask J.window := by
  funext c j
  simp only [maskF, mask, fit_iff hJ]

/-- A basic piece of the sphere: a closed disc with rational centre and radius, or its image under
inversion. -/
def sb (i : (ℚ × ℚ × ℚ) × Bool) : Set Sph :=
  cond i.2 (invert '' (pt '' N4_5ZQ.cb i.1)) (pt '' N4_5ZQ.cb i.1)

/-- A finite union of basic pieces. -/
def sL (s : Finset ((ℚ × ℚ × ℚ) × Bool)) : Set Sph := ⋃ i ∈ s, sb i

/-- Every basic piece is compact and preconnected. -/
theorem sb_props (i : (ℚ × ℚ × ℚ) × Bool) : IsCompact (sb i) ∧ IsPreconnected (sb i) := by
  obtain ⟨q, b⟩ := i
  have h1 : IsCompact (pt '' N4_5ZQ.cb q) := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have h2 : IsPreconnected (pt '' N4_5ZQ.cb q) :=
    (convex_closedBall _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  cases b
  · exact ⟨h1, h2⟩
  · exact ⟨h1.image SphereTopology.continuous_invert,
      h2.image _ SphereTopology.continuous_invert.continuousOn⟩

theorem sL_union (s t : Finset ((ℚ × ℚ × ℚ) × Bool)) : sL (s ∪ t) = sL s ∪ sL t :=
  Finset.set_biUnion_union s t sb

theorem sL_single (i : (ℚ × ℚ × ℚ) × Bool) : sL {i} = sb i :=
  Finset.set_biUnion_singleton i sb

theorem isCompact_sL (s : Finset ((ℚ × ℚ × ℚ) × Bool)) : IsCompact (sL s) :=
  s.isCompact_biUnion fun i _ => (sb_props i).1

/-- Around a finite point of an open set there is a small rational disc inside the set. -/
theorem exists_cb_pt {O : Set Sph} (hO : IsOpen O) {z : ℂ} (hz : pt z ∈ O) :
    ∃ q, pt '' N4_5ZQ.cb q ∈ 𝓝 (pt z) ∧ pt '' N4_5ZQ.cb q ⊆ O := by
  obtain ⟨q, hq, hqO⟩ := N4_5ZQ.exists_cb (SphereTopology.isOpen_preimage_pt hO) (x := z) hz
  exact ⟨q, OnePoint.isOpenMap_coe.image_mem_nhds hq, image_subset_iff.2 hqO⟩

/-- Every point of an open subset of the sphere has a basic piece as neighbourhood inside the set. -/
theorem exists_sb {O : Set Sph} (hO : IsOpen O) {x : Sph} (hx : x ∈ O) :
    ∃ i, sb i ∈ 𝓝 x ∧ sb i ⊆ O := by
  induction x using OnePoint.rec with
  | infty =>
    have hO' : IsOpen (invert ⁻¹' O) := hO.preimage SphereTopology.continuous_invert
    have h0 : pt 0 ∈ invert ⁻¹' O := by
      show invert (pt 0) ∈ O
      rw [SphereTopology.invert_pt_zero]; exact hx
    obtain ⟨q, hq, hqO⟩ := exists_cb_pt hO' h0
    refine ⟨(q, true), ?_, ?_⟩
    · show invert '' (pt '' N4_5ZQ.cb q) ∈ 𝓝 (OnePoint.infty : Sph)
      have h2 : pt '' N4_5ZQ.cb q ∈ 𝓝 (invert (OnePoint.infty : Sph)) := by
        rw [show invert (OnePoint.infty : Sph) = pt 0 from SphereTopology.invert_pole]; exact hq
      have h1 : invert ⁻¹' (pt '' N4_5ZQ.cb q) ∈ 𝓝 (OnePoint.infty : Sph) :=
        SphereTopology.continuous_invert.continuousAt.preimage_mem_nhds h2
      exact mem_of_superset h1 fun y hy => ⟨invert y, hy, SphereTopology.invert_invert y⟩
    · show invert '' (pt '' N4_5ZQ.cb q) ⊆ O
      rintro _ ⟨y, hy, rfl⟩
      exact hqO hy
  | coe z =>
    obtain ⟨q, hq, hqO⟩ := exists_cb_pt hO (z := z) hx
    exact ⟨(q, false), hq, hqO⟩

/-- A finite union of basic pieces inside `W`, preconnected and containing `x₀`. -/
def GoodL (W : Set Sph) (x₀ : Sph) (s : Finset ((ℚ × ℚ × ℚ) × Bool)) : Prop :=
  sL s ⊆ W ∧ IsPreconnected (sL s) ∧ x₀ ∈ sL s

theorem goodL_union {W : Set Sph} {x₀ : Sph} {s t : Finset ((ℚ × ℚ × ℚ) × Bool)}
    (hs : GoodL W x₀ s) (ht : GoodL W x₀ t) : GoodL W x₀ (s ∪ t) := by
  unfold GoodL at *
  rw [sL_union]
  exact ⟨union_subset hs.1 ht.1, hs.2.1.union x₀ hs.2.2 ht.2.2 ht.2.1, Or.inl hs.2.2⟩

/-- A compact subset of a preconnected open subset `W` of the sphere is covered by a preconnected
finite union of basic pieces that lies in `W` and contains a given point of `W`. -/
theorem exists_L {W : Set Sph} (hW : IsOpen W) (hWc : IsPreconnected W) {x₀ : Sph} (hx₀ : x₀ ∈ W)
    {K : Set Sph} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ s, K ⊆ sL s ∧ sL s ⊆ W ∧ IsPreconnected (sL s) ∧ x₀ ∈ sL s := by
  let G : Set Sph := {x | ∃ s, GoodL W x₀ s ∧ sL s ∈ 𝓝 x}
  have memG : ∀ x, x ∈ G ↔ ∃ s, GoodL W x₀ s ∧ sL s ∈ 𝓝 x := fun x => Iff.rfl
  let V : Set Sph := {x | ∃ i, sb i ∈ 𝓝 x ∧ Disjoint (sb i) G}
  have memV : ∀ x, x ∈ V ↔ ∃ i, sb i ∈ 𝓝 x ∧ Disjoint (sb i) G := fun x => Iff.rfl
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨s, hs, hsx⟩ := (memG x).1 hx
    filter_upwards [interior_mem_nhds.2 hsx] with y hy
    exact (memG y).2 ⟨s, hs, mem_interior_iff_mem_nhds.1 hy⟩
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi, hd⟩ := (memV x).1 hx
    filter_upwards [interior_mem_nhds.2 hi] with y hy
    exact (memV y).2 ⟨i, mem_interior_iff_mem_nhds.1 hy, hd⟩
  have hGV : Disjoint G V := by
    rw [Set.disjoint_left]
    intro x hxG hxV
    obtain ⟨i, hi, hd⟩ := (memV x).1 hxV
    exact Set.disjoint_left.1 hd (mem_of_mem_nhds hi) hxG
  have hWGV : W ⊆ G ∪ V := by
    intro x hx
    obtain ⟨i, hi, hiW⟩ := exists_sb hW hx
    by_cases h : ∃ y ∈ sb i, y ∈ G
    · left
      obtain ⟨y, hy, hyG⟩ := h
      obtain ⟨s, hs, hys⟩ := (memG y).1 hyG
      refine (memG x).2 ⟨s ∪ {i}, ?_, ?_⟩
      · unfold GoodL at *
        rw [sL_union, sL_single]
        exact ⟨union_subset hs.1 hiW, hs.2.1.union y (mem_of_mem_nhds hys) hy (sb_props i).2,
          Or.inl hs.2.2⟩
      · rw [sL_union, sL_single]
        exact mem_of_superset hi subset_union_right
    · right
      exact (memV x).2 ⟨i, hi, Set.disjoint_left.2 fun y hy hyG => h ⟨y, hy, hyG⟩⟩
  obtain ⟨i₀, hi₀, hi₀W⟩ := exists_sb hW hx₀
  have hg₀ : GoodL W x₀ {i₀} := by
    unfold GoodL
    rw [sL_single]
    exact ⟨hi₀W, (sb_props i₀).2, mem_of_mem_nhds hi₀⟩
  have hx₀G : x₀ ∈ G := (memG x₀).2 ⟨{i₀}, hg₀, by rw [sL_single]; exact hi₀⟩
  have hWG : W ⊆ G := hWc.subset_left_of_subset_union hGo hVo hGV hWGV ⟨x₀, hx₀, hx₀G⟩
  have : Nonempty {s // GoodL W x₀ s} := ⟨⟨{i₀}, hg₀⟩⟩
  have hcov : K ⊆ ⋃ t : {s // GoodL W x₀ s}, interior (sL t.1) := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := (memG x).1 (hWG (hKW hx))
    exact mem_iUnion.2 ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.2 hsx⟩
  have hdir : Directed (· ⊆ ·) (fun t : {s // GoodL W x₀ s} => interior (sL t.1)) := by
    intro a b
    refine ⟨⟨a.1 ∪ b.1, goodL_union a.2 b.2⟩, interior_mono ?_, interior_mono ?_⟩
    · show sL a.1 ⊆ sL (a.1 ∪ b.1)
      rw [sL_union]; exact subset_union_left
    · show sL b.1 ⊆ sL (a.1 ∪ b.1)
      rw [sL_union]; exact subset_union_right
  obtain ⟨t, ht⟩ := hK.elim_directed_cover (fun t : {s // GoodL W x₀ s} => interior (sL t.1))
    (fun _ => isOpen_interior) hcov hdir
  exact ⟨t.1, ht.trans interior_subset, t.2.1, t.2.2.1, t.2.2.2⟩

/-- The set of curves whose complement component of the pole contains a given compact set is measurable. -/
theorem measurableSet_subset_cc {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {c : Curve | pt '' K ⊆ connectedComponentIn c.traceᶜ pole} := by
  rcases K.eq_empty_or_nonempty with h0 | ⟨k, hk⟩
  · subst h0
    simp only [image_empty, empty_subset, setOf_true]
    exact MeasurableSet.univ
  have e : {c : Curve | pt '' K ⊆ connectedComponentIn c.traceᶜ pole} =
      ⋃ s : Finset ((ℚ × ℚ × ℚ) × Bool), {c : Curve |
        (pt '' K ⊆ sL s ∧ IsPreconnected (sL s) ∧ pole ∈ sL s) ∧ Disjoint c.trace (sL s)} := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      have hk' : pt k ∈ connectedComponentIn c.traceᶜ pole := h (mem_image_of_mem pt hk)
      have hp : pole ∈ c.traceᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hk'⟩
      have hKc : IsCompact (pt '' K) := hK.image OnePoint.continuous_coe
      obtain ⟨s, h1, h2, h3, h4⟩ :=
        exists_L ((isCompact_trace c).isClosed.isOpen_compl.connectedComponentIn)
          isPreconnected_connectedComponentIn (mem_connectedComponentIn hp) hKc h
      exact ⟨s, ⟨h1, h3, h4⟩,
        Set.disjoint_left.2 fun y hy hy' => connectedComponentIn_subset _ _ (h2 hy') hy⟩
    · rintro ⟨s, ⟨h1, h3, h4⟩, h5⟩
      have hsub : sL s ⊆ c.traceᶜ := fun y hy hyt => Set.disjoint_left.1 h5 hyt hy
      exact h1.trans (h3.subset_connectedComponentIn h4 hsub)
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  show MeasurableSet ({_c : Curve | pt '' K ⊆ sL s ∧ IsPreconnected (sL s) ∧ pole ∈ sL s} ∩
    {c : Curve | Disjoint c.trace (sL s)})
  exact (MeasurableSet.const _).inter (N4_1.measurableSet_disjoint_trace (isCompact_sL s))

theorem measurableSet_fit (M : OuterObservation) (l : List Disc) : MeasurableSet (Fit M l) := by
  show MeasurableSet ({J : AnnularCut | pt '' (block l : Set ℂ) ⊆ M.region} ∩
    {J | pt '' (block l : Set ℂ) ⊆ connectedComponentIn J.stub.traceᶜ pole})
  exact (MeasurableSet.const _).inter (cut_stub (measurableSet_subset_cc (block l).isCompact))

theorem measurable_maskF (M : OuterObservation) : Measurable fun z : AnnularCut × Code => maskF M z.1 z.2 :=
  measurable_pi_iff.2 fun j => Measurable.ite (measurable_fst (measurableSet_fit M j.1))
    ((measurable_pi_apply j).comp measurable_snd) measurable_const

theorem window_le {J : AnnularCut} {A : Set Sph} (h : J.region ⊆ A) : J.window ≤ win (pt ⁻¹' A) :=
  fun _ hz => interior_mono (preimage_mono h) hz

/-- Along a chain, the `n`-th cut is almost surely good, has outer observation `M`, and its window lies in the
punctured domain. -/
theorem good_of_chain (p : PairParameters) (M : OuterObservation) (hm : M.matched p) (s : ℕ → ℝ)
    (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q] (hae : ∀ᵐ I ∂Q, ChainAE M s I) (n : ℕ) :
    ∀ᵐ J ∂(Q.map fun I => I n), GoodCut p J ∧ J.outer = M ∧ J.window ≤ Uinf M := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  refine ae_map_of_ae Q (measurable_pi_apply n) ?_
  filter_upwards [hae] with I hI
  obtain ⟨h1, h2, -⟩ := hI
  obtain ⟨hmk, hsep, hout, -⟩ := h1 n
  refine ⟨⟨hmk, hsep, by rw [hout]; exact hm⟩, hout, ?_⟩
  exact window_le ((subset_iUnion (fun k => (I k).region) n).trans h2.subset)

/-- A Markov kernel version of the code law of a cut. -/
theorem exists_codeKernel (p : PairParameters) (hLaw : LawCode p) (ν : Measure AnnularCut) [SigmaFinite ν]
    (hgood : ∀ᵐ J ∂ν, GoodCut p J) :
    ∃ κ : Kernel AnnularCut Code, IsMarkovKernel κ ∧ ∀ᵐ J ∂ν, κ J = (J.gaussian p).map (code J.window) := by
  obtain ⟨hprob, hmeas⟩ := hLaw ν.toFinite inferInstance (by rw [ae_toFinite]; exact hgood)
  rw [ae_toFinite] at hprob
  exact exists_version ν (fun J => (J.gaussian p).map (code J.window))
    (hmeas.mono_ac (absolutelyContinuous_toFinite ν)) (hprob.mono fun J _ => inferInstance)


end Piece

end IGBlueprint.Root80_4
