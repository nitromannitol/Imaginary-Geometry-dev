import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2StripPoisson
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N21_2PointTestCov
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N25_3Forward
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N15_1Simple
import QuantumZipper.Proofs.GFF.K3.GreenLower3
import SupercriticalConformalCovariance.ZBConformal.Pullback
import SupercriticalConformalCovariance.ZBConformal.Covariance
import SupercriticalConformalCovariance.Reversal.Inverse













/-! # Root of node 80.5 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem cut_outer : Measurable (fun I : AnnularCut => I.outer) := measurable_fst.comp cut_tuple
theorem cut_stub : Measurable (fun I : AnnularCut => I.stub) :=
  measurable_fst.comp (measurable_snd.comp cut_tuple)
theorem cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp cut_tuple)))
theorem cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))
theorem cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

/-- PIECE `EdgeAngle`, the words of the root of 79.1: on marked cuts the edge angle has a version measurable
in the cut and the height. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

theorem markov_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] (ν : Measure X)
    (K : X → Measure Y) (hK : AEMeasurable K ν) (hp : ∀ᵐ x ∂ν, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂ν, κ x = K x := by
  have hm := hK.measurable_mk
  have hs : MeasurableSet {x | hK.mk K x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let κ : Kernel X Y :=
    ⟨fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y),
      Measurable.ite hs hm measurable_const⟩
  have hκ : ∀ x, κ x = if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y) :=
    fun _ => rfl
  refine ⟨κ, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact h
    · exact measure_univ
  · filter_upwards [hK.ae_eq_mk, hp] with x hx hpx
    rw [hκ, ← hx, if_pos hpx.measure_univ]

theorem setLintegral_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F P) (g : X → ℝ≥0∞) (hg : AEMeasurable g (P.map F)) (A : Set X) (hA : MeasurableSet A) :
    ∫⁻ x in A, g x ∂P.map F = ∫⁻ ω in F ⁻¹' A, g (F ω) ∂P := by
  have h1 : (P.map F).restrict A = (P.restrict (F ⁻¹' A)).map F :=
    Measure.restrict_map_of_aemeasurable hF hA
  have h2 : AEMeasurable g ((P.restrict (F ⁻¹' A)).map F) := h1 ▸ hg.restrict
  rw [h1, lintegral_map' h2 hF.restrict]

theorem ae_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K m) {P : Y → Prop} (h : ∀ᵐ y ∂m.bind K, P y) : ∀ᵐ x ∂m, ∀ᵐ y ∂K x, P y := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN hK,
    lintegral_eq_zero_iff' (by exact (Measure.measurable_coe hN).comp_aemeasurable hK)] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

theorem measurable_stepSum (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).add ih

theorem slope_aemeasurable (hEdge : EdgeAngleBorel) (p : PairParameters) (M : OuterObservation)
    (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (h : ∀ᵐ I ∂lam', I.marked ∧ I.outer = M) :
    AEMeasurable (fun I : AnnularCut => I.slope p) lam' := by
  obtain ⟨θ, hθm, hθ⟩ := hEdge lam' inferInstance (h.mono fun I hI => hI.1)
  have hfl : Measurable (fun a : AnnularCut × ℝ => ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hy' : Measurable (fun a : AnnularCut × ℝ => a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    measurable_snd.sub (measurable_const.mul hfl)
  let gR : AnnularCut × ℝ → ℝ := fun a =>
    (if a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ) ∈ Ioo 0 fullTurn then
      (M.boundary).value (θ (a.1, a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ))) else 0)
      - ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgR : Measurable gR := by
    refine ((Measurable.ite (hy' measurableSet_Ioo) ?_ measurable_const).sub
      (hfl.mul_const _)).add (measurable_const.mul measurable_snd)
    exact (measurable_stepSum M.jumps).comp (hθm.comp (measurable_fst.prodMk hy'))
  have hfl2 : Measurable (fun a : AnnularCut × ℝ => ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      ((measurable_snd.sub (cut_driver.comp measurable_fst)).div_const _))
  let gL : AnnularCut × ℝ → ℝ := fun a =>
    (-π*chi p.q/2) + (if a.2 - fullTurn*((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ) < a.1.force
      then -lam p.q else lam p.q-p.r) - ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgL : Measurable gL := by
    refine ((measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)).sub
      (hfl2.mul_const _)).add (measurable_const.mul measurable_snd)
    exact measurableSet_lt (measurable_snd.sub (measurable_const.mul hfl2))
      (cut_force.comp measurable_fst)
  have hint : ∀ g : AnnularCut × ℝ → ℝ, Measurable g →
      Measurable (fun I : AnnularCut => AnnularCut.bankMean (fun y => g (I, y))) := by
    intro g hg
    have h2 : (0:ℝ) ≤ fullTurn := by
      unfold fullTurn; positivity
    simp only [AnnularCut.bankMean, intervalIntegral.integral_of_le h2]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) fullTurn))).measurable.div_const _
  refine ⟨fun I => (AnnularCut.bankMean (fun y => gL (I, y)) - AnnularCut.bankMean (fun y => gR (I, y)))/I.modulus,
    ((hint gL hgL).sub (hint gR hgR)).div cut_modulus, ?_⟩
  filter_upwards [h, hθ] with I hI hIθ
  have eL : (fun y => AnnularCut.leftHeight p I y+AnnularCut.γ p*y) = fun y => gL (I, y) := rfl
  have eR : (fun y => AnnularCut.rightHeight p I y+AnnularCut.γ p*y) = fun y => gR (I, y) := by
    funext y
    simp only [AnnularCut.rightHeight, AnnularCut.rightBank, gR, hIθ, hI.2]
  unfold AnnularCut.slope
  rw [eL, eR]



/-! ## The named pieces -/

/-- PIECE `DriftRead`: the limit slope is read from the cut at any one level. -/
def DriftRead (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ n, ∃ g : AnnularCut → ℝ, Measurable g ∧ ∀ᵐ x ∂R, annularLimit p x.1 = g (x.1 n)

/-- PIECE `DiskLimit`: along cuts closing on 0 with slopes tending to `c` the windowed fields are the
disk field with the logarithmic singularity of strength `c`. -/
def DiskLimit (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, StrictMono s → Tendsto s atTop atTop →
    ∀ (c : ℝ) (P : Measure (markedHistory M)), IsProbabilityMeasure P →
    (∀ n, Conditional P (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) →
    (∀ᵐ x ∂P, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub) →
    (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) →
    HasLawOn P (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0}))))

section Gff

open LQGMetric QuantumZipper

/-! ### Green forms along an exhaustion, and characteristic values

The first five statements are those of `Lib/N79_1DiscLimit` (commit 826e1658), copied because that
module is not on the base of this piece. -/

theorem tendsto_dualNormSq {V : ℕ → Set ℂ} {W : Set ℂ} (hmono : Monotone V) (hsub : ∀ n, V n ⊆ W)
    (hex : ∀ C, IsCompact C → C ⊆ W → ∀ᶠ n in atTop, C ⊆ V n) (μ : Measure ℂ) :
    Tendsto (fun n => dualNormSq (V n) (zeroSpace (V n)) μ) atTop (𝓝 (dualNormSq W (zeroSpace W) μ)) := by
  have hm : Monotone fun n => dualNormSq (V n) (zeroSpace (V n)) μ := fun a b h =>
    IGBlueprint.Lib.N21_2Fin.dualNormSq_domain_mono (hmono h) μ
  have e : ⨆ n, dualNormSq (V n) (zeroSpace (V n)) μ = dualNormSq W (zeroSpace W) μ := by
    refine le_antisymm (iSup_le fun n => IGBlueprint.Lib.N21_2Fin.dualNormSq_domain_mono (hsub n) μ)
      (iSup₂_le fun f hf => ?_)
    obtain ⟨n, hn⟩ := (hex (tsupport f) hf.1.2.1 hf.1.2.2).exists
    have hE : dirichletEnergyOn (V n) f = dirichletEnergyOn W f :=
      (IGBlueprint.Lib.N21_3.dirichletEnergyOn_eq_energyC hn).trans
        (IGBlueprint.Lib.N21_3.dirichletEnergyOn_eq_energyC hf.1.2.2).symm
    have hf' : f ∈ {f ∈ zeroSpace (V n) | 0 < dirichletEnergyOn (V n) f} :=
      ⟨⟨hf.1.1, hf.1.2.1, hn⟩, hE ▸ hf.2⟩
    refine le_trans ?_ (le_iSup _ n)
    rw [← hE]
    exact le_iSup₂ (f := fun g (_ : g ∈ {f ∈ zeroSpace (V n) | 0 < dirichletEnergyOn (V n) f}) =>
      ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn (V n) g)) f hf'
  exact e ▸ tendsto_atTop_iSup hm

theorem dualNormSq_add_lt_top (D : Set ℂ) (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : dualNormSq D (zeroSpace D) μ < ⊤) (hν : dualNormSq D (zeroSpace D) ν < ⊤) :
    dualNormSq D (zeroSpace D) (μ + ν) < ⊤ := by
  refine lt_of_le_of_lt (b := 2 * dualNormSq D (zeroSpace D) μ + 2 * dualNormSq D (zeroSpace D) ν)
    (iSup₂_le fun f hf => ?_) ?_
  swap
  · exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hμ, ENNReal.mul_lt_top ENNReal.ofNat_lt_top hν⟩
  have hi : ∀ κ : Measure ℂ, IsFiniteMeasure κ → Integrable f κ := fun κ _ =>
    hf.1.1.continuous.integrable_of_hasCompactSupport hf.1.2.1
  have hle : ∀ κ : Measure ℂ, ENNReal.ofReal ((∫ x, f x ∂κ) ^ 2 / dirichletEnergyOn D f)
      ≤ dualNormSq D (zeroSpace D) κ := fun κ =>
    le_iSup₂ (f := fun g (_ : g ∈ {f ∈ zeroSpace D | 0 < dirichletEnergyOn D f}) =>
      ENNReal.ofReal ((∫ x, g x ∂κ) ^ 2 / dirichletEnergyOn D g)) f hf
  have hE : 0 < dirichletEnergyOn D f := hf.2
  rw [integral_add_measure (hi μ inferInstance) (hi ν inferInstance)]
  set a := ∫ x, f x ∂μ
  set b := ∫ x, f x ∂ν
  have key : (a + b) ^ 2 / dirichletEnergyOn D f ≤
      2 * (a ^ 2 / dirichletEnergyOn D f) + 2 * (b ^ 2 / dirichletEnergyOn D f) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a - b)]) hE.le
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul_right (hle μ) _) (mul_le_mul_right (hle ν) _)

theorem tendsto_dualCov {V : ℕ → Set ℂ} {W : Set ℂ} (hmono : Monotone V) (hsub : ∀ n, V n ⊆ W)
    (hex : ∀ C, IsCompact C → C ⊆ W → ∀ᶠ n in atTop, C ⊆ V n) (μ ν : Measure ℂ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : dualNormSq W (zeroSpace W) μ < ⊤) (hν : dualNormSq W (zeroSpace W) ν < ⊤) :
    Tendsto (fun n => dualCov (V n) (zeroSpace (V n)) μ ν) atTop (𝓝 (dualCov W (zeroSpace W) μ ν)) := by
  have h : ∀ κ : Measure ℂ, dualNormSq W (zeroSpace W) κ < ⊤ →
      Tendsto (fun n => (dualNormSq (V n) (zeroSpace (V n)) κ).toReal) atTop
        (𝓝 (dualNormSq W (zeroSpace W) κ).toReal) := fun κ hκ =>
    (ENNReal.tendsto_toReal hκ.ne).comp (tendsto_dualNormSq hmono hsub hex κ)
  exact (((h _ (dualNormSq_add_lt_top W μ ν hμ hν)).sub (h μ hμ)).sub (h ν hν)).div_const 2

theorem tendsto_zeroGFFTestCov {V : ℕ → Set ℂ} {W : TopologicalSpace.Opens ℂ} (hmono : Monotone V)
    (hsub : ∀ n, V n ⊆ (W : Set ℂ)) (hex : ∀ C, IsCompact C → C ⊆ (W : Set ℂ) → ∀ᶠ n in atTop, C ⊆ V n)
    (hW : ZBAdmissible W) (f g : TestOn W) :
    Tendsto (fun n => zeroGFFTestCov (V n) f g) atTop (𝓝 (zeroGFFTestCov W f g)) := by
  have h : ∀ μ ν : Measure ℂ, IsAdmissibleDual W (zeroSpace W) μ → IsAdmissibleDual W (zeroSpace W) ν →
      Tendsto (fun n => dualCov (V n) (zeroSpace (V n)) μ ν) atTop (𝓝 (dualCov W (zeroSpace W) μ ν)) := by
    intro μ ν hμ hν
    have := hμ.1
    have := hν.1
    exact tendsto_dualCov hmono hsub hex μ ν hμ.2.2 hν.2.2
  exact (((h _ _ (hW f).1 (hW g).1).sub (h _ _ (hW f).1 (hW g).2)).sub (h _ _ (hW f).2 (hW g).1)).add
    (h _ _ (hW f).2 (hW g).2)

theorem integral_cis_gffLaw {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (φ : Test U) :
    ∫ k, cis (k φ) ∂gffLaw U m =
      cis (∫ z, m z * φ z) * Complex.exp (-(zeroGFFTestCov U φ φ : ℂ) / 2) := by
  have hZ := (IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw hU hm).process
  have hP := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hU hm
  set X : Fld U → ℝ := fun k => (k - regular U m) φ with hX
  have hXm : Measurable X := hZ.measurable φ
  have hg : HasGaussianLaw X (gffLaw U m) := hZ.gaussian.hasGaussianLaw_eval φ
  have hmean : ∫ k, X k ∂gffLaw U m = 0 := hZ.centered φ
  have hvar : Var[X; gffLaw U m] = zeroGFFTestCov U φ φ := by
    rw [← covariance_self hXm.aemeasurable]
    exact hZ.covariance_eq φ φ
  have hsplit : ∀ k : Fld U, cis (k φ) = cis (∫ z, m z * φ z) * cis (X k) := by
    intro k
    have e : k φ = (∫ z, m z * φ z) + X k := by
      have : X k = k φ - regular U m φ := rfl
      rw [this, IGBlueprint.Lib.N25_2.regular_apply hm]
      ring
    unfold cis
    rw [e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc : ∫ k, cis (X k) ∂gffLaw U m = Complex.exp (-(zeroGFFTestCov U φ φ : ℂ) / 2) := by
    have h1 : ∫ k, cis (X k) ∂gffLaw U m = charFun ((gffLaw U m).map X) 1 := by
      rw [charFun_apply_real, integral_map hXm.aemeasurable (by fun_prop)]
      simp [cis, mul_comm]
    have h0 : 0 ≤ zeroGFFTestCov U φ φ := hvar ▸ variance_nonneg _ _
    rw [h1, hg.map_eq_gaussianReal, hmean, hvar, charFun_gaussianReal]
    congr 1
    rw [Real.coe_toNNReal _ h0]
    push_cast
    ring
  simp only [hsplit]
  rw [integral_const_mul, hc]

end Gff

/-! ### A holomorphic function on a long strip which is small on one side is small near that side -/

section Strip

open Complex

private theorem sinh_lower {y : ℝ} (hy : 1 ≤ y) : Real.exp y / 4 ≤ Real.sinh y := by
  have h1 : Real.exp (-y) ≤ Real.exp y / 2 := by
    have h2 : 2 ≤ Real.exp y := by
      have := Real.add_one_le_exp y; linarith
    have h3 : Real.exp (-y) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    linarith
  rw [Real.sinh_eq]; linarith

/-- The integral of `g (x + iθ) e^{-k (x + iθ)}` over a period does not depend on `x`. -/
private theorem coeff_const {L : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | z.re ∈ Ioo (-L) 0})
    (hper : ∀ z : ℂ, z.re ∈ Ioo (-L) 0 → g (z + 2 * π * I) = g z) (k : ℤ) {x y : ℝ}
    (hx : x ∈ Ioo (-L) 0) (hy : y ∈ Ioo (-L) 0) :
    ∫ θ in (0:ℝ)..2 * π, g (x + θ * I) * cexp (-(k * (x + θ * I))) =
      ∫ θ in (0:ℝ)..2 * π, g (y + θ * I) * cexp (-(k * (y + θ * I))) := by
  set f : ℂ → ℂ := fun z => g z * cexp (-(k * z)) with hf
  have hsub : ∀ z : ℂ, z ∈ (uIcc x y ×ℂ uIcc 0 (2 * π)) → z.re ∈ Ioo (-L) 0 := by
    intro z hz
    exact ordConnected_Ioo.uIcc_subset hx hy hz.1
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x : ℂ) (y + (2 * π : ℝ) * I)
    (by
      intro z hz
      have hz' : z.re ∈ Ioo (-L) 0 := hsub z (by simpa using hz)
      have ho : IsOpen {z : ℂ | z.re ∈ Ioo (-L) 0} := isOpen_Ioo.preimage continuous_re
      exact (((hg z hz').differentiableAt (ho.mem_nhds hz')).mul
        (by fun_prop)).differentiableWithinAt)
  have e1 : ((x : ℂ)).re = x := ofReal_re x
  have e2 : ((x : ℂ)).im = 0 := ofReal_im x
  have e3 : ((y : ℂ) + (2 * π : ℝ) * I).re = y := by simp
  have e4 : ((y : ℂ) + (2 * π : ℝ) * I).im = 2 * π := by simp
  rw [e1, e2, e3, e4] at H
  have htop : (∫ t in x..y, f (t + (2 * π : ℝ) * I)) = ∫ t in x..y, f (t + (0:ℝ) * I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : ((t : ℂ)).re ∈ Ioo (-L) 0 := by
      rw [ofReal_re]; exact ordConnected_Ioo.uIcc_subset hx hy ht
    have h1 : g (t + (2 * π : ℝ) * I) = g t := by
      have := hper t ht'
      push_cast
      exact this
    have h2 : cexp (-(k * (t + (2 * π : ℝ) * I))) = cexp (-(k * t)) := by
      rw [show -((k:ℂ) * (t + (2 * π : ℝ) * I)) = -(k * t) + ((-k : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hf, h1, h2, ofReal_zero, zero_mul, add_zero]
  rw [htop, sub_self, zero_add, sub_eq_zero] at H
  have := smul_right_injective ℂ I_ne_zero H
  exact this.symm

/-- **A long strip.** If `g` is holomorphic and `2πi`-periodic on `-L < re < 0`, has `re g ≤ -re`,
its real part tends to zero uniformly at `re = 0` and `g` tends to zero at `0`, then for `L` large
`g` extends across `re = 0` and is small on `-M < re < M`. -/
theorem strip_decay {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ L0 : ℝ, ∀ L, L0 ≤ L → ∀ g : ℂ → ℂ,
      DifferentiableOn ℂ g {z | z.re ∈ Ioo (-L) 0} →
      (∀ z : ℂ, z.re ∈ Ioo (-L) 0 → g (z + 2 * π * I) = g z) →
      (∀ z : ℂ, z.re ∈ Ioo (-L) 0 → (g z).re ≤ -z.re) →
      (∀ η > 0, ∃ δ > 0, ∀ z : ℂ, z.re ∈ Ioo (-δ) 0 → |(g z).re| ≤ η) →
      Tendsto g (𝓝[{z | z.re ∈ Ioo (-L) 0}] 0) (𝓝 0) →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {z | z.re ∈ Ioo (-M) M} ∧
        EqOn h g {z | z.re ∈ Ioo (-M) 0} ∧ ∀ z : ℂ, z.re ∈ Ioo (-M) M → ‖h z‖ ≤ ε := by
  have hlim : Tendsto (fun T : ℝ => 32 * T * Real.exp (-(T - M)) / (1 - Real.exp (-(T - M))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-(T - M))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact tendsto_atTop_add_const_right atTop (-M) tendsto_id
    have h2 : Tendsto (fun T : ℝ => 32 * T * Real.exp (-(T - M))) atTop (𝓝 0) := by
      have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (32 * Real.exp M)
      rw [mul_zero] at h3
      refine h3.congr fun T => ?_
      rw [pow_one, show -(T - M) = M + -T by ring, Real.exp_add]; ring
    have h4 := h2.div (h1.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
    simp only [Pi.div_def, sub_zero, div_one] at h4
    exact h4
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 ((hlim.eventually_lt_const hε).and
    ((eventually_ge_atTop (1:ℝ)).and (eventually_ge_atTop (M + 1))))
  refine ⟨2 * T0, fun L hL g hg hper hre hunif h0 => ?_⟩
  set T := L / 2 with hTdef
  obtain ⟨hsmall, hT1, hTM⟩ := hT0 T (by rw [hTdef]; linarith)
  have hTL : T < L := by rw [hTdef]; linarith
  have h2π : (0:ℝ) < 2 * π := by positivity
  set S : Set ℂ := {z | z.re ∈ Ioo (-L) 0} with hS
  have hline : ∀ x ∈ Ioo (-L) 0, Continuous fun θ : ℝ => g (x + θ * I) := by
    intro x hx
    refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
    simp [hS, hx.1, hx.2]
  have hx0 : -T ∈ Ioo (-L) 0 := ⟨by linarith, by linarith⟩
  set A : ℤ → ℂ := fun k => ∫ θ in (0:ℝ)..2 * π, g ((-T : ℝ) + θ * I) *
    cexp (-(k * ((-T : ℝ) + θ * I))) with hA
  -- the coefficients at any abscissa
  have hcoef : ∀ (k : ℤ), ∀ x ∈ Ioo (-L) 0,
      ∫ θ in (0:ℝ)..2 * π, g (x + θ * I) * cexp (-(k * (θ * I))) = A k * cexp (k * x) := by
    intro k x hx
    have h1 := coeff_const hg hper k hx hx0
    change _ = A k at h1
    rw [← h1, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  -- the Fourier coefficients of the real part
  have hrecoef : ∀ (k : ℤ), ∀ x ∈ Ioo (-L) 0,
      ∫ θ in (0:ℝ)..2 * π, ((g (x + θ * I)).re : ℂ) * cexp (-(k * (θ * I))) =
        (A k * cexp (k * x) + (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2 := by
    intro k x hx
    have hc := hline x hx
    have h1 : ∫ θ in (0:ℝ)..2 * π, (starRingEnd ℂ) (g (x + θ * I)) * cexp (-(k * (θ * I))) =
        (starRingEnd ℂ) (A (-k)) * cexp (-(k * x)) := by
      have h2 := congrArg (starRingEnd ℂ) (hcoef (-k) x hx)
      rw [map_mul, ← Complex.exp_conj, intervalIntegral.integral_of_le h2π.le,
        ← integral_conj, ← intervalIntegral.integral_of_le h2π.le] at h2
      have e : (starRingEnd ℂ) (((-k : ℤ) : ℂ) * (x : ℂ)) = -(k * x) := by
        rw [map_mul, map_intCast, conj_ofReal]; push_cast; ring
      rw [e] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [map_mul, ← Complex.exp_conj]
      congr 2
      rw [map_neg, map_mul, map_mul, map_intCast, conj_ofReal, conj_I]; push_cast; ring
    have i1 : IntervalIntegrable (fun θ : ℝ => g (x + θ * I) * cexp (-(k * (θ * I)))) volume 0 (2 * π) :=
      (hc.mul (by fun_prop)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => (starRingEnd ℂ) (g (x + θ * I)) * cexp (-(k * (θ * I))))
        volume 0 (2 * π) := ((continuous_conj.comp hc).mul (by fun_prop)).intervalIntegrable _ _
    rw [← hcoef k x hx, ← h1, ← intervalIntegral.integral_add i1 i2,
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [re_eq_add_conj]; ring
  -- the real part tends to zero uniformly, so its coefficients do
  have hrezero : ∀ k : ℤ, Tendsto (fun x : ℝ => ∫ θ in (0:ℝ)..2 * π,
      ((g (x + θ * I)).re : ℂ) * cexp (-(k * (θ * I)))) (𝓝[<] 0) (𝓝 0) := by
    intro k
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hb⟩ := hunif (η / (4 * π)) (by positivity)
    filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with x hx
    have h1 : ‖∫ θ in (0:ℝ)..2 * π, ((g (x + θ * I)).re : ℂ) * cexp (-(k * (θ * I)))‖ ≤
        η / (4 * π) * |2 * π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs,
        show -((k:ℂ) * (θ * I)) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hb _ (by simpa using hx)
    rw [dist_zero_right]
    refine h1.trans_lt ?_
    rw [sub_zero, abs_of_pos h2π]
    have : η / (4 * π) * (2 * π) = η / 2 := by
      field_simp; ring
    rw [this]; linarith
  have hsum0 : ∀ k : ℤ, A k + (starRingEnd ℂ) (A (-k)) = 0 := by
    intro k
    have h1 : Tendsto (fun x : ℝ => (A k * cexp (k * x) +
        (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2) (𝓝[<] 0)
        (𝓝 ((A k + (starRingEnd ℂ) (A (-k))) / 2)) := by
      have hc : Continuous fun x : ℝ => (A k * cexp (k * x) +
          (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2 := by fun_prop
      have := hc.tendsto 0
      simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => (A k * cexp (k * x) +
        (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2) (𝓝[<] 0) (𝓝 0) := by
      refine (hrezero k).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show -L < 0 by linarith [hx0.1, hx0.2])] with x hx
      exact hrecoef k x hx
    have := tendsto_nhds_unique h1 h2
    exact (div_eq_zero_iff.1 this).resolve_right two_ne_zero
  -- the mean of the real part is zero
  have hmean : ∀ x ∈ Ioo (-L) 0, ∫ θ in (0:ℝ)..2 * π, (g (x + θ * I)).re = 0 := by
    intro x hx
    have h1 := hrecoef 0 x hx
    have h2 := hsum0 0
    simp only [neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one] at h1 h2
    rw [h2, zero_div, intervalIntegral.integral_ofReal] at h1
    exact_mod_cast h1
  have hL1 : ∀ x ∈ Ioo (-L) 0, ∫ θ in (0:ℝ)..2 * π, |(g (x + θ * I)).re| ≤ 4 * π * (-x) := by
    intro x hx
    have hc := continuous_re.comp (hline x hx)
    have h1 : ∫ θ in (0:ℝ)..2 * π, |(g (x + θ * I)).re| ≤
        ∫ θ in (0:ℝ)..2 * π, (2 * (-x) - (g (x + θ * I)).re) := by
      refine intervalIntegral.integral_mono_on h2π.le (hc.abs.intervalIntegrable _ _)
        ((continuous_const.sub hc).intervalIntegrable _ _) fun θ _ => ?_
      have h2 := hre (x + θ * I) (by simpa using hx)
      have h3 : ((x:ℂ) + θ * I).re = x := by simp
      rw [h3] at h2
      rw [abs_le]
      constructor <;> linarith [hx.2]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun θ : ℝ => (g (x + θ * I)).re) volume 0 (2 * π) from
        hc.intervalIntegrable _ _), hmean x hx, intervalIntegral.integral_const] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [sub_zero, smul_eq_mul]; ring
  have hsinh : ∀ (k : ℤ), ‖A k‖ * |Real.sinh (k * T)| ≤ 4 * π * T := by
    intro k
    have h1 := hrecoef k (-T) hx0
    have h2 : (starRingEnd ℂ) (A (-k)) = -A k := by
      linear_combination hsum0 k
    rw [h2] at h1
    have h3 : (A k * cexp (k * (-T : ℝ)) + -A k * cexp (-(k * (-T : ℝ)))) / 2 =
        -(A k * ((Real.sinh (k * T) : ℝ) : ℂ)) := by
      rw [ofReal_sinh, Complex.sinh]
      push_cast
      rw [show (k:ℂ) * -(T:ℂ) = -((k:ℂ) * T) by ring, neg_neg]
      ring
    rw [h3] at h1
    have h4 : ‖∫ θ in (0:ℝ)..2 * π, ((g ((-T : ℝ) + θ * I)).re : ℂ) * cexp (-(k * (θ * I)))‖ ≤
        ∫ θ in (0:ℝ)..2 * π, |(g ((-T : ℝ) + θ * I)).re| := by
      refine (intervalIntegral.norm_integral_le_integral_norm h2π.le).trans (le_of_eq ?_)
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs,
        show -((k:ℂ) * (θ * I)) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
    rw [h1, norm_neg, norm_mul, norm_real, Real.norm_eq_abs] at h4
    refine h4.trans ((hL1 (-T) hx0).trans (le_of_eq (by ring)))
  have hAk : ∀ k : ℤ, k ≠ 0 → ‖A k‖ ≤ 16 * π * T * Real.exp (-((k.natAbs : ℝ) * T)) := by
    intro k hk
    have hn : (1:ℝ) ≤ (k.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 hk
    have hn1 : 1 ≤ (k.natAbs : ℝ) * T := by nlinarith
    have habs : |Real.sinh (k * T)| = Real.sinh ((k.natAbs : ℝ) * T) := by
      rw [Real.abs_sinh, abs_mul, abs_of_pos (show (0:ℝ) < T by linarith), Nat.cast_natAbs, Int.cast_abs]
    have h1 := hsinh k
    rw [habs] at h1
    have h2 := mul_le_mul_of_nonneg_left (sinh_lower hn1) (norm_nonneg (A k))
    have h3 := h2.trans h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    nlinarith
  -- the series
  set r : ℝ := Real.exp (-(T - M)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]; linarith
  set F : ℤ → ℂ → ℂ := fun k z => A k * cexp (k * z) / (2 * π) with hF
  set v : ℤ → ℝ := fun k => if k = 0 then 0 else 8 * T * r ^ k.natAbs with hv
  have hvsum : HasSum v (16 * T * r / (1 - r)) := by
    have hgeo : HasSum (fun n : ℕ => 8 * T * r ^ (n + 1)) (8 * T * r / (1 - r)) := by
      have := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (8 * T * r)
      rw [← div_eq_mul_inv] at this
      refine this.congr_fun fun n => ?_
      rw [pow_succ]; ring
    have h1 : HasSum (fun n : ℕ => v n) (8 * T * r / (1 - r)) := by
      have h2 : HasSum (fun n : ℕ => v ((n + 1 : ℕ) : ℤ)) (8 * T * r / (1 - r)) := by
        refine hgeo.congr_fun fun n => ?_
        have e : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hv, if_neg e, Int.natAbs_natCast]
      have h3 := (hasSum_nat_add_iff (f := fun n : ℕ => v n) 1).1 h2
      simpa [hv] using h3
    have h4 : HasSum (fun n : ℕ => v (-(n + 1 : ℤ))) (8 * T * r / (1 - r)) := by
      refine hgeo.congr_fun fun n => ?_
      have e : (-(n + 1 : ℤ)) ≠ 0 := by omega
      have e' : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
      simp only [hv, if_neg e, e']
    have := h1.of_nat_of_neg_add_one h4
    convert this using 1
    ring
  have hFv : ∀ (k : ℤ), k ≠ 0 → ∀ z : ℂ, z.re ∈ Ioo (-M) M → ‖F k z‖ ≤ v k := by
    intro k hk z hz
    have h1 : ‖cexp (k * z)‖ ≤ Real.exp ((k.natAbs : ℝ) * M) := by
      rw [norm_exp]
      refine Real.exp_le_exp.2 ?_
      have h2 : ((k:ℂ) * z).re = k * z.re := by simp
      rw [h2]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hz.1.le, hz.2.le⟩) (abs_nonneg _)
    have h3 : ‖F k z‖ = ‖A k‖ * ‖cexp (k * z)‖ / (2 * π) := by
      simp only [hF, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        RCLike.norm_ofNat]
    have h4 : v k = 8 * T * r ^ k.natAbs := by simp only [hv, if_neg hk]
    have h5 : r ^ k.natAbs = Real.exp (-((k.natAbs : ℝ) * T)) * Real.exp ((k.natAbs : ℝ) * M) := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [h3, h4, h5, div_le_iff₀ h2π]
    refine (mul_le_mul (hAk k hk) h1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  set u : ℤ → ℝ := fun k => v k + if k = 0 then ‖A 0‖ / (2 * π) else 0 with hu
  have husum : Summable u := by
    refine hvsum.summable.add (summable_of_ne_finset_zero (s := {0}) fun k hk => ?_)
    rw [Finset.mem_singleton] at hk
    rw [if_neg hk]
  have hFu : ∀ (k : ℤ) (z : ℂ), z.re ∈ Ioo (-M) M → ‖F k z‖ ≤ u k := by
    intro k z hz
    by_cases hk : k = 0
    · subst hk
      simp only [hu, hv, if_true, zero_add, hF, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
        norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, RCLike.norm_ofNat,
        le_refl]
    · simp only [hu, if_neg hk, add_zero]
      exact hFv k hk z hz
  have hopen : IsOpen {z : ℂ | z.re ∈ Ioo (-M) M} := isOpen_Ioo.preimage continuous_re
  have hFs : ∀ z : ℂ, z.re ∈ Ioo (-M) M → Summable fun k => F k z := fun z hz =>
    Summable.of_norm_bounded husum fun k => hFu k z hz
  set h : ℂ → ℂ := fun z => ∑' k, F k z with hhdef
  have hhd : DifferentiableOn ℂ h {z | z.re ∈ Ioo (-M) M} :=
    Complex.differentiableOn_tsum_of_summable_norm husum
      (fun k => (by simp only [hF]; fun_prop : Differentiable ℂ (F k)).differentiableOn) hopen
      (fun k w hw => hFu k w hw)
  -- the series is `g` on the left
  have hML : ∀ x : ℝ, x ∈ Ioo (-M) 0 → x ∈ Ioo (-L) 0 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have heq : EqOn h g {z | z.re ∈ Ioo (-M) 0} := by
    intro z hz
    set x := z.re with hxz
    have hx : x ∈ Ioo (-L) 0 := hML x hz
    have : Fact (0 < 2 * π) := ⟨h2π⟩
    have hper' : Function.Periodic (fun θ : ℝ => g (x + θ * I)) (2 * π) := by
      intro θ
      have h1 := hper (x + θ * I) (by simpa using hx)
      simp only
      rw [show (x:ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I = x + θ * I + 2 * π * I by push_cast; ring]
      exact h1
    set f : C(AddCircle (2 * π), ℂ) := ⟨hper'.lift, continuous_quot_lift _ (hline x hx)⟩ with hf
    have hfcoe : ∀ θ : ℝ, f θ = g (x + θ * I) := fun θ => hper'.lift_coe θ
    have hfc : ∀ k : ℤ, fourierCoeff f k = A k * cexp (k * x) / (2 * π) := by
      intro k
      have h1 : ∫ θ in (0:ℝ)..2 * π, (fourier (-k) (θ : AddCircle (2 * π))) • f θ =
          ∫ θ in (0:ℝ)..2 * π, g (x + θ * I) * cexp (-(k * (θ * I))) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [hfcoe, fourier_coe_apply, smul_eq_mul, mul_comm]
        congr 2
        have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        push_cast
        field_simp
      rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add, ← hcoef k x hx, h1, real_smul]
      push_cast; ring
    have hfs : Summable (fourierCoeff f) := by
      have h1 := hFs (x : ℂ) (by rw [ofReal_re]; exact ⟨hz.1, hz.2.trans hM⟩)
      refine h1.congr fun k => ?_
      rw [hfc k]
    have h2 := has_pointwise_sum_fourier_series_of_summable hfs (z.im : AddCircle (2 * π))
    have h3 : f (z.im : AddCircle (2 * π)) = g z := by
      rw [hfcoe, hxz, re_add_im]
    rw [h3] at h2
    refine (HasSum.tsum_eq ?_)
    refine h2.congr_fun fun k => ?_
    rw [hfc k, fourier_coe_apply, smul_eq_mul]
    simp only [hF]
    rw [div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add]
    congr 3
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    conv_lhs => rw [← re_add_im z, ← hxz]
    push_cast
    field_simp
  -- the bound
  have hS' : ∀ z : ℂ, z.re ∈ Ioo (-M) M → ‖h z - A 0 / (2 * π)‖ ≤ 16 * T * r / (1 - r) := by
    intro z hz
    have h1 := (hFs z hz).tsum_eq_add_tsum_ite 0
    have h2 : F 0 z = A 0 / (2 * π) := by
      simp only [hF, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    change h z = _ at h1
    rw [h1, h2, add_sub_cancel_left]
    refine tsum_of_norm_bounded hvsum fun k => ?_
    by_cases hk : k = 0
    · simp only [if_pos hk, norm_zero, hv, le_refl]
    · rw [if_neg hk]; exact hFv k hk z hz
  have hA0 : ‖A 0 / (2 * π)‖ ≤ 16 * T * r / (1 - r) := by
    have h1 : Tendsto (fun x : ℝ => ‖g x - A 0 / (2 * π)‖) (𝓝[<] 0) (𝓝 ‖0 - A 0 / (2 * π)‖) := by
      have h2 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 0) (𝓝[S] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (show -L < 0 by linarith [hx0.1, hx0.2])] with x hx
          simpa [hS] using hx
      exact ((h0.comp h2).sub_const _).norm
    rw [zero_sub, norm_neg] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show -M < 0 by linarith)] with x hx
    have h3 : h x = g x := heq (by simpa using hx)
    rw [← h3]
    exact hS' x (by rw [ofReal_re]; exact ⟨hx.1, hx.2.trans hM⟩)
  refine ⟨h, hhd, heq, fun z hz => ?_⟩
  have h1 := norm_le_norm_add_norm_sub (A 0 / (2 * π)) (h z)
  rw [norm_sub_rev] at h1
  refine h1.trans ((add_le_add hA0 (hS' z hz)).trans ?_)
  refine le_of_lt (lt_of_le_of_lt (le_of_eq ?_) hsmall)
  ring

end Strip

/-! ### The Poisson integral on the unit disk with bounded periodic data -/

section Disk

open Complex

private theorem ii_ofReal {f : ℝ → ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => (f x : ℂ)) volume a b := ⟨h.1.ofReal, h.2.ofReal⟩

private theorem kernel_re {a z : ℂ} (ha : ‖a‖ = 1) :
    ((a + z) / (a - z)).re = (1 - ‖z‖ ^ 2) / ‖a - z‖ ^ 2 := by
  have h1 : normSq a = 1 := by rw [normSq_eq_norm_sq, ha, one_pow]
  rw [Complex.div_re, ← add_div, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  congr 1
  rw [normSq_apply] at h1
  rw [normSq_apply]
  simp only [add_re, sub_re, add_im, sub_im]
  linear_combination h1

/-- **The Dirichlet problem on the disk** for bounded measurable `2π`-periodic data: a bounded
harmonic function with the data as boundary values at every point of continuity. -/
theorem exists_disk_poisson (G : ℝ → ℝ) (hG : Measurable G) (hper : Function.Periodic G (2 * π))
    {C : ℝ} (hb : ∀ s, |G s| ≤ C) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0:ℂ) 1, |h z| ≤ C) ∧
      ∀ y, ContinuousAt G y →
        Tendsto h (𝓝[Metric.ball 0 1] cexp (y * I)) (𝓝 (G y)) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  set e : ℝ → ℂ := fun θ => cexp (θ * I) with he
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => norm_exp_ofReal_mul_I θ
  have hec : Continuous e := by simp only [he]; fun_prop
  have hne : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ θ, e θ - z ≠ 0 := by
    intro z hz θ h0
    rw [sub_eq_zero] at h0
    rw [mem_ball_zero_iff, ← h0, hen] at hz
    exact lt_irrefl _ hz
  set K : ℂ → ℝ → ℂ := fun z θ => (e θ + z) / (e θ - z) with hK
  have hKc : ∀ z ∈ Metric.ball (0:ℂ) 1, Continuous (K z) := fun z hz =>
    (hec.add continuous_const).div (hec.sub continuous_const) (hne z hz)
  set P : ℂ → ℝ → ℝ := fun z θ => (K z θ).re with hP
  have hPc : ∀ z ∈ Metric.ball (0:ℂ) 1, Continuous (P z) := fun z hz =>
    continuous_re.comp (hKc z hz)
  have hPeq : ∀ z : ℂ, ∀ θ, P z θ = (1 - ‖z‖ ^ 2) / ‖e θ - z‖ ^ 2 := fun z θ => kernel_re (hen θ)
  have hPnn : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ θ, 0 ≤ P z θ := by
    intro z hz θ
    rw [hPeq]
    refine div_nonneg ?_ (sq_nonneg _)
    rw [mem_ball_zero_iff] at hz
    nlinarith [norm_nonneg z]
  have hint : ∀ f : ℝ → ℝ, Measurable f → (∀ s, |f s| ≤ C) → ∀ a b : ℝ,
      IntervalIntegrable f volume a b := by
    intro f hf hfb a b
    exact (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hfb s)
  have hintK : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ f : ℝ → ℝ, Measurable f → (∀ s, |f s| ≤ C) → ∀ a b : ℝ,
      IntervalIntegrable (fun θ => K z θ * f θ) volume a b := by
    intro z hz f hf hfb a b
    exact IntervalIntegrable.continuousOn_mul (ii_ofReal (hint f hf hfb a b))
      (hKc z hz).continuousOn
  -- the holomorphic integral
  set F : (ℝ → ℝ) → ℂ → ℂ := fun f z => ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, K z θ * f θ with hF
  set g : (ℝ → ℝ) → ℂ → ℂ := fun f ζ => (f ζ.arg : ℂ) with hg
  have hgarg : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) → ∀ θ, f (e θ).arg = f θ := by
    intro f hf θ
    have h1 : cexp (((e θ).arg : ℂ) * I) = cexp (θ * I) := by
      have := Complex.norm_mul_exp_arg_mul_I (e θ)
      rwa [hen, ofReal_one, one_mul] at this
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : (e θ).arg = θ + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    rw [h2]
    exact (hf.int_mul n) θ
  have hcirc : ∀ θ : ℝ, circleMap 0 1 θ = e θ := by
    intro θ; simp [circleMap, he]
  -- F is the Cauchy integral up to a constant
  have hFC : ∀ f : ℝ → ℝ, Measurable f → (∀ s, |f s| ≤ C) → Function.Periodic f (2 * π) →
      ∀ z ∈ Metric.ball (0:ℂ) 1, F f z =
        2 * ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - z)⁻¹ • g f ζ) -
          ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, (f θ : ℂ) := by
    intro f hf hfb hfp z hz
    set J := ∫ θ in (0:ℝ)..2 * π, e θ * (e θ - z)⁻¹ * f θ with hJ
    have hJi : IntervalIntegrable (fun θ => e θ * (e θ - z)⁻¹ * f θ) volume 0 (2 * π) :=
      IntervalIntegrable.continuousOn_mul (ii_ofReal (hint f hf hfb 0 (2 * π)))
        (hec.mul ((hec.sub continuous_const).inv₀ (hne z hz))).continuousOn
    have h1 : (∮ ζ in C(0, 1), (ζ - z)⁻¹ • g f ζ) = I * J := by
      rw [circleIntegral, hJ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, hcirc, hg, smul_eq_mul, hgarg f hfp]
      ring
    have h2 : ∫ θ in (0:ℝ)..2 * π, K z θ * f θ = 2 * J - ∫ θ in (0:ℝ)..2 * π, (f θ : ℂ) := by
      rw [hJ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hJi.const_mul 2) (ii_ofReal (hint f hf hfb 0 (2 * π)))]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have := hne z hz θ
      simp only [hK]
      field_simp
      ring
    simp only [hF]
    rw [h1, h2, smul_eq_mul]
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have : (I:ℂ) ≠ 0 := I_ne_zero
    push_cast
    field_simp
  -- the constant one
  have hone : ∀ z ∈ Metric.ball (0:ℂ) 1, ∫ θ in (0:ℝ)..2 * π, P z θ = 2 * π := by
    intro z hz
    set f : ℝ → ℝ := fun _ => min 1 C with hf
    have h1 : ∀ w ∈ Metric.ball (0:ℂ) 1, (2 * π : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, K w θ = 1 := by
      intro w hw
      set J := ∫ θ in (0:ℝ)..2 * π, e θ * (e θ - w)⁻¹ with hJ
      have hJc : Continuous fun θ => e θ * (e θ - w)⁻¹ :=
        hec.mul ((hec.sub continuous_const).inv₀ (hne w hw))
      have h2 : (∮ ζ in C(0, 1), (ζ - w)⁻¹) = I * J := by
        rw [circleIntegral, hJ, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [deriv_circleMap, hcirc, smul_eq_mul]
        ring
      rw [circleIntegral.integral_sub_inv_of_mem_ball hw] at h2
      have h3 : J = 2 * π := by
        have := mul_left_cancel₀ I_ne_zero (show I * J = I * (2 * π) by rw [← h2]; ring)
        exact this
      have h4 : ∫ θ in (0:ℝ)..2 * π, K w θ = 2 * J - ∫ _θ in (0:ℝ)..2 * π, (1:ℂ) := by
        rw [hJ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          ((hJc.intervalIntegrable _ _).const_mul 2) intervalIntegrable_const]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have := hne w hw θ
        simp only [hK]
        field_simp
        ring
      rw [h4, h3, intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
      have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      ring
    have h5 := congrArg Complex.re (h1 z hz)
    have h6 : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have h7 : (∫ θ in (0:ℝ)..2 * π, K z θ).re = ∫ θ in (0:ℝ)..2 * π, P z θ :=
      (reCLM.intervalIntegral_comp_comm ((hKc z hz).intervalIntegrable _ _)).symm
    rw [h6, re_ofReal_mul, h7, one_re] at h5
    field_simp at h5
    linarith
  set h : ℂ → ℝ := fun z => (F G z).re with hh
  have hrep : ∀ z ∈ Metric.ball (0:ℂ) 1, h z = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, P z θ * G θ := by
    intro z hz
    have h6 : ((2 * π : ℝ) : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have h7 : (∫ θ in (0:ℝ)..2 * π, K z θ * G θ).re = ∫ θ in (0:ℝ)..2 * π, P z θ * G θ := by
      have h8 := reCLM.intervalIntegral_comp_comm (hintK z hz G hG hb 0 (2 * π))
      simp only [reCLM_apply] at h8
      rw [← h8]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hP, re_mul_ofReal]
    simp only [hh, hF]
    rw [h6, re_ofReal_mul, h7]
  have hPG : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ a b : ℝ,
      IntervalIntegrable (fun θ => P z θ * G θ) volume a b := fun z hz a b =>
    IntervalIntegrable.continuousOn_mul (hint G hG hb a b) (hPc z hz).continuousOn
  refine ⟨h, ?_, ?_, ?_⟩
  · -- harmonic
    have hci : CircleIntegrable (g G) 0 1 := by
      have h1 : IntervalIntegrable (fun θ => (G θ : ℂ)) volume 0 (2 * π) :=
        ii_ofReal (hint G hG hb 0 (2 * π))
      unfold CircleIntegrable
      refine h1.congr fun θ _ => ?_
      simp only [hg, hcirc, hgarg G hper]
    have hps := hasFPowerSeriesOn_cauchy_integral (R := 1) (by simpa using hci) one_pos
    have han : AnalyticOnNhd ℂ (fun w => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - w)⁻¹ • g G ζ)
        (Metric.ball 0 1) := by
      refine hps.analyticOnNhd.mono fun w hw => ?_
      rw [Metric.eball_coe]
      simpa using hw
    intro z hz
    have h1 : AnalyticAt ℂ (fun w => 2 * ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - w)⁻¹ • g G ζ) -
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, (G θ : ℂ)) z :=
      (analyticAt_const.mul (han z hz)).sub analyticAt_const
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    simp only [hh, hFC G hG hb hper w hw]
  · intro z hz
    rw [hrep z hz, abs_mul, abs_inv, abs_of_pos h2π]
    have h1 : |∫ θ in (0:ℝ)..2 * π, P z θ * G θ| ≤ ∫ θ in (0:ℝ)..2 * π, C * P z θ := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h2π.le
        (Eventually.of_forall fun θ _ => ?_) ((hPc z hz).const_mul C |>.intervalIntegrable _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPnn z hz θ), mul_comm]
      exact mul_le_mul_of_nonneg_right (hb θ) (hPnn z hz θ)
    rw [intervalIntegral.integral_const_mul, hone z hz] at h1
    calc (2 * π)⁻¹ * |∫ θ in (0:ℝ)..2 * π, P z θ * G θ| ≤ (2 * π)⁻¹ * (C * (2 * π)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h2π.le)
      _ = C := by field_simp
  · intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η0, hη0, hGη⟩ := Metric.continuousAt_iff.1 hy (ε / 2) (by linarith)
    set η := min η0 π with hη
    have hηpos : 0 < η := lt_min hη0 Real.pi_pos
    set δ := 2 * η / π with hδ
    have hδpos : 0 < δ := div_pos (by linarith) Real.pi_pos
    have hlim : Tendsto (fun z : ℂ => (1 - ‖z‖ ^ 2) * (8 * C / δ ^ 2))
        (𝓝[Metric.ball 0 1] e y) (𝓝 0) := by
      have hc : Continuous fun z : ℂ => (1 - ‖z‖ ^ 2) * (8 * C / δ ^ 2) := by fun_prop
      have h0 := hc.tendsto (e y)
      rw [hen, one_pow, sub_self, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually_lt_const (show 0 < ε / 2 by linarith), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (e y) (half_pos hδpos))] with z h1 hz hzd
    have hshift : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) →
        ∫ θ in (0:ℝ)..2 * π, f θ = ∫ θ in (y - π)..(y + π), f θ := by
      intro f hf
      have := hf.intervalIntegral_add_eq 0 (y - π)
      rw [zero_add] at this
      rw [this]; congr 1; ring
    have hePer : Function.Periodic e (2 * π) := by
      intro θ
      simp only [he]
      rw [show (((θ + 2 * π : ℝ)) : ℂ) * I = θ * I + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hPper : Function.Periodic (P z) (2 * π) := by
      intro θ
      simp only [hP, hK]
      rw [hePer θ]
    have hPGper : Function.Periodic (fun θ => P z θ * G θ) (2 * π) := by
      intro θ
      simp only
      rw [hPper θ, hper θ]
    set B : ℝ := (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 with hB
    have hBnn : 0 ≤ B := by
      refine div_nonneg ?_ (sq_nonneg _)
      rw [mem_ball_zero_iff] at hz
      nlinarith [norm_nonneg z]
    have hbound : ∀ θ ∈ Ioc (y - π) (y + π),
        ‖P z θ * G θ - P z θ * G y‖ ≤ ε / 2 * P z θ + B * (2 * C) := by
      intro θ hθ
      have hPz := hPnn z hz θ
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hPz]
      have h2C : |G θ - G y| ≤ 2 * C := by
        have := abs_sub (G θ) (G y); have := hb θ; have := hb y; linarith
      rcases lt_or_ge (|θ - y|) η with h | h
      · have hs : |G θ - G y| ≤ ε / 2 := by
          have := hGη (x := θ) (by rw [Real.dist_eq]; exact h.trans_le (min_le_left _ _))
          rw [Real.dist_eq] at this
          exact this.le
        calc P z θ * |G θ - G y| ≤ P z θ * (ε / 2) := mul_le_mul_of_nonneg_left hs hPz
          _ = ε / 2 * P z θ := by ring
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hBnn (by linarith))
      · have habs : |θ - y| ≤ π := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have h3 : δ ≤ ‖e θ - e y‖ := by
          have h4 : e θ - e y = e y * (cexp (I * ((θ - y : ℝ) : ℂ)) - 1) := by
            simp only [he]
            rw [mul_sub, ← Complex.exp_add, mul_one]
            congr 2; push_cast; ring
          rw [h4, norm_mul, hen, one_mul, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
            abs_two]
          have h5 : |Real.sin ((θ - y) / 2)| = Real.sin (|θ - y| / 2) := by
            have h6 : |θ - y| / 2 = |(θ - y) / 2| := by rw [abs_div, abs_two]
            rw [h6]
            refine (Real.abs_sin_eq_sin_abs_of_abs_le_pi ?_)
            rw [← h6]; linarith [Real.pi_pos]
          rw [h5]
          have h7 := Real.mul_le_sin (x := |θ - y| / 2) (by positivity) (by linarith)
          have h8 : 2 / π * (|θ - y| / 2) = |θ - y| / π := by field_simp
          rw [h8] at h7
          rw [hδ]
          calc 2 * η / π = 2 * (η / π) := by ring
            _ ≤ 2 * Real.sin (|θ - y| / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ two_pos.le
              exact (div_le_div_of_nonneg_right h Real.pi_pos.le).trans h7
        have h9 : δ / 2 ≤ ‖e θ - z‖ := by
          rw [Metric.mem_ball, dist_eq_norm] at hzd
          have := norm_sub_le_norm_sub_add_norm_sub (e θ) z (e y)
          linarith
        have h10 : P z θ ≤ B := by
          rw [hPeq, hB]
          refine div_le_div_of_nonneg_left ?_ (pow_pos (half_pos hδpos) 2)
            (pow_le_pow_left₀ (half_pos hδpos).le h9 2)
          rw [mem_ball_zero_iff] at hz
          nlinarith [norm_nonneg z]
        calc P z θ * |G θ - G y| ≤ B * (2 * C) := mul_le_mul h10 h2C (abs_nonneg _) hBnn
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by linarith) hPz)
    have hI1 : IntervalIntegrable (fun θ => P z θ * G y) volume (y - π) (y + π) :=
      ((hPc z hz).mul continuous_const).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun θ => ε / 2 * P z θ + B * (2 * C)) volume (y - π) (y + π) :=
      (((hPc z hz).const_mul _).add continuous_const).intervalIntegrable _ _
    have hle : y - π ≤ y + π := by linarith [Real.pi_pos]
    have hmain := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun θ => P z θ * G θ - P z θ * G y) hle (Eventually.of_forall hbound) hI2
    have hPint : ∫ θ in (y - π)..(y + π), P z θ = 2 * π := by
      rw [← hshift _ hPper, hone z hz]
    have hL : ∫ θ in (y - π)..(y + π), (P z θ * G θ - P z θ * G y) =
        2 * π * (h z - G y) := by
      rw [intervalIntegral.integral_sub (hPG z hz _ _) hI1, intervalIntegral.integral_mul_const,
        hPint, ← hshift _ hPGper, hrep z hz]
      field_simp
    have hR : ∫ θ in (y - π)..(y + π), (ε / 2 * P z θ + B * (2 * C)) =
        2 * π * (ε / 2 + B * (2 * C)) := by
      rw [intervalIntegral.integral_add (((hPc z hz).const_mul _).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, hPint,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hL, hR, Real.norm_eq_abs, abs_mul, abs_of_pos h2π] at hmain
    have h11 := le_of_mul_le_mul_left hmain h2π
    have h12 : B * (2 * C) = (1 - ‖z‖ ^ 2) * (8 * C / δ ^ 2) := by
      rw [hB]; field_simp; ring
    rw [h12] at h11
    rw [Real.dist_eq]
    linarith

/-- A bounded harmonic function on the disk with boundary values `G` almost everywhere has the mean
of `G` at the centre. -/
theorem disk_center {h : ℂ → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 1)) {C : ℝ}
    (hb : ∀ z ∈ Metric.ball (0:ℂ) 1, |h z| ≤ C) {G : ℝ → ℝ}
    (hlim : ∀ᵐ θ : ℝ, θ ∈ Ioc 0 (2 * π) →
      Tendsto h (𝓝[Metric.ball 0 1] cexp (θ * I)) (𝓝 (G θ))) :
    h 0 = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, G θ := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  set r : ℕ → ℝ := fun n => 1 - 1 / (n + 2) with hr
  have hr0 : ∀ n, 0 < r n := by
    intro n
    have h1 : (1:ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [hr]; linarith
  have hr1 : ∀ n, r n < 1 := by
    intro n
    have : (0:ℝ) < 1 / (n + 2) := by positivity
    simp only [hr]; linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1:ℝ) / (n + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      push_cast; ring
    simpa [hr] using h1.const_sub 1
  have hmem : ∀ n θ, circleMap 0 (r n) θ ∈ Metric.ball (0:ℂ) 1 := by
    intro n θ
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr0 n)]
    exact hr1 n
  have hmv : ∀ n, ∫ θ in (0:ℝ)..2 * π, h (circleMap 0 (r n) θ) = 2 * π * h 0 := by
    intro n
    have h1 : Real.circleAverage h 0 (r n) = h 0 := by
      refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hh.mono ?_)
      rw [abs_of_pos (hr0 n)]
      exact Metric.closedBall_subset_ball (hr1 n)
    rw [Real.circleAverage_def, smul_eq_mul] at h1
    rw [← h1]; field_simp
  have hcont : ∀ n, Continuous fun θ => h (circleMap 0 (r n) θ) := by
    intro n
    have h1 : ContinuousOn h (Metric.ball 0 1) := fun z hz => (hh z hz).1.continuousAt.continuousWithinAt
    exact h1.comp_continuous (continuous_circleMap _ _) (hmem n)
  have hdct : Tendsto (fun n => ∫ θ in (0:ℝ)..2 * π, h (circleMap 0 (r n) θ)) atTop
      (𝓝 (∫ θ in (0:ℝ)..2 * π, G θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun n => (hcont n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => by
        rw [Real.norm_eq_abs]; exact hb _ (hmem n θ)) intervalIntegrable_const ?_
    filter_upwards [hlim] with θ hθ hmemθ
    rw [uIoc_of_le h2π.le] at hmemθ
    refine (hθ hmemθ).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hmem n θ⟩)
    have h1 : Continuous fun s : ℝ => circleMap 0 s θ := by
      unfold circleMap; fun_prop
    have h2 := (h1.tendsto 1).comp hrt
    have h3 : circleMap 0 1 θ = cexp (θ * I) := by simp [circleMap]
    rwa [h3] at h2
  simp only [hmv] at hdct
  have := tendsto_nhds_unique tendsto_const_nhds hdct
  rw [← this]; field_simp

end Disk

/-! ### Cylinder solutions on ever longer strips: the limit is the disk solution plus a logarithm -/

section Limit

open Complex IGBlueprint.Lib.N79_2

/-- The reading of the height in one turn. -/
noncomputable def turnPart (y : ℝ) : ℝ := y - 2 * π * (⌊y / (2 * π)⌋ : ℤ)

theorem turnPart_mem (y : ℝ) : turnPart y ∈ Ico 0 (2 * π) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h1 := Int.floor_le (y / (2 * π))
  have h2 := Int.lt_floor_add_one (y / (2 * π))
  rw [le_div_iff₀ h2π] at h1
  rw [div_lt_iff₀ h2π] at h2
  unfold turnPart
  exact ⟨by nlinarith, by nlinarith⟩

theorem turnPart_periodic : Function.Periodic turnPart (2 * π) := by
  intro y
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  unfold turnPart
  rw [show (y + 2 * π) / (2 * π) = y / (2 * π) + 1 by field_simp, Int.floor_add_one]
  push_cast; ring

theorem measurable_turnPart : Measurable turnPart := by
  have hn : Measurable fun y : ℝ => ((⌊y / (2 * π)⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_id.div_const _).floor
  exact measurable_id.sub (hn.const_mul _)

/-- The heights whose reading in one turn lies in a countable set are countably many. -/
theorem countable_turnPart {S : Set ℝ} (hS : S.Countable) : (turnPart ⁻¹' S).Countable := by
  refine ((countable_iUnion fun k : ℤ => hS.image fun t => t + 2 * π * k)).mono fun y hy => ?_
  exact mem_iUnion.2 ⟨⌊y / (2 * π)⌋, turnPart y, hy, by unfold turnPart; ring⟩

/-- A harmonic periodic bounded function on a strip is read from its two boundary values. -/
theorem strip_repr {L : ℝ} (hL : 0 < L) {gl gr : ℝ → ℝ} (hgl : Measurable gl) (hgr : Measurable gr)
    (hpl : Function.Periodic gl (2 * π)) (hpr : Function.Periodic gr (2 * π)) {a0 a1 Cl Cr : ℝ}
    (hbl : ∀ s, |gl s - a0| ≤ Cl) (hbr : ∀ s, |gr s - a1| ≤ Cr) {f : ℂ → ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f {z : ℂ | z.re ∈ Ioo 0 L})
    (hper : ∀ z : ℂ, z.re ∈ Ioo 0 L → f (z + (2 * π : ℝ) * I) = f z)
    {C : ℝ} (hC : ∀ z : ℂ, z.re ∈ Ioo 0 L → |f z| ≤ C) {E : Set ℝ} (hE : E.Countable)
    (hcl : ∀ y ∉ E, ContinuousAt gl y) (hcr : ∀ y ∉ E, ContinuousAt gr y)
    (hl : ∀ y ∉ E, Tendsto (fun x : ℝ => f (x + y * I)) (𝓝[>] 0) (𝓝 (gl y)))
    (hr : ∀ y ∉ E, Tendsto (fun x : ℝ => f (x + y * I)) (𝓝[<] L) (𝓝 (gr y)))
    {z : ℂ} (hz : z.re ∈ Ioo 0 L) :
    f z = a0 * (1 - z.re / L) + a1 * (z.re / L) + V L (fun s => gl s - a0) z +
      V L (fun s => gr (-s) - a1) (L - z) := by
  set gl' : ℝ → ℝ := fun s => gl s - a0 with hgl'
  set g' : ℝ → ℝ := fun s => gr (-s) - a1 with hg'
  have m1 : Measurable gl' := hgl.sub_const _
  have m2 : Measurable g' := (hgr.comp measurable_neg).sub_const _
  have b2 : ∀ s, |g' s| ≤ Cr := fun s => hbr _
  have p1 : Function.Periodic gl' (2 * π) := fun s => by simp only [hgl', hpl s]
  have p2 : Function.Periodic g' (2 * π) := fun s => by
    simp only [hg']
    rw [neg_add, ← sub_eq_add_neg, hpr.sub_eq]
  have hmem {w : ℂ} (hw : w.re ∈ Ioo 0 L) : ((L : ℂ) - w).re ∈ Ioo 0 L := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hU : IsOpen {z : ℂ | z.re ∈ Ioo 0 L} := isOpen_Ioo.preimage Complex.continuous_re
  have hrefl : InnerProductSpace.HarmonicOnNhd (fun w => V L g' ((L : ℂ) - w))
      {z : ℂ | z.re ∈ Ioo 0 L} := by
    intro w0 hw0
    have ha : AnalyticAt ℂ (fun w => F L g' ((L : ℂ) - w)) w0 := by
      refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re ∈ Ioo 0 L})
        (fun v hv => ?_) (hU.mem_nhds hw0)
      exact ((differentiableAt_F hL (hmem hv) m2 b2).comp v
        (differentiableAt_id.const_sub _)).differentiableWithinAt
    have ha' := ha.harmonicAt_re.const_smul (c := (2 * L)⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha'
    filter_upwards [hU.mem_nhds hw0] with v hv
    change (2 * L)⁻¹ * (F L g' ((L : ℂ) - v)).re = V L g' ((L : ℂ) - v)
    rw [re_F hL (hmem hv) m2 b2, inv_mul_cancel_left₀ (mul_pos two_pos hL).ne']
  have haff : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => a0 * (1 - w.re / L) + a1 * (w.re / L))
      {z : ℂ | z.re ∈ Ioo 0 L} := by
    intro w _
    have ha : AnalyticAt ℂ (fun w : ℂ => (a0:ℂ) + ((a1 - a0) / L : ℝ) * w) w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1
      ha.harmonicAt_re
    simp only [add_re, ofReal_re, re_ofReal_mul]
    ring
  set u : ℂ → ℝ := fun w => a0 * (1 - w.re / L) + a1 * (w.re / L) + V L gl' w +
    V L g' ((L : ℂ) - w) with hu
  have huh : InnerProductSpace.HarmonicOnNhd u {z : ℂ | z.re ∈ Ioo 0 L} := fun w hw =>
    ((haff w hw).add (harmonicOnNhd_V hL m1 hbl w hw)).add (hrefl w hw)
  have hup : ∀ w : ℂ, u (w + (2 * π : ℝ) * I) = u w := by
    intro w
    have e1 : (w + (2 * π : ℝ) * I).re = w.re := by simp
    have e2 : (L : ℂ) - (w + (2 * π : ℝ) * I) + (2 * π : ℝ) * I = (L : ℂ) - w := by ring
    have h3 := V_periodic (m := L) p2 ((L : ℂ) - (w + (2 * π : ℝ) * I))
    rw [e2] at h3
    simp only [hu, e1]
    rw [V_periodic p1, ← h3]
  have hub : ∀ w : ℂ, w.re ∈ Ioo 0 L → |u w| ≤ |a0| + |a1| + Cl + Cr := by
    intro w hw
    have hCl : 0 ≤ Cl := (abs_nonneg _).trans (hbl 0)
    have hCr : 0 ≤ Cr := (abs_nonneg _).trans (hbr 0)
    have hq0 : 0 ≤ w.re / L := div_nonneg hw.1.le hL.le
    have hq1 : w.re / L ≤ 1 := (div_le_one hL).2 hw.2.le
    have h1 := abs_V_le hL hw hbl
    have h2 := abs_V_le hL (hmem hw) b2
    have h3 : |a0 * (1 - w.re / L)| ≤ |a0| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hq1)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    have h4 : |a1 * (w.re / L)| ≤ |a1| := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_of_le_one_right (abs_nonneg _) hq1
    have h5 : Cl * (1 - w.re / L) ≤ Cl := mul_le_of_le_one_right hCl (by linarith)
    have h6 : Cr * (1 - ((L:ℂ) - w).re / L) ≤ Cr := by
      refine mul_le_of_le_one_right hCr ?_
      have : 0 ≤ ((L:ℂ) - w).re / L := div_nonneg (hmem hw).1.le hL.le
      linarith
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) (h1.trans h5))) (h2.trans h6))
  have hxL : ∀ b : ℝ, Tendsto (fun x : ℝ => b * (x / L)) (𝓝[>] 0) (𝓝 0) := by
    intro b
    have h : Continuous fun x : ℝ => b * (x / L) := by fun_prop
    have h0 := h.tendsto 0
    simp only [zero_div, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hxR : ∀ b : ℝ, Tendsto (fun x : ℝ => b * (1 - x / L)) (𝓝[<] L) (𝓝 0) := by
    intro b
    have h : Continuous fun x : ℝ => b * (1 - x / L) := by fun_prop
    have h0 := h.tendsto L
    rw [div_self hL.ne', sub_self, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hre : ∀ x y : ℝ, ((x:ℂ) + y * I).re = x := fun x y => by simp
  have hul : ∀ y ∉ E, Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0) (𝓝 (gl y)) := by
    intro y hy
    have h1 : Tendsto (fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L)) (𝓝[>] 0) (𝓝 a0) := by
      have h : Continuous fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L) := by fun_prop
      have h0 := h.tendsto 0
      simp only [zero_div, sub_zero, mul_one, mul_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 := tendsto_V hL m1 hbl (y := y) ((hcl y hy).sub continuousAt_const)
    have h3 : Tendsto (fun x : ℝ => V L g' ((L : ℂ) - (x + y * I))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hxL Cr)
      filter_upwards [Ioo_mem_nhdsGT hL] with x hx
      have h := abs_V_le hL (w := (L : ℂ) - (x + y * I)) (hmem (by rwa [hre])) b2
      rw [Real.norm_eq_abs]
      refine h.trans (le_of_eq ?_)
      rw [Complex.sub_re, Complex.ofReal_re, hre]
      field_simp
      ring
    have h4 := (h1.add h2).add h3
    rw [show a0 + (gl y - a0) + 0 = gl y by ring] at h4
    refine h4.congr fun x => ?_
    simp only [hu, hre]
  have hur : ∀ y ∉ E, Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[<] L) (𝓝 (gr y)) := by
    intro y hy
    have h1 : Tendsto (fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L)) (𝓝[<] L) (𝓝 a1) := by
      have h : Continuous fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L) := by fun_prop
      have h0 := h.tendsto L
      simp only [div_self hL.ne', sub_self, mul_zero, zero_add, mul_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => V L gl' (x + y * I)) (𝓝[<] L) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hxR Cl)
      filter_upwards [Ioo_mem_nhdsLT hL] with x hx
      have h := abs_V_le hL (w := (x:ℂ) + y * I) (by rwa [hre]) hbl
      rw [hre] at h
      rwa [Real.norm_eq_abs]
    have hsub : Tendsto (fun x : ℝ => L - x) (𝓝[<] L) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun x : ℝ => L - x) (𝓝 L) (𝓝 0) :=
          (continuous_const.sub continuous_id : Continuous fun x : ℝ => L - x).tendsto' L 0
            (sub_self L)
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 (mem_Iio.1 hx)
    have hcont : ContinuousAt g' (-y) := by
      have h4 : ContinuousAt gr (- -y) := by rw [neg_neg]; exact hcr y hy
      exact (h4.comp continuousAt_neg).sub continuousAt_const
    have h3 := (tendsto_V hL m2 b2 hcont).comp hsub
    have e1 : g' (-y) = gr y - a1 := by simp only [hg', neg_neg]
    rw [e1] at h3
    have h4 := (h1.add h2).add h3
    rw [show a1 + 0 + (gr y - a1) = gr y by ring] at h4
    refine h4.congr fun x => ?_
    have e2 : (L : ℂ) - (x + y * I) = ((L - x : ℝ) : ℂ) + (-y : ℝ) * I := by
      push_cast; ring
    simp only [hu, hre, Function.comp_apply, e2]
  have h := eq_zero_of_zero_limits hL (d := f - u) (C := C + (|a0| + |a1| + Cl + Cr)) (E := E)
    (fun w hw => (hf w hw).sub (huh w hw))
    (fun w hw => by simp only [Pi.sub_apply, hper w hw, hup w])
    (fun w hw => (abs_sub _ _).trans (add_le_add (hC w hw) (hub w hw))) hE
    (fun y hy => by
      have h := (hl y hy).sub (hul y hy)
      rwa [sub_self] at h)
    (fun y hy => by
      have h := (hr y hy).sub (hur y hy)
      rwa [sub_self] at h)
  exact sub_eq_zero.1 (h z hz)

/-- The right data in one turn: the jumps read at the height `e t`, plus the winding. -/
noncomputable def turnData (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) (y : ℝ) : ℝ :=
  rightData r (readSteps (jumpSteps jumps) e (2 * π)).value y + r / (2 * π) * y

/-- The data of the disk. -/
noncomputable def diskData (r : ℝ) (jumps : List (ℝ × ℝ)) (y : ℝ) : ℝ :=
  (jumpSteps jumps).value (turnPart y) + r / (2 * π) * turnPart y

theorem turnData_eq (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) (y : ℝ) :
    turnData r jumps e y =
      (readSteps (jumpSteps jumps) e (2 * π)).value (turnPart y) + r / (2 * π) * turnPart y := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  unfold turnData rightData turnPart
  field_simp
  ring

theorem turnData_periodic (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) :
    Function.Periodic (turnData r jumps e) (2 * π) := fun y => by
  rw [turnData_eq, turnData_eq, turnPart_periodic]

theorem diskData_periodic (r : ℝ) (jumps : List (ℝ × ℝ)) :
    Function.Periodic (diskData r jumps) (2 * π) := fun y => by
  unfold diskData; rw [turnPart_periodic]

theorem measurable_diskData (r : ℝ) (jumps : List (ℝ × ℝ)) : Measurable (diskData r jumps) :=
  ((measurable_jumpSteps jumps).comp measurable_turnPart).add (measurable_turnPart.const_mul _)

theorem abs_diskData_le (r : ℝ) (jumps : List (ℝ × ℝ)) (y : ℝ) :
    |diskData r jumps y| ≤ (jumps.map fun m => |m.2|).sum + |r| := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h := turnPart_mem y
  refine (abs_add_le _ _).trans (add_le_add (abs_jumpSteps_le _ _) ?_)
  rw [abs_mul, abs_div, abs_of_pos h2π, abs_of_nonneg h.1, div_mul_eq_mul_div, div_le_iff₀ h2π]
  exact mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _)

theorem abs_turnData_le (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) (y : ℝ) :
    |turnData r jumps e y| ≤ (jumps.map fun m => |m.2|).sum + |r| := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h := turnPart_mem y
  have hS : 0 ≤ (jumps.map fun m => |m.2|).sum :=
    (abs_nonneg _).trans (abs_jumpSteps_le jumps 0)
  rw [turnData_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · change |if turnPart y ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e (turnPart y)) else 0| ≤ _
    split_ifs
    · exact abs_jumpSteps_le _ _
    · rwa [abs_zero]
  · rw [abs_mul, abs_div, abs_of_pos h2π, abs_of_nonneg h.1, div_mul_eq_mul_div, div_le_iff₀ h2π]
    exact mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _)

theorem measurable_turnData (r : ℝ) (jumps : List (ℝ × ℝ)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Ioo 0 (2 * π))) : Measurable (turnData r jumps e) := by
  have h1 : Measurable fun t : ℝ => if t ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e t) else 0 := by
    classical
    set e' : ℝ → ℝ := (Ioo 0 (2 * π)).piecewise e 0 with he'
    have hm : Measurable e' := he.measurable_piecewise continuousOn_const measurableSet_Ioo
    have : (fun t : ℝ => if t ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e t) else 0) =
        fun t => if t ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e' t) else 0 := by
      funext t
      by_cases ht : t ∈ Ioo 0 (2 * π)
      · rw [if_pos ht, if_pos ht, he', Set.piecewise_eq_of_mem _ _ _ ht]
      · rw [if_neg ht, if_neg ht]
    rw [this]
    exact Measurable.ite measurableSet_Ioo ((measurable_jumpSteps jumps).comp hm) measurable_const
  have h2 : Measurable fun y => (readSteps (jumpSteps jumps) e (2 * π)).value (turnPart y) +
      r / (2 * π) * turnPart y :=
    (h1.comp measurable_turnPart).add (measurable_turnPart.const_mul _)
  have e2 : turnData r jumps e = fun y =>
      (readSteps (jumpSteps jumps) e (2 * π)).value (turnPart y) + r / (2 * π) * turnPart y :=
    funext (turnData_eq r jumps e)
  rw [e2]; exact h2

/-- Where the reading `e` of one turn does not meet a jump, the data are continuous. -/
theorem continuousAt_turnData (r : ℝ) (jumps : List (ℝ × ℝ)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Ioo 0 (2 * π))) {y : ℝ} (hy : turnPart y ≠ 0)
    (hj : ∀ m ∈ jumps, m.1 ≠ e (turnPart y)) : ContinuousAt (turnData r jumps e) y := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  set k := ⌊y / (2 * π)⌋ with hk
  have ht : turnPart y ∈ Ioo 0 (2 * π) :=
    ⟨lt_of_le_of_ne (turnPart_mem y).1 hy.symm, (turnPart_mem y).2⟩
  have hty : turnPart y = y - 2 * π * k := rfl
  have hcont : ContinuousAt (fun z : ℝ => z - 2 * π * k) y := by fun_prop
  have hfloor : ∀ᶠ z in 𝓝 y, z - 2 * π * k ∈ Ioo 0 (2 * π) ∧ turnPart z = z - 2 * π * k := by
    have h1 : ∀ᶠ z in 𝓝 y, z - 2 * π * k ∈ Ioo 0 (2 * π) :=
      hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [← hty]; exact ht))
    filter_upwards [h1] with z hz
    refine ⟨hz, ?_⟩
    have : ⌊z / (2 * π)⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ h2π]; have := hz.1; linarith
      · rw [div_lt_iff₀ h2π]; have := hz.2; linarith
    unfold turnPart
    rw [this]
  have hec : ContinuousAt (fun z : ℝ => e (z - 2 * π * k)) y := by
    have h1 : ContinuousAt e (turnPart y) := he.continuousAt (isOpen_Ioo.mem_nhds ht)
    exact ContinuousAt.comp (g := e) (f := fun z : ℝ => z - 2 * π * k) (hty ▸ h1) hcont
  have hstep : ∀ᶠ z in 𝓝 y, (jumpSteps jumps).value (e (z - 2 * π * k)) =
      (jumpSteps jumps).value (e (turnPart y)) := by
    have h1 := eventually_jumpSum jumps (x := e (turnPart y)) hj
    have h2 : e (y - 2 * π * k) = e (turnPart y) := by rw [hty]
    change ∀ᶠ z in 𝓝 y, (jumpSteps jumps).value (e (z - 2 * π * k)) =
      (jumpSteps jumps).value (e (turnPart y))
    have h3 : ∀ᶠ x in 𝓝 (e (y - 2 * π * k)), (jumpSteps jumps).value x =
        (jumpSteps jumps).value (e (turnPart y)) := h2.symm ▸ h1
    exact hec.eventually h3
  have hmain : turnData r jumps e =ᶠ[𝓝 y] fun z =>
      (jumpSteps jumps).value (e (turnPart y)) + r / (2 * π) * (z - 2 * π * k) := by
    filter_upwards [hfloor, hstep] with z hz hs
    rw [turnData_eq, hz.2]
    change (if z - 2 * π * k ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e (z - 2 * π * k))
      else 0) + _ = _
    rw [if_pos hz.1, hs]
  rw [continuousAt_congr hmain]
  fun_prop

theorem continuousAt_diskData (r : ℝ) (jumps : List (ℝ × ℝ)) {y : ℝ} (hy : turnPart y ≠ 0)
    (hj : ∀ m ∈ jumps, m.1 ≠ turnPart y) : ContinuousAt (diskData r jumps) y := by
  have h := continuousAt_turnData r jumps (e := id) continuousOn_id hy hj
  refine h.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ z in 𝓝 y, turnPart z ≠ 0 := by
    have h2π : (0:ℝ) < 2 * π := by positivity
    set k := ⌊y / (2 * π)⌋ with hk
    have hty : turnPart y = y - 2 * π * k := rfl
    have ht : y - 2 * π * k ∈ Ioo 0 (2 * π) :=
      hty ▸ ⟨lt_of_le_of_ne (turnPart_mem y).1 hy.symm, (turnPart_mem y).2⟩
    have hcont : ContinuousAt (fun z : ℝ => z - 2 * π * k) y := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)] with z hz
    have : ⌊z / (2 * π)⌋ = k := by
      rw [Int.floor_eq_iff]
      have hz1 : 0 < z - 2 * π * k := hz.1
      have hz2 : z - 2 * π * k < 2 * π := hz.2
      constructor
      · rw [le_div_iff₀ h2π]; linarith
      · rw [div_lt_iff₀ h2π]; linarith
    unfold turnPart
    rw [this]
    exact hz.1.ne'
  filter_upwards [hne] with z hz
  rw [turnData_eq]
  have hmem : turnPart z ∈ Ioo 0 (2 * π) :=
    ⟨lt_of_le_of_ne (turnPart_mem z).1 hz.symm, (turnPart_mem z).2⟩
  change diskData r jumps z = (if turnPart z ∈ Ioo 0 (2 * π) then
    (jumpSteps jumps).value (id (turnPart z)) else 0) + _
  rw [if_pos hmem]
  rfl

/-- The mean of the data over one turn. -/
noncomputable def turnMean (g : ℝ → ℝ) : ℝ := (∫ y in (0:ℝ)..2 * π, g y) / (2 * π)

private theorem abs_turnMean_le {g : ℝ → ℝ} {B : ℝ} (hg : ∀ y, |g y| ≤ B) : |turnMean g| ≤ B := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  unfold turnMean
  rw [abs_div, abs_of_pos h2π, div_le_iff₀ h2π, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun y _ => by
    rw [Real.norm_eq_abs]; exact hg y).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos h2π]

/-- The kernel of the strip is below a half plane kernel. -/
private theorem P_le_half {m x : ℝ} (hm : 0 < m) (hx : x ∈ Ioo 0 m) (t : ℝ) :
    P m x t ≤ π * x / (4 * (t ^ 2 + x ^ 2)) := by
  set u := π / m * t with hu
  set v := π / m * x with hv
  have hv' := angle_mem hm hx
  rw [← hv] at hv'
  have h1 : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
    have h2 := Real.cosh_two_mul (u / 2)
    have h3 := Real.cosh_sq (u / 2)
    have h4 : (u / 2) ^ 2 ≤ Real.sinh (u / 2) ^ 2 := by
      rw [sq_le_sq, Real.abs_sinh]
      exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    rw [show 2 * (u / 2) = u by ring] at h2
    nlinarith
  have h5 : 2 * v ^ 2 / π ^ 2 ≤ 1 - Real.cos v := by
    have h6 := Real.mul_le_sin (x := v / 2) (by linarith [hv'.1]) (by linarith [hv'.2])
    have h7 : 2 / π * (v / 2) = v / π := by field_simp
    rw [h7] at h6
    have h8 := pow_le_pow_left₀ (div_nonneg hv'.1.le Real.pi_pos.le) h6 2
    have h9 : Real.cos v = 1 - 2 * Real.sin (v / 2) ^ 2 := by
      have := Real.cos_two_mul (v / 2)
      rw [show 2 * (v / 2) = v by ring] at this
      rw [this, Real.cos_sq']; ring
    rw [h9, div_pow] at *
    rw [show 2 * v ^ 2 / π ^ 2 = 2 * (v ^ 2 / π ^ 2) by ring]
    linarith
  have hπ3 : (4:ℝ) ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have h10 : 2 * (t ^ 2 + x ^ 2) / m ^ 2 ≤ Real.cosh u - Real.cos v := by
    have e1 : u ^ 2 / 2 = π ^ 2 * t ^ 2 / (2 * m ^ 2) := by rw [hu]; ring
    have e2 : 2 * v ^ 2 / π ^ 2 = 2 * x ^ 2 / m ^ 2 := by
      rw [hv]; field_simp
    have h11 : 2 * t ^ 2 / m ^ 2 ≤ π ^ 2 * t ^ 2 / (2 * m ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ t ^ 2 * m ^ 2 := by positivity
      nlinarith
    rw [e1] at h1
    rw [e2] at h5
    rw [show 2 * (t ^ 2 + x ^ 2) / m ^ 2 = 2 * t ^ 2 / m ^ 2 + 2 * x ^ 2 / m ^ 2 by ring]
    linarith
  have hx0 : 0 < t ^ 2 + x ^ 2 := by
    have := pow_pos hx.1 2
    positivity
  have h12 : 0 < 2 * (t ^ 2 + x ^ 2) / m ^ 2 := by positivity
  have h13 : Real.sin v ≤ v := Real.sin_le hv'.1.le
  have h14 : 0 ≤ Real.sin v := (Real.sin_pos_of_pos_of_lt_pi hv'.1 hv'.2).le
  unfold P
  rw [← hu, ← hv]
  calc Real.sin v / (2 * m * (Real.cosh u - Real.cos v))
      ≤ v / (2 * m * (2 * (t ^ 2 + x ^ 2) / m ^ 2)) := by
        refine div_le_div₀ hv'.1.le h13 (by positivity) ?_
        exact mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = π * x / (4 * (t ^ 2 + x ^ 2)) := by
        rw [hv]; field_simp; ring

set_option maxHeartbeats 800000 in
/-- **The limit.** Cylinder solutions on strips of length `L n → ∞`, with right data read through
`e n → id` and with slopes tending to `c`, tend at points `exp (w n - L n) → ζ` to the disk solution at
`ζ` plus `c log (1/‖ζ‖)`; and they are bounded by a constant plus slope times the depth. -/
theorem cylinder_limit (r a b₁ b₂ : ℝ) (jumps : List (ℝ × ℝ)) :
    ∃ B : ℝ, ∀ (L driver force : ℕ → ℝ) (e : ℕ → ℝ → ℝ) (u : ℕ → ℂ → ℝ) (c : ℝ) (h : ℂ → ℝ),
      (∀ n, 0 < L n) → Tendsto L atTop atTop →
      (∀ n, ContinuousOn (e n) (Ioo 0 (2 * π))) → (∀ n, InjOn (e n) (Ioo 0 (2 * π))) →
      (∀ y ∈ Ioo 0 (2 * π), Tendsto (fun n => e n y) atTop (𝓝 y)) →
      (∀ n, IsCylinder (L n) r (driver n) (force n) a b₁ b₂
        (readSteps (jumpSteps jumps) (e n) (2 * π)) (u n)) →
      InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 1) →
      (∃ C, ∀ z ∈ Metric.ball (0:ℂ) 1, |h z| ≤ C) →
      (∀ y, turnPart y ≠ 0 → (∀ m ∈ jumps, m.1 ≠ turnPart y) →
        Tendsto h (𝓝[Metric.ball 0 1] cexp (y * I)) (𝓝 (diskData r jumps y))) →
      Tendsto (fun n => (turnMean (fun y => leftData r (driver n) (force n) a b₁ b₂ y +
          r / (2 * π) * y) - turnMean (turnData r jumps (e n))) / L n) atTop (𝓝 c) →
      (∀ n, ∀ w : ℂ, w.re ∈ Ioo 0 (L n) → |u n w| ≤ B +
        |(turnMean (fun y => leftData r (driver n) (force n) a b₁ b₂ y + r / (2 * π) * y) -
          turnMean (turnData r jumps (e n))) / L n| * (L n - w.re)) ∧
      ∀ (ζ : ℂ), ζ ∈ Metric.ball (0:ℂ) 1 → ζ ≠ 0 → ∀ w : ℕ → ℂ,
        (∀ᶠ n in atTop, (w n).re ∈ Ioo 0 (L n)) →
        Tendsto (fun n => cexp (w n - L n)) atTop (𝓝 ζ) →
        Tendsto (fun n => u n (w n)) atTop (𝓝 (h ζ + c * Real.log ‖ζ‖⁻¹)) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  set BR : ℝ := (jumps.map fun m => |m.2|).sum + |r| with hBR
  set BL : ℝ := |b₁| + |b₂| + |r| with hBL
  have hBR0 : 0 ≤ BR := (abs_nonneg _).trans (abs_diskData_le r jumps 0)
  have hBL0 : 0 ≤ BL := by positivity
  refine ⟨BR + 2 * BL + 2 * BR, ?_⟩
  intro L driver force e u c h hL hLt hec hei het hu hh ⟨C, hC⟩ hlim hslope
  set gl : ℕ → ℝ → ℝ := fun n y => leftData r (driver n) (force n) a b₁ b₂ y + r / (2 * π) * y
    with hgl
  set gr : ℕ → ℝ → ℝ := fun n => turnData r jumps (e n) with hgr
  set G : ℝ → ℝ := diskData r jumps with hG
  set A0 : ℕ → ℝ := fun n => turnMean (gl n) with hA0
  set A1 : ℕ → ℝ := fun n => turnMean (gr n) with hA1
  set a1 : ℝ := turnMean G with ha1
  -- the left data oscillate boundedly
  have hglm : ∀ n, Measurable (gl n) := fun n =>
    (measurable_leftData _ _ _ _ _ _).add (measurable_id.const_mul _)
  have hglp : ∀ n, Function.Periodic (gl n) (2 * π) := by
    intro n y
    have h1 := floor_add_turn y (driver n)
    simp only [hgl, leftData]
    rw [h1]
    have e1 : y + 2 * π - 2 * π * ((⌊(y - driver n) / (2 * π)⌋ + 1 : ℤ) : ℝ) =
        y - 2 * π * (⌊(y - driver n) / (2 * π)⌋ : ℤ) := by push_cast; ring
    rw [e1]
    push_cast
    field_simp
    ring
  have hglb : ∀ n y, |gl n y - (a + r / (2 * π) * driver n)| ≤ BL := by
    intro n y
    set k := ⌊(y - driver n) / (2 * π)⌋ with hk
    set t := y - driver n - 2 * π * k with ht
    have ht' : t ∈ Ico 0 (2 * π) := turnPart_mem (y - driver n)
    have e1 : gl n y - (a + r / (2 * π) * driver n) =
        (if y - 2 * π * (k:ℝ) < force n then b₁ else b₂) + r / (2 * π) * t := by
      simp only [hgl, leftData, ← hk, ht]
      field_simp
      ring
    rw [e1]
    have h2 : |r / (2 * π) * t| ≤ |r| := by
      rw [abs_mul, abs_div, abs_of_pos h2π, abs_of_nonneg ht'.1, div_mul_eq_mul_div, div_le_iff₀ h2π]
      exact mul_le_mul_of_nonneg_left ht'.2.le (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    split_ifs
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hgli : ∀ n, IntervalIntegrable (gl n) volume 0 (2 * π) := by
    intro n
    refine (intervalIntegrable_const (c := BL + |a + r / (2 * π) * driver n|)).mono_fun'
      (hglm n).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have h1 := hglb n y
    have h2 := abs_sub_abs_le_abs_sub (gl n y) (a + r / (2 * π) * driver n)
    change ‖gl n y‖ ≤ BL + |a + r / (2 * π) * driver n|
    rw [Real.norm_eq_abs]; linarith
  have hglA : ∀ n y, |gl n y - A0 n| ≤ 2 * BL := by
    intro n y
    set s := a + r / (2 * π) * driver n with hs
    have h1 : A0 n - s = turnMean (fun y => gl n y - s) := by
      simp only [hA0, turnMean]
      rw [intervalIntegral.integral_sub (hgli n) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
    have h2 : |A0 n - s| ≤ BL := h1 ▸ abs_turnMean_le (hglb n)
    have h3 := abs_sub_le (gl n y) s (A0 n)
    rw [abs_sub_comm s] at h3
    have h4 := hglb n y
    linarith
  have hA1b : ∀ n, |A1 n| ≤ BR := fun n => abs_turnMean_le (abs_turnData_le r jumps (e n))
  have ha1b : |a1| ≤ BR := abs_turnMean_le (abs_diskData_le r jumps)
  have hgrm : ∀ n, Measurable (gr n) := fun n => measurable_turnData r jumps (hec n)
  have hgrA : ∀ n y, |gr n y - A1 n| ≤ 2 * BR := by
    intro n y
    have h1 := abs_sub (gr n y) (A1 n)
    have h2 : |gr n y| ≤ BR := abs_turnData_le r jumps (e n) y
    have h3 := hA1b n
    linarith
  have hGA : ∀ y, |G y - a1| ≤ 2 * BR := by
    intro y
    have h1 := abs_sub (G y) a1
    have h2 : |G y| ≤ BR := abs_diskData_le r jumps y
    linarith
  -- the exceptional heights
  set J : Set ℝ := ↑((jumps.map Prod.fst).toFinset) with hJ
  have hJc : J.Countable := Finset.countable_toSet _
  have hJm : ∀ (x : ℝ), x ∉ J → ∀ m ∈ jumps, m.1 ≠ x := by
    intro x hx m hm hmx
    exact hx (by
      rw [hJ, Finset.mem_coe, List.mem_toFinset]
      exact hmx ▸ List.mem_map_of_mem (f := Prod.fst) hm)
  -- the representation of the solutions
  have hrep : ∀ n, ∀ w : ℂ, w.re ∈ Ioo 0 (L n) → u n w =
      A0 n * (1 - w.re / L n) + A1 n * (w.re / L n) + V (L n) (fun s => gl n s - A0 n) w +
        V (L n) (fun s => gr n (-s) - A1 n) (L n - w) := by
    intro n w hw
    obtain ⟨huh, hup, ⟨Cu, huC⟩, hul, hur⟩ := hu n
    set bank := readSteps (jumpSteps jumps) (e n) (2 * π) with hbank
    set E : Set ℝ := (range fun j : ℤ => driver n + 2 * π * j) ∪
      (range fun j : ℤ => force n + 2 * π * j) ∪ turnPart ⁻¹' {0} ∪
      turnPart ⁻¹' {t | t ∈ Ioo 0 (2 * π) ∧ e n t ∈ J} ∪ turnPart ⁻¹' (bank.changes : Set ℝ)
      with hE
    have hEc : E.Countable := by
      refine ((((countable_range _).union (countable_range _)).union
        (countable_turnPart (countable_singleton _))).union (countable_turnPart ?_)).union
        (countable_turnPart bank.changes.countable_toSet)
      refine MapsTo.countable_of_injOn (f := e n) (t := J) (fun t ht => ht.2) ?_ hJc
      exact (hei n).mono fun t ht => ht.1
    have hE1 : ∀ y ∉ E, ∀ j : ℤ, y ≠ driver n + 2 * π * j ∧ y ≠ force n + 2 * π * j :=
      fun y hy j => ⟨fun h' => hy (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, h'.symm⟩)))),
        fun h' => hy (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, h'.symm⟩))))⟩
    have hE2 : ∀ y ∉ E, turnPart y ≠ 0 := fun y hy h' => hy (Or.inl (Or.inl (Or.inr h')))
    have hE3 : ∀ y ∉ E, ∀ m ∈ jumps, m.1 ≠ e n (turnPart y) := by
      intro y hy
      refine hJm _ fun h' => hy (Or.inl (Or.inr ⟨?_, h'⟩))
      exact ⟨lt_of_le_of_ne (turnPart_mem y).1 (hE2 y hy).symm, (turnPart_mem y).2⟩
    have hE4 : ∀ y ∉ E, turnPart y ∉ bank.changes := fun y hy h' => hy (Or.inr h')
    have hcl : ∀ y ∉ E, ContinuousAt (gl n) y := by
      intro y hy
      have h1 := continuousAt_leftData (r := r) (driver := driver n) (force := force n) (a := a)
        (b₁ := b₁) (b₂ := b₂) (y := y) (hE1 y hy)
      exact h1
    exact strip_repr (hL n) (hglm n) (hgrm n) (hglp n) (turnData_periodic r jumps (e n))
      (hglA n) (hgrA n) huh (fun z hz => hup z hz) huC hEc hcl
      (fun y hy => continuousAt_turnData r jumps (hec n) (hE2 y hy) (hE3 y hy))
      (fun y hy => hul y (hE1 y hy)) (fun y hy => hur y (hE4 y hy)) hw
  have haff : ∀ n, ∀ x : ℝ, A0 n * (1 - x / L n) + A1 n * (x / L n) =
      A1 n + (A0 n - A1 n) / L n * (L n - x) := by
    intro n x
    have := (hL n).ne'
    field_simp
    ring
  have hVr : ∀ n (w : ℂ), w.re ∈ Ioo 0 (L n) →
      ((L n : ℂ) - w).re ∈ Ioo 0 (L n) := by
    intro n w hw
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  refine ⟨fun n w hw => ?_, fun ζ hζ hζ0 w hw hwζ => ?_⟩
  · have h1 := abs_V_le (hL n) hw (hglA n)
    have h2 := abs_V_le (hL n) (hVr n w hw) (g := fun s => gr n (-s) - A1 n)
      (C := 2 * BR) (fun s => hgrA n _)
    have hq0 : 0 ≤ w.re / L n := div_nonneg hw.1.le (hL n).le
    have h3 : 2 * BL * (1 - w.re / L n) ≤ 2 * BL :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have h4 : 2 * BR * (1 - ((L n : ℂ) - w).re / L n) ≤ 2 * BR := by
      refine mul_le_of_le_one_right (by positivity) ?_
      have : 0 ≤ ((L n:ℂ) - w).re / L n := div_nonneg (hVr n w hw).1.le (hL n).le
      linarith
    have h5 : |(A0 n - A1 n) / L n * (L n - w.re)| = |(A0 n - A1 n) / L n| * (L n - w.re) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hw.2] : (0:ℝ) ≤ L n - w.re)]
    rw [hrep n w hw, haff]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hA1b n) h5.le)) (h1.trans h3))) (h2.trans h4)).trans
      (le_of_eq ?_))
    simp only [hA0, hA1]
    ring
  · set X : ℝ := Real.log ‖ζ‖⁻¹ with hX
    have hζ1 : ‖ζ‖ < 1 := by rwa [mem_ball_zero_iff] at hζ
    have hζp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hX0 : 0 < X := by
      rw [hX, Real.log_inv]; exact neg_pos.2 (Real.log_neg hζp hζ1)
    set Xn : ℕ → ℝ := fun n => L n - (w n).re with hXn
    have hXt : Tendsto Xn atTop (𝓝 X) := by
      have h1 := (hwζ.norm.log hζp.ne').neg
      rw [hX, Real.log_inv]
      refine h1.congr fun n => ?_
      rw [norm_exp, Real.log_exp, sub_re, ofReal_re, hXn]
      ring
    have hXL : Tendsto (fun n => Xn n / L n) atTop (𝓝 0) := hXt.div_atTop hLt
    -- mean of the right data
    have hA1t : Tendsto A1 atTop (𝓝 a1) := by
      have h1 : Tendsto (fun n => ∫ y in (0:ℝ)..2 * π, gr n y) atTop
          (𝓝 (∫ y in (0:ℝ)..2 * π, G y)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => BR)
          (Eventually.of_forall fun n => (hgrm n).aestronglyMeasurable)
          (Eventually.of_forall fun n => Eventually.of_forall fun y _ => by
            rw [Real.norm_eq_abs]; exact abs_turnData_le r jumps (e n) y)
          intervalIntegrable_const ?_
        have hE : (turnPart ⁻¹' ({0} ∪ J)).Countable :=
          countable_turnPart ((countable_singleton _).union hJc)
        filter_upwards [hE.ae_notMem volume] with y hy _
        have hy0 : turnPart y ≠ 0 := fun h' => hy (Or.inl h')
        have hyJ : turnPart y ∉ J := fun h' => hy (Or.inr h')
        have hty : turnPart y ∈ Ioo 0 (2 * π) :=
          ⟨lt_of_le_of_ne (turnPart_mem y).1 hy0.symm, (turnPart_mem y).2⟩
        have h2 := eventually_jumpSum jumps (x := turnPart y) (hJm _ hyJ)
        have h3 : ∀ᶠ n in atTop, gr n y = G y := by
          filter_upwards [(het _ hty).eventually h2] with n hn
          simp only [hgr, hG, turnData_eq, diskData]
          change (if turnPart y ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e n (turnPart y))
            else 0) + _ = _
          rw [if_pos hty]
          exact congrArg (· + r / (2 * π) * turnPart y) hn
        exact tendsto_const_nhds.congr' (h3.mono fun n hn => hn.symm)
      exact h1.div_const _
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp))
    have hh0 : h 0 = a1 := by
      have h1 := disk_center hh hC (G := G) (by
        have hE : (turnPart ⁻¹' ({0} ∪ J)).Countable :=
          countable_turnPart ((countable_singleton _).union hJc)
        filter_upwards [hE.ae_notMem volume] with y hy _
        exact hlim y (fun h' => hy (Or.inl h')) (hJm _ fun h' => hy (Or.inr h')))
      rw [h1, ha1]; unfold turnMean; ring
    have ha1C : |a1| ≤ C := hh0 ▸ hC 0 (by simp)
    -- the disk solution on the strip
    set hl : ℕ → ℝ → ℝ := fun n y => h (cexp (-(L n : ℂ) + y * I)) with hhl
    have hmemb : ∀ n (z : ℂ), z.re < L n → cexp (z - L n) ∈ Metric.ball (0:ℂ) 1 := by
      intro n z hz
      rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff, sub_re, ofReal_re]; linarith
    have hmemb' : ∀ n (y : ℝ), cexp (-(L n : ℂ) + y * I) ∈ Metric.ball (0:ℂ) 1 := by
      intro n y
      have := hmemb n (y * I) (by simpa using hL n)
      rwa [show (y:ℂ) * I - L n = -(L n : ℂ) + y * I by ring] at this
    have hhc : ContinuousOn h (Metric.ball 0 1) := fun z hz => (hh z hz).1.continuousAt.continuousWithinAt
    have hlc : ∀ n, Continuous (hl n) := fun n =>
      hhc.comp_continuous (by fun_prop) (hmemb' n)
    have hexpP : ∀ z : ℂ, cexp (z + (2 * π : ℝ) * I) = cexp z := by
      intro z
      rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring]
      exact Complex.exp_periodic z
    have hHrep : ∀ n, ∀ z : ℂ, z.re ∈ Ioo 0 (L n) → h (cexp (z - L n)) =
        a1 * (1 - z.re / L n) + a1 * (z.re / L n) + V (L n) (fun s => hl n s - a1) z +
          V (L n) (fun s => G (-s) - a1) (L n - z) := by
      intro n z hz
      set E : Set ℝ := turnPart ⁻¹' ({0} ∪ J) with hE
      have hEc : E.Countable := countable_turnPart ((countable_singleton _).union hJc)
      have hE2 : ∀ y ∉ E, turnPart y ≠ 0 := fun y hy h' => hy (Or.inl h')
      have hE3 : ∀ y ∉ E, ∀ m ∈ jumps, m.1 ≠ turnPart y := fun y hy => hJm _ fun h' => hy (Or.inr h')
      have hopen : IsOpen {z : ℂ | z.re ∈ Ioo 0 (L n)} := isOpen_Ioo.preimage continuous_re
      have hHh : InnerProductSpace.HarmonicOnNhd (fun z => h (cexp (z - L n)))
          {z : ℂ | z.re ∈ Ioo 0 (L n)} := by
        intro z hz
        have h1 := hh _ (hmemb n z hz.2)
        obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball _ (hmemb n z hz.2)
        obtain ⟨Fh, hFa, hFe⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
          (f := h) (z := cexp (z - L n)) (R := R) (hh.mono hsub)
        have hexa : AnalyticAt ℂ (fun z : ℂ => cexp (z - L n)) z :=
          (analyticAt_id.sub analyticAt_const).cexp
        have hcomp : AnalyticAt ℂ (fun z => Fh (cexp (z - L n))) z :=
          AnalyticAt.comp (g := Fh) (f := fun z : ℂ => cexp (z - L n))
            (hFa _ (Metric.mem_ball_self hR)) hexa
        refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hcomp.harmonicAt_re
        filter_upwards [hexa.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hR)] with v hv
        exact hFe hv
      refine strip_repr (f := fun z => h (cexp (z - L n))) (hL n) (hlc n).measurable
        (measurable_diskData r jumps) ?_ (diskData_periodic r jumps) (a0 := a1) (a1 := a1)
        (Cl := 2 * C) (Cr := 2 * BR) ?_ hGA hHh ?_ (C := C) ?_ hEc
        (fun y _ => (hlc n).continuousAt)
        (fun y hy => continuousAt_diskData r jumps (hE2 y hy) (hE3 y hy)) ?_ ?_ hz
      · intro y
        simp only [hhl]
        rw [show -(L n : ℂ) + ((y + 2 * π : ℝ) : ℂ) * I = -(L n : ℂ) + y * I + (2 * π : ℝ) * I by
          push_cast; ring, hexpP]
      · intro y
        have h1 := abs_sub (hl n y) a1
        have h2 : |hl n y| ≤ C := hC _ (hmemb' n y)
        linarith
      · intro z _
        rw [show z + ((2 * π : ℝ) : ℂ) * I - L n = z - L n + (2 * π : ℝ) * I by ring, hexpP]
      · intro z hz
        exact hC _ (hmemb n z hz.2)
      · intro y _
        have h1 : Tendsto (fun x : ℝ => cexp ((x:ℂ) + y * I - L n)) (𝓝 0)
            (𝓝 (cexp (-(L n : ℂ) + y * I))) := by
          have hc : Continuous fun x : ℝ => cexp ((x:ℂ) + y * I - L n) := by fun_prop
          have := hc.tendsto 0
          rwa [show ((0:ℝ):ℂ) + y * I - L n = -(L n : ℂ) + y * I by push_cast; ring] at this
        have h2 := (hhc.continuousAt (Metric.isOpen_ball.mem_nhds (hmemb' n y))).tendsto
        exact (h2.comp h1).mono_left nhdsWithin_le_nhds
      · intro y hy
        refine (hlim y (hE2 y hy) (hE3 y hy)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have hc : Continuous fun x : ℝ => cexp ((x:ℂ) + y * I - L n) := by fun_prop
          have := hc.tendsto (L n)
          rw [show ((L n:ℝ):ℂ) + y * I - L n = y * I by ring] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact hmemb n _ (by simpa using mem_Iio.1 hx)
    -- the three remaining terms
    have hV1 : Tendsto (fun n => V (L n) (fun s => gl n s - A0 n) (w n)) atTop (𝓝 0) := by
      have h1 := hXL.const_mul (2 * BL)
      rw [mul_zero] at h1
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hw] with n hn
      rw [Real.norm_eq_abs]
      refine (abs_V_le (hL n) hn (hglA n)).trans (le_of_eq ?_)
      have := (hL n).ne'
      simp only [hXn]
      field_simp
    set z' : ℕ → ℂ := fun n => (L n : ℂ) - w n + (⌊(w n).im / (2 * π)⌋ : ℤ) * ((2 * π : ℝ) * I)
      with hz'
    have hz're : ∀ n, (z' n).re = Xn n := by
      intro n; simp [hz', hXn]
    have hz'im : ∀ n, (z' n).im = -turnPart ((w n).im) := by
      intro n; simp [hz', turnPart]; ring
    have hVper : ∀ (n) (g : ℝ → ℝ), Function.Periodic g (2 * π) →
        V (L n) g ((L n : ℂ) - w n) = V (L n) g (z' n) := by
      intro n g hg
      have hp : Function.Periodic (V (L n) g) ((2 * π : ℝ) * I) := fun v => V_periodic hg v
      exact ((hp.int_mul _) _).symm
    have hexpz : ∀ n, cexp ((L n : ℂ) - z' n - L n) = cexp (w n - L n) := by
      intro n
      rw [show (L n : ℂ) - z' n - L n = w n - L n + ((-1 - 0 : ℤ) + 1 : ℤ) * 0 +
          ((-⌊(w n).im / (2 * π)⌋ : ℤ) : ℂ) * (2 * π * I) + (L n - L n) by
        simp only [hz']; push_cast; ring]
      rw [sub_self, add_zero, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp
    have hz'm : ∀ᶠ n in atTop, (z' n).re ∈ Ioo 0 (L n) := by
      filter_upwards [hw] with n hn
      rw [hz're]
      exact ⟨by simp only [hXn]; linarith [hn.2], by simp only [hXn]; linarith [hn.1]⟩
    have hVG : Tendsto (fun n => V (L n) (fun s => G (-s) - a1) (z' n)) atTop (𝓝 (h ζ - a1)) := by
      have h1 : Tendsto (fun n => h (cexp (w n - L n))) atTop (𝓝 (h ζ)) :=
        (hhc.continuousAt (Metric.isOpen_ball.mem_nhds hζ)).tendsto.comp hwζ
      have h2 : Tendsto (fun n => V (L n) (fun s => hl n s - a1) (L n - z' n)) atTop (𝓝 0) := by
        have h3 := hXL.const_mul (2 * C)
        rw [mul_zero] at h3
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [hz'm] with n hn
        rw [Real.norm_eq_abs]
        refine (abs_V_le (hL n) (hVr n _ hn) (C := 2 * C) fun y => ?_).trans (le_of_eq ?_)
        · have h4 := abs_sub (hl n y) a1
          have h5 : |hl n y| ≤ C := hC _ (hmemb' n y)
          linarith
        · have := (hL n).ne'
          rw [sub_re, ofReal_re, hz're]
          field_simp
          ring
      have h4 := (h1.sub h2).sub_const a1
      rw [sub_zero] at h4
      refine h4.congr' ?_
      filter_upwards [hz'm] with n hn
      have h5 := hHrep n _ (hVr n _ hn)
      rw [show (L n : ℂ) - ((L n : ℂ) - z' n) = z' n by ring, hexpz] at h5
      have h6 : a1 * (1 - ((L n : ℂ) - z' n).re / L n) + a1 * (((L n : ℂ) - z' n).re / L n) = a1 := by
        ring
      rw [h6] at h5
      rw [h5]; ring
    have hdiff : Tendsto (fun n => V (L n) (fun s => gr n (-s) - A1 n) (z' n) -
        V (L n) (fun s => G (-s) - a1) (z' n)) atTop (𝓝 0) := by
      set δ : ℕ → ℝ → ℝ := fun n s => (gr n (-s) - A1 n) - (G (-s) - a1) with hδ
      set K : ℝ := 2 + 4 * (1 + 8 * π ^ 2) / X ^ 2 with hK
      set bnd : ℝ → ℝ := fun s => π * (2 * X) * K / 4 * (1 + s ^ 2)⁻¹ * (4 * BR) with hbnd
      have hbi : Integrable bnd := (integrable_inv_one_add_sq.const_mul _).mul_const _
      have hXev : ∀ᶠ n in atTop, Xn n ∈ Ioo (X / 2) (2 * X) :=
        hXt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
      have hdct : Tendsto (fun n => ∫ s, P (L n) (z' n).re ((z' n).im - s) * δ n s) atTop
          (𝓝 (∫ _s : ℝ, (0:ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence bnd ?_ ?_ hbi ?_
        · filter_upwards [hz'm] with n hn
          refine ((continuous_P (hL n) hn).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (Measurable.aestronglyMeasurable ?_)
          exact (((hgrm n).comp measurable_neg).sub_const _).sub
            (((measurable_diskData r jumps).comp measurable_neg).sub_const _)
        · filter_upwards [hz'm, hXev] with n hn hXn'
          refine Eventually.of_forall fun s => ?_
          have hδb : |δ n s| ≤ 4 * BR := by
            refine (abs_sub _ _).trans ?_
            have := hgrA n (-s)
            have := hGA (-s)
            linarith
          have hPnn := P_nonneg (hL n) hn ((z' n).im - s)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hPnn]
          refine mul_le_mul ?_ hδb (abs_nonneg _) (by positivity)
          refine (P_le_half (hL n) hn _).trans ?_
          rw [hz're, hz'im]
          set Y := turnPart ((w n).im) with hY
          have hY' := turnPart_mem ((w n).im)
          rw [← hY] at hY'
          have h1 : 1 + s ^ 2 ≤ K * ((-Y - s) ^ 2 + (Xn n) ^ 2) := by
            have h2 : (X / 2) ^ 2 ≤ (Xn n) ^ 2 := pow_le_pow_left₀ (by linarith) hXn'.1.le 2
            have h3 : Y ^ 2 ≤ (2 * π) ^ 2 := pow_le_pow_left₀ hY'.1 hY'.2.le 2
            have h4 : 1 + s ^ 2 ≤ (1 + 8 * π ^ 2) + 2 * (-Y - s) ^ 2 := by
              nlinarith [sq_nonneg (s + 2 * Y)]
            have h5 : (1 + 8 * π ^ 2) ≤ 4 * (1 + 8 * π ^ 2) / X ^ 2 * (Xn n) ^ 2 := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hX0 2)]
              have : X ^ 2 ≤ 4 * (Xn n) ^ 2 := by nlinarith
              have h6 : 0 ≤ 1 + 8 * π ^ 2 := by positivity
              nlinarith
            have h7 : 0 ≤ 4 * (1 + 8 * π ^ 2) / X ^ 2 * (-Y - s) ^ 2 := by positivity
            have h8 : 0 ≤ 2 * (Xn n) ^ 2 := by positivity
            rw [hK]
            nlinarith
          have hden : 0 < (-Y - s) ^ 2 + (Xn n) ^ 2 := by
            have := pow_pos (show 0 < Xn n by linarith [hXn'.1]) 2
            positivity
          have hXnp : 0 ≤ Xn n := by linarith [hXn'.1]
          have h9 : π * Xn n / (4 * ((-Y - s) ^ 2 + (Xn n) ^ 2)) =
              π * Xn n / 4 * ((-Y - s) ^ 2 + (Xn n) ^ 2)⁻¹ := by
            field_simp
          have h10 : ((-Y - s) ^ 2 + (Xn n) ^ 2)⁻¹ ≤ K * (1 + s ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hden]
            linarith
          rw [h9]
          refine (mul_le_mul (show π * Xn n / 4 ≤ π * (2 * X) / 4 by
            have := mul_le_mul_of_nonneg_left hXn'.2.le Real.pi_pos.le
            linarith) h10 (by positivity) (by positivity)).trans (le_of_eq (by ring))
        · have hE : ((fun s : ℝ => -s) ⁻¹' (turnPart ⁻¹' ({0} ∪ J))).Countable :=
            (countable_turnPart ((countable_singleton _).union hJc)).preimage neg_injective
          filter_upwards [hE.ae_notMem volume] with s hs
          have hy0 : turnPart (-s) ≠ 0 := fun h' => hs (Or.inl h')
          have hyJ : turnPart (-s) ∉ J := fun h' => hs (Or.inr h')
          have hty : turnPart (-s) ∈ Ioo 0 (2 * π) :=
            ⟨lt_of_le_of_ne (turnPart_mem _).1 hy0.symm, (turnPart_mem _).2⟩
          have h2 := eventually_jumpSum jumps (x := turnPart (-s)) (hJm _ hyJ)
          have h3 : ∀ᶠ n in atTop, gr n (-s) = G (-s) := by
            filter_upwards [(het _ hty).eventually h2] with n hn
            simp only [hgr, hG, turnData_eq, diskData]
            change (if turnPart (-s) ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e n (turnPart (-s)))
              else 0) + _ = _
            rw [if_pos hty]
            exact congrArg (· + r / (2 * π) * turnPart (-s)) hn
          have h4 : Tendsto (fun n => δ n s) atTop (𝓝 0) := by
            have h5 : Tendsto (fun n => a1 - A1 n) atTop (𝓝 0) := by
              have := (tendsto_const_nhds (x := a1)).sub hA1t
              rwa [sub_self] at this
            refine h5.congr' (h3.mono fun n hn => ?_)
            simp only [hδ, hn]; ring
          have h6 : ∀ᶠ n in atTop, ‖P (L n) (z' n).re ((z' n).im - s) * δ n s‖ ≤
              P (L n) (z' n).re ((z' n).im - s) * |δ n s| ∧
              P (L n) (z' n).re ((z' n).im - s) ≤ π * (2 * X) / (4 * (X / 2) ^ 2) := by
            filter_upwards [hz'm, hXev] with n hn hXn'
            have hPnn := P_nonneg (hL n) hn ((z' n).im - s)
            refine ⟨by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hPnn], ?_⟩
            refine (P_le_half (hL n) hn _).trans ?_
            rw [hz're]
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hXn'.2.le Real.pi_pos.le)
              (by have := pow_pos (half_pos hX0) 2; positivity) ?_
            have h7 : (X / 2) ^ 2 ≤ (Xn n) ^ 2 := pow_le_pow_left₀ (by linarith) hXn'.1.le 2
            have h9 := sq_nonneg ((z' n).im - s)
            linarith only [h7, h9]
          have h8 : Tendsto (fun n => π * (2 * X) / (4 * (X / 2) ^ 2) * |δ n s|) atTop (𝓝 0) := by
            have := h4.abs.const_mul (π * (2 * X) / (4 * (X / 2) ^ 2))
            rwa [abs_zero, mul_zero] at this
          refine squeeze_zero_norm' ?_ h8
          filter_upwards [h6] with n hn
          exact hn.1.trans (mul_le_mul_of_nonneg_right hn.2 (abs_nonneg _))
      rw [integral_zero] at hdct
      refine hdct.congr' ?_
      filter_upwards [hz'm] with n hn
      unfold V
      rw [← integral_sub (integrable_V (hL n) hn _ (g := fun s => gr n (-s) - A1 n)
          (((hgrm n).comp measurable_neg).sub_const _) (C := 2 * BR) fun s => hgrA n _)
        (integrable_V (hL n) hn _ (g := fun s => G (-s) - a1)
          (((measurable_diskData r jumps).comp measurable_neg).sub_const _) (C := 2 * BR)
          fun s => hGA _)]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [hδ]; ring
    have hmain := ((hA1t.add (hslope.mul hXt)).add hV1).add (hdiff.add hVG)
    have e1 : a1 + c * X + 0 + (0 + (h ζ - a1)) = h ζ + c * X := by ring
    rw [e1] at hmain
    refine hmain.congr' ?_
    filter_upwards [hw] with n hn
    have h1 := hrep n _ hn
    rw [haff] at h1
    have hper2 : Function.Periodic (fun s => gr n (-s) - A1 n) (2 * π) := by
      intro s
      have h2 := (turnData_periodic r jumps (e n)).sub_eq (-s)
      simp only [hgr]
      rw [neg_add, ← sub_eq_add_neg, h2]
    rw [hVper n _ hper2] at h1
    rw [h1]
    simp only [hA0, hA1, hXn]
    ring

end Limit

/-! ### One marked cut -/

section Cut

open Complex IGBlueprint.Lib.N79_2

/-- The disk chart of a region that avoids `pole` is a conformal map of the unit disk. -/
theorem chart_conf {c : SphereMap} {W : Region} (hc : Extended c disc W) (hpole : pole ∉ W) :
    SupercriticalConformalCovariance.IsConformalBijection (localCoord c) D (pt ⁻¹' W) ∧
      ∀ ζ ∈ D, pt (localCoord c ζ) = c (pt ζ) := by
  have hmem : ∀ ζ ∈ D, pt ζ ∈ disc := fun ζ hζ => mem_image_of_mem _ hζ
  have hW : ∀ ζ ∈ D, c (pt ζ) ∈ W := fun ζ hζ => hc.1.2.2.1.mapsTo (hmem ζ hζ)
  have hne : ∀ ζ ∈ D, c (pt ζ) ≠ pole := fun ζ hζ h => hpole (h ▸ hW ζ hζ)
  have hval : ∀ ζ ∈ D, pt (localCoord c ζ) = c (pt ζ) := fun ζ hζ => pt_value (hne ζ hζ)
  refine ⟨⟨fun ζ hζ => (hc.1.2.2.2.2 ζ (hmem ζ hζ) (hne ζ hζ)).differentiableWithinAt,
    ⟨fun ζ hζ => ?_, fun a ha b hb hab => ?_, fun z hz => ?_⟩⟩, hval⟩
  · rw [mem_preimage, hval ζ hζ]; exact hW ζ hζ
  · have h := congrArg pt hab
    rw [hval a ha, hval b hb] at h
    exact OnePoint.coe_injective (hc.1.2.2.1.injOn (hmem a ha) (hmem b hb) h)
  · obtain ⟨x, ⟨ζ, hζ, rfl⟩, hx⟩ := hc.1.2.2.1.surjOn hz
    exact ⟨ζ, hζ, by change value (c (pt ζ)) = z; rw [hx]; rfl⟩

/-- The ring of the cut read in the disk of the outer lines. -/
noncomputable def ringMap (I : AnnularCut) (u : ℂ) : ℂ :=
  value (InverseOn I.outer.diskChart disc (pt (value (I.map (pt u)))))

/-- The part of the unit disk seen between the stub and the outer lines. -/
def cutImage (I : AnnularCut) : Set ℂ :=
  {ζ | ζ ∈ D ∧ I.outer.diskChart (pt ζ) ∈ I.region}

theorem stripDisk_eq (I : AnnularCut) (w : ℂ) :
    stripDisk I.modulus I.map I.outer.diskChart w = ringMap I (cexp (w - I.modulus)) := rfl

/-- The part of `marked` that is used. -/
structure CutOk (I : AnnularCut) : Prop where
  pos : 0 < I.modulus
  map : Extended I.map (pt '' ringSet I.modulus) I.region
  chart : Extended I.outer.diskChart disc I.outer.region
  sub : I.region ⊆ I.outer.region
  zero : I.outer.diskChart (pt 0) ∉ I.region
  pole_out : IGBlueprint.pole ∉ I.outer.region
  fillComp : IsCompact I.fill
  fillSub : I.fill ⊆ I.outer.region
  zeroFill : pt 0 ∈ I.fill

theorem cutOk (I : AnnularCut) (hI : I.marked) : CutOk I := by
  obtain ⟨hg, hfill, hcomp, hm, hmap, _, _, ⟨e, he, hstub, _⟩, _⟩ := hI
  have h0 : pt 0 ∈ I.fill := by
    unfold AnnularCut.fill
    rw [hstub]
    exact pt_zero_mem_fill he _
  have hpole : IGBlueprint.pole ∉ I.outer.region := pole_not_mem_region hg.1 _
  refine ⟨hm, hmap, hg.2.2.2.1, diff_subset, ?_, hpole, hcomp, hfill, h0⟩
  rw [hg.2.2.1]
  exact fun h => h.2 h0

theorem cut_fits (I : AnnularCut) (hI : I.marked) : I.fits := hI.2.2.2.2.2.2.2.2

theorem exp_sub_mem {m : ℝ} {w : ℂ} (hw : w ∈ strip m) : cexp (w - m) ∈ ringSet m :=
  exp_mem_ringSet hw

variable {I : AnnularCut}

theorem ringMap_spec (hI : CutOk I) {u : ℂ} (hu : u ∈ ringSet I.modulus) :
    ringMap I u ∈ D ∧ I.outer.diskChart (pt (ringMap I u)) = I.map (pt u) := by
  have h1 : I.map (pt u) ∈ I.region := hI.map.1.2.2.1.mapsTo (mem_image_of_mem _ hu)
  have h2 : I.map (pt u) ∈ I.outer.region := hI.sub h1
  have h3 : pt (value (I.map (pt u))) = I.map (pt u) := pt_value fun h => hI.pole_out (h ▸ h2)
  have h4 : ∃ x, x ∈ disc ∧ I.outer.diskChart x = I.map (pt u) := hI.chart.1.2.2.1.surjOn h2
  have h5 := Classical.epsilon_spec h4
  have h6 : InverseOn I.outer.diskChart disc (I.map (pt u)) =
      Classical.epsilon fun x => x ∈ disc ∧ I.outer.diskChart x = I.map (pt u) := rfl
  rw [← h6] at h5
  obtain ⟨⟨ζ, hζ, hx⟩, hcx⟩ := h5
  have h7 : ringMap I u = ζ := by
    unfold ringMap
    rw [h3, ← hx]
    rfl
  rw [h7]
  exact ⟨hζ, by rw [hx]; exact hcx⟩

theorem ringMap_mem (hI : CutOk I) {u : ℂ} (hu : u ∈ ringSet I.modulus) :
    ringMap I u ∈ cutImage I :=
  ⟨(ringMap_spec hI hu).1, by
    rw [(ringMap_spec hI hu).2]
    exact hI.map.1.2.2.1.mapsTo (mem_image_of_mem _ hu)⟩

theorem ringMap_injOn (hI : CutOk I) : InjOn (ringMap I) (ringSet I.modulus) := by
  intro a ha b hb h
  have h1 := (ringMap_spec hI ha).2
  have h2 := (ringMap_spec hI hb).2
  rw [h] at h1
  exact OnePoint.coe_injective (hI.map.1.2.2.1.injOn (mem_image_of_mem _ ha)
    (mem_image_of_mem _ hb) (h1.symm.trans h2))

theorem ringMap_surjOn (hI : CutOk I) : SurjOn (ringMap I) (ringSet I.modulus) (cutImage I) := by
  intro ζ hζ
  obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := hI.map.1.2.2.1.surjOn hζ.2
  refine ⟨u, hu, ?_⟩
  have h1 := ringMap_spec hI hu
  have h2 : I.outer.diskChart (pt (ringMap I u)) = I.outer.diskChart (pt ζ) := h1.2.trans hx
  exact OnePoint.coe_injective (hI.chart.1.2.2.1.injOn (mem_image_of_mem _ h1.1)
    (mem_image_of_mem _ hζ.1) h2)

theorem ring_isOpen (m : ℝ) : IsOpen (ringSet m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem strip_convex (m : ℝ) : Convex ℝ (strip m) := by
  have h : strip m = Complex.reLm ⁻¹' Ioo 0 m := rfl
  rw [h]
  exact (convex_Ioo 0 m).linear_preimage _

theorem strip_isOpen (m : ℝ) : IsOpen (strip m) := isOpen_Ioo.preimage continuous_re

/-- A branch of the logarithm of the ring around a point. -/
noncomputable def logAt (m : ℝ) (u0 v : ℂ) : ℂ := Complex.log (v / u0) + (Complex.log u0 + m)

theorem exp_logAt {m : ℝ} {u0 v : ℂ} (h0 : u0 ≠ 0) (hv : v ≠ 0) :
    cexp (logAt m u0 v - m) = v := by
  unfold logAt
  rw [show Complex.log (v / u0) + (Complex.log u0 + m) - m =
      Complex.log (v / u0) + Complex.log u0 by ring,
    Complex.exp_add, Complex.exp_log (div_ne_zero hv h0), Complex.exp_log h0, div_mul_cancel₀ v h0]

theorem ring_ne_zero {m : ℝ} {u : ℂ} (hu : u ∈ ringSet m) : u ≠ 0 := by
  intro h
  have h1 := hu.1
  rw [h, norm_zero] at h1
  exact absurd h1 (not_lt.2 (Real.exp_pos _).le)

theorem logAt_self_mem {m : ℝ} {u0 : ℂ} (hu : u0 ∈ ringSet m) : logAt m u0 u0 ∈ strip m := by
  have h0 := ring_ne_zero hu
  have h1 : logAt m u0 u0 = Complex.log u0 + m := by
    unfold logAt; rw [div_self h0, Complex.log_one, zero_add]
  have h2 : (logAt m u0 u0).re = Real.log ‖u0‖ + m := by
    rw [h1, add_re, Complex.log_re, ofReal_re]
  have h3 := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0)).2 hu.1
  have h4 := Real.log_neg (norm_pos_iff.2 h0) hu.2
  exact ⟨by rw [h2]; linarith, by rw [h2]; linarith⟩

theorem differentiableAt_logAt {m : ℝ} {u0 : ℂ} (h0 : u0 ≠ 0) :
    DifferentiableAt ℂ (logAt m u0) u0 := by
  unfold logAt
  refine DifferentiableAt.add_const _ (DifferentiableAt.clog (differentiableAt_id.div_const u0) ?_)
  simp [h0, Complex.one_mem_slitPlane]

theorem ringMap_props (hI : CutOk I) :
    DifferentiableOn ℂ (ringMap I) (ringSet I.modulus) ∧
      ∀ w ∈ strip I.modulus, stripDisk I.modulus I.map I.outer.diskChart w ≠ 0 ∧
        ‖stripDisk I.modulus I.map I.outer.diskChart w‖ < 1 := by
  obtain ⟨hd, h0, h1⟩ := stripDisk_props hI.map hI.chart hI.sub hI.zero hI.pole_out
  refine ⟨fun u0 hu => ?_, fun w hw => ⟨h0 w hw, h1 w hw⟩⟩
  have hu0 := ring_ne_zero hu
  have hmem := logAt_self_mem hu
  have h2 : DifferentiableAt ℂ (fun v => stripDisk I.modulus I.map I.outer.diskChart
      (logAt I.modulus u0 v)) u0 :=
    (hd.differentiableAt ((strip_isOpen _).mem_nhds hmem)).comp u0 (differentiableAt_logAt hu0)
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hu0] with v hv
  rw [stripDisk_eq, exp_logAt hu0 hv]

/-- `ringMap` is open on the ring. -/
theorem ringMap_open (hI : CutOk I) {s : Set ℂ} (hs : s ⊆ ringSet I.modulus) (hso : IsOpen s) :
    IsOpen (ringMap I '' s) := by
  have hring : IsPreconnected (ringSet I.modulus) := by
    have e : ringSet I.modulus = (fun w : ℂ => cexp (w - I.modulus)) '' strip I.modulus := by
      refine Subset.antisymm (fun u hu => ?_) ?_
      · exact ⟨_, logAt_self_mem hu, exp_logAt (ring_ne_zero hu) (ring_ne_zero hu)⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact exp_sub_mem hw
    rw [e]
    exact (strip_convex _).isPreconnected.image _ (by fun_prop)
  rcases ((ringMap_props hI).1.analyticOnNhd (ring_isOpen _)).is_constant_or_isOpen hring with
    ⟨w, hw⟩ | h
  · exfalso
    have hm := hI.pos
    have mem : ∀ x : ℝ, x ∈ Ioo 0 I.modulus → cexp ((x:ℂ) - I.modulus) ∈ ringSet I.modulus :=
      fun x hx => exp_sub_mem (show ((x:ℂ)).re ∈ Ioo 0 I.modulus by simpa using hx)
    have h1 := mem (I.modulus / 3) ⟨by linarith, by linarith⟩
    have h2 := mem (I.modulus / 2) ⟨by linarith, by linarith⟩
    have h3 := ringMap_injOn hI h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have h4 := congrArg norm h3
    rw [norm_exp, norm_exp, Real.exp_eq_exp] at h4
    simp at h4
    linarith
  · exact h s hs hso

/-- The lift of the disk coordinate and the reading of the outer edge. -/
theorem cut_lift (hI : CutOk I) (hf : I.fits) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus,
        cexp (I.diskLift w) = stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle ∧
      (∀ y ∈ Ioo (0:ℝ) (2 * π), I.edgeAngle y ∈ Ioo 0 (2 * π)) ∧
      ∀ y : ℝ, Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (cexp ((I.edgeAngle y : ℂ) * Complex.I))) := by
  obtain ⟨h1, _, h3⟩ := hf
  have h := stripDisk_edge hI.pos hI.map hI.chart hI.sub hI.zero hI.pole_out h1 h3
    (fun ζ => DifferentiableOn ℂ ζ (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus,
        cexp (ζ w) = stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto ζ (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) rfl
  obtain ⟨hP, he⟩ := h
  obtain ⟨hc, hm, _, hr, ht⟩ := he I.edgeAngle rfl
  exact ⟨hP, hc, hm, hr, ht⟩

/-- Periodicity of the lift, and the turn. -/
theorem cut_turn (hI : CutOk I) (hf : I.fits) :
    (∀ w ∈ strip I.modulus, I.diskLift (w + (2 * π : ℝ) * Complex.I) =
        I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      ContinuousOn I.diskTurn (strip I.modulus) ∧
      ∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w := by
  obtain ⟨⟨hd, he, h0⟩, _⟩ := cut_lift hI hf
  have hDm : IsOpen (I.fill)ᶜ := hI.fillComp.isClosed.isOpen_compl
  have hreg : I.outer.region ∩ (I.fill)ᶜ = I.region := rfl
  have hmap : Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ (I.fill)ᶜ) := by
    rw [hreg]; exact hI.map
  obtain ⟨hper, _, τ, hτ, hτ0, _, hτp, _⟩ := disk_turn (m := I.modulus) hI.pos hmap
    hI.chart.1.2.1.1 hI.chart.1.2.1.2.isPreconnected hI.pole_out hDm
    (by rw [compl_compl]; exact hI.fillSub) (by rw [compl_compl]; exact ⟨_, hI.zeroFill⟩)
    hI.chart (by rw [hreg]; exact hI.zero) hd he h0
  have hspec : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτ, hτ0⟩
  obtain ⟨_, _, τ', hτ', hτ'0, hτ'h, hτ'p, huniq⟩ := disk_turn (m := I.modulus) hI.pos hmap
    hI.chart.1.2.1.1 hI.chart.1.2.1.2.isPreconnected hI.pole_out hDm
    (by rw [compl_compl]; exact hI.fillSub) (by rw [compl_compl]; exact ⟨_, hI.zeroFill⟩)
    hI.chart (by rw [hreg]; exact hI.zero) hd he h0
  have heq : EqOn I.diskTurn τ' (strip I.modulus) := huniq _ hspec.1 hspec.2
  refine ⟨hper, hspec.1, hspec.2, hspec.1.1, fun w hw => ?_⟩
  have hw' : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    change (w + (2 * π : ℝ) * Complex.I).re ∈ Ioo 0 I.modulus
    simpa [strip] using hw
  rw [heq hw', heq hw, hτ'p w hw]

/-- The regular mean solves the cylinder problem. -/
theorem cut_cyl (p : PairParameters) (hI : CutOk I) (hf : I.fits) :
    IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r)
      (readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π)) (I.regularMean p) := by
  obtain ⟨_, hc, hm, _, _⟩ := cut_lift hI hf
  have hrb : I.rightBank = readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π) := rfl
  have hiff : ∀ u, I.harmonicCylinder p u ↔
      IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r)
        (readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π)) u := by
    intro u
    have hl : ∀ y : ℝ, I.leftHeight p y + AnnularCut.γ p * y =
        leftData p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y +
          p.r / (2 * π) * y := fun y => rfl
    have hr : ∀ y : ℝ, I.rightHeight p y + AnnularCut.γ p * y =
        rightData p.r (readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π)).value y +
          p.r / (2 * π) * y := fun y => rfl
    have hd : ∀ z : ℂ, deck 1 z = z + (2 * π : ℝ) * Complex.I := by
      intro z
      unfold deck fullTurn
      push_cast; ring
    unfold AnnularCut.harmonicCylinder IsCylinder
    simp only [hl, hr, hd, hrb]
    exact Iff.rfl
  obtain ⟨u, hu⟩ := exists_isCylinder hI.pos p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q)
    (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact (hiff _).1 (Classical.epsilon_spec (p := I.harmonicCylinder p) ⟨u, (hiff u).2 hu⟩)

/-- The mean of the field read along the strip. -/
noncomputable def stripMean (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ :=
  I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w

theorem strip_add {m : ℝ} {w : ℂ} (hw : w ∈ strip m) (y : ℝ) : w + y * Complex.I ∈ strip m := by
  change (w + y * Complex.I).re ∈ Ioo 0 m
  simpa [strip] using hw

theorem stripMean_props (p : PairParameters) (hI : CutOk I) (hf : I.fits) :
    ContinuousOn (stripMean p I) (strip I.modulus) ∧
      ∀ w ∈ strip I.modulus, ∀ k : ℤ,
        stripMean p I (w + k * ((2 * π : ℝ) * Complex.I)) = stripMean p I w := by
  obtain ⟨⟨hd, _, _⟩, _⟩ := cut_lift hI hf
  obtain ⟨hper, _, _, htc, htp⟩ := cut_turn hI hf
  obtain ⟨hh, hcp, _⟩ := cut_cyl p hI hf
  constructor
  · have h1 : ContinuousOn (I.regularMean p) (strip I.modulus) := fun w hw =>
      (hh w hw).1.continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun w => (I.diskLift w).im - w.im) (strip I.modulus) :=
      (Complex.continuous_im.comp_continuousOn hd.continuousOn).sub
        Complex.continuous_im.continuousOn
    exact (h1.add (continuousOn_const.mul h2)).add (continuousOn_const.mul htc)
  · have h1 : ∀ w ∈ strip I.modulus,
        stripMean p I (w + (2 * π : ℝ) * Complex.I) = stripMean p I w := by
      intro w hw
      unfold stripMean
      rw [hcp w hw, hper w hw, htp w hw, add_im, add_im]
      ring
    intro w hw k
    have hs : ∀ j : ℤ, w + j * ((2 * π : ℝ) * Complex.I) ∈ strip I.modulus := by
      intro j
      have h := strip_add hw (j * (2 * π))
      rwa [show ((j * (2 * π) : ℝ) : ℂ) * Complex.I = j * ((2 * π : ℝ) * Complex.I) by
        push_cast; ring] at h
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← h1 _ (hs n)]
      congr 1
      push_cast; ring
    | pred n ih =>
      rw [← ih, ← h1 _ (hs (-(n:ℤ) - 1))]
      congr 1
      push_cast; ring

/-- The physical mean at a point of the region is read at any point of the strip that lands there. -/
theorem physicalMean_eq (p : PairParameters) (hI : CutOk I) (hf : I.fits) {w : ℂ}
    (hw : w ∈ strip I.modulus) :
    I.physicalMean p (localCoord I.outer.diskChart (ringMap I (cexp (w - I.modulus)))) =
      stripMean p I w := by
  set ζ := ringMap I (cexp (w - I.modulus)) with hζ
  have h1 := ringMap_spec hI (exp_sub_mem hw)
  rw [← hζ] at h1
  have h2 : pt (localCoord I.outer.diskChart ζ) = I.outer.diskChart (pt ζ) :=
    (chart_conf hI.chart hI.pole_out).2 ζ h1.1
  set k : ℤ := ⌊w.im / (2 * π)⌋ with hk
  set w0 : ℂ := w + ((-k : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I) with hw0
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hw0r : w0.re = w.re := by simp [hw0]
  have hw0i : w0.im = turnPart w.im := by
    simp [hw0, turnPart, ← hk]; ring
  have hexp : cexp (w0 - I.modulus) = cexp (w - I.modulus) := by
    rw [show w0 - I.modulus = w - I.modulus + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by
      rw [hw0]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hlp : ∀ v : ℂ, I.logPoint v = I.map (pt (cexp (v - I.modulus))) := fun v => rfl
  have hex : ∃ v : ℂ, v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧
      I.logPoint v = pt (localCoord I.outer.diskChart ζ) := by
    refine ⟨w0, hw0r ▸ hw, hw0i ▸ turnPart_mem _, ?_⟩
    rw [hlp, hexp, h2, h1.2]
  obtain ⟨hvr, hvi, hvl⟩ := Classical.epsilon_spec hex
  set v := Classical.epsilon (fun v : ℂ => v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧
      I.logPoint v = pt (localCoord I.outer.diskChart ζ)) with hv
  have hv0 : v = w0 := by
    have h3 : I.map (pt (cexp (v - I.modulus))) = I.map (pt (cexp (w - I.modulus))) := by
      rw [← hlp, hvl, h2, h1.2]
    have h4 : cexp (v - I.modulus) = cexp (w0 - I.modulus) := by
      rw [hexp]
      exact OnePoint.coe_injective (hI.map.1.2.2.1.injOn
        (mem_image_of_mem _ (exp_sub_mem (show v ∈ strip I.modulus from hvr)))
        (mem_image_of_mem _ (exp_sub_mem hw)) h3)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : v.im = w0.im + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have h6 := turnPart_mem w.im
    rw [← hw0i] at h6
    have h7 : (n:ℝ) = 0 := by
      have h8 : v.im < 2 * π := hvi.2
      have h9 : 0 ≤ v.im := hvi.1
      have h10 : -1 < (n:ℝ) := by nlinarith [h6.2]
      have h11 : (n:ℝ) < 1 := by nlinarith [h6.1]
      have h12 : -1 < n := by exact_mod_cast h10
      have h13 : n < 1 := by exact_mod_cast h11
      have : n = 0 := by omega
      simp [this]
    have h14 : n = 0 := by exact_mod_cast h7
    rw [h14] at hn
    simpa using congrArg (· + (I.modulus : ℂ)) hn
  have h15 : I.physicalMean p (localCoord I.outer.diskChart ζ) = stripMean p I v := rfl
  rw [h15, hv0, hw0]
  exact (stripMean_props p hI hf).2 w hw _

/-- The physical mean read in the disk is continuous. -/
theorem continuousOn_meanDisk (p : PairParameters) (hI : CutOk I) (hf : I.fits) :
    IsOpen (cutImage I) ∧
      ContinuousOn (fun ζ => I.physicalMean p (localCoord I.outer.diskChart ζ)) (cutImage I) := by
  have himg : cutImage I = ringMap I '' ringSet I.modulus := by
    refine Subset.antisymm (ringMap_surjOn hI) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ringMap_mem hI hu
  have hopen : IsOpen (cutImage I) := himg ▸ ringMap_open hI Subset.rfl (ring_isOpen _)
  refine ⟨hopen, fun ζ0 hζ0 => ?_⟩
  set inv := Function.invFunOn (ringMap I) (ringSet I.modulus) with hinv
  have hex : ∀ ζ ∈ cutImage I, ∃ u ∈ ringSet I.modulus, ringMap I u = ζ := fun ζ hζ =>
    ringMap_surjOn hI hζ
  have hmem : ∀ ζ ∈ cutImage I, inv ζ ∈ ringSet I.modulus := fun ζ hζ =>
    Function.invFunOn_mem (hex ζ hζ)
  have heq : ∀ ζ ∈ cutImage I, ringMap I (inv ζ) = ζ := fun ζ hζ =>
    Function.invFunOn_eq (hex ζ hζ)
  set u0 := inv ζ0 with hu0
  have hu0m := hmem ζ0 hζ0
  rw [← hu0] at hu0m
  have hne := ring_ne_zero hu0m
  have hic : ContinuousAt inv ζ0 := by
    refine (nhds_basis_opens (inv ζ0)).tendsto_right_iff.2 fun s hs => ?_
    have h1 : IsOpen (ringMap I '' (s ∩ ringSet I.modulus)) :=
      ringMap_open hI inter_subset_right (hs.2.inter (ring_isOpen _))
    have h2 : ζ0 ∈ ringMap I '' (s ∩ ringSet I.modulus) :=
      ⟨u0, ⟨hu0 ▸ hs.1, hu0m⟩, heq ζ0 hζ0⟩
    filter_upwards [h1.mem_nhds h2] with ζ hζ
    obtain ⟨u, ⟨hus, hur⟩, rfl⟩ := hζ
    have h3 : inv (ringMap I u) = u :=
      ringMap_injOn hI (hmem _ (ringMap_mem hI hur)) hur (heq _ (ringMap_mem hI hur))
    rw [h3]; exact hus
  have hw : ContinuousAt (fun ζ => logAt I.modulus u0 (inv ζ)) ζ0 :=
    ContinuousAt.comp (g := logAt I.modulus u0) (f := inv)
      (hu0 ▸ (differentiableAt_logAt hne).continuousAt) hic
  have hG : ContinuousAt (stripMean p I) (logAt I.modulus u0 (inv ζ0)) := by
    rw [← hu0]
    exact (stripMean_props p hI hf).1.continuousAt
      ((strip_isOpen _).mem_nhds (logAt_self_mem hu0m))
  have hcomp : ContinuousAt (fun ζ => stripMean p I (logAt I.modulus u0 (inv ζ))) ζ0 :=
    ContinuousAt.comp (g := stripMean p I) (f := fun ζ => logAt I.modulus u0 (inv ζ)) hG hw
  refine (hcomp.congr_of_eventuallyEq ?_).continuousWithinAt
  have h5 : ∀ᶠ ζ in 𝓝 ζ0, logAt I.modulus u0 (inv ζ) ∈ strip I.modulus :=
    hw.preimage_mem_nhds ((strip_isOpen _).mem_nhds (by rw [← hu0]; exact logAt_self_mem hu0m))
  filter_upwards [h5, hopen.mem_nhds hζ0] with ζ hζs hζ
  have h6 := ring_ne_zero (hmem ζ hζ)
  rw [← physicalMean_eq p hI hf hζs, exp_logAt hne h6, heq ζ hζ]

/-- **Deep cuts.** Uniformly over the cuts of large modulus: near the outer circle the lift is close to the identity, the turn
is small, the outer edge is read almost by the identity, and the disk annulus is covered. -/
theorem cut_far (M ε : ℝ) (hM : 2 ≤ M) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ L0 : ℝ, ∀ I : AnnularCut, CutOk I → I.fits → L0 ≤ I.modulus →
      (∀ w ∈ strip I.modulus, I.modulus - M < w.re →
        ‖I.diskLift w - (w - I.modulus)‖ ≤ ε ∧ |I.diskTurn w| ≤ 2 * ε) ∧
      (∀ y : ℝ, |I.edgeAngle y - y| ≤ ε) ∧
      ∀ ζ : ℂ, Real.exp (-(M - 1)) < ‖ζ‖ → ‖ζ‖ < 1 →
        ∃ w ∈ strip I.modulus, I.modulus - M < w.re ∧ ringMap I (cexp (w - I.modulus)) = ζ := by
  obtain ⟨L1, hL1⟩ := strip_decay (M := M + 1) (ε := ε) (by linarith) hε
  refine ⟨max L1 (M + 1), fun I hI hf hIm => ?_⟩
  set m := I.modulus with hm
  have hm0 : 0 < m := hI.pos
  have hmM : M + 1 ≤ m := (le_max_right _ _).trans hIm
  obtain ⟨⟨hd, hexp, h0⟩, _, _, _, hedge⟩ := cut_lift hI hf
  obtain ⟨hper, hlift, ht0, htc, _⟩ := cut_turn hI hf
  have hprops := (ringMap_props hI).2
  rw [← hm] at hd hexp h0 hedge hper hlift ht0 htc hprops
  set g : ℂ → ℂ := fun z => I.diskLift (z + m) - z with hg
  set S : Set ℂ := {z | z.re ∈ Ioo (-m) 0} with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_re
  have hshift : ∀ z ∈ S, z + m ∈ strip m := by
    intro z hz
    change (z + (m:ℂ)).re ∈ Ioo 0 m
    rw [add_re, ofReal_re]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hgd : DifferentiableOn ℂ g S := by
    intro z hz
    exact (((hd.differentiableAt ((strip_isOpen _).mem_nhds (hshift z hz))).comp z
      (differentiableAt_id.add_const _)).sub differentiableAt_id).differentiableWithinAt
  have hgper : ∀ z : ℂ, z.re ∈ Ioo (-m) 0 → g (z + 2 * π * Complex.I) = g z := by
    intro z hz
    have h1 := hper _ (hshift z hz)
    rw [show ((2 * π : ℝ) : ℂ) = 2 * (π:ℂ) by push_cast; ring] at h1
    simp only [hg]
    rw [show z + 2 * π * Complex.I + m = z + m + 2 * π * Complex.I by ring, h1]
    ring
  have hneg : ∀ w ∈ strip m, (I.diskLift w).re < 0 := by
    intro w hw
    have h1 := (hprops w hw).2
    rw [← hexp w hw, norm_exp, Real.exp_lt_one_iff] at h1
    exact h1
  have hgre : ∀ z : ℂ, z.re ∈ Ioo (-m) 0 → (g z).re ≤ -z.re := by
    intro z hz
    have h1 := hneg _ (hshift z hz)
    simp only [hg, sub_re]
    linarith
  -- the real part of the lift tends to zero uniformly at the outer edge
  have hunif : ∀ η > 0, ∃ δ > 0, ∀ z : ℂ, z.re ∈ Ioo (-δ) 0 → |(g z).re| ≤ η := by
    intro η hη
    set A : Set ℂ := {w | w ∈ strip m → |(I.diskLift w).re| < η / 2} with hA
    set K : Set ℂ := (fun y : ℝ => (m:ℂ) + y * Complex.I) '' Icc 0 (2 * π) with hK
    have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
    have hKA : K ⊆ interior A := by
      rintro _ ⟨y, _, rfl⟩
      rw [mem_interior_iff_mem_nhds]
      have h1 : Tendsto (fun w => Real.log ‖stripDisk m I.map I.outer.diskChart w‖)
          (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 0) := by
        have h2 := (hedge y).norm
        rw [norm_exp_ofReal_mul_I] at h2
        have h3 := h2.log one_ne_zero
        rwa [Real.log_one] at h3
      have h4 : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I),
          |Real.log ‖stripDisk m I.map I.outer.diskChart w‖| < η / 2 := by
        have := h1.abs
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds (half_pos hη))
      rw [eventually_nhdsWithin_iff] at h4
      filter_upwards [h4] with w hw hws
      have h5 := hw hws
      rwa [← hexp w hws, norm_exp, Real.log_exp] at h5
    obtain ⟨δ, hδ, hsub⟩ := hKc.exists_thickening_subset_open isOpen_interior hKA
    refine ⟨min (min δ m) (η / 2), lt_min (lt_min hδ hm0) (half_pos hη), fun z hz => ?_⟩
    have hzδ : -δ < z.re :=
      lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hz.1
    have hzm : -m < z.re :=
      lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) hz.1
    have hzη : -(η / 2) < z.re := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hz.1
    have hzS : z ∈ S := ⟨hzm, hz.2⟩
    set k : ℤ := ⌊z.im / (2 * π)⌋ with hk
    set z' : ℂ := z - k * (2 * π * Complex.I) with hz'
    have hz're : z'.re = z.re := by simp [hz']
    have hz'im : z'.im = turnPart z.im := by simp [hz', turnPart, ← hk]; ring
    have hz'S : z' ∈ S := by change z'.re ∈ Ioo (-m) 0; rw [hz're]; exact hzS
    have hgz : g z' = g z := by
      have hp : ∀ j : ℤ, g (z' + j * (2 * π * Complex.I)) = g z' := by
        intro j
        have hmem : ∀ i : ℤ, (z' + i * (2 * π * Complex.I)).re ∈ Ioo (-m) 0 := by
          intro i
          have : (z' + i * (2 * π * Complex.I)).re = z'.re := by simp
          rw [this]; exact hz'S
        induction j using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [← ih, ← hgper _ (hmem n)]
          congr 1
          push_cast; ring
        | pred n ih =>
          rw [← ih, ← hgper _ (hmem (-(n:ℤ) - 1))]
          congr 1
          push_cast; ring
      rw [← hp k]
      congr 1
      rw [hz']; ring
    have hthick : z' + m ∈ Metric.thickening δ K := by
      refine Metric.mem_thickening_iff.2 ⟨(m:ℂ) + z'.im * Complex.I,
        ⟨z'.im, hz'im ▸ Ico_subset_Icc_self (turnPart_mem _), rfl⟩, ?_⟩
      have h6 : z' + m - ((m:ℂ) + z'.im * Complex.I) = (z'.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, h6, norm_real, Real.norm_eq_abs, hz're, abs_of_neg hz.2]
      linarith
    have h7 := interior_subset (hsub hthick) (hshift z' hz'S)
    rw [← hgz]
    have h9 := abs_lt.1 h7
    have h11 : z'.re < 0 := by rw [hz're]; exact hz.2
    have h12 : -(η / 2) < z'.re := by rw [hz're]; exact hzη
    simp only [hg, sub_re]
    rw [abs_le]
    exact ⟨by linarith [h9.1], by linarith [h9.2]⟩
  have hg0 : Tendsto g (𝓝[S] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => z + m) (𝓝[S] 0) (𝓝[strip m] (m:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℂ => z + m) (𝓝 0) (𝓝 (m:ℂ)) :=
          (continuous_id.add continuous_const : Continuous fun z : ℂ => z + m).tendsto' 0 _
            (zero_add _)
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using hshift z hz
    have h2 := (h0.comp h1).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := S)))
    rwa [sub_zero] at h2
  obtain ⟨h, hhd, heqon, hhb⟩ := hL1 m ((le_max_left _ _).trans hIm) g hgd hgper hgre hunif hg0
  set T : Set ℂ := {z | z.re ∈ Ioo (-(M + 1)) (M + 1)} with hT
  have hTo : IsOpen T := isOpen_Ioo.preimage continuous_re
  have hlift' : ∀ w ∈ strip m, m - (M + 1) < w.re → I.diskLift w = (w - m) + h (w - m) := by
    intro w hw hwm
    have h1 : (w - m).re ∈ Ioo (-(M + 1)) 0 := by
      rw [sub_re, ofReal_re]
      exact ⟨by linarith, by linarith [hw.2]⟩
    have h2 : h (w - m) = g (w - m) := heqon h1
    rw [h2]
    simp only [hg, sub_add_cancel]
    ring
  have hnorm : ∀ w ∈ strip m, m - M < w.re → ‖I.diskLift w - (w - m)‖ ≤ ε := by
    intro w hw hwm
    rw [hlift' w hw (by linarith), add_sub_cancel_left]
    refine hhb _ ?_
    rw [sub_re, ofReal_re]
    exact ⟨by linarith, by linarith [hw.2]⟩
  have hderiv : ∀ z : ℂ, z.re ∈ Ioo (-M) 1 → ‖deriv h z‖ ≤ ε := by
    intro z hz
    have hsub : Metric.closedBall z 1 ⊆ T := by
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have h1 := (abs_re_le_norm (v - z)).trans hv
      rw [sub_re, abs_le] at h1
      exact ⟨by linarith [hz.1, h1.1], by linarith [hz.2, h1.2]⟩
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := ε)
      (f := h) one_pos (hhd.diffContOnCl_ball hsub)
      (fun v hv => hhb v (hsub (Metric.sphere_subset_closedBall hv)))
    rwa [div_one] at h2
  -- the turn
  set W : Set ℂ := {w | w.re ∈ Ioo (m - M) m} with hW
  have hWs : W ⊆ strip m := fun w hw => ⟨by linarith [hw.1], hw.2⟩
  have hWo : IsOpen W := isOpen_Ioo.preimage continuous_re
  have hWc : IsPreconnected W := by
    have : W = Complex.reLm ⁻¹' Ioo (m - M) m := rfl
    rw [this]
    exact ((convex_Ioo _ _).linear_preimage _).isPreconnected
  set dv : ℂ → ℂ := fun w => 1 + deriv h (w - m) with hdv
  have hmemT : ∀ w ∈ W, w - m ∈ T ∧ (w - (m:ℂ)).re ∈ Ioo (-M) 1 := by
    intro w hw
    have h1 : (w - (m:ℂ)).re = w.re - m := by rw [sub_re, ofReal_re]
    refine ⟨?_, ?_⟩
    · change (w - (m:ℂ)).re ∈ Ioo (-(M + 1)) (M + 1)
      rw [h1]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rw [h1]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hdd : ∀ w ∈ W, deriv I.diskLift w = dv w := by
    intro w hw
    have h1 : I.diskLift =ᶠ[𝓝 w] fun v => (v - m) + h (v - m) := by
      filter_upwards [hWo.mem_nhds hw] with v hv
      exact hlift' v (hWs hv) (by linarith [hv.1])
    have h2 : DifferentiableAt ℂ h (w - m) := hhd.differentiableAt (hTo.mem_nhds (hmemT w hw).1)
    have h3 : HasDerivAt (fun v => (v - m) + h (v - m)) (1 + deriv h (w - m) * 1) w :=
      ((hasDerivAt_id w).sub_const _).add
        (h2.hasDerivAt.comp w ((hasDerivAt_id w).sub_const _))
    rw [h1.deriv_eq, h3.deriv, mul_one]
  have hdn : ∀ w ∈ W, ‖deriv h (w - m)‖ ≤ 1 / 4 := fun w hw =>
    (hderiv _ (hmemT w hw).2).trans hε4
  have harg : ∀ w ∈ W, |(dv w).arg| ≤ 3 / 2 * ε := by
    intro w hw
    have h1 := Complex.norm_log_one_add_half_le_self (z := deriv h (w - m))
      ((hdn w hw).trans (by norm_num))
    have h2 := (abs_im_le_norm (Complex.log (1 + deriv h (w - m)))).trans h1
    rw [Complex.log_im] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hderiv _ (hmemT w hw).2) (by norm_num))
  have hslit : ∀ w ∈ W, dv w ∈ Complex.slitPlane := by
    intro w hw
    refine Or.inl ?_
    have h1 := (abs_re_le_norm (deriv h (w - m))).trans (hdn w hw)
    rw [abs_le] at h1
    simp only [hdv, add_re, one_re]
    linarith [h1.1]
  set kk : ℂ → ℝ := fun w => (I.diskTurn w - (dv w).arg) / (2 * π) with hkk
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hkint : ∀ w ∈ W, ∃ n : ℤ, kk w = n := by
    intro w hw
    obtain ⟨hne, hpol⟩ := hlift.2 w (hWs hw)
    rw [hdd w hw] at hne hpol
    have h1 := Complex.norm_mul_exp_arg_mul_I (dv w)
    have h2 : cexp ((I.diskTurn w : ℂ) * Complex.I) = cexp (((dv w).arg : ℂ) * Complex.I) := by
      refine mul_left_cancel₀ (a := (‖dv w‖ : ℂ)) (by simpa using hne) ?_
      rw [h1]
      exact hpol.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have h3 := congrArg Complex.im hn
    simp at h3
    simp only [hkk]
    rw [h3]
    field_simp
    ring
  have hkc : ContinuousOn kk W := by
    have h1 : ContinuousOn dv W := by
      have h2 : ContinuousOn (deriv h) T := ((hhd.analyticOnNhd hTo).deriv).continuousOn
      refine continuousOn_const.add (h2.comp (continuousOn_id.sub continuousOn_const) ?_)
      exact fun w hw => (hmemT w hw).1
    have h3 : ContinuousOn (fun w => (dv w).arg) W := fun w hw =>
      (Complex.continuousAt_arg (hslit w hw)).comp_continuousWithinAt (h1 w hw)
    exact ((htc.mono hWs).sub h3).div_const _
  have hzero : ∃ w ∈ W, kk w = 0 := by
    have h1 : ∀ᶠ w in 𝓝[strip m] (m:ℂ), |I.diskTurn w| < 1 := by
      have := ht0.abs
      rw [abs_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    set t : ℝ := min (δ / 2) (1 / 2) with ht
    have ht0' : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have ht2 : t ≤ δ / 2 := min_le_left _ _
    have hwW : (((m - t : ℝ)) : ℂ) ∈ W := by
      change (((m - t : ℝ)) : ℂ).re ∈ Ioo (m - M) m
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
    refine ⟨_, hwW, ?_⟩
    have h2 : |I.diskTurn ((m - t : ℝ) : ℂ)| < 1 := by
      refine hball ?_ (hWs hwW)
      rw [dist_eq_norm, show (((m - t : ℝ)) : ℂ) - m = ((-t : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht0']
      linarith
    obtain ⟨n, hn⟩ := hkint _ hwW
    have h3 : |kk ((m - t : ℝ) : ℂ)| < 1 := by
      simp only [hkk]
      rw [abs_div, abs_of_pos h2π, div_lt_one h2π]
      refine (abs_sub _ _).trans_lt ?_
      have h4 := harg _ hwW
      linarith [Real.two_le_pi]
    rw [hn] at h3 ⊢
    have h5 : |n| < 1 := by exact_mod_cast h3
    have h6 : n = 0 := Int.abs_lt_one_iff.1 h5
    simp [h6]
  have hkzero : ∀ w ∈ W, kk w = 0 := by
    intro w hw
    obtain ⟨w1, hw1, hk1⟩ := hzero
    obtain ⟨n, hn⟩ := hkint w hw
    by_contra hne
    have hn0 : n ≠ 0 := fun h' => hne (by rw [hn, h', Int.cast_zero])
    have hhalf : ∃ v ∈ W, kk v = 1 / 2 ∨ kk v = -(1 / 2) := by
      rcases lt_or_gt_of_ne hn0 with hneg' | hpos
      · have h1 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        obtain ⟨v, hv, hvv⟩ := hWc.intermediate_value hw hw1 hkc
          (show -(1/2 : ℝ) ∈ Icc (kk w) (kk w1) by
            rw [hn, hk1]; exact ⟨by linarith, by norm_num⟩)
        exact ⟨v, hv, Or.inr hvv⟩
      · have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        obtain ⟨v, hv, hvv⟩ := hWc.intermediate_value hw1 hw hkc
          (show (1/2 : ℝ) ∈ Icc (kk w1) (kk w) by
            rw [hn, hk1]; exact ⟨by norm_num, by linarith⟩)
        exact ⟨v, hv, Or.inl hvv⟩
    obtain ⟨v, hv, hvv⟩ := hhalf
    obtain ⟨j, hj⟩ := hkint v hv
    rw [hj] at hvv
    rcases hvv with hvv | hvv
    · have : (2 * j : ℤ) = 1 := by exact_mod_cast (show (2 * (j:ℝ)) = 1 by rw [hvv]; ring)
      omega
    · have : (2 * j : ℤ) = -1 := by exact_mod_cast (show (2 * (j:ℝ)) = -1 by rw [hvv]; ring)
      omega
  -- the edge
  have hedgeA : ∀ y : ℝ, I.edgeAngle y = y + (h (y * Complex.I)).im := by
    intro y
    have hy : (y:ℂ) * Complex.I ∈ T := by
      change ((y:ℂ) * Complex.I).re ∈ Ioo (-(M + 1)) (M + 1)
      rw [mul_I_re, ofReal_im, neg_zero]
      exact ⟨by linarith, by linarith⟩
    have hne : (𝓝[strip m] ((m:ℂ) + y * Complex.I)).NeBot := by
      have h1 : Tendsto (fun t : ℝ => (m:ℂ) + y * Complex.I - t) (𝓝[>] 0)
          (𝓝[strip m] ((m:ℂ) + y * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun t : ℝ => (m:ℂ) + y * Complex.I - t) (𝓝 0)
              (𝓝 ((m:ℂ) + y * Complex.I)) :=
            (by fun_prop : Continuous fun t : ℝ => (m:ℂ) + y * Complex.I - t).tendsto' 0 _
              (by simp)
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm0] with t ht
          change ((m:ℂ) + y * Complex.I - t).re ∈ Ioo 0 m
          have : ((m:ℂ) + y * Complex.I - t).re = m - t := by simp
          rw [this]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact h1.neBot
    have h2 : Tendsto I.diskLift (𝓝[strip m] ((m:ℂ) + y * Complex.I))
        (𝓝 (y * Complex.I + h (y * Complex.I))) := by
      have h3 : ContinuousAt (fun w : ℂ => (w - m) + h (w - m)) ((m:ℂ) + y * Complex.I) := by
        have h4 : ContinuousAt h (((m:ℂ) + y * Complex.I) - m) := by
          rw [add_sub_cancel_left]
          exact (hhd.differentiableAt (hTo.mem_nhds hy)).continuousAt
        exact (continuousAt_id.sub continuousAt_const).add
          (ContinuousAt.comp (g := h) (f := fun w : ℂ => w - m) h4
            (continuousAt_id.sub continuousAt_const))
      have h5 := h3.tendsto
      rw [add_sub_cancel_left] at h5
      refine (h5.mono_left nhdsWithin_le_nhds).congr' ?_
      have h6 : ∀ᶠ w : ℂ in 𝓝 ((m:ℂ) + y * Complex.I), m - (M + 1) < w.re := by
        refine (isOpen_Ioi.preimage continuous_re).mem_nhds ?_
        change m - (M + 1) < ((m:ℂ) + y * Complex.I).re
        simp
        linarith
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with w hw hwm
      exact (hlift' w hw hwm).symm
    have h7 : I.edgeAngle y =
        (limUnder (𝓝[strip m] ((m:ℂ) + y * Complex.I)) I.diskLift).im := rfl
    rw [h7, h2.limUnder_eq]
    simp
  -- the covering of the annulus
  have hRsub : {u : ℂ | Real.exp (-M) < ‖u‖ ∧ ‖u‖ < 1} ⊆ ringSet m := fun u hu =>
    ⟨(Real.exp_lt_exp.2 (by linarith)).trans hu.1, hu.2⟩
  have hform : ∀ u ∈ ringSet m, Real.exp (-M) ≤ ‖u‖ →
      ringMap I u = u * cexp (h (Complex.log u)) ∧ Complex.log u ∈ T ∧
        h (Complex.log u) = g (Complex.log u) ∧ (Complex.log u).re = Real.log ‖u‖ := by
    intro u hu huM
    have h0u := ring_ne_zero hu
    have h1 : logAt m u u = Complex.log u + m := by
      unfold logAt; rw [div_self h0u, Complex.log_one, zero_add]
    have h2 : Complex.log u + m ∈ strip m := h1 ▸ logAt_self_mem hu
    have h3 : (Complex.log u).re = Real.log ‖u‖ := Complex.log_re u
    have h4 : -M ≤ Real.log ‖u‖ :=
      (Real.le_log_iff_exp_le (norm_pos_iff.2 h0u)).2 huM
    have h5 : Real.log ‖u‖ < 0 := Real.log_neg (norm_pos_iff.2 h0u) hu.2
    have h6 : (Complex.log u).re ∈ Ioo (-(M + 1)) 0 := by
      rw [h3]; exact ⟨by linarith, h5⟩
    refine ⟨?_, ⟨h6.1, by linarith [h6.2]⟩, heqon h6, h3⟩
    have h7 := hlift' _ h2 (by rw [add_re, ofReal_re, h3]; linarith)
    rw [add_sub_cancel_right] at h7
    have h8 := hexp _ h2
    rw [h7, stripDisk_eq, ← hm, add_sub_cancel_right, Complex.exp_add, Complex.exp_log h0u] at h8
    exact h8.symm
  have hcover : {ζ : ℂ | Real.exp (-(M - 1)) < ‖ζ‖ ∧ ‖ζ‖ < 1} ⊆
      ringMap I '' {u : ℂ | Real.exp (-M) < ‖u‖ ∧ ‖u‖ < 1} := by
    set R : Set ℂ := {u : ℂ | Real.exp (-M) < ‖u‖ ∧ ‖u‖ < 1} with hR
    have hRo : IsOpen R := ring_isOpen M
    have hAc : IsPreconnected {ζ : ℂ | Real.exp (-(M - 1)) < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
      have e : {ζ : ℂ | Real.exp (-(M - 1)) < ‖ζ‖ ∧ ‖ζ‖ < 1} =
          cexp '' (Complex.reLm ⁻¹' Ioo (-(M - 1)) 0) := by
        refine Subset.antisymm (fun ζ hζ => ?_) ?_
        · have h0ζ : ζ ≠ 0 := by
            intro h'
            have := hζ.1
            rw [h', norm_zero] at this
            exact absurd this (not_lt.2 (Real.exp_pos _).le)
          refine ⟨Complex.log ζ, ?_, Complex.exp_log h0ζ⟩
          change (Complex.log ζ).re ∈ Ioo (-(M - 1)) 0
          rw [Complex.log_re]
          exact ⟨(Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0ζ)).2 hζ.1,
            Real.log_neg (norm_pos_iff.2 h0ζ) hζ.2⟩
        · rintro _ ⟨z, hz, rfl⟩
          have hz1 : -(M - 1) < z.re := hz.1
          have hz2 : z.re < 0 := hz.2
          change Real.exp (-(M - 1)) < ‖cexp z‖ ∧ ‖cexp z‖ < 1
          rw [norm_exp]
          exact ⟨Real.exp_lt_exp.2 hz1, Real.exp_lt_one_iff.2 hz2⟩
      rw [e]
      exact ((convex_Ioo _ _).linear_preimage _).isPreconnected.image _
        Complex.continuous_exp.continuousOn
    have hnormre : ∀ u ∈ ringSet m, Real.exp (-M) ≤ ‖u‖ →
        ‖ringMap I u‖ = ‖u‖ * Real.exp (h (Complex.log u)).re ∧
          |(h (Complex.log u)).re| ≤ ε := by
      intro u hu huM
      obtain ⟨h1, h2, _, _⟩ := hform u hu huM
      refine ⟨by rw [h1, norm_mul, norm_exp], (abs_re_le_norm _).trans (hhb _ h2)⟩
    refine hAc.subset_of_closure_inter_subset (ringMap_open hI hRsub hRo) ?_ ?_
    · set u0 : ℂ := (Real.exp (-(1/2)) : ℂ) with hu0
      have hn0 : ‖u0‖ = Real.exp (-(1/2)) := by
        rw [hu0, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hu0R : u0 ∈ R := by
        refine ⟨?_, ?_⟩
        · rw [hn0]; exact Real.exp_lt_exp.2 (by linarith)
        · rw [hn0]; exact Real.exp_lt_one_iff.2 (by norm_num)
      obtain ⟨h1, h2⟩ := hnormre u0 (hRsub hu0R) hu0R.1.le
      rw [abs_le] at h2
      refine ⟨ringMap I u0, ⟨?_, ?_⟩, mem_image_of_mem _ hu0R⟩
      · rw [h1, hn0, ← Real.exp_add]
        exact Real.exp_lt_exp.2 (by linarith [h2.1])
      · rw [h1, hn0, ← Real.exp_add]
        exact Real.exp_lt_one_iff.2 (by linarith [h2.2])
    · rintro ζ ⟨hcl, hζ⟩
      obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 hcl
      choose u hu hux using hx
      have huc : ∀ n, u n ∈ Metric.closedBall (0:ℂ) 1 := fun n => by
        rw [mem_closedBall_zero_iff]; exact (hu n).2.le
      obtain ⟨us, _, φ, hφ, hφt⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq huc
      have hxt' : Tendsto (fun n => ringMap I (u (φ n))) atTop (𝓝 ζ) := by
        refine (hxt.comp hφ.tendsto_atTop).congr fun n => ?_
        simp only [Function.comp_apply, hux]
      have hus1 : ‖us‖ ≤ 1 :=
        le_of_tendsto' hφt.norm fun n => (hu (φ n)).2.le
      have husM : Real.exp (-M) ≤ ‖us‖ :=
        ge_of_tendsto' hφt.norm fun n => (hu (φ n)).1.le
      rcases hus1.lt_or_eq with hlt | heq1
      · have husr : us ∈ ringSet m :=
          ⟨lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) husM, hlt⟩
        have h1 : ContinuousAt (ringMap I) us :=
          ((ringMap_props hI).1.differentiableAt ((ring_isOpen _).mem_nhds husr)).continuousAt
        have h2 : ringMap I us = ζ := tendsto_nhds_unique (h1.tendsto.comp hφt) hxt'
        rcases husM.lt_or_eq with hlt' | heq'
        · exact ⟨us, ⟨hlt', hlt⟩, h2⟩
        · exfalso
          obtain ⟨h3, h4⟩ := hnormre us husr husM
          rw [abs_le] at h4
          have h5 := hζ.1
          rw [← h2, h3, ← heq', ← Real.exp_add, Real.exp_lt_exp] at h5
          linarith [h4.2]
      · exfalso
        have hn1 : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 1) := heq1 ▸ hφt.norm
        have hpos : ∀ n, 0 < ‖u (φ n)‖ := fun n => (Real.exp_pos _).trans (hu (φ n)).1
        have hlog : Tendsto (fun n => Real.log ‖u (φ n)‖) atTop (𝓝 0) := by
          have := hn1.log one_ne_zero
          rwa [Real.log_one] at this
        have hre : Tendsto (fun n => (h (Complex.log (u (φ n)))).re) atTop (𝓝 0) := by
          refine Metric.tendsto_atTop.2 fun η hη => ?_
          obtain ⟨δ, hδ, hb⟩ := hunif (η / 2) (half_pos hη)
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlog δ hδ
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn
          rw [Real.dist_eq, sub_zero] at h1 ⊢
          obtain ⟨_, _, h3, h4⟩ := hform _ (hRsub (hu (φ n))) (hu (φ n)).1.le
          have h5 : (Complex.log (u (φ n))).re ∈ Ioo (-δ) 0 := by
            rw [h4]
            exact ⟨(abs_lt.1 h1).1, Real.log_neg (hpos n) (hu (φ n)).2⟩
          rw [h3]
          exact (hb _ h5).trans_lt (half_lt_self hη)
        have h6 : Tendsto (fun n => ‖u (φ n)‖ * Real.exp (h (Complex.log (u (φ n)))).re) atTop
            (𝓝 (1 * Real.exp 0)) := hn1.mul ((Real.continuous_exp.tendsto 0).comp hre)
        rw [one_mul, Real.exp_zero] at h6
        have h7 : ‖ζ‖ = 1 := tendsto_nhds_unique
          (hxt'.norm.congr fun n => (hnormre _ (hRsub (hu (φ n))) (hu (φ n)).1.le).1) h6
        exact absurd hζ.2 (by rw [h7]; exact lt_irrefl _)
  refine ⟨fun w hw hwm => ⟨hnorm w hw hwm, ?_⟩, fun y => ?_, fun ζ h1 h2 => ?_⟩
  · have hwW : w ∈ W := ⟨hwm, hw.2⟩
    have h1 := hkzero w hwW
    simp only [hkk] at h1
    have h3 : I.diskTurn w = (dv w).arg := by
      rcases div_eq_zero_iff.1 h1 with h4 | h4
      · exact sub_eq_zero.1 h4
      · exact absurd h4 h2π.ne'
    rw [h3]
    exact (harg w hwW).trans (by linarith)
  · rw [hedgeA y, add_sub_cancel_left]
    refine (abs_im_le_norm _).trans (hhb _ ?_)
    change ((y:ℂ) * Complex.I).re ∈ Ioo (-(M + 1)) (M + 1)
    rw [mul_I_re, ofReal_im, neg_zero]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨u, hu, hur⟩ := hcover ⟨h1, h2⟩
    have hum := hRsub hu
    have h0u := ring_ne_zero hum
    have h3 : logAt m u u = Complex.log u + m := by
      unfold logAt; rw [div_self h0u, Complex.log_one, zero_add]
    have h4 : -M < Real.log ‖u‖ := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0u)).2 hu.1
    refine ⟨Complex.log u + m, h3 ▸ logAt_self_mem hum, ?_, ?_⟩
    · rw [add_re, ofReal_re, Complex.log_re]
      linarith
    · rw [add_sub_cancel_right, Complex.exp_log h0u]
      exact hur

end Cut

/-! ### The chart of the outer lines, the transported test functions, and the two laws -/

section Main

open IGBlueprint.Lib.N79_2
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

theorem asTest_coe' {U : Window} {g : ℂ → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (h2 : HasCompactSupport g) (h3 : tsupport g ⊆ points U) : ((asTest U g : Test U) : ℂ → ℝ) = g := by
  have hex : ∃ φ : Test U, ∀ z, φ z = g z := ⟨⟨g, h1, h2, h3⟩, fun _ => rfl⟩
  funext z
  exact Classical.epsilon_spec hex z

theorem conf_deriv_ne {F : ℂ → ℂ} {U V : Window} (hF : IsConformalBijection F U V) {z : ℂ}
    (hz : z ∈ (U : Set ℂ)) : deriv (Function.invFunOn F U) (F z) * deriv F z = 1 := by
  have hG := SupercriticalConformalCovariance.Reversal.inverse_conformal hF
  have h1 : HasDerivAt F (deriv F z) z := (hF.1.differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt
  have hFz : F z ∈ (V : Set ℂ) := hF.2.mapsTo hz
  have h2 : HasDerivAt (Function.invFunOn F U) (deriv (Function.invFunOn F U) (F z)) (F z) :=
    (hG.1.differentiableAt (V.isOpen.mem_nhds hFz)).hasDerivAt
  have h3 := h2.comp z h1
  have h4 : (Function.invFunOn F U) ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [U.isOpen.mem_nhds hz] with x hx
    exact hF.2.injOn.leftInvOn_invFunOn hx
  exact h3.unique ((hasDerivAt_id z).congr_of_eventuallyEq h4)

theorem push_apply_image {F : ℂ → ℂ} {U V : Window} (hF : IsConformalBijection F U V) (φ : Test U)
    {z : ℂ} (hz : z ∈ (U : Set ℂ)) : confPushTest hF φ (F z) * ‖deriv F z‖ ^ 2 = φ z := by
  have hFz : F z ∈ (V : Set ℂ) := hF.2.mapsTo hz
  have e0 : confPushTest hF φ (F z) = (V : Set ℂ).indicator
      (fun y => ‖deriv (Function.invFunOn F U) y‖ ^ 2 * φ (Function.invFunOn F U y)) (F z) := rfl
  have h1 : Function.invFunOn F U (F z) = z := hF.2.injOn.leftInvOn_invFunOn hz
  rw [e0, indicator_of_mem hFz]
  simp only [h1]
  have h := congrArg norm (conf_deriv_ne hF hz)
  rw [norm_mul, norm_one] at h
  calc ‖deriv (Function.invFunOn F U) (F z)‖ ^ 2 * φ z * ‖deriv F z‖ ^ 2
      = (‖deriv (Function.invFunOn F U) (F z)‖ * ‖deriv F z‖) ^ 2 * φ z := by ring
    _ = φ z := by rw [h]; ring

/-- The pulled back field is the field on the transported test function. -/
theorem pullAdd_push {F : ℂ → ℂ} {U W : Window} (hF : IsConformalBijection F U W) (h : Fld W)
    (φ : Test U) : pullAdd U F (fun _ => 0) h φ = h (confPushTest hF φ) := by
  have hsupp : ∀ φ : Test U, tsupport (confPushTest hF φ) ⊆ F '' points U := fun φ =>
    (confPushTest hF φ).tsupport_subset.trans hF.2.image_eq.symm.subset
  have hex : PullAdd F (fun _ => 0) h
      (SupercriticalConformalCovariance.ZBConformal.distPullback hF h) := by
    intro φ
    refine ⟨confPushTest hF φ, hsupp φ, fun z hz => push_apply_image hF φ hz, ?_⟩
    simp
  have hsp := Classical.epsilon_spec (p := PullAdd (U := W) (V := U) F (fun _ => 0) h) ⟨_, hex⟩
  obtain ⟨ψ, h1, h2, h3⟩ := hsp φ
  have e : ψ = confPushTest hF φ := by
    apply DFunLike.ext
    intro y
    by_cases hy : y ∈ (W : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hF.2.surjOn hy
      have hne : ‖deriv F z‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (right_ne_zero_of_mul_eq_one (conf_deriv_ne hF hz)))
      exact mul_right_cancel₀ hne ((h2 z hz).trans (push_apply_image hF φ hz).symm)
    · have a : y ∉ tsupport ψ := fun hm => hy (hF.2.image_eq.subset (h1 hm))
      have b : y ∉ tsupport (confPushTest hF φ) := fun hm => hy (hF.2.image_eq.subset (hsupp φ hm))
      rw [image_eq_zero_of_notMem_tsupport a, image_eq_zero_of_notMem_tsupport b]
  unfold pullAdd
  rw [h3, e]
  simp

theorem disc_image_open {F : ℂ → ℂ} {V : Set ℂ} (hF : IsConformalBijection F D V) {s : Set ℂ}
    (hs : s ⊆ D) (hso : IsOpen s) : IsOpen (F '' s) := by
  have hD : IsOpen D := Metric.isOpen_ball
  have hDc : IsPreconnected D := (convex_ball (0:ℂ) 1).isPreconnected
  rcases (hF.1.analyticOnNhd hD).is_constant_or_isOpen hDc with ⟨w, hw⟩ | h
  · exfalso
    have h1 : (0:ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1/2:ℂ) ∈ D := by
      change (1/2:ℂ) ∈ Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff]; norm_num
    have := hF.2.injOn h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    norm_num at this
  · exact h s hs hso

theorem turnPart_of_mem {y : ℝ} (hy : y ∈ Ico 0 (2 * π)) : turnPart y = y := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h : ⌊y / (2 * π)⌋ = 0 :=
    Int.floor_eq_zero_iff.2 ⟨div_nonneg hy.1 h2π.le, (div_lt_one h2π).2 hy.2⟩
  unfold turnPart
  rw [h]
  simp

/-- A disintegration of a probability law integrates bounded functions fibre by fibre. -/
theorem given_integral {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {K : X → Measure Ω} (hG : Given P F id K) :
    ∃ κ : X → Measure Ω, Measurable κ ∧ (∀ I, IsProbabilityMeasure (κ I)) ∧
      κ =ᵐ[P.map F] K ∧ ∀ f : Ω → ℂ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
        ∫ y, f y ∂P = ∫ x, ∫ y, f y ∂κ (F x) ∂P := by
  obtain ⟨hF, _, hK, hKp, hfib⟩ := hG
  classical
  set κ : X → Measure Ω := fun I => if (hK.mk K I) univ = 1 then hK.mk K I else P with hκ
  have hκm : Measurable κ :=
    Measurable.ite ((Measure.measurable_coe MeasurableSet.univ).comp hK.measurable_mk
      (measurableSet_singleton 1)) hK.measurable_mk measurable_const
  have hκp : ∀ I, IsProbabilityMeasure (κ I) := by
    intro I
    by_cases h : (hK.mk K I) univ = 1
    · have e : κ I = hK.mk K I := if_pos h
      rw [e]; exact ⟨h⟩
    · have e : κ I = P := if_neg h
      rw [e]; infer_instance
  have hae : κ =ᵐ[P.map F] K := by
    filter_upwards [hK.ae_eq_mk, hKp] with I h1 h2
    have h3 : (hK.mk K I) univ = 1 := by rw [← h1]; exact h2.measure_univ
    have e : κ I = hK.mk K I := if_pos h3
    rw [e, h1]
  have hbind : (P.map F).bind κ = P := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.bind_apply hB hκm.aemeasurable,
      lintegral_congr_ae (g := fun I => K I B) (hae.mono fun I hI => by rw [hI]),
      lintegral_map' (f := fun I => K I B) ((Measure.measurable_coe hB).comp_aemeasurable hK) hF]
    have h := hfib univ B MeasurableSet.univ hB
    simpa using h.symm
  refine ⟨κ, hκm, hκp, hae, fun f hf hfb => ?_⟩
  let η : ProbabilityTheory.Kernel X Ω := ⟨κ, hκm⟩
  have : ProbabilityTheory.IsMarkovKernel η := ⟨hκp⟩
  have hc : (η.comp (ProbabilityTheory.Kernel.const Unit (P.map F))) () = P := by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply]
    exact hbind
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hfi : Integrable f ((η.comp (ProbabilityTheory.Kernel.const Unit (P.map F))) ()) := by
    rw [hc]
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)
  have h := ProbabilityTheory.Kernel.integral_comp hfi
  rw [hc, ProbabilityTheory.Kernel.const_apply] at h
  rw [h, integral_map hF]
  · rfl
  · exact (hf.stronglyMeasurable.integral_kernel (κ := η)).aestronglyMeasurable

end Main

/-! ### The piece: the cuts closing on the origin -/

section Final

open IGBlueprint.Lib.N79_2
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

theorem diskLimit_main (p : PairParameters) : DiskLimit p := by
  intro M hM _ s _ hst c P hP hcond hae hslope
  -- the chart of the outer lines
  set F := localCoord M.diskChart with hFdef
  have hpole : IGBlueprint.pole ∉ M.region := pole_not_mem_region hM.1 _
  obtain ⟨hFD, hFval⟩ := chart_conf hM.2.2.2.1 hpole
  have h0D : (0:ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hF0 : F 0 = 0 := by
    have h := hFval 0 h0D
    rw [hM.2.2.1] at h
    exact OnePoint.coe_injective h
  set U : Window := win (D \ {0}) with hUdef
  have hU : (U : Set ℂ) = D \ {0} := (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq
  have hreg : IsOpen (pt ⁻¹' M.region) := by
    rw [← hFD.2.image_eq]
    exact disc_image_open hFD Subset.rfl Metric.isOpen_ball
  set W : Window := win (pt ⁻¹' (M.region \ {pt 0})) with hWdef
  have hpre : pt ⁻¹' (M.region \ {pt 0}) = pt ⁻¹' M.region \ {0} := by
    rw [preimage_diff]
    congr 1
    ext z
    exact ⟨fun h => OnePoint.coe_injective h, fun h => by rw [mem_singleton_iff.1 h]; rfl⟩
  have hW : (W : Set ℂ) = pt ⁻¹' M.region \ {0} := by
    change interior (pt ⁻¹' (M.region \ {pt 0})) = _
    rw [hpre]
    exact (hreg.sdiff isClosed_singleton).interior_eq
  have hFc : IsConformalBijection F U W := by
    rw [hU, hW]
    refine ⟨hFD.1.mono diff_subset, fun z hz => ?_, hFD.2.injOn.mono diff_subset, fun y hy => ?_⟩
    · exact ⟨hFD.2.mapsTo hz.1, fun h => hz.2 (hFD.2.injOn hz.1 h0D (h.trans hF0.symm))⟩
    · obtain ⟨z, hz, rfl⟩ := hFD.2.surjOn hy.1
      refine ⟨z, ⟨hz, fun h => hy.2 ?_⟩, rfl⟩
      rw [mem_singleton_iff] at h ⊢
      rw [h]
      exact hF0
  have hmf : Measurable (fun h : Fld W => M.diskFieldAtZero p h) := by
    refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    have e : (fun h : Fld W => M.diskFieldAtZero p h φ) = fun h => h (confPushTest hFc φ) :=
      funext fun h => pullAdd_push hFc h φ
    rw [e]
    exact IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id _
  -- the harmonic mean of the disk
  have hdm : Harmonic D (M.diskMean p) ∧ (∃ L, ∀ z ∈ D, |M.diskMean p z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto (M.diskMean p) (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y + AnnularCut.γ p * y)) := by
    obtain ⟨h0, hh, hb, hlim⟩ := exists_disk_poisson (diskData p.r M.jumps)
      (measurable_diskData _ _) (diskData_periodic _ _) (abs_diskData_le p.r M.jumps)
    unfold OuterObservation.diskMean
    refine Classical.epsilon_spec
      (p := fun h : ℂ → ℝ => Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
        ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto h (𝓝[D] (cis y))
          (𝓝 (M.boundary.value y + AnnularCut.γ p * y)))
      ⟨h0, hh, ⟨_, hb⟩, fun y hy hyc => ?_⟩
    have htp : turnPart y = y := turnPart_of_mem ⟨hy.1.le, hy.2⟩
    have h1 := hlim y (continuousAt_diskData p.r M.jumps (by rw [htp]; exact ne_of_gt hy.1)
      (fun m hm h => hyc (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, h.trans htp⟩))))
    have e2 : diskData p.r M.jumps y = M.boundary.value y + AnnularCut.γ p * y := by
      unfold diskData
      rw [htp]
      rfl
    rw [e2] at h1
    exact h1
  have hdlim : ∀ y, turnPart y ≠ 0 → (∀ m ∈ M.jumps, m.1 ≠ turnPart y) →
      Tendsto (M.diskMean p) (𝓝[Metric.ball 0 1] Complex.exp (y * Complex.I))
        (𝓝 (diskData p.r M.jumps y)) := by
    intro y hy0 hj
    have ht : turnPart y ∈ Ioo 0 fullTurn :=
      ⟨lt_of_le_of_ne (turnPart_mem y).1 hy0.symm, (turnPart_mem y).2⟩
    have h1 := hdm.2.2 _ ht (fun h => by
      obtain ⟨m, hm, hmt⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact hj m hm hmt)
    have e1 : cis (turnPart y) = Complex.exp (y * Complex.I) := by
      unfold cis
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-⌊y / (2 * π)⌋, ?_⟩
      unfold turnPart
      push_cast
      ring
    have e2 : diskData p.r M.jumps y
        = M.boundary.value (turnPart y) + AnnularCut.γ p * turnPart y := rfl
    rw [e1] at h1
    rw [e2]
    exact h1
  set m0 : ℂ → ℝ := fun z => M.diskMean p z + c * Real.log (‖z‖⁻¹) with hm0def
  have hpd : (dWin : Set ℂ) = D := Metric.isOpen_ball.interior_eq
  have hm0 : LocallyIntegrableOn m0 (points dWin) := by
    change LocallyIntegrableOn m0 (dWin : Set ℂ)
    rw [hpd]
    have h1 : LocallyIntegrableOn (M.diskMean p) D :=
      ContinuousOn.locallyIntegrableOn (fun z hz => (hdm.1 z hz).1.continuousAt.continuousWithinAt)
        Metric.isOpen_ball.measurableSet
    have h2 : LocallyIntegrableOn (fun z : ℂ => Real.log ‖z‖) D :=
      QuantumZipper.K3.locallyIntegrable_log_norm.locallyIntegrableOn _
    have e : m0 = fun z => M.diskMean p z + (-c) * Real.log ‖z‖ := by
      funext z
      simp [hm0def, Real.log_inv]
    rw [e]
    exact h1.add (h2.smul (-c))
  have haD : LQGMetric.ZBAdmissible dWin :=
    LQGMetric.zbAdmissible_of_isBounded (by rw [hpd]; exact Metric.isBounded_ball)
  have haU : LQGMetric.ZBAdmissible U :=
    LQGMetric.zbAdmissible_of_isBounded (by rw [hU]; exact Metric.isBounded_ball.subset diff_subset)
  have hUd : U ≤ dWin := interior_mono diff_subset
  -- the deterministic behaviour of one history of cuts
  have deep : ∀ I : ℕ → AnnularCut,
      (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) →
      (⋃ n, (I n).region) = M.region \ {pt 0} →
      (∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
      Tendsto (fun n => (I n).slope p) atTop (𝓝 c) → ∀ φ : Test U,
      (∀ n, LQGMetric.ZBAdmissible (I n).window ∧
        LocallyIntegrableOn ((I n).physicalMean p) (points (I n).window) ∧ (I n).window ≤ W) ∧
      (∀ᶠ n in atTop, tsupport (confPushTest hFc φ) ⊆ points (I n).window) ∧
      Tendsto (fun n => ∫ z, (I n).physicalMean p z * confPushTest hFc φ z) atTop
        (𝓝 (∫ z, m0 z * φ z)) ∧
      Tendsto (fun n => QuantumZipper.zeroGFFTestCov (I n).window (confPushTest hFc φ)
        (confPushTest hFc φ)) atTop
        (𝓝 (QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ)) := by
    intro I hI hunion hpref hsl φ
    have hcut : ∀ n, CutOk (I n) := fun n => cutOk _ (hI n).1
    have hfit : ∀ n, (I n).fits := fun n => cut_fits _ (hI n).1
    have hout : ∀ n, (I n).outer = M := fun n => (hI n).2.2.1
    have hmod : ∀ n, (I n).modulus = s n := fun n => (hI n).2.2.2
    have hsub : ∀ n, (I n).region ⊆ M.region := fun n => by
      have h := (hcut n).sub
      rwa [hout n] at h
    have h0r : ∀ n, pt 0 ∉ (I n).region := fun n h => h.2 (hcut n).zeroFill
    have hwin : ∀ n, ((I n).window : Set ℂ) = pt ⁻¹' (I n).region := by
      intro n
      change interior _ = _
      refine IsOpen.interior_eq ?_
      have e : (I n).region = M.region \ (I n).fill := by
        unfold AnnularCut.region
        rw [hout n]
      rw [e, preimage_diff]
      exact hreg.sdiff ((hcut n).fillComp.isClosed.preimage OnePoint.continuous_coe)
    have hO : ∀ n ζ, ζ ∈ cutImage (I n) ↔ ζ ∈ D ∧ pt (F ζ) ∈ (I n).region := by
      intro n ζ
      unfold cutImage
      rw [hout n]
      constructor
      · rintro ⟨hz, h⟩
        exact ⟨hz, by rw [hFval ζ hz]; exact h⟩
      · rintro ⟨hz, h⟩
        exact ⟨hz, by rw [← hFval ζ hz]; exact h⟩
    have hOU : ∀ n, cutImage (I n) ⊆ D \ {0} := by
      intro n ζ hζ
      obtain ⟨hz, h⟩ := (hO n ζ).1 hζ
      refine ⟨hz, fun h0 => h0r n ?_⟩
      rw [mem_singleton_iff.1 h0, hF0] at h
      exact h
    have hOo : ∀ n, IsOpen (cutImage (I n)) := fun n =>
      (continuousOn_meanDisk p (hcut n) (hfit n)).1
    have hOim : ∀ n, F '' cutImage (I n) = pt ⁻¹' (I n).region := by
      intro n
      refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ ⟨ζ, hζ, rfl⟩
        exact ((hO n ζ).1 hζ).2
      · have hz' : z ∈ F '' D := by rw [hFD.2.image_eq]; exact hsub n hz
        obtain ⟨ζ, hζ, rfl⟩ := hz'
        exact ⟨ζ, (hO n ζ).2 ⟨hζ, hz⟩, rfl⟩
    have hmono : ∀ i n, i < n → (I i).region ⊆ (I n).region := by
      intro i n hin
      obtain ⟨⟨t, ht, e⟩, _⟩ := hpref i n hin
      have htr : (I n).stub.trace ⊆ (I i).stub.trace := by
        rw [← e, IGBlueprint.Lib.N15_1.trace_part (I i).stub le_rfl ht.1 ht.2]
        exact image_mono (Icc_subset_Icc le_rfl ht.2)
      have hfill : (I n).fill ⊆ (I i).fill :=
        compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 htr))
      unfold AnnularCut.region
      rw [hout i, hout n]
      exact diff_subset_diff_right hfill
    have hOm : Monotone fun n => cutImage (I n) := by
      intro i n hin
      rcases hin.lt_or_eq with h | rfl
      · intro ζ hζ
        obtain ⟨hz, h'⟩ := (hO i ζ).1 hζ
        exact (hO n ζ).2 ⟨hz, hmono i n h h'⟩
      · exact Subset.rfl
    have hcover : D \ {0} ⊆ ⋃ n, cutImage (I n) := by
      intro ζ hζ
      have h1 : pt (F ζ) ∈ M.region \ {pt 0} := by
        refine ⟨hFD.2.mapsTo hζ.1, fun h => hζ.2 ?_⟩
        have h2 : F ζ = 0 := OnePoint.coe_injective h
        exact hFD.2.injOn hζ.1 h0D (h2.trans hF0.symm)
      rw [← hunion] at h1
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨n, (hO n ζ).2 ⟨hζ.1, hn⟩⟩
    have hex : ∀ C, IsCompact C → C ⊆ D \ {0} → ∀ᶠ n in atTop, C ⊆ cutImage (I n) := by
      intro C hC hCD
      obtain ⟨n0, hn0⟩ := hC.elim_directed_cover (fun n => cutImage (I n)) hOo (hCD.trans hcover)
        hOm.directed_le
      exact eventually_atTop.2 ⟨n0, fun n hn => hn0.trans (hOm hn)⟩
    have hOc : ∀ n, IsConformalBijection F (⟨cutImage (I n), hOo n⟩ : Window) (I n).window := by
      intro n
      rw [hwin n]
      change IsConformalBijection F (cutImage (I n)) (pt ⁻¹' (I n).region)
      have hsD : cutImage (I n) ⊆ D := (hOU n).trans diff_subset
      refine ⟨hFD.1.mono hsD, ?_⟩
      rw [← hOim n]
      exact (hFD.2.injOn.mono hsD).bijOn_image
    have hmc : ∀ n, ContinuousOn (fun ζ => (I n).physicalMean p (F ζ)) (cutImage (I n)) := by
      intro n
      have h := (continuousOn_meanDisk p (hcut n) (hfit n)).2
      rw [hout n] at h
      exact h
    have hadm : ∀ n, LQGMetric.ZBAdmissible (I n).window := by
      intro n
      have hinv := SupercriticalConformalCovariance.Reversal.inverse_conformal (hOc n)
      refine SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf hinv
        (LQGMetric.zbAdmissible_of_isBounded ?_)
      exact Metric.isBounded_ball.subset ((hOU n).trans diff_subset)
    have hli : ∀ n, LocallyIntegrableOn ((I n).physicalMean p) (points (I n).window) := by
      intro n
      have hinv := SupercriticalConformalCovariance.Reversal.inverse_conformal (hOc n)
      have h1 := (hmc n).comp hinv.1.continuousOn hinv.2.mapsTo
      have h2 : ContinuousOn ((I n).physicalMean p) ((I n).window : Set ℂ) := by
        refine h1.congr fun z hz => ?_
        have h3 := Function.invFunOn_eq ((hOc n).2.surjOn hz)
        change _ = (I n).physicalMean p (F (Function.invFunOn F (cutImage (I n)) z))
        exact congrArg _ h3.symm
      exact h2.locallyIntegrableOn (I n).window.isOpen.measurableSet
    have hle : ∀ n, (I n).window ≤ W := fun n =>
      interior_mono (preimage_mono fun z hz => ⟨hsub n hz, fun h => h0r n (h ▸ hz)⟩)
    have hsupp : ∀ᶠ n in atTop, tsupport (confPushTest hFc φ) ⊆ points (I n).window := by
      have hC := (confPushTest hFc φ).hasCompactSupport
      have hcov : tsupport (confPushTest hFc φ) ⊆ ⋃ n, ((I n).window : Set ℂ) := by
        intro z hz
        have h1 := (confPushTest hFc φ).tsupport_subset hz
        rw [hW] at h1
        have h2 : pt z ∈ M.region \ {pt 0} :=
          ⟨h1.1, fun h => h1.2 (OnePoint.coe_injective h)⟩
        rw [← hunion] at h2
        obtain ⟨n, hn⟩ := mem_iUnion.1 h2
        exact mem_iUnion.2 ⟨n, by rw [hwin n]; exact hn⟩
      have hwm : Monotone fun n => ((I n).window : Set ℂ) := by
        intro i n hin
        change ((I i).window : Set ℂ) ⊆ ((I n).window : Set ℂ)
        rw [hwin i, hwin n, ← hOim i, ← hOim n]
        exact image_mono (hOm hin)
      obtain ⟨n0, hn0⟩ := hC.elim_directed_cover (fun n => ((I n).window : Set ℂ))
        (fun n => (I n).window.isOpen) hcov hwm.directed_le
      exact eventually_atTop.2 ⟨n0, fun n hn => hn0.trans (hwm hn)⟩
    -- the Green forms
    have hgreen : Tendsto (fun n => QuantumZipper.zeroGFFTestCov (I n).window (confPushTest hFc φ)
        (confPushTest hFc φ)) atTop (𝓝 (QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ)) := by
      have h1 := tendsto_zeroGFFTestCov (V := fun n => cutImage (I n)) (W := U) hOm
        (fun n => by rw [hU]; exact hOU n) (fun C hC hCU => hex C hC (by rwa [hU] at hCU)) haU φ φ
      rw [hU] at h1
      refine h1.congr fun n => ?_
      have hOU' : ((⟨cutImage (I n), hOo n⟩ : Window) : Set ℂ) ⊆ (U : Set ℂ) := by
        rw [hU]; exact hOU n
      exact (IGBlueprint.Lib.N21_1Pair.covariance_conformal_subdomain hFc hOU' (hOc n) φ φ).symm
    -- the means
    have hmt : Tendsto (fun n => (I n).modulus) atTop atTop := by
      simp only [hmod]; exact hst
    have hfar : ∀ M0 : ℝ, 2 ≤ M0 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ᶠ n in atTop,
        (∀ w ∈ strip (I n).modulus, (I n).modulus - M0 < w.re →
          ‖(I n).diskLift w - (w - (I n).modulus)‖ ≤ ε ∧ |(I n).diskTurn w| ≤ 2 * ε) ∧
        (∀ y : ℝ, |(I n).edgeAngle y - y| ≤ ε) ∧
        ∀ ζ : ℂ, Real.exp (-(M0 - 1)) < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip (I n).modulus,
          (I n).modulus - M0 < w.re ∧ ringMap (I n) (Complex.exp (w - (I n).modulus)) = ζ := by
      intro M0 hM0 ε hε hε4
      obtain ⟨L0, h⟩ := cut_far M0 ε hM0 hε hε4
      filter_upwards [hmt.eventually_ge_atTop L0] with n hn
      exact h (I n) (hcut n) (hfit n) hn
    obtain ⟨B, hB⟩ := cylinder_limit p.r (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) M.jumps
    have hsn : ∀ n, 0 < s n := fun n => hmod n ▸ (hcut n).pos
    have hslope_eq : ∀ n, (I n).slope p = (turnMean (fun y => leftData p.r (I n).driver (I n).force
        (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y) -
          turnMean (turnData p.r M.jumps (I n).edgeAngle)) / s n := by
      intro n
      have eL : (fun y => AnnularCut.leftHeight p (I n) y + AnnularCut.γ p * y)
          = fun y => leftData p.r (I n).driver (I n).force (-π * chi p.q / 2) (-lam p.q)
            (lam p.q - p.r) y + p.r / (2 * π) * y := rfl
      have eR : (fun y => AnnularCut.rightHeight p (I n) y + AnnularCut.γ p * y)
          = turnData p.r M.jumps (I n).edgeAngle := by
        funext y
        unfold AnnularCut.rightHeight AnnularCut.rightBank
        rw [hout n]
        rfl
      unfold AnnularCut.slope
      rw [eL, eR, hmod n]
      rfl
    have hcyl := hB s (fun n => (I n).driver) (fun n => (I n).force) (fun n => (I n).edgeAngle)
      (fun n => (I n).regularMean p) c (M.diskMean p) hsn hst
      (fun n => (cut_lift (hcut n) (hfit n)).2.1.continuousOn)
      (fun n => (cut_lift (hcut n) (hfit n)).2.2.1.injective.injOn)
      (fun y _ => by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [hfar 2 le_rfl (min (ε / 2) (1 / 4)) (lt_min (half_pos hε) (by norm_num))
          (min_le_right _ _)] with n hn
        rw [Real.dist_eq]
        exact (hn.2.1 y).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
      (fun n => by
        have h := cut_cyl p (hcut n) (hfit n)
        rw [hout n, hmod n] at h
        exact h)
      hdm.1 hdm.2.1 hdlim (hsl.congr hslope_eq)
    have hslc : Tendsto (fun n => (turnMean (fun y => leftData p.r (I n).driver (I n).force
        (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y) -
          turnMean (turnData p.r M.jumps (I n).edgeAngle)) / s n) atTop (𝓝 c) :=
      hsl.congr hslope_eq
    have hphys : ∀ n, ∀ w ∈ strip (I n).modulus, ∀ ζ : ℂ,
        ringMap (I n) (Complex.exp (w - (I n).modulus)) = ζ →
        (I n).physicalMean p (F ζ) = (I n).regularMean p w
          + AnnularCut.γ p * (((I n).diskLift w).im - w.im) + chi p.q * (I n).diskTurn w := by
      intro n w hw ζ hζ
      have h := physicalMean_eq p (hcut n) (hfit n) hw
      rw [hout n, hζ] at h
      exact h
    have him : ∀ n (w : ℂ), |((I n).diskLift w).im - w.im|
        ≤ ‖(I n).diskLift w - (w - (I n).modulus)‖ := by
      intro n w
      have h := Complex.abs_im_le_norm ((I n).diskLift w - (w - (I n).modulus))
      simpa using h
    have hdeep : ∀ r0 : ℝ, 0 < r0 → ∃ M0 : ℝ, 2 ≤ M0 ∧ Real.exp (-(M0 - 1)) < r0 := by
      intro r0 hr0
      refine ⟨max 2 (2 - Real.log r0), le_max_left _ _, ?_⟩
      have h1 : -(max 2 (2 - Real.log r0) - 1) < Real.log r0 := by
        linarith [le_max_right (2:ℝ) (2 - Real.log r0)]
      exact (Real.exp_lt_exp.2 h1).trans_eq (Real.exp_log hr0)
    have hpt : ∀ ζ ∈ D \ {0},
        Tendsto (fun n => (I n).physicalMean p (F ζ)) atTop (𝓝 (m0 ζ)) := by
      intro ζ hζ
      have hζ0 : ζ ≠ 0 := hζ.2
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ.1
      obtain ⟨M0, hM0, hMr⟩ := hdeep ‖ζ‖ (norm_pos_iff.2 hζ0)
      classical
      set w : ℕ → ℂ := fun n =>
        if h : ∃ w ∈ strip (I n).modulus, (I n).modulus - M0 < w.re ∧
          ringMap (I n) (Complex.exp (w - (I n).modulus)) = ζ then h.choose else 0 with hwdef
      have hw : ∀ᶠ n in atTop, w n ∈ strip (I n).modulus ∧ (I n).modulus - M0 < (w n).re ∧
          ringMap (I n) (Complex.exp (w n - (I n).modulus)) = ζ := by
        filter_upwards [hfar M0 hM0 (1 / 4) (by norm_num) le_rfl] with n hn
        have h := hn.2.2 ζ hMr hζ1
        have e : w n = h.choose := dif_pos h
        rw [e]
        exact h.choose_spec
      have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          ‖(I n).diskLift (w n) - (w n - (I n).modulus)‖ ≤ ε ∧ |(I n).diskTurn (w n)| ≤ 2 * ε := by
        intro ε hε
        filter_upwards [hw, hfar M0 hM0 (min ε (1 / 4)) (lt_min hε (by norm_num))
          (min_le_right _ _)] with n hn hf
        have h := hf.1 (w n) hn.1 hn.2.1
        exact ⟨h.1.trans (min_le_left _ _),
          h.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)⟩
      have hδ : Tendsto (fun n => (I n).diskLift (w n) - (w n - (I n).modulus)) atTop (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [hsmall (ε / 2) (half_pos hε)] with n hn
        rw [dist_zero_right]
        exact hn.1.trans_lt (half_lt_self hε)
      have hturn : Tendsto (fun n => (I n).diskTurn (w n)) atTop (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [hsmall (ε / 3) (by linarith)] with n hn
        rw [Real.dist_eq, sub_zero]
        exact hn.2.trans_lt (by linarith)
      have himt : Tendsto (fun n => ((I n).diskLift (w n)).im - (w n).im) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => him n (w n)) (by simpa using hδ.norm)
      have hexp : Tendsto (fun n => Complex.exp (w n - s n)) atTop (𝓝 ζ) := by
        have h1 : Tendsto (fun n => ζ * Complex.exp (-((I n).diskLift (w n) - (w n - (I n).modulus))))
            atTop (𝓝 (ζ * Complex.exp (-0))) := (hδ.neg.cexp).const_mul ζ
        rw [neg_zero, Complex.exp_zero, mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hw] with n hn
        have h2 := (cut_lift (hcut n) (hfit n)).1.2.1 (w n) hn.1
        rw [stripDisk_eq, hn.2.2] at h2
        rw [← h2, ← Complex.exp_add, ← hmod n]
        congr 1
        ring
      have hre : ∀ᶠ n in atTop, (w n).re ∈ Ioo 0 (s n) := by
        filter_upwards [hw] with n hn
        rw [← hmod n]
        exact hn.1
      have hu := hcyl.2 ζ hζ.1 hζ0 w hre hexp
      have h1 := (hu.add (himt.const_mul (AnnularCut.γ p))).add (hturn.const_mul (chi p.q))
      rw [mul_zero, mul_zero, add_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hw] with n hn
      exact (hphys n (w n) hn.1 ζ hn.2.2).symm
    have hbd : ∀ C : Set ℂ, IsCompact C → C ⊆ D \ {0} → ∃ B1 : ℝ,
        ∀ᶠ n in atTop, ∀ ζ ∈ C, |(I n).physicalMean p (F ζ)| ≤ B1 := by
      intro C hC hCD
      rcases C.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, Eventually.of_forall fun _ ζ hζ => absurd hζ (notMem_empty _)⟩
      obtain ⟨z0, hz0, hmin⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
      obtain ⟨M0, hM0, hMr⟩ := hdeep ‖z0‖ (norm_pos_iff.2 (hCD hz0).2)
      refine ⟨|B| + (|c| + 1) * M0 + |AnnularCut.γ p| * (1 / 4) + |chi p.q| * (1 / 2), ?_⟩
      have hsb : ∀ᶠ n in atTop, |(turnMean (fun y => leftData p.r (I n).driver (I n).force
          (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y) -
            turnMean (turnData p.r M.jumps (I n).edgeAngle)) / s n| ≤ |c| + 1 :=
        (hslc.abs.eventually_le_const (lt_add_one _))
      filter_upwards [hsb, hfar M0 hM0 (1 / 4) (by norm_num) le_rfl] with n hn hf ζ hζ
      obtain ⟨w, hw, hwr, hwζ⟩ := hf.2.2 ζ (hMr.trans_le (hmin hζ))
        (mem_ball_zero_iff.1 (hCD hζ).1)
      have hw' : w.re ∈ Ioo 0 (s n) := by rw [← hmod n]; exact hw
      have h1 := hcyl.1 n w hw'
      have h2 := hf.1 w hw hwr
      have h3 : |(I n).regularMean p w| ≤ |B| + (|c| + 1) * M0 := by
        refine h1.trans (add_le_add (le_abs_self _) ?_)
        refine mul_le_mul hn ?_ (sub_nonneg.2 hw'.2.le) (by positivity)
        rw [← hmod n]; linarith
      have h4 : |AnnularCut.γ p * (((I n).diskLift w).im - w.im)| ≤ |AnnularCut.γ p| * (1 / 4) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((him n w).trans h2.1) (abs_nonneg _)
      have h5 : |chi p.q * (I n).diskTurn w| ≤ |chi p.q| * (1 / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h2.2.trans (by norm_num)) (abs_nonneg _)
      rw [hphys n w hw ζ hwζ]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) h5)
    have hmean : Tendsto (fun n => ∫ z, (I n).physicalMean p z * confPushTest hFc φ z) atTop
        (𝓝 (∫ z, m0 z * φ z)) := by
      have e : ∀ n, ∫ z, (I n).physicalMean p z * confPushTest hFc φ z
          = ∫ ζ, (I n).physicalMean p (F ζ) * φ ζ := fun n =>
        SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hFc φ
          ((I n).physicalMean p)
      simp only [e]
      have hφU : tsupport φ ⊆ D \ {0} := φ.tsupport_subset.trans hU.subset
      obtain ⟨B1, hB1⟩ := hbd _ φ.hasCompactSupport hφU
      have hsup := hex _ φ.hasCompactSupport hφU
      refine tendsto_integral_filter_of_dominated_convergence (fun ζ => B1 * |φ ζ|) ?_ ?_ ?_ ?_
      · filter_upwards [hsup] with n hn
        refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun x => ?_)
        by_cases hx : x ∈ tsupport φ
        · exact ((hmc n).continuousAt ((hOo n).mem_nhds (hn hx))).mul φ.continuous.continuousAt
        · refine (continuousAt_const (y := (0:ℝ))).congr ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
          rw [hy, Pi.zero_apply, mul_zero]
      · filter_upwards [hB1] with n hn
        refine Eventually.of_forall fun ζ => ?_
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hx : ζ ∈ tsupport φ
        · exact mul_le_mul_of_nonneg_right (hn ζ hx) (abs_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hx]; simp
      · exact ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs).const_mul _
      · refine Eventually.of_forall fun ζ => ?_
        by_cases hx : ζ ∈ tsupport φ
        · exact (hpt ζ (hφU hx)).mul_const _
        · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
          exact tendsto_const_nhds
    exact ⟨fun n => ⟨hadm n, hli n, hle n⟩, hsupp, hmean, hgreen⟩
  -- the two laws
  have hν : IsProbabilityMeasure (M.regularDisk p c) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw haD hm0
  have hmap : Measurable (fun x : markedHistory M => M.diskFieldAtZero p x.2) :=
    hmf.comp measurable_snd
  refine ⟨hmap.aemeasurable, ?_⟩
  have hres := IGBlueprint.Lib.N2_3R.measurable_restrictField hUd
  have : IsProbabilityMeasure (P.map fun x => M.diskFieldAtZero p x.2) :=
    (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).2 hP
  have : IsProbabilityMeasure ((M.regularDisk p c).map (restrictField U)) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 hν
  refine IGBlueprint.Lib.N25_3.fld_measure_ext fun φ => ?_
  have hev : ∀ (V : Window) (ψ : Test V),
      Measurable (fun T : Fld V => Complex.exp (Complex.I * (T ψ : ℂ))) := fun V ψ =>
    ((Complex.measurable_ofReal.comp
      (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id ψ)).const_mul Complex.I).cexp
  have hcis : ∀ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) = cis u := fun u => by
    unfold cis; rw [mul_comm]
  have hcisc : Continuous cis := by
    unfold cis; fun_prop
  set L : ℂ := cis (∫ z, m0 z * φ z) *
    Complex.exp (-(QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ : ℂ) / 2) with hL
  have hR : ∫ T, Complex.exp (Complex.I * (T φ : ℂ)) ∂((M.regularDisk p c).map (restrictField U)) = L := by
    rw [integral_map hres.aemeasurable (hev U φ).aestronglyMeasurable]
    have hφD : tsupport φ ⊆ points dWin := by
      change tsupport φ ⊆ (dWin : Set ℂ)
      rw [hpd]
      exact φ.tsupport_subset.trans (hU.subset.trans diff_subset)
    set φd := asTest dWin φ with hφddef
    have hφd : (φd : ℂ → ℝ) = φ := asTest_coe' φ.contDiff φ.hasCompactSupport hφD
    have h0φ : (0:ℂ) ∉ tsupport φd := by
      rw [hφd]
      intro h
      exact (hU.subset (φ.tsupport_subset h)).2 rfl
    have e : ∀ h : Fld dWin, Complex.exp (Complex.I * (restrictField U h φ : ℂ)) = cis (h φd) := fun h => by
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply hUd, hcis]
    simp only [e]
    unfold OuterObservation.regularDisk
    rw [integral_cis_gffLaw haD hm0 φd]
    have hG : QuantumZipper.zeroGFFTestCov (dWin : Set ℂ) φd φd
        = QuantumZipper.zeroGFFTestCov (D \ {0}) φ φ := by
      have h := IGBlueprint.Lib.N21_2.greenCov_remove_point (V := D) Metric.isOpen_ball 0 φd φd
        h0φ h0φ
      rw [hpd]
      rw [hφd] at h ⊢
      exact h
    rw [hL, hG, hφd]
  rw [hR, integral_map hmap.aemeasurable (hev U φ).aestronglyMeasurable]
  set ψ := confPushTest hFc φ with hψ
  have e : ∀ x : markedHistory M, Complex.exp (Complex.I * (M.diskFieldAtZero p x.2 φ : ℂ))
      = cis (x.2 ψ) := fun x => by
    rw [hcis]
    exact congrArg cis (pullAdd_push hFc x.2 φ)
  simp only [e]
  have hfm : Measurable fun y : markedHistory M => cis (y.2 ψ) :=
    hcisc.measurable.comp
      ((IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id ψ).comp measurable_snd)
  have hf1 : ∀ y : markedHistory M, ‖cis (y.2 ψ)‖ ≤ 1 := fun y => by
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  choose K hG hR' using hcond
  choose κ hκm hκp hκae hκi using fun n => given_integral (hG n)
  set g : ℕ → markedHistory M → ℂ := fun n x => ∫ y, cis (y.2 ψ) ∂κ n (x.1 n) with hg
  have hconst : ∀ n, ∫ x, cis (x.2 ψ) ∂P = ∫ x, g n x ∂P := fun n => hκi n _ hfm hf1
  have hlim : Tendsto (fun n => ∫ x, g n x ∂P) atTop (𝓝 (∫ _ : markedHistory M, L ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
    · have : ProbabilityTheory.IsMarkovKernel
          (⟨κ n, hκm n⟩ : ProbabilityTheory.Kernel AnnularCut (markedHistory M)) := ⟨hκp n⟩
      have h : StronglyMeasurable fun I => ∫ y, cis (y.2 ψ) ∂κ n I :=
        hfm.stronglyMeasurable.integral_kernel
          (κ := (⟨κ n, hκm n⟩ : ProbabilityTheory.Kernel AnnularCut (markedHistory M)))
      exact h.aestronglyMeasurable.comp_aemeasurable (hG n).1
    · have := hκp n (x.1 n)
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall hf1)).trans ?_
      rw [probReal_univ, mul_one]
    · have hall : ∀ᵐ x ∂P, ∀ n, HasLawOn (κ n (x.1 n))
          (fun y => restrictField (x.1 n).window y.2) ((x.1 n).gaussian p) := by
        refine ae_all_iff.2 fun n => ae_of_ae_map (p := fun I : AnnularCut => HasLawOn (κ n I)
          (fun y => restrictField I.window y.2) (I.gaussian p)) (hG n).1 ?_
        filter_upwards [hR' n, hκae n] with I h1 h2
        rw [h2]
        exact h1
      filter_upwards [hall, hae, hslope] with x hx hs' hc
      obtain ⟨h1, h2, h3, h4⟩ := deep x.1 hs'.1 hs'.2.1 hs'.2.2 hc φ
      have hl : Tendsto (fun n => cis (∫ z, (x.1 n).physicalMean p z * ψ z) * Complex.exp
          (-(QuantumZipper.zeroGFFTestCov (x.1 n).window ψ ψ : ℂ) / 2)) atTop (𝓝 L) :=
        ((hcisc.tendsto _).comp h3).mul
          (((Complex.continuous_ofReal.tendsto _).comp h4).neg.div_const 2).cexp
      refine hl.congr' ?_
      filter_upwards [h2] with n hn
      obtain ⟨ha, hm, hle⟩ := h1 n
      set ψn := asTest (x.1 n).window ψ with hψndef
      have hψn : (ψn : ℂ → ℝ) = ψ := asTest_coe' ψ.contDiff ψ.hasCompactSupport hn
      have hev2 : ∀ y : markedHistory M,
          cis (y.2 ψ) = cis (restrictField (x.1 n).window y.2 ψn) := fun y => by
        rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
        refine congrArg (fun t : Test W => cis (y.2 t)) ?_
        apply DFunLike.ext
        intro z
        have h := asTest_coe' (U := W) (g := ψn) ψn.contDiff ψn.hasCompactSupport
          (ψn.tsupport_subset.trans hle)
        rw [h, hψn]
      have hlaw := hx n
      have hmr : Measurable fun y : markedHistory M => restrictField (x.1 n).window y.2 :=
        (IGBlueprint.Lib.N2_3R.measurable_restrictField hle).comp measurable_snd
      have hcm : Measurable fun T : Fld (x.1 n).window => cis (T ψn) :=
        hcisc.measurable.comp (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id ψn)
      change _ = ∫ y, cis (y.2 ψ) ∂κ n (x.1 n)
      simp only [hev2]
      rw [← integral_map hmr.aemeasurable hcm.aestronglyMeasurable, hlaw.2]
      unfold AnnularCut.gaussian
      rw [integral_cis_gffLaw ha hm ψn, hψn]
  have hsame : Tendsto (fun n => ∫ x, g n x ∂P) atTop (𝓝 (∫ x, cis (x.2 ψ) ∂P)) :=
    tendsto_const_nhds.congr hconst
  rw [tendsto_nhds_unique hsame hlim, integral_const, probReal_univ, one_smul]

end Final

/-! The piece (ig-general, 23 December 2026). Replace the sorry; not a word of the statement changes. -/

theorem diskLimit (p : PairParameters) (hp : p.good) : DiskLimit p := by
  exact diskLimit_main p

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.diskLimit
