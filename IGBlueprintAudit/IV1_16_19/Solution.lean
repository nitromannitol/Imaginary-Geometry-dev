import IGBlueprint.S71Summary
import IGBlueprint.S68Order
import IGBlueprint.S36Jordan
import IGBlueprint.S51Tour
import IGBlueprint.LowStops
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N11_1FinCapGau
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N35_2FinField
import IGBlueprint.Lib.N40_2RepTurnA

/-! Proof of the statements of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

/-! ## Statement definitions -/

namespace IGBlueprintAudit.IV1_16_19

/-- For `4 < K < 8`, what the definitions pick by `Classical.epsilon` along the order of the branches. For each
interior point: the two boundaries of the lifted branch exist and are unique, and on each side there is a first
access at which the branch stops, which `matchingAccess` is. The tree filling has its defining property and is
unique. (The two other chosen curves, `plainFill` and `highFill`, have this in the theorems themselves.) -/
def ChoicesExist (K : ℝ) (w : Word) : Prop :=
  (∀ u ∈ H, ∀ᵐ g ∂w.field K,
    (∃! Z, properShape K w u g Z) ∧
    ∀ s : Side,
      let X := stoppedBank K w u g s
      matchingAccess K w u g s ∈ stopCandidates K w u g s X ∧
        IsLeast (StopAccess.time '' stopCandidates K w u g s X) (matchingAccess K w u g s).time) ∧
  toursBoundary K w (treeFill K w) ∧
  ∀ G, toursBoundary K w G → G =ᵐ[w.field K] treeFill K w

/-- `Curve.rep`, which `Curve.run` and the maps of curves read, is picked by `Classical.epsilon`: every curve has
one and only one representative of constant clock speed. -/
def RepExists : Prop :=
  ∀ c : Curve, ∃! p : RawCurve, Curve.ofRaw p = c ∧ ∀ t : unitInterval, Curve.clock p t = (t : ℝ) * Curve.clock p 1

/-- The word's field is given by two choices (`Classical.epsilon`): its mean and the field itself. The field is a
free boundary field with that mean, which is the bounded harmonic extension of the boundary heights. The curves which
`targetBranch` reads (the graph, and the branches to interior and to boundary targets) have their defining couplings
with it. This holds for every `4 < K` and every branching word. -/
def TargetsCertified (K : ℝ) (w : Word) : Prop :=
  GFF (w.field K) id (w.mean K) ∧
  InteractingSLE.IsBoundedHarmonicExtension (w.heights K) w.marks (w.mean K) ∧
  FieldGraph K w (graphPath K w) ∧
  (∀ u ∈ H, interiorGraph K w u ∧
    ∀ (U : Region) (x y : Sph) (f : SphereMap), StripChart f U x y → ∀ᵐ h ∂w.field K,
      let r := radialTarget K w u h
      Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
        (K < 8 → r.fuses (w.circular K u))) ∧
  ∀ e, e ≠ 0 → boundaryGraph K w e

/-- The curves of `TargetsCertified` are read off laws which are themselves choices: the coupled law of a word, the
disk kernels, and the law of the radial process. Each of these has its defining property. -/
def KernelsCertified (K : ℝ) : Prop :=
  (∀ v : Word, v.ordered → IsCoupledLaw K v (coupled K v)) ∧
  (∀ C : ℝ, DiskKernels K 0 C (diskK K 0 C)) ∧
  ∀ a : CircleWord, a.ordered → RadialLaw K (0/Real.sqrt K) a (radial K (0/Real.sqrt K) a)

end IGBlueprintAudit.IV1_16_19

/-! ## Lemmas for the proofs -/

theorem IGBlueprintAudit.IV1_16_19.repExists : IGBlueprintAudit.IV1_16_19.RepExists := fun c => by
  obtain ⟨p, hp⟩ := IGBlueprint.Lib.N4_3Rep.hasRep c
  exact ⟨p, hp, fun q hq => IGBlueprint.Lib.CurveRepMeasurable.injOn_ofRaw hq.2 hp.2 (hq.1.trans hp.1.symm)⟩

theorem IGBlueprintAudit.IV1_16_19.choicesExist (K : ℝ) (w : Word) (hK : narrow K) (hw : w.stoppedProfile K) :
    IGBlueprintAudit.IV1_16_19.ChoicesExist K w := by
  have hb : w.branching K := ⟨hw.1, fun e r hr => by
    have h := (hw.2 e r hr).2
    unfold avoid at h
    linarith [hK.1]⟩
  have ht : w.twoEnded K := ⟨hw.1, fun e r hr => (hw.2 e r hr).2⟩
  refine ⟨fun u hu => ?_, (IGBlueprint.n51_3 K w hK ht).1, (IGBlueprint.n51_3 K w hK ht).2.1⟩
  have hi : IGBlueprint.Lib.N66_3Fin.Inp := ⟨IGBlueprint.n35_3, IGBlueprint.n47_2,
    IGBlueprint.Lib.N50_2Fin.used50_2_of IGBlueprint.n34_2 IGBlueprint.n34_3 IGBlueprint.n34_4 IGBlueprint.n35_3,
    IGBlueprint.n63_7⟩
  filter_upwards [hi.banks_ae hK hb hu, (IGBlueprint.n67_1 K w u hK hw hu).2.2] with g hZ hS
  refine ⟨⟨_, hZ.1, fun Z hZ' => IGBlueprint.Lib.N66_1Fin.uniqueStep K w u g _ _ hu hZ' hZ.1⟩, fun s => ?_⟩
  exact ⟨(hS.1 s).1, (hS.1 s).2.1⟩

theorem IGBlueprintAudit.IV1_16_19.targetsCertified (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K) :
    IGBlueprintAudit.IV1_16_19.TargetsCertified K w := by
  have h := IGBlueprint.n35_3 K w hK hw
  have h0 := h half (pt 0) pole id IGBlueprint.Lib.N17_2Close.stripChart_id
  exact ⟨IGBlueprint.Lib.N11_1FinCap.gff_field w K, IGBlueprint.Lib.N7_1F.mean_spec K w, h0.1,
    fun u hu => ⟨(h0.2.1 u hu).1, fun U x y f hf => ((h U x y f hf).2.1 u hu).2⟩, h0.2.2.1⟩

theorem IGBlueprintAudit.IV1_16_19.kernelsCertified (K : ℝ) (hK : 4 < K) :
    IGBlueprintAudit.IV1_16_19.KernelsCertified K := by
  have hq : (0 : ℝ) < K := by linarith
  exact ⟨fun v hv => Classical.epsilon_spec (IGBlueprint.Lib.N2_3.exists_isCoupledLaw hq hv),
    fun C => IGBlueprint.Lib.N35_2Fin.diskK_spec K 0 C hq,
    fun a ha => IGBlueprint.Lib.N40_2Rep.radial_spec hq ha⟩

/-! ## Theorems -/

theorem IGBlueprintAudit.iv_1_16_19_forms (K : ℝ) (hK : 4 < K) :
    (∀ (w : Word) (u : ℂ) (D : HitBook), w.branching K → u ∈ H →
      D.forProfile w u →
      (K < 8 → lowerProper K w u ∧ lowProgramRange D K w u) ∧
      (8 ≤ K → upperProper D K w u)) ∧
    (∀ p : Seed, p.sector K → conicalConclusion K p) ∧
    IGBlueprintAudit.IV1_16_19.RepExists ∧
    (∀ w : Word, K < 8 → w.stoppedProfile K → IGBlueprintAudit.IV1_16_19.ChoicesExist K w) ∧
    (∀ w : Word, w.branching K → IGBlueprintAudit.IV1_16_19.TargetsCertified K w) ∧
    IGBlueprintAudit.IV1_16_19.KernelsCertified K ∧
    ∀ (w : Word) (U : Window) (f : SphereMap) (a b : Sph),
      w.stoppedProfile K → Bornology.IsBounded (points U) →
      StripChart f (onSphere U) a b →
      physicalFilling K w (correctedFill K w) f U ∧ actualAreaReverse K w U f ∧
      (∀ᵐ g ∂w.field K,
        noRectangleCrossing ((correctedFill K w g).map f) ∧ noCrossingIntervals (correctedFill K w g) f) ∧
      (K < 8 → stoppedFilling K w (treeFill K w) ∧
        ∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
      (8 ≤ K → highProjections K w U f ∧ highConclusion K w U f ∧
        (w.filling K → highFill K w =ᵐ[w.field K] graphPath K w)) := by
  obtain ⟨h1, h2, h3⟩ := IGBlueprint.n71_1 K hK
  exact ⟨h1, h2, IGBlueprintAudit.IV1_16_19.repExists, fun w h8 hw => IGBlueprintAudit.IV1_16_19.choicesExist K w ⟨hK, h8⟩ hw,
    fun w hw => IGBlueprintAudit.IV1_16_19.targetsCertified K w hK hw,
    IGBlueprintAudit.IV1_16_19.kernelsCertified K hK, h3⟩

theorem IGBlueprintAudit.iv_1_16_19_reversal (K : ℝ) (w : Word) (hK : narrow K) (hw : w.stoppedProfile K) :
    IGBlueprintAudit.IV1_16_19.RepExists ∧
    IGBlueprintAudit.IV1_16_19.ChoicesExist K w ∧ IGBlueprintAudit.IV1_16_19.ChoicesExist K (w.complement K) ∧
    stoppedFilling K w (treeFill K w) ∧
    (∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K,
      ((treeFill K w g).rev.map exchange) =
        treeFill K (w.complement K) (exchangeSigned K g) := by
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by norm_num
  exact ⟨IGBlueprintAudit.IV1_16_19.repExists, IGBlueprintAudit.IV1_16_19.choicesExist K w hK hw,
    IGBlueprintAudit.IV1_16_19.choicesExist K _ hK (IGBlueprint.n67_1 K w Complex.I hK hw hI).1,
    IGBlueprint.n68_3 K w hK hw⟩

theorem IGBlueprintAudit.iv_1_16_19_graph (K : ℝ) (hK : 4 < K) :
    intrinsicPlain K (plainFill K) ∧
    (∀ G, intrinsicPlain K G → G =ᵐ[Word.bare.field K] plainFill K) ∧
    (∀ (U : Window) (x y : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
      StripChart f (onSphere U) x y → physicalFilling K .bare (plainFill K) f U) ∧
    (8 ≤ K → wideBlocks K) := by
  exact IGBlueprint.n36_2 K hK
