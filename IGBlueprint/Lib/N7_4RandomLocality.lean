import IGBlueprint.Lib.N37_3Exh
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N7_4AmbientTerminal
import IGBlueprint.Lib.N7_4OnePass
import IGBlueprint.Lib.N6_4Locality
import IGBlueprint.Lib.N6_4IntCompare
import IGBlueprint.Lib.N6_4IntBridge
import IGBlueprint.Lib.N4_6BoundaryContinuation
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N4_5FrozenObserve
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_6ReceiverSample
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.S04Local
import IGBlueprint.S05
import Mathlib.Analysis.Complex.CauchyIntegral
import IGBlueprint.Lib.N7_4PocketBank
import InteractingSLE.WangWu.Prop418Side
import InteractingSLE.WangWu.Prop420Ext
import IGBlueprint.Lib.N6_4IntExtend
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N42_1JoinGeometry

/-! Node 7.4, a pocket path continues the ambient path. A path sampled in a random pocket and the
ambient path that its field determines agree as long as both live: matched bank views of one countable
family give the interior continuation and the continuation at the free ray, and the opening is
compared at the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Pure measure-theoretic disintegration, coupling, and `Given` uniqueness -/

/-- Uniqueness of a joint probability measure from its `Prod.fst` marginal and its `Given` kernel. -/
theorem given_unique_of_fst_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {J₁ J₂ : Measure (X × Y)} [IsFiniteMeasure J₁] [IsFiniteMeasure J₂]
    {K : X → Measure Y}
    (hfst : J₁.map Prod.fst = J₂.map Prod.fst)
    (hG₁ : Given J₁ Prod.fst Prod.snd K) (hG₂ : Given J₂ Prod.fst Prod.snd K) :
    J₁ = J₂ := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have h1 : A ×ˢ B = {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B} := rfl
  rw [h1, hG₁.2.2.2.2 A B hA hB, hG₂.2.2.2.2 A B hA hB]
  have hfm₁ : AEMeasurable (fun x => K x B) (J₁.map Prod.fst) :=
    (Measure.measurable_coe hB).comp_aemeasurable hG₁.2.2.1
  have hfm₂ : AEMeasurable (fun x => K x B) (J₂.map Prod.fst) :=
    (Measure.measurable_coe hB).comp_aemeasurable hG₂.2.2.1
  rw [← setLIntegral_map_ae hA hfm₁ measurable_fst, ← setLIntegral_map_ae hA hfm₂ measurable_fst, hfst]

/-! ### 2. Sample carriers -/

/-- The sampled drive stays frozen after its lifetime. -/
theorem ae_coupled_frozen {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ p ∂coupled k w, p.1.toDrive.frozen w := by
  obtain ⟨e, X, h, ⟨-, -, hfg⟩, hm, hmap⟩ := N4_1.coupled_spec hk hw
  rw [← hmap]
  refine (ae_map_iff hm (show MeasurableSet {p : Stage × HField | p.1.toDrive.frozen w} from
    (N4_5FrozenObserve.measurableSet_frozen w).preimage
      (N2_3.measurable_toDrive.comp measurable_fst))).2 ?_
  filter_upwards [hfg] with ω hω
  exact hω.1

/-- Universal `U`-independent sample carrier on `paired k w₀` for side `sd`: ONE single stage `a`
with `a.path = z.1` carrying `IntSample` for EVERY good `polyBankA w₀ cs` (`cs : GoodPolyIndex w₀ sd`)
AND `BankSample` for EVERY rational `sd`-ray cap `q : SideRealCapIndex w₀ sd`! -/
def FixedPolySamples (k : ℝ) (w₀ : Word) (sd : Side)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i)
    (R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1))
    (D_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) i)
    (R_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) w₀ i (D_real q i.1))
    (a : Stage) (h : HField) : Prop :=
  a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life ∧ N2_8.SimpleStage a ∧
  (∃ B : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k w₀.xL w₀.xR w₀.ρL w₀.ρR a.W
    (fun i => a.toDrive.left w₀ i) (fun j => a.toDrive.right w₀ j) B a.life ∧
    a.toDrive.frozen w₀) ∧
  (∀ cs : GoodPolyIndex w₀ sd,
    N6_4.IntSample (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1)) (R_poly cs) G_int k sd a h) ∧
  (∀ q : SideRealCapIndex w₀ sd,
    N4_6ReceiverSample.BankSample (R_real q) (G_real q) k (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) sd a h)

theorem ae_coupled_fixedPolySamples {k : ℝ} (hk : ordinary k) {w₀ : Word} (hw₀ : w₀.ready) (sd : Side)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ i, Measurable (G_int i))
    (hGint : ∀ i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2).matchesOn (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (hGreal_m : ∀ q i, Measurable (G_real q i))
    (hGreal : ∀ q i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|)) i.2).matchesOn
        (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_real q i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i)
    (R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1))
    (D_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) i)
    (R_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) w₀ i (D_real q i.1)) :
    ∀ᵐ p ∂coupled k w₀,
      FixedPolySamples k w₀ sd G_int G_real D_poly R_poly D_real R_real p.1 p.2 := by
  have hint_all : ∀ᵐ p ∂coupled k w₀, ∀ cs : GoodPolyIndex w₀ sd,
      ∀ (j : N6_4.IntStopIndex N6_4.stdCap) (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < p.1.life →
        p.1.path ∈ (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1) j).hits →
        p.1.segment t = (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1) j).cut p.1.path →
        ∃ K : N4_6ReceiverCharts.History w₀, ∃ b : Stage,
          N6_4.IntCut (R_poly cs) G_int k sd p.1 p.2 t K b := by
    rw [ae_all_iff]
    intro cs
    obtain ⟨v, hv⟩ := cs.2
    exact N6_4.ae_interior_receiving_family (ι := N6_4.IntReceiverIndex N6_4.stdCap) hk.1 hw₀.1
      (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1)) (N6_4.intStop_valid hv)
      (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
      (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2.2) (fun i => G_int i.2)
      (fun i => hGint_m i.2) (fun i => hGint i.2) (fun i => (R_poly cs i.1).F)
      (fun i => (R_poly cs i.1).arg) (fun i => (R_poly cs i.1).Fm) (fun i => (R_poly cs i.1).argm)
  have hreal_all : ∀ᵐ p ∂coupled k w₀, ∀ q : SideRealCapIndex w₀ sd,
      ∀ t : ℝ≥0, p.1.landingEnd w₀ sd (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) t →
        ∃ K : N4_6ReceiverCharts.History w₀, ∃ b : Stage,
          N4_6ReceiverSample.LandingSample (R_real q) (G_real q) k
            (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) sd p.1 p.2 t K b := by
    rw [ae_all_iff]
    intro q
    exact N4_6BoundaryFamily.ae_boundary_receiving_family
      (ι := N4_6ReceiverIndex.ReceiverIndex N6_4.stdCap) (s := sd)
      (v := w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) hk.1 hw₀.1
      (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
      (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|)) i.2.2)
      (fun i => G_real q i.2) (fun i => hGreal_m q i.2) (fun i => hGreal q i.2)
      (fun i => (R_real q i.1).F) (fun i => (R_real q i.1).arg)
      (fun i => (R_real q i.1).Fm) (fun i => (R_real q i.1).argm)
  filter_upwards [N4_6BankSample.ae_bank_stage hk hw₀, hint_all, hreal_all,
    ae_coupled_frozen hk.1 hw₀.1] with p hp hi hr hf
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    ⟨hp.2.2.2.2.2.choose, hp.2.2.2.2.2.choose_spec, hf⟩,
    fun cs => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hi cs⟩,
    fun q => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hr q⟩⟩

theorem ae_fixedPolySamples {k : ℝ} (hk : ordinary k) {w₀ : Word} (hw₀ : w₀.ready) (sd : Side)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ i, Measurable (G_int i))
    (hGint : ∀ i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2).matchesOn (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (hGreal_m : ∀ q i, Measurable (G_real q i))
    (hGreal : ∀ q i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|)) i.2).matchesOn
        (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_real q i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i)
    (R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1))
    (D_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) i)
    (R_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) w₀ i (D_real q i.1)) :
    ∀ᵐ z ∂paired k w₀, ∃ a : Stage, a.path = z.1 ∧
      FixedPolySamples k w₀ sd G_int G_real D_poly R_poly D_real R_real a z.2 := by
  exact N4_6BankSample.ae_paired_exists_stage hk.1 hw₀.1
    (ae_coupled_fixedPolySamples hk hw₀ sd G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)

/-- Matching pocket sample carrier on `paired k v₀` for a FIXED pocket `q` (`q.side = sd`,
`q.base = sd.physicalRay`): ONE single stage `b` with `b.path = z'.1` carrying `IntSample`
for every `cs : GoodPolyIndex w₀ sd` where `polyBankB v₀ q cs.1` is good AND `BankSample` for every
`q_r : SideRealCapIndex w₀ sd` whose affine cap maps into `points q.dom`! -/
def PocketPolySamples (k : ℝ) (w₀ v₀ : Word) (sd : Side) (q : Pocket)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i)
    (R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1))
    (D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i)
    (R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1))
    (b : Stage) (h' : HField) : Prop :=
  b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ 0 < b.life ∧ N2_8.SimpleStage b ∧
  (∃ B : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k v₀.xL v₀.xR v₀.ρL v₀.ρR b.W
    (fun i => b.toDrive.left v₀ i) (fun j => b.toDrive.right v₀ j) B b.life ∧
    b.toDrive.frozen v₀) ∧
  (∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
    N6_4.IntSample (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1)) (R_polyB cs hg) G_int k sd b h') ∧
  (∀ (qr : SideRealCapIndex w₀ sd)
    (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
    N4_6ReceiverSample.BankSample (R_realB qr hg) (G_real qr) k (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd b h')

theorem ae_coupled_pocketPolySamples {k : ℝ} (hk : ordinary k) {w₀ v₀ : Word} (hv₀ : v₀.ready) (sd : Side) (q : Pocket)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ i, Measurable (G_int i))
    (hGint : ∀ i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2).matchesOn (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (hGreal_m : ∀ qr i, Measurable (G_real qr i))
    (hGreal : ∀ qr i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|)) i.2).matchesOn
        (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_real qr i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i)
    (R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1))
    (D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i)
    (R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1)) :
    ∀ᵐ p ∂coupled k v₀,
      PocketPolySamples k w₀ v₀ sd q G_int G_real D_polyB R_polyB D_realB R_realB p.1 p.2 := by
  have hint_all : ∀ᵐ p ∂coupled k v₀, ∀ (cs : GoodPolyIndex w₀ sd)
      (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ (j : N6_4.IntStopIndex N6_4.stdCap) (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < p.1.life →
        p.1.path ∈ (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1) j).hits →
        p.1.segment t = (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1) j).cut p.1.path →
        ∃ K : N4_6ReceiverCharts.History v₀, ∃ b' : Stage,
          N6_4.IntCut (R_polyB cs hg) G_int k sd p.1 p.2 t K b' := by
    rw [ae_all_iff]
    intro cs
    by_cases hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd
    · filter_upwards [N6_4.ae_interior_receiving_family (ι := N6_4.IntReceiverIndex N6_4.stdCap) hk.1 hv₀.1
        (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1)) (N6_4.intStop_valid hg)
        (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
        (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2.2) (fun i => G_int i.2)
        (fun i => hGint_m i.2) (fun i => hGint i.2) (fun i => (R_polyB cs hg i.1).F)
        (fun i => (R_polyB cs hg i.1).arg) (fun i => (R_polyB cs hg i.1).Fm)
        (fun i => (R_polyB cs hg i.1).argm)] with p hp _
      exact hp
    · exact Eventually.of_forall fun _ h => absurd h hg
  have hreal_all : ∀ᵐ p ∂coupled k v₀, ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ t : ℝ≥0, p.1.landingEnd v₀ sd (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) t →
        ∃ K : N4_6ReceiverCharts.History v₀, ∃ b' : Stage,
          N4_6ReceiverSample.LandingSample (R_realB qr hg) (G_real qr) k
            (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd p.1 p.2 t K b' := by
    rw [ae_all_iff]
    intro qr
    by_cases hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd
    · filter_upwards [N4_6BoundaryFamily.ae_boundary_receiving_family
        (ι := N4_6ReceiverIndex.ReceiverIndex N6_4.stdCap) (s := sd)
        (v := w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) hk.1 hv₀.1
        (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
        (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|)) i.2.2)
        (fun i => G_real qr i.2) (fun i => hGreal_m qr i.2) (fun i => hGreal qr i.2)
        (fun i => (R_realB qr hg i.1).F) (fun i => (R_realB qr hg i.1).arg)
        (fun i => (R_realB qr hg i.1).Fm) (fun i => (R_realB qr hg i.1).argm)] with p hp _
      exact hp
    · exact Eventually.of_forall fun _ h => absurd h hg
  filter_upwards [N4_6BankSample.ae_bank_stage hk hv₀, hint_all, hreal_all,
    ae_coupled_frozen hk.1 hv₀.1] with p hp hi hr hf
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    ⟨hp.2.2.2.2.2.choose, hp.2.2.2.2.2.choose_spec, hf⟩,
    fun cs hg => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hi cs hg⟩,
    fun qr hg => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hr qr hg⟩⟩

theorem ae_pocketPolySamples {k : ℝ} (hk : ordinary k) {w₀ v₀ : Word} (hv₀ : v₀.ready) (sd : Side) (q : Pocket)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ i, Measurable (G_int i))
    (hGint : ∀ i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2).matchesOn (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (hGreal_m : ∀ qr i, Measurable (G_real qr i))
    (hGreal : ∀ qr i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|)) i.2).matchesOn
        (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_real qr i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i)
    (R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1))
    (D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i)
    (R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1)) :
    ∀ᵐ z ∂paired k v₀, ∃ b : Stage, b.path = z.1 ∧
      PocketPolySamples k w₀ v₀ sd q G_int G_real D_polyB R_polyB D_realB R_realB b z.2 := by
  exact N4_6BankSample.ae_paired_exists_stage hk.1 hv₀.1
    (ae_coupled_pocketPolySamples hk hv₀ sd q G_int hGint_m hGint G_real hGreal_m hGreal D_polyB R_polyB D_realB R_realB)

/-- Left-ray analog of `N6_4.landing_pos`: a live real landing of `x < 0` lies in `Iio 0`. -/
private theorem landing_neg {W : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ}
    (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t)
    {x : ℝ} (hx : x < 0) (him : (extendFrom H (QuantumZipper.fwdMapInv W t) (x : ℂ)).im = 0)
    (hcl : extendFrom H (QuantumZipper.fwdMapInv W t) (x : ℂ) ∉ closure (QuantumZipper.fwdHull W t)) :
    (extendFrom H (QuantumZipper.fwdMapInv W t) (x : ℂ)).re < 0 := by
  obtain ⟨hre, -, v, hv⟩ := N6_4.landing_live hη hW hW0 ht him hcl
  have hxe := InteractingSLE.Supp8.BHMean.eq_fwdMap_of_extendFrom_notMem_closure hη hW hW0 ht.le hcl hre
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht.le, le_rfl⟩] at hxe
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · exact hneg
  · exfalso
    have h := QuantumZipper.re_pos_isForwardSol_real hW ht.le hv (by rw [hW0]; exact hpos) t ⟨ht.le, le_rfl⟩
    linarith

/-- Left-ray analog of `N6_4.int_visit_of_not_alive`: if `x < 0` is not alive at `t < a.life`,
then `a.η` visits `(-∞, x]` by time `t`. -/
private theorem int_visit_of_not_alive_left {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x : ℝ} (hx : x < 0)
    (hna : ¬ ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (x : ℂ) t u) :
    ∃ s ≤ t, ∃ r : ℝ, r ≤ x ∧ a.η s = r := by
  have hna' : ¬ ∃ u, QuantumZipper.IsForwardSol (N1_1.reflStage a).toDrive.realDriver ((-x : ℝ) : ℂ) t u := by
    rintro ⟨u, hu⟩
    have h1 : (N1_1.reflStage a).toDrive.realDriver = -a.toDrive.realDriver := rfl
    rw [h1] at hu
    have hrc : InteractingSLE.LP.reflectC (x : ℂ) = ((-x : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [InteractingSLE.LP.reflectC]
    exact hna ((InteractingSLE.LP.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)
      (z := (x : ℂ)) (T := (t : ℝ))).1 ⟨u, by rw [hrc]; exact hu⟩)
  obtain ⟨s, hs, r, hxr, hr⟩ := N6_4.int_visit_of_not_alive (N1_1.generated_refl hg) hW.neg (show -(a.W 0) = 0 by simp [h0]) ht (by linarith) hna'
  refine ⟨s, hs, -r, by linarith, ?_⟩
  have hrc := congrArg InteractingSLE.LP.reflectC hr
  simpa [N1_1.reflStage, InteractingSLE.LP.reflectC] using hrc

/-- **Corner-safe interior bridge for `(polyBankB v₀ q cs, polyBankA w₀ cs)` on ANY `sd`-pocket `q`**:
even when `q.chart` has a corner at `0` (so `0 ∉ sd.ray`), `ψ := fwdMap V₂ T_t ∘ localCoord q.chart ∘ fwdMapInv V₁ Q`
is live on the ENTIRE upper half-plane `H`, extends by Schwarz reflection across an open interval
containing BOTH `0` and `ξ` (including `u₀ = g₁(0+)`!), and `N6_4.anchored_turn` + `Sec6.fresh_tip_fibre`
give BOTH `Tendsto ψ → 0` and `Tendsto μ → 0`! -/
theorem pocket_int_bridge {sd : Side} {w₀ v₀ : Word} {U : Curve} {q : Pocket}
    (hq_of : q.ofChord U) (hq_s : q.side = sd) (hq_b : q.base = sd.physicalRay)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    {cs : List ℚ} {v_val : ℝ}
    (hB : (polyBankB v₀ q cs).good N6_4.stdCap v_val sd)
    (hA : (polyBankA w₀ cs).good N6_4.stdCap v_val sd)
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom))
    {b a : Stage}
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    {Q T_t : ℝ≥0} (hQ0 : 0 < Q) (hT0 : 0 < T_t) (hQL : (Q : ℝ≥0∞) < b.life) (hTL : (T_t : ℝ≥0∞) < a.life)
    (hsub : ∀ u ≤ Q, b.η u ∈ H ∪ Complex.ofReal '' ({0} ∪ sd.ray))
    (heq_tr : localCoord q.chart '' (b.η '' Iic Q) = a.η '' Iic T_t)
    (htips : localCoord q.chart (b.η Q) = a.η T_t) (hHb : b.η Q ∈ H) (hHa : a.η T_t ∈ H)
    (hfresh : a.η T_t ∉ a.η '' Iio T_t)
    {y : ℝ} (hy_ray : y ∈ sd.ray)
    (hya : ∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (y : ℂ) Q u)
    (hyb : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord q.chart (y : ℂ)) T_t u)
    {p₀ : ℂ} (hp₀ : p₀ ∈ points N6_4.stdCap.inside) (htip : pt (b.η Q) = (polyBankB v₀ q cs).f (pt p₀)) :
    ∃ χ : ℂ → ℂ, Tendsto χ (𝓝[H] 0) (𝓝[H] 0) ∧
      (∀ᶠ z in 𝓝[H] (0 : ℂ),
        N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z =
          N4_6PostPhys.postPhys N6_4.stdCap (polyBankA w₀ cs) a T_t (χ z)) ∧
      Tendsto (fun z => (polyBankA w₀ cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) -
          (polyBankB v₀ q cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) +
        (N37_3.logTerm a.toDrive.realDriver T_t
            (N4_6PostForward.postForward (polyBankA w₀ cs) a T_t
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z)) -
          N37_3.logTerm b.toDrive.realDriver Q
            (N4_6PostForward.postForward (polyBankB v₀ q cs) b Q
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z))))
        (𝓝[H] 0) (𝓝 0) := by
  have hpf := N4_5J.pocket_facts hq_of
  have hqL : Lift QuantumZipper.H (localCoord q.chart) q.arg := hq_of.2.2.2.2.2.2.2.2.2.1
  have hle : ∀ z ∈ QuantumZipper.H, z ∈ Hbar := fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz)
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hq_1 : q.chart pole = pole := hq1
  have hbase_eq : q.chart '' sd.physicalRay = sd.physicalRay := by
    have hb := hq_b; unfold Pocket.base bank at hb; rwa [hq_s] at hb
  set f := localCoord q.chart
  have hf_ne_pole : ∀ z ∈ Hbar, q.chart (pt z) ≠ pole := fun z hz hp => by
    have hzcl : pt z ∈ closure half := N1_1.pt_mem_cl hz
    exact OnePoint.coe_ne_infty z (hq_pi hzcl N17_2Chart.pole_mem (hp.trans hq_1.symm))
  have hf_pt : ∀ z ∈ Hbar, pt (f z) = q.chart (pt z) := fun z hz => N17_2Chart.pt_value (hf_ne_pole z hz)
  have hf_cont : ContinuousOn f Hbar := fun z hz => by
    have hc1 : ContinuousWithinAt (fun w : ℂ => q.chart (pt w)) Hbar z :=
      ContinuousWithinAt.comp (t := closure half)
        (show ContinuousWithinAt q.chart (closure half) (pt z) from hq_pc _ (N1_1.pt_mem_cl hz))
        OnePoint.continuous_coe.continuousWithinAt (fun w hw => N1_1.pt_mem_cl hw)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => q.chart (pt w))
      (N4_5.continuousAt_value (hf_ne_pole z hz)) hc1
  have hf_inj : InjOn f Hbar := fun z₁ hz₁ z₂ hz₂ heq =>
    OnePoint.coe_injective (hq_pi (N1_1.pt_mem_cl hz₁) (N1_1.pt_mem_cl hz₂)
      ((hf_pt z₁ hz₁).symm.trans ((congrArg pt heq).trans (hf_pt z₂ hz₂))))
  have hf_real : ∀ x ∈ sd.ray, (f (x : ℂ)).im = 0 := fun x hx => by
    have hm : q.chart (realPt x) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨r, -, hr⟩ := hm; change (value (q.chart (realPt x))).im = 0; rw [← hr]; simp [realPt, value, pt]
  have hf_0 : f 0 = 0 := by
    change value (q.chart (pt 0)) = 0; rw [hq0]; rfl
  obtain ⟨vy, hvy⟩ := hya; obtain ⟨wy, hwy⟩ := hyb
  obtain ⟨r₁, V₁, γ₁, hr₁, hV₁, hV₁0, hγ₁, hVE₁, hγE₁⟩ := N4_6Zip.exists_global_prefix hgb hWb hb0 hQL
  obtain ⟨r₂, V₂, γ₂, hr₂, hV₂, hV₂0, hγ₂, hVE₂, hγE₂⟩ := N4_6Zip.exists_global_prefix hga hWa ha0 hTL
  have hE1 : EqOn V₁ b.toDrive.realDriver (Icc 0 (Q : ℝ)) := hVE₁.mono (Icc_subset_Icc_right hr₁.le)
  have hE2 : EqOn V₂ a.toDrive.realDriver (Icc 0 (T_t : ℝ)) := hVE₂.mono (Icc_subset_Icc_right hr₂.le)
  have hG1 : EqOn γ₁ (fun s : ℝ => b.η s.toNNReal) (Icc 0 (Q : ℝ)) := hγE₁.mono (Icc_subset_Icc_right hr₁.le)
  have hG2 : EqOn γ₂ (fun s : ℝ => a.η s.toNNReal) (Icc 0 (T_t : ℝ)) := hγE₂.mono (Icc_subset_Icc_right hr₂.le)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ0
  have hTpos : (0 : ℝ) < (T_t : ℝ) := by exact_mod_cast hT0
  have hvy' : QuantumZipper.IsForwardSol V₁ (y : ℂ) (Q : ℝ) vy :=
    (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hE1 vy).2 hvy
  have hwy' : QuantumZipper.IsForwardSol V₂ (f (y : ℂ)) (T_t : ℝ) wy :=
    (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hE2 wy).2 hwy
  have htr_sub : γ₁ '' Icc 0 (Q : ℝ) ⊆ Hbar := by
    rw [hG1.image_eq]; rintro _ ⟨s, hs, rfl⟩
    show b.η s.toNNReal ∈ Hbar
    rcases hsub s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) with hH | ⟨r, -, hr⟩
    · exact hle _ hH
    · rw [← hr]; simp [Hbar]
  have htr_eq : f '' (γ₁ '' Icc 0 (Q : ℝ)) = γ₂ '' Icc 0 (T_t : ℝ) := by
    rw [hG1.image_eq, hG2.image_eq, N6_4.image_toNNReal_Icc, N6_4.image_toNNReal_Icc]; exact heq_tr
  set ξ : ℝ := (vy (Q : ℝ)).re
  have hξ_eq : (ξ : ℂ) = vy (Q : ℝ) :=
    Complex.ext (by simp [ξ]) (by simp [QuantumZipper.im_isForwardSol_real hV₁ hQpos.le hvy' (Q : ℝ) ⟨hQpos.le, le_rfl⟩])
  -- Define `ψ` and `μ` on ALL of `QuantumZipper.H`:
  let ψ : ℂ → ℂ := fun ζ => QuantumZipper.fwdMap V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))
  let μ : ℂ → ℝ := fun ζ => -N37_3.logTerm V₁ (Q : ℝ) ζ + q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) +
    N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ)
  -- **1. `Live QuantumZipper.H` holds on the ENTIRE upper half-plane `QuantumZipper.H`!**
  have hlive_H : ∀ ζ ∈ QuantumZipper.H, QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ ∈ QuantumZipper.H ∧
      f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) ∈ QuantumZipper.H \ QuantumZipper.fwdHull V₂ (T_t : ℝ) := by
    have hmaps_off : MapsTo (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) QuantumZipper.H (QuantumZipper.H \ γ₂ '' Icc 0 (T_t : ℝ)) := fun ζ hζ => by
      have hzH : QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ ∈ QuantumZipper.H := QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ
      refine ⟨hpf.2.1 hzH, ?_⟩
      rw [← htr_eq]
      exact N6_4.image_avoid hf_inj htr_sub (hle _ hzH) (N6_4.fwdMapInv_notMem_trace hγ₁ hV₁ hV₁0 hQpos.le hζ)
    have hcont_f : ContinuousOn (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) QuantumZipper.H :=
      hpf.1.continuousOn.comp (QuantumZipper.RS.differentiableOn_fwdMapInv hV₁ hV₁0 hQpos.le).continuousOn
        (fun ζ hζ => QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ)
    -- At `ζ → ξ`, `f (fwdMapInv V₁ Q ζ) → f y ∉ closure (fwdHull V₂ T_t)`!
    have hland_ξ : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (ξ : ℂ) = (y : ℂ) := by
      rw [hξ_eq]; exact N6_4.landing_anchor hγ₁ hV₁ hV₁0 hQpos.le hvy'
    have hlim_ξ : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 (f (y : ℂ))) := by
      have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (show (0 : ℝ) ≤ (ξ : ℂ).im by simp)
      rw [hland_ξ] at h1
      have h2 : Tendsto (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝[Hbar] (y : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ =>
          hle _ (QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ)⟩
      exact (hf_cont (y : ℂ) (by simp [Hbar])).tendsto.comp h2
    have hout_y : f (y : ℂ) ∉ closure (QuantumZipper.fwdHull V₂ (T_t : ℝ)) :=
      InteractingSLE.Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hV₂ hTpos.le hwy'
    obtain ⟨ζ₀, hζ₀H, hζ₀_out⟩ : ∃ ζ₀ ∈ QuantumZipper.H, f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ₀) ∉ InteractingSLE.fillH (γ₂ '' Icc 0 (T_t : ℝ)) := by
      haveI : (𝓝[QuantumZipper.H] (ξ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot ξ
      obtain ⟨ζ₀, hζ₀H, hζ₀c⟩ := Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin
        (hlim_ξ (isClosed_closure.isOpen_compl.mem_nhds hout_y)))
      exact ⟨ζ₀, hζ₀H, fun hm => hζ₀c (subset_closure (by rwa [hγ₂.2.2 (T_t : ℝ) hTpos.le]))⟩
    -- Since `QuantumZipper.H` is connected and `f ∘ fwdMapInv V₁ Q` maps `QuantumZipper.H` into `QuantumZipper.H \ γ₂ '' Icc 0 T_t`,
    -- `InteractingSLE.fillH_iff_of_isPreconnected` immediately puts every `ζ ∈ QuantumZipper.H` outside `fillH (γ₂ '' Icc 0 T_t)`!
    have hcl_tr2 : IsClosed (γ₂ '' Icc 0 (T_t : ℝ)) := (N6_4.isCompact_trace hγ₂ hTpos.le).isClosed
    intro ζ hζ
    have hzH := QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ
    refine ⟨hzH, hpf.2.1 hzH, ?_⟩
    rw [hγ₂.2.2 (T_t : ℝ) hTpos.le]
    have hiff : f (QuantumZipper.fwdMapInv V₁ Q ζ) ∈ InteractingSLE.fillH (γ₂ '' Icc 0 (T_t : ℝ)) ↔
        f (QuantumZipper.fwdMapInv V₁ Q ζ₀) ∈ InteractingSLE.fillH (γ₂ '' Icc 0 (T_t : ℝ)) := by
      have hSsub : (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) '' QuantumZipper.H ⊆
          QuantumZipper.H \ closure (γ₂ '' Icc 0 (T_t : ℝ)) := by
        rw [hcl_tr2.closure_eq]; rintro _ ⟨w, hw, rfl⟩; exact hmaps_off hw
      have hSconn : IsPreconnected ((f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) '' QuantumZipper.H) :=
        InteractingSLE.convex_H.isPreconnected.image _ hcont_f
      have hm1 : f (QuantumZipper.fwdMapInv V₁ Q ζ) ∈
          (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) '' QuantumZipper.H := ⟨ζ, hζ, rfl⟩
      have hm2 : f (QuantumZipper.fwdMapInv V₁ Q ζ₀) ∈
          (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) '' QuantumZipper.H := ⟨ζ₀, hζ₀H, rfl⟩
      have hcomp_eq : connectedComponentIn (QuantumZipper.H \ closure (γ₂ '' Icc 0 (T_t : ℝ)))
            (f (QuantumZipper.fwdMapInv V₁ Q ζ)) =
          connectedComponentIn (QuantumZipper.H \ closure (γ₂ '' Icc 0 (T_t : ℝ)))
            (f (QuantumZipper.fwdMapInv V₁ Q ζ₀)) :=
        connectedComponentIn_eq (hSconn.subset_connectedComponentIn hm1 hSsub hm2)
      have h1 := hSsub hm1
      have h2 := hSsub hm2
      simp only [InteractingSLE.fillH, mem_ofPred_eq, h1.1, h1.2, h2.1, h2.2, hcomp_eq, true_and, false_or]
    exact fun hm => hζ₀_out (hiff.1 hm)
  -- **2. `ψ` is holomorphic, injective, maps `QuantumZipper.H → QuantumZipper.H`, and has lift `μ` on ALL of `QuantumZipper.H`!**
  have hψ_diff : DifferentiableOn ℂ ψ QuantumZipper.H :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap hV₂ hTpos.le).comp
      (hpf.1.comp (QuantumZipper.RS.differentiableOn_fwdMapInv hV₁ hV₁0 hQpos.le) (fun ζ hζ => (hlive_H ζ hζ).1))
      (fun ζ hζ => (hlive_H ζ hζ).2)
  have hψ_maps : MapsTo ψ QuantumZipper.H QuantumZipper.H := fun ζ hζ => QuantumZipper.FwdHolo.mapsTo_fwdMap hV₂ hTpos.le (hlive_H ζ hζ).2
  have hψ_inj : InjOn ψ QuantumZipper.H := fun ζ₁ h₁ ζ₂ h₂ he =>
    QuantumZipper.RS.injOn_fwdMapInv hV₁ hV₁0 hQpos.le h₁ h₂
      (hf_inj (hle _ (hlive_H ζ₁ h₁).1) (hle _ (hlive_H ζ₂ h₂).1)
        (QuantumZipper.FwdHolo.injOn_fwdMap hV₂ hTpos.le (hlive_H ζ₁ h₁).2 (hlive_H ζ₂ h₂).2 he))
  have hψ_inv : ∀ ζ ∈ QuantumZipper.H, QuantumZipper.fwdMapInv V₂ (T_t : ℝ) (ψ ζ) = f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) :=
    fun ζ hζ => QuantumZipper.RS.fwdMapInv_fwdMap hV₂ hV₂0 hTpos.le (hlive_H ζ hζ).2
  have hψ_fibre : ∀ ζ ∈ QuantumZipper.H, extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) (ψ ζ) = f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) :=
    fun ζ hζ => InteractingSLE.WangWu.extendFrom_fwdMap hV₂ hV₂0 hTpos.le (hlive_H ζ hζ).2
  have hμ_lift : Lift QuantumZipper.H ψ μ := by
    have hP : ContinuousOn (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) QuantumZipper.H :=
      (QuantumZipper.RS.differentiableOn_fwdMapInv hV₁ hV₁0 hQpos.le).continuousOn
    refine ⟨(((N37_3.continuousOn_logTerm hV₁ hV₁0 hQpos.le).neg).add
      (hpf.2.2.2.2.comp hP (fun ζ hζ => (hlive_H ζ hζ).1))).add
      ((N37_3.continuousOn_logTerm hV₂ hV₂0 hTpos.le).comp hψ_diff.continuousOn hψ_maps), fun ζ hζ => ?_⟩
    have h1 := N6_4.hasDerivAt_fwdMapInv' hV₁ hV₁0 hQpos.le hζ
    have h2 := (hpf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hlive_H ζ hζ).1)).hasDerivAt
    have h3 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hV₂ hTpos.le (hlive_H ζ hζ).2
    have hd := (h3.comp ζ (h2.comp ζ h1)).deriv
    have a1 := N4_5X.argOf_exp (-QuantumZipper.logDerivFwd V₁ (Q : ℝ) (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))
    have a2 := N4_5X.argOf_mul (hqL.2 _ (hlive_H ζ hζ).1) a1
    have a3 := N4_5X.argOf_mul (N4_5X.argOf_exp (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)))) a2
    have hlog : N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ) =
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im := by
      unfold N37_3.logTerm; rw [hψ_inv ζ hζ]
    change ArgOf (-N37_3.logTerm V₁ (Q : ℝ) ζ + q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) +
      N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ)) (deriv ψ ζ)
    rw [hlog, show deriv ψ ζ = _ from hd]
    have e : -N37_3.logTerm V₁ (Q : ℝ) ζ + q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) +
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im =
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im +
          (q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) + (-QuantumZipper.logDerivFwd V₁ (Q : ℝ) (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)).im) := by
      unfold N37_3.logTerm; rw [Complex.neg_im]; ring
    rw [e]; exact a3
  -- **3. `real_limit` holds on an open interval `Ioo L_end R_end` containing both `0` and `ξ` (INCLUDING `u₀ = g₁(0+)`!)**
  have hgood_u : ∀ u : ℝ, extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ) ∈ γ₁ '' Icc 0 (Q : ℝ) ∪ Complex.ofReal '' sd.ray →
      ∃ x : ℝ, Tendsto ψ (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (x : ℂ)) := by
    intro u hu
    obtain ⟨hFd, hFc, hFi, hFR⟩ := hγ₂.fiber_hyps hV₂ hV₂0 hTpos.le
    set p := extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)
    have hpHbar : p ∈ Hbar := InteractingSLE.Supp8.BHMean.extendFrom_mem_Hbar hγ₁ hV₁ hV₁0 hQpos.le (by simp [Hbar])
    have hchart : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (f p)) := by
      have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (show (u : ℂ) ∈ Hbar by simp [Hbar])
      have h2 : Tendsto (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝[Hbar] p) :=
        tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => hle _ (hlive_H ζ hζ).1⟩
      exact (hf_cont p hpHbar).tendsto.comp h2
    have himg : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) '' QuantumZipper.H = QuantumZipper.H \ QuantumZipper.fwdHull V₂ (T_t : ℝ) := by
      rw [← QuantumZipper.RS.image_fwdMapInv_H hV₂ hV₂0 hTpos.le]
      exact image_congr fun w hw => InteractingSLE.WangWu.extendFrom_fwdMapInv_eq hV₂ hV₂0 hTpos.le hw
    have hc : f p ∉ extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) '' QuantumZipper.H := by
      rw [himg]; rintro ⟨hfH, hfK⟩
      rcases hu with htr | ⟨x, hx, hxe⟩
      · apply hfK; rw [hγ₂.2.2 (T_t : ℝ) hTpos.le]
        exact N6_4.mem_fillH_of_mem (htr_eq ▸ mem_image_of_mem f htr) hfH
      · have h0 := hf_real x hx; rw [hxe] at h0; change 0 < (f p).im at hfH; linarith
    have hfib : Tendsto (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) ∘ ψ) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (f p)) :=
      hchart.congr' (eventually_nhdsWithin_of_forall fun ζ hζ => (hψ_fibre ζ hζ).symm)
    obtain ⟨C₂, hC₂⟩ := InteractingSLE.exists_norm_fwdMapInv_sub_le hV₂ hV₂0 hTpos.le
    have hbd : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (u : ℂ), ‖ψ ζ‖ ≤ ‖f p‖ + 1 + C₂ := by
      filter_upwards [self_mem_nhdsWithin, hchart (Metric.ball_mem_nhds (f p) one_pos)] with ζ hζ hζ'
      have h1 : ‖f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)‖ ≤ ‖f p‖ + 1 := by
        have h : dist (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)) (f p) < 1 := hζ'
        rw [dist_eq_norm] at h; linarith [norm_le_insert' (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)) (f p)]
      have h2 := hC₂ (ψ ζ) (hψ_maps hζ); rw [hψ_inv ζ hζ, norm_sub_rev] at h2
      linarith [norm_le_insert' (ψ ζ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))]
    obtain ⟨r₀, hr₀, hsub_r⟩ := Metric.mem_nhdsWithin_iff.1 hbd
    exact N6_4.exists_real_limit_of_fibre hFd hFc hFi hFR hr₀
      (hψ_diff.continuousOn.mono inter_subset_right) (hψ_maps.mono_left inter_subset_right)
      (fun ζ hζ => hsub_r hζ) hc hfib
  have hFc₁ : ContinuousOn (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ))) Hbar := (hγ₁.fiber_hyps hV₁ hV₁0 hQpos.le).2.1
  have hc_real : Continuous (fun u : ℝ => extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)) :=
    hFc₁.comp_continuous Complex.continuous_ofReal (fun u => by simp [Hbar])
  have htip1_eq : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (0 : ℂ) = b.η Q := by
    show InteractingSLE.loewnerTip V₁ (Q : ℝ) = b.η Q
    rw [hγ₁.loewnerTip_eq hV₁ hV₁0 hQpos.le, hG1 ⟨hQpos.le, le_rfl⟩]; simp
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.eventually_nhds_iff.1
    ((hc_real.continuousAt (x := 0)).eventually_mem (QuantumZipper.isOpen_H.mem_nhds (by rw [Complex.ofReal_zero, htip1_eq]; exact hHb)))
  have hland_ξ : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (ξ : ℂ) = (y : ℂ) := by
    rw [hξ_eq]; exact N6_4.landing_anchor hγ₁ hV₁ hV₁0 hQpos.le hvy'
  obtain ⟨ε₂, hε₂, hε₂_sub⟩ := Metric.eventually_nhds_iff.1
    ((hc_real.continuousAt (x := ξ)).eventually_mem
      (((N6_4.isOpen_ray sd).preimage Complex.continuous_re).mem_nhds
        (show (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (ξ : ℂ)).re ∈ sd.ray by rw [hland_ξ]; simpa using hy_ray)))
  have hex_Ioo : ∃ L_end R_end : ℝ, L_end < R_end ∧ (0 : ℝ) ∈ Ioo L_end R_end ∧ ξ ∈ Ioo L_end R_end ∧
      ∀ u ∈ Ioo L_end R_end, ∃ x : ℝ, Tendsto ψ (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (x : ℂ)) := by
    cases sd with
    | right =>
      have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy_ray
      have hξ0' : 0 < ξ := by
        have h1 := QuantumZipper.re_pos_isForwardSol_real hV₁ hQpos.le hvy' (by rw [hV₁0]; exact hy0) (Q : ℝ) ⟨hQpos.le, le_rfl⟩
        rwa [← hξ_eq] at h1
      refine ⟨-ε₁, ξ + ε₂, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun u hu => hgood_u u ?_⟩
      rcases lt_or_ge u 0 with hneg | hnn
      · have him_pos : 0 < (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).im :=
          hε₁_sub (by rw [Real.dist_eq, sub_zero, abs_of_neg hneg]; linarith [hu.1])
        rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
        · exact Or.inl hT
        · linarith
      · rcases le_or_gt u ξ with hle | hgt
        · rcases hnn.eq_or_lt with rfl | hpos
          · left; rw [Complex.ofReal_zero]; show InteractingSLE.loewnerTip V₁ (Q : ℝ) ∈ _; rw [hγ₁.loewnerTip_eq hV₁ hV₁0 hQpos.le]; exact ⟨(Q : ℝ), ⟨hQpos.le, le_rfl⟩, rfl⟩
          · rcases N6_4.landing_interval hγ₁ hV₁ hV₁0 hQpos hvy' hpos hle with h | ⟨him, -, hp, -⟩
            · exact Or.inl h
            · exact Or.inr ⟨_, by simpa [Side.ray, Side.sign] using hp, Complex.ext rfl (by simp [him])⟩
        · have hre_ray : (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).re ∈ Side.right.ray :=
            hε₂_sub (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hu.2])
          rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
          · exact Or.inl hT
          · exact Or.inr ⟨_, hre_ray, Complex.ext rfl (by simp [him0])⟩
    | left =>
      have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy_ray
      have hξ0' : ξ < 0 := by
        have h1 := QuantumZipper.re_neg_isForwardSol_real hV₁ hQpos.le hvy' (by rw [hV₁0]; exact hy0) (Q : ℝ) ⟨hQpos.le, le_rfl⟩
        rwa [← hξ_eq] at h1
      refine ⟨ξ - ε₂, ε₁, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun u hu => hgood_u u ?_⟩
      rcases lt_or_ge 0 u with hpos | hnp
      · have him_pos : 0 < (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).im :=
          hε₁_sub (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith [hu.2])
        rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
        · exact Or.inl hT
        · linarith
      · rcases le_or_gt ξ u with hge | hlt
        · rcases hnp.eq_or_lt with rfl | hneg
          · left; rw [Complex.ofReal_zero]; show InteractingSLE.loewnerTip V₁ (Q : ℝ) ∈ _; rw [hγ₁.loewnerTip_eq hV₁ hV₁0 hQpos.le]; exact ⟨(Q : ℝ), ⟨hQpos.le, le_rfl⟩, rfl⟩
          · rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him, hcl⟩
            · exact Or.inl hT
            · have hn := landing_neg hγ₁ hV₁ hV₁0 hQpos hneg him hcl
              have hn' : (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).re < 0 := hn
              exact Or.inr ⟨_, show _ ∈ Side.left.ray by simpa [Side.ray, Side.sign] using hn', Complex.ext rfl (by simp [him])⟩
        · have hre_ray : (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).re ∈ Side.left.ray :=
            hε₂_sub (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hu.1])
          rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
          · exact Or.inl hT
          · exact Or.inr ⟨_, hre_ray, Complex.ext rfl (by simp [him0])⟩
  obtain ⟨L_end, R_end, hLR, h0_in, hξ_in, hIoo_lim⟩ := hex_Ioo
  -- **4. `TurnRegular ψ μ u` on `Ioo L_end R_end` by Schwarz reflection (`BasicsReflection`)!**
  have hreg : ∀ u ∈ Ioo L_end R_end, N6_4.TurnRegular ψ μ u := fun u hu => by
    let ρ := min (u - L_end) (R_end - u)
    have hρ : 0 < ρ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
    have hUo : IsOpen (ball (u : ℂ) ρ ∩ QuantumZipper.H) := isOpen_ball.inter QuantumZipper.isOpen_H
    have hreal_in : ∀ z ∈ ball (u : ℂ) ρ, z.re ∈ Ioo L_end R_end := fun z hz => by
      have h1 : |z.re - u| < ρ := (Complex.abs_re_le_norm (z - (u : ℂ))).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
      rw [abs_lt] at h1; constructor <;> linarith [min_le_left (u - L_end) (R_end - u), min_le_right (u - L_end) (R_end - u)]
    have hHeq : EqOn (extendFrom QuantumZipper.H ψ) ψ (ball (u : ℂ) ρ ∩ QuantumZipper.H) := fun z hz =>
      extendFrom_eq (subset_closure hz.2)
        ((hψ_diff.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz.2)).tendsto.mono_left nhdsWithin_le_nhds)
    have hlimE : ∀ z ∈ ball (u : ℂ) ρ, z.im = 0 →
        ∃ v : ℝ, Tendsto ψ (𝓝[QuantumZipper.H] z) (𝓝 (v : ℂ)) ∧ extendFrom QuantumZipper.H ψ z = v := fun z hz hz0 => by
      have hze : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hz0])
      obtain ⟨v, hv⟩ := hIoo_lim z.re (hreal_in z hz); rw [hze] at hv
      exact ⟨v, hv, extendFrom_eq (by rw [InteractingSLE.closure_H]; exact hz0.symm.le) hv⟩
    have hc : ContinuousOn (extendFrom QuantumZipper.H ψ) (Hbar ∩ ball (u : ℂ) ρ) :=
      continuousOn_extendFrom (fun z hz => by rw [InteractingSLE.closure_H]; exact hz.1) fun z hz => by
        rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with hpos | h0
        · exact ⟨ψ z, (hψ_diff.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hpos)).tendsto.mono_left nhdsWithin_le_nhds⟩
        · obtain ⟨v, hv, -⟩ := hlimE z hz.2 h0.symm; exact ⟨v, hv⟩
    have hd : DifferentiableOn ℂ (extendFrom QuantumZipper.H ψ) (QuantumZipper.H ∩ ball (u : ℂ) ρ) := by
      rw [inter_comm]; exact (hψ_diff.mono inter_subset_right).congr hHeq
    have hreal : ∀ z ∈ ball (u : ℂ) ρ, z.im = 0 → (extendFrom QuantumZipper.H ψ z).im = 0 := fun z hz hz0 => by
      obtain ⟨v, -, hv⟩ := hlimE z hz hz0; rw [hv]; simp
    obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
    have hGψ : EqOn G ψ (ball (u : ℂ) ρ ∩ QuantumZipper.H) := fun z hz => (hGe ⟨hle _ hz.2, hz.1⟩).trans (hHeq hz)
    refine ⟨ρ, hρ, G, ⟨hμ_lift.1.mono inter_subset_right, fun z hz => hμ_lift.2 z hz.2⟩, hGd, hGψ,
      fun z hz hz0 => by rw [hGe ⟨hz0.symm.le, hz⟩]; exact hreal z hz hz0,
      (hψ_maps.mono_left inter_subset_right).congr hGψ.symm,
      (hψ_inj.mono inter_subset_right).congr hGψ.symm⟩
  -- **5. Anchor limit `μ → 0` at `ξ`, hence `μ → 0` at `0` by `N6_4.anchored_turn`!**
  have hanc_μ : Tendsto μ (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 0) := by
    have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (show (ξ : ℂ) ∈ Hbar by simp [Hbar]); rw [hland_ξ] at h1
    have hH : Tendsto (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝[QuantumZipper.H] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).1⟩
    have t1 : Tendsto (fun ζ => N37_3.logTerm V₁ (Q : ℝ) ζ) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 0) :=
      (InteractingSLE.Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hV₁ hQpos.le hvy').comp hH
    have t2 : Tendsto (fun ζ => q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 0) :=
      (show Tendsto q.arg (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 0) by
        have h := hq_of.2.2.2.2.2.2.2.2.2.2; rw [hq_s] at h; exact h y hy_ray).comp hH
    have hfy : f (y : ℂ) = ((f (y : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hf_real y hy_ray])
    have hw' : QuantumZipper.IsForwardSol V₂ (((f (y : ℂ)).re : ℝ) : ℂ) (T_t : ℝ) wy := by rw [← hfy]; exact hwy'
    have hchartH : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝[QuantumZipper.H] (((f (y : ℂ)).re : ℝ) : ℂ)) := by
      have hc1 : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 (f (y : ℂ))) :=
        (hf_cont (y : ℂ) (by simp [Hbar])).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => hle _ (hlive_H ζ hζ).1⟩)
      rw [hfy] at hc1
      exact tendsto_nhdsWithin_iff.2 ⟨hc1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).2.1⟩
    have t3 : Tendsto (fun ζ => N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ)) (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 0) := by
      refine ((InteractingSLE.Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hV₂ hTpos.le hw').comp hchartH).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      change (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im =
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (QuantumZipper.fwdMapInv V₂ (T_t : ℝ) (ψ ζ))).im
      rw [hψ_inv ζ hζ]
    simpa only [neg_zero, add_zero] using (t1.neg.add t2).add t3
  have hμ_0 : Tendsto μ (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 0) := by
    have h := N6_4.anchored_turn hreg hξ_in hanc_μ 0 h0_in
    simpa only [Complex.ofReal_zero] using h
  -- **6. `ψ → 0` at `0` by `Sec6.fresh_tip_fibre`!**
  have hψ_0 : Tendsto ψ (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝[QuantumZipper.H] 0) := by
    obtain ⟨x, hx⟩ := hIoo_lim 0 h0_in
    rw [Complex.ofReal_zero] at hx
    have hchart0 : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 (a.η T_t)) := by
      have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
      rw [htip1_eq] at h1
      have h2 := ((hpf.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hHb)).tendsto.mono_left
        nhdsWithin_le_nhds).comp (tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).1⟩)
      rwa [htips] at h2
    have hfib : Tendsto (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) ∘ ψ) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 (a.η T_t)) :=
      hchart0.congr' (eventually_nhdsWithin_of_forall fun ζ hζ => (hψ_fibre ζ hζ).symm)
    obtain ⟨-, hFc₂, -, -⟩ := hγ₂.fiber_hyps hV₂ hV₂0 hTpos.le
    have hlim2 : Tendsto (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) ∘ ψ) (𝓝[QuantumZipper.H] (0 : ℂ))
        (𝓝 (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) (x : ℂ))) :=
      ((hFc₂ _ (by simp [Hbar])).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hx, eventually_nhdsWithin_of_forall fun ζ hζ => hle _ (hψ_maps hζ)⟩)
    haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 0
    have hval : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) (x : ℂ) = γ₂ (T_t : ℝ) := by
      have h2 : γ₂ (T_t : ℝ) = a.η T_t := by rw [hG2 ⟨hTpos.le, le_rfl⟩]; simp
      rw [h2]; exact tendsto_nhds_unique hlim2 hfib
    have hγ2_eq : γ₂ (T_t : ℝ) = a.η T_t := by rw [hG2 ⟨hTpos.le, le_rfl⟩]; simp
    have hfresh2 : γ₂ (T_t : ℝ) ∉ γ₂ '' Ico 0 (T_t : ℝ) := by
      rintro ⟨u, hu, he⟩; rw [hG2 ⟨hu.1, hu.2.le⟩, hγ2_eq] at he
      exact hfresh ⟨u.toNNReal, Real.toNNReal_lt_iff_lt_coe hu.1 |>.2 hu.2, he⟩
    have hx0 : x = 0 := by
      refine InteractingSLE.Sec6.fresh_tip_fibre hγ₂ hV₂ hV₂0 hTpos (hγ2_eq.symm ▸ hHa) hfresh2 ?_
      rw [InteractingSLE.YuanSimpleApprox.trMap_zero_left hV₂0]; exact hval
    rw [hx0, Complex.ofReal_zero] at hx
    exact tendsto_nhdsWithin_iff.2 ⟨hx, eventually_nhdsWithin_of_forall fun ζ hζ => hψ_maps hζ⟩
  -- **7. Connect `ψ` and `μ` to `postPhys` / `postForward` of `(polyBankB v₀ q cs, polyBankA w₀ cs)`!**
  obtain ⟨r, hr, -, -, hcol, -⟩ :=
    N6_4.exists_int_collar hB N6_4.stdCap.inside.isOpen subset_rfl hp₀ hgb hWb hb0 hQ0 hQL htip
  obtain ⟨-, -, hZHb, -⟩ := N4_6PostPhys.zipChart_geom hgb hWb hb0 hQ0 hQL
  obtain ⟨-, -, hZHa, -⟩ := N4_6PostPhys.zipChart_geom hga hWa ha0 hT0 hTL
  have hWrb : Continuous b.toDrive.realDriver := hWb.comp continuous_real_toNNReal
  have hWra : Continuous a.toDrive.realDriver := hWa.comp continuous_real_toNNReal
  have eInv1 : QuantumZipper.fwdMapInv V₁ (Q : ℝ) = QuantumZipper.fwdMapInv b.toDrive.realDriver (Q : ℝ) :=
    InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hV₁ hWrb hQpos.le fun u hu => hE1 hu
  have eInv2 : QuantumZipper.fwdMapInv V₂ (T_t : ℝ) = QuantumZipper.fwdMapInv a.toDrive.realDriver (T_t : ℝ) :=
    InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hV₂ hWra hTpos.le fun u hu => hE2 hu
  have eLog1 (w : ℂ) : N37_3.logTerm b.toDrive.realDriver (Q : ℝ) w = N37_3.logTerm V₁ (Q : ℝ) w := by
    unfold N37_3.logTerm; rw [eInv1, InteractingSLE.Ito.logDerivFwd_congr_of_eqOn hE1 hQpos.le le_rfl]
  have eLog2 (w : ℂ) : N37_3.logTerm a.toDrive.realDriver (T_t : ℝ) w = N37_3.logTerm V₂ (T_t : ℝ) w := by
    unfold N37_3.logTerm; rw [eInv2, InteractingSLE.Ito.logDerivFwd_congr_of_eqOn hE2 hTpos.le le_rfl]
  have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ),
      N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z =
        N4_6PostPhys.postPhys N6_4.stdCap (polyBankA w₀ cs) a T_t (ψ z) ∧
      (polyBankA w₀ cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) -
          (polyBankB v₀ q cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) +
        (N37_3.logTerm a.toDrive.realDriver T_t
            (N4_6PostForward.postForward (polyBankA w₀ cs) a T_t
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z)) -
          N37_3.logTerm b.toDrive.realDriver Q
            (N4_6PostForward.postForward (polyBankB v₀ q cs) b Q
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z))) = μ z := by
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 hr)) self_mem_nhdsWithin] with z ⟨hz1, hzH⟩
    obtain ⟨-, hpcl, hpe⟩ := hcol z ⟨hz1, hle _ hzH⟩
    set pp := N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z
    have hu : b.unzip Q z = QuantumZipper.fwdMapInv V₁ (Q : ℝ) z := by rw [eInv1]; rfl
    have hB_pp : (polyBankB v₀ q cs).f (pt pp) = pt (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z) := by
      rw [hpe, hZHb z hzH, hu]
    have hpp_A : (polyBankA w₀ cs).f (pt pp) = q.chart ((polyBankB v₀ q cs).f (pt pp)) := by
      exact (pocketBank_physical (v := v₀) (A := polyBankA w₀ cs) hq_of hA
        (fun z hz => hmaps (by rwa [N6_4.points_stdCap] at hz)) hpcl).2.symm
    have hA_pp : (polyBankA w₀ cs).f (pt pp) = pt (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z)) := by
      rw [hpp_A, hB_pp]; exact (hf_pt _ (hle _ (hlive_H z hzH).1)).symm
    have hAz : (polyBankA w₀ cs).f (pt pp) = a.zipChart T_t (pt (ψ z)) := by
      rw [hA_pp, hZHa _ (hψ_maps hzH)]; change pt _ = pt (a.unzip T_t (ψ z))
      have : a.unzip T_t (ψ z) = QuantumZipper.fwdMapInv V₂ (T_t : ℝ) (ψ z) := by rw [eInv2]; rfl
      rw [this, hψ_inv z hzH]
    have e1 : N4_6PostPhys.postPhys N6_4.stdCap (polyBankA w₀ cs) a T_t (ψ z) = pp := by
      unfold N4_6PostPhys.postPhys; rw [← hAz, N4_6ClearArc.inverse_left hA hpcl]; rfl
    have hfB : N4_6PostForward.postForward (polyBankB v₀ q cs) b Q pp = z := by
      change QuantumZipper.fwdMap b.toDrive.realDriver Q (value ((polyBankB v₀ q cs).f (pt pp))) = z
      rw [hB_pp]; change QuantumZipper.fwdMap b.toDrive.realDriver Q (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z) = z
      rw [← InteractingSLE.Ito.fwdMap_congr_of_eqOn hE1]
      exact QuantumZipper.RS.fwdMap_fwdMapInv hV₁ hV₁0 hQpos.le hzH
    have hfA : N4_6PostForward.postForward (polyBankA w₀ cs) a T_t pp = ψ z := by
      change QuantumZipper.fwdMap a.toDrive.realDriver T_t (value ((polyBankA w₀ cs).f (pt pp))) = ψ z
      rw [hA_pp]; change QuantumZipper.fwdMap a.toDrive.realDriver T_t (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z)) = ψ z
      rw [← InteractingSLE.Ito.fwdMap_congr_of_eqOn hE2]
    have hloc_B : localCoord (InverseOn q.chart (closure half)) (ratPolyEval cs pp) = QuantumZipper.fwdMapInv V₁ (Q : ℝ) z := by
      change value ((polyBankB v₀ q cs).f (pt pp)) = _; rw [hB_pp]; rfl
    refine ⟨e1.symm, ?_⟩
    rw [hfA, hfB]
    change ratPolyArg cs pp - (ratPolyArg cs pp - q.arg (localCoord (InverseOn q.chart (closure half)) (ratPolyEval cs pp))) +
      (N37_3.logTerm a.toDrive.realDriver T_t (ψ z) - N37_3.logTerm b.toDrive.realDriver Q z) = μ z
    rw [hloc_B, eLog1, eLog2]; dsimp [μ]; ring
  exact ⟨ψ, hψ_0, hev.mono fun _ h => h.1, hμ_0.congr' (hev.mono fun _ h => h.2.symm)⟩

/-- A late piece of the second curve of a matched prefix is the image of a late piece of the
first one, and it can be chosen after any given earlier time. -/
theorem tail_above {X Y : Curve} {Φ : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hXK : X.trace ⊆ K) (hΦ : ContinuousOn Φ K) (hΦi : InjOn Φ K) (hX : X.Simple)
    (hY : Y.Simple) {t s r : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hr : 0 ≤ r) (hrs : r < s) (hpre : (X.part 0 t).map Φ = Y.part 0 s) :
    ∃ u r', 0 ≤ u ∧ u < t ∧ r ≤ r' ∧ r' < s ∧ Y.part r' s = (X.part u t).map Φ := by
  have hsub : ∀ {u : ℝ}, 0 ≤ u → u < t → (X.part u t).trace ⊆ K := fun hu hut =>
    (N6_4.part_trace_sub hu hut.le ht1).trans hXK
  have hend : Φ (X.run t) = Y.run s := by
    have e1 := congrArg Curve.finish hpre
    rw [(N6_4.map_simple_ends hK (hsub le_rfl ht) hΦ hΦi
      (N4_5B.simple_part hX le_rfl ht ht1)).2.2, N1_1J.part_finish, N1_1J.part_finish] at e1
    exact e1
  have hF : IsClosed (Y.run '' Icc 0 r) :=
    (isCompact_Icc.image (N17_2Window.continuous_run Y)).isClosed
  have hoff : Φ (X.run t) ∉ Y.run '' Icc 0 r := by
    rw [hend]
    rintro ⟨σ, hσ, he⟩
    have := hY ⟨hσ.1, hσ.2.trans (hrs.le.trans hs1)⟩ ⟨hs.le, hs1⟩ he
    linarith [hσ.2]
  have hg : ContinuousOn (fun τ => Φ (X.run τ)) (Icc 0 t) :=
    hΦ.comp (N17_2Window.continuous_run X).continuousOn fun τ hτ =>
      hXK ⟨τ, ⟨hτ.1, hτ.2.trans ht1⟩, rfl⟩
  have hev : ∀ᶠ τ in 𝓝[Icc 0 t] t, Φ (X.run τ) ∉ Y.run '' Icc 0 r :=
    (hg t ⟨ht.le, le_rfl⟩).eventually_mem (hF.isOpen_compl.mem_nhds hoff)
  rw [eventually_nhdsWithin_iff] at hev
  have h2 : ∀ᶠ τ in 𝓝[<] t, τ ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  obtain ⟨u, hu1, hu⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and h2).exists
  obtain ⟨r', hr'0, hr's, hpart⟩ :=
    N6_4.tail_of_prefix hK hXK hΦ hΦi hX hY ht ht1 hs hs1 hu.1.le hu.2 hpre
  have hstart : Y.run r' = Φ (X.run u) := by
    have e1 := congrArg Curve.start hpart
    rw [(N6_4.map_simple_ends hK (hsub hu.1.le hu.2) hΦ hΦi
      (N4_5B.simple_part hX hu.1.le hu.2 ht1)).2.1, N1_1J.part_start, N1_1J.part_start] at e1
    exact e1
  refine ⟨u, r', hu.1.le, hu.2, ?_, hr's, hpart⟩
  by_contra h; push_neg at h
  exact hu1 ⟨hu.1.le, hu.2.le⟩ ⟨r', ⟨hr'0, h.le⟩, hstart⟩

/-- Physical agreement of two arcs gives equal bank pieces. -/
theorem piece_of_physical {A B : BankView} {C : Cap} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {F : SphereMap}
    (hF : ContinuousOn F (B.neighborhood C))
    (hAB : EqOn A.f (F ∘ B.f) (closure (onSphere C.inside)))
    {c d : Curve} {u t r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1)
    (hd : d.run '' Icc r q ⊆ B.neighborhood C) (he : c.part u t = (d.part r q).map F) :
    A.piece C c u t = B.piece C d r q := by
  have hK : IsCompact (closure (onSphere C.inside)) := isClosed_closure.isCompact
  have hNB : IsCompact (B.neighborhood C) := hK.image_of_continuousOn hB.2.1
  have hNA : IsCompact (A.neighborhood C) := hK.image_of_continuousOn hA.2.1
  have htr : (d.part r q).trace ⊆ B.neighborhood C := by
    rw [N15_1.trace_part d hr hrq hq]; exact hd
  have hmt : MapsTo F (B.neighborhood C) (A.neighborhood C) := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, hAB hp⟩
  have hinv : ContinuousOn (InverseOn A.f (closure (onSphere C.inside))) (A.neighborhood C) :=
    N14_1.continuousOn_inverseOn hK hA.2.1 hA.2.2.1
  show (c.part u t).map (InverseOn A.f (closure (onSphere C.inside))) =
    (d.part r q).map (InverseOn B.f (closure (onSphere C.inside)))
  rw [he, N17_2Chart.map_map hNB hNA htr hF hmt hinv]
  refine N17_2Chart.map_congr htr ?_
  rintro _ ⟨p, hp, rfl⟩
  show InverseOn A.f _ (F (B.f p)) = InverseOn B.f _ (B.f p)
  rw [show F (B.f p) = A.f p from (hAB hp).symm, N6_4.inverseOn_self hp hA.2.2.1,
    N6_4.inverseOn_self hp hB.2.2.1]

/-- **Deterministic random-chart prefix continuation on a fixed `.right` pocket `q`**:
for ANY fixed pocket `q` (`q.ofChord U`, `q.side = .right`, `q.base = Side.right.physicalRay`),
given `FixedPolySamples` on `(a, h)` (word `w₀`) and `PocketPolySamples` on `(b, q.inPocket k h)` (word `v₀`),
if `b.path` and `a.path` are simple, start at `0`, avoid nonzero marks of `v₀` on `Ioi 0`, and share
some proper initial prefix `(b.path.part 0 t₀).map q.chart = a.path.part 0 s₀` (`t₀, s₀ ∈ Ioo 0 1`),
then EITHER `b.path.map q.chart = a.path` (when both finish at corresponding ends and never stop early
on `Iio 0`), OR there is a maximal agreeing pair `(t*, s*) ∈ Ioo 0 1 × Ioo 0 1` where
`b.path.run t* ∈ Side.left.physicalRay` and `a.path.run s* = q.chart (b.path.run t*)`! -/
theorem pocket_prefix_continue {sd : Side} {k : ℝ} {w₀ v₀ : Word} {U : Curve} {q : Pocket}
    {a b : Stage} {h : HField}
    (hw₀ : w₀.ready) (hv₀ : v₀.ready)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray)
    (hq_of : q.ofChord U) (hq_s : q.side = sd) (hq_b : q.base = sd.physicalRay)
    (hmk : ∀ x ∈ sd.ray, x ∉ v₀.marks ↔ q.atReal x ∉ w₀.marks)
    (hcum : ∀ x ∈ sd.ray, v₀.cum sd |x| = w₀.cum sd |q.atReal x|)
    (hcum_gt : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sd.ray, a.path.run s = realPt z → -2 < w₀.cum sd |z|)
    {G_int : N4_6ReceiverSample.ReferenceGraphs}
    {G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs}
    {D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i}
    {R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1)}
    {D_real : ∀ qr : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) i}
    {R_real : ∀ qr : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) w₀ i (D_real qr i.1)}
    {D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i}
    {R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1)}
    {D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i}
    {R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1)}
    (hsa : FixedPolySamples k w₀ sd G_int G_real D_poly R_poly D_real R_real a h)
    (hsb : PocketPolySamples k w₀ v₀ sd q G_int G_real D_polyB R_polyB D_realB R_realB b (q.inPocket k h))
    (ha_s : a.path.Simple) (hb_s : b.path.Simple)
    (ha_tr : a.path.trace ⊆ closure half) (hb_tr : b.path.trace ⊆ closure half)
    (ha_0 : a.path.start = pt 0) (hb_0 : b.path.start = pt 0)
    (hb_mk : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, q.chart (b.path.run t) = a.path.run s →
      ∀ x ∈ v₀.marks, x ∈ sd.ray → b.path.run t ≠ realPt x)
    (hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t₀).map q.chart = a.path.part 0 s₀) :
    (b.path.map q.chart = a.path) ∨
    (∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1,
      (b.path.part 0 t).map q.chart = a.path.part 0 s ∧
      b.path.run t ∈ sd.opp.physicalRay ∧ a.path.run s = q.chart (b.path.run t)) ∨
    (∃ s ∈ Ioo (0 : ℝ) 1, b.path.map q.chart = a.path.part 0 s ∧ q.chart b.path.finish = a.path.run s) ∨
    (∃ t ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t).map q.chart = a.path ∧ q.chart (b.path.run t) = a.path.finish) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hq_0 : q.chart (pt 0) = pt 0 := (free_ends (hq_s ▸ hUopp) hUs hUh hq_of hq_s).1
  have hq_1 : q.chart pole = pole := (free_ends (hq_s ▸ hUopp) hUs hUh hq_of hq_s).2
  have hpf := N4_5J.pocket_facts hq_of
  have hbase_eq : q.chart '' sd.physicalRay = sd.physicalRay := by
    have hb := hq_b; unfold Pocket.base bank at hb; rwa [hq_s] at hb
  obtain ⟨φ, hφm, -, hφs, hφ0, hφ1, hrun_φ, hpart_φ⟩ :=
    N6_4.exists_map_clock hK hb_tr hq_pc hq_pi (N6_4.not_subsingleton_of_simple hb_s)
  obtain ⟨hmap_s, hmap_0, hmap_1⟩ := N6_4.map_simple_ends hK hb_tr hq_pc hq_pi hb_s
  let J := Icc (0 : ℝ) 1
  have hcont_c : ∀ f : Curve, Continuous (fun t : ℝ => f.part 0 t) := fun f => by
    have h1 : Continuous (fun t : ℝ => Curve.ofRaw (CurveMeas.partOf f.rep 0 t)) :=
      CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    simpa only [← CurveMeas.part_eq_partOf] using h1
  let X := b.path.map q.chart
  let E' : Set (ℝ × ℝ) := {p | p.1 ∈ J ∧ p.2 ∈ J ∧ X.part 0 p.1 = a.path.part 0 p.2}
  have hE'_c : IsCompact E' := by
    have h1 : E' = (J ×ˢ J) ∩ {p | X.part 0 p.1 = a.path.part 0 p.2} := by
      ext p; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [h1]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq ((hcont_c X).comp continuous_fst) ((hcont_c a.path).comp continuous_snd))
  obtain ⟨t₀, ht₀, s₀, hs₀, hpre₀⟩ := hstart
  let u₀ : unitInterval := ⟨t₀, Ioo_subset_Icc_self ht₀⟩
  have hu₀_mem : ((φ u₀ : ℝ), s₀) ∈ E' := by
    refine ⟨(φ u₀).2, Ioo_subset_Icc_self hs₀, ?_⟩
    rw [← hpart_φ u₀]; exact hpre₀
  obtain ⟨⟨u_m, s_m⟩, ⟨hu_m, hs_m, hpre_m⟩, hmax⟩ := hE'_c.exists_isMaxOn ⟨_, hu₀_mem⟩ continuous_fst.continuousOn
  obtain ⟨t_m_I, ht_m_eq⟩ := hφs ⟨u_m, hu_m⟩
  set t_m : ℝ := (t_m_I : ℝ) with ht_m_def
  have hφtm : (φ t_m_I : ℝ) = u_m := congrArg Subtype.val ht_m_eq
  have hφpos : ∀ v : unitInterval, (0 : ℝ) < v → (0 : ℝ) < φ v := fun v hv => by
    have h := hφm (show (0 : unitInterval) < v from hv)
    rw [hφ0] at h; exact h
  have hpre_tm : (b.path.part 0 t_m).map q.chart = a.path.part 0 s_m := by
    rw [hpart_φ t_m_I, ht_m_eq]; exact hpre_m
  have ht_m0 : 0 < t_m := by
    have h1 : (φ u₀ : ℝ) ≤ u_m := hmax hu₀_mem
    have h2 : (0 : ℝ) < φ u₀ := hφpos u₀ ht₀.1
    have h3 : (0 : ℝ) < φ t_m_I := by rw [hφtm]; exact h2.trans_le h1
    by_contra hle; push_neg at hle
    have h0 : t_m_I = 0 := Subtype.ext (le_antisymm hle t_m_I.2.1)
    rw [h0, hφ0] at h3; exact lt_irrefl (0 : ℝ) h3
  have hend_m : q.chart (b.path.run t_m) = a.path.run s_m := by
    have h1 := congrArg Curve.finish hpre_m
    rw [N1_1J.part_finish, N1_1J.part_finish] at h1
    change X.run u_m = a.path.run s_m at h1
    rw [← hφtm] at h1
    exact (hrun_φ t_m_I).symm.trans h1
  have hs_m0 : 0 < s_m := by
    by_contra hle; push_neg at hle
    have h0 : s_m = 0 := le_antisymm hle hs_m.1
    rw [h0] at hend_m
    have hbeq : b.path.run t_m = pt 0 := hq_pi (hb_tr ⟨t_m, t_m_I.2, rfl⟩) N6_6.pt_zero_mem_closure_half
      (hend_m.trans (ha_0.trans hq_0.symm))
    exact ht_m0.ne' (hb_s t_m_I.2 unitInterval.zero_mem (hbeq.trans hb_0.symm))
  -- Check boundary cases `t_m = 1` or `s_m = 1`!
  by_cases htm1 : t_m = 1
  · by_cases hsm1 : s_m = 1
    · left
      have h1 : u_m = 1 := by
        have ht1 : t_m_I = 1 := Subtype.ext htm1
        have := congrArg Subtype.val ht_m_eq; rw [ht1, hφ1] at this; exact this.symm
      rw [h1, hsm1, N1_1.part_zero_one, N1_1.part_zero_one] at hpre_m
      exact hpre_m
    · right; right; left
      refine ⟨s_m, ⟨hs_m0, lt_of_le_of_ne hs_m.2 hsm1⟩, ?_, ?_⟩
      swap
      · exact (congrArg q.chart (show b.path.finish = b.path.run t_m by rw [htm1]; rfl)).trans hend_m
      rw [htm1, N1_1.part_zero_one] at hpre_tm; exact hpre_tm
  by_cases hsm1 : s_m = 1
  · right; right; right
    refine ⟨t_m, ⟨ht_m0, lt_of_le_of_ne t_m_I.2.2 htm1⟩, ?_, ?_⟩
    swap
    · exact hend_m.trans (show a.path.run s_m = a.path.finish by rw [hsm1]; rfl)
    rw [hsm1, N1_1.part_zero_one] at hpre_tm; exact hpre_tm
  -- Check if `b.path` already hit `sd.opp.physicalRay` at some earlier time `t' ∈ Ioo 0 t_m`!
  have ht_Ioo : t_m ∈ Ioo (0 : ℝ) 1 := ⟨ht_m0, lt_of_le_of_ne t_m_I.2.2 htm1⟩
  have hs_Ioo : s_m ∈ Ioo (0 : ℝ) 1 := ⟨hs_m0, lt_of_le_of_ne hs_m.2 hsm1⟩
  by_cases hhit_early : ∃ t' ∈ Ioo (0 : ℝ) t_m, b.path.run t' ∈ sd.opp.physicalRay
  · right; left
    obtain ⟨t', ht', ht'L⟩ := hhit_early
    have ht'_Ioo : t' ∈ Ioo (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans ht_Ioo.2⟩
    let t'I : unitInterval := ⟨t', Ioo_subset_Icc_self ht'_Ioo⟩
    have hφ_lt : (φ t'I : ℝ) < u_m := by rw [← hφtm]; exact hφm (show t'I < t_m_I from ht'.2)
    have hφ_pos : (0 : ℝ) < φ t'I := hφpos t'I ht'.1
    obtain ⟨s', hs'0, hs'lt, hs'_eq⟩ := N6_4.tail_of_prefix hK hb_tr hq_pc hq_pi hb_s ha_s
      ht_Ioo.1 ht_Ioo.2.le hs_Ioo.1 hs_Ioo.2.le ht'.1.le ht'.2 hpre_tm
    -- Wait: `tail_of_prefix` gives `a.path.part s' s_m = (b.path.part t' t_m).map q.chart`!
    -- From `a.path.part s' s_m = (b.path.part t' t_m).map q.chart` and `a.path.part 0 s_m = (b.path.part 0 t_m).map q.chart`,
    -- `a.path.part 0 s' = (b.path.part 0 t').map q.chart` (exact complement of simple curves with same start & split point)!
    have hend_t' : q.chart (b.path.run t') = a.path.run s' := by
      have h1 := congrArg Curve.start hs'_eq
      rw [N1_1J.part_start, (N6_4.map_simple_ends hK ((N6_4.part_trace_sub ht'.1.le ht'.2.le ht_Ioo.2.le).trans hb_tr)
        hq_pc hq_pi (N4_5B.simple_part hb_s ht'.1.le ht'.2 ht_Ioo.2.le)).2.1, N1_1J.part_start] at h1
      exact h1.symm
    have hs'_pos : 0 < s' := by
      by_contra hle; push_neg at hle
      have h0 : s' = 0 := le_antisymm hle hs'0
      rw [h0] at hend_t'
      have hbeq : b.path.run t' = pt 0 := hq_pi (hb_tr ⟨t', Ioo_subset_Icc_self ht'_Ioo, rfl⟩)
        N6_6.pt_zero_mem_closure_half (hend_t'.trans (ha_0.trans hq_0.symm))
      exact ht'.1.ne' (hb_s (Ioo_subset_Icc_self ht'_Ioo) unitInterval.zero_mem (hbeq.trans hb_0.symm))
    have hpre_t' : (b.path.part 0 t').map q.chart = a.path.part 0 s' := by
      have htr_eq_sub : ((b.path.part 0 t').map q.chart).trace = (a.path.part 0 s').trace := by
        have hbt'_K : (b.path.part 0 t').trace ⊆ closure half := (N6_4.part_trace_sub le_rfl ht'.1.le ht'_Ioo.2.le).trans hb_tr
        have hbt_K : (b.path.part 0 t_m).trace ⊆ closure half := (N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le).trans hb_tr
        have htr_all : q.chart '' (b.path.run '' Icc 0 t_m) = a.path.run '' Icc 0 s_m := by
          have := congrArg Curve.trace hpre_tm
          rwa [N4_1.trace_map_compact hK hbt_K hq_pc, N15_1.trace_part b.path le_rfl ht_Ioo.1.le ht_Ioo.2.le,
            N15_1.trace_part a.path le_rfl hs_Ioo.1.le hs_Ioo.2.le] at this
        have htr_tail : q.chart '' (b.path.run '' Icc t' t_m) = a.path.run '' Icc s' s_m := by
          have := congrArg Curve.trace hs'_eq
          rw [N4_1.trace_map_compact hK ((N6_4.part_trace_sub ht'.1.le ht'.2.le ht_Ioo.2.le).trans hb_tr) hq_pc,
            N15_1.trace_part b.path ht'.1.le ht'.2.le ht_Ioo.2.le,
            N15_1.trace_part a.path hs'0 hs'lt.le hs_Ioo.2.le] at this
          exact this.symm
        rw [N4_1.trace_map_compact hK hbt'_K hq_pc, N15_1.trace_part b.path le_rfl ht'.1.le ht'_Ioo.2.le,
          N15_1.trace_part a.path le_rfl hs'_pos.le (hs'lt.trans hs_Ioo.2).le]
        ext y; constructor
        · rintro ⟨_, ⟨τ', hτ', rfl⟩, rfl⟩
          have hm : q.chart (b.path.run τ') ∈ a.path.run '' Icc 0 s_m :=
            htr_all ▸ ⟨_, ⟨τ', ⟨hτ'.1, hτ'.2.trans ht'.2.le⟩, rfl⟩, rfl⟩
          obtain ⟨σ', hσ', hσeq⟩ := hm
          refine ⟨σ', ⟨hσ'.1, ?_⟩, hσeq⟩
          by_contra hgt; push_neg at hgt
          have hmt : a.path.run σ' ∈ q.chart '' (b.path.run '' Icc t' t_m) := htr_tail.symm ▸ ⟨σ', ⟨hgt.le, hσ'.2⟩, rfl⟩
          obtain ⟨_, ⟨τ'', hτ'', rfl⟩, hτeq⟩ := hmt
          have heqτ : τ'' = τ' := hb_s ⟨ht'.1.le.trans hτ''.1, hτ''.2.trans ht_Ioo.2.le⟩
            ⟨hτ'.1, hτ'.2.trans ht'_Ioo.2.le⟩ (hq_pi (hb_tr ⟨τ'', ⟨ht'.1.le.trans hτ''.1, hτ''.2.trans ht_Ioo.2.le⟩, rfl⟩)
              (hb_tr ⟨τ', ⟨hτ'.1, hτ'.2.trans ht'_Ioo.2.le⟩, rfl⟩) (hτeq.trans hσeq))
          have h1 : τ' = t' := le_antisymm hτ'.2 (heqτ ▸ hτ''.1)
          rw [h1, hend_t'] at hσeq
          exact hgt.ne' (ha_s ⟨hσ'.1, hσ'.2.trans hs_Ioo.2.le⟩ ⟨hs'0, (hs'lt.trans hs_Ioo.2).le⟩ hσeq)
        · rintro ⟨σ', hσ', rfl⟩
          have hm : a.path.run σ' ∈ q.chart '' (b.path.run '' Icc 0 t_m) :=
            htr_all.symm ▸ ⟨σ', ⟨hσ'.1, hσ'.2.trans hs'lt.le⟩, rfl⟩
          obtain ⟨_, ⟨τ', hτ', rfl⟩, hτeq⟩ := hm
          refine ⟨b.path.run τ', ⟨τ', ⟨hτ'.1, ?_⟩, rfl⟩, hτeq⟩
          by_contra hgt; push_neg at hgt
          have hmt : q.chart (b.path.run τ') ∈ a.path.run '' Icc s' s_m := htr_tail ▸ ⟨_, ⟨τ', ⟨hgt.le, hτ'.2⟩, rfl⟩, rfl⟩
          obtain ⟨σ'', hσ'', hσeq⟩ := hmt
          have heqσ : σ'' = σ' := ha_s ⟨hs'0.trans hσ''.1, hσ''.2.trans hs_Ioo.2.le⟩
            ⟨hσ'.1, hσ'.2.trans (hs'lt.trans hs_Ioo.2).le⟩ (hσeq.trans hτeq)
          have h1 : σ' = s' := le_antisymm hσ'.2 (heqσ ▸ hσ''.1)
          rw [h1, ← hend_t'] at hτeq
          exact hgt.ne' (hb_s ⟨hτ'.1, hτ'.2.trans ht_Ioo.2.le⟩ (Ioo_subset_Icc_self ht'_Ioo)
            (hq_pi (hb_tr ⟨τ', ⟨hτ'.1, hτ'.2.trans ht_Ioo.2.le⟩, rfl⟩) (hb_tr ⟨t', Ioo_subset_Icc_self ht'_Ioo, rfl⟩) hτeq))
      have hms := N6_4.map_simple_ends hK ((N6_4.part_trace_sub le_rfl ht'.1.le ht'_Ioo.2.le).trans hb_tr)
        hq_pc hq_pi (N4_5B.simple_part hb_s le_rfl ht'.1 ht'_Ioo.2.le)
      exact N6_4.eq_of_trace hms.1 (N4_5B.simple_part ha_s le_rfl hs'_pos (hs'lt.trans hs_Ioo.2).le)
        htr_eq_sub (by rw [hms.2.1, N1_1J.part_start, N1_1J.part_start]; change q.chart b.path.start = a.path.start; rw [hb_0, ha_0, hq_0])
        (by rw [hms.2.2, N1_1J.part_finish, N1_1J.part_finish]; exact hend_t')
    exact ⟨t', ht'_Ioo, s', ⟨hs'_pos, hs'lt.trans hs_Ioo.2⟩, hpre_t', ht'L, hend_t'.symm⟩
  push_neg at hhit_early
  -- Since `t_m < 1`, `b.path.run t_m = pt z` for some `z ∈ Hbar`!
  have hLb := N4_6PrefixGeom.clock_raw_pos_alive hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1
  have hLa := N4_6PrefixGeom.clock_raw_pos_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1
  obtain ⟨τ, hτL, hτc, hτr⟩ := N4_6LandingDensity.exists_alive_time_of_run hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 ⟨ht_Ioo.1.le, ht_Ioo.2⟩
  obtain ⟨σ, hσL, hσc, hσr⟩ := N4_6LandingDensity.exists_alive_time_of_run hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 ⟨hs_Ioo.1.le, hs_Ioo.2⟩
  have hbt_Hbar : 0 ≤ (b.η τ).im := N1_1.mem_closure_half (hτr ▸ hb_tr ⟨t_m, t_m_I.2, rfl⟩)
  -- Helper: any extension `(d, e)` past `(t_m, s_m)` contradicts maximality of `u_m = φ t_m_I`!
  have hno_ext : ∀ d e : ℝ, t_m < d → d ≤ 1 → s_m < e → e ≤ 1 → (b.path.part 0 d).map q.chart = a.path.part 0 e → False := by
    intro d e hd hd1 he he1 hde
    let dI : unitInterval := ⟨d, (ht_Ioo.1.trans hd).le, hd1⟩
    have hlt : t_m_I < dI := hd
    have hφlt : u_m < (φ dI : ℝ) := by rw [← hφtm]; exact hφm hlt
    have hmem : ((φ dI : ℝ), e) ∈ E' := ⟨(φ dI).2, ⟨(hs_Ioo.1.trans he).le, he1⟩, by rw [← hpart_φ dI]; exact hde⟩
    exact not_lt.2 (hmax hmem) hφlt
  rcases hbt_Hbar.lt_or_eq with him_pos | him_zero
  · -- **CASE 1: Interior tip `b.η τ ∈ H`!**
    exfalso
    have hz0_dom : localCoord q.chart (b.η τ) ∈ points q.dom := by
      rw [← hpf.2.2.2.1]; exact ⟨b.η τ, him_pos, rfl⟩
    have hq_bt : q.chart (b.path.run t_m) = pt (localCoord q.chart (b.η τ)) := by
      rw [hτr]
      have hne : q.chart (pt (b.η τ)) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨b.η τ, him_pos, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      exact (N17_2Chart.pt_value hne).symm
    obtain ⟨cs, hP_inj, hP_maps, hP_mono, hP_real, hP_deriv, ⟨p₀, hp₀_hd, hp₀_eq⟩⟩ :=
      exists_ratPoly_bank hq_of hq_s (N4_1.marks_finite w₀) hz0_dom
    have hA_g := polyBankA_good hw₀ hP_inj (fun z hz => (N4_5ZR.pocket_sub_offTr hq_of (hP_maps hz)).1) hP_mono hP_real hP_deriv
    have hB_g := polyBankB_good hw₀ hv₀ hq_of hq_s hq_b hq_1 hmk hcum hP_inj hP_maps hP_mono hP_real hP_deriv
    let csI : GoodPolyIndex w₀ sd := ⟨cs, _, hA_g⟩
    have hB_g' : (polyBankB v₀ q csI.1).good N6_4.stdCap (polyBankVal w₀ sd csI.1) sd := hB_g
    have hA_g' : (polyBankA w₀ csI.1).good N6_4.stdCap (polyBankVal w₀ sd csI.1) sd := hA_g
    have hfield_eq : (polyBankB v₀ q csI.1).read N6_4.stdCap k (q.inPocket k h) =
        (polyBankA w₀ csI.1).read N6_4.stdCap k h :=
      polyBank_read_eq hq_of hA_g hP_maps k h
    have hP_maps' : MapsTo (localCoord (polyBankA w₀ cs).f) (points N6_4.stdCap.inside)
        (points q.dom) := fun z hz => hP_maps (by rwa [N6_4.points_stdCap] at hz)
    have hphysP : ∀ p ∈ closure (onSphere N6_4.stdCap.inside),
        (polyBankB v₀ q csI.1).f p ∈ closure half ∧
          q.chart ((polyBankB v₀ q csI.1).f p) = (polyBankA w₀ csI.1).f p := fun p hp =>
      pocketBank_physical (v := v₀) (A := polyBankA w₀ cs) hq_of hA_g hP_maps' hp
    have hp₀_in : p₀ ∈ points N6_4.stdCap.inside := by rw [N6_4.points_stdCap]; exact hp₀_hd
    have htip_B : pt (b.η τ) = (polyBankB v₀ q csI.1).f (pt p₀) := by
      have hne : q.chart (pt (b.η τ)) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨b.η τ, him_pos, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hq_eq : q.chart (pt (b.η τ)) = pt (ratPolyEval cs p₀) := by rw [hp₀_eq]; exact (N17_2Chart.pt_value hne).symm
      change pt (b.η τ) = InverseOn q.chart (closure half) (pt (ratPolyEval cs p₀))
      rw [← hq_eq, N6_6Branch.inverse_at hq_of (subset_closure ⟨b.η τ, him_pos, rfl⟩)]
    have htip_A : pt (a.η σ) = (polyBankA w₀ csI.1).f (pt p₀) := by
      rw [← hσr, ← hend_m, hq_bt, ← hp₀_eq]; rfl
    have hτ0 : 0 < τ := pos_iff_ne_zero.2 fun h0 => by
      have h1 : (b.η τ).im = 0 := by rw [h0, hsb.1.1.1]; simp
      linarith
    have hseg : (b.segment τ).map q.chart = a.segment σ := by
      rw [N4_6PrefixGeom.segment_eq_part_alive hsb.1 hLb τ, N4_6PrefixGeom.segment_eq_part_alive hsa.1 hLa σ, hτc, hσc]
      exact hpre_tm
    -- Choose rational disk window `j` around `p₀` and fresh cut `Q ≤ τ` on `b` (exact `N6_4.int_extend` steps)!
    obtain ⟨r₀, hr₀, hr₀C⟩ := Metric.isOpen_iff.1 N6_4.stdCap.inside.isOpen p₀ hp₀_in
    obtain ⟨rw_q, hrw1, hrw2⟩ := exists_rat_btwn (show r₀ / 4 < r₀ / 2 by linarith)
    obtain ⟨cw₁, cw₂, hcw⟩ := InteractingSLE.WangWu.exists_ratPt_dist_lt p₀ (show (0 : ℝ) < r₀ / 4 by positivity)
    have hrw0 : (0 : ℚ) < rw_q := by exact_mod_cast (show (0 : ℝ) < rw_q by linarith)
    have hwin : N6_4.ratDisk ((cw₁, cw₂), rw_q) ⊆ points N6_4.stdCap.inside := fun z hz => hr₀C (by
      rw [Metric.mem_ball]; have h1 : dist z (InteractingSLE.WangWu.ratPt cw₁ cw₂) < rw_q := hz
      linarith [dist_triangle z (InteractingSLE.WangWu.ratPt cw₁ cw₂) p₀])
    let j : N6_4.IntWindowIndex N6_4.stdCap := ⟨((cw₁, cw₂), rw_q), hrw0, hwin⟩
    have hpj : p₀ ∈ N6_4.ratDisk j.1 := by show dist p₀ _ < _; rw [dist_comm]; linarith
    obtain ⟨cE, rE, hrE, hpE, hEsub, Q, hQτ, hQ0, hQL, hQseg, ⟨p₁, hp₁E, hQtip⟩, hobsB'⟩ :=
      N6_4.exists_int_fresh_cut hB_g' hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.2.1 hτ0 hτL hp₀_in htip_B
        (N6_4.ratDisk_open j.1) hpj
    have hEC : closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆ points N6_4.stdCap.inside := fun z hz => (hEsub hz).2
    have hEj : closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆ N6_4.ratDisk j.1 := fun z hz => (hEsub hz).1
    have hp₁C : p₁ ∈ points N6_4.stdCap.inside := hEC hp₁E
    have hHb : b.η Q ∈ H := by
      have h1 : (polyBankB v₀ q csI.1).f (pt p₁) ∈ half := hB_g'.2.2.2.1 ⟨p₁, hp₁C, rfl⟩
      rw [← hQtip] at h1; obtain ⟨u, hu, he⟩ := h1; rwa [← OnePoint.coe_injective he]
    have hQtr : (b.segment Q).trace ⊆ (b.segment τ).trace := by
      rw [N4_6PrefixGeom.trace_segment_generated hsb.1, N4_6PrefixGeom.trace_segment_generated hsb.1]
      exact image_mono (image_mono (Icc_subset_Icc_right hQτ))
    have hQne : ¬ (b.segment Q).trace.Subsingleton := fun hs => by
      have h1 : pt (b.η 0) ∈ (b.segment Q).trace := by
        rw [N4_6PrefixGeom.trace_segment_generated hsb.1]; exact ⟨_, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, rfl⟩
      have h2 : pt (b.η Q) ∈ (b.segment Q).trace := by
        rw [N4_6PrefixGeom.trace_segment_generated hsb.1]; exact ⟨_, ⟨Q, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩
      have h3 := OnePoint.coe_injective (hs h1 h2)
      have h4 : (0 : ℝ) < (b.η Q).im := hHb; rw [← h3, hsb.1.1.1] at h4; simp at h4
    have hne_τ : ¬ (b.segment τ).trace.Subsingleton := fun hs => hQne (hs.anti hQtr)
    have hEcl : (fun z : ℂ => pt z) '' closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆
        closure (onSphere N6_4.stdCap.inside) := by rintro _ ⟨z, hz, rfl⟩; exact subset_closure ⟨z, hEC hz, rfl⟩
    have hFc : IsClosed ((polyBankB v₀ q csI.1).f '' (pt '' closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ))) :=
      (((isCompact_closedBall _ _).image OnePoint.continuous_coe).image_of_continuousOn (hB_g'.2.1.mono hEcl)).isClosed
    have hFK : (polyBankB v₀ q csI.1).f '' (pt '' closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ)) ⊆ closure half := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact subset_closure (hB_g'.2.2.2.1 ⟨z, hEC hz, rfl⟩)
    have hτK : (b.segment τ).trace ⊆ closure half := by
      rw [N4_6PrefixGeom.segment_eq_part_alive hsb.1 hLb τ]
      exact (N6_4.part_trace_sub le_rfl (StrongMarkov.cl_mem b τ).1 (StrongMarkov.cl_mem b τ).2).trans hb_tr
    have hτF : pt (b.η τ) ∈ (polyBankB v₀ q csI.1).f '' (pt '' closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ)) := by
      rw [htip_B]; exact ⟨pt p₀, ⟨p₀, hpE, rfl⟩, rfl⟩
    obtain ⟨T_t, hTσ, hTL, hTseg, hsegQ, hTtip⟩ :=
      N6_4.exists_matched_cut hK hq_pc hq_pi hsb.1 hsb.2.1 hsb.2.2.1 hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.2.1
        hτL hσL hτK hseg hFc hFK hτF hQτ hQseg hQne
    have hq_BA : ∀ z ∈ points N6_4.stdCap.inside, q.chart ((polyBankB v₀ q csI.1).f (pt z)) = (polyBankA w₀ csI.1).f (pt z) := by
      exact fun z hz => (hphysP _ (subset_closure ⟨z, hz, rfl⟩)).2
    have hBF : q.chart '' ((polyBankB v₀ q csI.1).f '' (pt '' closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ))) =
        (polyBankA w₀ csI.1).f '' (pt '' closedBall (InteractingSLE.WangWu.ratPt cE.1 cE.2) (rE : ℝ)) := by
      rw [image_image]; refine image_congr fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := hy; exact hq_BA z (hEC hz)
    have hAt : pt (a.η T_t) = (polyBankA w₀ csI.1).f (pt p₁) := hTtip.trans ((congrArg q.chart hQtip).trans (hq_BA p₁ hp₁C))
    have hHa : a.η T_t ∈ H := by
      have h1 : (polyBankA w₀ csI.1).f (pt p₁) ∈ half := hA_g'.2.2.2.1 ⟨p₁, hp₁C, rfl⟩
      rw [← hAt] at h1; obtain ⟨u, hu, he⟩ := h1; rwa [← OnePoint.coe_injective he]
    have hT0 : 0 < T_t := pos_iff_ne_zero.2 fun h0 => by
      have h1 : (a.η T_t).im = 0 := by rw [h0, hsa.1.1.1]; simp
      have h2 : 0 < (a.η T_t).im := hHa
      linarith
    let jS : N6_4.IntStopIndex N6_4.stdCap := ⟨(cE, rE), hrE, hEC⟩
    have hhitB : b.path ∈ (N6_4.intStop N6_4.stdCap (polyBankB v₀ q csI.1) jS).hits :=
      not_disjoint_iff.2 ⟨_, mem_image_of_mem b.path.run (StrongMarkov.cl_mem b Q), by
        rw [N4_6ClockAlive.run_cl_eq hsb.1 hLb, hQtip]; exact ⟨pt p₁, ⟨p₁, hp₁E, rfl⟩, rfl⟩⟩
    obtain ⟨Kb, b', hKb⟩ := (hsb.2.2.2.2.2.2.1 csI hB_g').2.2.2.2.2.2 jS Q hQ0 hQL hhitB hQseg
    have hhitA : a.path ∈ (N6_4.intStop N6_4.stdCap (polyBankA w₀ csI.1) jS).hits :=
      not_disjoint_iff.2 ⟨_, mem_image_of_mem a.path.run (StrongMarkov.cl_mem a T_t), by
        rw [N4_6ClockAlive.run_cl_eq hsa.1 hLa, hAt]; exact ⟨pt p₁, ⟨p₁, hp₁E, rfl⟩, rfl⟩⟩
    obtain ⟨Ja, a', hJa⟩ := (hsa.2.2.2.2.2.2.1 csI).2.2.2.2.2.2 jS T_t hT0 hTL hhitA (by
      show a.segment T_t = a.path.through _; rw [hTseg, hBF])
    -- Build `TwoChart` on `q.chart` with `D = H`, `J = Ioi 0`!
    -- Live positive anchor `y > 0` for `b` at `Q` and `q.atReal y > 0` for `a` at `T_t`:
    have htrT : (a.segment T_t).trace = q.chart '' (b.segment Q).trace := by
      rw [← hsegQ]; exact N6_4.trace_map_of_injOn hK (hQtr.trans hτK) hq_pc hq_pi hQne
    have hpast : ∀ z ∈ N6_4.ratDisk j.1, (polyBankB v₀ q csI.1).f (pt z) ∈ (b.segment Q).trace ↔
        (polyBankA w₀ csI.1).f (pt z) ∈ (a.segment T_t).trace := fun z hz => by
      rw [htrT, ← hq_BA z (hwin hz)]
      exact (hq_pi.mem_image_iff (hQtr.trans hτK) (subset_closure (hB_g'.2.2.2.1 ⟨z, hwin hz, rfl⟩))).symm
    -- Pick `y > 0` strictly above `max (sup_{u ≤ Q} ‖b.η u‖) (q.atReal⁻¹ (sup_{u ≤ T_t} ‖a.η u‖))` so both are live!
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) Q) (N2_5.continuous_eta_of_generated hsb.1).continuousOn
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T_t) (N2_5.continuous_eta_of_generated hsa.1).continuousOn
    have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 ⟨le_rfl, bot_le⟩)
    have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0 ⟨le_rfl, bot_le⟩)
    have hbase_surj : ∃ y ∈ sd.ray, B₁ + 1 < |y| ∧ B₂ + 1 < |q.atReal y| := by
      have hq_mono_r : StrictMonoOn q.atReal sd.ray := fun y₁ hy₁ y₂ hy₂ hlt => by
        have h1 := N5_3.pocket_atReal_strictMono hq_of; rw [hq_s] at h1; exact h1 hy₁ hy₂ hlt
      cases sd with
      | right =>
        have hm : realPt (max (q.atReal (B₁ + 2)) (B₂ + 2)) ∈ Side.right.physicalRay :=
          ⟨_, show 0 < (1 : ℝ) * max (q.atReal (B₁ + 2)) (B₂ + 2) by
            rw [one_mul]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _), rfl⟩
        rw [← hbase_eq] at hm; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
        have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy
        have hat : q.atReal y = max (q.atReal (B₁ + 2)) (B₂ + 2) := by unfold Pocket.atReal; rw [hqy]; rfl
        have hy_ge : B₁ + 2 ≤ y := by
          by_contra hlt; push_neg at hlt
          have h1 := hq_mono_r hy (by show 0 < (1 : ℝ) * (B₁ + 2); linarith) hlt
          linarith [le_max_left (q.atReal (B₁ + 2)) (B₂ + 2)]
        exact ⟨y, hy, by rw [abs_of_pos hy0]; linarith, by
          have hqp : 0 < q.atReal y := by rw [hat]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
          rw [abs_of_pos hqp, hat]; linarith [le_max_right (q.atReal (B₁ + 2)) (B₂ + 2)]⟩
      | left =>
        have hm : realPt (min (q.atReal (-(B₁ + 2))) (-(B₂ + 2))) ∈ Side.left.physicalRay :=
          ⟨_, show 0 < (-1 : ℝ) * _ by linarith [min_le_right (q.atReal (-(B₁ + 2))) (-(B₂ + 2))], rfl⟩
        rw [← hbase_eq] at hm; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
        have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy
        have hat : q.atReal y = min (q.atReal (-(B₁ + 2))) (-(B₂ + 2)) := by unfold Pocket.atReal; rw [hqy]; rfl
        have hy_le : y ≤ -(B₁ + 2) := by
          by_contra hgt; push_neg at hgt
          have h1 := hq_mono_r (by show 0 < (-1 : ℝ) * (-(B₁ + 2)); linarith) hy hgt
          linarith [min_le_left (q.atReal (-(B₁ + 2))) (-(B₂ + 2))]
        exact ⟨y, hy, by rw [abs_of_neg hy0]; linarith, by
          have hqn : q.atReal y < 0 := by rw [hat]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          rw [abs_of_neg hqn, hat]; linarith [min_le_right (q.atReal (-(B₁ + 2))) (-(B₂ + 2))]⟩
    obtain ⟨y, hy_ray, hyB₁, hyB₂⟩ := hbase_surj
    have hya : ∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (y : ℂ) Q u := by
      by_contra hna
      cases sd with
      | right =>
        have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := N6_4.int_visit_of_not_alive hsb.1 hsb.2.1 hsb.2.2.1 hQL hy0 hna
        have h1 := hB₁ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_pos hy0] at hyB₁; linarith [le_abs_self r]
      | left =>
        have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := int_visit_of_not_alive_left hsb.1 hsb.2.1 hsb.2.2.1 hQL hy0 hna
        have h1 := hB₁ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_neg hy0] at hyB₁; linarith [neg_le_abs r]
    have hq_y_eq : localCoord q.chart (y : ℂ) = (q.atReal y : ℂ) := by
      have hm : q.chart (realPt y) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt y, ⟨y, hy_ray, rfl⟩, rfl⟩
      obtain ⟨r, -, hr⟩ := hm
      have hat : q.atReal y = r := by unfold Pocket.atReal; rw [← hr]; simp [realPt, value, pt]
      change value (q.chart (realPt y)) = _; rw [← hr, hat]; rfl
    have hqy_ray : q.atReal y ∈ sd.ray := by
      have hm : q.chart (realPt y) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt y, ⟨y, hy_ray, rfl⟩, rfl⟩
      obtain ⟨r, hr, hreq⟩ := hm
      have hat : q.atReal y = r := by unfold Pocket.atReal; rw [← hreq]; simp [realPt, value, pt]
      rwa [hat]
    have hyb : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord q.chart (y : ℂ)) T_t u := by
      rw [hq_y_eq]; by_contra hna
      cases sd with
      | right =>
        have hqp : 0 < q.atReal y := by simpa [Side.ray, Side.sign] using hqy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := N6_4.int_visit_of_not_alive hsa.1 hsa.2.1 hsa.2.2.1 hTL hqp hna
        have h1 := hB₂ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_pos hqp] at hyB₂; linarith [le_abs_self r]
      | left =>
        have hqn : q.atReal y < 0 := by simpa [Side.ray, Side.sign] using hqy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := int_visit_of_not_alive_left hsa.1 hsa.2.1 hsa.2.2.1 hTL hqn hna
        have h1 := hB₂ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_neg hqn] at hyB₂; linarith [neg_le_abs r]
    -- Apply `pocket_int_bridge` (zero `0 ∈ J` needed!), `N6_4.compare_interior_pieces`, `N6_4.equal_tail_after_contact`,
    -- `N14_1.bankPiece_physical_agreement`, and `N6_4.prefix_join`!
    have hsub_Q : ∀ u ≤ Q, b.η u ∈ H ∪ Complex.ofReal '' ({0} ∪ sd.ray) := fun u hu => by
      have huL : (u : ℝ≥0∞) < b.life := lt_of_le_of_lt (by exact_mod_cast hu) hQL
      have hcl_le : StrongMarkov.cl b u ≤ t_m := hτc ▸ StrongMarkov.cl_mono b (hu.trans hQτ)
      have hru : b.path.run (StrongMarkov.cl b u) = pt (b.η u) := N4_6ClockAlive.run_cl_eq hsb.1 hLb u
      have him_nn : 0 ≤ (b.η u).im := N1_1.mem_closure_half (hru ▸ hb_tr ⟨_, StrongMarkov.cl_mem b u, rfl⟩)
      rcases him_nn.lt_or_eq with hp | h0
      · exact Or.inl hp
      · right; refine ⟨(b.η u).re, ?_, Complex.ext rfl (by simp [h0])⟩
        by_contra hnot
        have hne0 : (b.η u).re ≠ 0 := fun h => hnot (Or.inl h)
        have hopp : (b.η u).re ∈ sd.opp.ray := (N4_5H.ray_cases sd hne0).resolve_left (fun h => hnot (Or.inr h))
        have hlt_tm : StrongMarkov.cl b u < t_m := by
          rcases hcl_le.lt_or_eq with hlt | heq
          · exact hlt
          · have : b.η u = b.η τ := OnePoint.coe_injective (by
              show pt (b.η u) = pt (b.η τ)
              rw [← hru, heq, hτr])
            rw [this] at h0; linarith
        have hu_pos : 0 < StrongMarkov.cl b u := by
          by_contra hle0; push_neg at hle0
          have hc0 : StrongMarkov.cl b u = 0 := le_antisymm hle0 (StrongMarkov.cl_mem b u).1
          rw [hc0] at hru; change b.path.start = _ at hru; rw [hb_0] at hru; have h0z := OnePoint.coe_injective hru; rw [← h0z] at hne0; simp at hne0
        exact hhit_early (StrongMarkov.cl b u) ⟨hu_pos, hlt_tm⟩
          (by rw [hru]; exact ⟨(b.η u).re, hopp, Complex.ext rfl (by simp [h0]) |> congrArg pt⟩)
    have hf_ne_pole : ∀ z ∈ Hbar, q.chart (pt z) ≠ pole := fun z hz hp =>
      OnePoint.coe_ne_infty z (hq_pi (N1_1.pt_mem_cl hz) N17_2Chart.pole_mem (hp.trans hq_1.symm))
    have hf_pt : ∀ z ∈ Hbar, pt (localCoord q.chart z) = q.chart (pt z) := fun z hz => N17_2Chart.pt_value (hf_ne_pole z hz)
    have heq_tr_Q : localCoord q.chart '' (b.η '' Iic Q) = a.η '' Iic T_t := by
      have e1 : (fun z : ℂ => pt z) '' (a.η '' Icc 0 T_t) = q.chart '' ((fun z : ℂ => pt z) '' (b.η '' Icc 0 Q)) := by
        have := htrT; rwa [N4_6PrefixGeom.trace_segment_generated hsa.1, N4_6PrefixGeom.trace_segment_generated hsb.1] at this
      ext z; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hm : q.chart (pt (b.η u)) ∈ (fun z : ℂ => pt z) '' (a.η '' Icc 0 T_t) :=
          e1 ▸ mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ ⟨bot_le, hu⟩))
        have huH : b.η u ∈ Hbar := by
          rcases hsub_Q u hu with h1 | ⟨r, -, hr⟩; · exact le_of_lt (show (0 : ℝ) < (b.η u).im from h1)
          · rw [← hr]; simp [Hbar]
        rw [← hf_pt _ huH] at hm; obtain ⟨_, ⟨u', hu', rfl⟩, he⟩ := hm
        exact ⟨u', hu'.2, OnePoint.coe_injective he⟩
      · rintro ⟨u, hu, rfl⟩
        have hm : pt (a.η u) ∈ q.chart '' ((fun z : ℂ => pt z) '' (b.η '' Icc 0 Q)) :=
          e1.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ ⟨bot_le, hu⟩)
        obtain ⟨_, ⟨_, ⟨u', hu', rfl⟩, rfl⟩, he⟩ := hm
        have hu'H : b.η u' ∈ Hbar := by
          rcases hsub_Q u' hu'.2 with h1 | ⟨r, -, hr⟩; · exact le_of_lt (show (0 : ℝ) < (b.η u').im from h1)
          · rw [← hr]; simp [Hbar]
        rw [← hf_pt _ hu'H] at he
        exact ⟨b.η u', ⟨u', hu'.2, rfl⟩, OnePoint.coe_injective he⟩
    have htips_QT : localCoord q.chart (b.η Q) = a.η T_t :=
      OnePoint.coe_injective ((hf_pt _ (le_of_lt (show (0 : ℝ) < (b.η Q).im from hHb))).trans hTtip.symm)
    have hfresh_A : a.η T_t ∉ a.η '' Iio T_t := by
      rintro ⟨u, hu, he⟩
      have huL : (u : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hu.le) hTL
      exact absurd (hsa.2.2.2.2.1.1 huL hTL he) (ne_of_lt hu)
    obtain ⟨χ, hχ, hχe, hμ⟩ := pocket_int_bridge hq_of hq_s hq_b hq_0 hq_1 hB_g' hA_g' hP_maps
      hsb.1 hsb.2.1 hsb.2.2.1 hsa.1 hsa.2.1 hsa.2.2.1 hQ0 hT0 hQL hTL hsub_Q heq_tr_Q
      htips_QT hHb hHa hfresh_A hy_ray hya hyb hp₁C hQtip
    obtain ⟨d_o, hd_o, hd_o1, hobsB⟩ := N6_4.exists_int_observation hB_g' hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.2.1
      hQτ hτL (N6_4.ratDisk_open j.1) hwin (fun u hu => by obtain ⟨p', hp', he⟩ := hobsB' u hu; exact ⟨p', hp'.1, he⟩)
    have hobsA' : ∀ u ∈ Icc T_t σ, ∃ p' ∈ N6_4.ratDisk j.1, pt (a.η u) = (polyBankA w₀ csI.1).f (pt p') := fun u hu => by
      obtain ⟨u', hu', he⟩ := N6_4.matched_track hK hq_pc hq_pi hsb.1 hsa.1 hsa.2.2.2.2.1 hQτ hTσ hσL hτK hQne hsegQ hseg hTtip u hu
      obtain ⟨p', hp', he'⟩ := hobsB' u' hu'
      exact ⟨p', hp'.1, he.trans ((congrArg q.chart he').trans (hq_BA p' (hwin hp'.1)))⟩
    obtain ⟨e_o, he_o, he_o1, hobsA⟩ := N6_4.exists_int_observation hA_g' hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.2.1
      hTσ hσL (N6_4.ratDisk_open j.1) hwin hobsA'
    obtain ⟨Ba, hpa, -⟩ := hsa.2.2.2.2.2.1
    obtain ⟨Bb, hpb, -⟩ := hsb.2.2.2.2.2.1
    obtain ⟨d', hd', e', he', hrunB, hrunA, hpiece⟩ := N6_4.compare_interior_pieces N6_4.stdCap_valid hB_g' hA_g'
      (D_polyB csI hB_g') (D_poly csI) (R_polyB csI hB_g') (R_poly csI) G_int
      hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.2.1 hpb hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.2.1 hpa
      hfield_eq j (hEj hp₁E) hQ0 hT0 hQL hTL hHb hHa hQtip hAt hpast hχ hχe hμ hKb hJa
      ((StrongMarkov.cl_mono b hQτ).trans_lt hd_o) hd_o1 ((StrongMarkov.cl_mono a hTσ).trans_lt he_o) he_o1 hobsB hobsA
    have hct_B : b.path.run t_m = (polyBankB v₀ q csI.1).f (pt p₀) := hτr.trans htip_B
    have hct_A : a.path.run s_m = (polyBankA w₀ csI.1).f (pt p₀) := hσr.trans htip_A
    have hclQ_le : StrongMarkov.cl b Q ≤ t_m := hτc ▸ StrongMarkov.cl_mono b hQτ
    have hclT_le : StrongMarkov.cl a T_t ≤ s_m := hσc ▸ StrongMarkov.cl_mono a hTσ
    have htm_lt_d' : t_m < d' := (hτc ▸ hd_o).trans_le hd'.1
    have hsm_lt_e' : s_m < e' := (hσc ▸ he_o).trans_le he'.1
    have htail := (N6_4.equal_tail_after_contact hB_g' hA_g' (subset_closure ⟨p₀, hp₀_in, rfl⟩)
      (StrongMarkov.cl_mem b Q).1 hclQ_le htm_lt_d' hd'.2
      (StrongMarkov.cl_mem a T_t).1 hclT_le hsm_lt_e' he'.2
      hrunB hrunA
      (Set.InjOn.mono (show Ico (StrongMarkov.cl b Q) d' ⊆ unitInterval from
        fun x hx => ⟨(StrongMarkov.cl_mem b Q).1.trans hx.1, hx.2.le.trans hd'.2⟩) hb_s)
      (Set.InjOn.mono (show Ico (StrongMarkov.cl a T_t) e' ⊆ unitInterval from
        fun x hx => ⟨(StrongMarkov.cl_mem a T_t).1.trans hx.1, hx.2.le.trans he'.2⟩) ha_s)
      hct_B hct_A hpiece).1
    have hq_nb_P : ContinuousOn q.chart ((polyBankB v₀ q csI.1).neighborhood N6_4.stdCap) :=
      hq_pc.mono (by rintro _ ⟨p, hp, rfl⟩; exact (hphysP p hp).1)
    have hq_eq_P : EqOn (polyBankA w₀ csI.1).f (q.chart ∘ (polyBankB v₀ q csI.1).f)
        (closure (onSphere N6_4.stdCap.inside)) := fun p hp => (hphysP p hp).2.symm
    have hphys := N14_1.bankPiece_physical_agreement hA_g' hB_g' hq_nb_P hq_eq_P
      hs_Ioo.1.le hsm_lt_e'.le he'.2 ht_Ioo.1.le htm_lt_d'.le hd'.2
      ((image_mono (Icc_subset_Icc_left hclT_le)).trans hrunA)
      ((image_mono (Icc_subset_Icc_left hclQ_le)).trans hrunB) htail.symm
    exact hno_ext d' e' htm_lt_d' hd'.2 hsm_lt_e' he'.2
      (N6_4.prefix_join hK hb_tr hq_pc hq_pi hb_s ha_s ht_Ioo.1 htm_lt_d' hd'.2 hs_Ioo.1 hsm_lt_e' he'.2 hpre_tm hphys.symm)
  · -- **CASE 2: Real tip `b.η τ = (x : ℝ)`!**
    by_cases hzero : (b.η τ).re = 0
    · -- `b.η τ = 0`: impossible since `t_m > 0` and `b.path` is simple with `b.path.run 0 = pt 0`!
      have h0 : b.path.run t_m = b.path.run 0 := by
        rw [hτr, show b.path.run 0 = pt 0 from hb_0]
        exact congrArg pt (Complex.ext hzero him_zero.symm)
      exact absurd (hb_s t_m_I.2 unitInterval.zero_mem h0) ht_Ioo.1.ne'
    rcases N4_5H.ray_cases sd hzero with hsd | hopp
    · -- `b.η τ = (y₀ : ℝ)` with `y₀ ∈ sd.ray` (`y₀ ∉ v₀.marks`!): extend via `agreesPast_of_samples`!
      exfalso
      set y₀ : ℝ := (b.η τ).re
      have hrun_y : b.path.run t_m = realPt y₀ := by
        rw [hτr]; exact congrArg pt (Complex.ext rfl him_zero.symm)
      have hy_nm : y₀ ∉ v₀.marks := fun hm => hb_mk t_m ht_Ioo s_m hs_Ioo hend_m y₀ hm hsd hrun_y
      have hz_nm : q.atReal y₀ ∉ w₀.marks := (hmk y₀ hsd).1 hy_nm
      have hz_ray : q.atReal y₀ ∈ sd.ray := by
        have hm : q.chart (realPt y₀) ∈ sd.physicalRay :=
          hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
        obtain ⟨r, hr, hreq⟩ := hm
        have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hreq]; simp [realPt, value, pt]
        rwa [this]
      -- Pick rational `(x, ρ)` around `z₀ := q.atReal y₀` with `Icc (x - ρ) (x + ρ) ⊆ sd.ray \ w₀.marks`
      -- and `N6_4.aff x ρ '' halfDisk 1 ⊆ points q.dom`!
      have hopen_r : IsOpen (sd.ray ∩ w₀.marksᶜ) :=
        (N6_4.isOpen_ray sd).inter (N6_4.isClosed_marks w₀).isOpen_compl
      obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.isOpen_iff.1 hopen_r (q.atReal y₀) ⟨hz_ray, hz_nm⟩
      have hU_cl : IsClosed U.finiteTrace := (N9_8.isClosed_trace U).preimage OnePoint.continuous_coe
      have hz_off : ((q.atReal y₀ : ℝ) : ℂ) ∉ U.finiteTrace := fun hm =>
        Set.disjoint_left.1 hUopp hm hz_ray
      obtain ⟨δ₂, hδ₂, hδ₂_b⟩ := Metric.isOpen_iff.1 hU_cl.isOpen_compl ((q.atReal y₀ : ℝ) : ℂ) hz_off
      set δ := min δ₁ δ₂
      have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
      obtain ⟨x_q, hx1, hx2⟩ := exists_rat_btwn (show q.atReal y₀ - δ / 4 < q.atReal y₀ + δ / 4 by linarith)
      obtain ⟨ρ_q, hρ1, hρ2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
      have hρ_pos : (0 : ℝ) < ρ_q := by linarith
      have hseg_r : Icc ((x_q : ℝ) - ρ_q) ((x_q : ℝ) + ρ_q) ⊆ sd.ray ∩ w₀.marksᶜ := fun u hu =>
        hδ₁_b (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_left δ₁ δ₂])
      have hqy_eq : q.chart (realPt y₀) = realPt (q.atReal y₀) := by
        have hm : q.chart (realPt y₀) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
        obtain ⟨r, -, hreq⟩ := hm
        have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hreq]; simp [realPt, value, pt]
        rw [this, hreq]
      have hcum_qr : -2 < w₀.cum sd |(x_q : ℝ) - ρ_q| := by
        have hc1 : w₀.cum sd |q.atReal y₀| = w₀.cum sd |(x_q : ℝ) - ρ_q| :=
          N6_4.cum_const_of_noMarks hw₀.1 (fun u hu => (hseg_r hu).1)
            (disjoint_left.2 fun u hu hm => (hseg_r hu).2 hm) ⟨by linarith, by linarith⟩
        rw [← hc1]
        exact hcum_gt s_m hs_Ioo (q.atReal y₀) hz_ray (by rw [← hend_m, hrun_y, hqy_eq])
      let qr : SideRealCapIndex w₀ sd := ⟨(x_q, ρ_q), hρ_pos, fun u hu => (hseg_r hu).1,
        disjoint_left.2 fun u hu hm => (hseg_r hu).2 hm, hcum_qr⟩
      have haff_dom : ∀ z ∈ halfDisk 1, N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z ∈ points q.dom := by
        -- `ball (q.atReal y₀) δ₂ ∩ H` is connected, contained in `H \ U.finiteTrace`, and meets `points q.dom`!
        have hball_sub : ball ((q.atReal y₀ : ℝ) : ℂ) δ₂ ∩ H ⊆ H \ U.finiteTrace := fun w ⟨hw1, hw2⟩ => ⟨hw2, hδ₂_b hw1⟩
        have hmeet : (ball ((q.atReal y₀ : ℝ) : ℂ) δ₂ ∩ H ∩ points q.dom).Nonempty := by
          have hc0 : ContinuousWithinAt (fun z : ℂ => q.chart (pt z)) H (y₀ : ℂ) :=
            ContinuousWithinAt.comp (t := closure half)
              (show ContinuousWithinAt q.chart (closure half) (pt (y₀ : ℂ)) from
                hq_pc _ (N9_8.realPt_mem_closure_half y₀))
              OnePoint.continuous_coe.continuousWithinAt (fun z hz => subset_closure ⟨z, hz, rfl⟩)
          have hqy : q.chart (realPt y₀) = realPt (q.atReal y₀) := by
            have hm : q.chart (realPt y₀) ∈ sd.physicalRay :=
              hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
            obtain ⟨r, -, hr⟩ := hm; have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hr]; simp [realPt, value, pt]
            rw [this, hr]
          have hO : IsOpen (pt '' ball ((q.atReal y₀ : ℝ) : ℂ) δ₂) :=
            OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
          have hmem_O : q.chart (pt (y₀ : ℂ)) ∈ pt '' ball ((q.atReal y₀ : ℝ) : ℂ) δ₂ :=
            ⟨_, mem_ball_self hδ₂, hqy.symm⟩
          obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 (hc0 (hO.mem_nhds hmem_O))
          set w₁ : ℂ := (y₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I
          have hw₁H : w₁ ∈ H := by
            have h1 : w₁.im = ε / 2 := by
              simp only [w₁, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
                Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
            show 0 < w₁.im
            rw [h1]; exact half_pos hε
          have hw₁d : dist w₁ (y₀ : ℂ) < ε := by
            rw [dist_eq_norm, show w₁ - (y₀ : ℂ) = ((ε / 2 : ℝ) : ℂ) * Complex.I by dsimp [w₁]; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε), Complex.norm_I, mul_one]; linarith
          obtain ⟨u, hu, huq⟩ := hεb ⟨hw₁d, hw₁H⟩
          have hu_dom : u ∈ points q.dom := by
            have h1 : q.chart (pt w₁) ∈ onSphere q.dom := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w₁, hw₁H, rfl⟩
            rw [show q.chart (pt w₁) = pt u from huq.symm] at h1; obtain ⟨v', hv', hv'e⟩ := h1; rwa [← OnePoint.coe_injective hv'e]
          exact ⟨u, ⟨hu, (N4_5ZR.pocket_sub_offTr hq_of hu_dom).1⟩, hu_dom⟩
        obtain ⟨w, hw1, hw2⟩ := hmeet
        have hcomp_eq : connectedComponentIn (H \ U.finiteTrace) w = points q.dom := by
          obtain ⟨z₁, -, hdom⟩ := hq_of.2.2.2.1
          rw [hdom] at hw2 ⊢
          exact (connectedComponentIn_eq hw2).symm
        intro z hz
        have hdist : dist (N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z) ((q.atReal y₀ : ℝ) : ℂ) < δ₂ := by
          rw [dist_eq_norm, N6_4.aff, show ((ρ_q : ℝ) : ℂ) * z + ((x_q : ℝ) : ℂ) - ((q.atReal y₀ : ℝ) : ℂ) =
            ((ρ_q : ℝ) : ℂ) * z + (((x_q : ℝ) - q.atReal y₀ : ℝ) : ℂ) by push_cast; ring]
          calc ‖((ρ_q : ℝ) : ℂ) * z + (((x_q : ℝ) - q.atReal y₀ : ℝ) : ℂ)‖
              ≤ ‖((ρ_q : ℝ) : ℂ) * z‖ + ‖(((x_q : ℝ) - q.atReal y₀ : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = (ρ_q : ℝ) * ‖z‖ + |(x_q : ℝ) - q.atReal y₀| := by
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ_pos]
            _ < (ρ_q : ℝ) * 1 + δ / 4 := by
                have h1 : (ρ_q : ℝ) * ‖z‖ < (ρ_q : ℝ) * 1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz.2) hρ_pos
                have h2 : |(x_q : ℝ) - q.atReal y₀| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
                linarith
            _ < δ₂ := by linarith [min_le_right δ₁ δ₂]
        have him : 0 < (N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z).im := by
          simp only [N6_4.aff, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
          exact mul_pos hρ_pos hz.1
        rw [← hcomp_eq]
        have hconv : Convex ℝ (ball ((q.atReal y₀ : ℝ) : ℂ) δ₂ ∩ H) :=
          (convex_ball _ _).inter InteractingSLE.convex_H
        exact hconv.isPreconnected.subset_connectedComponentIn hw1 hball_sub ⟨hdist, him⟩
      obtain ⟨hB_r, hB_ang, hB_read⟩ := bankB_inv_good_and_read hw₀ hv₀ hq_of hq_s hq_b hq_1 hmk hcum
        hρ_pos qr.2.2.1 qr.2.2.2.1 haff_dom
      have hA_r := N6_4.bankA_good hw₀ hρ_pos qr.2.2.1 qr.2.2.2.1
      have hagree := N4_6BoundaryContinuation.agreesPast_of_samples N6_4.stdCap_valid qr.2.2.2.2 hA_r hB_r
        (fun t ht => ⟨0, tendsto_const_nhds, hB_ang t ht⟩)
        (D_real qr) (D_realB qr hB_r) (R_real qr) (R_realB qr hB_r) (G_real qr)
        (hsa.2.2.2.2.2.2.2 qr) (hsb.2.2.2.2.2.2.2 qr hB_r) (hB_read k h).symm
      -- Apply `N14_1.physical_extension_of_bank_agreement` + `N6_4.prefix_join` (exact `N6_4.real_tip_next` lines)!
      have hzy : |q.atReal y₀ - (x_q : ℝ)| < (ρ_q : ℝ) := by rw [abs_lt]; constructor <;> linarith
      have ha_run : a.path.run s_m = realPt (q.atReal y₀) := by
        rw [← hend_m, hrun_y]
        have hm : q.chart (realPt y₀) ∈ sd.physicalRay :=
          hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
        obtain ⟨r, -, hr⟩ := hm; have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hr]; simp [realPt, value, pt]
        rw [this, hr]
      have haff_maps : MapsTo (localCoord (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f)
          (points N6_4.stdCap.inside) (points q.dom) :=
        fun z hz => haff_dom z (by rwa [N6_4.points_stdCap] at hz)
      have hphysR : ∀ p ∈ closure (onSphere N6_4.stdCap.inside),
          (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f p ∈ closure half ∧
            q.chart ((bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f p) =
              (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p := fun p hp =>
        pocketBank_physical (v := v₀) (A := N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)) hq_of hA_r haff_maps hp
      have hq_nb : ContinuousOn q.chart ((bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap) :=
        hq_pc.mono (by rintro _ ⟨p, hp, rfl⟩; exact (hphysR p hp).1)
      have hq_eq_on : EqOn (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f
          (q.chart ∘ (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f)
          (closure (onSphere N6_4.stdCap.inside)) := fun p hp => (hphysR p hp).2.symm
      obtain ⟨r₁, hr₁0, hr₁s, hAn₁⟩ :=
        N6_4.exists_clear_start (v := w₀) ha_tr hρ_pos hzy hs_Ioo.1 hs_Ioo.2.le ha_run
      obtain ⟨u_st, r_st, hu0, hut, hr₁r, hrs, hAu⟩ := tail_above hK hb_tr hq_pc hq_pi hb_s ha_s
        ht_Ioo.1 ht_Ioo.2.le hs_Ioo.1 hs_Ioo.2.le hr₁0 hr₁s hpre_tm
      have hr0 : 0 ≤ r_st := hr₁0.trans hr₁r
      have hAn : a.path.run '' Icc r_st s_m ⊆
          (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap :=
        (image_mono (Icc_subset_Icc_left hr₁r)).trans hAn₁
      set yc := (q.atReal y₀ - (x_q : ℝ)) / (ρ_q : ℝ)
      have hycI : yc ∈ Ioo N6_4.stdCap.l N6_4.stdCap.r := by
        change -1 < yc ∧ yc < 1; rw [lt_div_iff₀ hρ_pos, div_lt_iff₀ hρ_pos]; constructor <;> linarith [abs_lt.1 hzy]
      have hAy : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f (realPt yc) = realPt (q.atReal y₀) := by
        change pt (N6_4.aff (x_q : ℝ) (ρ_q : ℝ) (yc : ℂ)) = pt ((q.atReal y₀ : ℝ) : ℂ)
        rw [N6_4.aff_real]; congr 2; dsimp [yc]; field_simp [hρ_pos.ne']; ring
      have hBy : (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f (realPt yc) = realPt y₀ := by
        change InverseOn q.chart (closure half) ((N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f (realPt yc)) = realPt y₀
        rw [hAy, ← ha_run, ← hend_m, hrun_y, N6_6Branch.inverse_at hq_of (N9_8.realPt_mem_closure_half y₀)]
      have hBn : b.path.run '' Icc u_st t_m ⊆ (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap := by
        rintro _ ⟨τ', hτ', rfl⟩
        have hτK : b.path.run τ' ∈ closure half :=
          hb_tr ⟨τ', ⟨hu0.trans hτ'.1, hτ'.2.trans ht_Ioo.2.le⟩, rfl⟩
        have h1 : q.chart (b.path.run τ') ∈ a.path.run '' Icc r_st s_m := by
          rw [← N15_1.trace_part a.path hr0 hrs.le hs_Ioo.2.le, hAu,
            N4_1.trace_map_compact hK ((N6_4.part_trace_sub hu0 hut.le ht_Ioo.2.le).trans hb_tr) hq_pc,
            N15_1.trace_part b.path hu0 hut.le ht_Ioo.2.le]
          exact ⟨_, ⟨τ', hτ', rfl⟩, rfl⟩
        obtain ⟨p, hp, hpe⟩ := hAn h1
        refine ⟨p, hp, ?_⟩
        show InverseOn q.chart (closure half) ((N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p) = _
        rw [hpe, N6_6Branch.inverse_at hq_of hτK]
      have hcA : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).clear N6_4.stdCap a.path r_st s_m yc :=
        ⟨hr0, hrs, hs_Ioo.2, by rw [hAy, ha_run], hAn, by
          rintro ⟨σ', hσ', he⟩
          have := ha_s ⟨hσ'.1, hσ'.2.trans (hrs.le.trans hs_Ioo.2.le)⟩ hs_m (he.trans (hAy.trans ha_run.symm))
          linarith [hσ'.2], N4_5B.simple_part ha_s hr0 hrs hs_Ioo.2.le⟩
      have hcB : (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).clear N6_4.stdCap b.path u_st t_m yc :=
        ⟨hu0, hut, ht_Ioo.2, by rw [hBy, hrun_y], hBn, by
          rintro ⟨σ', hσ', he⟩
          have := hb_s ⟨hσ'.1, hσ'.2.trans (hut.le.trans ht_Ioo.2.le)⟩ t_m_I.2 (he.trans (hBy.trans hrun_y.symm))
          linarith [hσ'.2], N4_5B.simple_part hb_s hu0 hut ht_Ioo.2.le⟩
      have hpiece : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).piece N6_4.stdCap a.path r_st s_m =
          (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).piece N6_4.stdCap b.path u_st t_m :=
        piece_of_physical hA_r hB_r hq_nb hq_eq_on hu0 hut.le ht_Ioo.2.le hBn hAu
      obtain ⟨e, d, hs_e, he1, ht_d, hd1, hphys⟩ :=
        N14_1.physical_extension_of_bank_agreement hA_r hB_r hq_nb hq_eq_on hagree hycI hcA hcB hpiece
      exact hno_ext d e ht_d hd1 hs_e he1
        (N6_4.prefix_join hK hb_tr hq_pc hq_pi hb_s ha_s ht_Ioo.1 ht_d hd1 hs_Ioo.1 hs_e he1 hpre_tm hphys.symm)
    · -- `b.path.run t_m ∈ sd.opp.physicalRay`: 2nd disjunct!
      right; left
      refine ⟨t_m, ht_Ioo, s_m, hs_Ioo, hpre_tm, ?_, hend_m.symm⟩
      rw [hτr]
      exact ⟨(b.η τ).re, hopp, congrArg pt (Complex.ext rfl him_zero)⟩

/-! ### 4. Universal `n4_1` launch graph, radial extension `q_{γ₀}`, and opening prefix agreement -/

/-- **Universal `n4_1` launch graph**: applying `IGBlueprint.n4_1` ONCE to `(idLaunch w_ref, idLaunch w_ref)`
on `N = semiNest η` yields ONE Borel function `G₀ : Fld N.middle.inside → Curve` (completely independent
of the target launch `B`!) that reads `B.segment N z.1` from `B.localField N k z.2` `paired k B.word`-a.s.
for EVERY valid launch `B` matching `idLaunch w_ref` on `N`! -/
theorem universal_launch_graph {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {w_ref : Word} (hw : w_ref.ready) :
    let N := N6_3Nest.semiNest η
    ∃ G₀ : Fld N.middle.inside → Curve, Measurable G₀ ∧
      ∀ (B : Launch), B.valid N → (N37_3.idLaunch w_ref).matchesOn N k B →
        ∀ᵐ z ∂paired k B.word, G₀ (B.localField N k z.2) = B.segment N z.1 := by
  intro N
  have hN : N.valid := N6_3Nest.semiNest_valid hη
  have hA : (N37_3.idLaunch w_ref).valid N := by
    refine ⟨hw, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
      ⟨continuousOn_const, fun z hz => by
        have hd : deriv (localCoord id) z = 1 := by
          have h1 : localCoord id = fun x => x := funext fun _ => rfl
          rw [h1]; exact deriv_id z
        change ArgOf ((N37_3.idLaunch w_ref).arg z) (deriv (localCoord id) z)
        rw [hd]; exact N37_3.argOf_zero_one⟩,
      fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
      fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
  have hAA : (N37_3.idLaunch w_ref).matchesOn N k (N37_3.idLaunch w_ref) :=
    fun x _ => ⟨Iff.rfl, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => rfl⟩
  obtain ⟨-, G₀, hG₀m, hG₀A, -⟩ := (IGBlueprint.n4_1 k hk).1 N _ _ hN hA hA hAA
  refine ⟨G₀, hG₀m, fun B hB hAB => ?_⟩
  obtain ⟨hEq, -⟩ := (IGBlueprint.n4_1 k hk).1 N _ B hN hA hB hAB
  have hmeas_eq : MeasurableSet {p : Curve × Fld N.middle.inside | G₀ p.2 = p.1} :=
    measurableSet_eq_fun (hG₀m.comp measurable_snd) measurable_fst
  have hmap_Am : AEMeasurable (fun z : Curve × HField =>
      ((N37_3.idLaunch w_ref).segment N z.1, (N37_3.idLaunch w_ref).localField N k z.2))
      (paired k (N37_3.idLaunch w_ref).word) :=
    ((N4_1.aemeasurable_segment_curve hk hN hA).comp_aemeasurable measurable_fst.aemeasurable).prodMk
      ((N4_1.measurable_localField hN hA k).comp measurable_snd).aemeasurable
  have hnull_A : (N37_3.idLaunch w_ref).experiment N k {p | G₀ p.2 ≠ p.1} = 0 := by
    rw [Launch.experiment, show {p : Curve × Fld N.middle.inside | G₀ p.2 ≠ p.1} = {p | G₀ p.2 = p.1}ᶜ from rfl,
      Measure.map_apply_of_aemeasurable hmap_Am hmeas_eq.compl]
    exact ae_iff.1 hG₀A.1
  have hnull_B : B.experiment N k {p | G₀ p.2 ≠ p.1} = 0 := hEq.2 hnull_A
  have hmap_Bm : AEMeasurable (fun z : Curve × HField => (B.segment N z.1, B.localField N k z.2))
      (paired k B.word) :=
    ((N4_1.aemeasurable_segment_curve hk hN hB).comp_aemeasurable measurable_fst.aemeasurable).prodMk
      ((N4_1.measurable_localField hN hB k).comp measurable_snd).aemeasurable
  rw [Launch.experiment, show {p : Curve × Fld N.middle.inside | G₀ p.2 ≠ p.1} = {p | G₀ p.2 = p.1}ᶜ from rfl,
    Measure.map_apply_of_aemeasurable hmap_Bm hmeas_eq.compl] at hnull_B
  exact ae_iff.2 hnull_B

/-- Radial ray from `z_e ∈ Hbar \ {0}` to `pole`: `u ↦ pt ((1 / (1 - u)) * z_e)` on `[0, 1)`, `pole` at `1`. -/
def radialRayRaw (z_e : ℂ) (hz : z_e ≠ 0) : RawCurve where
  toFun u := if (u : ℝ) < 1 then pt (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * z_e) else pole
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu1 : (u : ℝ) < 1
    · have hev : (fun v : unitInterval => if (v : ℝ) < 1 then pt (((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e) else pole)
          =ᶠ[𝓝 u] fun v : unitInterval => pt (((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e) := by
        filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hu1] with v hv
        exact if_pos hv
      refine ContinuousAt.congr ?_ hev.symm
      exact OnePoint.continuous_coe.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.sub continuous_subtype_val.continuousAt)
          (sub_ne_zero.2 (ne_of_gt hu1)))).mul
          continuousAt_const)
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.2.2 (le_of_not_gt hu1)
      rw [ContinuousAt, if_neg hu1, show pole = (OnePoint.infty : Sph) from rfl,
        OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨-, hK⟩
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      have hpos_z : 0 < ‖z_e‖ := norm_pos_iff.2 hz
      set δ : ℝ := ‖z_e‖ / (max R 0 + 1)
      have hδ : 0 < δ := by positivity
      filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
        (show 1 - δ < (u : ℝ) by rw [hu_eq]; linarith)] with v hv
      by_cases hv1 : (v : ℝ) < 1
      · rw [if_pos hv1]
        refine Or.inl ⟨((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e, fun hwK => ?_, rfl⟩
        set w : ℂ := ((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e with hw_eq
        have hnw : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hwK
        have hpos1 : 0 < 1 - (v : ℝ) := by linarith
        have hnorm : ‖w‖ = (1 / (1 - (v : ℝ))) * ‖z_e‖ := by
          rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hpos1)]
        have hlt : 1 - (v : ℝ) < δ := by linarith [show 1 - δ < (v : ℝ) from hv]
        have hgt : max R 0 + 1 < ‖w‖ := by
          rw [hnorm, one_div, inv_mul_eq_div, lt_div_iff₀ hpos1]
          have : (max R 0 + 1) * δ = ‖z_e‖ := by dsimp [δ]; field_simp [show max R 0 + 1 ≠ 0 by positivity]
          nlinarith [show 0 < max R 0 + 1 by positivity]
        linarith [le_max_left R 0]
      · rw [if_neg hv1]; exact Or.inr rfl

/-- Deterministic radial extension of an inner-edge stopped curve `γ₀` to a simple half-chord
`radialExtend γ₀` avoiding `Ioi 0` and agreeing identically with `γ₀` inside a ball around `0`! -/
def radialExtend (γ₀ : Curve) : Curve :=
  if hz : value γ₀.finish = 0 then γ₀
  else N1_1J.joinC (γ₀, Curve.ofRaw (radialRayRaw (value γ₀.finish) hz))

theorem radialExtend_geom {sd : Side} {η : ℝ} (hη : 0 < η) {U : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray) :
    let N := N6_3Nest.semiNest η
    let γ₀ := U.through N.inner.edge.trace
    let U' := radialExtend γ₀
    U'.Simple ∧ halfChord U' ∧ Disjoint U'.realTrace sd.ray ∧
    ∃ η₁ > 0, η₁ ≤ η ∧
      (∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.trace ↔ pt z ∈ U.trace) ∧
      (∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.openTrace ↔ pt z ∈ U.openTrace) := by
  intro N γ₀ U'
  have ht_Ioo : U.firstTime N.inner.edge.trace ∈ Ioo (0 : ℝ) 1 :=
    N14_1.firstTime_semiCap_interior hUh hη
  set t₀ := U.firstTime N.inner.edge.trace
  have hγ₀_s : γ₀.Simple := N4_5B.simple_part hUs le_rfl ht_Ioo.1 ht_Ioo.2.le
  have hγ₀_st : γ₀.start = pt 0 := by
    show (U.part 0 (U.firstTime N.inner.edge.trace)).start = pt 0
    rw [N1_1J.part_start]; exact hUh.1
  have hγ₀_fn : γ₀.finish = U.run t₀ := by
    show (U.part 0 (U.firstTime N.inner.edge.trace)).finish = U.run (U.firstTime N.inner.edge.trace)
    rw [N1_1J.part_finish]
  have h_edge_eq : N.inner.edge.trace = pt '' (N6_3Nest.arcF η '' unitInterval) := by
    unfold N N6_3Nest.semiNest N6_3Nest.semiCap N6_3Nest.arc
    show (N6_3Nest.arc η).trace = _
    rw [N6_3Nest.arc_eq, N19_2.trace_ofRaw]; ext y; simp [N6_3Nest.arcRaw]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e⟩, fun ⟨a, h, e⟩ => ⟨a, h, e⟩⟩
  have hfn_edge : γ₀.finish ∈ N.inner.edge.trace := by
    rw [hγ₀_fn]
    have hcl_e : IsClosed N.inner.edge.trace := N9_8.isClosed_trace _
    have hS : {t : ℝ | t ∈ unitInterval ∧ U.run t ∈ N.inner.edge.trace}.Nonempty := by
      by_contra hem
      have h1 : U.firstTime N.inner.edge.trace = 1 := by
        unfold Curve.firstTime
        rw [show {t ∈ unitInterval | U.run t ∈ N.inner.edge.trace} = ∅ from not_nonempty_iff_eq_empty.1 hem]
        simp
      exact ht_Ioo.2.ne h1
    have hft : t₀ = sInf {t : ℝ | t ∈ unitInterval ∧ U.run t ∈ N.inner.edge.trace} := by
      have hbdd : BddBelow {t : ℝ | t ∈ unitInterval ∧ U.run t ∈ N.inner.edge.trace} := ⟨0, fun _ h => h.1.1⟩
      show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ U.run t ∈ N.inner.edge.trace}) = _
      rw [csInf_insert hbdd hS]
      obtain ⟨t, ht⟩ := hS
      exact inf_eq_right.2 ((csInf_le hbdd ht).trans ht.1.2)
    rw [hft]
    exact (((N1_2.continuousOn_run U).preimage_isClosed_of_isClosed isClosed_Icc hcl_e).csInf_mem hS
      ⟨0, fun _ h => h.1.1⟩).2
  obtain ⟨z_e, ⟨u_e, hu_e, rfl⟩, hze_eq⟩ := h_edge_eq ▸ hfn_edge
  have hze_norm : ‖N6_3Nest.arcF η u_e‖ = η := N6_3Nest.norm_arcF hη.le u_e
  have hze_im : 0 ≤ (N6_3Nest.arcF η u_e).im := N6_3Nest.arcF_im_nonneg hη.le hu_e
  have hze_ne0 : N6_3Nest.arcF η u_e ≠ 0 := fun h0 => hη.ne' (by rw [← hze_norm, h0, norm_zero])
  have hval_fn : value γ₀.finish = N6_3Nest.arcF η u_e := by rw [← hze_eq]; rfl
  have hze_not_sd : ¬ ((N6_3Nest.arcF η u_e).re ∈ sd.ray ∧ (N6_3Nest.arcF η u_e).im = 0) := by
    rintro ⟨hre, him⟩
    have hpt : γ₀.finish = realPt (N6_3Nest.arcF η u_e).re := by
      rw [← hze_eq]; congr 1; exact Complex.ext rfl (by simp [him])
    have hm : realPt (N6_3Nest.arcF η u_e).re ∈ U.trace := by
      rw [← hpt, hγ₀_fn]; exact ⟨t₀, Ioo_subset_Icc_self ht_Ioo, rfl⟩
    exact Set.disjoint_left.1 hUopp hm hre
  have hne0 : value γ₀.finish ≠ 0 := hval_fn.symm ▸ hze_ne0
  set R_raw := radialRayRaw (value γ₀.finish) hne0
  have hRlt : ∀ u : unitInterval, (u : ℝ) < 1 →
      R_raw u = pt (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value γ₀.finish) := fun u h => by
    show (if (u : ℝ) < 1 then pt (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value γ₀.finish) else pole) = _
    rw [if_pos h]
  have hRge : ∀ u : unitInterval, ¬ (u : ℝ) < 1 → R_raw u = pole := fun u h => by
    show (if (u : ℝ) < 1 then pt (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value γ₀.finish) else pole) = _
    rw [if_neg h]
  have hR_inj : Function.Injective R_raw := by
    intro u₁ u₂ heq
    by_cases h1 : (u₁ : ℝ) < 1 <;> by_cases h2 : (u₂ : ℝ) < 1
    · rw [hRlt _ h1, hRlt _ h2] at heq
      have hmul := mul_right_cancel₀ hne0 (OnePoint.coe_injective heq)
      have hre := congrArg Complex.re hmul; simp only [Complex.ofReal_re] at hre
      have : 1 - (u₁ : ℝ) = 1 - (u₂ : ℝ) := inv_injective (by simpa [one_div] using hre)
      exact Subtype.ext (by linarith)
    · rw [hRlt _ h1, hRge _ h2] at heq; exact absurd heq (OnePoint.coe_ne_infty _)
    · rw [hRge _ h1, hRlt _ h2] at heq; exact absurd heq.symm (OnePoint.coe_ne_infty _)
    · exact Subtype.ext (le_antisymm u₁.2.2 (le_of_not_gt h1) |>.trans (le_antisymm u₂.2.2 (le_of_not_gt h2)).symm)
  set R := Curve.ofRaw R_raw
  have hR_s : R.Simple := N4_5B.simple_ofRaw hR_inj
  have hR_st : R.start = γ₀.finish := by
    rw [N4_3Rep.start_ofRaw]; show R_raw 0 = γ₀.finish
    change (if ((0 : unitInterval) : ℝ) < 1 then pt (((1 / (1 - ((0 : unitInterval) : ℝ)) : ℝ) : ℂ) * value γ₀.finish) else pole) = _
    rw [if_pos (by simp), show ((0 : unitInterval) : ℝ) = 0 from rfl]
    simp only [sub_zero, div_one, Complex.ofReal_one, one_mul, hval_fn]
    exact hze_eq
  have hR_fn : R.finish = pole := by rw [N4_3Rep.finish_ofRaw]; simp [R_raw, radialRayRaw]
  have hR_tr : R.trace = range R_raw := N19_2.trace_ofRaw R_raw
  have hγ₀_tr_sub : γ₀.trace ⊆ closure (onSphere N.inner.inside) :=
    N37_3.through_trace_subset (N6_3Nest.semiNest_valid hη).1 hUh.1 hUh.2.2
  have hγ₀_le_η : ∀ z : ℂ, pt z ∈ γ₀.trace → ‖z‖ ≤ η := fun z hz => by
    have h1 := hγ₀_tr_sub hz
    have hcl : closure (onSphere N.inner.inside) = pt '' N6_3Nest.cdisk η := by
      show closure (onSphere (hCap η)) = _
      rw [N6_3Nest.onSphere_hCap]
      exact N6_3Nest.closure_semi hη
    rw [hcl] at h1; obtain ⟨w, hw, hwz⟩ := h1; rw [← OnePoint.coe_injective hwz]; exact hw.2
  have hR_gt_η : ∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 →
      ‖((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value γ₀.finish‖ > η := fun u hu0 hu1 => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (by linarith)), hval_fn, hze_norm,
      gt_iff_lt, one_div, inv_mul_eq_div, lt_div_iff₀ (by linarith)]; nlinarith
  have hdisj_mid : γ₀.trace ∩ R.trace = {γ₀.finish} := by
    ext y; constructor
    · rintro ⟨h1, h2⟩; rw [hR_tr] at h2; obtain ⟨u, rfl⟩ := h2
      by_cases hu0 : (u : ℝ) = 0
      · have : u = 0 := Subtype.ext hu0; rw [this]; exact mem_singleton_iff.2 ((N4_3Rep.start_ofRaw R_raw).symm.trans hR_st)
      · by_cases hu1 : (u : ℝ) < 1
        · rw [hRlt _ hu1] at h1
          exact absurd (hγ₀_le_η _ h1) (not_le.2 (hR_gt_η u (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) hu1))
        · rw [hRge _ hu1] at h1
          exact absurd h1 (fun hp => (N6_3Nest.semiNest_valid hη).1.2.2.2.2.2.2.2 (hγ₀_tr_sub hp))
    · intro hy; rw [mem_singleton_iff] at hy; rw [hy]
      exact ⟨⟨1, unitInterval.one_mem, rfl⟩, hR_st ▸ ⟨0, unitInterval.zero_mem, rfl⟩⟩
  have hU'_eq : U' = N1_1J.joinC (γ₀, R) := dif_neg hne0
  have hrep_join : γ₀.rep 1 = R.rep 0 := by
    rw [← N1_2.run_eq_rep γ₀ 1, ← N1_2.run_eq_rep R 0]; exact hR_st.symm
  have hc1 : ∀ (u : unitInterval) (h : (u : ℝ) ≤ 1 / 2),
      N1_1J.conc (γ₀.rep, R.rep) u = γ₀.rep ⟨2 * u, by linarith [u.2.1], by linarith⟩ := fun u h => by
    simp only [N1_1J.conc, dif_pos hrep_join]
    change N1_1J.concF γ₀.rep R.rep u = _
    rw [N1_1J.concF, if_pos h, projIcc_of_mem zero_le_one (show 2 * (u : ℝ) ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [u.2.1], by linarith⟩)]
  have hc2 : ∀ (u : unitInterval) (h : ¬ (u : ℝ) ≤ 1 / 2),
      N1_1J.conc (γ₀.rep, R.rep) u = R.rep ⟨2 * u - 1, by linarith, by linarith [u.2.2]⟩ := fun u h => by
    simp only [N1_1J.conc, dif_pos hrep_join]
    change N1_1J.concF γ₀.rep R.rep u = _
    rw [N1_1J.concF, if_neg h, projIcc_of_mem zero_le_one (show 2 * (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith [u.2.2]⟩)]
  have hconc_inj : Function.Injective (N1_1J.conc (γ₀.rep, R.rep)) := by
    have hγi : Function.Injective γ₀.rep := N7_1C.injective_rep hγ₀_s
    have hRi : Function.Injective R.rep := N7_1C.injective_rep hR_s
    intro u₁ u₂ heq
    by_cases h1 : (u₁ : ℝ) ≤ 1 / 2 <;> by_cases h2 : (u₂ : ℝ) ≤ 1 / 2
    · have h := heq; rw [hc1 u₁ h1, hc1 u₂ h2] at h
      have hsub := congrArg Subtype.val (hγi h); exact Subtype.ext (by linarith)
    · have h := heq; rw [hc1 u₁ h1, hc2 u₂ h2] at h
      have hmem : γ₀.rep ⟨2 * u₁, by linarith [u₁.2.1], by linarith⟩ ∈ γ₀.trace ∩ R.trace :=
        ⟨N17_2Chart.rep_mem_trace γ₀ _, h ▸ N17_2Chart.rep_mem_trace R _⟩
      rw [hdisj_mid, mem_singleton_iff] at hmem
      have hR0 : R.rep ⟨2 * u₂ - 1, by linarith, by linarith [u₂.2.2]⟩ = R.rep 0 := by
        rw [← h, hmem, ← N1_2.run_eq_rep R 0]; exact hR_st.symm
      have := congrArg Subtype.val (hRi hR0); change 2 * (u₂ : ℝ) - 1 = 0 at this; exfalso; linarith
    · have h := heq; rw [hc2 u₁ h1, hc1 u₂ h2] at h
      have hmem : γ₀.rep ⟨2 * u₂, by linarith [u₂.2.1], by linarith⟩ ∈ γ₀.trace ∩ R.trace :=
        ⟨N17_2Chart.rep_mem_trace γ₀ _, h.symm ▸ N17_2Chart.rep_mem_trace R _⟩
      rw [hdisj_mid, mem_singleton_iff] at hmem
      have hR0 : R.rep ⟨2 * u₁ - 1, by linarith, by linarith [u₁.2.2]⟩ = R.rep 0 := by
        rw [h, hmem, ← N1_2.run_eq_rep R 0]; exact hR_st.symm
      have := congrArg Subtype.val (hRi hR0); change 2 * (u₁ : ℝ) - 1 = 0 at this; exfalso; linarith
    · have h := heq; rw [hc2 u₁ h1, hc2 u₂ h2] at h
      have hsub := congrArg Subtype.val (hRi h); exact Subtype.ext (by linarith)
  have hU'_s : U'.Simple := by rw [hU'_eq]; exact N4_5B.simple_ofRaw hconc_inj
  have hU'_tr : U'.trace = γ₀.trace ∪ R.trace := by
    rw [hU'_eq, N1_1J.joinC, N19_2.trace_ofRaw]
    ext y; constructor
    · rintro ⟨u, rfl⟩
      by_cases h1 : (u : ℝ) ≤ 1 / 2
      · left; rw [hc1 u h1]; exact N17_2Chart.rep_mem_trace γ₀ _
      · right; rw [hc2 u h1]; exact N17_2Chart.rep_mem_trace R _
    · rintro (hy | hy)
      · rw [N7_1C.trace_eq_range] at hy; obtain ⟨v, rfl⟩ := hy
        refine ⟨⟨(v : ℝ) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩, ?_⟩
        rw [hc1 _ (show (v : ℝ) / 2 ≤ 1 / 2 by linarith [v.2.2])]
        congr 1; exact Subtype.ext (by ring)
      · rw [N7_1C.trace_eq_range] at hy; obtain ⟨v, rfl⟩ := hy
        by_cases hv0 : (v : ℝ) = 0
        · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
          rw [hc1 _ (le_refl (1 / 2 : ℝ))]
          have : v = 0 := Subtype.ext hv0
          rw [this, ← hrep_join]; congr 1; exact Subtype.ext (by norm_num)
        · refine ⟨⟨((v : ℝ) + 1) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩, ?_⟩
          have hgt : ¬ (((v : ℝ) + 1) / 2 ≤ 1 / 2) := not_le.2 (by linarith [lt_of_le_of_ne v.2.1 (Ne.symm hv0)])
          rw [hc2 _ hgt]
          congr 1; exact Subtype.ext (by ring)
  have hU'_st : U'.start = pt 0 := by
    rw [hU'_eq, N1_1J.joinC, N4_3Rep.start_ofRaw]
    rw [hc1 0 (show ((0 : unitInterval) : ℝ) ≤ 1 / 2 by norm_num)]
    have h0 : (⟨2 * ((0 : unitInterval) : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
    rw [h0, ← N1_2.run_eq_rep γ₀ 0]; exact hγ₀_st
  have hU'_fn : U'.finish = pole := by
    rw [hU'_eq, N1_1J.joinC, N4_3Rep.finish_ofRaw]
    rw [hc2 1 (show ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 by norm_num)]
    have h1 : (⟨2 * ((1 : unitInterval) : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1, ← N1_2.run_eq_rep R 1]; exact hR_fn
  have hR_cl : R.trace ⊆ closure half := by
    rw [hR_tr]; rintro _ ⟨u, rfl⟩; by_cases hu1 : (u : ℝ) < 1
    · rw [hRlt _ hu1]
      exact N1_1.pt_mem_cl (by
        show 0 ≤ (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value γ₀.finish).im
        rw [hval_fn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_nonneg (one_div_nonneg.2 (by linarith)) hze_im)
    · rw [hRge _ hu1]; exact N17_2Chart.pole_mem
  have hU'_cl : U'.trace ⊆ closure half := by
    rw [hU'_tr]; exact union_subset (hγ₀_tr_sub.trans (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid hη).1))) hR_cl
  have hU'_opp : Disjoint U'.realTrace sd.ray := by
    rw [Set.disjoint_left]; intro x hx hxr
    rcases (hU'_tr ▸ hx : realPt x ∈ γ₀.trace ∪ R.trace) with hm1 | hm2
    · exact Set.disjoint_left.1 hUopp ((N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le) hm1) hxr
    · rw [hR_tr] at hm2; obtain ⟨u, hu⟩ := hm2
      by_cases hu1 : (u : ℝ) < 1
      · rw [hRlt _ hu1] at hu
        have hEq := OnePoint.coe_injective hu
        have hpos : 0 < 1 / (1 - (u : ℝ)) := one_div_pos.2 (by linarith)
        have hre : (1 / (1 - (u : ℝ))) * (N6_3Nest.arcF η u_e).re = x := by
          have := congrArg Complex.re hEq
          have key : (1 - (u:ℝ)) / Complex.normSq (1 - ((u:ℝ):ℂ)) = (1 - (u:ℝ))⁻¹ := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.normSq_ofReal, div_mul_cancel_left₀ (by linarith : (1:ℝ) - u ≠ 0)]
          simp [hval_fn] at this; rw [key] at this; rw [one_div]; exact this
        have him : (1 / (1 - (u : ℝ))) * (N6_3Nest.arcF η u_e).im = 0 := by
          have this := congrArg Complex.im hEq
          simp [hval_fn] at this
          have h0 : (N6_3Nest.arcF η u_e).im = 0 := by
            rcases this with (h | h) | h
            · exact absurd h (by linarith : (1 : ℝ) - u ≠ 0)
            · have h' : (1 : ℝ) - u = 0 := by exact_mod_cast h
              exact absurd h' (by linarith)
            · exact h
          rw [h0, mul_zero]
        have hre_sd : (N6_3Nest.arcF η u_e).re ∈ sd.ray := by
          show 0 < sd.sign * (N6_3Nest.arcF η u_e).re
          have h1 : 0 < sd.sign * x := hxr
          rw [← hre, ← mul_assoc, mul_comm sd.sign, mul_assoc] at h1
          exact pos_of_mul_pos_right h1 hpos.le
        exact hze_not_sd ⟨hre_sd, (mul_eq_zero.1 him).resolve_left hpos.ne'⟩
      · rw [hRge _ hu1] at hu; exact OnePoint.coe_ne_infty _ hu.symm
  have hR_off_ball : ∀ z ∈ ball (0 : ℂ) η, pt z ∉ R.trace := fun z hz hm => by
    rw [hR_tr] at hm; obtain ⟨u, hu⟩ := hm
    by_cases hu1 : (u : ℝ) < 1
    · rw [hRlt _ hu1] at hu
      have hEq := OnePoint.coe_injective hu
      have h1 : η ≤ ‖z‖ := by
        rw [← hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (by linarith)), hval_fn, hze_norm]
        have hge1 : 1 ≤ 1 / (1 - (u : ℝ)) := (one_le_div (by linarith)).2 (by linarith [u.2.1])
        nlinarith
      exact not_lt.2 h1 (by simpa [mem_ball_zero_iff] using hz)
    · rw [hRge _ hu1] at hu; exact OnePoint.coe_ne_infty z hu.symm
  -- Compact tail `U.run '' Icc t₀ 1` avoids `pt 0`, so there exists `η₁ ∈ (0, η]` with `pt '' ball 0 η₁` disjoint from it!
  have htail_cl : IsClosed (U.run '' Icc t₀ 1) :=
    (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run U).mono (Icc_subset_Icc_left ht_Ioo.1.le))).isClosed
  have h0_not_tail : pt 0 ∉ U.run '' Icc t₀ 1 := by
    rintro ⟨t, ht, ht0⟩
    have h1 : t = 0 := hUs ⟨ht_Ioo.1.le.trans ht.1, ht.2⟩ unitInterval.zero_mem (ht0.trans hUh.1.symm)
    linarith [ht.1, ht_Ioo.1]
  have hpre_open : IsOpen (pt ⁻¹' (U.run '' Icc t₀ 1)ᶜ) :=
    htail_cl.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨r_t, hr_t, hrt_sub⟩ := Metric.isOpen_iff.1 hpre_open 0 h0_not_tail
  set η₁ := min η r_t
  have hη₁ : 0 < η₁ := lt_min hη hr_t
  have hγ₀_sub : γ₀.trace ⊆ U.trace := by
    show (U.part 0 t₀).trace ⊆ U.trace
    exact N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le
  have hU_in_γ₀ : ∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U.trace → pt z ∈ γ₀.trace := fun z hz ⟨t, ht, htz⟩ => by
    by_cases hle : t ≤ t₀
    · show pt z ∈ (U.part 0 t₀).trace
      rw [N15_1.trace_part U le_rfl ht_Ioo.1.le ht_Ioo.2.le]; exact ⟨t, ⟨ht.1, hle⟩, htz⟩
    · push_neg at hle
      exact absurd (htz ▸ ⟨t, ⟨hle.le, ht.2⟩, rfl⟩) (hrt_sub (ball_subset_ball (min_le_right _ _) hz))
  have htr_iff : ∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.trace ↔ pt z ∈ U.trace := fun z hz =>
    ⟨fun hm => (hU'_tr ▸ hm).elim (fun h => hγ₀_sub h)
      (fun hR => (hR_off_ball z (ball_subset_ball (min_le_left _ _) hz) hR).elim),
     fun hm => hU'_tr ▸ Or.inl (hU_in_γ₀ z hz hm)⟩
  refine ⟨hU'_s, ⟨hU'_st, hU'_fn, hU'_cl⟩, hU'_opp, η₁, hη₁, min_le_left _ _, htr_iff, fun z hz => ?_⟩
  have hopen_eq : ∀ c : Curve, c.Simple → ∀ y, y ∈ c.openTrace ↔ y ∈ c.trace ∧ y ≠ c.start ∧ y ≠ c.finish := fun c hc y => by
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩,
        fun h0 => ht.1.ne' (hc (Ioo_subset_Icc_self ht) unitInterval.zero_mem h0),
        fun h1 => ht.2.ne (hc (Ioo_subset_Icc_self ht) unitInterval.one_mem h1)⟩
    · rintro ⟨⟨t, ht, rfl⟩, h0, h1⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h => h0 (by rw [← h]; rfl)),
        lt_of_le_of_ne ht.2 (fun h => h1 (by rw [h]; rfl))⟩, rfl⟩
  rw [hopen_eq U' hU'_s, hopen_eq U hUs, hU'_st, hU'_fn, hUh.1, hUh.2.1]
  exact and_congr_left fun _ => htr_iff z hz

/-- **Intermediate-chart launch for two-angle opening**: given `U` (simple half-chord avoiding `Ioi 0`),
`γ₀ := U.through (semiNest η).inner.edge.trace`, `q_U := incident U 1`, and `q_γ := incident (radialExtend γ₀) 1`,
for ALL sufficiently small `η' > 0` (`η' < η₀`), the transition map `Ψ := InverseOn q_U.chart (closure half) ∘ q_γ.chart`
defines a valid `Launch` on `semiNest η'` for any ready word `v_U` matching `w_ref` at `0`, with:
- `Launch.localField (semiNest η') k (q_U.inPocket k h) = coordField (semiNest η').middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h`,
- and `(Launch.segment (semiNest η') M').map q_γ.chart = (M'.through (Ψ '' (semiNest η').inner.edge.trace)).map q_U.chart`! -/
theorem exists_intermediate_chart_launch {sd : Side} {k η : ℝ} (hk : 0 < k) (hη : 0 < η)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray)
    {v_U w_ref : Word} (hv : v_U.ready) (hw_ref : w_ref = Word.adjacent (v_U.cum .left 0) (v_U.cum .right 0)) :
    let γ₀ := U.through (N6_3Nest.semiNest η).inner.edge.trace
    let q_U := incident U sd.sign
    let q_γ := incident (radialExtend γ₀) sd.sign
    let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
    let Ψ_arg : ℂ → ℝ := fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)
    let L : Launch := ⟨v_U, Ψ, Ψ_arg⟩
    ∃ η₀ > 0, ∀ η' : ℝ, 0 < η' → η' < η₀ →
      let N' := N6_3Nest.semiNest η'
      q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) ∧
      L.valid N' ∧ (N37_3.idLaunch w_ref).matchesOn N' k L ∧
      (∀ h : HField, L.localField N' k (q_U.inPocket k h) =
        coordField N'.middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h) ∧
      (∀ M' : Curve, M'.start = pt 0 → M'.trace ⊆ closure half →
        (L.segment N' M').map q_γ.chart = (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart) ∧
      (∀ M' : Curve, halfChord M' → M'.Simple →
        (M'.map q_U.chart).through (q_γ.chart '' N'.inner.edge.trace) =
          (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart) ∧
      (∀ p₀ : Sph, p₀ ≠ pt 0 → ∃ η_p > 0, ∀ η'' : ℝ, 0 < η'' → η'' < min η₀ η_p →
        p₀ ∉ Ψ '' closure (onSphere (N6_3Nest.semiNest η'').inner.inside)) := by
  intro γ₀ q_U q_γ Ψ Ψ_arg L
  obtain ⟨hU's, hU'h, hU'opp, η₁, hη₁, hη₁_le, htr_iff, hop_iff⟩ := radialExtend_geom hη hUs hUh hUopp
  obtain ⟨-, hqU, hqU_s, -, -, hqU_0, hqU_1, hbaseU', hbankU'⟩ :=
    incident_side_of_free (s := sd) hUs hUh hUopp
  obtain ⟨-, hqγ, hqγ_s, -, -, hqγ_0, hqγ_1, hbaseγ', hbankγ'⟩ :=
    incident_side_of_free (s := sd) hU's hU'h hU'opp
  replace hqU_0 : q_U.chart (pt 0) = pt 0 := hqU_0
  replace hqU_1 : q_U.chart pole = pole := hqU_1
  replace hqγ_0 : q_γ.chart (pt 0) = pt 0 := hqγ_0
  replace hqγ_1 : q_γ.chart pole = pole := hqγ_1
  have hqU_pc := hqU.2.2.2.2.1.1.1.2; have hqU_pi := hqU.2.2.2.2.1.2
  have hqγ_pc := hqγ.2.2.2.2.1.1.1.2; have hqγ_pi := hqγ.2.2.2.2.1.2
  have hpfU := N4_5J.pocket_facts hqU
  have hpfγ := N4_5J.pocket_facts hqγ
  have hbaseU : q_U.chart '' sd.physicalRay = sd.physicalRay := by
    have := hbaseU'; unfold Pocket.base bank at this; rwa [hqU_s] at this
  have hbaseγ : q_γ.chart '' sd.physicalRay = sd.physicalRay := by
    have := hbaseγ'; unfold Pocket.base bank at this; rwa [hqγ_s] at this
  have hbankU : q_U.chart '' sd.opp.physicalRay = U.openTrace := hbankU'
  have hbankγ : q_γ.chart '' sd.opp.physicalRay = (radialExtend γ₀).openTrace := hbankγ'
  -- Choose `r₁ > 0` so `q_γ.chart '' (pt '' N6_3Nest.cdisk r₁) ⊆ pt '' (ball 0 η₁ ∩ Hbar)`!
  have hO_ball : IsOpen (pt '' ball (0 : ℂ) η₁) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hc0 : ContinuousWithinAt (fun z : ℂ => q_γ.chart (pt z)) Hbar 0 :=
    (hqγ_pc (pt 0) (N1_1.pt_mem_cl (show (0 : ℂ) ∈ Hbar by simp [Hbar]))).comp
      OnePoint.continuous_coe.continuousWithinAt (fun z hz => N1_1.pt_mem_cl hz)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.1 (hc0 (hO_ball.mem_nhds ⟨0, mem_ball_self hη₁, hqγ_0.symm⟩))
  -- Show `q_γ.chart '' (pt '' halfDisk r₁) ⊆ onSphere q_U.dom` by connectedness!
  have hγ_into_qU : ∀ z ∈ halfDisk r₁, localCoord q_γ.chart z ∈ points q_U.dom := by
    have hsub_off : localCoord q_γ.chart '' halfDisk r₁ ⊆ H \ U.finiteTrace := by
      rintro _ ⟨z, hz, rfl⟩
      have hzd : localCoord q_γ.chart z ∈ points q_γ.dom := hpfγ.2.2.2.1 ▸ ⟨z, hz.1, rfl⟩
      have hpt_z : pt (localCoord q_γ.chart z) = q_γ.chart (pt z) := by
        have hne : q_γ.chart (pt z) ≠ pole := fun hp => by
          obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
        exact N17_2Chart.pt_value hne
      have hz_b : localCoord q_γ.chart z ∈ ball (0 : ℂ) η₁ := by
        obtain ⟨w, hw, hwq⟩ := hr₁_sub ⟨by simpa [mem_ball_zero_iff] using hz.2, le_of_lt (show (0 : ℝ) < z.im from hz.1)⟩
        rw [OnePoint.coe_injective (hpt_z.trans hwq.symm)]; exact hw
      refine ⟨(N4_5ZR.pocket_sub_offTr hqγ hzd).1, fun hm => (N4_5ZR.pocket_sub_offTr hqγ hzd).2 ?_⟩
      exact (htr_iff _ hz_b).2 hm
    have hmeet : (localCoord q_γ.chart '' halfDisk r₁ ∩ points q_U.dom).Nonempty := by
      have hx_ray : sd.sign * (r₁ / 2) ∈ sd.ray := by
        show 0 < sd.sign * (sd.sign * (r₁ / 2)); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact half_pos hr₁
      have hqm : q_γ.chart (realPt (sd.sign * (r₁ / 2))) ∈ sd.physicalRay :=
        hbaseγ ▸ ⟨realPt (sd.sign * (r₁ / 2)), ⟨_, hx_ray, rfl⟩, rfl⟩
      obtain ⟨y₀, hy₀, hy₀q⟩ := hqm
      have hU_cl : IsClosed U.finiteTrace := (N9_8.isClosed_trace U).preimage OnePoint.continuous_coe
      have hy₀_off : (y₀ : ℂ) ∉ U.finiteTrace := fun hm => Set.disjoint_left.1 hUopp hm hy₀
      obtain ⟨δ_y, hδy, hδy_b⟩ := Metric.isOpen_iff.1 hU_cl.isOpen_compl (y₀ : ℂ) hy₀_off
      have hball_dom : ball (y₀ : ℂ) δ_y ∩ H ⊆ points q_U.dom := by
        have hmeetU : (ball (y₀ : ℂ) δ_y ∩ H ∩ points q_U.dom).Nonempty := by
          have hy₀m : realPt y₀ ∈ q_U.chart '' sd.physicalRay := by rw [hbaseU]; exact ⟨y₀, hy₀, rfl⟩
          obtain ⟨_, ⟨x_u, hxu, rfl⟩, hqxu⟩ := hy₀m
          have hO' : IsOpen (pt '' ball (y₀ : ℂ) δ_y) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
          have hcU : ContinuousWithinAt (fun z : ℂ => q_U.chart (pt z)) H (x_u : ℂ) :=
            (hqU_pc (pt (x_u : ℂ)) (N1_1.pt_mem_cl (show (x_u : ℂ) ∈ Hbar by simp [Hbar]))).comp
              OnePoint.continuous_coe.continuousWithinAt
              (fun z hz => N1_1.pt_mem_cl (le_of_lt (show (0 : ℝ) < z.im from hz)))
          obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 (hcU (hO'.mem_nhds ⟨y₀, mem_ball_self hδy, hqxu.symm⟩))
          set w₁ := (x_u : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I
          have hw₁H : w₁ ∈ H := by
            have h1 : w₁.im = ε / 2 := by
              simp only [w₁, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
                Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
            show 0 < w₁.im
            rw [h1]; exact half_pos hε
          obtain ⟨u, hu, huq⟩ := hεb ⟨by
            rw [mem_ball, dist_eq_norm, show w₁ - (x_u : ℂ) = ((ε / 2 : ℝ) : ℂ) * Complex.I by dsimp [w₁]; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε), Complex.norm_I, mul_one]; linarith, hw₁H⟩
          have hu_d : u ∈ points q_U.dom := by
            obtain ⟨v', hv', hv'e⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w₁, hw₁H, rfl⟩
            rwa [← OnePoint.coe_injective (huq.trans hv'e.symm)] at hv'
          exact ⟨u, ⟨hu, (N4_5ZR.pocket_sub_offTr hqU hu_d).1⟩, hu_d⟩
        obtain ⟨w, hw1, hw2⟩ := hmeetU
        have hcomp_eq : connectedComponentIn (H \ U.finiteTrace) w = points q_U.dom := by
          obtain ⟨z0, -, hdom⟩ := hqU.2.2.2.1
          rw [hdom] at hw2 ⊢
          exact (connectedComponentIn_eq hw2).symm
        rw [← hcomp_eq]
        exact ((convex_ball _ _).inter InteractingSLE.convex_H).isPreconnected.subset_connectedComponentIn
          hw1 (fun z ⟨hz1, hz2⟩ => ⟨hz2, hδy_b hz1⟩)
      have hcγ : ContinuousWithinAt (fun z : ℂ => q_γ.chart (pt z)) H ((sd.sign * (r₁ / 2) : ℝ) : ℂ) :=
        (hqγ_pc (pt ((sd.sign * (r₁ / 2) : ℝ) : ℂ)) (N1_1.pt_mem_cl
          (show ((sd.sign * (r₁ / 2) : ℝ) : ℂ) ∈ Hbar by simp [Hbar]))).comp
          OnePoint.continuous_coe.continuousWithinAt
          (fun z hz => N1_1.pt_mem_cl (le_of_lt (show (0 : ℝ) < z.im from hz)))
      have hO' : IsOpen (pt '' ball (y₀ : ℂ) δ_y) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
      obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 (hcγ (hO'.mem_nhds ⟨y₀, mem_ball_self hδy, hy₀q⟩))
      set τ := min (ε / 2) (r₁ / 4)
      have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
      set w₁ := ((sd.sign * (r₁ / 2) : ℝ) : ℂ) + (τ : ℂ) * Complex.I
      have hw₁_hd : w₁ ∈ halfDisk r₁ := by
        refine ⟨?_, ?_⟩
        · show 0 < w₁.im
          simp only [w₁, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
            Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
          exact hτ0
        rw [mem_ball_zero_iff]
        have habs : |sd.sign * (r₁ / 2)| = r₁ / 2 := by
          rw [abs_mul, abs_of_pos (half_pos hr₁)]; cases sd <;> simp [Side.sign]
        calc ‖w₁‖ ≤ ‖((sd.sign * (r₁ / 2) : ℝ) : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = r₁ / 2 + τ := by rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, habs, abs_of_pos hτ0]
          _ < r₁ := by linarith [min_le_right (ε / 2) (r₁ / 4)]
      obtain ⟨u, hu, huq⟩ := hεb ⟨by
        rw [mem_ball, dist_eq_norm, show w₁ - ((sd.sign * (r₁ / 2) : ℝ) : ℂ) = (τ : ℂ) * Complex.I by dsimp [w₁]; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0, Complex.norm_I, mul_one]
        linarith [min_le_left (ε / 2) (r₁ / 4)], hw₁_hd.1⟩
      have hu_eq : localCoord q_γ.chart w₁ = u := by
        have h : pt u = q_γ.chart (pt w₁) := huq
        change value (q_γ.chart (pt w₁)) = u; rw [← h]; rfl
      have huH : u ∈ H := hu_eq ▸ (N4_5ZR.pocket_sub_offTr hqγ (hpfγ.2.2.2.1 ▸ ⟨w₁, hw₁_hd.1, rfl⟩)).1
      exact ⟨u, ⟨w₁, hw₁_hd, hu_eq⟩, hball_dom ⟨hu, huH⟩⟩
    obtain ⟨w, hw1, hw2⟩ := hmeet
    have hcomp_eq : connectedComponentIn (H \ U.finiteTrace) w = points q_U.dom := by
      obtain ⟨z0, -, hdom⟩ := hqU.2.2.2.1
      rw [hdom] at hw2 ⊢
      exact (connectedComponentIn_eq hw2).symm
    have hhd_conn : IsPreconnected (halfDisk r₁) :=
      (InteractingSLE.convex_H.inter (convex_ball (0 : ℂ) r₁)).isPreconnected
    intro z hz
    rw [← hcomp_eq]
    exact (hhd_conn.image _ (hpfγ.1.continuousOn.mono fun u hu => hu.1)).subset_connectedComponentIn
      hw1 hsub_off ⟨z, hz, rfl⟩
  -- `q_γ.chart` maps `closure (pt '' halfDisk (r₁ / 2))` into `q_U.chart '' closure half`,
  -- maps `(-r₁/2, 0)` into `U.openTrace = q_U.chart '' Side.left.physicalRay` and `(0, r₁/2)` into `Side.right.physicalRay`!
  have hΨ_real : ∀ x ∈ Ioo (-(r₁ / 2)) (r₁ / 2), ∃ y : ℝ, Ψ (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨0, ?_, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
      exact (congrArg (InverseOn q_U.chart (closure half)) (hqγ_0.trans hqU_0.symm)).trans
          (N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half)
    rcases N4_5H.ray_cases sd hx0 with hsd | hopp
    · have hm : q_γ.chart (realPt x) ∈ sd.physicalRay := hbaseγ ▸ ⟨realPt x, ⟨x, hsd, rfl⟩, rfl⟩
      rw [← hbaseU] at hm; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
      refine ⟨y, ?_, fun hx_n => ?_, fun hx_p => ?_⟩
      · change InverseOn q_U.chart (closure half) (q_γ.chart (realPt x)) = realPt y
        rw [← hqy, N6_6Branch.inverse_at hqU (N9_8.realPt_mem_closure_half y)]
      · cases sd <;> simp [Side.ray, Side.sign] at hsd hy <;> linarith
      · cases sd <;> simp [Side.ray, Side.sign] at hsd hy <;> linarith
    · have hm : q_γ.chart (realPt x) ∈ (radialExtend γ₀).openTrace := hbankγ ▸ ⟨realPt x, ⟨x, hopp, rfl⟩, rfl⟩
      have hxb : dist (x : ℂ) 0 < r₁ := by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      obtain ⟨w, hw, hwq⟩ := hr₁_sub ⟨hxb, by simp [Hbar]⟩
      have hmU : q_γ.chart (realPt x) ∈ U.openTrace := by
        have h : pt w = q_γ.chart (realPt x) := hwq
        rw [← h] at hm ⊢; exact (hop_iff w hw).1 hm
      rw [← hbankU] at hmU; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hmU
      refine ⟨y, ?_, fun hx_n => ?_, fun hx_p => ?_⟩
      · change InverseOn q_U.chart (closure half) (q_γ.chart (realPt x)) = realPt y
        rw [← hqy, N6_6Branch.inverse_at hqU (N9_8.realPt_mem_closure_half y)]
      · cases sd <;> simp [Side.ray, Side.sign, Side.opp] at hopp hy <;> linarith
      · cases sd <;> simp [Side.ray, Side.sign, Side.opp] at hopp hy <;> linarith
  -- `Ψ` is holomorphic & injective on `halfDisk (r₁ / 2)`, continuous on `cdisk (r₁ / 2)`, real on `(-r₁/2, r₁/2)`,
  -- and `Ψ_arg` is a lift on `halfDisk (r₁ / 2)` tending to `0` at EVERY `x ∈ (-r₁/2, r₁/2)` (by `N15_4.chart_reflection`!)!
  have hcl_into_qU : MapsTo q_γ.chart (pt '' N6_3Nest.cdisk (r₁ / 2)) (q_U.chart '' closure half) := by
    rw [N6_6Branch.closed_image hqU, ← N6_3Nest.closure_semi (half_pos hr₁)]
    have h1 : q_γ.chart '' (pt '' halfDisk (r₁ / 2)) ⊆ onSphere q_U.dom := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
      have hne : q_γ.chart (pt z) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      rw [← N17_2Chart.pt_value hne]; exact ⟨_, hγ_into_qU z hz1, rfl⟩
    intro y hy
    have hsub_cl : closure (pt '' halfDisk (r₁ / 2)) ⊆ closure half :=
      closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩)
    exact closure_mono h1 ((hqγ_pc.mono hsub_cl).image_closure (mem_image_of_mem _ hy))
  have hinvU_c : ContinuousOn (InverseOn q_U.chart (closure half)) (q_U.chart '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hqU_pc hqU_pi
  have hinvU_i : InjOn (InverseOn q_U.chart (closure half)) (q_U.chart '' closure half) := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    rw [N6_6Branch.inverse_at hqU hz₁, N6_6Branch.inverse_at hqU hz₂] at heq; rw [heq]
  have hΨ_cont_cd : ContinuousOn (localCoord Ψ) (N6_3Nest.cdisk (r₁ / 2)) := by
    intro z hz
    have hc1 : ContinuousWithinAt (fun w : ℂ => Ψ (pt w)) (N6_3Nest.cdisk (r₁ / 2)) z :=
      ((hinvU_c.comp (hqγ_pc.mono (by rw [← N6_3Nest.closure_semi (half_pos hr₁)]; exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu.1, rfl⟩)))
        hcl_into_qU) (pt z) ⟨z, hz, rfl⟩).comp OnePoint.continuous_coe.continuousWithinAt (fun w hw => ⟨w, hw, rfl⟩)
    have hne : Ψ (pt z) ≠ pole := fun hp => by
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU ⟨z, hz, rfl⟩
      have hζp : ζ = pole := by
        change InverseOn q_U.chart (closure half) (q_γ.chart (pt z)) = pole at hp
        rwa [← hζq, N6_6Branch.inverse_at hqU hζ] at hp
      have hγp : q_γ.chart (pt z) = pole := by rw [← hζq, hζp, hqU_1]
      exact OnePoint.coe_ne_infty z (hqγ_pi (N1_1.pt_mem_cl hz.1) N17_2Chart.pole_mem (hγp.trans hqγ_1.symm))
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => Ψ (pt w)) (N4_5.continuousAt_value hne) hc1
  have hΨ_maps_hd : MapsTo (localCoord Ψ) (halfDisk (r₁ / 2)) H := fun z hz => by
    have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
    have hzd : localCoord q_γ.chart z ∈ points q_U.dom := hγ_into_qU z hz1
    obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hzd
    have hneγ : q_γ.chart (pt z) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hneU : q_U.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hqeq : q_γ.chart (pt z) = q_U.chart (pt ζ) := by
      rw [← N17_2Chart.pt_value hneγ, ← N17_2Chart.pt_value hneU]; exact congrArg pt hζeq.symm
    change (value (InverseOn q_U.chart (closure half) (q_γ.chart (pt z)))).im > 0
    rw [hqeq, N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)]; simpa [value, pt, QuantumZipper.H] using hζH
  have hΨ_diff_hd : DifferentiableOn ℂ (localCoord Ψ) (halfDisk (r₁ / 2)) := by
    intro z hz
    have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
    have hzd : localCoord q_γ.chart z ∈ points q_U.dom := hγ_into_qU z hz1
    obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hzd
    have hda_U : DifferentiableAt ℂ (localCoord q_U.chart) ζ := (hpfU.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hda_γ : DifferentiableAt ℂ (localCoord q_γ.chart) z := (hpfγ.1 z hz.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz.1)
    have hcont_inv : ContinuousAt (localCoord (InverseOn q_U.chart (closure half))) (localCoord q_γ.chart z) := by
      have hc1 := hinvU_c.continuousAt (by rw [N6_6Branch.closed_image hqU]; exact Filter.mem_of_superset ((N37_3.isOpen_onSphere q_U.dom).mem_nhds ⟨_, hzd, rfl⟩) subset_closure)
      have hneU : q_U.chart (pt ζ) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hne_i : InverseOn q_U.chart (closure half) (pt (localCoord q_γ.chart z)) ≠ pole := by
        rw [← hζeq]
        show InverseOn q_U.chart (closure half) (pt (value (q_U.chart (pt ζ)))) ≠ pole
        rw [N17_2Chart.pt_value hneU, N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)]; exact OnePoint.coe_ne_infty ζ
      exact ((N4_5.continuousAt_value hne_i).comp hc1).comp OnePoint.continuous_coe.continuousAt
    have hleft : LeftInvOn (localCoord (InverseOn q_U.chart (closure half))) (localCoord q_U.chart) H := fun u hu => by
      have hne : q_U.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      show value (InverseOn q_U.chart (closure half) (pt (value (q_U.chart (pt u))))) = u
      rw [N17_2Chart.pt_value hne, N6_6Branch.inverse_at hqU (subset_closure ⟨u, hu, rfl⟩)]; rfl
    have hright : RightInvOn (localCoord (InverseOn q_U.chart (closure half))) (localCoord q_U.chart) (points q_U.dom) := fun v' hv' => by
      obtain ⟨u, hu, rfl⟩ := hpfU.2.2.2.1.symm ▸ hv'; rw [hleft hu]
    have hinv_hd : HasDerivAt (localCoord (InverseOn q_U.chart (closure half))) (deriv (localCoord q_U.chart) ζ)⁻¹ (localCoord q_γ.chart z) :=
      HasDerivAt.of_local_left_inverse hcont_inv (by rw [← hζeq, hleft hζH]; exact hda_U.hasDerivAt)
        (QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hpfU.1 hpfU.2.2.1 hζH)
        (Filter.eventually_of_mem (q_U.dom.isOpen.mem_nhds hzd) fun v' hv' => hright hv')
    have heq_nb : localCoord Ψ =ᶠ[𝓝 z] (localCoord (InverseOn q_U.chart (closure half)) ∘ localCoord q_γ.chart) := by
      filter_upwards [(N26_2.isOpen_halfDisk (r₁ / 2)).mem_nhds hz] with u hu
      have hneγ : q_γ.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu.1, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt u))) =
        value (InverseOn q_U.chart (closure half) (pt (value (q_γ.chart (pt u)))))
      rw [N17_2Chart.pt_value hneγ]
    exact ((hinv_hd.comp z hda_γ.hasDerivAt).congr_of_eventuallyEq heq_nb).differentiableAt.differentiableWithinAt
  have hΨ_inj_hd : InjOn (localCoord Ψ) (halfDisk (r₁ / 2)) := fun z₁ hz₁ z₂ hz₂ heq => by
    have hne : ∀ z ∈ halfDisk (r₁ / 2), Ψ (pt z) ≠ pole := fun z hz hp => by
      have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
      obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU z hz1
      have hneγ : q_γ.chart (pt z) ≠ pole := fun h => by
        obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans h)
      have hneU : q_U.chart (pt ζ) ≠ pole := fun h => by
        obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans h)
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt z)) = pole at hp
      rw [← N17_2Chart.pt_value hneγ, show value (q_γ.chart (pt z)) = value (q_U.chart (pt ζ)) from hζeq.symm,
        N17_2Chart.pt_value hneU,
        N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)] at hp
      exact OnePoint.coe_ne_infty ζ hp
    have h1 : Ψ (pt z₁) = Ψ (pt z₂) := by rw [← N17_2Chart.pt_value (hne z₁ hz₁), ← N17_2Chart.pt_value (hne z₂ hz₂)]; exact congrArg pt heq
    have h2 : q_γ.chart (pt z₁) = q_γ.chart (pt z₂) :=
      hinvU_i (hcl_into_qU ⟨z₁, N6_3Nest.halfDisk_sub_cdisk _ hz₁, rfl⟩)
        (hcl_into_qU ⟨z₂, N6_3Nest.halfDisk_sub_cdisk _ hz₂, rfl⟩) h1
    exact OnePoint.coe_injective (hqγ_pi (subset_closure ⟨z₁, hz₁.1, rfl⟩) (subset_closure ⟨z₂, hz₂.1, rfl⟩) h2)
  -- `Ψ_arg` is a lift of `localCoord Ψ` on `halfDisk (r₁ / 2)` AND tends to `0` on `(-r₁ / 2, r₁ / 2)`!
  have hΨ_lift : Lift (halfDisk (r₁ / 2)) (localCoord Ψ) Ψ_arg := by
    refine ⟨(hpfγ.2.2.2.2.mono fun z hz => hz.1).sub (hpfU.2.2.2.2.comp hΨ_diff_hd.continuousOn hΨ_maps_hd), fun z hz => ?_⟩
    set ζ := localCoord Ψ z
    have hζH : ζ ∈ H := hΨ_maps_hd hz
    have hqζ : localCoord q_U.chart ζ = localCoord q_γ.chart z := by
      have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
      obtain ⟨ζ', hζ'H, hζ'eq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU z hz1
      have hneγ : q_γ.chart (pt z) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hneU : q_U.chart (pt ζ') ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ', hζ'H, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hζeq' : ζ = ζ' := by
        change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt z))) = ζ'
        rw [← N17_2Chart.pt_value hneγ, show value (q_γ.chart (pt z)) = value (q_U.chart (pt ζ')) from hζ'eq.symm,
          N17_2Chart.pt_value hneU,
          N6_6Branch.inverse_at hqU (subset_closure ⟨ζ', hζ'H, rfl⟩)]; rfl
      rw [hζeq', hζ'eq]
    have hda_U := (hpfU.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hda_Ψ := (hΨ_diff_hd z hz).differentiableAt ((N26_2.isOpen_halfDisk (r₁ / 2)).mem_nhds hz)
    have hcomp_eq : (localCoord q_U.chart ∘ localCoord Ψ) =ᶠ[𝓝 z] localCoord q_γ.chart := by
      filter_upwards [(N26_2.isOpen_halfDisk (r₁ / 2)).mem_nhds hz] with u hu
      have hu1 : u ∈ halfDisk r₁ := ⟨hu.1, ball_subset_ball (by linarith) hu.2⟩
      obtain ⟨ζ', hζ'H, hζ'eq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU u hu1
      have hneγ : q_γ.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu.1, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      have hneU : q_U.chart (pt ζ') ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ', hζ'H, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      have h1 : localCoord Ψ u = ζ' := by
        change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt u))) = ζ'
        rw [← N17_2Chart.pt_value hneγ, show value (q_γ.chart (pt u)) = value (q_U.chart (pt ζ')) from hζ'eq.symm,
          N17_2Chart.pt_value hneU,
          N6_6Branch.inverse_at hqU (subset_closure ⟨ζ', hζ'H, rfl⟩)]; rfl
      show localCoord q_U.chart (localCoord Ψ u) = localCoord q_γ.chart u
      rw [h1]; exact hζ'eq
    have hprod := ((hda_U.hasDerivAt.comp z hda_Ψ.hasDerivAt).congr_of_eventuallyEq hcomp_eq.symm).deriv
    obtain ⟨hne_γ, harg_γ⟩ := hqγ.2.2.2.2.2.2.2.2.2.1.2 z hz.1
    obtain ⟨hne_U, harg_U⟩ := hqU.2.2.2.2.2.2.2.2.2.1.2 ζ hζH
    have hd_Ψ : deriv (localCoord Ψ) z = (deriv (localCoord q_U.chart) ζ)⁻¹ * deriv (localCoord q_γ.chart) z :=
      by rw [hprod, ← mul_assoc, inv_mul_cancel₀ hne_U, one_mul]
    rw [hd_Ψ]
    refine ⟨mul_ne_zero (inv_ne_zero hne_U) hne_γ, ?_⟩
    rw [norm_mul, norm_inv]
    have hcis_sub : cis (q_γ.arg z - q_U.arg ζ) = cis (q_γ.arg z) * (cis (q_U.arg ζ))⁻¹ := by
      unfold cis; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [show Ψ_arg z = q_γ.arg z - q_U.arg ζ from rfl, hcis_sub,
      show ((‖deriv (localCoord q_U.chart) ζ‖⁻¹ * ‖deriv (localCoord q_γ.chart) z‖ : ℝ) : ℂ) =
        ((‖deriv (localCoord q_U.chart) ζ‖ : ℂ))⁻¹ * (‖deriv (localCoord q_γ.chart) z‖ : ℂ) by push_cast; ring]
    calc (deriv (localCoord q_U.chart) ζ)⁻¹ * deriv (localCoord q_γ.chart) z
        = ((‖deriv (localCoord q_U.chart) ζ‖ : ℂ) * cis (q_U.arg ζ))⁻¹ * ((‖deriv (localCoord q_γ.chart) z‖ : ℂ) * cis (q_γ.arg z)) := by
            rw [← harg_U, ← harg_γ]
      _ = ((‖deriv (localCoord q_U.chart) ζ‖ : ℂ)⁻¹ * (‖deriv (localCoord q_γ.chart) z‖ : ℂ)) *
            (cis (q_γ.arg z) * (cis (q_U.arg ζ))⁻¹) := by rw [mul_inv]; ring
  -- By Schwarz reflection (`BasicsReflection`) of `localCoord Ψ` on `ball 0 (r₁ / 2)` + `N6_4.anchored_turn` from `r₁ / 4 > 0`:
  have hΨ_arg_0 : ∀ x ∈ Ioo (-(r₁ / 2)) (r₁ / 2), Tendsto Ψ_arg (𝓝[halfDisk (r₁ / 2)] (x : ℂ)) (𝓝 0) := by
    have hreg : ∀ x ∈ Ioo (-(r₁ / 2)) (r₁ / 2), N6_4.TurnRegular (localCoord Ψ) Ψ_arg x := fun x hx => by
      let ρ := min (x - (-(r₁ / 2))) ((r₁ / 2) - x)
      have hρ : 0 < ρ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      have hb_sub : ball (x : ℂ) ρ ∩ H ⊆ halfDisk (r₁ / 2) := fun z ⟨hz1, hz2⟩ => ⟨hz2, by
        rw [mem_ball_zero_iff]
        have h1 : ‖z - (x : ℂ)‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz1
        have h2 : |x| + ρ ≤ r₁ / 2 := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; linarith [min_le_right (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
          · rw [abs_of_neg hx0]; linarith [min_le_left (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
        calc ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_le_norm_sub_add z (x : ℂ)
          _ < ρ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ r₁ / 2 := by linarith⟩
      have hcd_sub : Hbar ∩ ball (x : ℂ) ρ ⊆ N6_3Nest.cdisk (r₁ / 2) := fun z ⟨hz1, hz2⟩ => ⟨hz1, by
        have h1 : ‖z - (x : ℂ)‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz2
        have h2 : |x| + ρ ≤ r₁ / 2 := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; linarith [min_le_right (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
          · rw [abs_of_neg hx0]; linarith [min_le_left (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
        calc ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_le_norm_sub_add z (x : ℂ)
          _ ≤ ρ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ r₁ / 2 := by linarith⟩
      have hreal_b : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (localCoord Ψ z).im = 0 := fun z hz hz0 => by
        have hz_re : z.re ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := by
          have h1 : |z.re - x| < ρ := (Complex.abs_re_le_norm (z - (x : ℂ))).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
          rw [abs_lt] at h1; constructor <;> linarith [min_le_left (x - (-(r₁ / 2))) ((r₁ / 2) - x), min_le_right (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
        obtain ⟨y, hy, -, -⟩ := hΨ_real z.re hz_re
        rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz0])]
        change (value (Ψ (realPt z.re))).im = 0; rw [hy]; simp [realPt, value, pt]
      obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension
        (hΨ_diff_hd.mono (by rw [inter_comm]; exact hb_sub)) (hΨ_cont_cd.mono hcd_sub) hreal_b
      have hGΨ : EqOn G (localCoord Ψ) (ball (x : ℂ) ρ ∩ H) := fun z hz => hGe ⟨le_of_lt (show (0:ℝ) < z.im from hz.2), hz.1⟩
      refine ⟨ρ, hρ, G, ⟨hΨ_lift.1.mono hb_sub, fun z hz => hΨ_lift.2 z (hb_sub hz)⟩, hGd, hGΨ,
        fun z hz hz0 => by rw [hGe ⟨hz0.symm.le, hz⟩]; exact hreal_b z hz hz0,
        (hΨ_maps_hd.mono_left hb_sub).congr hGΨ.symm, (hΨ_inj_hd.mono hb_sub).congr hGΨ.symm⟩
    have hanc : Tendsto Ψ_arg (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝 0) := by
      have hx_ray : sd.sign * (r₁ / 4) ∈ sd.ray := by
        show 0 < sd.sign * (sd.sign * (r₁ / 4)); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; positivity
      have hx_in : sd.sign * (r₁ / 4) ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := by
        cases sd <;> simp [Side.sign] <;> constructor <;> linarith
      obtain ⟨y, hy, hneg, hpos⟩ := hΨ_real (sd.sign * (r₁ / 4)) hx_in
      have hy_ray : y ∈ sd.ray := by
        cases sd with
        | right => simp [Side.ray, Side.sign] at *; exact hpos (by positivity)
        | left => simp [Side.ray, Side.sign] at *; exact hneg (by linarith)
      have h1 : Tendsto q_γ.arg (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝 0) := by
        have h := hqγ.2.2.2.2.2.2.2.2.2.2; rw [hqγ_s] at h; exact h _ hx_ray
      have h2 : Tendsto (localCoord Ψ) (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝[H] (y : ℂ)) := by
        have habs : |sd.sign * (r₁ / 4)| = r₁ / 4 := by
          rw [abs_mul, abs_of_pos (show 0 < r₁ / 4 by linarith)]; cases sd <;> simp [Side.sign]
        have hmem_nh : halfDisk (r₁ / 2) ∈ 𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ)) :=
          Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds
            (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, habs]; linarith)))
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.eventually_of_mem hmem_nh fun z hz => hΨ_maps_hd hz⟩
        have hval : localCoord Ψ ((sd.sign * (r₁ / 4) : ℝ) : ℂ) = (y : ℂ) := by
          change value (Ψ (realPt (sd.sign * (r₁ / 4)))) = (y : ℂ); rw [hy]; rfl
        have hc := (hΨ_cont_cd ((sd.sign * (r₁ / 4) : ℝ) : ℂ) ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, habs]; linarith⟩).tendsto
        rw [hval] at hc
        exact hc.mono_left (nhdsWithin_le_of_mem (Filter.mem_of_superset hmem_nh (N6_3Nest.halfDisk_sub_cdisk _)))
      have h3 : Tendsto (fun z => q_U.arg (localCoord Ψ z)) (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝 0) := by
        have h3' : Tendsto q_U.arg (𝓝[H] (y : ℂ)) (𝓝 0) := by
          have h := hqU.2.2.2.2.2.2.2.2.2.2; rw [hqU_s] at h; exact h y hy_ray
        exact h3'.comp h2
      simpa only [sub_zero] using h1.sub h3
    intro x hx
    have hx_in : sd.sign * (r₁ / 4) ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := by
      cases sd <;> simp [Side.sign] <;> constructor <;> linarith
    exact (N6_4.anchored_turn hreg hx_in hanc x hx).mono_left
      (nhdsWithin_mono _ fun z hz => hz.1)
  -- Pick `η₀ > 0` small enough that `3 * η₀ < r₁ / 2` AND `L.wall '' Ioo (-3η₀) (3η₀)` avoids all nonzero marks of `v_U`!
  have hmk_v : (v_U.marks \ {0}).Finite := (N4_1.marks_finite v_U).subset diff_subset
  have hcont_w : ContinuousOn L.wall (Ioo (-(r₁ / 2)) (r₁ / 2)) :=
    Complex.continuous_re.continuousOn.comp
      (hΨ_cont_cd.comp Complex.continuous_ofReal.continuousOn fun x hx =>
        ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 hx).le⟩)
      (fun _ _ => mem_univ _)
  have h0_w : L.wall 0 = 0 := by
    obtain ⟨y, hy, -, -⟩ := hΨ_real 0 ⟨by linarith, by linarith⟩
    have : Ψ (pt 0) = pt 0 := by
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
      exact (congrArg (InverseOn q_U.chart (closure half)) (hqγ_0.trans hqU_0.symm)).trans
          (N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half)
    show (value (Ψ (pt 0))).re = 0; rw [this]; simp [value, pt]
  obtain ⟨δ_m, hδm, hδm_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont_w 0 ⟨by linarith, by linarith⟩) (hmk_v.isClosed.isOpen_compl.mem_nhds (by simp [h0_w])))
  refine ⟨min (r₁ / 2) δ_m / 4, by positivity, fun η' hη' hη'_lt => ?_⟩
  set N' := N6_3Nest.semiNest η'
  have hN' : N'.valid := N6_3Nest.semiNest_valid hη'
  have h3η' : 3 * η' < min (r₁ / 2) δ_m := by linarith
  have h3η'_r : 3 * η' < r₁ / 2 := h3η'.trans_le (min_le_left _ _)
  have h3η'_δ : 3 * η' < δ_m := h3η'.trans_le (min_le_right _ _)
  have hcl_sub_cd : closure (onSphere N'.outer.inside) ⊆ pt '' N6_3Nest.cdisk (r₁ / 2) := by
    have h1 : closure (onSphere N'.outer.inside) = pt '' N6_3Nest.cdisk (3 * η') := by
      change closure (onSphere (hCap (3 * η'))) = pt '' N6_3Nest.cdisk (3 * η')
      rw [N6_3Nest.onSphere_hCap]
      exact N6_3Nest.closure_semi (show 0 < 3 * η' by linarith)
    rw [h1]; exact image_mono fun z hz => ⟨hz.1, hz.2.trans h3η'_r.le⟩
  have hout_sub_hd : points N'.outer.inside ⊆ halfDisk (r₁ / 2) := fun z hz => by
    have h1 : z ∈ halfDisk (3 * η') := by
      have h2 : pt z ∈ onSphere (hCap (3 * η')) := ⟨z, hz, rfl⟩
      rw [N6_3Nest.onSphere_hCap] at h2
      obtain ⟨w, hw, hwz⟩ := h2
      rwa [← OnePoint.coe_injective hwz]
    exact ⟨h1.1, ball_subset_ball h3η'_r.le h1.2⟩
  have hflat_sub : N'.outer.flat ⊆ Ioo (-(r₁ / 2)) (r₁ / 2) := fun x hx => by
    have : x ∈ Icc (-(3 * η')) (3 * η') := by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat] using hx
    constructor <;> linarith [this.1, this.2]
  have hball_im : q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hcl_sub_cd hy
    have hz_r1 : dist z 0 < r₁ := by rw [dist_zero_right]; linarith [hz.2]
    obtain ⟨w, hw, hwq⟩ := hr₁_sub ⟨hz_r1, hz.1⟩
    have hwH : w ∈ Hbar := N1_1.mem_closure_half (hwq ▸
      closure_mono (show onSphere q_γ.dom ⊆ half by
        rintro _ ⟨u, hu, rfl⟩; exact ⟨u, (N9_8.dom_subset hqγ hu).1, rfl⟩)
        (ChartChoice.chart_mem_closure hqγ.2.2.2.2.1 (N1_1.pt_mem_cl hz.1)))
    exact ⟨w, ⟨ball_subset_ball hη₁_le hw, hwH⟩, hwq⟩
  have hL_valid : L.valid N' := by
    have hwall_eq : ∀ x ∈ N'.outer.flat, Ψ (realPt x) = realPt (L.wall x) := fun x hx => by
      obtain ⟨y, hy, -, -⟩ := hΨ_real x (hflat_sub hx)
      have : L.wall x = y := by show (value (Ψ (realPt x))).re = y; rw [hy]; simp [realPt, value, pt]
      rw [this, hy]
    have hwall_inj : InjOn L.wall N'.outer.flat := fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 : Ψ (realPt x₁) = Ψ (realPt x₂) := (hwall_eq x₁ hx₁).trans ((congrArg realPt heq).trans (hwall_eq x₂ hx₂).symm)
      have h2 := hinvU_i (hcl_into_qU ⟨(x₁ : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 (hflat_sub hx₁)).le⟩, rfl⟩)
        (hcl_into_qU ⟨(x₂ : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 (hflat_sub hx₂)).le⟩, rfl⟩) h1
      exact N61_1.realPt_injective (hqγ_pi (N9_8.realPt_mem_closure_half x₁) (N9_8.realPt_mem_closure_half x₂) h2)
    have hwall_mono : StrictMonoOn L.wall N'.outer.flat := by
      have hflat_eq : N'.outer.flat = Icc (-(3 * η')) (3 * η') := by simp [N', N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat]
      rw [hflat_eq] at hwall_inj ⊢
      rcases (hcont_w.mono (hflat_eq ▸ hflat_sub)).strictMonoOn_of_injOn_Icc' (by linarith) hwall_inj with hm | ha
      · exact hm
      · exfalso
        obtain ⟨y, hy, -, hyp⟩ := hΨ_real η' ⟨by linarith, by linarith⟩
        have h1 : L.wall η' = y := by show (value (Ψ (realPt η'))).re = y; rw [hy]; simp [realPt, value, pt]
        have := ha ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη'
        linarith [h0_w, hyp hη']
    refine ⟨hv, by
        change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
        exact (congrArg (InverseOn q_U.chart (closure half)) (hqγ_0.trans hqU_0.symm)).trans
          (N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half),
      (hinvU_c.comp (hqγ_pc.mono (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1)))
        (hcl_into_qU.mono_left hcl_sub_cd)),
      (hinvU_i.comp (hqγ_pi.mono (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1)))
        (hcl_into_qU.mono_left hcl_sub_cd)),
      fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hy
        have h1 : localCoord Ψ z ∈ H := hΨ_maps_hd (hout_sub_hd hz)
        have hne : Ψ (pt z) ≠ pole := fun hp => by
          obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd (subset_closure ⟨z, hz, rfl⟩))
          change InverseOn q_U.chart (closure half) (q_γ.chart (pt z)) = pole at hp
          rw [← hζq, N6_6Branch.inverse_at hqU hζ] at hp
          exact OnePoint.coe_ne_infty z (hqγ_pi (subset_closure ⟨z, (hout_sub_hd hz).1, rfl⟩) N17_2Chart.pole_mem
            (hζq.symm.trans ((congrArg q_U.chart hp).trans hqU_1) |>.trans hqγ_1.symm))
        show Ψ (pt z) ∈ half
        rw [← N17_2Chart.pt_value hne]; exact ⟨_, h1, rfl⟩,
      fun ⟨y, hy, hp⟩ => by
        obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
        change InverseOn q_U.chart (closure half) (q_γ.chart y) = pole at hp
        rw [← hζq, N6_6Branch.inverse_at hqU hζ] at hp
        have hγp : q_γ.chart y = pole := by rw [← hζq, hp, hqU_1]
        have hyp : y = pole := hqγ_pi (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1) hy) N17_2Chart.pole_mem (hγp.trans hqγ_1.symm)
        exact hN'.2.2.1.2.2.2.2.2.2.2 (hyp ▸ hy),
      hΨ_diff_hd.mono hout_sub_hd, ⟨hΨ_lift.1.mono hout_sub_hd, fun z hz => hΨ_lift.2 z (hout_sub_hd hz)⟩,
      hwall_mono, hwall_eq⟩
  have hmatch : (N37_3.idLaunch w_ref).matchesOn N' k L := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * η')) (3 * η') := by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_r : x ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := ⟨by linarith [hx_I.1], by linarith [hx_I.2]⟩
    have hx_d : dist x 0 < δ_m := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    set y := L.wall x
    have hy_nm : y ≠ 0 → y ∉ v_U.marks := fun hne hm => hδm_sub ⟨hx_d, hx_r⟩ ⟨hm, hne⟩
    have hy_0 : y = 0 ↔ x = 0 := by
      constructor
      · intro hy0; by_contra hne
        obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_r
        have : y = y' := by show (value (Ψ (realPt x))).re = y'; rw [hy']; simp [realPt, value, pt]
        rw [this] at hy0
        rcases lt_or_gt_of_ne hne with hn | hp
        · linarith [hneg hn]
        · linarith [hpos hp]
      · intro hx0; show L.wall x = 0; rw [hx0]; exact h0_w
    have hw_eq : (N37_3.idLaunch w_ref).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
    refine ⟨?_, ⟨0, tendsto_const_nhds, (hΨ_arg_0 x hx_r).mono_left (nhdsWithin_mono _ hout_sub_hd)⟩, ?_⟩
    · rw [hw_eq]; constructor
      · intro hm
        have hx0 : x = 0 := by
          have : w_ref.marks = {0} := by
            rw [hw_ref]; ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
            exact eq_comm
          change x ∈ w_ref.marks at hm
          rwa [this, mem_singleton_iff] at hm
        rw [hy_0.2 hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        exact hy_nm (mt hy_0.1 (fun h0 => hne (h0 ▸ mem_insert 0 _))) hm
    · intro hnm; rw [hw_eq] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
      have hy0 : y ≠ 0 := mt hy_0.1 hx0
      obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_r
      have hy_eq : y = y' := by show (value (Ψ (realPt x))).re = y'; rw [hy']; simp [realPt, value, pt]
      rw [show (N37_3.idLaunch w_ref).word = Word.adjacent (v_U.cum Side.left 0) (v_U.cum Side.right 0) from hw_ref,
        show L.word = v_U from rfl]
      rw [N6_3Nest.adj_heights]
      by_cases hlt : x < 0
      · have hyn : y < 0 := hy_eq ▸ hneg hlt
        rw [if_pos hlt, N5_3.heights_left hv.1 k hyn (fun i hi => hy_nm hy0 (Or.inr (Or.inl ⟨i, hi⟩)))]
        have hc : v_U.cum .left |y| = v_U.cum .left 0 := by
          change (∑ i : Fin v_U.left.length, if |(v_U.left.get i).1| ≤ |y| then (v_U.left.get i).2 else 0) =
            ∑ i : Fin v_U.left.length, if |(v_U.left.get i).1| ≤ 0 then (v_U.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (abs_nonneg y)⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi_ne : (v_U.left.get i).1 ≠ 0 := abs_pos.1 hne0
          have hxi_le0 : (v_U.left.get i).1 ≤ 0 := hv.1.2.1 i
          have hxi_in : (v_U.left.get i).1 ∈ Icc y 0 :=
            ⟨by rw [abs_of_nonpos hxi_le0, abs_of_neg hyn] at hle; linarith, hxi_le0⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hlt.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hx_I.1], by linarith [hu.2, hr₁]⟩))
            (by rw [h0_w]; exact hxi_in)
          exact hδm_sub ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.1],
            ⟨by linarith [ht.1, hx_I.1], by linarith [ht.2, hr₁]⟩⟩ ⟨htw ▸ N6_4.mem_marks_left i, htw ▸ hxi_ne⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
      · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        have hyp : 0 < y := hy_eq ▸ hpos hxp
        rw [if_neg hlt, N5_3.heights_right hv.1 k hyp.le]
        have hc : v_U.cum .right y = v_U.cum .right 0 := by
          change (∑ i : Fin v_U.right.length, if |(v_U.right.get i).1| ≤ y then (v_U.right.get i).2 else 0) =
            ∑ i : Fin v_U.right.length, if |(v_U.right.get i).1| ≤ 0 then (v_U.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hyp.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi_ne : (v_U.right.get i).1 ≠ 0 := abs_pos.1 hne0
          have hxi_ge0 : 0 ≤ (v_U.right.get i).1 := hv.1.2.2.2 i
          have hxi_in : (v_U.right.get i).1 ∈ Icc 0 y := ⟨hxi_ge0, by rw [abs_of_nonneg hxi_ge0] at hle; linarith⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hxp.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hr₁], by linarith [hu.2, hx_I.2]⟩))
            (by rw [h0_w]; exact hxi_in)
          exact hδm_sub ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.2],
            ⟨by linarith [ht.1, hr₁], by linarith [ht.2, hx_I.2]⟩⟩ ⟨htw ▸ N6_4.mem_marks_right i, htw ▸ hxi_ne⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
  refine ⟨hball_im, hL_valid, hmatch, fun h => ?_, fun M' hM'0 hM'tr => ?_, fun M' hM'h hM's => ?_, fun p₀ hp₀ => ?_⟩
  · -- Field identity: `L.localField N' k (q_U.inPocket k h) = coordField N'.middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h`!
    have hmid_sub_hd : points N'.middle.inside ⊆ halfDisk (r₁ / 2) :=
      (N4_1.middle_subset_outer hN').trans hout_sub_hd
    unfold Launch.localField Pocket.inPocket coordField
    change pullAdd N'.middle.inside (localCoord Ψ) ((fun _ => -chi k) * Ψ_arg)
        (pullAdd hWin (localCoord q_U.chart) ((fun _ => -chi k) * q_U.arg) h) =
      pullAdd N'.middle.inside (localCoord q_γ.chart) (fun z => -chi k * q_γ.arg z) h
    rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) hpfU.1 hpfU.2.2.1 hpfU.2.1 (continuousOn_const.mul hpfU.2.2.2.2)
      (hΨ_diff_hd.mono hmid_sub_hd) (hΨ_inj_hd.mono hmid_sub_hd) (hΨ_maps_hd.mono_left hmid_sub_hd)
      (continuousOn_const.mul (hΨ_lift.1.mono hmid_sub_hd))]
    refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => ?_) (fun z _ => by simp only [L, Ψ_arg, Function.comp_apply, Pi.mul_apply]; ring)
    have hz1 : z ∈ halfDisk r₁ := ⟨(hmid_sub_hd hz).1, ball_subset_ball (by linarith) (hmid_sub_hd hz).2⟩
    obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU z hz1
    have hneγ : q_γ.chart (pt z) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, (hmid_sub_hd hz).1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hneU : q_U.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have h1 : localCoord Ψ z = ζ := by
      change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt z))) = ζ
      rw [← N17_2Chart.pt_value hneγ, show value (q_γ.chart (pt z)) = value (q_U.chart (pt ζ)) from hζeq.symm,
        N17_2Chart.pt_value hneU,
        N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)]; rfl
    simp only [Function.comp_apply, h1, hζeq]
  · -- Segment restoration: `(L.segment N' M').map q_γ.chart = (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart`
    -- and `(M'.map q_U.chart).through (q_γ.chart '' N'.inner.edge.trace) = (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart`!
    have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
    have hseg_tr : (M'.through (Ψ '' N'.inner.edge.trace)).trace ⊆ Ψ '' closure (onSphere N'.outer.inside) :=
      (N4_1.segment_trace_subset hN' hL_valid hM'0 hM'tr).trans (image_mono (N4_1.closure_inner_subset hN'))
    have hL_rest : (L.segment N' M').map Ψ = M'.through (Ψ '' N'.inner.edge.trace) :=
      N6_4.launch_restore hN' hL_valid hM'0 hM'tr
    have hL_tr : (L.segment N' M').trace ⊆ closure (onSphere N'.outer.inside) := by
      unfold Launch.segment
      have hK_im : IsCompact (Ψ '' closure (onSphere N'.outer.inside)) := hK_cl.image_of_continuousOn hL_valid.2.2.1
      rw [N4_1.trace_map_compact hK_im hseg_tr (N14_1.continuousOn_inverseOn hK_cl hL_valid.2.2.1 hL_valid.2.2.2.1)]
      rintro _ ⟨y, hy, rfl⟩; exact (N14_1.inverseOn_spec (hseg_tr hy)).1
    have hΨ_sub_cl : Ψ '' closure (onSphere N'.outer.inside) ⊆ closure half := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change InverseOn q_U.chart (closure half) (q_γ.chart y) ∈ closure half
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]; exact hζ
    have hcomp_q : ∀ y ∈ closure (onSphere N'.outer.inside), q_U.chart (Ψ y) = q_γ.chart y := fun y hy => by
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change q_U.chart (InverseOn q_U.chart (closure half) (q_γ.chart y)) = q_γ.chart y
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]
    rw [← hL_rest, N17_2Chart.map_map hK_cl isClosed_closure.isCompact hL_tr hL_valid.2.2.1
      (fun y hy => hΨ_sub_cl (mem_image_of_mem Ψ hy)) hqU_pc]
    exact (N17_2Chart.map_congr hL_tr (fun y hy => (hcomp_q y hy).symm))
  · have hΨ_sub_cl : Ψ '' closure (onSphere N'.outer.inside) ⊆ closure half := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change InverseOn q_U.chart (closure half) (q_γ.chart y) ∈ closure half
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]; exact hζ
    have hcomp_q : ∀ y ∈ closure (onSphere N'.outer.inside), q_U.chart (Ψ y) = q_γ.chart y := fun y hy => by
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change q_U.chart (InverseOn q_U.chart (closure half) (q_γ.chart y)) = q_γ.chart y
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]
    have h2 : (M'.map q_U.chart).through (q_γ.chart '' N'.inner.edge.trace) =
        (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart := by
      have hK_half : IsCompact (closure half) := isClosed_closure.isCompact
      obtain ⟨φ, hφm, -, hφs, hφ0, -, hrun_φ, hpart_φ⟩ :=
        N6_4.exists_map_clock hK_half hM'h.2.2 hqU_pc hqU_pi (N6_4.not_subsingleton_of_simple hM's)
      have hq_edge : q_γ.chart '' N'.inner.edge.trace = q_U.chart '' (Ψ '' N'.inner.edge.trace) := by
        rw [image_image]; refine image_congr fun y hy => ?_
        exact (hcomp_q y (N4_1.closure_inner_subset hN' (N37_3Ed.edge_subset_closure hN'.1 hy))).symm
      have hhit_iff : ∀ u : unitInterval, (M'.map q_U.chart).run (φ u) ∈ q_γ.chart '' N'.inner.edge.trace ↔
          M'.run u ∈ Ψ '' N'.inner.edge.trace := fun u => by
        rw [hrun_φ u, hq_edge]
        exact hqU_pi.mem_image_iff (hΨ_sub_cl.trans' (image_mono (N4_1.closure_inner_subset hN' |>.trans' (N37_3Ed.edge_subset_closure hN'.1))))
          (hM'h.2.2 ⟨u, u.2, rfl⟩)
      -- First hit time under strict-monotone clock `φ`: `firstTime (M'.map q_U.chart) (q_γ '' E) = φ (firstTime M' (Ψ '' E))`!
      set t_M := M'.firstTime (Ψ '' N'.inner.edge.trace)
      set t_M_I : unitInterval := ⟨t_M, N15_3G1Cut.firstTime_mem M' _⟩
      have hft_eq : (M'.map q_U.chart).firstTime (q_γ.chart '' N'.inner.edge.trace) = (φ t_M_I : ℝ) := by
        unfold Curve.firstTime
        have hS1 : {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace}.Nonempty := by
          have hmem := N4_1.segment_trace_subset hN' hL_valid hM'h.1 hM'h.2.2
          have hne_t : t_M < 1 := by
            -- `M'` starts at `pt 0 = Ψ (pt 0)` inside `Ψ '' N'.inner.inside` and finishes at `pole` outside `Ψ '' closure N'.inner.inside`!
            by_contra hge; push_neg at hge
            have ht1 : t_M = 1 := le_antisymm (N15_3G1Cut.firstTime_mem M' _).2 hge
            have htr_all : M'.trace ⊆ Ψ '' closure (onSphere N'.inner.inside) := by
              have hsub := N4_1.segment_trace_subset hN' hL_valid hM'h.1 hM'h.2.2
              rw [Curve.through, show M'.firstTime (Ψ '' N'.inner.edge.trace) = 1 from ht1, N1_1.part_zero_one] at hsub
              exact hsub
            exact hL_valid.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset hN') (htr_all (hM'h.2.1 ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
          have hft_of : ∀ (c : Curve) (A : Set Sph), {t : ℝ | t ∈ unitInterval ∧ c.run t ∈ A}.Nonempty →
              c.firstTime A = sInf {t : ℝ | t ∈ unitInterval ∧ c.run t ∈ A} := fun c A h => by
            have hb : BddBelow {t : ℝ | t ∈ unitInterval ∧ c.run t ∈ A} := ⟨0, fun _ x => x.1.1⟩
            exact (csInf_insert hb h).trans (min_eq_right (csInf_le_of_le hb h.some_mem h.some_mem.1.2))
          have hcl_E : IsClosed (Ψ '' N'.inner.edge.trace) :=
            ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
              (hL_valid.2.2.1.mono ((N37_3Ed.edge_subset_closure hN'.1).trans (N4_1.closure_inner_subset hN')))).isClosed
          exact ⟨t_M, N15_3G1Cut.firstTime_mem M' _, by
            have hS' : {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace}.Nonempty := by
              by_contra hem
              exact hne_t.ne (show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace}) = 1 by
                rw [not_nonempty_iff_eq_empty.1 hem, insert_empty_eq, csInf_singleton])
            have hft : t_M = sInf {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace} := hft_of _ _ hS'
            rw [hft]
            exact (((N1_2.continuousOn_run M').preimage_isClosed_of_isClosed (show IsClosed unitInterval from isClosed_Icc) hcl_E).csInf_mem hS'
              ⟨0, fun _ h => h.1.1⟩).2⟩
        have hS2 : {s : ℝ | s ∈ unitInterval ∧ (M'.map q_U.chart).run s ∈ q_γ.chart '' N'.inner.edge.trace}.Nonempty := by
          obtain ⟨t, ht, htm⟩ := hS1
          exact ⟨φ ⟨t, ht⟩, (φ ⟨t, ht⟩).2, (hhit_iff ⟨t, ht⟩).2 htm⟩
        have hcl_E1 : IsClosed (Ψ '' N'.inner.edge.trace) :=
          ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
            (hL_valid.2.2.1.mono ((N37_3Ed.edge_subset_closure hN'.1).trans (N4_1.closure_inner_subset hN')))).isClosed
        have hcl_E2 : IsClosed (q_γ.chart '' N'.inner.edge.trace) :=
          ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
            (hqγ_pc.mono (((N37_3Ed.edge_subset_closure hN'.1).trans (N4_1.closure_inner_subset hN')).trans
              (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1))))).isClosed
        have hm1 : M'.run t_M ∈ Ψ '' N'.inner.edge.trace := by
          have : t_M = sInf {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace} := by
            unfold t_M Curve.firstTime
            have hb : BddBelow {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace} := ⟨0, fun _ x => x.1.1⟩
            exact (csInf_insert hb hS1).trans (min_eq_right (csInf_le_of_le hb hS1.some_mem hS1.some_mem.1.2))
          rw [this]
          exact (((N1_2.continuousOn_run M').preimage_isClosed_of_isClosed (show IsClosed unitInterval from isClosed_Icc) hcl_E1).csInf_mem hS1
            ⟨0, fun _ h => h.1.1⟩).2
        have hb2 : BddBelow {s : ℝ | s ∈ unitInterval ∧ (M'.map q_U.chart).run s ∈ q_γ.chart '' N'.inner.edge.trace} :=
          ⟨0, fun _ x => x.1.1⟩
        refine ((csInf_insert hb2 hS2).trans (min_eq_right
          (csInf_le_of_le hb2 hS2.some_mem hS2.some_mem.1.2))).trans ?_
        refine le_antisymm (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨(φ t_M_I).2, (hhit_iff t_M_I).2 hm1⟩)
          (le_csInf hS2 fun s ⟨hsI, hsm⟩ => ?_)
        obtain ⟨u, hu⟩ := hφs ⟨s, hsI⟩
        have hum : M'.run u ∈ Ψ '' N'.inner.edge.trace := (hhit_iff u).1 (by rw [hu]; exact hsm)
        have hle_u : t_M_I ≤ u := by
          change t_M ≤ (u : ℝ); unfold t_M Curve.firstTime
          exact csInf_le ⟨0, by rintro _ (rfl | x); exacts [zero_le_one, x.1.1]⟩ (Or.inr ⟨u.2, hum⟩)
        have hle_φ := hφm.monotone hle_u
        exact Subtype.coe_le_coe.2 (hle_φ.trans hu.le)
      unfold Curve.through; rw [hft_eq, ← hpart_φ t_M_I]
    exact h2
  · -- For any `p₀ ≠ pt 0`, `Ψ '' closure (onSphere (semiNest η'').inner.inside)` avoids `p₀` for all small `η''`!
    have hΨ0 : Ψ (pt 0) = pt 0 := by
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
      exact (congrArg (InverseOn q_U.chart (closure half)) (hqγ_0.trans hqU_0.symm)).trans
          (N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half)
    have hcont0 : ContinuousWithinAt (fun z : ℂ => Ψ (pt z)) Hbar 0 := by
      have hcΨ : ContinuousOn Ψ (pt '' N6_3Nest.cdisk (r₁ / 2)) :=
        (N14_1.continuousOn_inverseOn isClosed_closure.isCompact hqU_pc hqU_pi).comp
          (hqγ_pc.mono (by rintro _ ⟨z, ⟨hzH, -⟩, rfl⟩; exact N1_1.pt_mem_cl hzH))
          (fun y hy => hcl_into_qU hy)
      have h0_mem : pt 0 ∈ pt '' N6_3Nest.cdisk (r₁ / 2) :=
        ⟨0, ⟨by simp, by rw [norm_zero]; linarith⟩, rfl⟩
      have h2 : ContinuousWithinAt (fun z : ℂ => Ψ (pt z)) (Hbar ∩ ball (0 : ℂ) (r₁ / 2)) 0 :=
        (hcΨ (pt 0) h0_mem).comp (f := pt) OnePoint.continuous_coe.continuousWithinAt
          (fun w hw => ⟨w, ⟨hw.1, (mem_ball_zero_iff.1 hw.2).le⟩, rfl⟩)
      exact h2.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₁))))
    obtain ⟨δ_p, hδp, hδp_sub⟩ := Metric.mem_nhdsWithin_iff.1
      (hcont0 ((isOpen_compl_singleton (x := p₀)).mem_nhds (by show Ψ (pt 0) ≠ p₀; rw [hΨ0]; exact hp₀.symm)))
    refine ⟨δ_p / 2, half_pos hδp, fun η'' hη'' hη''_lt => ?_⟩
    rintro ⟨y, hy, rfl⟩
    have hy_cd : y ∈ pt '' (Hbar ∩ ball (0 : ℂ) δ_p) := by
      have hy_in : y ∈ closure (onSphere (N6_3Nest.semiNest η'').inner.inside) := hy
      have h1 : closure (onSphere (N6_3Nest.semiNest η'').inner.inside) ⊆ pt '' (Hbar ∩ closedBall (0 : ℂ) η'') := by
        -- `inner = semiCap η''`, so every point has `‖z‖ ≤ η'' < δ_p`!
        have hcomp : IsCompact (pt '' (Hbar ∩ closedBall (0 : ℂ) η'')) :=
          ((isCompact_closedBall (0 : ℂ) η'').of_isClosed_subset
            ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
            inter_subset_right).image OnePoint.continuous_coe
        exact closure_minimal (by
          rintro _ ⟨z, hz, rfl⟩
          have hz' : z ∈ halfDisk η'' := by
            have h2 : pt z ∈ onSphere (hCap η'') := ⟨z, hz, rfl⟩
            rw [N6_3Nest.onSphere_hCap] at h2
            obtain ⟨w, hw, hwz⟩ := h2
            rwa [← OnePoint.coe_injective hwz]
          exact ⟨z, ⟨le_of_lt (show (0:ℝ) < z.im from hz'.1), by
            simpa [mem_closedBall, dist_zero_right] using (mem_ball_zero_iff.1 hz'.2).le⟩, rfl⟩) hcomp.isClosed
      obtain ⟨z, ⟨hzH, hzB⟩, rfl⟩ := h1 hy_in
      refine ⟨z, ⟨hzH, ?_⟩, rfl⟩
      rw [mem_ball_zero_iff]
      have hz_le : ‖z‖ ≤ η'' := by simpa [mem_closedBall, dist_zero_right] using hzB
      have hlt_dp : η'' < δ_p / 2 := lt_of_lt_of_le hη''_lt (min_le_right _ _)
      linarith
    obtain ⟨z, ⟨hzH, hzB⟩, rfl⟩ := hy_cd
    exact hδp_sub ⟨hzB, hzH⟩ rfl

end IGBlueprint.Lib.N7_4
