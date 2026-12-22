import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N4_5K

/-!
# Sampled stages and the sample carriers of node 7.4

The stage sampled from a field has, together with the field, the coupled law. Hence the almost sure
sample carriers of `N7_4RandomLocality` hold for the sampled stage itself.
-/

open MeasureTheory Set Filter Topology QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4

noncomputable section

theorem measurable_sampleStage_field (hsamp : Sampler sampleStage) (k : ℝ) (w : Word) :
    Measurable fun h : HField => (sampleStage (k, w, h), h) :=
  (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk
    measurable_id

theorem coupled_eq_map_sampleStage {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (hsamp : Sampler sampleStage) :
    (w.field k).map (fun h => (sampleStage (k, w, h), h)) = coupled k w := by
  have hm : (fun q : Stage × HField => (sampleStage (k, w, q.2), q.2)) =ᵐ[coupled k w] id := by
    filter_upwards [hsamp.2 k hk w hw] with q hq
    exact Prod.ext hq rfl
  calc (w.field k).map (fun h => (sampleStage (k, w, h), h))
      = ((coupled k w).map Prod.snd).map (fun h => (sampleStage (k, w, h), h)) := by
        rw [N4_1.coupled_snd' hk.1 hw.1]
    _ = (coupled k w).map (fun q : Stage × HField => (sampleStage (k, w, q.2), q.2)) :=
        Measure.map_map (measurable_sampleStage_field hsamp k w) measurable_snd
    _ = coupled k w := by rw [Measure.map_congr hm, Measure.map_id]

theorem paired_eq_map_sampleStage {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (hsamp : Sampler sampleStage) :
    (w.field k).map (fun h => ((sampleStage (k, w, h)).path, h)) = paired k w := by
  have h1 := N4_5K.aem_pair hk.1 hw.1
  rw [← coupled_eq_map_sampleStage hk hw hsamp] at h1
  unfold paired
  rw [← coupled_eq_map_sampleStage hk hw hsamp,
    AEMeasurable.map_map_of_aemeasurable h1 (measurable_sampleStage_field hsamp k w).aemeasurable]
  rfl

/-- An almost sure property of the coupled law holds for the sampled stage. -/
theorem ae_sampleStage_of_coupled {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (hsamp : Sampler sampleStage) {Q : Stage → HField → Prop}
    (hQ : ∀ᵐ p ∂coupled k w, Q p.1 p.2) :
    ∀ᵐ h ∂w.field k, Q (sampleStage (k, w, h)) h := by
  rw [← coupled_eq_map_sampleStage hk hw hsamp] at hQ
  exact ae_of_ae_map (measurable_sampleStage_field hsamp k w).aemeasurable hQ

/-- An almost sure property of the paired law holds for the path of the sampled stage. -/
theorem ae_sampleStage_of_paired {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (hsamp : Sampler sampleStage) {Q : Curve → HField → Prop}
    (hQ : ∀ᵐ z ∂paired k w, Q z.1 z.2) :
    ∀ᵐ h ∂w.field k, Q (sampleStage (k, w, h)).path h :=
  ae_sampleStage_of_coupled hk hw hsamp (Q := fun a h => Q a.path h)
    (ae_of_ae_map (N4_5K.aem_pair hk.1 hw.1) hQ)

/-- The pocket sample carrier with some choice of its charts. -/
def PocketCarrier (k : ℝ) (w₀ v₀ : Word) (sd : Side) (q : Pocket)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (b : Stage) (h' : HField) : Prop :=
  ∃ D_polyB R_polyB D_realB R_realB,
    PocketPolySamples k w₀ v₀ sd q G_int G_real D_polyB R_polyB D_realB R_realB b h'

theorem ae_pocketCarrier {k : ℝ} (hk : ordinary k) {w₀ v₀ : Word} (hv₀ : v₀.ready) (sd : Side)
    (q : Pocket) (G_int : N4_6ReceiverSample.ReferenceGraphs)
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
        L.segment (N4_6ReceiverIndex.nest i.1) z.1) :
    ∀ᵐ p ∂coupled k v₀, PocketCarrier k w₀ v₀ sd q G_int G_real p.1 p.2 := by
  let D_polyB := fun (cs : GoodPolyIndex w₀ sd)
      (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd)
      (i : N6_4.IntDiskIndex N6_4.stdCap) =>
    (N6_4.exists_int_disk_charts N6_4.stdCap_valid hg i).some
  let R_polyB := fun (cs : GoodPolyIndex w₀ sd)
      (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd)
      (i : N6_4.IntChartIndex N6_4.stdCap) =>
    (N6_4.exists_int_receiver_charts N6_4.stdCap_valid hg v₀ i (D_polyB cs hg i.1)).some
  let D_realB := fun (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd)
      (i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap) =>
    (N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid hg i).some
  let R_realB := fun (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd)
      (i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap) =>
    (N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid hg v₀ i (D_realB qr hg i.1)).some
  filter_upwards [ae_coupled_pocketPolySamples hk hv₀ sd q G_int hGint_m hGint G_real hGreal_m
    hGreal D_polyB R_polyB D_realB R_realB] with p hp
  exact ⟨D_polyB, R_polyB, D_realB, R_realB, hp⟩

end

end IGBlueprint.Lib.N7_4
