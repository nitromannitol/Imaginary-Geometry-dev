# 7.4/08 · SampleStage

File `IGBlueprint/Lib/N7_4SampleStage.lean` (107 lines). Requires: 7.4/03 to 7.4/07 for acceptance (it imports RandomLocality).

**State.** Compiles without errors against the current RandomLocality (22 Dec, 01:08 UTC). Nothing left but acceptance.

## Statements (exact, copied from the file)

```lean
theorem coupled_eq_map_sampleStage {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (hsamp : Sampler sampleStage) :
    (w.field k).map (fun h => (sampleStage (k, w, h), h)) = coupled k w := by

theorem ae_sampleStage_of_coupled {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (hsamp : Sampler sampleStage) {Q : Stage → HField → Prop}
    (hQ : ∀ᵐ p ∂coupled k w, Q p.1 p.2) :
    ∀ᵐ h ∂w.field k, Q (sampleStage (k, w, h)) h := by

def PocketCarrier (k : ℝ) (w₀ v₀ : Word) (sd : Side) (q : Pocket)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (b : Stage) (h' : HField) : Prop :=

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

```

## Route

Nothing to prove.

## Useful lemmas

- none

## Traps

- none

## Done when

`errs.py SampleStage` shows 0 errors after `dev.sh SampleStage`, no `sorry`, then the acceptance steps of PLAN.md.
