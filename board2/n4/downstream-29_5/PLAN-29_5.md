# Node 29.5 (`IGBlueprint.n29_5`) Board-Only Architecture Plan

- **Target frozen theorem**: `IGBlueprint.n29_5` in `IGBlueprint/S29Banks.lean` (198 open descendants).
- **Zero-overlap confirmation**: Checked `board2/{c1,c2,n1,n2,n3,n5,w1,w2,w3,lead}/STATUS.md` at `2026-12-21 11:25 UTC`; zero overlap on `29.5` / `S29Banks.lean` / `N29_5*`.
- **Exact statement**:
  ```lean
  theorem n29_5 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
      (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
      (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1)
  ```
- **ZERO open premises beyond already-filled `S29Lifts.lean` (`n29_1`, `n29_2`) and strict `S24Order.lean` (`n24_4`)!**
  - Key simplification 1: From `a.between b c` (`range b.pos ⊆ closure a.above ∩ closure c.below`) alone, pure connectedness proves `Disjoint a.below c.above`, hence `range c.pos ⊆ closure a.above`, `range a.pos ⊆ closure c.below`, `a.below ⊆ c.below`, and `c.above ⊆ a.above` — NO Loewner self-crossing argument needed!
  - Key simplification 2: Pure measure preservation of `dyadicJoint p` (from strict `n24_4`) proves that `p.rayLaw`-a.e., the contact set `range a.pos ∩ range c.pos` is EITHER empty OR has real parts unbounded both above and below — NO `n28_1` (`lem:cleanloop`) needed!
  - Key simplification 3: Vertical crosscuts `K_p` at every contact `p` (built directly via `schoenflies_disc` on the packed lower/upper Jordan domains `packed_ℂ '' a.below` and `packed_ℂ '' c.above`) prove BOTH strict contact order preservation along `a`, `c`, `b` AND direct topological exhaustion `packed_ℂ '' (a.gapRegion c) = ⋃_{Ioo u₁ u₂} jordanIn (J(u₁, u₂))` — NO winding numbers or finite excursion approximations needed!
  - Key simplification 4: Conformal charts `Lens.valid` + `Lens.walls`:
    - When contacts are nonempty (hence unbounded both ways), EVERY component `U` is a bounded Jordan domain in `ℂ`, so `schoenflies_disc` directly gives a conformal homeomorphism `H ≃ U` extending homeomorphically to `closure H ∪ {∞} ≃ closure U`; composing with `packed` gives `l.chart`, and `N27_2.lift_pairs` (with straight-line contraction to `I ∈ H`) gives `PairLift (closure H \ {0}) l.liftMap l.turn`!
    - When contacts are empty (`range a.pos ∩ range c.pos = ∅`), `U = a.gapRegion c` is the sole component; `SphereRiemann.exists_extended` gives the Carathéodory disk chart on `onSphere U` (whose spherical frontier `(pt '' range a.pos ∪ {pole}) ∪ (pt '' range c.pos ∪ {pole})` is compact, connected, and locally connected), local Jordan arcs give unique finite boundary preimages, Schwarz reflection / boundary identity excludes any nondegenerate `pole`-interval leaving exactly two `pole` preimages `ζ₋, ζ₊`, and Möbius normalization `half ≃ disc` gives `l.chart` and `PairLift (closure H \ {0}) l.liftMap l.turn`!

## Module Layout (`board2/n4/downstream-29_5/`, strictly `S29Banks`-free closure)

1. **`N29_5Packed.lean`** (Pure packed diamond & `Curve` tools — 0 probability):
   - `squeeze`, `packedC : ℂ → ℂ`, `openDiamond : Set ℂ`, `closedDiamond : Set ℂ`: homeomorphism `packedEquiv : ℂ ≃ₜ openDiamond`, `unpack (packed z) = z`, boundary behavior `Re z → ±∞ ⟹ packed z → pt (±1)`.
   - `packedLine_simple`, `packedLine_start`, `packedLine_finish`, `packedLine_trace`, `packedLine_precedes_iff`, `packedLine_between_openTrace`: exact `Curve.Simple`, `Curve.precedes`, `Curve.between` formulas for `a.packedLine` of any `ProperLine` `a`.
   - `sides_ordered_of_between`: the 5-line connectedness theorem `range b ⊆ closure (upSet a) ∩ closure (downSet c) → Disjoint (downSet a) (upSet c) ∧ range c ⊆ closure (upSet a) ∧ range a ⊆ closure (downSet c) ∧ downSet a ⊆ downSet c ∧ upSet c ⊆ upSet a`.
   - `bijOn_exp_gapRegion` (`BijOn Complex.exp (a.gapRegion c) a.slitRegion`) and `isComp_exp_image_of_gapRegion` (`IsComp (a.gapRegion c) U → IsComp a.slitRegion (Complex.exp '' U)`).

2. **`N29_5Crosscuts.lean`** (Packed Jordan walls, vertical crosscuts, contact ordering & gap exhaustion):
   - Packed lower/upper Jordan curves `Γ_a⁻ = α ∪ [-1, -i] ∪ [-i, 1]` and `Γ_c⁺ = γ ∪ [1, i] ∪ [i, -1]` with `jordanIn Γ_a⁻ = packedC '' a.below` and `jordanIn Γ_c⁺ = packedC '' c.above`.
   - Vertical crosscut `K_p` through any contact `p ∈ α([0,1]) ∩ γ([0,1]) \ {-1, 1}` via `schoenflies_disc`, splitting `D_pack` into `Left(K_p)` and `Right(K_p)` and meeting `closure (packedC '' (a.gapRegion c))` only at `{p}`.
   - Simultaneous strict order preservation of contacts along `α`, `γ`, `β` (`u₁ < u₂ ↔ v₁ < v₂ ↔ w₁ < w₂`), and `β` hits every contact.
   - Complementary open intervals `Ioo u₁ u₂` of `α⁻¹(E)`, Jordan curves `J(u₁, u₂) = α[u₁, u₂] ∪ γ[v₁, v₂]`, inclusion `jordanIn (J(u₁, u₂)) ⊆ packedC '' (a.gapRegion c)`, and exhaustion `packedC '' (a.gapRegion c) = ⋃_{Ioo u₁ u₂} jordanIn (J(u₁, u₂))`.
   - Crossing clause `l.crosses b.packedLine` and global order clause `a.packedLine.precedes l.exit j.entry → c.packedLine.precedes l.exit j.entry ∧ b.packedLine.precedes l.exit j.entry`.

3. **`N29_5LensChart.lean`** (Conformal `Lens` construction for BOTH bounded Jordan disks AND contact-free unbounded slit):
   - `pairLift_half_punctured`: from `N27_2.lift_pairs` with straight-line homotopy `P t z = (1 - t) • I + t • z` on `closure H \ {0}`, any continuous injective `f : closure H \ {0} → ℂ` holomorphic on `H` admits `∃ L, PairLift (closure H \ {0}) f L`.
   - **Bounded case (`0 < u₁ < u₂ < 1`)**: `exists_lens_of_bounded_jordan` via `schoenflies_disc` on `unpackC '' J(u₁, u₂)` + Möbius `half ≃ disc` + orientation check (`bank l.chart .right = a`, `bank l.chart .left = c`).
   - **Contact-free case (`E = {-1, 1}`, `u₁ = 0, u₂ = 1`)**: `exists_lens_of_no_contacts` via `SphereRiemann.exists_extended` on `onSphere (a.gapRegion c)`, local Jordan unique access at finite boundary points (using `N30_1ArcSphereChart.exists_straighten_simple_arc` / `schoenflies_disc`), reflection/identity excluding a nondegenerate `pole`-arc, and slab boundedness separating `-∞` vs `+∞`.

4. **`N29_5Recurrence.lean`** (Dyadic measure preservation & `n29_1`/`n29_2` probability assembly):
   - `ae_contacts_empty_or_unbounded`: from `HasLawOn (entrance p) (dyadicJoint p) (entrance p)` (`n24_4`), `p.rayLaw`-a.e., `range e.tipLog ∩ range (deck 1 ∘ e.tipLog)` is either empty or has real parts unbounded both above and below.
   - `ae_n29_5_inputs`: from `n29_1` (after period normalization via `N29_2AngleNormalize` + `N29_2AnglePeriod`), `n29_2`, and `ae_contacts_empty_or_unbounded`, extract all deterministic hypotheses `P`-a.e. for `a 0`, `b 0`, `a 1`.

5. **`N29_5Root.lean`** + **`S29Banks_n29_5.patch.md`** + **`probe_n29_5.lean`**:
   - Final theorem `IGBlueprint.Lib.N29_5.n29_5_main` matching `IGBlueprint.n29_5` verbatim (100% strict modulo only `n29_1`/`n29_2` already in `S29Lifts.lean`, ZERO new premises, ZERO `n28_1`!).
