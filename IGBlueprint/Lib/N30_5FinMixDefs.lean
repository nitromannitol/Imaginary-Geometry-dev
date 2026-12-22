import IGBlueprint.Lib.N30_5FinHel
import IGBlueprint.Lib.N30_5FinFamRec

/-!
# Node 30.5, `RelMixed`: the separate steps

The complete rays of a mixed geometric run are replaced by copies which are resampled, given the finite pieces which are
observed first, independently of all that happens near the compact pieces. The stages of the rays are kept as codes in standard
Borel spaces: `nc k g` the rays up to the exit number `k` with their integers, `cc d L g` the complete rays with the labels in
`L` without their integers, `ac K c` the part of the latter up to the exit number `K`.

* `Dec`: on the event `Out` that the complete rays do not come back near the seeds after the exit number `K`, the joint law of
  the near stages and of the complete rays has a density with respect to the resampled one.
* `NearRead`: the near stages are read from the field near the seeds and from the integers.
* `Rep`: relative integers for a schedule which is geometric on an event only, at rational times.
* `ScRead`: the components of finitely many compact pieces are read from the record, by one set for all runs.
* `Unmix`: the measure theory of the resampling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinFam

variable {n : ℕ}

/-- Codes of the stages of `n` rays. -/
abbrev Cod (n : ℕ) := Fin n → ℕ → RayPath

/-- The rays up to the exit number `k`, with their integers. -/
def nc (k : ℕ) (g : Fin n → Ray) : Cod n := fun l a => rayCode (g l (min a k))

/-- The complete rays with the labels in `L`, without their integers. -/
def cc (d : Survey n) (L : Finset (Fin n)) (g : Fin n → Ray) : Cod n :=
  fun l a => if l ∈ L then rayCode ((g l a).addIndex (-ixf d g l)) else default

/-- The part of the complete rays up to the exit number `K`. -/
def ac (K : ℕ) (c : Cod n) : Cod n := fun l a => c l (min a K)

/-- The points near the seeds: what is seen from a seed inside the window number `N`. -/
def nearW (d : Survey n) (N : ℕ) : Window :=
  ⟨⋃ j, (fun y => y - d.z j) ⁻¹' points (exhauster (around d.b.U (d.z j)) N),
    isOpen_iUnion fun _ => (exhauster _ _).isOpen.preimage (continuous_id.sub continuous_const)⟩

/-- The stage `a` of the code of the ray `l` lasts until `t`. -/
def okc (d : Survey n) (l : Fin n) (v : ℕ → RayPath) (a : ℕ) (t : ℝ) : Prop :=
  ∀ s : ℚ, (s : ℝ) < t → (v a).2.2 (s : ℝ) ∈ points (exhauster (around d.b.U (d.z l)) a)

/-- After its exit number `a` the ray does not come to the points near the seeds. -/
def tailOut (d : Survey n) (l : Fin n) (v : ℕ → RayPath) (N a : ℕ) : Prop :=
  ∀ (b : ℕ) (q : ℚ), ¬ okc d l v a q → okc d l v b q → (v b).2.2 (q : ℝ) + d.z l ∉ points (nearW d N)

/-- After their exits number `K` the complete rays do not come back near the seeds, and they leave every window. -/
def Out (d : Survey n) (L : Finset (Fin n)) (k K : ℕ) (c : Cod n) : Prop :=
  (∀ l ∈ L, tailOut d l (c l) (k + 2) K) ∧ ∀ l ∈ L, ∀ N, ∃ a, tailOut d l (c l) N a

/-- **Resampling of the complete rays.** -/
def Dec (d : Survey n) : Prop :=
  (∀ m, MarkedOn d m) → d.ordinary → ∀ (L : Finset (Fin n)) (k K : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray), d.samples P h γ →
    ∃ g : Cod n → unitInterval → Cod n, Measurable (Function.uncurry g) ∧
      ∀ T : Set (Cod n × Cod n × Cod n), MeasurableSet T →
        (∀ᵐ u : unitInterval, ∀ᵐ x ∂P, (ac K (cc d L (γ x)), nc k (γ x), g (ac K (cc d L (γ x))) u) ∉ T) →
        ∀ᵐ x ∂P, Out d L k K (cc d L (γ x)) → (ac K (cc d L (γ x)), nc k (γ x), cc d L (γ x)) ∉ T

/-- **The near stages are read from the field near the seeds**, up to a multiple of the period, and from the integers. -/
def NearRead (d : Survey n) : Prop :=
  d.ordinary → ∀ (k : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h h' : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray),
    d.samples P h γ → AEMeasurable h' P →
    (∀ x, ∃ N : ℤ, h' x = shift (h x) (N * d.p.r) ∧ (d.b.U ≠ ⊤ → N = 0)) →
    ∃ Φ : Fld (nearW d (k + 1)) → (Fin n → ℤ) → Cod n, (∀ i, Measurable fun f => Φ f i) ∧
      ∀ᵐ x ∂P, Φ (restrictField (nearW d (k + 1)) (h' x)) (ixf d (γ x)) = nc k (γ x)

/-- On the event `E` the request `j` has a constant label and kind, and its time is compared with the rational times by the
record of the older requests and of the ray up to this time. -/
structure TestAt {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {k : ℕ} (P : Measure Ω) (ρ : SurveyRun d k Ω) (E : Set Ω)
    (j : Fin k) : Prop where
  ex : ∃ (l : Fin n) (b : Bool), (∀ᵐ x ∂P, x ∈ E → (ρ.s x j).label = l ∧ decide ((ρ.s x j).atCut = .seed) = b ∧
      (ρ.s x j).atCut ≠ .full ∧ (ρ.s x j).atCut.valid (around d.b.U (d.z l)) (ρ.γ x l)) ∧
    ∀ q : ℚ, ∃ B : Set (Reports n), MeasurableSet B ∧ ∀ᵐ x ∂P, x ∈ E → (ρ.s x j).atCut ≠ .seed →
      (tcv (ρ.s x j).atCut ≤ q ↔
        (ρ.Z x).take j ++ [rep1 d.b.U d.z (ρ.γ x) .geometric 0 ⟨l, .cut q, false⟩] ∈ B)

/-- **Relative integers on an event**: the first requests form a compact geometric run, the others are decided at rational
times, on the event. -/
def Rep (d : Survey n) : Prop :=
  d.ordinary → ∀ {k₀ k : ℕ} (hk : k₀ ≤ k) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ρ : SurveyRun d k Ω) (E : Set Ω),
    Geo P (cutRun ρ hk) → (∀ j : Fin k, k₀ ≤ j → TestAt P ρ E j) →
    ∃ F : Reports n → Fin k → Fin k → Option ℤ, Measurable F ∧ ∀ᵐ x ∂P, x ∈ E → F (ρ.Z x) = N30_5FinHel.rel ρ x

/-- **The components of compact pieces are read from the record**, by one set for all runs. -/
def ScRead (d : Survey n) : Prop :=
  ∀ k : ℕ, ∃ S : Fin k → Fin k → Set (Reports n), (∀ i j, MeasurableSet (S i j)) ∧
    ∀ {Ω : Type} (ρ : SurveyRun d k Ω) (x : Ω), d.cutsFit (ρ.γ x) (ρ.s x) → Schedule.noFull (ρ.s x) →
      (∀ i, Rg d.p (around d.b.U (d.z i)) (ρ.γ x i)) → (∀ i, d.z i ∈ points d.b.U) →
      ∀ i j, ρ.sameComponent x i j ↔ ρ.Z x ∈ S i j

/-- **The measure theory of the resampling.** `n` is what happens near the seeds, `c` the complete rays, `a` what is observed
first, `ρ` the record. If the integer `δ` is read from the record for almost every value of the parameter `u` of the resampled
rays, it is read from `a`, `c` and the record. -/
def Unmix : Prop :=
  ∀ {Ω A N C X : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace N] [StandardBorelSpace N] [Nonempty N]
    [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → A) (v : Ω → N) (c : Ω → C) (g : A → unitInterval → C) (E : Set Ω) (G : Set (A × N × C))
    (δ : A × N × C → ℤ) (ρ : A × N × C → X), AEMeasurable a P → AEMeasurable v P → AEMeasurable c P →
    Measurable (Function.uncurry g) → MeasurableSet G → Measurable δ → Measurable ρ →
    (∀ T : Set (A × N × C), MeasurableSet T → (∀ᵐ u : unitInterval, ∀ᵐ x ∂P, (a x, v x, g (a x) u) ∉ T) →
      ∀ᵐ x ∂P, x ∈ E → (a x, v x, c x) ∉ T) →
    (∀ᵐ u : unitInterval, ∃ F : X → ℤ, Measurable F ∧ ∀ᵐ x ∂P, (a x, v x, g (a x) u) ∈ G →
      F (ρ (a x, v x, g (a x) u)) = δ (a x, v x, g (a x) u)) →
    ∃ F : A × C × X → ℤ, Measurable F ∧ ∀ᵐ x ∂P, x ∈ E → (a x, v x, c x) ∈ G →
      F (a x, c x, ρ (a x, v x, c x)) = δ (a x, v x, c x)

end IGBlueprint.Lib.N30_5FinMix
