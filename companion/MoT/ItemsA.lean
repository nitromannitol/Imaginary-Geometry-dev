import MoT.FullA
import MoT.TopStatements
import MoT.Item13

/-!
# Duplantier, Miller, Sheffield, "Liouville quantum gravity as a mating of trees", Section 1: items 1.1 to 1.8

The words are explained in the table of `Items.lean`. Throughout `k = γ²`. A weight is thick if it is at least `k/2`, thin if it is smaller.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

/-! ## 1.1: quantum surfaces -/

/-- **Definition 1.1 (quantum surface).** Let `0 < γ < 2` and `Q = 2/γ + γ/2`. A quantum surface is a pair `(D, h)` of a domain and a
distribution on it, up to `(D, h) ~ (ψ⁻¹(D), h ∘ ψ + Q log |ψ'|)` for conformal `ψ`. With `n` marked points, `ψ` also carries the marks.

*In Lean:* `Srf n` is `(D, h, x₁, …, x_n)`, where `D` is any open set; `chg γ V ψ h` is `h ∘ ψ + Q log |ψ'|` on `V`; `SameSrf γ` is the
equivalence; `Valid` says that the marks are admissible.
1. Coordinate changes compose.
2. For every `n` this is an equivalence relation on the surfaces with `n` admissible marks. So the definition makes sense.
3. A coordinate change keeps marks admissible.
4. The map `z ↦ z²` is conformal from the upper half of the unit disk onto the disk slit along `[0,1)`.
5. Over the one boundary point `1/4` of the slit disk there are two different accesses `F ≠ G`; this map carries them back to `1/2` and to
   `-1/2`.

*Difference from the paper.* A marked point on the boundary is an access (a prime end), not a point of the plane. Clauses 4 and 5 show why:
`ψ⁻¹(1/4)` would be ambiguous. -/
theorem item_1_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ (U V W : Window) (f g : ℂ → ℂ), Conf f V U → Conf g W V → ∀ h : Fld U, chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h) ∧
    (∀ n : ℕ, Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1) ∧
    (∀ (n : ℕ) (S : Srf n) (V : Window) (ψ : ℂ → ℂ), S.Valid → ConfOnto ψ V S.dom → (S.pull γ V ψ).Valid) ∧
    ConfOnto (fun z => z ^ 2) halfDisk slitDisk ∧
    ∃ F G : Filter ℂ, F ≠ G ∧ IsMark slitDisk F ∧ IsMark slitDisk G ∧ F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
      F.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (1 / 2) ∧
      G.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (-1 / 2) :=
  MoT.Sk03.dms1_1 γ hγ

/-! ## 1.2 to 1.5: cutting and welding of wedges and cones -/

/-- **Theorem 1.2 (cutting a quantum wedge).** Let `0 < γ < 2` and `W₁, W₂ > 0`. Cut a quantum wedge of weight `W₁ + W₂` by an independent
`SLE_k(W₁-2; W₂-2)` from `0` to `∞`; if the wedge is thin, by independent such curves, one in each bead. Then the surfaces on the left and
on the right are independent quantum wedges of weights `W₁` and `W₂`.

*In Lean:* `X` is the wedge, a random list of fields on `ℍ`, one for each bead. The first hypothesis concerns the law of the surface only,
so the embedding is arbitrary. By the second the curves `c` are independent of `X` and of one another, with the stated law.
1. The pair (left side, right side) has the product law `wedge γ W₁ ⊗ wedge γ W₂`.
2. Almost surely, in every bead each component of the complement of the curve is a piece of exactly one side, and is listed there once. So
   nothing is lost.
3. In the normal embedding (`cutWedge`), almost surely lists of the pieces of both sides exist.

*Difference from the paper.* All positive weights are covered, also the critical weight `k/2`. A side is its entire ordered chain of
components, since a thin side of a thick wedge has infinitely many. In a thin wedge the curves are independent given the wedge. -/
theorem item_1_2 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)) →
      HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))) →
      HasLawOn P (fun ω => (sector γ 0 (attach (X ω, c ω)), sector γ 1 (attach (X ω, c ω)))) ((wedge γ W₁).prod (wedge γ W₂)) ∧
      ∀ᵐ ω ∂P, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) (attach (X ω, c ω))) →
        ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → ∀ U, IsComp (half \ (e 0).trace) U →
          ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∃ d : Side → CutData, ∀ s, (d s).Of γ half (walls (sideOf s)) r :=
  ⟨fun P _ X c hX hc => Full.item1_2_every γ W₁ W₂ hγ h₁ h₂ P X c hX hc, (Full.item1_2 γ W₁ W₂ hγ h₁ h₂).2.mono fun _ h => h.1⟩

/-- **Remark 1.3, first half (weights add).** Let `w₀, …, w_n > 0`. Cut a wedge of weight `w₀ + … + w_n` by `n` flow lines of one Gaussian free
field which is independent of the wedge (in a thin wedge: independent fields in the beads), with the angles which belong to the weights. The
`n + 1` sectors, from left to right, are independent quantum wedges of weights `w₀, …, w_n`.

*In Lean:* `fanLaw γ w` is the law of the `n` flow lines.
1. The product law, for every embedding `X` of the wedge.
2. In the normal embedding, almost surely: lists of the pieces of all sectors exist, and in every bead each component of the complement of
   all `n` curves together is a piece of exactly one sector, listed once.

*Difference from the paper.* The paper only mentions this extension in the remark. -/
theorem item_1_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin n → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (∑ i, w i)) →
      HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)) →
      HasLawOn P (fun ω i => sector γ i (attach (X ω, c ω))) (Measure.pi fun i => wedge γ (w i))) ∧
    ∀ᵐ r ∂rawDecorated γ (∑ i, w i) (fanLaw γ w), (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (half \ ⋃ j, (c j).trace) U →
          ∃! q : Fin (n + 1) × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U :=
  ⟨fun P _ X c hX hc => Full.item1_3_every γ hγ n w hw P X c hX hc, (Full.item1_3 γ hγ n w hw).2⟩

/-- **Remark 1.3, second half (the exponents).** For `n` random walks which avoid one another, take `n` sectors of weight `W₀` (between the two
sides of one walk) and `n + 1` of weight `2` (between neighbouring walks, or a walk and the boundary). The total weight is
`W = n W₀ + 2(n+1)`, so `W - 2`, and with it the quantum exponent `Δ` in `W = 2 + γ² Δ`, is linear in `n`.

*In Lean:* `walkWeights W₀ n` lists the weights `2, W₀, 2, …, W₀, 2`.
1. The sum of the weights.
2. `Δ = (W - 2)/γ² = n (W₀ + 2)/γ²`.
3. The wedge of this total weight (normal embedding) is cut by the flow lines into independent wedges of just these weights.
4. The KPZ formula `x = k Δ²/4 + (1 - k/4) Δ` at `k = 8/3` takes `Δ = n` to `n(2n+1)/3`, the half-plane exponent of `n` mutually avoiding
   Brownian motions.

*Difference from the paper.* That random walks on random triangulations have this scaling limit is an expectation in the paper, not a claim.
It is neither stated nor assumed here. -/
theorem item_1_3_exponent (γ W₀ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W₀) (n : ℕ) :
    ∑ i, walkWeights W₀ n i = n * W₀ + 2 * (n + 1) ∧
    (n * W₀ + 2 * (n + 1) - 2) / γ ^ 2 = n * ((W₀ + 2) / γ ^ 2) ∧
    HasLawOn (rawDecorated γ (n * W₀ + 2 * (n + 1)) (fanLaw γ (walkWeights W₀ n))) (fun r i => sector γ i r)
      (Measure.pi fun i => wedge γ (walkWeights W₀ n i)) ∧
    kpz (8 / 3) n = n * (2 * n + 1) / 3 :=
  have h := MoT.item1_3_exponent γ W₀ hγ hW n
  ⟨h.1, h.2.1, h.2.2, MoT.item1_3_kpz n⟩

/-- **Theorem 1.4 (welding wedges).** In Theorem 1.2 the wedge of weight `W₁ + W₂` and the curve are almost surely determined by the two sides.
They are obtained by welding the right side of the first to the left side of the second conformally, by quantum boundary length.

*In Lean:*
1. The welding is by length: two points of the right bank of the left side and the left bank of the right side lie at the same place of the
   curve exactly when they have the same, finite, quantum length from the opening point.
2. Determined: there is one Borel map `f` which, on every probability space and for every embedding of the wedge, almost surely gives back
   the ordered chain of beads with their curves from the two sides.
3. The welding is unique, among all realizations of the length quotient, without any ambient field. There is a common clock `ℓ i` of the
   curve in each bead `i`: it reads the quantum length on the two banks which are glued (`InterfaceClock`). The given beads, with the curve
   in this clock and the charts of the pieces, are a realization (`LenRealization`). Let any other realization be given: target disks
   `i ∈ I` with disjoint intervals `(a i, b i)` of length positions, an assignment `t` of the pieces to the target disks, in each disk a
   continuous path `p i` from `0` to `∞` in the closed half-plane, and conformal maps `G` of the pieces onto components of its complement
   which respect the identification by length at a dense set of positions. Then it is the given one: `e` is a bijection of the target disks
   with the beads, each piece lies in the disk of its own bead, the intervals are the same (so the order also), and in each disk `p` and `G`
   are the given ones up to one dilation. So it is a conclusion, not an assumption, which pieces lie in one bead; this matters if
   `W₁ + W₂ < k/2`. Nothing is assumed on the regularity of `p`.
4. The quantum area exists as a limit and gives the curve no mass. The field lies in `H^{-1/8}_loc`, and in this class it is the only
   extension of its restriction to the complement of the curve. So the fields of the two sides determine the field of the wedge.

Clauses 1, 3 and 4 are stated in the normal embedding (`cutWedge`).

*Difference from the paper.* "Determined" refers to the ordered pair of ordered chains; the unordered collection of disks would not suffice.
In clause 4 some class of fields is needed: an arbitrary distribution could be changed by a point mass on the curve. -/
theorem item_1_4 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) → Matched γ (d .left) .right (d .right) .left) ∧
    (∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (DBead γ 1), Measurable f ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
        HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)) →
        HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))) →
        ∀ᵐ ω ∂P, f (sector γ 0 (attach (X ω, c ω)), sector γ 1 (attach (X ω, c ω))) = beads γ (attach (X ω, c ω))) ∧
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) →
      ∃ (ℓ : ℕ → ℝ → ℝ≥0∞) (p₀ : ℕ → ℝ≥0∞ → Sph), Anc.InterfaceClock γ r d ℓ ∧
        (∀ i l h c, r i = some (l, h, c) → ∀ u ∈ unitInterval, p₀ i (ℓ i u) = (c 0).run u) ∧
        Anc.LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx) p₀
          (fun s m => ((d s).piece m).F) ∧
        ∀ I a b t p G, Anc.LenRealization γ (fun s => (d s).out) I a b t p G →
          ∃ e : ℕ → ℕ, BijOn e I {i | (r i).isSome} ∧ (∀ s m, ((d s).out m).isSome → e (t s m) = (d s).idx m) ∧
            ∀ i ∈ I, a i = ℓ (e i) 0 ∧ b i = ℓ (e i) 1 ∧ ∃ x : ℝ, 0 < x ∧
              (∀ l h c, r (e i) = some (l, h, c) → ∀ u ∈ unitInterval, p i (ℓ (e i) u) = dilation x ((c 0).run u)) ∧
              ∀ s m, ((d s).out m).isSome → t s m = i → EqOn (G s m) (dilation x ∘ ((d s).piece m).F) half) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) →
      QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧ qArea γ h (c 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧
      ∀ h' : HField, NegSobolev (1 / 8) h' →
        restrictField (win (H \ (c 0).finiteTrace)) h' = restrictField (win (H \ (c 0).finiteTrace)) h → h' = h :=
  have h := MoT.Anc.item1_4_of γ W₁ W₂ hγ h₁ h₂
  ⟨h.1, Full.item1_4_every γ W₁ W₂ hγ h₁ h₂, (MoT.Sk15.join_15_4 γ W₁ W₂ hγ h₁ h₂).2.2.2.1.mono fun _ H d hd =>
    have ⟨ℓ, p₀, a, b, c, u⟩ := H d hd
    ⟨ℓ, p₀, a, c, b, u⟩, h.2.2.2⟩

/-- **Theorem 1.5 (cutting and welding a quantum cone).** Let `0 < γ < 2` and `W > 0`. Cut a quantum cone `(ℂ, h, 0, ∞)` of weight `W` along an
independent whole-plane `SLE_k(W-2)` from `0`. The surface `(ℂ ∖ η, h, 0, ∞)` is a quantum wedge of weight `W`. It almost surely determines
the cone with the curve, and these are obtained by welding its left to its right boundary conformally, by quantum length.

*In Lean:*
1. There is one Borel map `f` such that, on every probability space, for every random field `h` whose surface is the cone of weight `W` (any
   embedding) and every independent curve `c`: the cut surface has the law `wedge γ W`; `f` gives back the cone with its curve from it, up
   to `z ↦ a z`, `a ∈ ℂ ∖ {0}`; the pieces of the cut are all components of the complement of the curve, each listed once.
2. In the normal embedding (`coneSlit`), as in the clauses below: a list of the pieces exists.
3. The two banks of the cut are welded by length.
4. The welding is unique, among all realizations of the length quotient, without any ambient field. There is a clock `ℓ` from `[0,1]` onto
   `[0,∞]` of the curve, which reads the quantum length on either bank, and the given pieces with the curve in this clock are a realization
   (`ConeRealization`). Any other one, that is any continuous path on the sphere from `0` to `∞` with conformal maps of the pieces onto
   distinct components of its complement which respects the identification by length at a dense set of positions, is the given one up to
   `z ↦ a z`. (Here all pieces lie in the one sphere, so there is no question which of them lie together, as in 1.4.)
5. The quantum area exists and gives the curve no mass; the field is in `H^{-1/8}_loc` and is there the only extension of its restriction to
   the complement of the curve.

*Difference from the paper.* For `W < k/2` the wedge is an ordered chain of beads, and the order is part of the data which determine the
cone. -/
theorem item_1_5 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    (∃ f : Chain (Bead γ) → DSphere γ 1, Measurable f ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve),
        HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) →
        HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0))) →
        HasLawOn P (fun ω => coneCut γ (h ω, c ω)) (wedge γ W) ∧
        (∀ᵐ ω ∂P, f (coneCut γ (h ω, c ω)) = DSphere.mk γ (h ω, c ω)) ∧
        ∀ᵐ ω ∂P, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single (h ω, c ω)) →
          ∀ U, IsComp ((c ω 0).trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
    (∀ᵐ q ∂coneSlit γ W, ∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) → Matched γ d .left d .right) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
      ∃ (ℓ : ℝ → ℝ≥0∞) (p₀ : ℝ≥0∞ → Sph), StrictMonoOn ℓ unitInterval ∧ ContinuousOn ℓ unitInterval ∧ ℓ 0 = 0 ∧ ℓ 1 = ⊤ ∧
        (∀ s m x, (d.out m).isSome → 0 < x → ℓ ((d.piece m).u s x) = bankPos γ d.out s m x) ∧
        (∀ u ∈ unitInterval, p₀ (ℓ u) = (q.2 0).run u) ∧ Anc.ConeRealization γ d.out p₀ (fun m => (d.piece m).F) ∧
        ∀ p G, Anc.ConeRealization γ d.out p G →
          ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p (ℓ u) = atInfinity (mulChart a) ((q.2 0).run u)) ∧
            ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half) ∧
    ∀ᵐ q ∂coneSlit γ W,
      QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane q.1)) (planeArea γ q.1) ∧
      planeArea γ q.1 (q.2 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) q.1 ∧
      ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
        restrictField (win ((q.2 0).finiteTrace)ᶜ) h' = restrictField (win ((q.2 0).finiteTrace)ᶜ) q.1 → h' = q.1 :=
  have h := Full.item1_5 γ W hγ hW
  ⟨Full.item1_5_every γ W hγ hW, h.2.mono fun _ h => h.1, h.1.2.1,
    (MoT.Sk16.j16_2 γ W hγ hW).2.2.mono fun _ h => h.2, h.1.2.2.2.2⟩

/-! ## 1.6 to 1.8: the topological mating of two excursions -/

section Mating

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- **Proposition 1.6.** Let `X, Y` be independent Brownian excursions on `[0,T]` and `C` larger than the maximum of `X + Y`. On the rectangle
`R = [0,T] × [0,C]` take the finest equivalence relation which joins any two points of a vertical segment from `(t, X_t)` to `(t, C - Y_t)`,
and any two points of a horizontal segment below the graph of `X` or above the graph of `C - Y`. Almost surely it is topologically closed:
if `x_j → x`, `y_j → y` and `x_j ~ y_j` for all `j`, then `x ~ y`.

*In Lean:* `hX`, `hY` say that `X`, `Y` are Brownian excursions of duration `T`, `hXY` that they are independent. `Top.matingSetoid` is the
relation. The conclusion: its graph is a closed subset of `R × R`.

*Difference from the paper.* None; one null set serves all heights `C`. -/
theorem item_1_6 (hT : 0 < T) (hX : Top.IsBrownianExcursion T X P) (hY : Top.IsBrownianExcursion T Y P) (hXY : Top.IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsClosed {p : Top.Rect T C × Top.Rect T C | Top.matingSetoid T (X · ω) (Y · ω) C p.1 p.2} :=
  Top.item_1_6 hT hX hY hXY

/-- **Proposition 1.7.** In the setting of 1.6 the quotient of `R` by the relation is almost surely homeomorphic to the sphere `S²`, and the map
`φ` which sends `t` to the common class of `(t, X_t)` and `(t, C - Y_t)` is a continuous surjection of `[0,T]` onto the quotient.

*In Lean:* `Top.Mating` is the quotient with the quotient topology.
1. `Top.IsTopSphere`: it is homeomorphic to the unit sphere of `ℝ³`.
2. There is a continuous surjective `φ`; for every `t` both points lie in the rectangle and `φ t` is the class of each of them.

*Difference from the paper.* None; one null set serves all heights `C`. -/
theorem item_1_7 (hT : 0 < T) (hX : Top.IsBrownianExcursion T X P) (hY : Top.IsBrownianExcursion T Y P) (hXY : Top.IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      Top.IsTopSphere (Top.Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Top.Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Top.Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Top.Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ :=
  Top.item_1_7 hT hX hY hXY

end Mating

/-- **Proposition 1.8 (R. L. Moore).** Let `~` be a topologically closed equivalence relation on `S²` whose classes are connected and not the
whole sphere. Then `S²/~` is homeomorphic to `S²` if and only if no class separates the sphere.

*In Lean:* `hclosed`, `hconn`, `hproper` are the three hypotheses, in this order. "Does not separate" is: the complement of the class is
connected.

*Difference from the paper.* None. -/
theorem item_1_8 (r : Setoid Top.S2) (hclosed : IsClosed {p : Top.S2 × Top.S2 | r p.1 p.2}) (hconn : ∀ a, IsConnected {b | r a b})
    (hproper : ∀ a, {b | r a b} ≠ univ) : Top.IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ :=
  Top.item_1_8 r hclosed hconn hproper

end MoT.Items
