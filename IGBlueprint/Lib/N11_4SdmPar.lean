import IGBlueprint.Lib.N11_4SdmDefs
import IGBlueprint.Lib.N11_1WidRTop

/-! # Node 11.4, the middle of a walk: the open parts

Only 11.1, deterministic or measurability, one gate or `n` gates, no labels:
* `SeenNear`: seen twins have close laws in the gate. It is `NearOrd` with what is SEEN from the gate in place of the whole window; it also serves the
  redrawn chord.
* `PairStep`: two laws in one gate with the same readings on the rails are equivalent, with affinity `≥ c`. `Unif` for two chords which are not a comparison.
* `FacFullR`: `FacFull` with the density of the laws in place of their affinities.

The middle of a walk:
* `CapWish`: the comparisons at three gates, one after the other: beside the box towards the flank (`0`, only for the first stroke from a box), beside the
  box towards the middle (`1`), beyond the other box (`2`). The last domain depends on the records only. For the group of the middle.
* `ChainPart`: the walk is drawn in strokes; Borel and analytic, no estimates.
* `SeenPart`: what is seen from the gates: the same before and after the way along the flank, and near the ends the same for records which match. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_1FinAff (af)
open Strand (Based)

/-! ### The parts of 11.1 -/

/-- **Seen twins have close laws in the gate**, for every large radius. -/
def SeenNear : Prop := ∀ [Wid.Tall] (k δ B : ℝ) (N : ℕ), ordinary k → 0 < δ → 0 < B → ∀ ε : ℝ, 0 < ε →
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ P P' : Wid.Partition 1, P.valid N B δ → P'.valid N B δ → EqOn (P.place 0) (P'.place 0) Wid.withRails →
    ∀ e e' : Curve, Twn k (P.place 0 Wid.rCenter) R P.d (P.physical e) P'.d (P'.physical e') →
      ∀ K K' m m', Wid.N11_1Rep.Law k P e K m → Wid.N11_1Rep.Law k P' e' K' m' →
        1 - ε ≤ af (K.map (Wid.N11_1FinDefs.obs k P)) (K'.map (Wid.N11_1FinDefs.obs k P'))

/-- **Two laws in one gate with the same readings on the rails.** -/
def PairStep : Prop := ∀ [Wid.Tall] (k δ B : ℝ) (N : ℕ), ordinary k → 0 < δ → 0 < B → ∃ c : ℝ, 0 < c ∧
  ∀ P P' : Wid.Partition 1, P.valid N B δ → P'.valid N B δ → EqOn (P.place 0) (P'.place 0) Wid.withRails →
    (∀ z ∈ Wid.withRails \ Wid.rect, P.d.sameReading P'.d (P.gate 0 z) (P'.gate 0 z)) →
    ∀ e e' K K' m m', Wid.N11_1Rep.Law k P e K m → Wid.N11_1Rep.Law k P' e' K' m' →
      Equivalent (K.map (Wid.N11_1FinDefs.obs k P)) (K'.map (Wid.N11_1FinDefs.obs k P')) ∧
      c ≤ af (K.map (Wid.N11_1FinDefs.obs k P)) (K'.map (Wid.N11_1FinDefs.obs k P'))

/-- `Wid.N11_1Rep.Fac` with the density: one density `D` leads from the laws in the gates for the first chord to those for the second one, before the
curve and after the record `e`. -/
def FacR [Wid.Tall] {n : ℕ} (k : ℝ) (C : Wid.Comparison n) (e : Curve) (x : ℝ) (K : Bool → Measure HField) (m : Bool → ℂ → ℝ) : Prop :=
  (∀ t, Wid.N11_1Rep.Law k (C.A t) e (K t) (m t)) ∧ ∃ D : Wid.N11_1FinDefs.Row n → ℝ≥0∞, N11_1FinAff.Pos D ∧
    Wid.N11_1FinDefs.initial k (C.A true) = (Wid.N11_1FinDefs.initial k (C.A false)).withDensity D ∧
    ENNReal.ofReal (Real.exp x) • (K true).map (Wid.N11_1FinDefs.obs k (C.A true)) = ((K false).map (Wid.N11_1FinDefs.obs k (C.A false))).withDensity D

/-- **The good records of a Borel family**, with the density. The words of `FacFull` with `FacR` for `Fac`, for one gate. -/
def FacFullR : Prop := ∀ [Wid.Tall] (k δ B : ℝ) (N : ℕ), ordinary k → 0 < δ → 0 < B → Wid.Hh * min δ 1 = 1 →
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (C : Z → Comparison 1), Ana V →
    (∀ z ∈ V, Comparison.validW (C z) N B δ) → Fam V C → ∀ g : Z × Curve → ℝ, Measurable g →
    (∀ z ∈ V, logDensity ((C z).law k true) ((C z).law k false) fun e => g (z, e)) →
    ∃ G : Set (Z × Curve), Ana G ∧ (∀ y ∈ G, y.1 ∈ V ∧ ∃ K m, FacR k (N11_1Wid.tallC (C y.1) δ) y.2 (g y) K m) ∧
      ∀ z ∈ V, ∀ᵐ e ∂(C z).law k false, (z, e) ∈ G

/-! ### The gates of a walk -/

variable {A : Scheme}

/-- The gate `j` is used at the state `z`. -/
def Act (j : Fin 3) (z : Pt) : Prop := j = 0 → z.μ = .fresh

/-- The end at which the gate `j` lies. -/
def gEnd (Φ : Strand A) (j : Fin 3) : End := if j = 2 then Φ.b else Φ.a

/-- The radii `r` for which the band round the centre of a gate contains each of the other gates, or misses it: the gates lie within `H` of the heights of
their ends, and the two ends have opposite signs. -/
def Rad (Φ : Strand A) (H r : ℝ) : Prop := 2 * H < r ∧ (r + 2 * H < Φ.h Φ.a + Φ.h Φ.b ∨ |Φ.h Φ.a + Φ.h Φ.b| + 2 * H < r)

/-- The two banks which the gate `j` joins. -/
def bk₁ (Φ : Strand A) (j : Fin 3) (z : Pt) : Set Sph := if j = 0 then wal Φ z.y \ z.P.trace else z.x.openTrace
def bk₂ (Φ : Strand A) (j : Fin 3) (z : Pt) : Set Sph :=
  if j = 2 then wal Φ z.y \ z.P.trace else if Boxed Φ.i Φ.a Φ.u then z.u.1.trace else z.P.trace ∩ wal Φ z.y

/-- The gate `g` does not lie around the tip: launch and goal are joined off it. -/
def Past (z : Pt) (g : ℂ → Sph) : Prop :=
  ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ z.d.region ∧ Disjoint K (g '' transverse) ∧ z.d.launch ∈ closure K ∧ z.d.goal ∈ closure K

/-- **Where the gate `j` lies**: within `H` of the height of its end, in the domain, from one bank to the other, off all strokes. -/
structure Seat (Φ : Strand A) (H : ℝ) (z : Pt) (j : Fin 3) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g withRails
  inside : g '' rect ⊆ z.d.region
  near : ∀ p ∈ withRails, |level (g p) - (gEnd Φ j).sign * Φ.h (gEnd Φ j)| ≤ H
  rails : (∀ p ∈ withRails, p.im = 0 → g p ∈ bk₁ Φ j z) ∧ (∀ p ∈ withRails, p.im = 1 → g p ∈ bk₂ Φ j z) ∨
    (∀ p ∈ withRails, p.im = 1 → g p ∈ bk₁ Φ j z) ∧ ∀ p ∈ withRails, p.im = 0 → g p ∈ bk₂ Φ j z
  off : ∀ σ, Stroke Φ z σ → Disjoint σ.trace (g '' withRails)
  past : j = 0 → Past z g

/-- A stroke, or nothing. -/
def StrokeOr (Φ : Strand A) (z : Pt) (σ : Curve) : Prop := Stroke Φ z σ ∨ σ = Curve.const z.d.launch

/-- The path `σ` touches the line of `d`, after its start, at no idle mark: at a mark where it touches the line the reading jumps. (An idle mark can be seen
through a cusp of the path without its neighbours, and then its reading is in no clause of `Twn`.) -/
def Firm (d : ChordData) (σ : Curve) : Prop := ∀ s : Side, ∀ u ∈ s.ray, u ∈ d.w.marks → d.f (realPt u) ∈ σ.trace → d.f (realPt u) ≠ d.launch →
  ¬ ∀ᶠ r in 𝓝 |u|, d.w.cum s r = d.w.cum s |u|

theorem firm_const (d : ChordData) : Firm d (Curve.const d.launch) := fun _ _ _ _ h h' => absurd (by rwa [DefectA06.trace_const] at h) h'

/-- **The comparisons at the three gates.** `C j z` compares the domain with the gates before `j` closed and the one in which also `j` is closed; `T j z` is the
law of the stroke with the gates before `j` closed; if all are closed it is `Rf`, which sees the records, the crossing and the path so far. -/
structure CapOK (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) (C : Fin 3 → Pt → Comparison 1) (T : Fin 4 → Pt → Measure Curve)
    (Rf : Kernel (Ref × Curve) Curve) : Prop where
  valid : ∀ z, Ready Φ N₀ B₀ z → ∀ j, Act j z → Comparison.validW (C j z) N B δ
  -- the chain of the domains
  dom : ∀ z, Ready Φ N₀ B₀ z → (if z.μ = .fresh then C 0 z else C 1 z).before.d = z.d
  next₀ : ∀ z, Ready Φ N₀ B₀ z → z.μ = .fresh → (C 0 z).alt.d = (C 1 z).before.d
  next₁ : ∀ z, Ready Φ N₀ B₀ z → (C 1 z).alt.d = (C 2 z).before.d
  -- the laws of the stroke
  law : ∀ z, Ready Φ N₀ B₀ z → z.μ ≠ .idle → T 0 z = strokeLaw Φ z ∧ (z.μ ≠ .fresh → T 1 z = T 0 z) ∧ T 3 z = Rf (z.rf Φ) ∧
    ∀ j, Act j z → T j.castSucc z = ((C j z).law Φ.k false).map (C j z).before.physical ∧ T j.succ z = ((C j z).law Φ.k true).map (C j z).before.physical
  /-- for a Borel family of states the comparisons are a Borel family, and the record is read back from the stroke -/
  borel : ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (S : Z → Pt), Ana V → BorelPt V S →
    (∀ q ∈ V, Ready Φ N₀ B₀ (S q) ∧ (S q).μ ≠ .idle) → ∀ j, (∀ q ∈ V, Act j (S q)) → Fam V (fun q => C j (S q)) ∧
      (∃ Lw : Bool → Kernel Z Curve, (∀ t, IsFiniteKernel (Lw t)) ∧ ∀ q ∈ V, ∀ t, (C j (S q)).law Φ.k t = Lw t q) ∧
      ∃ ph rd : Z × Curve → Curve, Measurable ph ∧ Measurable rd ∧ ∀ q ∈ V,
        (∀ e : Curve, e.trace ⊆ closure half → ph (q, e) = (C j (S q)).before.physical e) ∧ ∀ᵐ e ∂(C j (S q)).law Φ.k false, rd (q, ph (q, e)) = e
  -- the gates
  seat : ∀ z, Ready Φ N₀ B₀ z → ∀ j, Act j z → Seat Φ H z j ((C j z).before.place 0)
  place : ∀ z z', Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' →
    EqOn ((C j z).before.place 0) ((C j z').before.place 0) withRails
  read : ∀ z z', Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' → ∀ q ∈ withRails \ rect,
    (C j z).before.d.sameReading (C j z').before.d ((C j z).before.gate 0 q) ((C j z').before.gate 0 q)
  /-- **locality**: chords which are seen as twins from the gate `j` are seen as twins also with the gates before `j`, or up to `j`, closed,
  if no gate is cut by the edge of the band (else the place of a closed gate in the order of the boundary would not be seen) -/
  loc : ∀ z z', Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' → ∀ σ σ', StrokeOr Φ z σ → StrokeOr Φ z' σ' →
    Firm z.d σ → Firm z'.d σ' → ∀ r : ℝ, 0 < r → Rad Φ H r → Twn Φ.k ((C j z).before.place 0 rCenter) r z.d σ z'.d σ' →
      ∀ t, Twn Φ.k ((C j z).before.place 0 rCenter) r ((C j z).A t).d σ ((C j z').A t).d σ'

/-- **The comparisons at the gates exist**, with constants for all copies. -/
def CapWish (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H Dm : ℝ), 0 < B ∧ 0 < δ ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ (Cs : Fin 3 → Pt → Comparison 1) (T : Fin 4 → Pt → Measure Curve) (Rf : Kernel (Ref × Curve) Curve),
        IsFiniteKernel Rf ∧ CapOK Φ N₀ B₀ N B δ H Cs T Rf

/-! ### The chain of the strokes -/

/-- **The walk between the boxes in strokes.** `S` gives the state of a good live point `(environment, path so far)`. -/
structure ChainOK (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (r : Rule Ref) (b : Back r) (St : Kernel (Env × Curve) Curve) (E : Set Env)
    (V : Set (Env × Curve)) (Gs : Set ((Env × Curve) × Curve)) (S : Env × Curve → Pt) (n : ℕ) (F : Set (Ref × Curve)) : Prop where
  aE : Ana E
  aV : Ana V
  mF : MeasurableSet F
  disj : ∀ z ∈ F, z ∉ r.Lv
  borel : BorelPt V S
  ready : ∀ z ∈ V, z.1 ∈ E ∧ (see z.1, z.2) ∈ r.Lv ∧ Ready Φ N₀ B₀ (S z) ∧ (S z).μ ≠ .idle ∧ (S z).env Φ = z.1 ∧ (S z).m = z.2
  /-- the middle and the first walk are read from the environment -/
  same : ∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 → (S z).x = (S z').x ∧ (S z).y = (S z').y
  /-- the first path is the point on the box, or the way along the flank to the first mark -/
  ini : ∀ y m, (y, m) ∈ V → ((S (y, m)).μ = .fresh ↔ Boxed Φ.i Φ.a Φ.u ∧ m = r.ini (see y)) ∧
    (¬Boxed Φ.i Φ.a Φ.u → (r.ini (see y)).Prefix m ∧ (r.ini (see y)).trace ⊆ wal Φ (S (y, m)).y)
  stroke : ∀ z ∈ V, St z = strokeLaw Φ (S z)
  /-- the good strokes -/
  aG : Ana Gs
  arcs : ∀ q ∈ Gs, q.1 ∈ V ∧ Stroke Φ (S q.1) q.2
  /-- a stroke touches the line at no idle mark after its start -/
  firm : ∀ z ∈ V, ∀ σ, Stroke Φ (S z) σ → Firm (S z).d σ
  full : ∀ z ∈ V, ∀ᵐ σ ∂strokeLaw Φ (S z), (z, σ) ∈ Gs
  follow : ∀ z ∈ V, ∀ σ, Stroke Φ (S z) σ → Follow Φ (S z) σ (r.nx ((see z.1, z.2), σ))
  back : ∀ z ∈ V, ∀ σ, Stroke Φ (S z) σ → b.prv (see z.1, r.nx ((see z.1, z.2), σ)) = (z.2, σ) ∧
    b.cnt (see z.1, r.nx ((see z.1, z.2), σ)) = b.cnt (see z.1, z.2) + 1
  /-- a path in `F` is over -/
  ends : ∀ z ∈ V, ∀ σ, Stroke Φ (S z) σ → (see z.1, r.nx ((see z.1, z.2), σ)) ∈ F → Over Φ (S z).y z.1.2 (r.nx ((see z.1, z.2), σ))
  /-- a walk which only follows the flank -/
  idle : ∀ y ∈ E, (see y, r.ini (see y)) ∈ F → ∃ z, Ready Φ N₀ B₀ z ∧ z.μ = .idle ∧ z.env Φ = y ∧ z.m = r.ini (see y) ∧ Over Φ z.y y.2 z.m
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x,
    Φ.law₁ x y = Φ.law₀ x y ⊗ₘ ((r.pull see meas_see).tot St n (measurableSet_preimage ((meas_see.comp measurable_fst).prodMk measurable_snd) mF)).comap
      (Prod.mk (Φ.view x y)) measurable_prodMk_left
  live : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ u ∂Φ.law₀ x y, (Φ.view x y, u) ∈ E ∧ ∀ j,
    ∀ᵐ m ∂(r.pull see meas_see).run St j (Φ.view x y, u), (see (Φ.view x y, u), m) ∈ r.Lv → ((Φ.view x y, u), m) ∈ V

/-- **The walk is drawn in strokes.** -/
def ChainPart (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ (N₀ : ℕ) (B₀ Dm : ℝ), ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ (r : Rule Ref) (b : Back r) (St : Kernel (Env × Curve) Curve) (_ : IsFiniteKernel St) (E : Set Env) (V : Set (Env × Curve))
        (Gs : Set ((Env × Curve) × Curve)) (S : Env × Curve → Pt) (n : ℕ) (F : Set (Ref × Curve)), ChainOK Φ N₀ B₀ r b St E V Gs S n F

/-! ### What is seen from the gates -/

/-- The path from the box of the state is the first one of its walk. -/
def FirstOf (Φ : Strand A) (z : Pt) : Prop := z.μ = .fresh ∨ ¬Boxed Φ.i Φ.a Φ.u ∧ z.m.trace ⊆ wal Φ z.y

/-- The state `z` and the stroke `σ` are the last ones of the arc `m`. -/
def LastOf (Φ : Strand A) (z : Pt) (σ m : Curve) : Prop :=
  (Stroke Φ z σ ∧ z.μ ≠ .idle ∧ Follow Φ z σ m) ∨ (z.μ = .idle ∧ σ = Curve.const z.d.launch ∧ m = z.m)

/-- The arc `m` of the walk of the state `z` has been drawn: it has a last state and a last stroke. -/
def Ended (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (m : Curve) : Prop :=
  ∃ w σ, Ready Φ N₀ B₀ w ∧ w.x = z.x ∧ w.y = z.y ∧ w.u = z.u ∧ LastOf Φ w σ m

/-- **The way along the flank changes nothing which is seen from the gates `1` and `2`.** -/
def Carried (Φ : Strand A) (N₀ : ℕ) (B₀ H : ℝ) : Prop :=
  ∀ z z' σ, Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → z.μ ≠ .idle → z'.μ = .launch → z.x = z'.x → z.y = z'.y → z.u = z'.u → Stroke Φ z σ → Follow Φ z σ z'.m →
    ∀ j : Fin 3, j ≠ 0 → ∀ g, Seat Φ H z j g → Seat Φ H z' j g → ∀ r : ℝ, 0 < r → Twn Φ.k (g rCenter) r z.d σ z'.d (Curve.const z'.d.launch)

/-- **Two walks with the same missing ends whose records match**: the same key; from the gates the first domains are seen as twins, after the
first strokes for the gate `0`, and after the last strokes for the gates `1` and `2`. -/
def Matched (Φ : Strand A) (N₀ : ℕ) (B₀ H R r : ℝ) : Prop :=
  ∀ z z' m m', Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → Over Φ z.y z.u m → Over Φ z'.y z'.u m' → Ended Φ N₀ B₀ z m → Ended Φ N₀ B₀ z' m' →
    z.m.Prefix m → z'.m.Prefix m' → z.u = z'.u →
    (Φ.view z.x z.y).2 = (Φ.view z'.x z'.y).2 → Φ.Match R (Φ.view z.x z.y).1 (Φ.view z'.x z'.y).1 (z.u.1.join m) (z.u.1.join m') →
    key Φ z = key Φ z' ∧
    (FirstOf Φ z → FirstOf Φ z' → ∀ j, Act j z → Act j z' → ∀ g, Seat Φ H z j g → Seat Φ H z' j g →
      Twn Φ.k (g rCenter) r z.d (Curve.const z.d.launch) z'.d (Curve.const z'.d.launch)) ∧
    (z.μ = .fresh → z'.μ = .fresh → ∀ σ σ', Stroke Φ z σ → Stroke Φ z' σ' → (z.m.join σ).Prefix m → (z'.m.join σ').Prefix m' →
      ∀ g, Seat Φ H z 0 g → Seat Φ H z' 0 g → Twn Φ.k (g rCenter) r z.d σ z'.d σ') ∧
    ∀ σ σ', LastOf Φ z σ m → LastOf Φ z' σ' m' → ∀ j : Fin 3, j ≠ 0 → ∀ g, Seat Φ H z j g → Seat Φ H z' j g → Twn Φ.k (g rCenter) r z.d σ z'.d σ'

/-- **What is seen from the gates.** Plane topology. -/
def SeenPart (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ H : ℝ), ∃ Dm : ℝ,
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → Carried Φ N₀ B₀ H) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → Matched Φ N₀ B₀ H R r

end IGBlueprint.Lib.N11_4Sdm
