import IGBlueprint.Lib.N14_1FinTrcTrfUpp

/-!
# The chain of cuts: its three pieces

`ChainS` joins the chords after two lower parts `ℓ`, `ℓ'` with the same crossing by a chain of cuts. In the chart of such a chord the tip is
at `0` and the goal at `∞`; the bank of the side `j` is first the crossing, from the tip backwards, then something deep, then the wall or the
curve which bounds the region. The deep part is cut off, on both banks.

* `Sct j κ b c`: a crosscut of the half plane with both ends on the ray of the side `j`, the outer end is `b`, the inner end `c`.
* `Pok`: two such crosscuts, the near one `κ` and the far one `κ'` in the pocket behind it. `Pok.Ok`: they are disjoint and nested; the function
  `u` is `1` on the near one; the function `v` is `1` on the bank from the tip to the near cut and `0` on the bank beyond it; a mark of the
  word is in the pocket behind the far cut, or beyond the near cut, and then `u` is `0` from there to the goal.
* `Poks`: the data have such pockets on both banks.
* `Rmd d q u N B x`: `x` are data of the region which remains when both far pockets are removed. The word is fixed only by its readings and by
  the place of its marks: a mark is on a far cut or beyond a near cut.
* `Match`: two data with pockets which have the same cuts in the plane and the same banks outside the pockets, with the same readings.

The three pieces.

1. `PocketS`: the pocket step. If `x` remains of `d`, then one chain of two cuts joins `d` and `x`.
2. `LastS`: the same last region. If the pockets of `d`, `d'` match, then the same `x` remains of both.
3. `ArcsS s`: the arcs, with `u`, `v` and the margins, in the situation of `ChainS s`.

`chainS_of_parts`: they give `ChainS s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N9_3Fin (ext Cht)

local notation "I" => unitInterval

/-- A crosscut of the half plane with both ends on one ray. -/
structure Sct (j : Side) (κ : ℝ → ℂ) (b c : ℝ) : Prop where
  cont : ContinuousOn κ I
  inj : InjOn κ I
  zero : κ 0 = b
  one : κ 1 = c
  up : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (κ t).im
  out : b ∈ j.ray
  inn : c ∈ j.ray
  lt : |c| < |b|

/-- Two crosscuts, `κ` from `b` to `c` and `κ'` from `b'` to `c'`. -/
structure Pok where
  κ : ℝ → ℂ
  κ' : ℝ → ℂ
  b : ℝ
  c : ℝ
  b' : ℝ
  c' : ℝ

/-- The trace of the far cut. -/
def Pok.far (q : Pok) : Set Sph := pt '' (q.κ' '' I)

/-- The bank of the side `j` outside the pocket behind the far cut. -/
def Pok.free (q : Pok) (j : Side) (y : ℝ) : Prop := y ∈ j.ray ∧ (|y| < |q.c'| ∨ |q.b'| < |y|)

/-- **A pocket on the bank of the side `j`.** -/
structure Pok.Ok (q : Pok) (j : Side) (d : ChordData) (u v : ℂ → ℝ) : Prop where
  sct : Sct j q.κ q.b q.c
  sct' : Sct j q.κ' q.b' q.c'
  inn : |q.c| < |q.c'|
  out : |q.b'| < |q.b|
  off : Disjoint (q.κ '' I) (q.κ' '' I)
  one : ∀ t ∈ I, ext u (d.f (pt (q.κ t))) = 1
  high : ∀ x ∈ j.ray, |x| ≤ |q.c| → ext v (d.f (realPt x)) = 1
  low : ∀ x ∈ j.ray, |q.b| ≤ |x| → ext v (d.f (realPt x)) = 0
  mark : ∀ m ∈ d.w.atSide j, (|q.c'| < |m.1| ∧ |m.1| < |q.b'|) ∨
    (|q.b| ≤ |m.1| ∧ ∀ x ∈ j.ray, |m.1| ≤ |x| → ext u (d.f (realPt x)) = 0)

/-- **Pockets on both banks.** The tip and the goal are boundary points with one access. -/
structure Poks (N : ℕ) (B : ℝ) (d : ChordData) (q : Side → Pok) (u v : ℂ → ℝ) : Prop where
  good : d.good
  legal : d.w.legal
  bdd : d.bounded N B
  ends : Ends d
  tip : ∀ p ∈ closure half, d.f p = d.f (pt 0) → p = pt 0
  ok : ∀ j, (q j).Ok j d u v
  sep : Disjoint ((q .left).κ '' I ∪ (q .left).κ' '' I) ((q .right).κ '' I ∪ (q .right).κ' '' I)

/-- A path from the start to the goal on which `u` is `0`. -/
def Way0 (u : ℂ → ℝ) (d : ChordData) : Prop := ∃ γ : ℝ → Sph, ContinuousOn γ I ∧ MapsTo γ I (closure half) ∧ γ 0 = pt 0 ∧ γ 1 = pole ∧
  ∀ t ∈ I, ext u (d.f (γ t)) = 0

/-- **The data `x` remain when the far pockets are removed.** -/
structure Rmd (d : ChordData) (q : Side → Pok) (u : ℂ → ℝ) (N : ℕ) (B : ℝ) (x : ChordData) (φ : SphereMap) : Prop where
  legal : x.w.legal
  bdd : x.bounded N B
  cht : Cht φ
  zero : φ (pt 0) = pt 0
  top : φ pole = pole
  eq : ∀ p ∈ closure half, x.f p = d.f (φ p)
  off : ∀ j, Disjoint (φ '' half) (q j).far
  bd : ∀ y : ℝ, φ (realPt y) ∈ half → ∃ j, φ (realPt y) ∈ (q j).far
  read : ∀ j y, (q j).free j y → ∃ y' ∈ j.ray, φ (realPt y') = realPt y ∧ x.w.cum j |y'| = d.w.cum j |y|
  mark : ∀ j, ∀ m ∈ x.w.atSide j, φ (realPt m.1) ∈ (q j).far ∨
    ∃ y ∈ j.ray, |(q j).b| ≤ |y| ∧ φ (realPt m.1) = realPt y ∧ ∀ r ∈ j.ray, |y| ≤ |r| → ext u (d.f (realPt r)) = 0

/-- The plane set of the boundary which remains: the far cuts and the banks outside the far pockets. -/
def Rim (d : ChordData) (q : Side → Pok) : Set Sph := {p | ∃ j, p ∈ d.f '' (q j).far ∨ ∃ y, (q j).free j y ∧ d.f (realPt y) = p}

/-- One half of `Match`: a point of a bank of `d` outside the pocket is a point of the same bank of `d'`, with the same reading. -/
def Bnk (d d' : ChordData) (q q' : Side → Pok) : Prop := ∀ j y, (q j).free j y → ∃ y', (q' j).free j y' ∧
  (|y| < |(q j).c'| ↔ |y'| < |(q' j).c'|) ∧ d'.f (realPt y') = d.f (realPt y) ∧ d'.w.cum j |y'| = d.w.cum j |y|

/-- **The pockets match.** The point `r` is on the real line, and near it there is nothing of the rim in the upper half plane: there the two regions
are on the same side. -/
structure Match (d d' : ChordData) (q q' : Side → Pok) : Prop where
  up : MapsTo d.f half half
  up' : MapsTo d'.f half half
  far : ∀ j, ∀ t ∈ I, d.f (pt ((q j).κ' t)) = d'.f (pt ((q' j).κ' t))
  near : ∀ j, d.f (realPt (q j).b) = d'.f (realPt (q' j).b)
  tip : d.f (pt 0) = d'.f (pt 0)
  bank : Bnk d d' q q'
  bank' : Bnk d' d q' q
  inj : ∀ j, InjOn (fun y : ℝ => d.f (realPt y)) {y | (q j).free j y}
  inj' : ∀ j, InjOn (fun y : ℝ => d'.f (realPt y)) {y | (q' j).free j y}
  wall : ∃ (j : Side) (y r : ℝ), (q j).free j y ∧ d.f (realPt y) = realPt r ∧ realPt r ∉ closure (Rim d q ∩ half)

/-! ### The three pieces -/

/-- **Piece 1, the pocket step.** The data between are `d` without the far pocket of one bank; on this bank the word is the one of `x`, on the other
one it is the one of `d`. -/
def PocketS : Prop := ∀ (N : ℕ) (B E B₁ ρ : ℝ) (R : Region) (d : ChordData) (q : Side → Pok) (u v : ℂ → ℝ) (x : ChordData) (φ : SphereMap),
  0 < B → Tfn u E → Tfn v E → (∀ z, ‖fderiv ℝ v z‖ ≤ B₁) → (∀ z ∈ tsupport v, ‖z‖ ≤ ρ) → (∀ p ∈ R, ext u p = 0) →
    Poks N B d q u v → Rmd d q u N B x φ → Way0 u x → ∃ b, Ends b ∧ Link N B E B₁ ρ R d b ∧ Link N B E B₁ ρ R b x

/-- **Piece 2, the same last region.** -/
def LastS : Prop := ∀ (N : ℕ) (B E : ℝ) (d d' : ChordData) (q q' : Side → Pok) (u v : ℂ → ℝ), 0 < B → Tfn u E →
  Poks N B d q u v → Poks N B d' q' u v → Match d d' q q' → Way0 u d →
    ∃ x φ φ', Rmd d q u N B x φ ∧ Rmd d' q' u N B x φ' ∧ Way0 u x

/-- **Piece 3, the arcs**, for both banks. The constants `E`, `B₁`, `ρ` do not depend on the curves and on the words. -/
def ArcsS (s : Side) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (E B₁ ρ : ℝ) (u v : ℂ → ℝ), Tfn u E ∧ Tfn v E ∧ (∀ z, ‖fderiv ℝ v z‖ ≤ B₁) ∧
      (∀ z ∈ tsupport v, ‖z‖ ≤ ρ) ∧ (∀ p ∈ (outT s a θ (turn e γ) G σ).R, ext u p = 0) ∧ ∀ X Z d d',
        TwoS (OutS s) s (inT s a θ (turn e γ) G σ) a L B X Z d d' → ∀ c t c' t' ℓ ℓ',
          Aft d (outT s a θ (turn e γ) G σ).E c t ℓ → Aft d' (outT s a θ (turn e γ) G σ).E c' t' ℓ' →
          LowG (outT s a θ (turn e γ) G σ) ℓ → LowG (outT s a θ (turn e γ) G σ) ℓ' →
          crs (outT s a θ (turn e γ) G σ).E ℓ = crs (outT s a θ (turn e γ) G σ).E ℓ' →
            ∃ q q', Poks L B (d.after c t) q u v ∧ Poks L B (d'.after c' t') q' u v ∧ Match (d.after c t) (d'.after c' t') q q'

/-! ### The assembly -/

theorem Rmd.ends {d x : ChordData} {q : Side → Pok} {u : ℂ → ℝ} {N : ℕ} {B : ℝ} {φ : SphereMap} (h : Rmd d q u N B x φ) (hd : Ends d) : Ends x :=
  fun p hp => by
    rw [h.eq p hp, hd _ (h.cht.maps hp)]
    exact ⟨fun e => h.cht.inj hp N4_5.pole_mem_closure_half (e.trans h.top.symm), fun e => by rw [e, h.top]⟩

theorem way0_of {Q : Tst} {d : ChordData} {u : ℂ → ℝ} (h : Way Q d) (hd : d.good) (hu : ∀ p ∈ Q.R, ext u p = 0) : Way0 u d := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hc := N17_2Window.continuous_run c
  refine ⟨c.run, hc.continuousOn, fun t ht => h1 ⟨t, ht, rfl⟩, h2, h3, fun t ht => hu _ (h4.rcd ?_)⟩
  rw [N4_1.trace_map_compact (N4_1.isCompact_trace c) subset_rfl (hd.2.1.2.mono h1)]
  exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- **The chain of cuts from its three pieces.** -/
theorem chainS_of_parts {s : Side} (h1 : PocketS) (h2 : LastS) (h3 : ArcsS s) : ChainS s := by
  intro L B hB
  obtain ⟨a₀, b0, h⟩ := h3 L B hB
  refine ⟨L, B, hB, a₀, b0, fun a ha θ i0 i1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₀, s0, h⟩ := h a ha θ i0 i1 e γ hγ G hG
  refine ⟨σ₀, s0, fun σ j0 j1 => ?_⟩
  obtain ⟨E, B₁, ρ, u, v, tu, tv, v1, v2, hu, h⟩ := h σ j0 j1
  refine ⟨E, B₁, ρ, fun X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr hw => ?_⟩
  obtain ⟨q, q', p, p', hm⟩ := h X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr
  obtain ⟨x, φ, φ', r, r', w⟩ := h2 L B E _ _ q q' u v hB tu p p' hm (way0_of hw p.good hu)
  obtain ⟨b, e1, l1, l2⟩ := h1 L B E B₁ ρ _ _ q u v x φ hB tu tv v1 v2 hu p r w
  obtain ⟨b', e2, l3, l4⟩ := h1 L B E B₁ ρ _ _ q' u v x φ' hB tu tv v1 v2 hu p' r' w
  exact ⟨b, x, b', e1, r.ends p.ends, e2, l1, l2, l4.symm, l3.symm⟩

end IGBlueprint.Lib.N14_1FinTrc
