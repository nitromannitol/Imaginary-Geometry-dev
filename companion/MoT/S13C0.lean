import MoT.S13C0C
import MoT.S13C0D
import MoT.S13C0E
import MoT.Anc12Weld
import MoT.Anc11Def

/-!
# 13.C0: the list of the pieces exists, and the ordered chain does not depend on it

Differences from the plan, which asks only that every component is a piece:
* that hypothesis is not needed, neither for existence nor for uniqueness;
* existence needs different labels of the beads (`Labelled`): the order of a list is given by real labels, and two
  beads with one label would be incomparable while the pieces inside each are ordered. One bead: automatic;
* uniqueness needs `GoodWalls`: a wall which runs several times along the same domain does not fix the times of the
  piece. For 12.2 it follows from the clauses `simple` and `order` of `Weldable`; no hypothesis is added there.
-/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint MoT.Anc

namespace MoT.S13C0

variable {γ : ℝ}

/-- **13.C0** (text §12, set-up before 12.2: "the two ordered chains"; §13, first paragraph). Deterministic.
`K` is the region of the field (half-plane or plane), `r` a chain of beads with curves, `A` the rule which
gives the two walls. If the beads have different labels, a list of the pieces between the walls exists.
If moreover the walls of every bead are good, any two lists give the same ordered chain of surfaces (each surface
modulo dilation), and this chain is `cut`. No hypothesis on the components is needed: components which
are not pieces are in no list. -/
theorem pieces_chain {K : Region} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve}
    {r : RawChain (Dec V n)} (hK : IsOpen K) (hKV : K ⊆ onSphere V) (hr : Labelled r)
    (hA : ∀ i l h c, r i = some (l, h, c) → GoodWalls (A c)) :
    (∃ d : CutData, d.Of γ K A r) ∧
      (∀ d d' : CutData, d.Of γ K A r → d'.Of γ K A r → plainBeads γ d.out = plainBeads γ d'.out) ∧
      ∀ d : CutData, d.Of γ K A r → cut γ K A r = plainBeads γ d.out := by
  have h := fun (d d' : CutData) (hd : d.Of γ K A r) (hd' : d'.Of γ K A r) => list_unique (γ := γ) hKV hA hd hd'
  have hex : ∃ d : CutData, d.Of γ K A r := exists_list hK hr
  refine ⟨hex, h, fun d hd => ?_⟩
  unfold cut
  rw [dite_eq_left hex]
  exact h _ _ hex.choose_spec hd

theorem isOpen_half : IsOpen half := Lib.N1_2.isRegion_half.1

theorem isOpen_planeRegion : IsOpen planeRegion := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_univ

theorem labelled_single {X : Type} (x : X) : Labelled (RawChain.single x) := by
  intro i j hi hj _
  have h : ∀ i, (RawChain.single x i).isSome → i = 0 := fun i hi => by
    by_contra h; simp [RawChain.single, h] at hi
  rw [h i hi, h j hj]

theorem single_eq {X : Type} {x y : X} {i : ℕ} {l : ℝ} (h : RawChain.single x i = some (l, y)) : i = 0 ∧ x = y := by
  by_cases hi : i = 0
  · simp only [RawChain.single, hi, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hi, h.2⟩
  · simp [RawChain.single, hi] at h

/-- The same for the sectors of a half-plane chain with `n` curves (used in 13.C). -/
theorem sector_chain {n : ℕ} {r : RawChain (Dec hWin n)} (hr : Labelled r) (i : Fin (n + 1))
    (hA : ∀ j l h c, r j = some (l, h, c) → GoodWalls (walls i c)) :
    (∃ d : CutData, d.Of γ half (walls i) r) ∧
      ∀ d : CutData, d.Of γ half (walls i) r → sector γ i r = plainBeads γ d.out :=
  have h := pieces_chain (γ := γ) isOpen_half (V := hWin) Subset.rfl hr hA
  ⟨h.1, h.2.2⟩

/-- The same for the plane cut along one curve (used in 8.S1). The curve may touch itself. -/
theorem coneCut_chain (p : Dec ⊤ 1) (hp : OnceDense (p.2 0)) :
    (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single p)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single p) →
        coneCut γ p = plainBeads γ d.out :=
  have h := pieces_chain (γ := γ) (A := slitWalls) isOpen_planeRegion (V := ⊤) Subset.rfl (labelled_single p)
    fun i l h c e => by
      obtain ⟨-, rfl⟩ := single_eq e
      exact goodWalls_slit hp
  ⟨h.1, h.2.2⟩

/-- The same for a configuration of 12.2: clause 1 of `anc_12_2`, and every component is in one of the two lists. -/
theorem weld_chain {R : MeasureTheory.Measure ℂ → HField} {x : Weld} (hx : Weldable γ R x) :
    (∃ d, IsCut γ x.raw d) ∧
      (∀ d, IsCut γ x.raw d → x.sides γ = (plainBeads γ (d .left).out, plainBeads γ (d .right).out)) ∧
      ∀ d, IsCut γ x.raw d → ∀ U, IsComp (half \ x.c.trace) U →
        ∃ s m, ((d s).out m).isSome ∧ ((d s).piece m).U = U := by
  have h := fun s : Side => sector_chain (γ := γ) (r := x.raw) (labelled_single _) (sideOf s) fun i l h c e => by
    obtain ⟨-, e'⟩ := single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact goodWalls_chord (c := fun _ => x.c) hx.simple (fun s => hx.order s) _
  choose h1 h2 using h
  choose d hd using h1
  refine ⟨⟨d, hd⟩, fun d hd => Prod.ext (h2 .left _ (hd .left)) (h2 .right _ (hd .right)), fun d hd U hU => ?_⟩
  obtain ⟨s, p, hp, rfl⟩ := hx.pieces U hU
  obtain ⟨m, hm, -, e⟩ := (hd s).2.2.1 0 0 x.h (fun _ => x.c) rfl p hp
  exact ⟨s, m, hm, e⟩

end MoT.S13C0
