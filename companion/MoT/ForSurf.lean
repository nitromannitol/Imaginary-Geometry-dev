import MoT.ForBase
import MoT.SrfCut
import MoT.SrfGroup

/-!
# Forested lines, part 2: the filled forest, forested wedges, and the beaded surface

A point of a filled forest is given by its position on the line and by its projections to all the closed disks (text, proof of 27.4,
"the projection `π_C`"). So a forest, a chain of beads, and forests glued to a chain are subsets of one product
space `Pos`, and their topology is the product topology. It is the one the text asks for, "in which distinct attached disks shrink on
compact stages": the stages are compact and the coordinates separate points. Points with equal coordinates are one point, so the gluing
needs no quotient.

A *beaded surface* is a space with countably many open disks which carry fields; two are the same if a homeomorphism between them is on
each disk an equivalence of quantum surfaces (DMS §1.1.2, "beaded quantum surface"). Contour, time, order, roots, line are forgotten.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

variable {γ : ℝ} {s : Side}

/-! ## Coordinates -/

/-- Position on the bare line; projections to the beads of the background; projections to the disks of the two forests, which are named
by side and contour time. -/
abbrev Pos : Type := ℝ × (ℕ → Sph) × (Side → ℝ≥0 → Sph)

/-- The forests which are present. -/
abbrev Forests (γ : ℝ) : Type := (s : Side) → Option (Forest γ s)

def noForest (γ : ℝ) : Forests γ := fun _ => none
def only (s : Side) (F : Forest γ s) : Forests γ := Function.update (noForest γ) s (some F)
def both (F : (s : Side) → Forest γ s) : Forests γ := fun s => some (F s)

/-- The point at height `u ∈ [0, l_r]` of the circle of the jump `r`, in the chart of its disk. The *clockwise* length from the root is
`u` on the side `L` and `l_r - u` on the side `R` (text, "Disk attachment and orientation"; 26.1), so the counterclockwise length is
`l_r - u` and `u`. Off the jumps this is the root. -/
def Forest.onCircle (F : Forest γ s) (r : ℝ≥0) (u : ℝ) : Sph :=
  if r ∈ Lev.jumps F.path then bdryPt γ (F.disk r).rep (s.select (Lev.jump F.path r - u) u) else pole

/-- The projections of the contour point of time `t` to all disks. -/
def Forest.vec (F : Forest γ s) (t : ℝ≥0) : ℝ≥0 → Sph := fun r => F.onCircle r (Lev.height F.path r t)

/-- The projections of the position `y` of the bank `t` of the chain `r` (length from the opening) to the beads: the closing point of
the beads which are passed, the opening point of those which are ahead. This includes the residual points of a thin bank. -/
def bankVec (γ : ℝ) (r : RawChain HField) (t : Side) (y : ℝ) : ℕ → Sph := fun j =>
  if (r j).isSome then
    if ENNReal.ofReal y ≤ bankPos γ r t j 0 then pt 0
    else if ∃ x > 0, ENNReal.ofReal y ≤ bankPos γ r t j x then
      realPt (t.sign * sInf {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ r t j x})
    else pole
  else pt 0

/-- The place `y` of the bank `t` of the background; without beads the background is a bare line, "a line as both banks". -/
def onBank (γ : ℝ) (r : RawChain HField) (t : Side) (y : ℝ) : ℝ × (ℕ → Sph) :=
  if ∀ j, r j = none then (y, fun _ => pt 0) else (0, bankVec γ r t y)

/-- The contour point of time `t` of the forest `F`, glued with its line to the background. The forest of side `s` has the background on
the other side of its line, so it sits on the bank `s.opp`: `L` on a right bank, `R` on a left bank (text 28.1). -/
def contourPt (γ : ℝ) (r : RawChain HField) (F : Forest γ s) (t : ℝ≥0) : Pos :=
  ((onBank γ r s.opp (Lev.lineCoord F.path t)).1, (onBank γ r s.opp (Lev.lineCoord F.path t)).2,
    Function.update (fun _ _ => pole) s (F.vec t))

/-- The point `w` of the closed disk of the jump `v`. -/
def diskPt (γ : ℝ) (r : RawChain HField) (F : Forest γ s) (v : ℝ≥0) (w : Sph) : Pos :=
  ((onBank γ r s.opp (Lev.lineCoord F.path v)).1, (onBank γ r s.opp (Lev.lineCoord F.path v)).2,
    Function.update (fun _ _ => pole) s (Function.update (F.vec v) v w))

/-- The position `y` of the line. -/
def linePos (γ : ℝ) (r : RawChain HField) (F : Forest γ s) (y : ℝ) : Pos := contourPt γ r F (Lev.lineTime F.path y)

/-- The point `w` of the closed bead `i`. -/
def beadPt (r : RawChain HField) (i : ℕ) (w : Sph) : Pos :=
  (0, fun j => if j = i then w else if (r j).isSome ∧ lab r j < lab r i then pole else pt 0, fun _ _ => pole)

/-- The point of the closed chain behind the beads of `S`. -/
def cutPt (r : RawChain HField) (S : Set ℕ) : Pos :=
  (0, fun j => if (r j).isSome ∧ j ∈ S then pole else pt 0, fun _ _ => pole)

/-- `S` is an initial segment of the chain and not the whole chain. For a thin wedge this gives the closing points and the residual
points; the end `∞` of the chain is not a point. -/
def IsPrefix (r : RawChain HField) (S : Set ℕ) : Prop :=
  (∀ i j, (r i).isSome → (r j).isSome → i ∈ S → lab r j < lab r i → j ∈ S) ∧ ∃ i, (r i).isSome ∧ i ∉ S

/-- The initial point: opening of the background, beginning of the line. -/
def origin : Pos := (0, fun _ => pt 0, fun _ _ => pole)

/-- **The glued space**: the closed chain `r`, with the forests glued with their lines to its banks by length. -/
def pts (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Set Pos :=
  insert origin
    ({x | ∃ i, ∃ z : ℂ, (r i).isSome ∧ 0 ≤ z.im ∧ x = beadPt r i (pt z)} ∪ {x | ∃ S, IsPrefix r S ∧ x = cutPt r S} ∪
      {x | ∃ s G t, F s = some G ∧ x = contourPt γ r G t} ∪
      {x | ∃ s G v, ∃ z : ℂ, F s = some G ∧ v ∈ Lev.jumps G.path ∧ 0 < z.im ∧ x = diskPt γ r G v (pt z)})

/-! ## Beaded surfaces -/

/-- A space with a family of open disks, each with a map from the open half-plane and a field in this chart, and an initial point. -/
structure Beaded where
  X : Type
  [top : TopologicalSpace X]
  ι : Type
  chart : ι → ℂ → X
  field : ι → HField
  mark : X

attribute [instance] Beaded.top

/-- **Equality of beaded quantum surfaces**: a homeomorphism which keeps the initial point and is on each open disk a conformal map onto
an open disk of the other surface with `field = field ∘ ψ + Q log |ψ'|`. The second end `∞` is the end of the space, so a proper
homeomorphism keeps it. -/
def SameBeaded (γ : ℝ) (A B : Beaded) : Prop :=
  ∃ (Φ : A.X ≃ₜ B.X) (e : A.ι ≃ B.ι), Φ A.mark = B.mark ∧
    ∀ i, ∃ ψ : ℂ → ℂ, ConfOnto ψ hWin hWin ∧ A.field i = chg γ hWin ψ (B.field (e i)) ∧
      ∀ z ∈ points hWin, Φ (A.chart i z) = B.chart (e i) (ψ z)

theorem confOnto_id : ConfOnto id hWin hWin := ⟨differentiableOn_id, bijOn_id _⟩

theorem ConfOnto.comp {f g : ℂ → ℂ} {U V W : Window} (hf : ConfOnto f V U) (hg : ConfOnto g W V) : ConfOnto (f ∘ g) W U :=
  ⟨hf.1.comp hg.1 hg.2.mapsTo, hf.2.comp hg.2⟩

/-- The inverse of a conformal map onto is one. -/
theorem exists_inv {f : ℂ → ℂ} {U V : Window} (hf : ConfOnto f V U) :
    ∃ g, ConfOnto g U V ∧ (∀ z ∈ points U, f (g z) = z) ∧ ∀ z ∈ points V, g (f z) = z := by
  have hi := hf.2.invOn_invFunOn
  have hb : BijOn (Function.invFunOn f (points V)) (points U) (points V) := (bijOn_comm hi).2 hf.2
  refine ⟨Function.invFunOn f (points V), ⟨fun z hz => ?_, hb⟩, fun z hz => hi.2 hz, fun z hz => hi.1 hz⟩
  have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn V.isOpen hf.1 hf.2.injOn (hb.mapsTo hz)
  rw [hi.2 hz] at h1
  exact h1.differentiableAt.differentiableWithinAt

theorem SameBeaded.refl (γ : ℝ) (A : Beaded) : SameBeaded γ A A :=
  ⟨Homeomorph.refl _, Equiv.refl _, rfl, fun _ => ⟨id, confOnto_id, (chg_id γ _).symm, fun _ _ => rfl⟩⟩

theorem SameBeaded.trans {A B C : Beaded} (h : SameBeaded γ A B) (h' : SameBeaded γ B C) : SameBeaded γ A C := by
  obtain ⟨Φ, e, hm, h⟩ := h
  obtain ⟨Φ', e', hm', h'⟩ := h'
  refine ⟨Φ.trans Φ', e.trans e', by simp [hm, hm'], fun i => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h i
  obtain ⟨ψ', g1, g2, g3⟩ := h' (e i)
  refine ⟨ψ' ∘ ψ, ConfOnto.comp g1 h1, ?_, fun z hz => ?_⟩
  · rw [h2, g2, chg_comp γ g1.conf h1.conf]; rfl
  · show Φ' (Φ (A.chart i z)) = C.chart (e' (e i)) (ψ' (ψ z))
    rw [h3 z hz, g3 _ (h1.2.mapsTo hz)]

theorem SameBeaded.symm {A B : Beaded} (h : SameBeaded γ A B) : SameBeaded γ B A := by
  obtain ⟨Φ, e, hm, h⟩ := h
  refine ⟨Φ.symm, e.symm, by rw [← hm, Φ.symm_apply_apply], fun i => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h (e.symm i)
  rw [e.apply_symm_apply] at h2 h3
  obtain ⟨g, g1, g2, g3⟩ := exists_inv h1
  refine ⟨g, g1, ?_, fun z hz => ?_⟩
  · rw [h2, chg_comp γ h1.conf g1.conf]
    conv_lhs => rw [← chg_id γ (B.field i)]
    have he : EqOn (ψ ∘ g) id (points hWin) := g2
    refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => (he hz).symm) fun z hz => ?_
    simp only [corr, he.deriv hWin.isOpen hz]
  · rw [Homeomorph.symm_apply_eq, h3 _ (g1.2.mapsTo hz), g2 z hz]

/-- The chain `r` with the forests `F` as a beaded surface. -/
def glued (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Beaded where
  X := pts γ r F
  ι := {i // (r i).isSome} ⊕ {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => Lev.jumps G.path}
  chart i z :=
    let x : Pos := match i with
      | .inl i => beadPt r i (pt z)
      | .inr q => (F q.1.1).elim origin fun G => diskPt γ r G q.1.2 (pt z)
    if h : x ∈ pts γ r F then ⟨x, h⟩ else ⟨origin, mem_insert _ _⟩
  field
    | .inl i => fieldAt r i
    | .inr q => (F q.1.1).elim 0 fun G => (G.disk q.1.2).rep
  mark := ⟨origin, mem_insert _ _⟩

/-! ## The surface of a record -/

/-- **Records**: a background chain of beads (none: weight zero) and the forests glued to it: a forested line, a forested wedge
(DMS Definition 1.14), a doubly forested wedge. -/
abbrev Rec (γ : ℝ) : Type := Chain (Bead γ) × Forests γ

/-- Two records with the same beaded surface. -/
def SameRec (γ : ℝ) (R R' : Rec γ) : Prop :=
  ∃ r r' : RawChain HField, plainBeads γ r = R.1 ∧ plainBeads γ r' = R'.1 ∧ SameBeaded γ (glued γ r R.2) (glued γ r' R'.2)

/-- **Proper forests**, the forests of the text: a good path (right continuous with left limits, and the properties of 27.F3), jumps in every
interval of times, and for each jump a disk whose boundary length has the size of the jump as total mass, no atoms and full support. -/
structure Proper (F : Forest γ s) : Prop where
  path : Lev.IsGoodPath F.path
  dense : ∀ u w : ℝ≥0, u < w → ∃ v ∈ Lev.jumps F.path, u ≤ v ∧ v < w
  mass : ∀ v ∈ Lev.jumps F.path, rootLen γ (F.disk v).rep univ = ENNReal.ofReal (Lev.jump F.path v)
  diffuse : ∀ v ∈ Lev.jumps F.path, diffuseSupport univ (rootLen γ (F.disk v).rep)

/-- **Proper chains** of beads: the boundary length of every bead follows the dilations of its chart, has no atoms and full support; the labels
are distinct; on both banks the length up to every point is finite, and the total length is infinite. -/
structure ProperChain (γ : ℝ) (r : RawChain HField) : Prop where
  chart : ∀ i, (r i).isSome → ∀ a : ℝ, 0 < a → ∀ B : Set ℝ, B ⊆ {0}ᶜ → MeasurableSet B →
    qLen γ (chg γ hWin (mulChart (a : ℂ)) (fieldAt r i)) B = qLen γ (fieldAt r i) ((fun x => a * x) '' B)
  diffuse : ∀ i, (r i).isSome → diffuseSupport {0}ᶜ (qLen γ (fieldAt r i))
  labels : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j
  finite : ∀ e i, (r i).isSome → ∀ x, bankPos γ r e i x < ⊤
  infinite : ∀ e (y : ℝ), ∃ i, (r i).isSome ∧ ∃ x, ENNReal.ofReal y < bankPos γ r e i x

/-- **Well-formed records**: proper forests on no background (the bare line) or on a proper chain. Almost every record of a forested line, of a
forested wedge and of a doubly forested wedge is one (24 December: part of `S27WF.n27_O1b`, `S27WF.n27_O2b`). -/
structure WellFormed (R : Rec γ) : Prop where
  forest : ∀ e G, R.2 e = some G → Proper G
  chain : R.1 = default ∨ ∃ r, plainBeads γ r = R.1 ∧ ProperChain γ r

/-- Two well-formed records with the same beaded surface.

The restriction to well-formed records is needed. A record may have ANY function as its path, and a measurable set of records sees a path which is not
right continuous at countably many times only. If such records are identified too, one can pass, by steps which either keep the surface or are
invisible to a given measurable function, from one typical forest to another one with a different surface; so nothing about a typical forest would be
a measurable function of its surface, and Lemma 27.4 would be false (proved in Lean: `S27OD.no_line`, `S27OD.no_wedge`). -/
def SameSurf (γ : ℝ) (R R' : Rec γ) : Prop := WellFormed R ∧ WellFormed R' ∧ SameRec γ R R'

/-- **Forested surfaces**, contour and time forgotten. The σ-algebra consists of the invariant events of records. -/
def FSurf (γ : ℝ) : Type := Quot (SameSurf γ)

instance (γ : ℝ) : MeasurableSpace (FSurf γ) := MeasurableSpace.map (Quot.mk (SameSurf γ)) inferInstance

def FSurf.mk (R : Rec γ) : FSurf γ := Quot.mk _ R

theorem FSurf.measurable_mk : Measurable (FSurf.mk : Rec γ → FSurf γ) := measurable_iff_le_map.2 le_rfl

/-- Weight zero: "Write `W_0` for the deterministic bare bank". -/
def wedge₀ (γ W : ℝ) : Measure (Chain (Bead γ)) := if W = 0 then Measure.dirac default else wedge γ W

instance (γ W : ℝ) : IsProbabilityMeasure (wedge₀ γ W) := by unfold wedge₀; split_ifs <;> infer_instance

/-- The forested line as a surface. -/
def lineSurf (F : Forest γ s) : FSurf γ := FSurf.mk (default, only s F)

/-- The chain `c` with the forest `F` on its bank `s.opp`, as a surface. -/
def forested (q : Chain (Bead γ) × Forest γ s) : FSurf γ := FSurf.mk (q.1, only s q.2)

/-- The chain `c` with forests on both banks: `R` on the left bank, `L` on the right bank. For the empty chain these are two forests
glued along their lines. -/
def doubly (q : Chain (Bead γ) × Forest γ .left × Forest γ .right) : FSurf γ :=
  FSurf.mk (q.1, both fun | .left => q.2.1 | .right => q.2.2)

/-- **DMS Definition 1.14**: the forested wedge of weight `W ≥ 0`, forest of side `s`; wedge and forest are independent. -/
def forestedWedge (γ W : ℝ) (s : Side) : Measure (FSurf γ) := ((wedge₀ γ W).prod (forestLaw γ s)).map forested

/-- **DMS Definition 1.14**: the doubly forested wedge of weight `W ≥ 0`. -/
def doublyForestedWedge (γ W : ℝ) : Measure (FSurf γ) :=
  ((wedge₀ γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))).map doubly

instance (W : ℝ) : IsProbabilityMeasure (forestedWedge γ W s) := by unfold forestedWedge; infer_instance
end MoT.For
