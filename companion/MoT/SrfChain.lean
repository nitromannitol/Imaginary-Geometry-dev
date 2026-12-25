import MoT.SrfBase

/-!
# Doubly marked disks and spheres, ordered chains, and their σ-algebras

Text §3: "We specify the charts so that measurability on a general quotient of all surfaces is
unnecessary." A doubly marked disk is written in `(ℍ; 0, ∞)`, where the only remaining charts are the
dilations; a doubly marked sphere in `(ℂ; 0, ∞)`, where they are `z ↦ a z`. A surface is a class
modulo these charts, and its events are the invariant Borel sets of fields and curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- The chart `z ↦ a z`. -/
def mulChart (a : ℂ) : ℂ → ℂ := fun z => a * z

/-- A field with `n` curves on the same domain. -/
abbrev Dec (U : Window) (n : ℕ) : Type := Fld U × (Fin n → Curve)

/-- Multiplication by `a` as a change of coordinates of a decorated field: `h ↦ h(a ·) + Q log |a|`,
and the curves are carried by the inverse map (text §3: "carries all other decorations by `f⁻¹`"). -/
def mulDec (γ : ℝ) {U : Window} {n : ℕ} (a : ℂ) (p : Dec U n) : Dec U n :=
  (chg γ U (mulChart a) p.1, fun i => (p.2 i).map (atInfinity (mulChart a⁻¹)))

/-- Two embeddings in `(ℍ; 0, ∞)` of the same decorated doubly marked disk. -/
def SameDisk (γ : ℝ) {n : ℕ} (p q : Dec hWin n) : Prop := ∃ a : ℝ, 0 < a ∧ q = mulDec γ (a : ℂ) p

/-- Two embeddings in `(ℂ; 0, ∞)` of the same decorated doubly marked sphere. -/
def SameSphere (γ : ℝ) {n : ℕ} (p q : Dec ⊤ n) : Prop := ∃ a : ℂ, a ≠ 0 ∧ q = mulDec γ a p

/-- Doubly marked disk with `n` curves, as a surface. DMS Def. 1.1 and l. 414 (a bead). The
σ-algebra is the quotient one: an event is a chart invariant Borel set of decorated fields. -/
def DBead (γ : ℝ) (n : ℕ) : Type := Quot (SameDisk γ (n := n))

/-- Doubly marked sphere with `n` curves, as a surface. -/
def DSphere (γ : ℝ) (n : ℕ) : Type := Quot (SameSphere γ (n := n))

instance (γ : ℝ) (n : ℕ) : MeasurableSpace (DBead γ n) :=
  MeasurableSpace.map (Quot.mk (SameDisk γ)) inferInstance

instance (γ : ℝ) (n : ℕ) : MeasurableSpace (DSphere γ n) :=
  MeasurableSpace.map (Quot.mk (SameSphere γ)) inferInstance

def DBead.mk (γ : ℝ) {n : ℕ} (p : Dec hWin n) : DBead γ n := Quot.mk _ p
def DSphere.mk (γ : ℝ) {n : ℕ} (p : Dec ⊤ n) : DSphere γ n := Quot.mk _ p

theorem DBead.measurable_mk (γ : ℝ) (n : ℕ) : Measurable (DBead.mk γ (n := n)) :=
  measurable_iff_le_map.2 le_rfl

theorem DSphere.measurable_mk (γ : ℝ) (n : ℕ) : Measurable (DSphere.mk γ (n := n)) :=
  measurable_iff_le_map.2 le_rfl

/-- Undecorated doubly marked disk. -/
abbrev Bead (γ : ℝ) : Type := DBead γ 0

def Bead.of (γ : ℝ) (h : HField) : Bead γ := DBead.mk γ (h, Fin.elim0)

theorem Bead.measurable_of (γ : ℝ) : Measurable (Bead.of γ) :=
  (DBead.measurable_mk γ 0).comp (measurable_id.prodMk measurable_const)

instance (γ : ℝ) (n : ℕ) : Inhabited (DBead γ n) := ⟨DBead.mk γ (0, fun _ => default)⟩

/-! ## Ordered chains -/

/-- A countable collection of objects, each with a real label. Only the order of the labels has a
meaning (`SameChain`); for the thin wedge the label is the local time of the Bessel process. -/
abbrev RawChain (X : Type) : Type := ℕ → Option (ℝ × X)

/-- The same ordered collection: a bijection of the occupied entries which keeps the objects and the
order of the labels. DMS l. 414: "a countable collection of doubly marked disk-homeomorphic quantum
surfaces … together with a total ordering on the set of such surfaces". -/
def SameChain {X : Type} (r s : RawChain X) : Prop :=
  ∃ e : {n // (r n).isSome} ≃ {n // (s n).isSome},
    (∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2) ∧
    ∀ n m : {n // (r n).isSome}, ((r n).get n.2).1 < ((r m).get m.2).1 ↔
      ((s (e n)).get (e n).2).1 < ((s (e m)).get (e m).2).1

theorem SameChain.refl {X : Type} (r : RawChain X) : SameChain r r :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem SameChain.symm {X : Type} {r s : RawChain X} (h : SameChain r s) : SameChain s r := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨e.symm, fun n => ?_, fun n m => ?_⟩
  · have := h1 (e.symm n)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := h2 (e.symm n) (e.symm m)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

theorem SameChain.trans {X : Type} {r s t : RawChain X} (h : SameChain r s) (h' : SameChain s t) :
    SameChain r t := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨f, g1, g2⟩ := h'
  exact ⟨e.trans f, fun n => (h1 n).trans (g1 (e n)), fun n m => (h2 n m).trans (g2 (e n) (e m))⟩

instance chainSetoid (X : Type) : Setoid (RawChain X) :=
  ⟨SameChain, SameChain.refl, SameChain.symm, SameChain.trans⟩

/-- Ordered countable collections of elements of `X`. -/
def Chain (X : Type) : Type := Quotient (chainSetoid X)

instance (X : Type) [MeasurableSpace X] : MeasurableSpace (Chain X) :=
  inferInstanceAs (MeasurableSpace (Quotient (chainSetoid X)))

def Chain.mk {X : Type} (r : RawChain X) : Chain X := Quotient.mk _ r

theorem Chain.measurable_mk {X : Type} [MeasurableSpace X] :
    Measurable (Chain.mk : RawChain X → Chain X) :=
  measurable_quotient_mk'

instance (X : Type) : Inhabited (Chain X) := ⟨Chain.mk fun _ => none⟩

/-- The chain with one object: the thick case. -/
def RawChain.single {X : Type} (x : X) : RawChain X := fun n => if n = 0 then some (0, x) else none

/-- Change of the objects, the labels stay. -/
def RawChain.map {X Y : Type} (f : X → Y) (r : RawChain X) : RawChain Y :=
  fun n => (r n).map fun p => (p.1, f p.2)

theorem measurable_option_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) : Measurable (Option.map f) := by
  refine measurable_generateFrom ?_
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · have : Option.map f ⁻¹' {none} = {none} := by ext x; cases x <;> simp
    rw [this]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · have : Option.map f ⁻¹' (some '' A) = some '' (f ⁻¹' A) := by ext x; cases x <;> simp
    rw [this]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hA, rfl⟩)

theorem measurable_some {X : Type} [MeasurableSpace X] : Measurable (some : X → Option X) := by
  refine measurable_generateFrom ?_
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · convert MeasurableSet.empty; ext x; simp
  · convert hA; ext x; simp

theorem RawChain.measurable_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) : Measurable (RawChain.map f) :=
  measurable_pi_iff.2 fun n => (measurable_option_map
    (measurable_fst.prodMk (hf.comp measurable_snd))).comp (measurable_pi_apply n)

theorem RawChain.measurable_single {X : Type} [MeasurableSpace X] :
    Measurable (RawChain.single : X → RawChain X) := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n = 0
  · simp only [RawChain.single, h, ite_true]
    exact measurable_some.comp (measurable_const.prodMk measurable_id)
  · simp [RawChain.single, h]

/-- The chain of surfaces of a labelled collection of decorated fields. -/
def beads (γ : ℝ) {n : ℕ} (r : RawChain (Dec hWin n)) : Chain (DBead γ n) :=
  Chain.mk (r.map (DBead.mk γ))

theorem measurable_beads (γ : ℝ) (n : ℕ) : Measurable (beads γ (n := n)) :=
  Chain.measurable_mk.comp (RawChain.measurable_map (DBead.measurable_mk γ n))

/-- The chain of surfaces of a labelled collection of fields. -/
def plainBeads (γ : ℝ) (r : RawChain HField) : Chain (Bead γ) := Chain.mk (r.map (Bead.of γ))

theorem measurable_plainBeads (γ : ℝ) : Measurable (plainBeads γ) :=
  Chain.measurable_mk.comp (RawChain.measurable_map (Bead.measurable_of γ))

/-- Forget the curves. -/
def forget {U : Window} {n : ℕ} (r : RawChain (Dec U n)) : RawChain (Fld U) := r.map Prod.fst

end MoT
