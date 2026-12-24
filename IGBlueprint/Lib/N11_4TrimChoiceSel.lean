import IGBlueprint.Lib.N11_4TrimAltParts

/-! # Node 11.4: the completions of the alternative chord, cut into steps

`TrimAltChoiceStep` with the premise that the closed gates miss the hull and the past (`GatesClosed`; the words
`StepClosed` below), from five statements.  The completion `R z` is the first curve of a fixed sequence which is
`Good` at the record `z`.  All clauses of `Good` are conditions on the record and the gate pictures, and for two
chords with the same key they are the same conditions (`KeyStep`), so `R` is a function of the key.

* `MeasStep`: the records at which a given curve is good form a Borel set;
* `ExistsStep`: at every chord some curve of one fixed sequence is good;
* `KeyStep`: chords with the same key have the same good curves;
* `FieldsStep`: a good curve misses the gates and the first part, and lies in the window of the first end;
* `GeomStep`: on a Borel set of records, a good curve gives the fit and the chart. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-- The closed gates miss the hull at the first end and the past. -/
def Closed (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop :=
  ∀ i, Disjoint (closure (phys (x.key J₀ J₁ κ) i '' withRails))
    (hull J₀ κ x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
      ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace)

/-- `completionSet`, as a function of the curve and the record. -/
def compl (J₀ : Junction) (κ : Shape) (R : Curve) (z : MidRec) : Set Sph :=
  dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) ''
    (R.trace ∪ vSeg (J₀.box κ).F.box (vHeight (J₀.box κ).F.box R.finish)
      (vHeight (J₀.box κ).F.box z.2.2.start))

/-- What is asked of the curve `R` at the record `z`. -/
structure Good (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (R : Curve) (z : MidRec) : Prop where
  near : R.trace ⊆ J₀.e.near (-(5 * J₀.L))
  first : R.start ∉ half
  joinR : R.finish ∈ (J₀.box κ).F.box.v
  free : ∀ i, Disjoint (W z i '' withRails)
    (dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) '' R.trace)
  offFlanks : Disjoint (compl J₀ κ R z ∩ half) (⋃ t, (z.2.1 t).trace)
  once : (compl J₀ κ R z ∩ closings J₀ J₁ κ x₀ z ∩ half).Subsingleton
  onRay : compl J₀ κ R z ∩ closings J₀ J₁ κ x₀ z ∩ half ⊆ closingRays J₀ κ x₀ z
  cross : (R.trace ∪ vSeg (J₀.box κ).F.box (vHeight (J₀.box κ).F.box R.finish)
      (vHeight (J₀.box κ).F.box z.2.2.start)) ∩ z.2.2.trace ⊆ {z.2.2.start}
  /-- what reaches the boundary of the half plane does so behind the hull -/
  edge : compl J₀ κ R z ∩ halfᶜ ⊆ closure (J₀.e.near (z.1.1 + 8 * J₀.L))

/-- The data of `TrimAltChoiceStep`, with a Borel set of records on which the pictures are continuous. -/
structure Setting (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (S : Set MidRec) (x₀ : MidChord) : Prop where
  ends : MidChord.Ends J₀ J₁
  allows₀ : J₀.allows κ
  allows₁ : J₁.allows κ
  room₀ : J₀.LabelRoom κ
  room₁ : J₁.LabelRoom κ
  meas : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2
  measS : MeasurableSet S
  memS : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ S
  cont : ∀ z ∈ S, ∀ i, ContinuousOn (W z i) withRails
  gates : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x
  closed : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Closed J₀ J₁ κ phys x
  base : x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀
  simple : HalfFlanks x₀

/-- A statement about every setting. -/
def Every (κ : Shape) (P : (J₀ J₁ : Junction) → (r₀ r₁ : Side → ℝ) → (ρ : Side → Sph → ℝ) → (N₀ : ℕ) → (B₀ : ℝ) →
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) → (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph) →
    (S : Set MidRec) → (x₀ : MidChord) → Prop) : Prop :=
  ∀ J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀, Setting J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W S x₀ →
    (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → (∀ s, Measurable (ρ s)) →
    P J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀

def MeasStep (κ : Shape) : Prop := Every κ fun J₀ J₁ _ _ _ _ _ _ W S x₀ =>
  ∀ R : Curve, MeasurableSet (S ∩ {z | Good J₀ J₁ κ x₀ W R z})

def ExistsStep (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ W _ x₀ =>
  ∃ Rn : ℕ → Curve, ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    ∃ n, Good J₀ J₁ κ x₀ W (Rn n) (trim J₀ J₁ κ x)

def KeyStep (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ W _ x₀ =>
  ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → HalfFlanks y →
    x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ R : Curve,
    Good J₀ J₁ κ x₀ W R (trim J₀ J₁ κ x) → Good J₀ J₁ κ x₀ W R (trim J₀ J₁ κ y)

/-- What a good curve gives beyond the clauses of `Good`. -/
structure Fields (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (R : Curve)
    (x : MidChord) : Prop where
  free : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (compl J₀ κ R (trim J₀ J₁ κ x))
  off : Disjoint (closure (firstPart J₀ J₁ κ phys x)) (compl J₀ κ R (trim J₀ J₁ κ x))
  inWin : compl J₀ κ R (trim J₀ J₁ κ x) ∩ half ⊆ nearWin J₀ κ (trim J₀ J₁ κ x)

def FieldsStep (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W _ x₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → ∀ R : Curve,
    Good J₀ J₁ κ x₀ W R (trim J₀ J₁ κ x) → Fields J₀ J₁ κ phys R x

def GeomStep (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ W _ x₀ =>
  ∃ G : Set MidRec, MeasurableSet G ∧
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ G) ∧
    ∀ z ∈ G, ∀ R : Curve, Good J₀ J₁ κ x₀ W R z → TrimFit J₀ J₁ κ x₀ R z ∧ TrimGeom J₀ J₁ κ x₀ R z

/-- `TrimAltChoiceStep` with the premise `Closed`. -/
def StepClosed (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∀ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) →
    (∃ S : Set MidRec, MeasurableSet S ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ S) ∧
      ∀ z ∈ S, ∀ i, ContinuousOn (W z i) withRails) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Closed J₀ J₁ κ phys x) →
    ∀ x₀ : MidChord, x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x₀ →
      ∃ R : MidRec → Curve, Measurable R ∧ (range R).Countable ∧
        (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
          HalfFlanks x → HalfFlanks y → x.key J₀ J₁ κ = y.key J₀ J₁ κ →
          R (trim J₀ J₁ κ x) = R (trim J₀ J₁ κ y)) ∧
        (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimCompleted J₀ J₁ κ phys x₀ R x) ∧
        ∃ G : Set MidRec, MeasurableSet G ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ G) ∧
          ∀ z ∈ G, TrimGeom J₀ J₁ κ x₀ (R z) z

/-- **The steps give the statement.** -/
theorem stepClosed_of_parts {κ : Shape} (hm : MeasStep κ) (he : ExistsStep κ) (hk : KeyStep κ)
    (hf : FieldsStep κ) (hg : GeomStep κ) : StepClosed κ := by
  classical
  intro J₀ J₁ hE h₀ h₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ L₁ phys W hW hS hgates hcl x₀ hx₀ hs₀
  obtain ⟨S, hSm, hSx, hSc⟩ := hS
  have set : Setting J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W S x₀ :=
    ⟨hE, h₀, h₁, L₀, L₁, hW, hSm, hSx, hSc, hgates, hcl, hx₀, hs₀⟩
  obtain ⟨Rn, hex⟩ := he _ _ _ _ _ _ _ _ _ _ _ set hr₀ hr₁ hρ
  obtain ⟨G₀, hGm, hGx, hGg⟩ := hg _ _ _ _ _ _ _ _ _ _ _ set hr₀ hr₁ hρ
  set M : ℕ → Set MidRec := fun n => S ∩ {z | Good J₀ J₁ κ x₀ W (Rn n) z} with hMdef
  have hMm : ∀ n, MeasurableSet (M n) := fun n => hm _ _ _ _ _ _ _ _ _ _ _ set hr₀ hr₁ hρ (Rn n)
  -- the first good curve, or the first curve if there is none
  let p : MidRec → ℕ → Prop := fun z n => z ∈ M n ∨ (n = 0 ∧ ∀ m, z ∉ M m)
  have hp : ∀ z, ∃ n, p z n := by
    intro z
    by_cases h : ∃ n, z ∈ M n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, not_exists.1 h⟩⟩
  have hpm : ∀ n, MeasurableSet {z | p z n} := by
    intro n
    refine (hMm n).union ?_
    have e : {z : MidRec | n = 0 ∧ ∀ m, z ∉ M m} = {_z | n = 0} ∩ ⋂ m, (M m)ᶜ := by
      ext z
      simp
    show MeasurableSet {z : MidRec | n = 0 ∧ ∀ m, z ∉ M m}
    rw [e]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (hMm m).compl)
  set f : MidRec → ℕ := fun z => Nat.find (hp z) with hfdef
  have hfm : Measurable f := measurable_find hp hpm
  set R : MidRec → Curve := fun z => Rn (f z) with hRdef
  -- at a chord the chosen curve is good
  have hgood : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      Good J₀ J₁ κ x₀ W (R (trim J₀ J₁ κ x)) (trim J₀ J₁ κ x) := by
    intro x hx hs
    obtain ⟨n, hn⟩ := hex x hx hs
    have hM : trim J₀ J₁ κ x ∈ M n := ⟨hSx x hx hs, hn⟩
    rcases Nat.find_spec (hp (trim J₀ J₁ κ x)) with h | ⟨-, h⟩
    · exact h.2
    · exact absurd hM (h n)
  refine ⟨R, (measurable_from_nat (f := Rn)).comp hfm,
    (countable_range Rn).mono (range_comp_subset_range f Rn), ?_, ?_, G₀ ∩ ⋃ n, M n,
    hGm.inter (MeasurableSet.iUnion hMm), ?_, ?_⟩
  · intro x y hx hy hsx hsy hxy
    have e : p (trim J₀ J₁ κ x) = p (trim J₀ J₁ κ y) := by
      have h : ∀ n, trim J₀ J₁ κ x ∈ M n ↔ trim J₀ J₁ κ y ∈ M n := fun n =>
        ⟨fun h => ⟨hSx y hy hsy,
            hk _ _ _ _ _ _ _ _ _ _ _ set hr₀ hr₁ hρ x y hx hy hsx hsy hxy _ h.2⟩,
          fun h => ⟨hSx x hx hsx,
            hk _ _ _ _ _ _ _ _ _ _ _ set hr₀ hr₁ hρ y x hy hx hsy hsx hxy.symm _ h.2⟩⟩
      funext n
      exact propext (or_congr (h n) (and_congr_right fun _ => forall_congr' fun m => not_congr (h m)))
    have : f (trim J₀ J₁ κ x) = f (trim J₀ J₁ κ y) := by
      simp only [hfdef]
      exact Nat.find_congr' fun {n} => by rw [e]
    simp only [hRdef, this]
  · intro x hx hs
    have g := hgood x hx hs
    have F := hf _ _ _ _ _ _ _ _ _ _ _ set hr₀ hr₁ hρ x hx hs _ g
    obtain ⟨fit, geom⟩ := hGg _ (hGx x hx hs) _ g
    exact ⟨fit, geom, F.free, F.off, g.near, F.inWin, g.offFlanks, g.once, g.onRay, g.cross⟩
  · intro x hx hs
    obtain ⟨n, hn⟩ := hex x hx hs
    exact ⟨hGx x hx hs, mem_iUnion.2 ⟨n, hSx x hx hs, hn⟩⟩
  · rintro z ⟨hz, hzM⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hzM
    have hg' : Good J₀ J₁ κ x₀ W (R z) z := by
      rcases Nat.find_spec (hp z) with h | ⟨-, h⟩
      · exact h.2
      · exact absurd hn (h n)
    exact (hGg z hz _ hg').2

end Choice

end IGBlueprint.Lib.N11_4
