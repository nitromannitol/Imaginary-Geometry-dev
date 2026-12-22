import IGBlueprint.Lib.N34_4PhysDefs
import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_4_Actual

/-! The fixed disk readers of the physical atlas of node 34.4 and the coverage sets. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-! ## The fixed disk readers -/

/-- A disk with its excised cap, a pole direction, a scale and an upward translation. -/
structure Code44 where
  D : {D : SepDisk // D.valid}
  u : PythDir
  q : {q : ℚ // 0 < q}
  n : ℕ

instance : Countable Code44 := by
  have hinj : Function.Injective (fun c : Code44 => (c.D, c.u, c.q, c.n)) := by
    rintro ⟨D, u, q, n⟩ ⟨D', u', q', n'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact hinj.countable

instance : Nonempty Code44 :=
  ⟨⟨⟨⟨0, 2, 1, 1/8⟩, by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩,
    ⟨(1, 0), Or.inl one_ne_zero⟩, ⟨1, one_pos⟩, 0⟩⟩

def code44 : ℕ → Code44 := (exists_surjective_nat Code44).choose

theorem surjective_code44 : Function.Surjective code44 :=
  (exists_surjective_nat Code44).choose_spec

/-- The translated obstacle, clipped to the excised disk and sent to the half-plane. -/
def pre44 (c : Code44) (K : Set ℂ) : Set ℂ :=
  rotMobiusDiskToH c.D.1 (pythUnit c.u) ''
    (((fun z => z + (c.n : ℂ) * Complex.I) '' K) ∩ rotCompactBase c.D.1 (pythUnit c.u))

def safe44 (c : Code44) (K : Set ℂ) : Set ℂ :=
  if IsPreconnected (pre44 c K ∪ Restart.lowerHalf) then pre44 c K else ∅

def map44 (c : Code44) (K : Set ℂ) (ζ : ℂ) : ℂ :=
  if ζ ∈ H \ InteractingSLE.fillH (safe44 c K)
  then ConformalImage.mapOut (InteractingSLE.fillH (safe44 c K)) ζ else 0

def tip44 (c : Code44) (K : Set ℂ) (z : ℂ) : ℝ :=
  limUnder atTop fun m : ℕ =>
    let zr := rotMobiusDiskToH c.D.1 (pythUnit c.u) (z + (c.n : ℂ) * Complex.I)
    if hx : ∃ idx : ℕ, ‖denseHPt idx - zr‖ < 1 / ((m : ℝ) + 1) ∧ map44 c K (denseHPt idx) ≠ 0
    then (map44 c K (denseHPt (Nat.find hx))).re else 0

def inv44 (c : Code44) (K : Set ℂ) (tip w : ℂ) : ℂ :=
  limUnder atTop fun m : ℕ =>
    if hx : ∃ idx : ℕ, map44 c K (denseHPt idx) ≠ 0 ∧
        ‖map44 c K (denseHPt idx) - (((c.q.1 : ℚ) : ℂ) * w + (tip44 c K tip : ℂ))‖
          < 1 / ((m : ℝ) + 1)
    then denseHPt (Nat.find hx) else Complex.I

/-- The reader with index `i`: the launch map of the clipped obstacle at the given tip. -/
def policy44 : Policy44 := fun i K tip w =>
  let c := code44 i
  rotMobiusHToDisk c.D.1 (pythUnit c.u) (inv44 c K tip w) - (c.n : ℂ) * Complex.I

/-! ## Coverage -/

def covers44 (k : ℝ) (F : Policy44) (g : GatePair) (C : GateChart) : Set HField :=
  {h | ∀ O : Window, C.good O → ∀ e : Side, g.ordered k e →
    let a := g.first k h
    let b := g.second k h
    ∀ s t : ℝ, (s,t) ∈ a.gateContacts b → a.pos s ∈ points C.cap →
      ∀ u > s, ∀ v > t, a.gateArc u → b.gateArc v →
      ∀ r > 0, ∃ R, slot44 F C e a b s t u v r R}

def Atlas44 (k : ℝ) (F : Policy44) :=
  Borel44 F ∧ ChartTypical k (covers44 k F)

/-- The second line comes to the time `t` from outside the first line up to `u`. -/
def Isolated44 (a b : Passage) (u t : ℝ) : Prop :=
  ∀ᶠ x in 𝓝[<] t, b.pos x ∉ a.pos '' Icc 0 u

/-- `covers44` restricted to the contacts of one kind. -/
def coversOn44 (k : ℝ) (F : Policy44) (Kind : Passage → Passage → ℝ → ℝ → Prop)
    (g : GatePair) (C : GateChart) : Set HField :=
  {h | ∀ O : Window, C.good O → ∀ e : Side, g.ordered k e →
    let a := g.first k h
    let b := g.second k h
    ∀ s t : ℝ, (s,t) ∈ a.gateContacts b → a.pos s ∈ points C.cap →
      ∀ u > s, ∀ v > t, a.gateArc u → b.gateArc v → Kind a b u t →
      ∀ r > 0, ∃ R, slot44 F C e a b s t u v r R}

end IGBlueprint.Lib.N34_4
