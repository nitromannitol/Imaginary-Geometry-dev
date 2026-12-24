import IGBlueprint.Lib.N69_4FinAsm
import IGBlueprint.Lib.N69_2FinAsm
import IGBlueprint.Lib.N47_3FinRet

/-!
# Node 69.3: the statement and the steps

It is read on the explicit journey of 69.2 (`N69_2Fin.jny`): the `J` of the typed 69.2 may have charts which are rescaled by a random
factor, and nothing is known about the programs in such charts.

* `Can`: the clauses of the explicit journey; `Strong69_2`: the strong form of 69.2, which has the same proof from the steps of 69.2 (`N69_3FinAsm`).

`A` is the alphabet of the programs (`Alphabet A`); 69.3 is the case `rationalAngles`. The steps (each stands alone):
* `CopyStep` (almost sure): every program runs in every copy from the source to the closing, on the chord, and off the near bank;
* `JunctStep` (almost sure): two successive pieces are joined by a genuine advance or by one boundary line (62.6);
* `BankStep` (almost sure): the two extreme programs trace the two banks;
* `SeedStep` (almost sure): if the seam is the target, the first piece starts as the ray from the target;
* `SepStep` (deterministic): the closures of two copies meet only on the near bank of the later one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N69_1Fin (Pool)
export IGBlueprint (pendingTests)
export IGBlueprint.HitProgram (pending)
export IGBlueprint (SlitJourney SlitCopy)
export IGBlueprint.Lib.N69_2Fin (StemGood Unfold SheetGood low stm jny cpy chtV Rm srcV fldV wrdV chdV lapV)
export IGBlueprint (lowerFirstGenuine)
export IGBlueprint.Lib.N69_4Fin (BankOk TailOk seam)
export IGBlueprint.HitProgram (origin)
export IGBlueprint.Lib.N56_9Fin (geometricBanks fullLift)
export IGBlueprint.Lib.N62_6Fin (witness)

/-- **69.3**. -/
abbrev Statement : Prop := N69_4Fin.Statement69_3

/-! ### The explicit journey -/

/-- The explicit journey of 69.2, with all its clauses. -/
structure Can (K : ℝ) (w : Word) (u : ℂ) (g : HField) (l : ℝ) (Ψ : SphereMap) (α : ℕ → ℂ → ℝ) : Prop where
  stem : StemGood u (low K w u g) (stm K w u g) l
  unf : Unfold u (low K w u g) (stm K w u g) l Ψ
  sheet : ∀ i ≤ (low K w u g).index.natAbs, SheetGood K u g (low K w u g) (lapV (low K w u g) l i) (cpy K (low K w u g) l Ψ (α i) i) ∧
    (cpy K (low K w u g) l Ψ (α i) i).field K u g = fldV (low K w u g) i
  dom : ∀ i ≤ (low K w u g).index.natAbs, (chdV (low K w u g) i K).trace ⊆ closure half
  acc : (jny K (low K w u g) (stm K w u g) l Ψ α).ofAccess K w u g

/-- **69.2 for the explicit journey.** -/
def Strong69_2 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∃ l Ψ α, Can K w u g l Ψ α

/-- An alphabet: a countable set of angles which are all strict. The frozen nodes have `rationalAngles`; the reflected case of 70.2 has another one. -/
structure Alphabet (A : Set ℝ) : Prop where
  count : A.Countable
  strict : A ⊆ strictAngles

/-- The programs with a last angle, all angles from the alphabet. -/
def PoolA (A : Set ℝ) : Set HitProgram := {p | (p.letters ≠ [] ∧ ∀ θ ∈ p.letters, θ ∈ A) ∧ p.last.isSome}

/-- The programs of the alphabet and the two extreme ones. -/
def Progs (A : Set ℝ) : Set HitProgram := PoolA A ∪ range HitProgram.extreme

theorem pool_eq : PoolA rationalAngles = Pool := rfl

theorem alphabet_rational : Alphabet rationalAngles := ⟨(countable_range _).mono inter_subset_right, inter_subset_left⟩

/-- **69.3 for the part after the seam**, on the explicit journey, for an alphabet. -/
def TailC (A : Set ℝ) : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ l Ψ α, Can K w u g l Ψ α → let J := jny K (low K w u g) (stm K w u g) l Ψ α
    (∀ s, BankOk J D K w u g s) ∧
      ∀ q ∈ PoolA A, (∀ i l, q.tests = i::l → coverDisk u (seam J) ∉ pt '' D.tests i.2) → ∃ T, TailOk J D K w u g q T ∧
        (seam J = pt 0 → q.avoids D (pt 0) → (T.map (coverDisk u)).initialAgreement (origin q K w u g))

/-! ### The programs in the copies -/

section Runs

variable (D : HitBook) (K : ℝ) (u : ℂ) (a : Arrival) (i : ℕ) (q : HitProgram)

/-- From the half-plane of the copy `i` to the outward half-plane. -/
def toO : SphereMap := a.stem.hydroChart ∘ Rm a i

/-- From the half-plane of the copy `i` to the disk. -/
def toD : SphereMap := roundOut u ∘ toO a i

/-- The centered outward field of the copy `i`. -/
def fldO : HField := centeredOut (dual K) (fldV a i)

/-- The outward data of the copy `i`, as the programs read them. -/
def dat : Steps := N47_2Fin.tipSteps (dual K) (((wrdV a i K).outerSteps K).word (dual K) 0 0) 0

/-- The turns of the program `q` in the copy `i`. -/
def pln : BoundaryPlan := N47_3Fin.planOf q D (toD u a i)

/-- **The program `q` in the copy `i`.** -/
def rn : Outward := Outward.result (dual K) (dat K a i) (pln D u a i q) (fldO K a i)

/-- Its path, from `0` to the pole. -/
def way : Curve := (rn D K u a i q).state.past

/-- Its path in the outward half-plane. -/
def wayO : Curve := (way D K u a i q).map (toO a i)

/-- The program which is pending at the end of the copy. -/
def nxt : HitProgram := ⟨pendingTests D q.tests ((way D K u a i q).map (toD u a i)), q.last⟩


/-- **The program `q` in the copy `i`: what is used.** -/
structure CopyGood : Prop where
  path : N42_1Fin.Path (dual K) (dat K a i) (pln D u a i q) (fldO K a i)
  done : (rn D K u a i q).state.done = true
  simple : (way D K u a i q).Simple
  start : (way D K u a i q).start = pt 0
  finish : (way D K u a i q).finish = pole
  half : (way D K u a i q).trace ⊆ closure half
  /-- The path is on the chord. -/
  chord : exchange '' (way D K u a i q).trace ⊆ (chdV a i K).trace
  /-- After the first copy the path is off the bank next to its source. -/
  near : 0 < i → ∀ y ∈ uIcc a.seam (srcV a i), ∀ z ∈ (way D K u a i q).trace, Rm a i z = realPt y → y = srcV a i
  /-- No test is hit at the end of a copy. -/
  hold : (rn D K u a i q).state.last = (nxt D K u a i q).first - π

/-- **The junction** of the program `q` in the copy `i` and the program `q'` in the next copy. -/
def Junct (q' : HitProgram) : Prop :=
  let k := dual K
  let h := (q'.first - π + π/2)*chi k
  let s : Side := if a.index < 0 then .right else .left
  let b := if s = .right then (i+1 : ℕ)*period k-h else i*period k+h
  (∃ r ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ v z : ℝ, 0 < s.sign*(z-v) ∧ ((wayO D K u a i q).part r 1).join ((wayO D K u a (i+1) q').part 0 t) = linePiece v z) ∨
    (0 < b ∧ witness a s b (wayO D K u a i q) (wayO D K u a (i+1) q'))

end Runs

/-! ### The steps -/

/-- **The programs in the copies.** -/
def CopyStep (A : Set ℝ) : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ l, StemGood u (low K w u g) (stm K w u g) l →
    ∀ i ≤ (low K w u g).index.natAbs, ∀ q ∈ Progs A, CopyGood D K u (low K w u g) i q

/-- **The junctions**, except the first one of the lower extreme when the copies go to the west. -/
def JunctStep (A : Set ℝ) : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ l, StemGood u (low K w u g) (stm K w u g) l →
    ∀ i < (low K w u g).index.natAbs, ∀ q ∈ Progs A, ∀ q' ∈ Progs A, (rn D K u (low K w u g) i q).state.last = q'.first - π →
      ¬ (q'.first = Side.right.θ + π ∧ 0 < (low K w u g).index ∧ i = 0) → Junct D K u (low K w u g) i q q'

/-- **The two extreme programs trace the two banks.** -/
def BankStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ l Ψ, StemGood u (low K w u g) (stm K w u g) l → Unfold u (low K w u g) (stm K w u g) l Ψ →
    ∀ s, ∀ i ≤ (low K w u g).index.natAbs, let F := chtV (low K w u g) i Ψ
      let Z := geometricBanks K w u g s
      Z.precedes (F pole) (F (pt 0)) ∧ (way D K u (low K w u g) i (.extreme s)).map (F ∘ exchange) = Z.between (F pole) (F (pt 0))

/-- **A seam at the target.** -/
def SeedStep (A : Set ℝ) : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ l, StemGood u (low K w u g) (stm K w u g) l → toO (low K w u g) 0 (pt 0) = pt (low K w u g).z →
    ∀ q ∈ PoolA A, q.avoids D (pt 0) → ((way D K u (low K w u g) 0 q).map (toD u (low K w u g) 0)).initialAgreement (origin q K w u g)

/-- **The copies are separated**: a common point of the closures of two copies is on the near bank of the later one, and if it is the source of the later one,
then it is the closing of the earlier one. -/
def SepStep : Prop := ∀ (u : ℂ) (a : Arrival) (S : Curve) (l : ℝ) (Ψ : SphereMap), u ∈ H → StemGood u a S l → Unfold u a S l Ψ →
  ∀ i j, i < j → j ≤ a.index.natAbs → ∀ x ∈ closure half, ∀ y ∈ closure half, chtV a i Ψ x = chtV a j Ψ y →
    ∃ v ∈ uIcc a.seam (srcV a j), Rm a j (exchange y) = realPt v ∧ (v = srcV a j → x = pt 0)

end IGBlueprint.Lib.N69_3Fin
