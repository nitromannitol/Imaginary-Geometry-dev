import IGBlueprint.Meetings
import IGBlueprint.Lib.ArcTurn

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Equality of weighted directed secants gives the precise integer
shift of their offsets. -/
theorem offset_shift_of_secant {k : ℝ} {a A : Passage} {r w R W : ℝ}
    (ha : ArgOf (a.arg r w) (a.pos w - a.pos r))
    (hA : ArgOf (A.arg R W) (a.pos w - a.pos r))
    (he : a.offset + chi k * a.arg r w = A.offset + chi k * A.arg R W) :
    ∃ j : ℤ, A.offset - a.offset = j * period k := by
  obtain ⟨j,hj⟩ := ArcTurn.argOf_sub ha hA
  refine ⟨j,?_⟩
  have hh := congrArg (fun x : ℝ => chi k * x) hj
  unfold period fullTurn at *
  dsimp at hh
  nlinarith only [he, show chi k * (a.arg r w - A.arg R W) =
    chi k * ((j : ℝ) * (2 * Real.pi)) from hh]

/-- The possible height increments depend only on the offset classes
modulo the full winding period. -/
theorem raises_iff_of_offset_shifts {k d : ℝ} {a b A B : Passage}
    {i j : ℤ} (ha : A.offset - a.offset = i * period k)
    (hb : B.offset - b.offset = j * period k) :
    a.raises b k d ↔ A.raises B k d := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n+i-j,?_⟩
    push_cast
    nlinarith only [hn,ha,hb]
  · rintro ⟨n,hn⟩
    refine ⟨n+j-i,?_⟩
    push_cast
    nlinarith only [hn,ha,hb]

/-- The actual two-sided local clocks preserve the numerical gap once
both secant branches differ by the integer shifts of the offsets. -/
theorem gap_value_of_offset_shifts {k d : ℝ} {a b A B : Passage}
    {i j m n : ℤ} (ha : A.offset - a.offset = i * period k)
    (hb : B.offset - b.offset = j * period k)
    (hd : d = b.offset - a.offset + ((n-m : ℤ) : ℝ)*period k) :
    d = B.offset - A.offset + (((n-j)-(m-i) : ℤ) : ℝ)*period k := by
  push_cast at hd ⊢
  nlinarith only [ha,hb,hd]

end IGBlueprint.Lib.N28_2
