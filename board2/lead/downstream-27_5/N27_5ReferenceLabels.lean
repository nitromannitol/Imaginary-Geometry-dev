import IGBlueprint.Lib.N27_5ProperFamily
import IGBlueprint.Lib.N27_5ReferenceTests
import Mathlib.Data.Nat.Pairing

/-! All helper seeds, repeated copies and disjoint dense sublists
are fixed before sampling the single ordinary reference field.
The indexing is by countable angle, seed and copy labels. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5ReferenceLabels

/-- Even seed indices serve the selected positive tests, and odd
indices form a fixed dense list at every angle. -/
def seedList (hit dense : ℕ→ℂ) (n : ℕ) : ℂ :=
  if n%2=0 then hit (n/2) else dense (n/2)

theorem seedList_even (hit dense : ℕ→ℂ) (n : ℕ) : seedList hit dense (2*n)=hit n := by
  have h : (2*n)%2=0 := by omega
  have h' : (2*n)/2=n := by omega
  simp [seedList,h,h']

theorem seedList_odd (hit dense : ℕ→ℂ) (n : ℕ) : seedList hit dense (2*n+1)=dense n := by
  have h : (2*n+1)%2≠0 := by omega
  have h' : (2*n+1)/2=n := by omega
  simp [seedList,h,h']

def baseLabel (i : ℕ) : ℕ := i.unpair.1

def angleIndex (i : ℕ) : ℕ := i.unpair.1.unpair.1

def baseSeed (z : ℕ→ℕ→ℂ) (i : ℕ) : ℂ := z i.unpair.1 i.unpair.2

def baseAngle (θ : ℕ→ℝ) (i : ℕ) : ℝ := θ i.unpair.1

def copyIndex (i j : ℕ) : ℕ := Nat.pair i j

theorem base_copy (i j : ℕ) : baseLabel (copyIndex i j)=i := by
  simp [baseLabel,copyIndex,Nat.unpair_pair]

theorem copy_injective (i : ℕ) : Function.Injective (copyIndex i) :=
  fun _ _ h=>(Nat.pair_eq_pair.mp h).2

/-- Each receiver reserves a dense new-helper sublist identified
by its own distinct copy integer. It cannot contain the receiver. -/
def denseSublist (i : ℕ) : ℕ→ℕ
  | 0=>i
  | n+1=>copyIndex (Nat.pair (angleIndex i) (2*n+1)) (i+1)

theorem denseSublist_first (i : ℕ) : denseSublist i 0=i := rfl

theorem denseSublist_injective (i : ℕ) : Function.Injective (denseSublist i) := by
  intro m n he
  cases m with
  | zero =>
    cases n with
    | zero=>rfl
    | succ n=>
      change i=copyIndex (Nat.pair (angleIndex i) (2*n+1)) (i+1) at he
      have h := Nat.right_le_pair (Nat.pair (angleIndex i) (2*n+1)) (i+1)
      change i+1≤copyIndex (Nat.pair (angleIndex i) (2*n+1)) (i+1) at h
      rw [←he] at h
      omega
  | succ m=>
    cases n with
    | zero=>
      change copyIndex (Nat.pair (angleIndex i) (2*m+1)) (i+1)=i at he
      have h := Nat.right_le_pair (Nat.pair (angleIndex i) (2*m+1)) (i+1)
      change i+1≤copyIndex (Nat.pair (angleIndex i) (2*m+1)) (i+1) at h
      rw [he] at h
      omega
    | succ n=>
      have hm : Nat.pair (angleIndex i) (2*m+1)=Nat.pair (angleIndex i) (2*n+1) :=
        (Nat.pair_eq_pair.mp he).1
      have := (Nat.pair_eq_pair.mp hm).2
      omega

theorem denseSublist_disjoint {i j : ℕ} (hij : i≠j) :
    Disjoint (range (fun n=>denseSublist i (n+1))) (range (fun n=>denseSublist j (n+1))) := by
  refine disjoint_left.2 fun w hw hw'=>?_
  obtain ⟨m,rfl⟩ := hw
  obtain ⟨n,he⟩ := hw'
  have hCopy := (Nat.pair_eq_pair.mp he).2
  exact hij (Nat.succ.inj hCopy).symm

theorem denseSublist_angle (θ : ℕ→ℝ) (i n : ℕ) :
    baseAngle θ (baseLabel (denseSublist i n))=baseAngle θ (baseLabel i) := by
  cases n with
  | zero=>rfl
  | succ n=>simp [denseSublist,base_copy,baseAngle,baseLabel,angleIndex,Nat.unpair_pair]

/-- The fixed odd seed indices are dense, independently of the
chosen positive-test seeds. The constructed sublist uses precisely
that dense set at the prescribed receiver's angle. -/
theorem denseSublist_dense {U : Window} (hit dense : ℕ→ℕ→ℂ)
    (hDense : ∀ a,denseList U (dense a)) (i : ℕ) :
    denseList U (fun n=>baseSeed (fun a=>seedList (hit a) (dense a))
      (baseLabel (denseSublist i (n+1)))) := by
  have hEq : (fun n=>baseSeed (fun a=>seedList (hit a) (dense a))
      (baseLabel (denseSublist i (n+1))))=dense (angleIndex i) := by
    funext n
    simp [denseSublist,base_copy,baseSeed,Nat.unpair_pair,seedList_odd]
  rw [hEq]
  exact hDense _

end IGBlueprint.Lib.N27_5ReferenceLabels

#print axioms IGBlueprint.Lib.N27_5ReferenceLabels.copy_injective
#print axioms IGBlueprint.Lib.N27_5ReferenceLabels.denseSublist_injective
#print axioms IGBlueprint.Lib.N27_5ReferenceLabels.denseSublist_disjoint
#print axioms IGBlueprint.Lib.N27_5ReferenceLabels.denseSublist_angle
#print axioms IGBlueprint.Lib.N27_5ReferenceLabels.denseSublist_dense
