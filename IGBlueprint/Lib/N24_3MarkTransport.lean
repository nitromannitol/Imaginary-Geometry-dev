import IGBlueprint.Lib.N24_3RelativeLogChain
import IGBlueprint.Marks

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The actual full marked driver and the force gap under a
degree-one increasing circle lift. The reciprocal convention
negates the exterior driver's real angle. -/
def imageMark (ell : ℝ→ℝ) (U X : ℝ) : ℝ×ℝ :=
  (-ell (-U),ell (-U)-ell (-U-X))

/-- The transformed gap remains in the exact closed cut interval,
and the two banks retain their ordered labels. -/
theorem imageMark_order {ell : ℝ→ℝ} (hm : StrictMono ell)
    (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn)
    {U X : ℝ} (hX : X∈Icc 0 fullTurn) :
    let p := imageMark ell U X
    p.2∈Icc 0 fullTurn ∧
      ∀ x∈Ioo 0 fullTurn,
        let y := ell (x-U)+p.1
        y∈Ioo 0 fullTurn ∧ (x< fullTurn-X↔y< fullTurn-p.2) ∧
          (fullTurn-X< x↔fullTurn-p.2< y) := by
  intro p
  have hshift : ell (-U-fullTurn)=ell (-U)-fullTurn := by
    have h := hturn (-U-fullTurn)
    rw [sub_add_cancel] at h
    linarith
  have hcut : fullTurn-p.2=ell (fullTurn-X-U)+p.1 := by
    dsimp [p,imageMark]
    rw [show fullTurn-X-U=(-U-X)+fullTurn by ring,hturn]
    ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · dsimp [p,imageMark]
    exact sub_nonneg.2 (hm.monotone (by linarith [hX.1]))
  · dsimp [p,imageMark]
    have h := hm.monotone (show -U-fullTurn≤ -U-X by linarith [hX.2])
    rw [hshift] at h
    linarith
  intro x hx y
  have hY0 : 0< y := by
    have h := hm (show -U< x-U by linarith [hx.1])
    dsimp [y,p,imageMark]
    linarith
  have hYT : y< fullTurn := by
    have h := hm (show x-U< -U+fullTurn by linarith [hx.2])
    rw [hturn] at h
    dsimp [y,p,imageMark]
    linarith
  refine ⟨⟨hY0,hYT⟩,?_ ,?_⟩
  · change x< fullTurn-X↔ell (x-U)+p.1< fullTurn-p.2
    rw [hcut,add_lt_add_iff_right,hm.lt_iff_lt]
    constructor <;> intro h <;> linarith
  · change fullTurn-X< x↔fullTurn-p.2< ell (x-U)+p.1
    rw [hcut,add_lt_add_iff_right,hm.lt_iff_lt]
    constructor <;> intro h <;> linarith

/-- Relative logarithms and inverse arguments negate when
the coordinate change is inverted. Thus the full real circle
lift, rather than merely its circle phase, has the inverse
specified by the reverse field rule. -/
theorem absolute_circle_correction_reverse {Q L : ℂ} {a : ℝ} :
    absoluteCircleCorrection (-Q) (-L) (-a)= -absoluteCircleCorrection Q L a := by
  simp [absoluteCircleCorrection]
  ring

/-- The forward and inverse full marked transformations recover
the exact two real coordinates, including the integer turn. -/
theorem imageMark_inverse {ell ell' : ℝ→ℝ} (hinv : Function.LeftInverse ell' ell)
    (U X : ℝ) :
    imageMark ell' (imageMark ell U X).1 (imageMark ell U X).2=(U,X) := by
  simp only [imageMark,neg_neg,sub_sub_cancel,hinv]
  rw [hinv (-U),hinv (-U-X)]
  exact Prod.ext (neg_neg U) (by ring)

end IGBlueprint.Lib.N24_3
