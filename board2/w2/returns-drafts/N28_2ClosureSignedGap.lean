import IGBlueprint.Lib.N28_2ClosureSecantAnchor
import IGBlueprint.Lib.N28_2ContactBranches
import IGBlueprint.S27Secant

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The actual sector comparison removes the ordinary full-turn
correction at the old-circle contact once the two carried
normalized secants agree in the same sector. The resulting
gap is precisely the difference of absolute offsets. -/
theorem signed_of_same_sector_correction {a b : Passage} {k s t : ℝ}
    (hPair : a.pairedAt b s t) {e : Side} {F : Flattening} (hF : F.straight a s)
    (hIn : ∀ᶠ v in 𝓝[<] t,0<F.height e b v)
    {V : Sector} {x y : ℝ→ℝ} (hV : V.realizes e a b s t x y)
    (hSame : ∀ᶠ u in 𝓝[>] s,∀ᶠ v in 𝓝[<] t,
      b.arg v t-V.turn (y v) 0=a.arg s u-V.turn 0 (x u)) :
    a.signed b k s t e (b.offset-a.offset) := by
  obtain ⟨m,n,hBranch⟩ := strict_contact_branches hPair hF hIn
  obtain ⟨hr,hC,hi,_,hL,hA,hB,tx,ty,hx,hy⟩ := hV
  have hDiff := N27_2.difference hPair hF hIn hBranch hr hC hi hL hA hB tx ty hx hy
  obtain ⟨u,hu,hu'⟩ := (hDiff.and hSame).exists
  obtain ⟨v,hv,hv'⟩ := (hu.and hu').exists
  have hTurn : fullTurn≠0 := by unfold fullTurn;positivity
  have hZero : ((n-m:ℤ):ℝ)*fullTurn=0 := by rw [hv',sub_self] at hv;exact hv.symm
  have hnm : n-m=0 := by exact_mod_cast (mul_eq_zero.1 hZero).resolve_right hTurn
  refine ⟨hPair,F,hF,⟨hIn.mono (fun _ h=>h.le),hIn.frequently⟩,m,n,hBranch,?_⟩
  simp [hnm]

/-- With the two actual original visits marked on one sheet, the
old-circle one-turn calibration gives the positive ordered gate
jump exactly equal to Seed.r. No arbitrary integer offset remains. -/
theorem closure_signed_return_jump {a b : Passage} {p : Seed} {s t : ℝ}
    (hPair : a.pairedAt b s t) {e : Side} {F : Flattening} (hF : F.straight a s)
    (hIn : ∀ᶠ v in 𝓝[<] t,0<F.height e b v)
    {V : Sector} {x y : ℝ→ℝ} (hV : V.realizes e a b s t x y)
    (hSame : ∀ᶠ u in 𝓝[>] s,∀ᶠ v in 𝓝[<] t,
      b.arg v t-V.turn (y v) 0=a.arg s u-V.turn 0 (x u))
    (hOffset : b.offset-a.offset=e.sign*p.r) :
    a.signed b p.q s t e (e.sign*p.r) := by
  rw [←hOffset]
  exact signed_of_same_sector_correction hPair hF hIn hV hSame

end IGBlueprint.Lib.N28_2
