import IGBlueprint.Lib.N28_2PeriodicPairLift
import IGBlueprint.Lib.N28_2SecantPersistence

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- Along the complete simple logarithmic lift of the old Jordan
circle, the actual normalized time secants and the angular
exterior divided-difference phase differ by one single integer.
Only the common difference is needed; its calibration from the
remote past cancels between the two incident old-circle flanks. -/
theorem closure_secant_anchor {u s : ℝ} (hus : u<s) {ell : ℝ→ℂ} {A : ℝ→ℝ→ℝ}
    (hSec : liftedSecants (Icc u s) ell A)
    {B : ℝ→ℝ→ℝ} (hBc : ContinuousOn (Function.uncurry B) (secantDomain (Icc u s)))
    (hBA : ∀ p∈secantDomain (Icc u s),ArgOf (B p.1 p.2) (ell p.2-ell p.1)) :
    ∃ n : ℤ,∀ v∈Icc u s,∀ w∈Icc u s,v<w→A v w=B v w+n*fullTurn := by
  let D := secantDomain (Icc u s)
  have hD : Convex ℝ D := by
    intro x hx y hy α β hα hβ hab
    refine ⟨(convex_Icc u s) hx.1 hy.1 hα hβ hab,
      (convex_Icc u s) hx.2.1 hy.2.1 hα hβ hab,?_⟩
    change α*x.1+β*y.1<α*x.2+β*y.2
    rcases eq_or_lt_of_le hα with he|he
    · have hβ' : 0<β := by linarith
      simpa [←he] using mul_lt_mul_of_pos_left hy.2.2 hβ'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 he)
        (mul_le_mul_of_nonneg_left hy.2.2.le hβ)
  have hBase : (u,s)∈D := ⟨⟨le_rfl,hus.le⟩,⟨hus.le,le_rfl⟩,hus⟩
  obtain ⟨n,hn⟩ := ArcTurn.argOf_sub (hSec.2 _ hBase) (hBA _ hBase)
  refine ⟨n,fun v hv w hw hvw=>?_⟩
  have h := arg_lifts_sub_const hD.isPreconnected hSec.1 hBc
    (fun p hp=>⟨hSec.2 p hp,hBA p hp⟩) (show (v,w)∈D from ⟨hv,hw,hvw⟩) hBase
  change A v w-B v w=A u s-B u s at h
  linarith

/-- If the two directed flanks of a Jordan return are measured
in the common analytic sector, they have the same carried real
secant correction once their actual logarithmic decks agree.
This is the exact algebraic cancellation of the common integer
from the full old logarithmic traversal. -/
theorem closure_flank_correction {u v x y : ℂ} {a b L₁ L₂ β T₁ T₂ : ℝ} {j m n : ℤ}
    (hA : a=β+L₁+(j:ℝ)*fullTurn) (hB : b=β+L₂+(j:ℝ)*fullTurn)
    (hT₁ : T₁= -(Real.pi/2)+L₁+expTurn u v+(m:ℝ)*fullTurn)
    (hT₂ : T₂= -(Real.pi/2)+L₂+expTurn x y+(n:ℝ)*fullTurn) :
    a+expTurn (deck m u) (deck m v)-T₁=
      b+expTurn (deck n x) (deck n y)-T₂ := by
  rw [N29_1.expTurn_deck,N29_1.expTurn_deck,hA,hB,hT₁,hT₂]
  ring

end IGBlueprint.Lib.N28_2
