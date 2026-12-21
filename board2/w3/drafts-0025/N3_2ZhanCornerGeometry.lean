import IGBlueprint.Lib.N3_2ZhanTwoViewDensity
import InteractingSLE.Spec.ZhanGT4.DualSeedFusedTranslate

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The raw determinant/cross-ratio/Schwarzian reads from the two
actual frozen geometric views agree exactly. The driver interchange
and the common double integral are supplied by the native two-hull
calculus; the force-mark accesses use the actual two transported
boundary maps. -/
theorem intermediate_actual_corner_swap {W₁ W₂ V₁ V₂ : ℝ→ℝ}
    {as Ws bt Wt : ℝ→ℝ→ℝ} {S T x y : ℝ}
    (hRect : TwoViewRect W₁ W₂ x y as Ws bt Wt)
    (hs : OwnData W₁ (fwdHull W₂ y) (frzChart W₂ y) S (as y) (Ws y))
    (hx : x∈Icc (0:ℝ) S)
    (ht : OwnData (fun u=>W₂ u-W₂ 0) (fwdHull (fun u=>W₁ u-W₂ 0) x)
      (frzChart (fun u=>W₁ u-W₂ 0) x) T (bt x) (Wt x))
    (hy : y∈Icc (0:ℝ) T)
    {v₁ v₂ : ℝ→ℂ}
    (hv₁ : IsForwardSol (Ws y) (W₂ y:ℂ) (as y S) v₁)
    (hv₂ : IsForwardSol (Wt x) ((W₁ x-W₂ 0:ℝ):ℂ) (bt x T) v₂)
    (hB₀ : (ownExt W₁ (Ws y) (as y) (frzChart W₂ y) x (V₁ x)).re =
      frzImg (Wt x) (bt x) (V₁ x-W₂ 0) y+W₂ 0)
    (hB₁ : (deriv (ownExt W₁ (Ws y) (as y) (frzChart W₂ y) x) (V₁ x)).re =
      frzImgD (Wt x) (bt x) (V₁ x-W₂ 0) y)
    (hC₀ : (ownExt (fun u=>W₂ u-W₂ 0) (Wt x) (bt x)
      (frzChart (fun u=>W₁ u-W₂ 0) x) y (V₂ y-W₂ 0)).re =
      frzImg (Ws y) (as y) (V₂ y) x-W₂ 0)
    (hC₁ : (deriv (ownExt (fun u=>W₂ u-W₂ 0) (Wt x) (bt x)
      (frzChart (fun u=>W₁ u-W₂ 0) x) y) (V₂ y-W₂ 0)).re =
      frzImgD (Ws y) (as y) (V₂ y) x) :
    intermediateCornerAt (fun u=>W₂ u-W₂ 0) (Wt x) (bt x)
      (fun u=>V₂ u-W₂ 0) (frzChart (fun u=>W₁ u-W₂ 0) x)
      (V₁ x-W₂ 0) (W₁ x-W₂ 0) y=
      (intermediateCornerAt W₁ (Ws y) (as y) V₁ (frzChart W₂ y)
        (V₂ y) (W₂ y) x).swap (W₂ 0) := by
  have a0 := sView_F_zero (n:=0) (κ:=1) (r:=fun _=>0) (p:=fun _=>0) hs hx ht hy hv₂
  have a1 := sView_F_one (n:=0) (κ:=1) (r:=fun _=>0) (p:=fun _=>0) hs hx ht hy hv₂
  have b0 := tView_F_zero (n:=0) (κ:=1) (r:=fun _=>0) (p:=fun _=>0) hs hx ht hy hv₁
  have b1 := tView_F_one (n:=0) (κ:=1) (r:=fun _=>0) (p:=fun _=>0) hs hx ht hy hv₁
  simp only [FrzData.F,FrzData.A20,FrzData.A21,sView,tView,Function.iterate_zero,id,
    Function.iterate_one] at a0 a1 b0 b1
  have hL := hRect.frzLogF_eq
  unfold intermediateCornerAt IntermediateCorner.swap
  congr 1
  · exact b0
  · rw [a0];ring
  · exact hC₀
  · rw [hB₀];ring
  · exact b1
  · exact a1.symm
  · exact hC₁
  · exact hB₁.symm
  · exact hL.symm

end IGBlueprint.Lib.N3_2
