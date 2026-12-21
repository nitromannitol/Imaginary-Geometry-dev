import IGBlueprint.Lib.N27_5BankCoverAccess
import IGBlueprint.Lib.N27_5SelectedSurvey

/-! The individual earlier-record bank list covers the actual launch
access in the common component. The clearance against the other
prefix is selected after the individual bank tests, so the bank
reader itself is still determined by the individual record. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
open QuantumZipper QuantumZipper.CA

namespace IGBlueprint.Lib.N27_5ExposedCollar
open N27_5BankCharts N27_5BankEligibility N27_5BankCoverAccess
open N21_3 N22_1

/-- If an actual disk-coordinate continuation approaches a covered
access and is in the designated physical component, the fixed
rational earlier-bank chart has an interior point there. -/
theorem collar_hits {X : Type} {l : Filter X} [NeBot l]
    {e : PlaneRay} {q : ℝ} (z : ℂ) {ξ : ℂ} {β t r : ℝ}
    (hξ : diskBank β (t:ℂ)=ξ) (ht : t∈Ioo (-r) r)
    {d : X→ℂ} (hd : Tendsto d l (𝓝 ξ))
    (hInside : ∀ᶠ x in l,d x∈ball (0:ℂ) 1)
    {S : Set ℂ} (hPath : ∀ᶠ x in l,chart (e.inv q) (d x)+z∈S) :
    ∃ w∈halfDisk r,actual e q z β w∈S := by
  let T (w : ℂ) := cayleyInv ((cis β)⁻¹*w)
  have hcis : cis β≠0 := exp_ne_zero _
  have hRot : (cis β)⁻¹*ξ=cayley (t:ℂ) := by
    rw [←hξ,diskBank,←mul_assoc,inv_mul_cancel₀ hcis,one_mul]
  have hNe : (cis β)⁻¹*ξ≠1 := by
    rw [hRot]
    exact cayley_ne_one (add_I_ne_zero_of_im_nonneg (by simp))
  have hT : ContinuousAt T ξ :=
    (differentiableAt_cayleyInv hNe).continuousAt.comp (continuous_const.mul continuous_id).continuousAt
  have hTξ : T ξ=(t:ℂ) := by
    rw [T,hRot,cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (by simp))]
  have htBall : (t:ℂ)∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]
    exact ht
  have hTend := hT.tendsto.comp hd
  rw [hTξ] at hTend
  have hBall := hTend.eventually (isOpen_ball.mem_nhds htBall)
  have hEvent : ∀ᶠ x in l,d x∈ball (0:ℂ) 1 ∧ T (d x)∈ball (0:ℂ) r ∧
      chart (e.inv q) (d x)+z∈S := hInside.and (hBall.and hPath)
  obtain ⟨x,hx,hxB,hxS⟩ := hEvent.exists
  have hRotD : (cis β)⁻¹*d x∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,norm_inv,IGBlueprint.Lib.norm_cis,inv_one,one_mul]
    exact mem_ball_zero_iff.1 hx
  have hNe' : (cis β)⁻¹*d x≠1 := by intro he;rw [he] at hRotD;simp at hRotD
  have hInv : diskBank β (T (d x))=d x := by
    rw [diskBank,T,cayley_cayleyInv hNe',←mul_assoc,mul_inv_cancel₀ hcis,one_mul]
  refine ⟨T (d x),⟨cayleyInv_mem_H hRotD,hxB⟩,?_⟩
  rw [actual,hInv]
  exact hxS

/-- A cleared fixed individual collar fits into the same common
component as a future segment that approaches the selected access.
Its index is one of the original individual-record bank tests. -/
theorem exists_exposed_collar {X : Type} {l : Filter X} [NeBot l]
    {e : PlaneRay} {q : ℝ} (z : ℂ) (hf : reciprocalDisk (e.trace q) q (e.inv q))
    {ξ y : ℂ} (hξ : ‖ξ‖=1) (hy : e.inv q (pt ξ)=pt y)
    {O K L : Set ℂ} (hO : IsOpen O) (hL : IsClosed L)
    (hK : K=(fun w : ℂ=>w+z) '' e.trace q) (hyO : y+z∈O\\L)
    {x₀ : ℂ} {S : Set ℂ} (hS : S=connectedComponentIn (O\\(K∪L)) x₀)
    {d : X→ℂ} (hd : Tendsto d l (𝓝 ξ))
    (hInside : ∀ᶠ x in l,d x∈ball (0:ℂ) 1)
    (hPath : ∀ᶠ x in l,chart (e.inv q) (d x)+z∈S) :
    ∃ (β : ℚ) (n : ℕ) (j : ℚ×ℚ×ℚ) (t : ℝ),
      buffer j⊆O\\L ∧ MapsTo (actual e q z β) (halfDisk (radius n)) (buffer j) ∧
      t∈Ioo (-radius n) (radius n) ∧ diskBank β (t:ℂ)=ξ ∧
      MapsTo (actual e q z β) (halfDisk (radius n)) S := by
  let W : Window := ⟨O\\L,hO.sdiff hL⟩
  obtain ⟨β,n,j,t,hJ,hMap,ht,hTip⟩ := exists_cover_access (U:=W) z hf hξ hy hyO
  obtain ⟨hDiff,_,hAvoid⟩ := actual_geometry (α:=(β:ℝ)) z hf (radius_le_one n)
  let f := actual e q z β
  have hResidual : f '' halfDisk (radius n)⊆O\\(K∪L) := by
    rintro _ ⟨w,hw,rfl⟩
    have hW := hJ (hMap hw)
    refine ⟨hW.1,?_⟩
    rintro (hOwn|hOther)
    · exact hAvoid hw (hK ▸ hOwn)
    · exact hW.2 hOther
  obtain ⟨w,hw,hwS⟩ := collar_hits z hTip ht hd hInside hPath
  have hConnected : IsPreconnected (f '' halfDisk (radius n)) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image f hDiff.continuousOn
  have hEq : connectedComponentIn (O\\(K∪L)) (f w)=S := by
    rw [hS] at hwS ⊢
    exact (connectedComponentIn_eq hwS).symm
  refine ⟨β,n,j,t,hJ,hMap,ht,hTip,?_⟩
  exact image_subset_iff.1 (hEq ▸ hConnected.subset_connectedComponentIn (mem_image_of_mem _ hw) hResidual)

end IGBlueprint.Lib.N27_5ExposedCollar

#print axioms IGBlueprint.Lib.N27_5ExposedCollar.collar_hits
#print axioms IGBlueprint.Lib.N27_5ExposedCollar.exists_exposed_collar
