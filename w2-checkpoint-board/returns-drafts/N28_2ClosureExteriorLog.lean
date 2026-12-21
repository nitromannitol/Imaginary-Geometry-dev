import IGBlueprint.Lib.N28_2ClosureDeck
import IGBlueprint.Lib.N27_5BoundaryPairLift

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5BoundaryPairLift N27_5AccessSecantLimit

/-- The actual reciprocal disk boundary lift is the boundary limit of
the same normalized holomorphic exterior logarithm used for secants. -/
theorem closure_exterior_log_limit {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (t : ℝ) :
    Tendsto (Psi a s) (𝓝[RightHalf] (-(t:ℂ)*Complex.I))
      (𝓝 ((s:ℂ)+bdLog s (a.inv s) (cis t)-(t:ℂ)*Complex.I)) := by
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  let q := cis t
  have hq : q∈circle := SectorSeparation.cis_mem_circle t
  have hqcl : q∈closure D := by rw [closure_D_eq];exact sphere_subset_closedBall hq
  have hqim : a.inv s (pt q)∈pt '' (a.η '' Icc u s) := by
    rw [←closure_chart_circle hg hc]
    exact mem_image_of_mem _ (mem_image_of_mem _ hq)
  obtain ⟨w,hw,he⟩ := hqim
  have hw0 : w≠0 := fun h=>hc.2.2.2.1 (h ▸ hw)
  have hLog := (bdLog_props hf (mem_insert _ _) hqcl hw0 he.symm).2.2
  have hMap : MapsTo (fun z : ℂ=>Complex.exp (-z)) RightHalf D :=
    fun z hz=>(exp_neg_mem hz).1
  have hT : Tendsto (fun z : ℂ=>Complex.exp (-z))
      (𝓝[RightHalf] (-(t:ℂ)*Complex.I)) (𝓝[D] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,self_mem_nhdsWithin.mono (fun z hz=>hMap hz)⟩
    have h : Tendsto (fun z : ℂ=>Complex.exp (-z))
        (𝓝[RightHalf] (-(t:ℂ)*Complex.I)) (𝓝 (Complex.exp (-(-(t:ℂ)*Complex.I)))) :=
      (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [q,cis,neg_mul,neg_neg] using h
  have hId : Tendsto (fun z : ℂ=>(s:ℂ)+z)
      (𝓝[RightHalf] (-(t:ℂ)*Complex.I)) (𝓝 ((s:ℂ)+(-(t:ℂ)*Complex.I))) :=
    (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  convert hId.add (hLog.comp hT) using 1
  ring

/-- On all distinct boundary pairs of an actual lifted Jordan
traversal the calibrated exterior divided-difference argument has
one continuous real extension. The pair may include both visits to
the same physical point, provided their logarithmic values differ. -/
theorem closure_exterior_pair_read {a : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (a.trace s) s (a.inv s))
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z)
    {T : Set (ℂ×ℂ)} {g : ℂ→ℂ}
    (hT : ∀ p∈T,p.1.re=0 ∧ p.2.re=0 ∧ p.1≠p.2 ∧ g p.1≠g p.2)
    (hRead : ∀ x, x.re=0→Tendsto (Psi a s) (𝓝[RightHalf] x) (𝓝 (g x))) :
    let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
    ContinuousOn B T ∧ ∀ p∈T,ArgOf (B p) ((g p.2-g p.1)/(p.2-p.1)) := by
  let U := RightHalf×ˢRightHalf
  have hsub : T⊆closure U := by
    intro p hp
    rw [show U=RightHalf×ˢRightHalf from rfl,closure_prod_eq]
    exact ⟨right_boundary_mem_closure (hT p hp).1,
      right_boundary_mem_closure (hT p hp).2.1⟩
  have hlim (p : ℂ×ℂ) (hp : p∈T) := pair_limit hf hL hLc hDiag
    (right_boundary_mem_closure (hT p hp).1)
    (right_boundary_mem_closure (hT p hp).2.1)
    (hT p hp).2.2.1 (hT p hp).2.2.2
    (hRead _ (hT p hp).1) (hRead _ (hT p hp).2.1)
  refine ⟨continuousOn_extendFrom hsub (fun p hp=>?_ ),?_⟩
  · obtain ⟨B,_,hB⟩ := hlim p hp
    exact ⟨B,hB⟩
  · intro p hp
    obtain ⟨B,hA,hB⟩ := hlim p hp
    rw [extendFrom_eq (hsub hp) hB]
    exact hA

end IGBlueprint.Lib.N28_2
