import IGBlueprint.Lib.N28_2ComponentContinuation
import IGBlueprint.Lib.N6_2

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The actual compact-exit endpoints converge to the reference
landing, even if the maximal clock has no finite terminal value. -/
theorem landed_exit_tips {V : Window} {z : ℂ} {a : Ray} {w : Sph}
    (hV : Exhausts (around V z) (exhauster (around V z)))
    (ha : Ray.consistent (exhauster (around V z)) a)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime (around V z) a n))
    (hLand : Ray.lands V z a w) :
    Tendsto (fun n=>pt ((a n).η (Ray.endTime (around V z) a n)+z)) atTop (𝓝 w) := by
  have hMon (i : ℕ) : points (exhauster (around V z) i)⊆points (exhauster (around V z) (i+1)) :=
    subset_closure.trans (hV.1 i).2.2
  have hInc : StrictMono (Ray.endTime (around V z) a) :=
    strictMono_nat_of_lt_succ (exitTime_strict_next hV ha hga)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨i,hi⟩ := hLand ε hε
  refine ⟨i+1,fun n hn=>?_⟩
  have h := hi (Ray.endTime (around V z) a n) ⟨n,le_rfl⟩ (hInc (Nat.lt_of_succ_le hn))
  rw [Ray.atPoint,selected_absolute_exit hMon ha (show Ray.endTime (around V z) a n≤Ray.endTime (around V z) a n from le_rfl)] at h
  exact (CurveBorel.dist_le_sdist _ _).trans_lt (by simpa [PlaneRay.absolute] using h)

/-- A one-sided chart extension transports the reference landing
along the actual compact-exit tips. The chart need only be continuous
from the surviving side at the bank. -/
theorem mapped_wall_exit_tips {V : Window} {z : ℂ} {a : Ray} {x : ℂ}
    (hV : Exhausts (around V z) (exhauster (around V z)))
    (ha : Ray.consistent (exhauster (around V z)) a)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime (around V z) a n))
    (hLand : Ray.lands V z a (pt x))
    {B : Set ℂ} {F : ℂ→ℂ} (hF : ContinuousWithinAt F B x)
    (hB : ∀ n,(a n).η (Ray.endTime (around V z) a n)+z∈B) :
    Tendsto (fun n=>F ((a n).η (Ray.endTime (around V z) a n)+z)) atTop (𝓝 (F x)) := by
  have h := landed_exit_tips hV ha hga hLand
  have hl : Tendsto (fun n=>(a n).η (Ray.endTime (around V z) a n)+z) atTop (𝓝 x) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h
  exact hF.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl,Eventually.of_forall hB⟩)

/-- The directed image prefixes of the wall trial have strictly
increasing physical clocks. If the whole image stays in a compact
part of the actual ambient domain, the physical helper reaches the
limiting bank point at a live clock and stays in the open receiving
component until then. The normalized clock may be different. -/
theorem mapped_trial_first_landing {W : Window} {b : Ray} {A K : Set ℂ}
    (hW : Exhausts W (exhauster W)) (hb : Ray.consistent (exhauster W) b)
    (hcb : ∀ n,Continuous (b n).η) (hK : IsCompact K)
    (hKW : K⊆points W) (hAK : A⊆K)
    (σ : ℕ→ℝ) (hσ : StrictMono σ)
    (hPrefix : ∀ n,∃ m,σ n≤Ray.endTime W b m ∧ (b m).trace (σ n)⊆A)
    {x : ℂ} (hx : x∉A)
    (hLimit : Tendsto (fun n=>(Ray.atClock W b (σ n)).η (σ n)) atTop (𝓝 x)) :
    ∃ j T,T<Ray.endTime W b j ∧ (b j).η T=x ∧ (b j).η T∉A ∧
      (∀ t<T,(b j).η t∈A ∧ Ray.live W b t) ∧
      (∀ n,σ n<T) ∧ Tendsto σ atTop (𝓝 T) := by
  have hMono : Monotone (fun i=>points (exhauster W i)) :=
    monotone_nat_of_le_succ fun i=>subset_closure.trans (hW.1 i).2.2
  have hMon := fun i=>hMono (Nat.le_succ i)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun i=>points (exhauster W i))
    (fun i=>(exhauster W i).isOpen) (hW.2.symm ▸ hKW)
  let j := s.sup id
  have hj : K⊆points (exhauster W j) := by
    intro y hy
    obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.1 (hs hy)
    exact hMono (Finset.le_sup (f:=id) hi) hyi
  have hFixed (n : ℕ) : σ n<Ray.endTime W b j ∧ (b j).trace (σ n)⊆A := by
    obtain ⟨m₀,hm₀,hA⟩ := hPrefix n
    let m := max j m₀
    obtain ⟨_,he₀⟩ := absolute_exit_prefix hMon hb (show m₀≤m from le_max_right _ _)
    rw [he₀,N22_1.trace_absolute,min_eq_right hm₀] at hA
    obtain ⟨_,hej⟩ := absolute_exit_prefix hMon hb (show j≤m from le_max_left _ _)
    have hlt : σ n<Ray.endTime W b j := by
      by_contra! h
      have hIn := hj (hAK (hA (Or.inr ⟨Ray.endTime W b j,h,rfl⟩)))
      have : (b j).η (Ray.endTime W b j)∈points (exhauster W j) := by
        rw [hej];simpa [PlaneRay.absolute] using hIn
      exact (hb j).1.1 this
    refine ⟨hlt,?_⟩
    rwa [hej,N22_1.trace_absolute,min_eq_right hlt.le]
  let T := ⨆ n,σ n
  have hB : BddAbove (range σ) := ⟨Ray.endTime W b j,by
    rintro _ ⟨n,rfl⟩;exact (hFixed n).1.le⟩
  have hLT (n : ℕ) : σ n<T := (hσ (Nat.lt_succ_self n)).trans_le (le_ciSup hB _)
  have hLim : Tendsto σ atTop (𝓝 T) := tendsto_atTop_ciSup hσ.monotone hB
  have hη : Tendsto (fun n=>(b j).η (σ n)) atTop (𝓝 x) := by
    refine hLimit.congr (fun n=>?_)
    rw [selected_absolute_exit hMon hb (hFixed n).1.le]
    simp [PlaneRay.absolute]
  have hEnd : (b j).η T=x :=
    tendsto_nhds_unique ((hcb j).continuousAt.tendsto.comp hLim) hη
  have hTipK : (b j).η T∈K := hK.isClosed.mem_of_tendsto
    ((hcb j).continuousAt.tendsto.comp hLim) (Eventually.of_forall fun n=>
      hAK ((hFixed n).2 (Or.inr ⟨σ n,le_rfl,rfl⟩)))
  have hTj : T<Ray.endTime W b j := lt_of_le_of_ne (ciSup_le fun n=>(hFixed n).1.le)
    (fun he=>(hb j).1.1 (he ▸ hj hTipK))
  refine ⟨j,T,hTj,hEnd,hEnd.symm ▸ hx,?_,hLT,hLim⟩
  intro t ht
  obtain ⟨n,hn⟩ : ∃ n,t≤σ n := by
    by_contra! h
    exact (not_lt_of_ge (ciSup_le fun n=>(h n).le)) ht
  exact ⟨(hFixed n).2 (Or.inr ⟨t,hn,rfl⟩),⟨j,ht.le.trans hTj.le⟩⟩

end IGBlueprint.Lib.N28_2
