import IGBlueprint.Lib.N4_1PairedMeanHarmonic
import IGBlueprint.Lib.N4_1SurvivingMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand

/-- The physical restarted means at a real point exterior to both
closed hulls have a locally bounded difference, and agree in the
limit at every unmarked contact. -/
theorem exterior_pair_mean_comparison {N : Nest} {A B : Launch} (ha : A.valid N) (hb : B.valid N)
    {q : ℝ} (hm : A.matchesOn N q B)
    {a b : Stage} {s t : ℝ≥0} (hs : 0<s) (ht : 0<t)
    (haw : Continuous a.W) (hbw : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haLc : ∀ i, Continuous (a.toDrive.left A.word i)) (haRc : ∀ i, Continuous (a.toDrive.right A.word i))
    (hbLc : ∀ i, Continuous (b.toDrive.left B.word i)) (hbRc : ∀ i, Continuous (b.toDrive.right B.word i))
    (haL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left A.word i r.toNNReal) s)
    (haR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right A.word i r.toNNReal) s)
    (hbL : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.left B.word i r.toNNReal) t)
    (hbR : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.right B.word i r.toNNReal) t)
    (haL0 : ∀ i,a.toDrive.left A.word i 0=A.word.xL i) (haR0 : ∀ i,a.toDrive.right A.word i 0=A.word.xR i)
    (hbL0 : ∀ i,b.toDrive.left B.word i 0=B.word.xL i) (hbR0 : ∀ i,b.toDrive.right B.word i 0=B.word.xR i)
    {ι : Type} {F : Filter ι} {v : ι → ℂ} {x : ℝ}
    (hx : x∈Ioo N.outer.l N.outer.r) (hxA : A.wall x≠0) (hxB : B.wall x≠0)
    (hclearA : (A.wall x:ℂ)∉closure (fwdHull (fun r : ℝ => a.W r.toNNReal) s))
    (hclearB : (B.wall x:ℂ)∉closure (fwdHull (fun r : ℝ => b.W r.toNNReal) t))
    (hv : Tendsto v F (𝓝[points N.outer.inside] (x:ℂ)))
    (hva : Tendsto (localCoord A.embed ∘ v) F (𝓝[H] (A.wall x:ℂ)))
    (hvb : Tendsto (localCoord B.embed ∘ v) F (𝓝[H] (B.wall x:ℂ))) :
    let m := fun z => closedLaunchMean q A a s (v z)-closedLaunchMean q B b t (v z)
    (∃ C : ℝ, ∀ᶠ z in F, |m z|≤C) ∧
    (A.wall x∉A.word.marks → Tendsto m F (𝓝 0)) := by
  intro m
  let Wa := fun r : ℝ => a.W r.toNNReal
  let Wb := fun r : ℝ => b.W r.toNNReal
  have hWa : Continuous Wa := haw.comp continuous_real_toNNReal
  have hWb : Continuous Wb := hbw.comp continuous_real_toNNReal
  have hWa0 : Wa 0=0 := by simpa [Wa] using ha0
  have hWb0 : Wb 0=0 := by simpa [Wb] using hb0
  obtain ⟨u,hu⟩ := Aux10.exists_isForwardSol_of_notMem_closure hWa hWa0 s.coe_nonneg hxA hclearA
  obtain ⟨w,hw⟩ := Aux10.exists_isForwardSol_of_notMem_closure hWb hWb0 t.coe_nonneg hxB hclearB
  obtain ⟨hmarks,⟨l,hla,hlb⟩,hheights⟩ := hm x hx
  have harg : Tendsto (fun z => A.arg (v z)-B.arg (v z)) F (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self] using (hla.comp hv).sub (hlb.comp hv)
  have hloga := (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hWa s.coe_nonneg hu).comp hva
  have hlogb := (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hWb t.coe_nonneg hw).comp hvb
  have hwind : Tendsto (fun z => chi q*((logDerivFwd Wa s (localCoord A.embed (v z))).im+A.arg (v z)-
      ((logDerivFwd Wb t (localCoord B.embed (v z))).im+B.arg (v z)))) F (𝓝 0) := by
    have h := ((hloga.sub hlogb).add harg).const_mul (chi q)
    simp only [Function.comp_apply,sub_self,add_zero,mul_zero] at h
    exact h.congr fun z => by ring
  obtain ⟨CA,hCA⟩ := (mean_ext (a.reword A.word s) q).2.1
  obtain ⟨CB,hCB⟩ := (mean_ext (b.reword B.word t) q).2.1
  have hneara : ∀ᶠ z in F, localCoord A.embed (v z)∈H\fwdHull Wa s := by
    filter_upwards [(tendsto_nhdsWithin_iff.1 hva).2,(tendsto_nhdsWithin_iff.1 hva).1.eventually (isClosed_closure.isOpen_compl.mem_nhds hclearA)] with z hz hc
    exact ⟨hz,fun h => hc (subset_closure h)⟩
  have hnearb : ∀ᶠ z in F, localCoord B.embed (v z)∈H\fwdHull Wb t := by
    filter_upwards [(tendsto_nhdsWithin_iff.1 hvb).2,(tendsto_nhdsWithin_iff.1 hvb).1.eventually (isClosed_closure.isOpen_compl.mem_nhds hclearB)] with z hz hc
    exact ⟨hz,fun h => hc (subset_closure h)⟩
  have hsmall : ∀ᶠ z in F, |chi q*((logDerivFwd Wa s (localCoord A.embed (v z))).im+A.arg (v z)-
      ((logDerivFwd Wb t (localCoord B.embed (v z))).im+B.arg (v z)))|<1 := by
    have h := hwind.abs
    rw [abs_zero] at h
    exact h.eventually (Iio_mem_nhds one_pos)
  refine ⟨⟨CA+CB+1,?_⟩,?_⟩
  · filter_upwards [hneara,hnearb,hsmall] with z hza hzb hz
    -- replace the one-sided bound with the absolute bound below
    have h1 := hCA _ (FwdHolo.mapsTo_fwdMap hWa s.coe_nonneg hza)
    have h2 := hCB _ (FwdHolo.mapsTo_fwdMap hWb t.coe_nonneg hzb)
    change |((a.reword A.word s).mean q (fwdMap Wa s (localCoord A.embed (v z)))-chi q*((logDerivFwd Wa s (localCoord A.embed (v z))).im+A.arg (v z)))-
      ((b.reword B.word t).mean q (fwdMap Wb t (localCoord B.embed (v z)))-chi q*((logDerivFwd Wb t (localCoord B.embed (v z))).im+B.arg (v z)))|≤_
    rw [sub_sub_sub_comm,←mul_sub]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) hz.le)
  · intro hmarkA
    have hmarkB : B.wall x∉B.word.marks := fun h => hmarkA (hmarks.mpr h)
    have hma := (surviving_real_mean_limit q a A.word hs haw ha0 haLc haRc haL haR haL0 haR0 hmarkA hu).comp hva
    have hmb := (surviving_real_mean_limit q b B.word ht hbw hb0 hbLc hbRc hbL hbR hbL0 hbR0 hmarkB hw).comp hvb
    have h := (hma.sub hmb).sub (harg.const_mul (chi q))
    rw [hheights hmarkA,sub_self,mul_zero,sub_zero] at h
    exact h.congr fun z => by unfold m closedLaunchMean; dsimp [Function.comp_def,Wa,Wb]; ring

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.exterior_pair_mean_comparison
