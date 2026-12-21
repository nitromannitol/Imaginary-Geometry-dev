import IGBlueprint.Lib.N3_2CombinedRetargetClock
import IGBlueprint.Lib.N3_2ZhanGapLaunch
import InteractingSLE.Spec.Zhan.TargetChangeProcessClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.Zhan.Retarget

/-- The actual positive-time mark velocity, with its integrable
entrance singularity, gives the integrated mark equation all the
way down to zero. -/
theorem integrated_mark_of_positive_derivative {V g : ℝ→ℝ} {T : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hg : IntervalIntegrable g volume 0 T)
    (hd : ∀ t∈Ioc 0 T,HasDerivWithinAt V (g t) (Icc 0 T) t) :
    ∀ t∈Icc 0 T,V t=V 0+∫ s in (0:ℝ)..t,g s := by
  intro t ht
  have hI : uIcc 0 t⊆uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)];exact Icc_subset_Icc_right ht.2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hV.mono (Icc_subset_Icc_right ht.2)) (fun u hu=>
      (hd u ⟨hu.1,hu.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
    (hg.mono_set hI)
  rw [hFTC];ring

/-- Change the complete actual own-time integrated drift and force
record to its strictly increasing physical capacity clock. This
is the exact two-gap launch, including the singular seed integral. -/
theorem intermediate_gap_of_capacity_clock {k ρ T : ℝ} {v A B C β : ℝ→ℝ}
    (hv : IsRate v T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) (hC : ContinuousOn C (Icc 0 T))
    (hA0 : A 0=0) (hB0 : B 0=0) (hC0 : 0<C 0)
    (hsep : ∀ s∈Ioc 0 T,A s<B s ∧ B s<C s)
    (hWi : IntervalIntegrable (fun s=>v s*intermediateJ k ρ (B s-A s) (C s-A s)) volume 0 T)
    (hBi : IntervalIntegrable (fun s=>v s*((B s-A s)⁻¹)) volume 0 T)
    (hCi : IntervalIntegrable (fun s=>v s*((C s-A s)⁻¹)) volume 0 T)
    (hWe : ∀ t∈Icc 0 T,A t=Real.sqrt k*β (clk v t)+
      ∫ s in (0:ℝ)..t,v s*intermediateJ k ρ (B s-A s) (C s-A s))
    (hBe : ∀ t∈Icc 0 T,B t=B 0+∫ s in (0:ℝ)..t,v s*(2/(B s-A s)))
    (hCe : ∀ t∈Icc 0 T,C t=C 0+∫ s in (0:ℝ)..t,v s*(2/(C s-A s))) :
    let U := clk v T
    let X := fun t=>B (invClk v t)-A (invClk v t)
    let D := fun t=>C (invClk v t)-B (invClk v t)
    IntermediateGapOn k ρ U β X D := by
  intro U X D
  have hU : 0≤U := hv.clk_nonneg ⟨hv.nonneg,le_rfl⟩
  have hMaps : MapsTo (invClk v) (Icc 0 U) (Icc 0 T) := fun _ hu=>hv.invClk_mem hu
  have hi₀ : invClk v 0=0 := by rw [←clk_zero v,hv.invClk_clk ⟨le_rfl,hv.nonneg⟩]
  have hpos (t : ℝ) (ht : t∈Ioc 0 U) : invClk v t∈Ioc 0 T := by
    have hi := hMaps (Ioc_subset_Icc_self ht)
    refine ⟨lt_of_le_of_ne hi.1 (fun h=>?_ ),hi.2⟩
    have he := hv.clk_invClk (Ioc_subset_Icc_self ht)
    rw [←h,clk_zero] at he
    exact ht.1.ne' he.symm
  let f s := 2/(B s-A s)-intermediateJ k ρ (B s-A s) (C s-A s)
  let g s := 2/(C s-A s)-2/(B s-A s)
  let F t := 2/(X t)-intermediateJ k ρ (X t) (X t+D t)
  let G t := -2*D t/(X t*(X t+D t))
  have hF (s : ℝ) (hs : s∈Icc 0 T) : F (clk v s)=f s := by
    dsimp only [F,f,X,D]
    rw [hv.invClk_clk hs]
    congr 2 <;> ring
  have hG (s : ℝ) (hs : s∈Ioc 0 T) : G (clk v s)=g s := by
    dsimp only [G,g,X,D]
    rw [hv.invClk_clk (Ioc_subset_Icc_self hs)]
    have hh := hsep s hs
    have h₁ : B s-A s≠0 := sub_ne_zero.2 hh.1.ne'
    have h₂ : C s-A s≠0 := sub_ne_zero.2 (hh.1.trans hh.2).ne'
    rw [show B s-A s+(C s-B s)=C s-A s by ring]
    field_simp [h₁,h₂];ring
  have hiB : IntervalIntegrable (fun s=>v s*(2/(B s-A s))) volume 0 T := by
    apply (hBi.const_mul 2).congr;intro s hs;ring
  have hiC : IntervalIntegrable (fun s=>v s*(2/(C s-A s))) volume 0 T := by
    apply (hCi.const_mul 2).congr;intro s hs;ring
  have hfi : IntervalIntegrable (fun s=>v s*f s) volume 0 T := by
    apply (hiB.sub hWi).congr;intro s hs;dsimp [f];ring
  have hgi : IntervalIntegrable (fun s=>v s*g s) volume 0 T := by
    apply (hiC.sub hiB).congr;intro s hs;dsimp [g];ring
  have hFi : IntervalIntegrable F volume 0 U := hv.intervalIntegrable_clk_iff F |>.2
    (hfi.congr fun s hs=>by rw [hF s (by rw [uIoc_of_le hv.nonneg] at hs;exact Ioc_subset_Icc_self hs)])
  have hGi : IntervalIntegrable G volume 0 U := hv.intervalIntegrable_clk_iff G |>.2
    (hgi.congr fun s hs=>by rw [hG s (by rwa [uIoc_of_le hv.nonneg] at hs)])
  have hiX : X 0=0 := by simp [X,hi₀,hA0,hB0]
  have hiD : D 0=C 0 := by simp [D,hi₀,hB0]
  have hXpos (t : ℝ) (ht : t∈Ioc 0 U) : 0<X t := sub_pos.2 (hsep _ (hpos t ht)).1
  have hDpos (t : ℝ) (ht : t∈Ioc 0 U) : 0<D t := sub_pos.2 (hsep _ (hpos t ht)).2
  refine ⟨(hB.sub hA).comp hv.continuousOn_invClk hMaps,(hC.sub hB).comp hv.continuousOn_invClk hMaps,
    ?_,?_,hXpos,hFi,hGi,?_,?_⟩
  · intro t ht;rcases ht.1.eq_or_lt with he|he
    · rw [←he,hiX]
    · exact (hXpos t ⟨he,ht.2⟩).le
  · intro t ht;rcases ht.1.eq_or_lt with he|he
    · rw [←he,hiD];exact hC0
    · exact hDpos t ⟨he,ht.2⟩
  · intro t ht
    let s := invClk v t
    have hs : s∈Icc 0 T := hMaps ht
    have hclk : clk v s=t := hv.clk_invClk ht
    have hsub : uIcc 0 s⊆uIcc 0 T := by rw [uIcc_of_le hs.1,uIcc_of_le hv.nonneg];exact Icc_subset_Icc_right hs.2
    have hb := hBe s hs
    have ha := hWe s hs
    rw [hclk] at ha
    have he := (hv.mono hs.1 hs.2).integral_clk_eq F
    rw [hclk] at he
    have hE : ∫ u in (0:ℝ)..s,v u*F (clk v u)=∫ u in (0:ℝ)..s,v u*f u := by
      apply intervalIntegral.integral_congr;intro u hu;rw [hF u (by rw [uIcc_of_le hs.1] at hu;exact ⟨hu.1,hu.2.trans hs.2⟩)]
    rw [hE] at he
    dsimp [f] at he
    rw [show (fun u=>v u*(2/(B u-A u)-intermediateJ k ρ (B u-A u) (C u-A u)))=
      (fun u=>v u*(2/(B u-A u)) -v u*intermediateJ k ρ (B u-A u) (C u-A u)) from funext fun _=>by ring,
      intervalIntegral.integral_sub (hiB.mono_set hsub) (hWi.mono_set hsub)] at he
    change B s-A s=X 0-Real.sqrt k*β t+∫ u in (0:ℝ)..t,F u
    rw [hb,ha,hiX,hB0,he];ring
  · intro t ht
    let s := invClk v t
    have hs : s∈Icc 0 T := hMaps ht
    have hclk : clk v s=t := hv.clk_invClk ht
    have hsub : uIcc 0 s⊆uIcc 0 T := by rw [uIcc_of_le hs.1,uIcc_of_le hv.nonneg];exact Icc_subset_Icc_right hs.2
    have he := (hv.mono hs.1 hs.2).integral_clk_eq G
    rw [hclk] at he
    have hE : ∫ u in (0:ℝ)..s,v u*G (clk v u)=∫ u in (0:ℝ)..s,v u*g u := by
      apply intervalIntegral.integral_congr_ae
      exact ae_of_all _ fun u hu=>by
        rw [uIoc_of_le hs.1] at hu
        rw [hG u ⟨hu.1,hu.2.trans hs.2⟩]
    rw [hE] at he
    dsimp [g] at he
    rw [show (fun u=>v u*(2/(C u-A u)-2/(B u-A u)))=
      (fun u=>v u*(2/(C u-A u))-v u*(2/(B u-A u))) from funext fun _=>by ring,
      intervalIntegral.integral_sub (hiC.mono_set hsub) (hiB.mono_set hsub)] at he
    change C s-B s=D 0+∫ u in (0:ℝ)..t,G u
    rw [hCe s hs,hBe s hs,hiD,hB0,he];ring

end IGBlueprint.Lib.N3_2
