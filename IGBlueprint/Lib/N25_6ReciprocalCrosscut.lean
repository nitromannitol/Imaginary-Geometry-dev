import IGBlueprint.Lib.N25_6OuterObstacle

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE N21_3

/-- The centered physical simple tail is transported to the reciprocal
disk, including the actual marked access at launch. Its receiver
lies on the compact interior obstacle, and every open tail point
lies between the two closed boundary components. -/
theorem reciprocal_crosscut {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {a : ℝ} {η : ℝ→ℂ} {p : ℂ} (hp : ‖p‖=1)
    (hηc : ContinuousOn η (Icc 0 1)) (hηi : InjOn η (Icc 0 1))
    (hηExt : MapsTo η (Ioc 0 1) (e.exterior s))
    (hηH : ∀ t∈Ioo 0 1,a<(η t).im) (hη₁ : (η 1).im=a)
    (hLaunch : Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 p))
    {A : Set ℂ} (hA : ∀ w∈ball (0:ℂ) 1,w∈A↔e.inv s (pt w)∈lowerHemisphere a) :
    let γ : ℝ→ℂ := fun t=>if t=0 then p else e.jCoord s (η t)
    let B := (ball (0:ℂ) 1)ᶜ
    ContinuousOn γ (Icc 0 1)∧InjOn γ (Icc 0 1)∧γ 0=p∧
      γ 1=e.jCoord s (η 1)∧γ 0∈B∧γ 1∈A∧
      γ '' Ioo (0:ℝ) 1⊆(B∪A)ᶜ∧0∉γ '' Icc (0:ℝ) 1 := by
  intro γ B
  have hγ₀ : γ 0=p:=by simp [γ]
  have hγ₁ : γ 1=e.jCoord s (η 1):=by simp [γ]
  have hγInt : EqOn γ (e.jCoord s∘η) (Ioc 0 1):=fun t ht=>by simp [γ,ht.1.ne']
  have hγD : MapsTo γ (Ioc 0 1) puncDisc := by
    intro t ht;rw [hγInt ht];exact jCoord_mem hf (hηExt ht)
  have hγRead : ∀ t∈Ioc 0 1,chart (e.inv s) (γ t)=η t := by
    intro t ht;rw [hγInt ht];exact chart_jCoord hf (hηExt ht)
  have hγCont : ContinuousOn γ (Ioc 0 1):=
    ((differentiableOn_jCoord hf).continuousOn.comp (hηc.mono Ioc_subset_Icc_self) hηExt).congr hγInt
  have hγC : ContinuousOn γ (Icc 0 1) := by
    intro t ht
    by_cases ht₀ : t=0
    · subst t
      have hT : Tendsto γ (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (γ 0)) := by
        rw [hγ₀]
        exact (hLaunch.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)).congr'
          hγInt.eventuallyEq_nhdsWithin.symm
      have hset : Icc (0:ℝ) 1=Ioc 0 1∪{0}:=by
        rw [union_singleton,Ioc_insert_left (zero_le_one' ℝ)]
      rw [ContinuousWithinAt,hset,nhdsWithin_union]
      exact tendsto_sup.2 ⟨hT,by rw [nhdsWithin_singleton];exact tendsto_pure_nhds γ 0⟩
    · have ht' : t∈Ioc (0:ℝ) 1:=⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),ht.2⟩
      have he : 𝓝[Icc (0:ℝ) 1] t=𝓝[Ioc (0:ℝ) 1] t := by
        rw [show Ioc (0:ℝ) 1=Ioi 0∩Icc 0 1 by ext u;simp;grind,
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht'.1))]
      rw [ContinuousWithinAt,he]
      exact hγCont t ht'
  have hγi : InjOn γ (Icc 0 1) := by
    intro t ht u hu he
    rcases eq_or_lt_of_le ht.1 with rfl|ht' <;> rcases eq_or_lt_of_le hu.1 with rfl|hu'
    · rfl
    · have h:=mem_ball_zero_iff.1 (hγD ⟨hu',hu.2⟩).1
      rw [←he,hγ₀,hp] at h;exact (lt_irrefl _ h).elim
    · have h:=mem_ball_zero_iff.1 (hγD ⟨ht',ht.2⟩).1
      rw [he,hγ₀,hp] at h;exact (lt_irrefl _ h).elim
    · apply hηi ht hu
      rw [←hγRead t ⟨ht',ht.2⟩,←hγRead u ⟨hu',hu.2⟩,he]
  have hspec : ∀ t∈Ioc 0 1,e.inv s (pt (γ t))=pt (η t) := by
    intro t ht
    rw [chart_spec hf (hγD ht),hγRead t ht]
  refine ⟨hγC,hγi,hγ₀,hγ₁,?_,?_,?_,?_⟩
  · rw [hγ₀];change p∉ball (0:ℂ) 1;rw [mem_ball_zero_iff,hp];exact lt_irrefl _
  · rw [hA _ (hγD (by norm_num)).1,hspec 1 (by norm_num),pt_mem_lowerHemisphere,hη₁]
  · rintro _ ⟨t,ht,rfl⟩ h
    have ht' : t∈Ioc (0:ℝ) 1:=⟨ht.1,ht.2.le⟩
    rcases h with h|h
    · exact h (hγD ht').1
    · rw [hA _ (hγD ht').1,hspec t ht',pt_mem_lowerHemisphere] at h
      exact (not_lt_of_ge h) (hηH t ht)
  · rintro ⟨t,ht,he⟩
    rcases eq_or_lt_of_le ht.1 with rfl|ht'
    · rw [hγ₀] at he
      have hn:=congrArg norm he
      rw [hp,norm_zero] at hn;norm_num at hn
    · exact (hγD ⟨ht',ht.2⟩).2 he

end IGBlueprint.Lib.N25_6
