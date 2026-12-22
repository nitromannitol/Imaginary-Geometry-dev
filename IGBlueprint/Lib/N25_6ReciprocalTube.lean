import IGBlueprint.Lib.N25_6ReciprocalCrosscut

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA N21_3
open InteractingSLE.WangWu (jordanIn)

/-- The actual reciprocal crossing is contained in one genuine Jordan
tube avoiding zero. Its original-circle and receiving-line collars
are retained, while every interior point lies in the physical upper
half-plane and in the original exterior chart. -/
theorem reciprocal_tube {e : PlaneRay} {s a : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hFront : ∀ z∈e.trace s,a<z.im)
    {η : ℝ→ℂ} {p : ℂ} (hp : ‖p‖=1)
    (hηc : ContinuousOn η (Icc 0 1)) (hηi : InjOn η (Icc 0 1))
    (hηExt : MapsTo η (Ioc 0 1) (e.exterior s))
    (hηH : ∀ t∈Ioo 0 1,a<(η t).im) (hη₁ : (η 1).im=a)
    (hLaunch : Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 p)) :
    let γ : ℝ→ℂ := fun t=>if t=0 then p else e.jCoord s (η t)
    let J₀ := fun z=> -p*cayley z
    let J₁ := fun z=>e.jCoord s (η 1+z)
    ∃ v : ℂ→ℂ,ContinuousOn v (closedBall 0 1)∧InjOn v (closedBall 0 1)∧
      v (-1)=p∧v 1=e.jCoord s (η 1)∧IsOpen (v '' ball 0 1)∧
      v '' closedBall 0 1⊆closedBall 0 1\{0}∧
      (∀ w∈v '' ball 0 1,w∈puncDisc∧a<(chart (e.inv s) w).im)∧
      γ '' Ioo (0:ℝ) 1⊆v '' ball 0 1∧
      v '' ball 0 1=jordanIn (v '' sphere 0 1)∧
      (∃ d>0,J₀ '' (ball (0:ℂ) d∩H)⊆v '' ball 0 1)∧
      (∃ d>0,J₁ '' (ball (0:ℂ) d∩H)⊆v '' ball 0 1) := by
  intro γ J₀ J₁
  obtain ⟨A,hAc,hAn,hAD,hA0,hA⟩:=reciprocal_obstacle hf (lowerHemisphere_compact a)
    (lowerHemisphere_connected a) (lowerHemisphere_exterior hFront) (pole_mem_lowerHemisphere a)
  let B:=(ball (0:ℂ) 1)ᶜ
  obtain ⟨hBc,hBunb⟩:=unit_outer_obstacle
  obtain ⟨hγc,hγi,hγ₀,hγ₁,hγB,hγA,hγint,hγ0free⟩:=
    reciprocal_crosscut hf hp hηc hηi hηExt hηH hη₁ hLaunch hA
  have hK : IsCompact (γ '' Icc (0:ℝ) 1):=isCompact_Icc.image_of_continuousOn hγc
  have hBn : (B\γ '' Icc (0:ℝ) 1).Nonempty := by
    by_contra! h
    exact hBunb (hK.isBounded.subset (fun z hz=>by
      by_contra hn;exact Set.eq_empty_iff_forall_notMem.1 h z ⟨hz,hn⟩))
  obtain ⟨S,U,hSc,hSconn,hSdis,_,_,hUeq,hUo,hUc,hUsc,hγU,hUcomponent⟩:=
    exists_slit_tube_component isOpen_ball.isClosed_compl hAc.isClosed hBc hAn
      (Or.inl hBunb) hγc hγi hγB hγA hγint hBn ⟨0,hA0,hγ0free⟩
  have hUs : U⊆(B∪A∪S)ᶜ := by rw [hUeq];exact connectedComponentIn_subset _ _
  have hUD : U⊆ball (0:ℂ) 1 := by
    intro w hw
    by_contra hn;exact hUs hw (Or.inl (Or.inl hn))
  have hUA : Disjoint U A := Set.disjoint_left.2 fun w hw hA'=>hUs hw (Or.inl (Or.inr hA'))
  have hU0 : (0:ℂ)∉U := fun h=>Set.disjoint_left.1 hUA h hA0
  have hUne : U≠univ := fun h=>hU0 (h ▸ mem_univ _)
  let P₀:=fun w=>cayleyInv ((-p)⁻¹*w)
  let P₁:=fun w=>chart (e.inv s) w-η 1
  obtain ⟨r₀,hr₀,hJd₀,hJi₀,hJ₀,hJm₀,hJb₀,hPl₀,hJl₀,hPmap₀,hPc₀,hP₀⟩:=
    circle_slit_collar hAc hAD hp
  obtain ⟨r₁,hr₁,hJd₁,hJi₁,hJ₁,hJm₁,hJb₁,hPl₁,hJl₁,hPc₁,hP₁⟩:=
    receiver_slit_collar hf hη₁ (hηExt (by norm_num)) hA
  have hPγ₀ : ∀ t∈Ioo 0 1,P₀ (γ t)∈H := fun t ht=>hPmap₀ (hUD (hγU ⟨t,ht,rfl⟩))
  have hRead (t : ℝ) (ht : t∈Ioo 0 1) :
      chart (e.inv s) (γ t)=η t := by
    have ht' : t∈Ioc (0:ℝ) 1:=⟨ht.1,ht.2.le⟩
    change chart (e.inv s) (if t=0 then p else e.jCoord s (η t))=η t
    rw [if_neg ht.1.ne',chart_jCoord hf (hηExt ht')]
  have hPγ₁ : ∀ t∈Ioo 0 1,P₁ (γ t)∈H := by
    intro t ht;change 0<(chart (e.inv s) (γ t)-η 1).im
    rw [hRead t ht,sub_im,hη₁];exact sub_pos.2 (hηH t ht)
  have hJp₀ : ∀ w∈U,J₀ (P₀ w)=w := fun w hw=>hJl₀ w (hUD hw)
  have hJp₁ : ∀ w∈U,J₁ (P₁ w)=w := fun w hw=>hJl₁ w
    ⟨hUD hw,fun h=>hU0 (h ▸ hw)⟩
  have hTγ₀ : Tendsto γ (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 p) := by
    rw [←hγ₀];exact (hγc 0 (by norm_num)).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hTγ₁ : Tendsto γ (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (e.jCoord s (η 1))) := by
    rw [←hγ₁];exact (hγc 1 (by norm_num)).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hT₀ : Tendsto (P₀∘γ) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 0):=
    hP₀ ▸ hPc₀.tendsto.comp hTγ₀
  have hT₁ : Tendsto (P₁∘γ) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0):=
    hP₁ ▸ hPc₁.tendsto.comp hTγ₁
  have hJm₀' : MapsTo J₀ (ball 0 r₀∩H) (B∪A)ᶜ :=
    fun z hz h=>h.elim (fun h=>h (hJm₀ hz).1) (hJm₀ hz).2
  have hJm₁' : MapsTo J₁ (ball 0 r₁∩H) (B∪A)ᶜ :=
    fun z hz h=>h.elim (fun h=>h (hJm₁ hz).1) (hJm₁ hz).2
  obtain ⟨d₀,hd₀,hdr₀,hJU₀⟩:=protected_slit_collar hr₀
    (show (0:ℝ)∈Icc 0 1 by norm_num) (hJ₀.trans hγ₀.symm) hJd₀.continuousOn hJm₀'
    hSc.isClosed hSdis hUcomponent hT₀ hPγ₀ (fun u hu=>hJp₀ _ (hγU ⟨u,hu,rfl⟩))
  obtain ⟨d₁,hd₁,hdr₁,hJU₁⟩:=protected_slit_collar hr₁
    (show (1:ℝ)∈Icc 0 1 by norm_num) (hJ₁.trans hγ₁.symm) hJd₁.continuousOn hJm₁'
    hSc.isClosed hSdis hUcomponent hT₁ hPγ₁ (fun u hu=>hJp₁ _ (hγU ⟨u,hu,rfl⟩))
  have hsep : J₀ 0≠J₁ 0 := by
    rw [show J₀ 0=p from hJ₀,show J₁ 0=e.jCoord s (η 1) from hJ₁,←hγ₀,←hγ₁]
    intro h;have h':=(hγi (by norm_num) (by norm_num) h);norm_num at h'
  have hn₀ : J₀ 0≠0 := fun h=>hγ0free ⟨0,by norm_num,hγ₀.trans (hJ₀.symm.trans h)⟩
  have hn₁ : J₁ 0≠0 := fun h=>hγ0free ⟨1,by norm_num,hγ₁.trans (hJ₁.symm.trans h)⟩
  let R:=dist (J₀ 0) (J₁ 0)/3
  have hR : 0<R:=div_pos (dist_pos.2 hsep) (by norm_num)
  have hdisBall : Disjoint (ball (J₀ 0) R) (ball (J₁ 0) R):=
    ball_disjoint_ball (by dsimp [R];linarith [dist_nonneg (x:=J₀ 0) (y:=J₁ 0)])
  have hJc₀:=hJd₀.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) hr₀)
  have hJc₁:=hJd₁.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) hr₁)
  obtain ⟨l₀,hl₀,hlJ₀⟩:=Metric.eventually_nhds_iff.1
    ((hJc₀.eventually (ball_mem_nhds _ hR)).and (hJc₀.eventually_ne hn₀))
  obtain ⟨l₁,hl₁,hlJ₁⟩:=Metric.eventually_nhds_iff.1
    ((hJc₁.eventually (ball_mem_nhds _ hR)).and (hJc₁.eventually_ne hn₁))
  let k₀:=min l₀ d₀
  let k₁:=min l₁ d₁
  have hk₀ : 0<k₀:=lt_min hl₀ hd₀
  have hk₁ : 0<k₁:=lt_min hl₁ hd₁
  have hks₀ : ball (0:ℂ) k₀⊆ball 0 r₀:=ball_subset_ball ((min_le_right l₀ d₀).trans hdr₀)
  have hks₁ : ball (0:ℂ) k₁⊆ball 0 r₁:=ball_subset_ball ((min_le_right l₁ d₁).trans hdr₁)
  have hJnear₀ : ∀ z∈ball (0:ℂ) k₀,J₀ z∈ball (J₀ 0) R∧J₀ z≠0 :=
    fun z hz=>hlJ₀ (ball_subset_ball (min_le_left _ _) hz)
  have hJnear₁ : ∀ z∈ball (0:ℂ) k₁,J₁ z∈ball (J₁ 0) R∧J₁ z≠0 :=
    fun z hz=>hlJ₁ (ball_subset_ball (min_le_left _ _) hz)
  have hJdis : Disjoint (J₀ '' ball 0 k₀) (J₁ '' ball 0 k₁):=
    hdisBall.mono (by rintro _ ⟨z,hz,rfl⟩;exact (hJnear₀ z hz).1)
      (by rintro _ ⟨z,hz,rfl⟩;exact (hJnear₁ z hz).1)
  obtain ⟨v,hvc,hvi,hv₀,hv₁,hvo,hvU,hvArc,hvCl,hvJ,hvCol₀,hvCol₁⟩:=
    slit_tube_assembly hUo hUc hUsc hUne hγc hγi
      (fun t ht=>hγU ⟨t,ht,rfl⟩) hk₀ hk₁ (hγ₀.trans hJ₀.symm) (hγ₁.trans hJ₁.symm)
      (hJd₀.mono hks₀) (hJd₁.mono hks₁) (hJi₀.mono hks₀) (hJi₁.mono hks₁)
      (fun z hz=>hJU₀ ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩)
      (fun z hz=>hJU₁ ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩)
      (fun z hz hzr hu=>hJb₀ z (hks₀ hz) hzr (hUD hu))
      (fun z hz hzr hu=>Set.disjoint_left.1 hUA hu (hJb₁ z (hks₁ hz) hzr))
      (fun z hz=>hPl₀ z ⟨hks₀ hz.1,hz.2⟩) (fun z hz=>hPl₁ z ⟨hks₁ hz.1,hz.2⟩)
      hJp₀ hJp₁ hPγ₀ hPγ₁ hT₀ hT₁ hJdis
  have hvClosed : v '' closedBall 0 1⊆closedBall 0 1 := by
    have hcl : v '' closedBall 0 1⊆closure (v '' ball 0 1) := by
      rw [←closure_ball (0:ℂ) one_ne_zero]
      exact (by rw [closure_ball (0:ℂ) one_ne_zero];exact hvc :
        ContinuousOn v (closure (ball 0 1))).image_closure
    exact hcl.trans (by rw [←closure_ball (0:ℂ) one_ne_zero];exact closure_mono (hvU.trans hUD))
  refine ⟨v,hvc,hvi,hv₀.trans hγ₀,hv₁.trans hγ₁,hvo,?_,?_,hvArc,hvJ,hvCol₀,hvCol₁⟩
  · intro w hw
    refine ⟨hvClosed hw,?_⟩
    rcases hvCl hw with (hu|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩
    · exact fun h=>hU0 (h ▸ hu)
    · exact (hJnear₀ z hz).2
    · exact (hJnear₁ z hz).2
  · intro w hw
    have hU:=hvU hw
    have hD : w∈puncDisc:=⟨hUD hU,fun h=>hU0 (h ▸ hU)⟩
    refine ⟨hD,?_⟩
    by_contra! h
    exact Set.disjoint_left.1 hUA hU ((hA w hD.1).2 (by
      rw [chart_spec hf hD,pt_mem_lowerHemisphere];exact h))

end IGBlueprint.Lib.N25_6
