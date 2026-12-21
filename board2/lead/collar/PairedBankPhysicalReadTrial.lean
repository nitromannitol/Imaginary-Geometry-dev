import IGBlueprint.Lib.N4_1LaunchPhysicalTransition
import IGBlueprint.Lib.N4_1LaunchActiveWindows

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

/-- On a small real halfball of the buffered centered observation,
both closed inverse maps approach the same physical point. -/
theorem paired_bank_physical_read {N : Nest} {A B : Launch} (hn : N.valid) (ha : A.valid N) (hb : B.valid N)
    {K₁ K₂ : Set ℂ} {F₁ F₂ G₁ G₂ : ℂ → ℂ} {O S : Window} {J : ℂ → ℂ}
    (hF₁ : IsConformalBijection F₁ H (H\K₁)) (hF₁c : ContinuousOn F₁ Hbar)
    (hF₂c : ContinuousOn F₂ Hbar) (hG₁ : IsConformalBijection G₁ (H\K₁) H)
    (hFG₁ : ∀ z∈H\K₁,F₁ (G₁ z)=z) (hFG₂ : ∀ z∈H\K₂,F₂ (G₂ z)=z)
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈K₁ ↔ localCoord B.embed z∈K₂)
    (hO : points O=H∩F₁ ⁻¹' (localCoord A.embed '' points N.outer.inside))
    (hS : points S=H∩F₁ ⁻¹' (localCoord A.embed '' points N.middle.inside))
    (hJH : MapsTo J (points O) H) (hflat : FlatAt O S J)
    (hJ : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\K₁ →
      J (G₁ (localCoord A.embed z))=G₂ (localCoord B.embed z)) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let v := i ∘ F₁
    ∀ x : ℝ, (x:ℂ)∈closure (points S) → ∃ ε>0, ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) ε →
      v t∈closure (points N.outer.inside) ∧ pt (v t)∉N.outer.edge.trace ∧
      f (v t)=F₁ t ∧ (J t).im=0 ∧ g (v t)=F₂ (J t) ∧
      Tendsto v (𝓝[H] (t:ℂ)) (𝓝[points N.outer.inside] (v t)) ∧
      Tendsto (f ∘ v) (𝓝[H] (t:ℂ)) (𝓝[H] (f (v t))) ∧
      Tendsto (g ∘ v) (𝓝[H] (t:ℂ)) (𝓝[H] (g (v t))) ∧
      Tendsto J (𝓝[H] (t:ℂ)) (𝓝[H] (J t)) := by
  intro f g i v x hx
  let U := points N.outer.inside
  let K := closure U
  let P := f '' U
  obtain ⟨hic,hiK,hleft,hright,_,_,_⟩ := launch_physical_transition hn ha hb
  change ∀ z∈K, i (f z)=z at hleft
  change ∀ y∈f '' K, f (i y)=y at hright
  obtain ⟨hfc,hfi⟩ := launch_closed_outer_coordinate ha
  obtain ⟨hgc,hgi⟩ := launch_closed_outer_coordinate hb
  obtain ⟨_,_,_,_,_,_,_,_,hclU,hclP,_,_⟩ := launch_coordinate_buffers hn ha
  have hclS : closure (points S)⊆Hbar := closure_minimal
    (fun z hz => QuantumZipper.H_subset_Hbar (hS ▸ hz).1) QuantumZipper.isClosed_Hbar
  have hFx : F₁ x∈closure (f '' points N.middle.inside) :=
    (show MapsTo F₁ (points S) (f '' points N.middle.inside) from fun z hz => (hS ▸ hz).2).closure_of_continuousOn
      (hF₁c.mono hclS) hx
  have hvx : v x∈closure (points N.middle.inside) := by
    rw [hclU] at hFx
    obtain ⟨z,hz,he⟩ := hFx
    change i (F₁ x)∈closure (points N.middle.inside)
    have he' : f z=F₁ x := he
    rw [←he',hleft z (closure_mono (middle_subset_outer hn) hz)]
    exact hz
  have hxedge : pt (v x)∉N.outer.edge.trace := by
    have hp : pt (v x)∈closure (onSphere N.middle.inside) :=
      map_mem_closure (f:=pt) OnePoint.continuous_coe hvx (mapsTo_image _ _)
    exact Set.disjoint_left.1 hn.2.2.2.2.2.2.2 hp
  obtain ⟨r,hr,hball,hJc,hJreal,hJi⟩ := hflat x hx
  have hFcl : MapsTo F₁ (ball (x:ℂ) r∩Hbar) (f '' K) := by
    intro z hz
    have hzc : z∈closure H := closure_H.symm ▸ hz.2
    haveI : NeBot (𝓝[H] z) := mem_closure_iff_nhdsWithin_neBot.1 hzc
    have hf : Tendsto F₁ (𝓝[H] z) (𝓝 (F₁ z)) := (hF₁c z hz.2).mono QuantumZipper.H_subset_Hbar
    have hnear : ∀ᶠ y in 𝓝[H] z, F₁ y∈P := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.1),self_mem_nhdsWithin] with y hy hH
      exact (hO ▸ hball ⟨hy,hH⟩).2
    exact hclP ▸ mem_closure_of_tendsto hf hnear
  have hvc : ContinuousOn v (ball (x:ℂ) r∩Hbar) :=
    hic.comp (hF₁c.mono inter_subset_right) hFcl
  have heOpen : IsOpen {z : ℂ | pt z∉N.outer.edge.trace} :=
    ((isCompact_trace N.outer.edge).isClosed.preimage OnePoint.continuous_coe).isOpen_compl
  have hxb : (x:ℂ)∈ball (x:ℂ) r∩Hbar := ⟨mem_ball_self hr,by simp [Hbar]⟩
  obtain ⟨ρ,hρ,havoid⟩ := Metric.mem_nhdsWithin_iff.1 (hvc _ hxb (heOpen.mem_nhds hxedge))
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  intro t ht
  have htB : (t:ℂ)∈ball (x:ℂ) r := ball_subset_ball (min_le_left _ _) ht
  have htHB : (t:ℂ)∈ball (x:ℂ) r∩Hbar := ⟨htB,by simp [Hbar]⟩
  have htFc := hFcl htHB
  have hvK : v t∈K := hiK htFc
  have hvr : f (v t)=F₁ t := hright _ htFc
  have hvEdge : pt (v t)∉N.outer.edge.trace := havoid ⟨ball_subset_ball (min_le_right _ _) ht,htHB⟩
  have hj0 : (J t).im=0 := hJreal _ htB (ofReal_im t)
  have hnear : ∀ᶠ z in 𝓝[H] (t:ℂ), z∈points O := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds htB),self_mem_nhdsWithin] with z hz hH
    exact hball ⟨hz,hH⟩
  have hvnear : ∀ᶠ z in 𝓝[H] (t:ℂ), v z∈U ∧ f (v z)∈H\K₁ ∧ g (v z)∈H\K₂ ∧ G₁ (f (v z))=z := by
    filter_upwards [hnear] with z hz
    have hzH := (hO ▸ hz).1
    obtain ⟨y,hy,he⟩ := (hO ▸ hz).2
    have he' : f y=F₁ z := he
    have hv : v z=y := by change i (F₁ z)=y; rw [←he']; exact hleft _ (subset_closure hy)
    have hfa : f y∈H\K₁ := by rw [he']; exact hF₁.2.mapsTo hzH
    have hga : g y∈H\K₂ := ⟨(embed_pt hb hy).2,fun h => hfa.2 ((hfill y (subset_closure hy)).2 h)⟩
    have hg₁ : G₁ (f y)=z := hF₁.2.injOn (hG₁.2.mapsTo hfa) hzH
      (by rw [hFG₁ _ hfa,he'])
    rw [hv]
    exact ⟨hy,hfa,hga,hg₁⟩
  have hnv : 𝓝[H] (t:ℂ)≤𝓝[ball (x:ℂ) r∩Hbar] (t:ℂ) := by
    apply nhdsWithin_le_of_mem
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds htB),self_mem_nhdsWithin] with z hz hH
    exact ⟨hz,QuantumZipper.H_subset_Hbar hH⟩
  have hvlim : Tendsto v (𝓝[H] (t:ℂ)) (𝓝[K] (v t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hvc _ htHB).tendsto.mono_left hnv,hvnear.mono fun _ h => subset_closure h.1⟩
  have hvlimU : Tendsto v (𝓝[H] (t:ℂ)) (𝓝[U] (v t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_nhdsWithin_iff.1 hvlim).1,hvnear.mono fun _ h => h.1⟩
  have hflim : Tendsto (f ∘ v) (𝓝[H] (t:ℂ)) (𝓝[H] (f (v t))) :=
    tendsto_nhdsWithin_iff.2 ⟨(hfc _ hvK).tendsto.comp hvlim,hvnear.mono fun _ h => h.2.1.1⟩
  have hglim : Tendsto (g ∘ v) (𝓝[H] (t:ℂ)) (𝓝[H] (g (v t))) :=
    tendsto_nhdsWithin_iff.2 ⟨(hgc _ hvK).tendsto.comp hvlim,hvnear.mono fun _ h => h.2.2.1.1⟩
  have hJlim : Tendsto J (𝓝[H] (t:ℂ)) (𝓝[H] (J t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hJc _ htHB).tendsto.mono_left hnv,hnear.mono fun _ hz => hJH hz⟩
  have hF₂lim := ((hF₂c (J t) (mem_Hbar_of_im_eq_zero hj0)).mono QuantumZipper.H_subset_Hbar).tendsto.comp hJlim
  have heq : F₂ ∘ J =ᶠ[𝓝[H] (t:ℂ)] g ∘ v := by
    filter_upwards [hvnear] with z hz
    change F₂ (J z)=g (v z)
    rw [←hz.2.2.2,hJ _ hz.1 hz.2.1,hFG₂ _ hz.2.2.1]
    rw [hz.2.2.2]
  have htcl : (t:ℂ)∈closure H := closure_H.symm ▸ mem_Hbar_of_im_eq_zero (ofReal_im t)
  haveI : NeBot (𝓝[H] (t:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 htcl
  exact ⟨hvK,hvEdge,hvr,hj0,tendsto_nhds_unique (tendsto_nhdsWithin_iff.1 hglim).1 (hF₂lim.congr' heq),
    hvlimU,hflim,hglim,hJlim⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.paired_bank_physical_read
