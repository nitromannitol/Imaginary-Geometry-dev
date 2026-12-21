import IGBlueprint.Lib.N4_1LaunchPhysicalTransition
import IGBlueprint.Lib.N4_1PairedPhysicalFill
import IGBlueprint.Lib.N4_1ActiveImageBuffer

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

/-- The transition between launch coordinates preserves the lost bank
in a neighborhood of every real contact of the buffered observation. -/
theorem launch_transition_preserves_bank {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N)
    {K₁ K₂ : Set ℂ} (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈K₁ ↔ localCoord B.embed z∈K₂)
    {F : ℂ → ℂ} (hFc : ContinuousOn F Hbar)
    (hFlost : ∀ t : ℝ, F t∉H\K₁)
    {x : ℝ} (hx : F x∈closure (localCoord A.embed '' points N.middle.inside))
    {r : ℝ} (hr : 0<r)
    (hball : MapsTo F (ball (x:ℂ) r∩H) (localCoord A.embed '' points N.outer.inside)) :
    let K := closure (points N.outer.inside)
    let i := Function.invFunOn (localCoord A.embed) K
    let j := localCoord B.embed ∘ i
    ∃ ε>0, ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) ε → j (F t)∉H\K₂ := by
  intro K i j
  let f := localCoord A.embed
  let g := localCoord B.embed
  let P := f '' points N.outer.inside
  let U := f '' points N.middle.inside
  obtain ⟨hic,hiK,hleft,hright,_,_,_⟩ := launch_physical_transition hn ha hb
  change ∀ z∈K, i (f z)=z at hleft
  change ∀ y∈f '' K, f (i y)=y at hright
  obtain ⟨_,_,_,_,_,_,_,_,hclU,hclP,_,_⟩ := launch_coordinate_buffers hn ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hrealB,_⟩ := launch_coordinate_buffers hn hb
  have hsub : closure (points N.middle.inside)⊆K := closure_mono (middle_subset_outer hn)
  have hFcl : MapsTo F (ball (x:ℂ) r∩Hbar) (f '' K) := by
    intro z hz
    have hzc : z∈closure H := closure_H.symm ▸ hz.2
    haveI : NeBot (𝓝[H] z) := mem_closure_iff_nhdsWithin_neBot.1 hzc
    have hf : Tendsto F (𝓝[H] z) (𝓝 (F z)) :=
      (hFc z hz.2).mono QuantumZipper.H_subset_Hbar
    have hnear : ∀ᶠ v in 𝓝[H] z, F v∈P := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.1),self_mem_nhdsWithin] with v hv hH
      exact hball ⟨hv,hH⟩
    exact hclP ▸ mem_closure_of_tendsto hf hnear
  have hFx : i (F x)∈closure (points N.middle.inside) := by
    rw [hclU] at hx
    rcases hx with ⟨v,hv,he⟩
    have he' : f v=F x := he
    rw [←he',hleft v (hsub hv)]
    exact hv
  have hxedge : pt (i (F x))∉N.outer.edge.trace := by
    have hp : pt (i (F x))∈closure (onSphere N.middle.inside) :=
      map_mem_closure (f:=pt) OnePoint.continuous_coe hFx (mapsTo_image _ _)
    exact Set.disjoint_left.1 hn.2.2.2.2.2.2.2 hp
  have heOpen : IsOpen {z : ℂ | pt z∉N.outer.edge.trace} :=
    ((isCompact_trace N.outer.edge).isClosed.preimage OnePoint.continuous_coe).isOpen_compl
  have hcomp : ContinuousOn (i ∘ F) (ball (x:ℂ) r∩Hbar) :=
    hic.comp (hFc.mono inter_subset_right) hFcl
  have hxb : (x:ℂ)∈ball (x:ℂ) r∩Hbar := ⟨mem_ball_self hr,by simp [Hbar]⟩
  have hnear := hcomp _ hxb (heOpen.mem_nhds hxedge)
  obtain ⟨ε,hε,havoid⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  refine ⟨min ε r,lt_min hε hr,?_⟩
  intro t ht
  have ht₁ : (t:ℂ)∈ball (x:ℂ) ε := ball_subset_ball (min_le_left _ _) ht
  have ht₂ : (t:ℂ)∈ball (x:ℂ) r∩Hbar :=
    ⟨ball_subset_ball (min_le_right _ _) ht,by simp [Hbar]⟩
  have hv := hiK (hFcl ht₂)
  have he : pt (i (F t))∉N.outer.edge.trace := havoid ⟨ht₁,ht₂⟩
  rcases outer_closed_off_edge hn hv he with h0|hO
  · intro h
    exact (ne_of_gt (show 0<(j (F t)).im from h.1)) (hrealB _ hv h0)
  · have hfH : F t∈H := by
      rw [←hright _ (hFcl ht₂)]
      exact (embed_pt ha hO).2
    have hk : f (i (F t))∈K₁ := by
      rw [hright _ (hFcl ht₂)]
      by_contra h
      exact hFlost t ⟨hfH,h⟩
    have hk' := (hfill _ hv).1 hk
    exact fun h => h.2 hk'

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_transition_preserves_bank
