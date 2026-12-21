import IGBlueprint.Lib.N4_1ActiveTransitionGeometry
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

-- Actual buffered post-record windows.
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem launch_active_windows {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N)
    {K₁ K₂ : Set ℂ} (hK₁ : K₁⊆launchClosedCap N A)
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈K₁ ↔ localCoord B.embed z∈K₂)
    {F G₁ G₂ E₂ : ℂ → ℂ}
    (hD₁ : IsOpen (H\K₁)) (hD₂ : IsOpen (H\K₂))
    (hF : IsConformalBijection F H (H\K₁)) (hFc : ContinuousOn F Hbar)
    (hFB : MapsTo F Hbar Hbar) (hFlost : ∀ t : ℝ, F t∉H\K₁)
    (hG₁ : IsConformalBijection G₁ (H\K₁) H)
    (hFG₁ : ∀ y∈H\K₁, F (G₁ y)=y)
    (hG₂ : IsConformalBijection G₂ (H\K₂) H)
    (hE₂ : IsConformalBijection E₂ H (H\K₂))
    (hEG₂ : ∀ y∈H\K₂, E₂ (G₂ y)=y)
    (hFbound : ∃ C : ℝ, ∀ z∈H, ‖F z-z‖≤C)
    (hG₂bound : ∃ C : ℝ, ∀ z∈H\K₂, ‖G₂ z-z‖≤C) :
    let f := localCoord A.embed
    let b := localCoord B.embed
    let O₀ := H∩F ⁻¹' (f '' points N.outer.inside)
    let S₀ := H∩F ⁻¹' (f '' points N.middle.inside)
    ∃ O S : Window, points O=O₀ ∧ points S=S₀ ∧ points O⊆H ∧ S≤O ∧
      IsCompact (closure (points S)) ∧ closure (points S)∩H⊆points O ∧
      (points S).Nonempty ∧ FlatAt O S id ∧
      ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (points O) ∧ InjOn J (points O) ∧
        MapsTo J (points O) H ∧ FlatAt O S J ∧
        ∀ z∈points N.outer.inside, f z∈H\K₁ →
          G₁ (f z)∈points O ∧ J (G₁ (f z))=G₂ (b z) := by
  intro f b O₀ S₀
  let P := f '' points N.outer.inside
  let U := f '' points N.middle.inside
  let K := closure (points N.outer.inside)
  let i := Function.invFunOn f K
  let j := b ∘ i
  obtain ⟨hBij,hPo,hUo,hUP,hPH,hUc,hclPU,hr,hclU,hclP,_,_⟩ := launch_coordinate_buffers hn ha
  obtain ⟨_,_,hleft,_,hjc,hji,hjBij⟩ := launch_physical_transition hn ha hb
  change ∀ z∈K, i (f z)=z at hleft
  obtain ⟨hOo,hSo,hSO,hSc,hclSO,hmap,hbuffer⟩ :=
    inverse_buffered_observation hPo hUo hUP hUc hclPU hr hFc
      (fun z hz => (hF.2.mapsTo hz).1) hFB hFbound
  let O : Window := ⟨O₀,hOo⟩
  let S : Window := ⟨S₀,hSo⟩
  have hne : (points S).Nonempty := by
    obtain ⟨x,hx,hxC⟩ := exists_buffer_anchor hn
    have hi : (points N.middle.inside \ closure (points N.inner.inside)).Nonempty := by
      by_contra h
      have hs : points N.middle.inside⊆closure (points N.inner.inside) := by
        intro z hz
        by_contra hz'
        exact h ⟨z,hz,hz'⟩
      exact hxC ((closure_minimal hs isClosed_closure) hx)
    obtain ⟨v,hv,hvC⟩ := hi
    have hvO := middle_subset_outer hn hv
    have hfH := (embed_pt ha hvO).2
    have hfK : f v∉K₁ := by
      intro h
      obtain ⟨z,hz,he⟩ := hK₁ h
      exact hvC ((launch_closed_outer_coordinate ha).2
        (closure_mono (inner_subset_outer hn) hz) (subset_closure hvO) he ▸ hz)
    have hG := hG₁.2.mapsTo ⟨hfH,hfK⟩
    exact ⟨G₁ (f v),hG,by rw [mem_preimage,hFG₁ _ ⟨hfH,hfK⟩]; exact ⟨v,hv,rfl⟩⟩
  have hjact : MapsTo j (P∩(H\K₁)) (H\K₂) := by
    rintro y ⟨⟨z,hz,rfl⟩,hactive⟩
    have he : j (f z)=b z := by change b (i (f z))=b z; rw [hleft z (subset_closure hz)]
    rw [he]
    exact ⟨(embed_pt hb hz).2,fun h => hactive.2 ((hfill z (subset_closure hz)).2 h)⟩
  have hbank : ∀ x : ℝ, (x:ℂ)∈closure (points S) → ∃ r>0,
      ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) r → j (F t)∉H\K₂ := by
    intro x hx
    obtain ⟨r,hr,hball⟩ := hbuffer x hx
    exact launch_transition_preserves_bank hn ha hb hfill hFc hFlost (hmap hx) hr
      (fun z hz => (hball hz).2)
  have hbound : ∃ C : ℝ, ∀ y∈P∩(H\K₁), ‖G₂ (j y)‖≤C := by
    obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.1
      ((isCompact_closure_cap hn.2.2.1).image_of_continuousOn
        (launch_closed_outer_coordinate hb).1).isBounded
    obtain ⟨C,hC⟩ := hG₂bound
    refine ⟨R+C,?_⟩
    rintro y ⟨⟨z,hz,rfl⟩,hactive⟩
    have he : j (f z)=b z := by change b (i (f z))=b z; rw [hleft z (subset_closure hz)]
    have hC' := hC _ (hjact ⟨⟨z,hz,rfl⟩,hactive⟩)
    calc
      ‖G₂ (j (f z))‖ = ‖j (f z)+(G₂ (j (f z))-j (f z))‖ := by congr 1; ring
      _ ≤ ‖j (f z)‖+‖G₂ (j (f z))-j (f z)‖ := norm_add_le _ _
      _ ≤ R+C := add_le_add (by rw [he]; exact hR _ ⟨z,subset_closure hz,rfl⟩) hC'
  obtain ⟨J,hJe,hJd,hJi,hJm,hJfl⟩ := active_transition_of_physical_charts
    (O:=O) (Ob:=S) hD₁ hD₂ hF hFc (le_of_eq hclP) hjc hji hjBij.1 hjact
    hbank hG₂ hE₂ hEG₂ hbound rfl hbuffer
  refine ⟨O,S,rfl,rfl,inter_subset_left,hSO,hSc,hclSO,hne,?_,J,hJd,hJi,hJm,hJfl,?_⟩
  · intro x hx
    obtain ⟨r,hr,hball⟩ := hbuffer x hx
    exact ⟨r,hr,hball,continuous_id.continuousOn,fun _ _ h => h,injOn_id _⟩
  · intro z hz hactive
    have hgH := hG₁.2.mapsTo hactive
    have hgO : G₁ (f z)∈points O := ⟨hgH,by rw [mem_preimage,hFG₁ _ hactive]; exact ⟨z,hz,rfl⟩⟩
    refine ⟨hgO,?_⟩
    rw [hJe hgO]
    change G₂ (b (i (F (G₁ (f z)))))=G₂ (b z)
    rw [hFG₁ _ hactive,hleft z (subset_closure hz)]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_active_windows
