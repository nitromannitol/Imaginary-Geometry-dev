import IGBlueprint.Lib.N4_1LaunchTransitionBank
import IGBlueprint.Lib.N4_1ActiveTransitionGeometry
import IGBlueprint.Lib.N4_1CapAnchor

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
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
