import IGBlueprint.Lib.N4_1BVNonconstant
import IGBlueprint.Windows

/-! A buffered real contact has a nondegenerate connected spherical cluster set in the
complement of the conditional domain. Its own complementary component gives the required
simply connected enlargement of the observed chart. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N4_1BVEnlarge

open IGBlueprint IGBlueprint.Lib.N4_1BVCluster IGBlueprint.Lib.N4_1BVNonconstant
open IGBlueprint.Lib.SphereTopology

/-- The cluster of an escaping holomorphic injection on a contact strip is a nondegenerate
continuum disjoint from the target domain. -/
theorem exists_escaping_contact_cluster {f : ℂ → ℂ} {V : Set ℂ} (hVo : IsOpen V)
    {l r δ : ℝ} (hlr : l < r) (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (contactStrip l r δ)) (hi : InjOn f (contactStrip l r δ))
    (hEscape : ∀ t ∈ Icc l r, ∀ K ⊆ V, IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K) :
    ∃ S : Set Sph, IsClosed S ∧ IsConnected S ∧ S.Nontrivial ∧ Disjoint S (pt '' V) ∧
      (∀ U : Set Sph, IsOpen U → S ⊆ U → ∃ ρ > 0, MapsTo (pt ∘ f) (contactStrip l r ρ) U) ∧
      ∀ ρ > 0, S ⊆ closure ((pt ∘ f) '' contactStrip l r ρ) := by
  obtain ⟨S,hSc,hSn,hLt,hcl⟩ := exists_contact_cluster hlr.le hδ
    (OnePoint.continuous_coe.comp_continuousOn hf.continuousOn : ContinuousOn (pt ∘ f) (contactStrip l r δ))
  have hSnt : S.Nontrivial := by
    by_contra h
    obtain ⟨p,hp⟩ := hSn.1
    have hS : S.Subsingleton := Set.not_nontrivial_iff.1 h
    apply not_singleton_contact_cluster (p := p) hlr hδ hf hi
    intro U ho hUp
    exact hLt U ho fun q hq => by rw [hS hq hp]; exact hUp
  have hdis : Disjoint S (pt '' V) := by
    refine disjoint_left.2 ?_
    intro p hpS hpV
    obtain ⟨y,hy,rfl⟩ := hpV
    obtain ⟨a,ha,haV⟩ := Metric.isOpen_iff.1 hVo y hy
    have hb : closedBall y (a/2) ⊆ V := (closedBall_subset_ball (by linarith : a/2 < a)).trans haV
    obtain ⟨ρ,hρ,havoid⟩ := uniform_strip_avoidance (fun t ht => hEscape t ht _ hb (isCompact_closedBall _ _))
    have hO : IsOpen (pt '' ball y (a/2)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hsub : ((pt ∘ f) '' contactStrip l r ρ) ⊆ (pt '' ball y (a/2))ᶜ := by
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
      have h := havoid z hz
      exact h ((OnePoint.coe_injective he) ▸ ball_subset_closedBall hw)
    have hp := closure_minimal hsub hO.isClosed_compl (hcl ρ hρ hpS)
    exact hp ⟨_,mem_ball_self (by linarith : 0 < a/2),rfl⟩
  exact ⟨S,hSc,hSn,hSnt,hdis,hLt,hcl⟩

/-- The spherical cluster set from a corridor contact lies outside the conditional domain,
and belongs to the closure of the observed chart image. -/
theorem corridor_contact_cluster {C : Corridor} {V : Window} (hfit : C.fits V)
    {x : ℝ} (hx : x ∈ C.contacts) :
    ∃ l r δ : ℝ, x ∈ Ioo l r ∧ 0 < δ ∧ contactStrip l r δ ⊆ points C.outer ∧
      ∃ S : Set Sph, IsClosed S ∧ IsConnected S ∧ S.Nontrivial ∧ Disjoint S (pt '' points V) ∧
        (∀ U : Set Sph, IsOpen U → S ⊆ U → ∃ ρ > 0, MapsTo (pt ∘ C.f) (contactStrip l r ρ) U) ∧
        S ⊆ closure ((pt ∘ C.f) '' points C.outer) := by
  rcases hfit with ⟨hG,houter,hOH,hobs,hcompact,hbuffer,hsub,hxy,hxint,hyint,hf,hi,hmap,hLift,hEscape⟩
  obtain ⟨a,ha,haO,haE⟩ := hEscape x hx
  let l := x-a/4
  let r := x+a/4
  let δ := a/4
  have hxI : x ∈ Ioo l r := ⟨by dsimp [l]; linarith,by dsimp [r]; linarith⟩
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hstrip : contactStrip l r δ ⊆ points C.outer := by
    intro z hz
    refine haO ⟨?_,hz.2.2.1⟩
    have hRe : |z.re - x| ≤ a/4 := abs_le.2 ⟨by have h := hz.1; dsimp [l] at h; linarith,
      by have h := hz.2.1; dsimp [r] at h; linarith⟩
    have hIm : |z.im| < a/4 := by rw [abs_of_pos hz.2.2.1]; exact hz.2.2.2
    have hnorm : ‖z - (x : ℂ)‖ ≤ |z.re - x| + |z.im| := by
      simpa only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] using Complex.norm_le_abs_re_add_abs_im (z-x)
    change dist z (x : ℂ) < a
    rw [Complex.dist_eq]
    linarith
  have hEsc (t : ℝ) (ht : t ∈ Icc l r) (K : Set ℂ) (hK : K ⊆ points V) (hc : IsCompact K) :
      ∀ᶠ z in 𝓝[H] (t : ℂ), C.f z ∉ K :=
    haE t ⟨by have h := ht.1; dsimp [l] at h; linarith,by have h := ht.2; dsimp [r] at h; linarith⟩ K hK hc
  obtain ⟨S,hSc,hSn,hSnt,hdis,hLt,hcl⟩ := exists_escaping_contact_cluster V.isOpen
    (hxI.1.trans hxI.2) hδ (hf.mono hstrip) (hi.mono hstrip) hEsc
  exact ⟨l,r,δ,hxI,hδ,hstrip,S,hSc,hSn,hSnt,hdis,hLt,(hcl δ hδ).trans (closure_mono (image_mono hstrip))⟩

/-- The connected observed image is contained in one component of the complement of
the cluster. Every cluster point is on the boundary of that component. -/
theorem complementary_enlargement {S A : Set Sph} (hS : IsClosed S) (hA : IsConnected A)
    (hdis : Disjoint S A) (hcl : S ⊆ closure A) :
    ∃ E : Set Sph, IsComp Sᶜ E ∧ A ⊆ E ∧ S ⊆ frontier E := by
  obtain ⟨z,hz⟩ := hA.1
  have hsub : A ⊆ Sᶜ := fun z hz hs => disjoint_left.1 hdis hs hz
  let E := connectedComponentIn Sᶜ z
  have hE : IsComp Sᶜ E := ⟨z,hsub hz,rfl⟩
  have hAE : A ⊆ E := hA.isPreconnected.subset_connectedComponentIn hz hsub
  refine ⟨E,hE,hAE,?_⟩
  intro p hp
  rw [frontier]
  exact ⟨closure_mono hAE (hcl hp), fun h => isComp_subset hE (interior_subset h) hp⟩

end IGBlueprint.Lib.N4_1BVEnlarge
