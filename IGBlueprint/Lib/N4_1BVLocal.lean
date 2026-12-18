import IGBlueprint.Lib.N4_1BVNormalize
import IGBlueprint.Lib.N4_1BVNearby
import IGBlueprint.Lib.N4_1Pull

/-! The actual corridor, near any one of its real contacts, can be normalized by a
conformal injection of the containing component into the half-plane. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric Function

namespace IGBlueprint.Lib.N4_1BVLocal

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1BVCluster
open IGBlueprint.Lib.N4_1BVEnlarge IGBlueprint.Lib.N4_1BVNormalize
open IGBlueprint.Lib.N4_1BVReflect IGBlueprint.Lib.N4_1BVFlat IGBlueprint.Lib.N4_1BVNearby
open IGBlueprint.Lib.SphereTopology
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA (cayleyInv)

/-- The normalized containing domain and observed chart, with a half-plane collar at
one contact and a smaller source interval on which the boundary values stay in the patch. -/
structure LocalNormalization (C : Corridor) (V W : Window) (x : ℝ) where
  physical : Window
  normalized : Window
  observed : Window
  forward : ℂ → ℂ
  inverse : ℂ → ℂ
  physical_le : physical ≤ V
  clopen : IsOpen (points V \ points physical)
  observed_physical : W ≤ physical
  observed_le : observed ≤ normalized
  halfPlane : normalized ≤ hWin
  chart : IsConformalBijection inverse normalized physical
  chart_observed : IsConformalBijection inverse observed W
  read : ∀ z ∈ points C.outer, forward (C.f z) ∈ points observed ∧ inverse (forward (C.f z)) = C.f z
  radius : ℝ
  radius_pos : 0 < radius
  patch : ∀ y ∈ H, dist y 0 < 4*radius → y ∈ points observed
  sourceRadius : ℝ
  sourceRadius_pos : 0 < sourceRadius
  sourceBuffer : ball (x : ℂ) sourceRadius ∩ H ⊆ points C.outer
  limits : ∀ t ∈ Ioo (x-sourceRadius) (x+sourceRadius), ∃ a : ℝ, |a| < radius ∧
    Tendsto (fun z => forward (C.f z)) (𝓝[H] (t : ℂ)) (𝓝 (a : ℂ))

/-- A component of an open spherical set is relatively closed in that open set. -/
theorem open_component_complement {A E : Set Sph} (hA : IsOpen A) (hE : IsComp A E) : IsOpen (A \ E) := by
  obtain ⟨a,ha,rfl⟩ := hE
  refine isOpen_iff_mem_nhds.2 ?_
  intro z hz
  have hzo : IsOpen (connectedComponentIn A z) := hA.connectedComponentIn
  refine mem_of_superset (hzo.mem_nhds (mem_connectedComponentIn hz.1)) ?_
  intro y hy
  refine ⟨connectedComponentIn_subset _ _ hy,?_⟩
  intro hy'
  have he := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
  exact hz.2 (he ▸ mem_connectedComponentIn hz.1)

/-- The actual corridor contact has the normalized chart data needed by the covariance
comparison and the half-plane boundary moment estimate. -/
theorem exists_local_normalization {C : Corridor} {V : Window} (hfit : C.fits V)
    {x : ℝ} (hx : x ∈ C.contacts) {hd : DifferentiableOn ℂ C.f (points C.outer)}
    {hi : InjOn C.f (points C.outer)} : Nonempty (LocalNormalization C V (imgWin C.outer C.f hd hi) x) := by
  obtain ⟨l,r,δ,hxI,hδ,hstrip,S,hSc,hSn,hSnt,hdis,hcluster,hcl⟩ := corridor_contact_cluster hfit hx
  rcases hfit with ⟨hGreen,houter,hOH,hobs,hcomp,hbuf,hsub,hxy,hxi,hyi,hd',hi',hfV,ha,hEscape⟩
  let A := (pt ∘ C.f) '' points C.outer
  have hA : IsConnected A := houter.2.image _ (OnePoint.continuous_coe.comp_continuousOn hd.continuousOn)
  have hdisA : Disjoint S A := disjoint_left.2 fun z hz hza => by
    obtain ⟨w,hw,rfl⟩ := hza
    exact disjoint_left.1 hdis hz ⟨_,hfV hw,rfl⟩
  obtain ⟨E,hE,hAE,hSE⟩ := complementary_enlargement hSc hA hdisA hcl
  have hEo : IsOpen E := (isRegion_of_isComp hSc.isOpen_compl hE).1
  obtain ⟨ψ,hψd,hψi,hψm,hproper⟩ := exists_round_coordinate hSc hSn hSnt hE
  have hmap (z : ℂ) (hz : z ∈ points C.outer) : pt (C.f z) ∈ E := hAE ⟨z,hz,rfl⟩
  let g := ψ ∘ C.f
  have hgd : DifferentiableOn ℂ g (points C.outer) := hψd.comp hd hmap
  have hgm : MapsTo g (points C.outer) (ball (0 : ℂ) 1) := fun z hz => hψm (hmap z hz)
  have hdisSE : Disjoint S E := disjoint_left.2 fun z hz hze => isComp_subset hE hze hz
  have hnorm (t : ℝ) (ht : t ∈ Ioo l r) : Tendsto (fun z => ‖g z‖) (𝓝[H] (t : ℂ)) (𝓝 1) :=
    norm_limit_of_contact_cluster (f := C.f) (ψ := ψ) hdisSE ht hδ (fun z hz => hmap z (hstrip hz)) hψm hproper hcluster
  have hn : ∀ᶠ z in 𝓝[H] (x : ℂ), g z ≠ 0 := by
    have ht := (hnorm x hxI).eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact ht.mono fun z hz => norm_pos_iff.1 hz
  obtain ⟨e,he,heN⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hn)
  let d := min (min e δ) (min (x-l) (r-x)) / 2
  have hdpos : 0 < d := by
    dsimp [d]
    exact div_pos (lt_min (lt_min he hδ) (lt_min (sub_pos.2 hxI.1) (sub_pos.2 hxI.2))) (by norm_num)
  have hde : d < e := by
    dsimp [d]
    linarith [min_le_left (min e δ) (min (x-l) (r-x)),min_le_left e δ]
  have hdδ : d < δ := by
    dsimp [d]
    linarith [min_le_left (min e δ) (min (x-l) (r-x)),min_le_right e δ]
  have hdl : d < x-l := by
    dsimp [d]
    have hlx : l < x := hxI.1
    linarith [min_le_right (min e δ) (min (x-l) (r-x)),min_le_left (x-l) (r-x)]
  have hdr : d < r-x := by
    dsimp [d]
    have hxr : x < r := hxI.2
    linarith [min_le_right (min e δ) (min (x-l) (r-x)),min_le_right (x-l) (r-x)]
  have hRe (z : ℂ) (hz : z ∈ ball (x : ℂ) d) : z.re ∈ Ioo l r := by
    have hh := abs_re_le_norm (z-x)
    rw [sub_re,ofReal_re] at hh
    have hh' := abs_lt.1 (hh.trans_lt (by simpa only [mem_ball,Complex.dist_eq] using hz))
    exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  have hIm (z : ℂ) (hz : z ∈ ball (x : ℂ) d) : z.im < d := by
    have hh := abs_im_le_norm (z-x)
    rw [sub_im,ofReal_im,sub_zero] at hh
    exact (le_abs_self _).trans_lt (hh.trans_lt (by simpa only [mem_ball,Complex.dist_eq] using hz))
  have hsmall : ball (x : ℂ) d ∩ H ⊆ points C.outer := fun z hz =>
    hstrip ⟨(hRe z hz.1).1.le,(hRe z hz.1).2.le,hz.2,(hIm z hz.1).trans hdδ⟩
  obtain ⟨G,hG,hGg,hGreal⟩ := disk_extension_of_norm_limit hdpos (hgd.mono hsmall)
    (fun z hz => heN (ball_subset_ball hde.le hz.1) hz.2)
    (fun t ht => hnorm t (by simpa using hRe t ht))
  obtain ⟨β,hβ,hlim,ε,hε,hεmap⟩ := local_collar_of_round_extension hdpos hG hGg hGreal (hgm.mono hsmall subset_rfl)
  have hβne : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; norm_num)
  let J := fun z => cayleyInv (β*ψ z)
  have hDisk (z : ℂ) (hz : z ∈ pt ⁻¹' E) : β*ψ z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hβ,one_mul]
    exact mem_ball_zero_iff.1 (hψm hz)
  have hJm : MapsTo J (pt ⁻¹' E) H := fun z hz => QuantumZipper.CA.cayleyInv_mem_H (hDisk z hz)
  have hne (z : ℂ) (hz : z ∈ pt ⁻¹' E) : β*ψ z ≠ 1 := by
    intro h
    have hh := hDisk z hz
    rw [h] at hh
    simpa using hh
  have hJd : DifferentiableOn ℂ J (pt ⁻¹' E) := by
    intro z hz
    have hx' : IsOpen (pt ⁻¹' E) := isOpen_preimage_pt hEo
    have hh := (hψd.differentiableAt (hx'.mem_nhds hz)).const_mul β
    exact ((QuantumZipper.CA.differentiableAt_cayleyInv (hne z hz)).comp z hh).differentiableWithinAt
  have hJi : InjOn J (pt ⁻¹' E) := by
    intro z hz w hw he
    have he' := congrArg QuantumZipper.CA.cayley he
    change QuantumZipper.CA.cayley (cayleyInv (β*ψ z)) = QuantumZipper.CA.cayley (cayleyInv (β*ψ w)) at he'
    rw [QuantumZipper.CA.cayley_cayleyInv (hne z hz),QuantumZipper.CA.cayley_cayleyInv (hne w hw)] at he'
    exact hψi hz hw (mul_left_cancel₀ hβne he')
  let W := imgWin C.outer C.f hd hi
  let P : Window := ⟨points V ∩ (pt ⁻¹' E), V.isOpen.inter (isOpen_preimage_pt hEo)⟩
  have hPV : P ≤ V := inter_subset_left
  have hPC : W ≤ P := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hfV hz,hmap z hz⟩
  have hVP : IsOpen (points V \ points P) := by
    have h0 : points V \ points P = points V ∩ pt ⁻¹' (Sᶜ \ E) := by
      ext z
      change (z ∈ points V ∧ ¬(z ∈ points V ∧ pt z ∈ E)) ↔ z ∈ points V ∧ pt z ∈ Sᶜ \ E
      constructor
      · rintro ⟨hz,hn⟩
        exact ⟨hz,fun h => disjoint_left.1 hdis h ⟨z,hz,rfl⟩,fun he => hn ⟨hz,he⟩⟩
      · rintro ⟨hz,hs,he⟩
        exact ⟨hz,fun h => he h.2⟩
    rw [h0]
    exact V.isOpen.inter (isOpen_preimage_pt (open_component_complement hSc.isOpen_compl hE))
  have hPE : points P ⊆ pt ⁻¹' E := inter_subset_right
  have hWE : points W ⊆ pt ⁻¹' E := fun z hz => hPE (hPC hz)
  let P' : Window := imgWin P J (hJd.mono hPE) (hJi.mono hPE)
  let W' : Window := imgWin W J (hJd.mono hWE) (hJi.mono hWE)
  have hP'H : P' ≤ hWin := image_subset_iff.2 fun z hz => hJm hz.2
  have hW'P' : W' ≤ P' := image_mono hPC
  let F := invFunOn J (points P)
  have hJP : IsConformalBijection J P P' := bij_imgWin _ _
  have hF : IsConformalBijection F P' P := InteractingSLE.isConformalBijection_invFunOn P.isOpen hJP
  have hInv (z : ℂ) (hz : z ∈ points P) : F (J z) = z := hJP.2.injOn.leftInvOn_invFunOn hz
  have hFW : IsConformalBijection F W' W := by
    refine ⟨hF.1.mono hW'P',?_,hF.2.injOn.mono hW'P',?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      rwa [hInv z (hPC hz)]
    · intro z hz
      exact ⟨J z,⟨z,hz,rfl⟩,hInv z (hPC hz)⟩
  let R := ε/8
  have hR : 0 < R := by positivity
  have hpatch (y : ℂ) (hy : y ∈ H) (hyr : dist y 0 < 4*R) : y ∈ points W' := by
    have hyε : y ∈ ball (0 : ℂ) ε := by change dist y 0 < ε; dsimp [R] at hyr; linarith
    obtain ⟨z,hz,rfl⟩ := hεmap ⟨hyε,hy⟩
    exact ⟨C.f z,⟨z,hsmall hz,rfl⟩,rfl⟩
  obtain ⟨s,hs,hnear⟩ := nearby_real_limits hdpos hG hGg hGreal (hgm.mono hsmall subset_rfl) hβ hlim hR
  let b := min s d / 2
  have hb : 0 < b := by positivity
  have hbs : b < s := by dsimp [b]; linarith [min_le_left s d]
  have hbd : b < d := by dsimp [b]; linarith [min_le_right s d]
  refine ⟨⟨P,P',W',J,F,hPV,hVP,hPC,hW'P',hP'H,hF,hFW,?_,R,hR,hpatch,b,hb,?_,?_⟩⟩
  · intro z hz
    have hzW : C.f z ∈ points W := ⟨z,hz,rfl⟩
    exact ⟨⟨C.f z,hzW,rfl⟩,hInv _ (hPC hzW)⟩
  · exact (inter_subset_inter (ball_subset_ball hbd.le) subset_rfl).trans hsmall
  · intro t ht
    exact hnear t ⟨by linarith [ht.1],by linarith [ht.2]⟩

end IGBlueprint.Lib.N4_1BVLocal
