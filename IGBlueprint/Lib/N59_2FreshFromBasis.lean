import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2FiniteHydro
import IGBlueprint.Lib.N59_2FiberUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A finite point of a compactified hydro chart cannot have a real
interval in its boundary fiber. -/
theorem hydro_fiber_no_real_interval {f : SphereMap} {E : Set ℂ}
    (hf : Extended f half (pt '' E)) {p : Sph} (hfin : p≠pole)
    (x y : ℝ) (hxy : x<y)
    (hs : realPt '' Icc x y⊆closure half∩f ⁻¹' {p}) : False := by
  have hc := hf.2
  let m := (x+y)/2
  have hm : m∈Icc x y := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have hfm : f (realPt m)=p := (hs ⟨m,hm,rfl⟩).2
  have hC : ContinuousOn (f ∘ pt) Hbar := hc.comp OnePoint.continuous_coe.continuousOn (fun z hz => N4_5.pt_mem_closure_half hz)
  have hnear : ∀ᶠ z in 𝓝[Hbar] (m:ℂ), f (pt z)≠pole :=
    (hC (m:ℂ) (by simp [Hbar])).tendsto.eventually_ne (by change f (realPt m)≠pole; rw [hfm]; exact hfin)
  obtain ⟨U,hUo,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.1 hUo
  let ρ := min r ((y-x)/2)
  have hρ : 0<ρ := lt_min hr (by linarith)
  have hsub : Hbar∩ball (m:ℂ) ρ ⊆ Hbar∩U := fun z hz => ⟨hz.1,hrU (ball_subset_ball (min_le_left _ _) hz.2)⟩
  have hfc := Hydro.isConformalBijection_localCoord hf.1
  apply no_constant_boundary_interval hρ (hfc.1.mono inter_subset_left) (hfc.2.injOn.mono inter_subset_left)
    (fun z hz => (show ContinuousWithinAt (value ∘ (f ∘ pt)) (Hbar∩ball (m:ℂ) ρ) z from
      (N4_5.continuousAt_value (p:=f (pt z)) (hU (by simpa [inter_comm] using hsub hz))).comp_continuousWithinAt (f := f ∘ pt)
        ((hC z hz.1).mono inter_subset_left))) (p:=value p)
  intro z hz hz0
  have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hz0]
  have hzI : z.re∈Icc x y := by
    have hh := ball_subset_ball (min_le_right r ((y-x)/2)) hz
    rw [←he,mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hh
    dsimp [m] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  change value (f (pt z))=value p
  rw [←he,show pt (z.re:ℂ)=realPt z.re from rfl,(hs ⟨z.re,hzI,rfl⟩).2]

/-- Every connected subset of a finite physical boundary fiber of a
hydro chart is a singleton. -/
theorem hydro_fiber_connected_subsingleton {f : SphereMap} {E : Set ℂ}
    (hf : Extended f half (pt '' E)) (hPole : f pole=pole)
    {p : Sph} (hfin : p≠pole) (hp : p∉pt '' E)
    {C : Set Sph} (hC : C⊆closure half∩f ⁻¹' {p}) (hconn : IsPreconnected C) :
    C.Subsingleton := by
  have hr : C⊆frontier half := by
    intro z hz
    rw [N1_1.isOpen_half.frontier_eq]
    exact ⟨(hC hz).1,fun h => hp ((hC hz).2 ▸ hf.1.2.2.1.mapsTo h)⟩
  have hn : pole∉C := fun h => hfin ((hC h).2.symm.trans hPole)
  exact real_boundary_fiber_subsingleton hconn hr hn
    (fun x y hxy hs => hydro_fiber_no_real_interval hf hfin x y hxy (hs.trans hC))

/-- A finite exposed tip with a connected exterior neighborhood basis has
one real driver in the selected compactified hydro chart. -/
theorem freshChart_of_exterior_basis {A : Curve} (h0 : ∃ x : ℝ,A.start=realPt x)
    (ha : A.exposedTip) (haccess : A.finish∈closure (pt '' A.halfCut.exterior 1))
    (hlocal : ∀ N : Set Sph,IsOpen N → A.finish∈N →
      ∃ M,IsOpen M ∧ A.finish∈M ∧ M⊆N ∧ IsPreconnected ((pt '' A.halfCut.exterior 1)∩M)) :
    ∃ x : ℝ,A.freshChart x := by
  let f := A.hydroChart
  let D := pt '' A.halfCut.exterior 1
  let B := closure half∩f ⁻¹' {A.finish}
  have hf := finite_halfCut_hydro h0 ha.1
  have hbij : BijOn f half D := hf.1.1.2.2.1
  have hc : ContinuousOn f (closure half) := hf.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hgc : ContinuousOn (A.halfCut.g 1) (A.halfCut.exterior 1) := by
    rw [finite_halfCut_exterior h0 ha.1]
    exact (finite_halfCut_mapOut h0 ha.1).1.1.continuousOn
  let g : Sph→Sph := pt ∘ A.halfCut.g 1 ∘ value
  have hval : MapsTo value D (A.halfCut.exterior 1) := by rintro _ ⟨z,hz,rfl⟩; exact hz
  have hgc' : ContinuousOn g D := OnePoint.continuous_coe.continuousOn.comp
    (hgc.comp (fun p hp => by obtain ⟨z,hz,rfl⟩ := hp; exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt) hval) (mapsTo_univ _ _)
  obtain ⟨hη,hη0,hηH⟩ := finite_halfCut_properties h0 ha.1
  have hHull : IsHPHull (fillH (A.halfCut.track 1)) := Hydro.isHPHull_fillH_track hη.continuousOn hη0.le
  have hInv := (Hydro.isHydro_unique hHull (finite_halfCut_exterior h0 ha.1) hf).2 _ (finite_halfCut_mapOut h0 ha.1)
  have hleft : LeftInvOn g f half := by
    rintro _ ⟨z,hz,rfl⟩
    exact congrArg pt (hInv z hz)
  have hconn : IsPreconnected B := boundary_fiber_preconnected hK subset_closure subset_rfl hc hgc' hbij hleft hlocal
  have hfin : A.finish≠pole := by obtain ⟨z,hz,he⟩ := ha.2.1; rw [←he]; exact OnePoint.coe_ne_infty z
  have hBfin : pole∉B := fun h => hfin (h.2.symm.trans hf.2.1)
  have hfinishD : A.finish∉D := by
    rintro ⟨z,hz,he⟩
    rw [finite_halfCut_exterior h0 ha.1] at hz
    have ht : z∈A.halfCut.track 1 := by
      refine ⟨1,⟨zero_le,le_rfl⟩,?_⟩
      change value A.finish=z
      rw [←he]; rfl
    exact hz.2 ⟨hz.1,Or.inl (subset_closure ht)⟩
  have hBreal : B⊆frontier half := by
    intro p hp
    rw [N1_1.isOpen_half.frontier_eq]
    exact ⟨hp.1,fun h => hfinishD (hp.2 ▸ hbij.mapsTo h)⟩
  have hsingle := hydro_fiber_connected_subsingleton hf.1 hf.2.1 hfin hfinishD (C:=B) subset_rfl hconn
  have him : A.finish∈f '' closure half := (hK.image_of_continuousOn hc).isClosed.closure_subset_iff.2
    (fun p hp => by obtain ⟨z,hz,rfl⟩ := hbij.surjOn hp; exact ⟨z,subset_closure hz,rfl⟩) haccess
  obtain ⟨p,hp,hpf⟩ := him
  have hpB : p∈B := ⟨hp,hpf⟩
  obtain ⟨x,hpx⟩ := (N17_2Far.frontier_half_cases (hBreal hpB)).resolve_left (fun h => hBfin (h ▸ hpB))
  refine ⟨x,ha,hf,?_,?_⟩
  · change f (pt (x:ℂ)) = A.finish
    rwa [←hpx]
  · intro y hy
    have hye := hsingle (show realPt y∈B from ⟨(N4_5B.realPt_mem_frontier y).1,hy⟩) hpB
    rw [hpx] at hye
    exact N4_5D.realPt_inj hye

end IGBlueprint.Lib.N59_2
