import IGBlueprint.Lib.N30_1OneEndedBanks
import IGBlueprint.Lib.N30_1ShrinkAccess
import IGBlueprint.Lib.N30_1Exceptions
import IGBlueprint.Lib.N30_1WindowCover
import IGBlueprint.Lib.N30_1Straighten
import IGBlueprint.Lib.N30_1DiskExceptions

/-! The disk case of 30.1 with one attached end. The original slit tip is the only
possible exceptional physical value off the window boundary. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn JordanSides)

namespace IGBlueprint.Lib.N30_1OneEndedExceptions

private theorem eventually_one_open_face {f : ℂ → ℂ} {x : ℂ} {U V : Set ℂ}
    (hf : ContinuousOn f D) (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (hnear : ∀ᶠ z in 𝓝[D] x, f z ∈ U ∪ V) :
    (∀ᶠ z in 𝓝[D] x, f z ∈ U) ∨ ∀ᶠ z in 𝓝[D] x, f z ∈ V := by
  obtain ⟨r, hr, hN⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hnear
  let N := ball x r ∩ D
  have hNpre : IsPreconnected (f '' N) :=
    ((convex_ball x r).inter (convex_ball 0 1)).isPreconnected.image f (hf.mono inter_subset_right)
  have hsub : f '' N ⊆ U ∪ V := image_subset_iff.mpr hN
  have hmem : N ∈ 𝓝[D] x := Metric.nhdsWithin_basis_ball.mem_iff.mpr ⟨r, hr, subset_rfl⟩
  by_cases h : (f '' N ∩ U).Nonempty
  · exact Or.inl (mem_of_superset hmem fun _ hz =>
      hNpre.subset_left_of_subset_union hU hV hdis hsub h (mem_image_of_mem f hz))
  · exact Or.inr (mem_of_superset hmem fun z hz => (hsub (mem_image_of_mem f hz)).resolve_left
      (fun hzU => h ⟨f z, mem_image_of_mem f hz, hzU⟩))

/-- A single arc with its initial point on the window circle and all other points off that
circle satisfies the finite-exception property. The arc may have an arbitrary simple shape. -/
theorem finiteExceptions_single_one_ended_arc {c : Curve} {w : ℝ → ℂ} {V : Window}
    (hV : points V = D) (hSmooth : smoothBoundary V)
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1) (hOne : sphere (0 : ℂ) 1 ∩ arc w = {w 0})
    (hrecord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t)) :
    finiteExceptions (fun _ : Fin 1 => c) V (D \ arc w) := by
  let E := D \ arc w
  let P := sphere (0 : ℂ) 1
  have hw : IsArcFrom w (w 0) (w 1) := ⟨hwc, hwi, rfl, rfl⟩
  have hAtt : w 0 ∈ P ∩ arc w := hOne.symm ▸ mem_singleton (w 0)
  have hOpp : -w 0 ∈ P := by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp hAtt.1
  have hWc : IsClosed (arc w) := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  have hE : IsOpen E := isOpen_ball.sdiff hWc
  have hEc : IsCompact (closure E) := (isBounded_ball.subset sdiff_subset).isCompact_closure
  have hEconn := N30_1OneEndedSlit.isConnected_disk_diff_one_boundary_point hwc hwi hwD hOne
  obtain ⟨y, hy⟩ := hEconn.nonempty
  have hEcomp : IsComp E E := ⟨y, hy, (hEconn.isPreconnected.subset_connectedComponentIn hy
    subset_rfl).antisymm (connectedComponentIn_subset _ _)⟩
  obtain ⟨F, hF⟩ := N30_1AttachedChart.exists_extended_of_attached_arc hwc hwi ⟨w 0, hAtt⟩ hEcomp
  let f := localCoord F
  obtain ⟨-, hfc, hfb, -⟩ := N30_1Chart.coordinate_data hF hEc
  obtain ⟨v, u, u₁, u₂, hv, hvE, hu, huEq, hu₁, hu₂, hi₁, hi₂, hJ₁, hJ₂, hfaces, hdis⟩ :=
    N30_1OneEndedBanks.exists_jordan_faces_of_one_ended_slit hwc hwi hwD hOne
  have hVc : IsClosed (arc v) := hv.isCompact.isClosed
  have hfrV : frontier (points V) = P := by rw [hV]; exact frontier_ball 0 one_ne_zero
  have hfrE : frontier E = P ∪ arc w := by
    have hcl : arc w ⊆ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hwD
    exact (N30_1ArcFrontier.frontier_diff_arc hwc hwi isOpen_ball hcl).trans
      (congrArg (· ∪ arc w) (frontier_ball (0 : ℂ) one_ne_zero))
  have hD : circularDomain D := by
    refine ⟨0, Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), ?_⟩
    simp
  let L := pt '' frontier (points V) ∪ pt '' arc w
  let W : Fin 1 → ℝ → Sph := fun _ => pt ∘ w
  have hLw : L = pt '' frontier (points V) ∪ ⋃ i, W i '' Icc 0 1 := by
    have hW : (⋃ i, W i '' Icc 0 1) = pt '' arc w := by
      change (⋃ _ : Fin 1, (pt ∘ w) '' Icc 0 1) = _
      rw [iUnion_const]
      exact (image_image pt w _).symm
    rw [hW]
  have hLfr : pt '' frontier E ⊆ L := by rw [hfrE, ← hfrV, image_union]
  have hLd : Disjoint (pt '' E) L := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
    · have huP : u ∈ P := hfrV ▸ hu
      exact (mem_ball_zero_iff.mp hz.1).ne (OnePoint.coe_injective he ▸ mem_sphere_zero_iff_norm.mp huP)
    · exact hz.2 (OnePoint.coe_injective he ▸ hu)
  obtain ⟨hLc, hcover⟩ := N30_1WindowCover.closed_punctured_window_cover hSmooth W
    (fun _ => OnePoint.continuous_coe.comp_continuousOn hwc) (fun _ => OnePoint.coe_injective.comp_injOn hwi)
  rw [← hLw] at hLc hcover
  refine N30_1Exceptions.finiteExceptions_of_bad_values hD hF hEc hLc hLfr hLd
    (finite_singleton (pt (w 1))) (fun p _ => hcover p) ?_
  intro x hx hn
  let p := f x
  by_cases hpP : p ∈ P
  · exact Or.inl (hfrV.symm ▸ hpP)
  right
  have hpx : p ∈ frontier E := N30_1Chart.mapsTo_frontier hF isOpen_ball hE hEc hx
  have hpW : p ∈ arc w := ((hfrE ▸ hpx : p ∈ P ∪ arc w)).resolve_left hpP
  have hFmaps := hF.1.2.2.1.mapsTo.closure_of_continuousOn hF.2
  rw [N30_1Chart.closure_pt_image hEc] at hFmaps
  have hptp : pt p = F (pt x) := by
    obtain ⟨z, _, he⟩ := hFmaps (image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨x, frontier_subset_closure hx, rfl⟩)
    change pt (value (F (pt x))) = F (pt x)
    change pt z = F (pt x) at he
    rw [← he]
    rfl
  have hpTip : p ≠ w 1 := fun h => hn (mem_singleton_iff.mpr (hptp.symm.trans (congrArg pt h)))
  have hpv : p ∉ arc v := by
    intro hpv
    rcases hv.mem_arc hpv with h | h | h
    · exact (hvE h).2 hpW
    · exact hpTip h
    · exact hpP (h.symm ▸ hOpp)
  have hpu : p ∈ arcInt u := by
    have h : p ∈ arc u := huEq.symm ▸ (Or.inl hpW : p ∈ arc w ∪ arc v)
    exact (hu.mem_arc h).resolve_right (fun h => h.elim (fun h' => hpP (h'.symm ▸ hAtt.1))
      (fun h' => hpP (h'.symm ▸ hOpp)))
  have hfx : ContinuousWithinAt f D x := (hfc x (frontier_subset_closure hx)).mono subset_closure
  have havoid : ∀ᶠ z in 𝓝[D] x, f z ∉ arc v := hfx.tendsto (hVc.isOpen_compl.mem_nhds hpv)
  have hev : ∀ᶠ z in 𝓝[D] x, f z ∈ jordanIn (arc u ∪ arc u₁) ∪ jordanIn (arc u ∪ arc u₂) := by
    filter_upwards [havoid, self_mem_nhdsWithin] with z hzv hzD
    have hzE := hfb.mapsTo hzD
    exact hfaces ▸ ⟨hzE.1, fun h => h.elim hzE.2 hzv⟩
  have hB₁ := (JordanSides hJ₁).1
  have hB₂ := (JordanSides hJ₂).1
  have hbank {k : ℝ → ℂ} (hk : IsArcFrom k (w 0) (-w 0))
      (hint : arc u ∩ arc k ⊆ {w 0, -w 0}) (hside : jordanIn (arc u ∪ arc k) ⊆ E)
      (happ : ∀ᶠ z in 𝓝[D] x, f z ∈ jordanIn (arc u ∪ arc k)) :
      oneSidedAccess c E D f x := by
    obtain ⟨e, he0, heD, heJ⟩ := N30_1Straighten.exists_straighten_at hu hk hint hpu
    have hn' : e (Complex.ofReal 0) ∉ arc v := by simpa [he0] using hpv
    have hcon : ContinuousAt (e ∘ Complex.ofReal) (0 : ℝ) :=
      (e.continuous.comp Complex.continuous_ofReal).continuousAt
    obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.mp (hcon.preimage_mem_nhds
      (hVc.isOpen_compl.mem_nhds hn'))
    let r := min (ε / 2) (1 / 2)
    have hr : 0 < r := by positivity
    have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine N30_1ShrinkAccess.oneSidedAccess_of_restricted_bank hwc hwi hr hr1.le he0 ?_
      (heJ.symm ▸ hside) hfx ?_ hrecord
    · intro t ht
      have ht' : |t| ≤ r := abs_le.mpr ht
      have htε : t ∈ ball (0 : ℝ) ε := by rw [mem_ball, Real.dist_eq, sub_zero]; exact ht'.trans_lt hrε
      have htn : e (Complex.ofReal t) ∉ arc v := hεv htε
      have htD : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (ht'.trans_lt hr1)
      have htu : e (Complex.ofReal t) ∈ arcInt u := heD ▸ ⟨_, ⟨t, htD, rfl⟩, rfl⟩
      have htu' := arcInt_subset_arc htu
      rw [huEq] at htu'
      rcases hw.mem_arc (htu'.resolve_right htn) with h | he | he
      · exact h
      · exact False.elim (hu.left_not_mem_arcInt (he ▸ htu))
      · exact False.elim (htn (he.symm ▸ hv.left_mem))
    · exact heJ.symm ▸ happ
  rcases eventually_one_open_face (hfc.mono subset_closure) hB₁ hB₂ hdis hev with h | h
  · refine ⟨0, hbank hu₁ hi₁ ?_ h⟩
    intro z hz
    have hzD : z ∈ D \ (arc w ∪ arc v) := hfaces.symm ▸ Or.inl hz
    exact ⟨hzD.1, fun hp => hzD.2 (Or.inl hp)⟩
  · refine ⟨0, hbank hu₂ hi₂ ?_ h⟩
    intro z hz
    have hzD : z ∈ D \ (arc w ∪ arc v) := hfaces.symm ▸ Or.inr hz
    exact ⟨hzD.1, fun hp => hzD.2 (Or.inl hp)⟩

/-- The one-ended case applies directly to a simple curve recorded in the closed disk.
The unique circle contact occurs at the start of the record. -/
theorem finiteExceptions_single_one_ended_curve {c : Curve} {V : Window}
    (hV : points V = D) (hSmooth : smoothBoundary V) (hc : c.Simple)
    (hclosed : c.trace ⊆ pt '' closedBall (0 : ℂ) 1)
    (hOne : sphere (0 : ℂ) 1 ∩ c.finiteTrace = {value c.start}) :
    finiteExceptions (fun _ : Fin 1 => c) V (D \ c.finiteTrace) := by
  obtain ⟨-, hwc, hwi, hwD, htrace, hrecord⟩ := N30_1DiskExceptions.disk_record_data hc hclosed
  rw [← htrace] at hOne ⊢
  exact finiteExceptions_single_one_ended_arc hV hSmooth hwc hwi hwD hOne hrecord

end IGBlueprint.Lib.N30_1OneEndedExceptions
