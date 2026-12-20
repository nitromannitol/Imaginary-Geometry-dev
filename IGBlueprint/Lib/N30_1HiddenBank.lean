import IGBlueprint.Lib.N30_1BankChartExtension
import IGBlueprint.Lib.N30_1RetainedBank

/-! Clearance is measured in the old prime-end chart. A later arc
can visit the same physical value on another side without cutting
the regular incident half-disk of this access. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1HiddenBank

/-- A regular old access survives the next cut if its lift is clear
of the closed lifted blocks. No physical clearance at the center is
required. The available small physical side is found by taking the
unique old inverse limit through the actual incident half-disk. -/
theorem oneSidedAccess_of_lift_clearance {c : Curve} {A B O P K L : Set ℂ}
    {F : SphereMap} (hF : Extended F (pt '' O) (pt '' A))
    (hAc : IsCompact (closure A)) (hOc : IsCompact (closure O))
    (hfin : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite)
    (hB : IsComp (A \ K) B) (hL : IsClosed L)
    (hcut : ∀ z ∈ O, localCoord F z ∈ K ↔ z ∈ L)
    {g v : ℂ → ℂ} {x y : ℂ}
    (hx : x ∈ frontier P) (hy : y ∈ frontier O) (hyL : y ∉ L)
    (hvc : ContinuousWithinAt v P x) (hvB : MapsTo v P B)
    (hgO : MapsTo g P O) (hEq : EqOn (localCoord F ∘ g) v P)
    (hg : Tendsto g (𝓝[P] x) (𝓝 y)) (hyx : localCoord F y = v x)
    (hcFin : c.trace ⊆ pt '' (univ : Set ℂ))
    (hOld : oneSidedAccess c A O (localCoord F) y) :
    oneSidedAccess c B P v x := by
  let f := localCoord F
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  obtain ⟨-,hfc,hfb,hfd⟩ := N30_1Chart.coordinate_data hF hAc
  let C := QuantumZipper.CA.univalentOPH hOo hfd hfb.injOn
  let j := C.symm
  have hCA : C.target = A := hfb.image_eq
  have hjc : ContinuousOn j A := hCA ▸ C.symm.continuousOn
  have hjO : MapsTo j A O := fun z hz => C.map_target (hCA.symm ▸ hz)
  have hfj : EqOn (f ∘ j) id A := fun z hz => C.right_inv (hCA.symm ▸ hz)
  have hjf : EqOn (j ∘ f) id O := fun z hz => C.left_inv hz
  have hfy := N30_1Chart.mapsTo_frontier hF hOo (OnePoint.isOpen_image_coe.1 hF.1.2.1.1) hAc hy
  have hfiber := N30_1BankChartExtension.finite_closed_fiber hF hAc hfin (frontier_subset_closure hfy)
  obtain ⟨E,s,t,hs,hst,ht,hsimple,hE0,hEbank,hEs,hEapp⟩ := hOld
  have hlim := N30_1HalfDiskLift.tendsto_inverse_halfDisk hOc (frontier_subset_closure hy)
    hfc hfb.mapsTo hjc hjO hfj hjf hfiber E hE0 hEs hEapp
  have hclear : ∀ᶠ z in 𝓝[H ∩ D] (0 : ℂ), j (E z) ∉ L :=
    hlim.eventually (hL.isOpen_compl.mem_nhds hyL)
  obtain ⟨ρ,hρ,hρL⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hclear
  let r := min ρ 1 / 2
  have hr : 0 < r := div_pos (lt_min hρ one_pos) (by norm_num)
  have hrρ : r ≤ ρ := by dsimp [r]; linarith [min_le_left ρ (1 : ℝ)]
  have hr1 : r < 1 := by dsimp [r]; linarith [min_le_right ρ (1 : ℝ)]
  have hsmall : E '' (H ∩ ball (0 : ℂ) r) ⊆ A \ K := by
    rintro _ ⟨q,hq,rfl⟩
    have hq' : q ∈ H ∩ D := ⟨hq.1,ball_subset_ball hr1.le hq.2⟩
    have hqA := hEs (mem_image_of_mem E hq')
    have hqO := hjO hqA
    have hqL := hρL ⟨ball_subset_ball hrρ hq.2,hq'⟩
    refine ⟨hqA,fun h => hqL ((hcut _ hqO).1 ?_)⟩
    have he : localCoord F (j (E q)) = E q := hfj hqA
    rwa [he]
  have hg' : Tendsto g (𝓝[P] x) (𝓝[O] y) := by
    rw [nhdsWithin]
    exact le_inf hg (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin hgO)))
  have hEapp' : ∀ᶠ z in 𝓝[P] x, v z ∈ E '' (H ∩ D) := by
    filter_upwards [hg' hEapp,self_mem_nhdsWithin] with z hz hzP
    exact hEq hzP ▸ hz
  exact N30_1RetainedBank.oneSidedAccess_of_available_subside hB hx hvc hvB hcFin E hs hst ht hsimple
    (hE0.trans hyx) hEbank hEapp' hr hr1 hsmall

end IGBlueprint.Lib.N30_1HiddenBank
