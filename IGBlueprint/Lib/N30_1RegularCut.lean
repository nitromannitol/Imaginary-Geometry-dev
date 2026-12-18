import IGBlueprint.Lib.N30_1VisitSubdivision
import IGBlueprint.Lib.N30_1BlockLift
import IGBlueprint.Lib.N30_1LiftFamily
import IGBlueprint.Lib.N30_1LiftedCutStep

/-! The full deterministic finite-arc induction step for a new simple
record under the finite exceptional-time and retained-side contact
hypotheses. The actual finite lifted block family is constructed from
the visit times, rather than imposed as separate geometry. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N30_1RegularCut

/-- A new simple recorded arc preserves finite exceptions when
only finitely many times can bound visits to the old face and every
other contact has a consistent retained-side approach. Circular
uniformization and finite fibers of the two actual faces are supplied
explicitly. -/
theorem finiteExceptions_after_regular_cut {m l : ℕ} {c : Fin m → Curve} {V : Window}
    {A B O P : Set ℂ} {F G : SphereMap}
    (a : Fin l → ℂ) (R : Fin l → ℝ) (hR : ∀ j, 0 < R j ∧ closedBall (a j) (R j) ⊆ D)
    (hdis : ∀ i j, i ≠ j → Disjoint (closedBall (a i) (R i)) (closedBall (a j) (R j)))
    (hO : O = D \ ⋃ j, closedBall (a j) (R j))
    (hP : circularDomain P) (hF : Extended F (pt '' O) (pt '' A))
    (hG : Extended G (pt '' P) (pt '' B))
    (hAc : IsCompact (closure A)) (hBc : IsCompact (closure B))
    (hOld : {x ∈ frontier O | localCoord F x ∉ frontier (points V) ∧
      ¬∃ i, oneSidedAccess (c i) A O (localCoord F) x}.Finite)
    (hfinOld : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite)
    (hfinNew : ∀ p ∈ frontier B, (frontier P ∩ (localCoord G) ⁻¹' {p}).Finite)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (i : Fin m) (hd : (c i).Simple)
    {E : Set ℝ} (hE : E.Finite)
    (hfront : frontier (closure (Ioo 0 1 ∩ (value ∘ (c i).run) ⁻¹' A)) ⊆ E)
    (hreg : ∀ τ ∈ Ioo 0 1 ∩ closure (Ioo 0 1 ∩ (value ∘ (c i).run) ⁻¹' A),
      τ ∉ E → value ((c i).run τ) ∉ A →
      ∃ x ∈ frontier O, localCoord F x = value ((c i).run τ) ∧
        ∃ H₀ : ℂ ≃ₜ ℂ, H₀ 0 = localCoord F x ∧ H₀ '' (H ∩ D) ⊆ A ∧
          (∀ᶠ z in 𝓝[O] x, localCoord F z ∈ H₀ '' (H ∩ D)) ∧
          ∀ᶠ v in 𝓝[Ioo 0 1 ∩ (value ∘ (c i).run) ⁻¹' A] τ,
            value ((c i).run v) ∈ H₀ '' (H ∩ D))
    (hB : IsComp (A \ (c i).finiteTrace) B) :
    finiteExceptions c V B := by
  let d := c i
  let w := value ∘ d.run
  let U := Ioo 0 1 ∩ w ⁻¹' A
  obtain ⟨-,hwc,hwi,-,-,-⟩ := N30_1DiskExceptions.planar_record_data hd (hfin i)
  have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  have hUo : IsOpen U := (hwc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hAo
  have hUI : U ⊆ Icc 0 1 := inter_subset_left.trans Ioo_subset_Icc_self
  have hOc : IsCompact (closure O) := by
    rw [hO]
    exact (isBounded_ball.subset sdiff_subset).isCompact_closure
  obtain ⟨T,hT,hTprop,hTpair,hTcover⟩ := N30_1VisitSubdivision.exists_visit_blocks hUo hUI hE hfront
  have hTbound : ∀ q ∈ T, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 :=
    fun q h => ⟨(hTprop q h).1,(hTprop q h).2.1,(hTprop q h).2.2.1⟩
  have hLift (q : T) :
      ∃ u : ℝ → ℂ, ContinuousOn u (Icc q.1.1 q.1.2) ∧
        MapsTo u (Icc q.1.1 q.1.2) (closure O) ∧
        EqOn ((localCoord F) ∘ u) w (Icc q.1.1 q.1.2) ∧
        InjOn u (Icc q.1.1 q.1.2) ∧ MapsTo u (Ioo q.1.1 q.1.2 ∩ w ⁻¹' A) O := by
    obtain ⟨hs,hst,ht,hsub,hgap⟩ := hTprop q.1 q.2
    have hI : Icc q.1.1 q.1.2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
    have hI' : Ioo q.1.1 q.1.2 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hs ht
    have hEq : Ioo q.1.1 q.1.2 ∩ U = Ioo q.1.1 q.1.2 ∩ w ⁻¹' A := by
      ext z
      constructor
      · rintro ⟨hz,hzU⟩
        exact ⟨hz,hzU.2⟩
      · rintro ⟨hz,hzA⟩
        exact ⟨hz,hI' hz,hzA⟩
    have hDenseInt : Ioo q.1.1 q.1.2 ⊆ closure (Ioo q.1.1 q.1.2 ∩ w ⁻¹' A) := by
      intro z hz
      have h := isOpen_Ioo.inter_closure (t := U) ⟨hz,hsub (Ioo_subset_Icc_self hz)⟩
      rwa [hEq] at h
    have hDense : Icc q.1.1 q.1.2 ⊆ closure (Ioo q.1.1 q.1.2 ∩ w ⁻¹' A) := by
      rw [← closure_Ioo hst.ne]
      exact closure_minimal hDenseInt isClosed_closure
    refine N30_1BlockLift.exists_lift_of_visit_block hF hAc hOc hfinOld hst
      (hwc.mono hI) (hwi.mono hI) hDense ?_
    intro τ hτ hn
    obtain ⟨x,hx,hxEq,H₀,hH0,hHs,hHapp,hvisit⟩ := hreg τ
      ⟨hI' hτ,hsub (Ioo_subset_Icc_self hτ)⟩ (fun h => disjoint_left.1 hgap hτ h) hn
    have hwithin : Ioo q.1.1 q.1.2 ∩ w ⁻¹' A ⊆ U := fun z hz => ⟨hI' hz.1,hz.2⟩
    exact ⟨x,hx,hxEq,H₀,hH0,hHs,hHapp,hvisit.filter_mono (nhdsWithin_mono τ hwithin)⟩
  choose u huc huO huEq hui huVisits using hLift
  have hcover (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (htA : w t ∈ A) :
      ∃ q ∈ T, t ∈ Icc q.1 q.2 := by
    have htcl : t ∈ closure (Ioo (0 : ℝ) 1) := (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm ▸ ht
    have : NeBot (𝓝[Ioo (0 : ℝ) 1] t) := mem_closure_iff_nhdsWithin_neBot.1 htcl
    have htA' : ∀ᶠ z in 𝓝[Ioo (0 : ℝ) 1] t, w z ∈ A :=
      ((hwc t ht).mono Ioo_subset_Icc_self).tendsto.eventually (hAo.mem_nhds htA)
    have hlim : Tendsto id (𝓝[Ioo (0 : ℝ) 1] t) (𝓝 t) := nhdsWithin_le_nhds
    have htU : t ∈ closure U := mem_closure_of_tendsto hlim
      (by filter_upwards [self_mem_nhdsWithin,htA'] with z hz hzA; exact ⟨hz,hzA⟩)
    obtain ⟨q,hq,htq⟩ := mem_iUnion₂.1 (hTcover ▸ htU)
    exact ⟨q,hq,htq⟩
  obtain ⟨n,s,t,v,hpart,hdata,hblock,hpair,hcut⟩ :=
    N30_1LiftFamily.exists_canonical_block_family hd (hfin i) hF hAc a R (fun j => (hR j).2) hdis
      hT hTbound hTpair u huc hui huO huEq hcover
  exact N30_1LiftedCutStep.finiteExceptions_after_lifted_blocks a R hR hO hP hF hG
    hAc hBc hOld hfinOld hfinNew hfin v (fun j => (hdata j).1) (fun j => (hdata j).2.1)
    (fun j => (hdata j).2.2.1) hblock hpair (fun _ => i) s t hpart
    (fun j => (hdata j).2.2.2) hcut hB

end IGBlueprint.Lib.N30_1RegularCut
