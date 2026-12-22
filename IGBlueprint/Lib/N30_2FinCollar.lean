import IGBlueprint.Lib.N30_2FinSmooth

/-! Smooth windows, part 3: only finitely many components of the cut window touch its boundary
(Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

namespace Pieces

variable {U K : Set ℂ} {k : ℂ} (S : Pieces U K k)

/-- The outer annulus of a piece, in plane coordinates. -/
def ann (i : Fin S.l) : Set ℂ := S.back i '' {v | S.ρ i < ‖v‖ ∧ ‖v‖ < 1}

theorem isPreconnected_annulus {a : ℝ} (ha : 0 < a) : IsPreconnected {v : ℂ | a < ‖v‖ ∧ ‖v‖ < 1} := by
  have h : {v : ℂ | a < ‖v‖ ∧ ‖v‖ < 1} = (fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2) '' (Ioo a 1 ×ˢ univ) := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖v‖, Complex.arg v), ⟨⟨h1, h2⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I v⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
      have : ‖(s:ℂ) * cis t‖ = s := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans hs.1),
          show ‖cis t‖ = 1 from Complex.norm_exp_ofReal_mul_I t, mul_one]
      change a < ‖(s:ℂ) * cis t‖ ∧ ‖(s:ℂ) * cis t‖ < 1
      rw [this]; exact hs
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ ?_
  unfold cis
  fun_prop

theorem isPreconnected_ann (i : Fin S.l) : IsPreconnected (S.ann i) :=
  (isPreconnected_annulus (S.pos i)).image _ ((S.continuousOn_back i).mono fun _ hv => ⟨hv.1.le, hv.2⟩)

theorem ann_subset_V (i : Fin S.l) : S.ann i ⊆ S.V := by
  rintro _ ⟨v, hv, rfl⟩
  exact S.back_mem_V hv.1 hv.2

theorem ann_disjoint (i : Fin S.l) : Disjoint (S.ann i) K := by
  rw [Set.disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ hK
  exact S.avoid i _ ((S.conf i).2.mapsTo (by simpa using hv.2)) _ hK (S.toPole_back hv.1.le hv.2)

/-- A base point of each annulus. -/
def base (i : Fin S.l) : ℂ := S.back i (((S.ρ i + 1)/2 : ℝ) : ℂ)

theorem base_mem (i : Fin S.l) : S.base i ∈ S.ann i := by
  refine ⟨_, ?_, rfl⟩
  have h1 := S.pos i
  have h2 := S.lt_one i
  rw [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  constructor <;> linarith

/-- Near a boundary point the window lies in the annulus. -/
theorem ann_nhds {y : ℂ} (hy : y ∈ frontier S.V) : ∃ i, ∃ N ∈ 𝓝 y, N ∩ S.V ⊆ S.ann i := by
  rw [S.frontier_V] at hy
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  have hnb := S.norm_bd i t
  let B : Set ℂ := ball 0 1
  have hO : IsOpen (S.φ i '' B) := S.isOpen_image i isOpen_ball subset_rfl
  have hc : Continuous fun z => toPole k (pt z) := (toPole k).continuous.comp OnePoint.continuous_coe
  refine ⟨i, (fun z => toPole k (pt z)) ⁻¹' (pt '' (S.φ i '' B)), ?_, ?_⟩
  · refine hc.continuousAt.preimage_mem_nhds ((OnePoint.isOpenMap_coe _ hO).mem_nhds ?_)
    change toPole k (pt (S.bd i t)) ∈ _
    rw [show toPole k (pt (S.bd i t)) = _ from S.toPole_back hnb.ge (hnb.trans_lt (S.lt_one i))]
    exact ⟨_, ⟨_, by rw [mem_ball, dist_zero_right, hnb]; exact S.lt_one i, rfl⟩, rfl⟩
  · rintro z ⟨⟨_, ⟨v, hv, rfl⟩, he⟩, hzV⟩
    have hv1 : ‖v‖ < 1 := by simpa [B] using hv
    have hv2 : S.ρ i < ‖v‖ := by
      by_contra hcon
      exact hzV ⟨S.φ i v, mem_iUnion.2 ⟨i, v, by simpa using not_lt.1 hcon, rfl⟩, he⟩
    refine ⟨v, ⟨hv2, hv1⟩, pt_injective ((toPole k).injective ?_)⟩
    rw [S.toPole_back hv2.le hv1, he]

end Pieces

theorem connectedComponentIn_eq_of_clopen {W A : Set ℂ} {z : ℂ} (hzA : z ∈ A) (hA : A ⊆ W)
    (hAc : IsPreconnected A) (hAo : IsOpen A) (hcl : ∀ y ∈ closure A, y ∈ W → y ∈ A) :
    connectedComponentIn W z = A := by
  refine Subset.antisymm ?_ (hAc.subset_connectedComponentIn hzA hA)
  have hsub : connectedComponentIn W z ⊆ A ∪ (closure A)ᶜ := fun y hy => by
    by_cases h : y ∈ closure A
    · exact Or.inl (hcl y h (connectedComponentIn_subset _ _ hy))
    · exact Or.inr h
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun y h1 h2 => h2 (subset_closure h1)) hsub ⟨z, mem_connectedComponentIn (hA hzA), hzA⟩

/-- **Smooth windows.** A compact subset of a planar region lies in a compactly contained window
with smooth boundary, and every component of the window off the compact set is a component of
the region off the compact set, or one of finitely many others. -/
theorem exists_smooth_window {U : Window} (hUc : IsConnected (points U)) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points U) : ∃ V : Window, insideCompactly V U ∧ smoothBoundary V ∧ K ⊆ points V ∧
      ∃ T : Set ℂ, T.Finite ∧ ∀ z ∈ points V \ K,
        connectedComponentIn (points V \ K) z = connectedComponentIn (points U \ K) z ∨
        ∃ s ∈ T, connectedComponentIn (points V \ K) z = connectedComponentIn (points V \ K) s := by
  obtain ⟨K', hK'c, hK'con, hK'n, hKK', hK'U⟩ := exists_connected_superset U.isOpen hUc hK hKU
  obtain ⟨k, hk⟩ := hK'con.nonempty
  obtain ⟨S⟩ := exists_piecesData U.isOpen hK'c hK'con hK'n hK'U hk
  let V : Window := ⟨S.V, S.isOpen_V⟩
  have hclV : closure S.V ⊆ points U := S.closure_V_subset.trans S.V'_subset
  refine ⟨V, ⟨S.isCompact_V'.of_isClosed_subset isClosed_closure S.closure_V_subset, hclV⟩,
    ⟨S.l, S.bd, S.frontier_V, fun i j hij => S.disjoint_bd hij, S.bd_props⟩, hKK'.trans S.subset_V,
    range S.base, finite_range _, fun z hz => ?_⟩
  change connectedComponentIn (S.V \ K) z = _ ∨ ∃ s ∈ range S.base, connectedComponentIn (S.V \ K) z = _
  have hWo : IsOpen (S.V \ K) := S.isOpen_V.sdiff hK.isClosed
  set A := connectedComponentIn (S.V \ K) z with hA
  have hzA : z ∈ A := mem_connectedComponentIn hz
  have hAW : A ⊆ S.V \ K := connectedComponentIn_subset _ _
  by_cases hfr : ∃ y ∈ closure A, y ∈ frontier S.V
  · right
    obtain ⟨y, hyA, hy⟩ := hfr
    obtain ⟨i, N, hN, hNV⟩ := S.ann_nhds hy
    obtain ⟨w, hwN, hwA⟩ := mem_closure_iff_nhds.1 hyA N hN
    have hw : w ∈ S.ann i := hNV ⟨hwN, (hAW hwA).1⟩
    have hann : S.ann i ⊆ S.V \ K := fun v hv => ⟨S.ann_subset_V i hv, fun h =>
      Set.disjoint_left.1 (S.ann_disjoint i) hv (hKK' h)⟩
    have h1 : S.ann i ⊆ connectedComponentIn (S.V \ K) w :=
      (S.isPreconnected_ann i).subset_connectedComponentIn hw hann
    refine ⟨S.base i, mem_range_self i, ?_⟩
    rw [hA, connectedComponentIn_eq hwA, connectedComponentIn_eq (h1 (S.base_mem i))]
    rfl
  · left
    push Not at hfr
    refine (connectedComponentIn_eq_of_clopen hzA (hAW.trans (sdiff_subset_sdiff_left
      (subset_closure.trans hclV))) isPreconnected_connectedComponentIn hWo.connectedComponentIn fun y hy hyW => ?_).symm
    have hyV : y ∈ S.V := by
      by_contra hcon
      refine hfr y hy ⟨closure_mono (hAW.trans sdiff_subset) hy, ?_⟩
      rwa [S.isOpen_V.interior_eq]
    obtain ⟨w, hwy, hwA⟩ := mem_closure_iff_nhds.1 hy _
      (hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn (⟨hyV, hyW.2⟩ : y ∈ S.V \ K)))
    have h1 : connectedComponentIn (S.V \ K) y = A := by
      rw [hA, connectedComponentIn_eq hwy, connectedComponentIn_eq hwA]
    exact h1 ▸ mem_connectedComponentIn (⟨hyV, hyW.2⟩ : y ∈ S.V \ K)

end IGBlueprint.Lib.N30_2Fin
