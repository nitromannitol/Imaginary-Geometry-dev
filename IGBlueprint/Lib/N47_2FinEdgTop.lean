import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N74_1Full
import QuantumZipper.Proofs.Complex.TopoJaniszewski
import QuantumZipper.Proofs.Complex.TopoSep

/-!
# Node 47.2: filled sets on the sphere

* `fill_eq`: a closed set with connected complement around a set which contains its frontier is the filled set.
* `fill_union`: two compact sets with connected intersection are filled one by one (Janiszewski).
* `no_cut`: at a cut point of a filled path the frontier has no two sides joined inside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

theorem isOpen_comp {A : Set Sph} (hA : IsOpen A) (z : Sph) : IsOpen (connectedComponentIn A z) := hA.connectedComponentIn

theorem compl_fill (A : Set Sph) : (planarFill A)ᶜ = connectedComponentIn Aᶜ pole := compl_compl _

theorem isClosed_fill {A : Set Sph} (hA : IsClosed A) : IsClosed (planarFill A) := (isOpen_comp hA.isOpen_compl _).isClosed_compl

theorem subset_fill (A : Set Sph) : A ⊆ planarFill A := fun _ hx h => connectedComponentIn_subset _ _ h hx

/-- The frontier of a component of an open set is off the set. -/
theorem frontier_comp {A : Set Sph} (hA : IsOpen A) {z w : Sph} (hw : w ∈ frontier (connectedComponentIn A z)) : w ∉ A := by
  intro h
  rw [(isOpen_comp hA z).frontier_eq] at hw
  obtain ⟨y, h1, h2⟩ := _root_.mem_closure_iff.1 hw.1 _ (isOpen_comp hA w) (mem_connectedComponentIn h)
  rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1] at hw
  exact hw.2 (mem_connectedComponentIn h)

/-- Off the set, the filled set is open. -/
theorem open_fill_diff {A : Set Sph} (hA : IsClosed A) : IsOpen (planarFill A \ A) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h1, h2⟩
  refine mem_of_superset ((isOpen_comp hA.isOpen_compl x).mem_nhds (mem_connectedComponentIn h2)) fun y hy => ⟨fun h => h1 ?_, connectedComponentIn_subset _ _ hy⟩
  rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn h2

theorem frontier_fill {A : Set Sph} (hA : IsClosed A) : frontier (planarFill A) ⊆ A := fun x hx => by
  by_contra h
  rw [← frontier_compl, compl_fill] at hx
  exact frontier_comp hA.isOpen_compl hx h

/-- **A closed set with connected complement is the filled set of each part which contains its frontier.** -/
theorem fill_eq {F T : Set Sph} (hF : IsClosed F) (hc : IsPreconnected Fᶜ) (hp : pole ∉ F) (hT : T ⊆ F) (hfr : frontier F ⊆ T) :
    planarFill T = F := by
  have hpT : pole ∈ Tᶜ := fun h => hp (hT h)
  apply compl_injective
  rw [compl_fill]
  refine Subset.antisymm ?_ (hc.subset_connectedComponentIn hp (compl_subset_compl.2 hT))
  refine N14_1.subset_of_frontier isPreconnected_connectedComponentIn hF.isOpen_compl (fun x hx h => ?_)
    ⟨pole, mem_connectedComponentIn hpT, hp⟩
  rw [frontier_compl] at h
  exact connectedComponentIn_subset _ _ hx (hfr h)

/-! ### The plane and the sphere -/

/-- The filled set in the plane: the complement of the far component. -/
theorem fill_plane {K : Set ℂ} (hK : IsCompact K) {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R) {a : ℂ} (ha : R < ‖a‖) (b : ℂ) :
    pt b ∉ planarFill (pt '' K) ↔ b ∈ connectedComponentIn Kᶜ a := by
  have hfar : IsPreconnected {z : ℂ | R < ‖z‖} := QuantumZipper.CA.Topo.isPreconnected_setOf_lt_norm R
  have hsub : {z : ℂ | R < ‖z‖} ⊆ Kᶜ := fun z hz h => (hR z h).not_gt hz
  have hcomp : {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn Kᶜ a := hfar.subset_connectedComponentIn ha hsub
  have hcl : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have hp : pole ∈ (pt '' K)ᶜ := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  have haK : a ∈ Kᶜ := hsub ha
  have hmem : ∀ {w : ℂ}, w ∈ Kᶜ → pt w ∈ (pt '' K)ᶜ := by
    rintro w hw ⟨z, hz, h⟩; exact hw (OnePoint.coe_injective h ▸ hz)
  have hopen : ∀ w, IsOpen (connectedComponentIn Kᶜ w) := fun w => hK.isClosed.isOpen_compl.connectedComponentIn
  set E : Set Sph := insert pole (pt '' connectedComponentIn Kᶜ a) with hE
  have hE' : pt ⁻¹' E = connectedComponentIn Kᶜ a := by
    ext z
    constructor
    · rintro (h | ⟨w, hw, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty z)
      · exact OnePoint.coe_injective h ▸ hw
    · exact fun h => Or.inr ⟨z, h, rfl⟩
  have hEo : IsOpen E := by
    refine OnePoint.isOpen_def.2 ⟨fun _ => ?_, ?_⟩
    · show IsCompact (pt ⁻¹' E)ᶜ
      rw [hE']
      refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (hopen a).isClosed_compl fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      exact not_lt.1 fun h => hz (hcomp h)
    · show IsOpen (pt ⁻¹' E)
      rw [hE']; exact hopen a
  have hEfr : ∀ x ∈ (pt '' K)ᶜ, x ∉ frontier E := fun x hx h => by
    rw [hEo.frontier_eq] at h
    induction x using OnePoint.rec with
    | infty => exact h.2 (Or.inl rfl)
    | coe w =>
      have hw : w ∈ Kᶜ := fun hw => hx ⟨w, hw, rfl⟩
      obtain ⟨y, ⟨v, hv, rfl⟩, h2⟩ := _root_.mem_closure_iff.1 h.1 _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hopen w))
        ⟨w, mem_connectedComponentIn hw, rfl⟩
      have h3 : v ∈ connectedComponentIn Kᶜ a := hE' ▸ h2
      exact h.2 (Or.inr ⟨w, by rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq hv]; exact mem_connectedComponentIn hw, rfl⟩)
  have hsubE : connectedComponentIn (pt '' K)ᶜ pole ⊆ E :=
    N14_1.subset_of_frontier isPreconnected_connectedComponentIn hEo
      (fun x hx => hEfr x (connectedComponentIn_subset _ _ hx)) ⟨pole, mem_connectedComponentIn hp, Or.inl rfl⟩
  rw [← mem_compl_iff, compl_fill]
  constructor
  · intro h
    exact hE' ▸ (hsubE h : b ∈ pt ⁻¹' E)
  · intro h
    have hEc : IsPreconnected E := by
      have h1 : IsPreconnected (pt '' connectedComponentIn Kᶜ a) :=
        isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
      refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
      rw [_root_.mem_closure_iff]
      intro O hO hpO
      by_contra hne
      have h2 : IsCompact (pt ⁻¹' O)ᶜ := (OnePoint.isOpen_def.1 hO).1 hpO
      obtain ⟨M, hM⟩ := h2.isBounded.exists_norm_le
      have h3 : ((|M| + |R| + 1 : ℝ) : ℂ) ∈ pt ⁻¹' O := by
        by_contra h
        have := hM _ h
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
        linarith [le_abs_self M, abs_nonneg R]
      refine hne ⟨_, h3, ⟨_, hcomp ?_, rfl⟩⟩
      show R < ‖_‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self R, abs_nonneg M]
    have hEK : E ⊆ (pt '' K)ᶜ := by
      rintro _ (rfl | ⟨w, hw, rfl⟩)
      · exact hp
      · exact hmem (connectedComponentIn_subset _ _ hw)
    exact hEc.subset_connectedComponentIn (Or.inl rfl) hEK (Or.inr ⟨b, h, rfl⟩)

theorem fill_mono {A B : Set Sph} (h : A ⊆ B) : planarFill A ⊆ planarFill B :=
  compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h))

theorem pole_not_mem_fill' {A : Set Sph} (h : pole ∉ A) : pole ∉ planarFill A := fun h1 => h1 (mem_connectedComponentIn h)

/-- **Janiszewski's theorem for filled sets.** -/
theorem fill_union {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hpA : pole ∉ A) (hpB : pole ∉ B)
    (hAB : IsPreconnected (A ∩ B)) : planarFill (A ∪ B) = planarFill A ∪ planarFill B := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (fill_mono subset_union_left) (fill_mono subset_union_right))
  by_contra hn
  rw [mem_union, not_or] at hn
  have key : ∀ {A : Set Sph}, IsClosed A → pole ∉ A → IsCompact (pt ⁻¹' A) ∧ pt '' (pt ⁻¹' A) = A := fun {A} hA hp => by
    have h1 : A ⊆ range pt := fun x hx => by
      induction x using OnePoint.rec with
      | infty => exact absurd hx hp
      | coe w => exact mem_range_self w
    exact ⟨OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hA.isCompact h1, image_preimage_eq_of_subset h1⟩
  obtain ⟨kA, eA⟩ := key hA hpA
  obtain ⟨kB, eB⟩ := key hB hpB
  have hpU : pole ∉ planarFill (A ∪ B) := pole_not_mem_fill' (by rintro (h | h); exacts [hpA h, hpB h])
  induction x using OnePoint.rec with
  | infty => exact hpU hx
  | coe b =>
    obtain ⟨R, hR⟩ := (kA.union kB).isBounded.exists_norm_le
    obtain ⟨a, ha⟩ : ∃ a : ℂ, R < ‖a‖ := ⟨((|R| + 1 : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_abs_self R]⟩
    have hbA : b ∈ connectedComponentIn (pt ⁻¹' A)ᶜ a :=
      (fill_plane kA (fun z hz => hR z (Or.inl hz)) ha b).1 (by rw [eA]; exact hn.1)
    have hbB : b ∈ connectedComponentIn (pt ⁻¹' B)ᶜ a :=
      (fill_plane kB (fun z hz => hR z (Or.inr hz)) ha b).1 (by rw [eB]; exact hn.2)
    have hint : IsPreconnected (pt ⁻¹' A ∩ pt ⁻¹' B) := by
      rw [← preimage_inter]
      refine hAB.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap fun x hx => ?_
      rw [← eA] at hx
      obtain ⟨⟨w, -, rfl⟩, -⟩ := hx
      exact mem_range_self w
    have ha' : a ∉ pt ⁻¹' A ∪ pt ⁻¹' B := fun h => (hR a h).not_gt ha
    have hb' : b ∉ pt ⁻¹' A ∪ pt ⁻¹' B := by
      rintro (h | h)
      · exact connectedComponentIn_subset _ _ hbA h
      · exact connectedComponentIn_subset _ _ hbB h
    have h1 := QuantumZipper.CA.Topo.janiszewski kA kB hint ha' hb' hbA hbB
    have h2 := (fill_plane (kA.union kB) hR ha b).2 h1
    rw [image_union, eA, eB] at h2
    exact h2 hx

/-- **No cut point between two sides of the frontier.** -/
theorem no_cut {A₁ A₂ N : Set Sph} {x y z : Sph} (h₁ : IsClosed A₁) (h₂ : IsClosed A₂) (hp₁ : pole ∉ A₁) (hp₂ : pole ∉ A₂)
    (hz : A₁ ∩ A₂ = {z}) (c₁ : IsPreconnected (A₁ \ {z})) (c₂ : IsPreconnected (A₂ \ {z})) (hN : IsPreconnected N)
    (hNF : N ⊆ planarFill (A₁ ∪ A₂) \ {z}) (hy : y ∈ N ∩ A₁) (hyf : y ∈ frontier (planarFill (A₁ ∪ A₂)))
    (hx : x ∈ N ∩ A₂) (hxf : x ∈ frontier (planarFill (A₁ ∪ A₂))) : False := by
  have hzz : z ∈ A₁ ∩ A₂ := hz ▸ mem_singleton z
  have hU := fill_union h₁ h₂ hp₁ hp₂ (hz ▸ isPreconnected_singleton)
  have hzp : z ≠ pole := fun h => hp₁ (h ▸ hzz.1)
  -- one piece does not lie in a hole of the other
  have key : ∀ {A B : Set Sph}, IsClosed A → A ∩ B = {z} → IsPreconnected (B \ {z}) → planarFill A ⊆ planarFill (A₁ ∪ A₂) →
      ∀ {w}, w ∈ B → w ≠ z → w ∈ frontier (planarFill (A₁ ∪ A₂)) → ∀ v ∈ B, v ≠ z → v ∉ planarFill A := by
    intro A B hA hAB hc hsub w hw hwz hwf v hv hvz hvF
    have hoff : ∀ {u}, u ∈ B → u ≠ z → u ∈ Aᶜ := fun {u} hu huz h => huz (mem_singleton_iff.1 (hAB ▸ ⟨h, hu⟩))
    have h1 : w ∈ planarFill A := by
      by_contra h
      refine absurd hvF (not_not.2 (?_ : v ∈ connectedComponentIn Aᶜ pole))
      have h2 : w ∈ connectedComponentIn Aᶜ pole := not_not.1 h
      rw [connectedComponentIn_eq h2]
      exact hc.subset_connectedComponentIn ⟨hw, hwz⟩ (fun u hu => hoff hu.1 hu.2) ⟨hv, hvz⟩
    have h2 : w ∈ interior (planarFill (A₁ ∪ A₂)) :=
      interior_mono hsub (interior_maximal sdiff_subset (open_fill_diff hA) ⟨h1, hoff hw hwz⟩)
    exact hwf.2 h2
  have k₁ := key h₁ hz c₂ (fill_mono subset_union_left) hx.2 (hNF hx.1).2 hxf
  have k₂ := key h₂ (by rw [inter_comm]; exact hz) c₁ (fill_mono subset_union_right) hy.2 (hNF hy.1).2 hyf
  obtain ⟨w, hwN, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 hN _ _ (isClosed_fill h₁) (isClosed_fill h₂)
    (fun v hv => hU ▸ (hNF hv).1) ⟨y, hy.1, subset_fill _ hy.2⟩ ⟨x, hx.1, subset_fill _ hx.2⟩
  have hwz : w ≠ z := (hNF hwN).2
  have w₁ : w ∈ A₁ᶜ := fun h => k₂ w h hwz hw₂
  have w₂ : w ∈ A₂ᶜ := fun h => k₁ w h hwz hw₁
  have hin : ∀ {A : Set Sph}, IsClosed A → w ∈ planarFill A → connectedComponentIn Aᶜ w ⊆ planarFill A := fun {A} _ hw u hu h => hw (by
    rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hu]
    exact mem_connectedComponentIn (by_contra fun h' => by
      rw [connectedComponentIn_eq_empty h'] at hu; exact hu))
  have s₁ : connectedComponentIn A₁ᶜ w ⊆ connectedComponentIn A₂ᶜ w :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn w₁) fun u hu h => by
      have h1 : u ≠ z := fun e => connectedComponentIn_subset _ _ hu (e ▸ hzz.1)
      exact k₁ u h h1 (hin h₁ hw₁ hu)
  have s₂ : connectedComponentIn A₂ᶜ w ⊆ connectedComponentIn A₁ᶜ w :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn w₂) fun u hu h => by
      have h1 : u ≠ z := fun e => connectedComponentIn_subset _ _ hu (e ▸ hzz.2)
      exact k₂ u h h1 (hin h₂ hw₂ hu)
  have e : connectedComponentIn A₁ᶜ w = connectedComponentIn A₂ᶜ w := Subset.antisymm s₁ s₂
  have hall : ({z}ᶜ : Set Sph) ⊆ connectedComponentIn A₁ᶜ w := by
    refine N14_1.subset_of_frontier (N74_1Full.isPreconnected_compl_singleton z) (isOpen_comp h₁.isOpen_compl w) (fun u hu hf => hu ?_)
      ⟨w, hwz, mem_connectedComponentIn w₁⟩
    have f₁ := not_not.1 (frontier_comp h₁.isOpen_compl hf)
    rw [e] at hf
    have f₂ := not_not.1 (frontier_comp h₂.isOpen_compl hf)
    rw [← hz]; exact ⟨f₁, f₂⟩
  exact pole_not_mem_fill' hp₁ (hin h₁ hw₁ (hall hzp.symm))

end IGBlueprint.Lib.N47_2Fin
