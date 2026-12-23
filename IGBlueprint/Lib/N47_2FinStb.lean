import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N74_1Cross
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 47.2: a fresh entry into a disk is a stable time

`jan_sph` is Janiszewski's theorem for compact plane sets on the sphere. `stableStep`: the tip `r.tip t` at the first entry
into a disk is not on the path before `t`. So for `s` near `t` the piece of the path between a time `s₀ < t` and `max s t`
lies near the tip and meets the path up to `min s t` in the connected piece from `s₀` to `min s t`; by Janiszewski's theorem
the short piece does not separate points away from the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

theorem pt_mem_image {A : Set ℂ} {z : ℂ} : pt z ∈ pt '' A ↔ z ∈ A :=
  ⟨fun ⟨_, h, he⟩ => OnePoint.coe_injective he ▸ h, fun h => ⟨z, h, rfl⟩⟩

theorem pole_not_image {A : Set ℂ} : pole ∉ pt '' A := fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he

theorem comp_sub {A : Set ℂ} (x : ℂ) : pt '' connectedComponentIn Aᶜ x ⊆ connectedComponentIn (pt '' A)ᶜ (pt x) := by
  rw [HydroTrack.pt_image_connectedComponentIn]
  refine connectedComponentIn_mono _ ?_
  rintro _ ⟨z, hz, rfl⟩ h
  exact hz (pt_mem_image.1 h)

theorem out_ne (R : ℝ) (hR : 0 ≤ R) : ((closedBall (0 : ℂ) R)ᶜ).Nonempty := by
  refine ⟨((R + 1 : ℝ) : ℂ), fun h => ?_⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
  linarith

/-- The outside of a disk is connected on the sphere. -/
theorem out_conn (c : ℂ) {R : ℝ} (hR : 0 ≤ R) : IsPreconnected (insert pole (pt '' (closedBall c R)ᶜ)) := by
  have h1 : IsPreconnected (closedBall c R)ᶜ := N74_1Cross.isPreconnected_compl_closedBall c hR
  refine (h1.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
    (insert_subset ?_ subset_closure)
  have hlim : Tendsto (fun s : ℝ => pt (c + (s : ℂ))) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact]
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop c ?_
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs]; rfl
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop R] with s hs
  refine ⟨_, fun h => ?_, rfl⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (hR.trans hs.le)] at h
  linarith

/-- A bounded component of the plane is a component of the sphere. -/
theorem comp_bdd {A : Set ℂ} (hA : IsCompact A) {x y : ℂ} (hx : x ∉ A)
    (hb : Bornology.IsBounded (connectedComponentIn Aᶜ x)) (h : pt y ∈ connectedComponentIn (pt '' A)ᶜ (pt x)) :
    y ∈ connectedComponentIn Aᶜ x := by
  set E := connectedComponentIn Aᶜ x
  have hEo : IsOpen E := hA.isClosed.isOpen_compl.connectedComponentIn
  have hxE : x ∈ E := mem_connectedComponentIn hx
  have hcl : IsCompact (closure E) := hb.isCompact_closure
  have hclE : closure E ⊆ E ∪ A := fun z hz => by
    by_cases hzA : z ∈ A
    · exact Or.inr hzA
    · left
      have h1 : IsPreconnected (insert z E) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
      exact h1.subset_connectedComponentIn (Or.inr hxE)
        (insert_subset hzA (connectedComponentIn_subset _ _)) (Or.inl rfl)
  by_contra hy
  have h2 := (isPreconnected_connectedComponentIn (F := (pt '' A)ᶜ) (x := pt x)).subset_or_subset
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hEo) (hcl.image OnePoint.continuous_coe).isClosed.isOpen_compl
    (disjoint_left.2 fun _ h1 h2 => h2 (image_mono subset_closure h1)) (fun z hz => by
      by_cases h1 : z ∈ pt '' closure E
      · obtain ⟨w, hw, rfl⟩ := h1
        rcases hclE hw with h1 | h1
        · exact Or.inl ⟨w, h1, rfl⟩
        · exact (connectedComponentIn_subset _ _ hz ⟨w, h1, rfl⟩).elim
      · exact Or.inr h1)
  rcases h2 with h2 | h2
  · exact hy (pt_mem_image.1 (h2 h))
  · exact h2 (mem_connectedComponentIn fun h => hx (pt_mem_image.1 h)) ⟨x, subset_closure hxE, rfl⟩

/-- The components of the plane are read on the sphere. -/
theorem comp_iff {A : Set ℂ} (hA : IsCompact A) {x y : ℂ} (h : pt y ∈ connectedComponentIn (pt '' A)ᶜ (pt x)) :
    y ∈ connectedComponentIn Aᶜ x := by
  have hx : x ∉ A := fun h1 => (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩) (mem_image_of_mem _ h1)
  have hy : y ∉ A := fun h1 => connectedComponentIn_subset _ _ h (mem_image_of_mem _ h1)
  by_cases hbx : Bornology.IsBounded (connectedComponentIn Aᶜ x)
  · exact comp_bdd hA hx hbx h
  have h' : pt x ∈ connectedComponentIn (pt '' A)ᶜ (pt y) := by
    rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn fun h => hx (pt_mem_image.1 h)
  by_cases hby : Bornology.IsBounded (connectedComponentIn Aᶜ y)
  · have h1 := comp_bdd hA hy hby h'
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hy
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
  have hout : IsPreconnected (closedBall (0 : ℂ) (max R 0))ᶜ :=
    N74_1Cross.isPreconnected_compl_closedBall 0 (le_max_right _ _)
  have hsub : (closedBall (0 : ℂ) (max R 0))ᶜ ⊆ Aᶜ :=
    compl_subset_compl.2 (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have key : ∀ v, v ∉ A → ¬ Bornology.IsBounded (connectedComponentIn Aᶜ v) →
      (closedBall (0 : ℂ) (max R 0))ᶜ ⊆ connectedComponentIn Aᶜ v := fun v hv hb => by
    obtain ⟨w, hw, hwo⟩ : ∃ w ∈ connectedComponentIn Aᶜ v, w ∉ closedBall (0 : ℂ) (max R 0) := by
      by_contra! h0; exact hb (isBounded_closedBall.subset h0)
    rw [connectedComponentIn_eq hw]
    exact hout.subset_connectedComponentIn hwo hsub
  obtain ⟨p, hp⟩ := out_ne (max R 0) (le_max_right _ _)
  rw [connectedComponentIn_eq (key x hx hbx hp), ← connectedComponentIn_eq (key y hy hby hp)]
  exact mem_connectedComponentIn hy

/-- **Janiszewski's theorem on the sphere.** -/
theorem jan_sph {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hAB : IsPreconnected (A ∩ B)) {x y : Sph}
    (hx : x ∉ pt '' (A ∪ B)) (hy : y ∉ pt '' (A ∪ B)) (h1 : y ∈ connectedComponentIn (pt '' A)ᶜ x)
    (h2 : y ∈ connectedComponentIn (pt '' B)ᶜ x) : y ∈ connectedComponentIn (pt '' (A ∪ B))ᶜ x := by
  -- every point is joined to a point of the plane
  have rep : ∀ v : Sph, v ∉ pt '' (A ∪ B) → ∃ w : ℂ, pt w ∈ connectedComponentIn (pt '' (A ∪ B))ᶜ v := by
    intro v hv
    induction v using OnePoint.rec with
    | coe w => exact ⟨w, mem_connectedComponentIn hv⟩
    | infty =>
      obtain ⟨R, hR⟩ := (hA.union hB).isBounded.subset_closedBall 0
      have hR' := hR.trans (closedBall_subset_closedBall (le_max_left R 0))
      obtain ⟨p, hp⟩ := out_ne (max R 0) (le_max_right _ _)
      refine ⟨p, (out_conn 0 (le_max_right R 0)).subset_connectedComponentIn (Or.inl rfl) ?_ (Or.inr ⟨p, hp, rfl⟩)⟩
      rintro _ (rfl | ⟨w, hw, rfl⟩) h
      · exact pole_not_image h
      · exact hw (hR' (pt_mem_image.1 h))
  obtain ⟨x', hx'⟩ := rep x hx
  obtain ⟨y', hy'⟩ := rep y hy
  have move : ∀ C ⊆ A ∪ B, y ∈ connectedComponentIn (pt '' C)ᶜ x → pt y' ∈ connectedComponentIn (pt '' C)ᶜ (pt x') := by
    intro C hC h
    have hm : (pt '' (A ∪ B))ᶜ ⊆ (pt '' C)ᶜ := compl_subset_compl.2 (image_mono hC)
    rw [← connectedComponentIn_eq (connectedComponentIn_mono _ hm hx'), connectedComponentIn_eq h]
    exact connectedComponentIn_mono _ hm hy'
  have h3 := QuantumZipper.CA.Topo.janiszewski hA hB hAB (a := x') (b := y')
    (fun h => connectedComponentIn_subset _ _ hx' (pt_mem_image.2 h))
    (fun h => connectedComponentIn_subset _ _ hy' (pt_mem_image.2 h))
    (comp_iff hA (move A subset_union_left h1)) (comp_iff hB (move B subset_union_right h2))
  have h4 : pt y' ∈ connectedComponentIn (pt '' (A ∪ B))ᶜ (pt x') := comp_sub x' (mem_image_of_mem _ h3)
  rw [connectedComponentIn_eq hx', connectedComponentIn_eq h4, ← connectedComponentIn_eq hy']
  exact mem_connectedComponentIn hy

/-- **A short new piece does not separate points away from it.** -/
theorem piece_rel {f : ℝ≥0 → ℂ} (hf : Continuous f) {S : Set ℂ} (hS : IsCompact S) {c : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    {s₀ m M : ℝ≥0} (h0 : s₀ ≤ m) (hmM : m ≤ M) (hin : ∀ u ∈ Icc s₀ M, f u ∈ closedBall c δ \ S)
    (hnew : ∀ u ∈ Icc m M, f u ∉ f '' Icc 0 s₀) :
    stableAway (pt '' (f '' Icc 0 m ∪ S)) (pt '' (f '' Icc 0 M ∪ S)) (pt '' closedBall c δ) := by
  have hK : ∀ t, IsCompact (f '' Icc 0 t) := fun t => isCompact_Icc.image hf
  have hun : f '' Icc 0 M ∪ S = (f '' Icc 0 m ∪ S) ∪ f '' Icc s₀ M := by
    have h1 : f '' Icc 0 M = f '' Icc 0 m ∪ f '' Icc s₀ M := by
      rw [← image_union]
      congr 1
      ext u
      constructor
      · intro hu
        rcases le_total u m with h2 | h2
        · exact Or.inl ⟨hu.1, h2⟩
        · exact Or.inr ⟨h0.trans h2, hu.2⟩
      · rintro (hu | hu)
        · exact ⟨hu.1, hu.2.trans hmM⟩
        · exact ⟨bot_le, hu.2⟩
    rw [h1, union_right_comm]
  have hsub : f '' Icc 0 m ∪ S ⊆ f '' Icc 0 M ∪ S := by rw [hun]; exact subset_union_left
  have hint : (f '' Icc 0 m ∪ S) ∩ f '' Icc s₀ M = f '' Icc s₀ m := by
    apply Subset.antisymm
    · rintro _ ⟨h1, u, hu, rfl⟩
      rcases h1 with ⟨v, hv, he⟩ | h1
      · rcases le_total s₀ v with h2 | h2
        · exact ⟨v, ⟨h2, hv.2⟩, he⟩
        · rcases le_total u m with h3 | h3
          · exact ⟨u, ⟨hu.1, h3⟩, rfl⟩
          · exact (hnew u ⟨h3, hu.2⟩ ⟨v, ⟨hv.1, h2⟩, he⟩).elim
      · exact ((hin u hu).2 h1).elim
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨Or.inl ⟨u, ⟨bot_le, hu.2⟩, rfl⟩, u, ⟨hu.1, hu.2.trans hmM⟩, rfl⟩
  have hball : f '' Icc s₀ M ⊆ closedBall c δ := by rintro _ ⟨u, hu, rfl⟩; exact (hin u hu).1
  have hset : pt '' (f '' Icc 0 m ∪ S) \ pt '' closedBall c δ = pt '' (f '' Icc 0 M ∪ S) \ pt '' closedBall c δ := by
    rw [hun, image_union pt (f '' Icc 0 m ∪ S), union_sdiff_distrib, sdiff_eq_empty.2 (image_mono hball), union_empty]
  refine ⟨hset, fun x hx y hy => ⟨fun h => ?_, fun h => connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono hsub)) h⟩⟩
  have hoff : ∀ z, z ∉ pt '' closedBall c δ → z ∉ pt '' (f '' Icc 0 m ∪ S) → z ∉ pt '' (f '' Icc 0 M ∪ S) :=
    fun z h1 h2 h3 => h2 (hset.ge ⟨h3, h1⟩ : _ ∈ _ \ _).1
  have hxm : x ∉ pt '' (f '' Icc 0 m ∪ S) := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  have hym : y ∉ pt '' (f '' Icc 0 m ∪ S) := connectedComponentIn_subset _ _ h
  have hx' := hoff x hx hxm
  have hy' := hoff y hy hym
  have hout : ∀ z, z ∉ pt '' closedBall c δ → z ∈ insert pole (pt '' (closedBall c δ)ᶜ) := fun z hz => by
    induction z using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w => exact Or.inr ⟨w, fun h => hz ⟨w, h, rfl⟩, rfl⟩
  have h2 : y ∈ connectedComponentIn (pt '' (f '' Icc s₀ M))ᶜ x := by
    refine (out_conn c hδ).subset_connectedComponentIn (hout x hx) ?_ (hout y hy)
    rintro _ (rfl | ⟨w, hw, rfl⟩) h
    · exact pole_not_image h
    · exact hw (hball (pt_mem_image.1 h))
  rw [hun] at hx' hy' ⊢
  exact jan_sph ((hK m).union hS) (isCompact_Icc.image hf)
    (by rw [hint]; exact isPreconnected_Icc.image _ hf.continuousOn) hx' hy' h h2

theorem away_symm {A B O : Region} (h : stableAway A B O) : stableAway B A O :=
  ⟨h.1.symm, fun x hx y hy => (h.2 x hx y hy).symm⟩

/-- **`StableStep`.** -/
theorem stableStep : StableStep := by
  rintro r h t ⟨ht, z, η, -, hD, hmem, hleast⟩ δ hδ
  have hc := h.tip_cont
  have hp : r.tip t ∈ D := (hD hmem).1
  have hpc : r.tip t ∉ circle := fun h1 => by
    have h2 := mem_ball_zero_iff.1 hp
    rw [mem_sphere_zero_iff_norm.1 h1] at h2; exact lt_irrefl _ h2
  -- near `t` the tip is in the small disk and off the circle
  have n1 : ∀ᶠ u in 𝓝 t, r.tip u ∈ closedBall (r.tip t) δ \ circle :=
    hc.continuousAt.eventually_mem (inter_mem (closedBall_mem_nhds _ hδ)
      ((isClosed_sphere : IsClosed circle).isOpen_compl.mem_nhds hpc))
  obtain ⟨l, hl, hlu⟩ := exists_Ioc_subset_of_mem_nhds n1 ⟨0, ht⟩
  obtain ⟨s₀, h1, h2⟩ := exists_between hl
  have hnt : r.tip t ∉ r.tip '' Icc 0 s₀ := by
    rintro ⟨u, hu, he⟩
    have : t ≤ u := hleast (by show r.tip u ∈ closedBall z η; rw [he]; exact hmem)
    exact absurd (hu.2.trans_lt h2) (not_lt.2 this)
  have n2 : ∀ᶠ u in 𝓝 t, r.tip u ∉ r.tip '' Icc 0 s₀ :=
    hc.continuousAt.eventually_mem ((isCompact_Icc.image hc).isClosed.isOpen_compl.mem_nhds hnt)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset' ⟨0, ht⟩ ⟨t + 1, lt_add_one t⟩ |>.1
    (inter_mem (inter_mem n1 n2) (Ioi_mem_nhds h2))
  intro B
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with s hs
  have key : ∀ m M : ℝ≥0, m ≤ M → m ∈ Ioo a b → M ∈ Ioo a b → m ≤ t → t ≤ M → ∀ S ⊆ circle, IsCompact S →
      stableAway (pt '' (r.tip '' Icc 0 m ∪ S)) (pt '' (r.tip '' Icc 0 M ∪ S)) B := by
    intro m M hmM hm hM hmt htM S hS hSc
    refine piece_rel hc hSc hδ.le (s₀ := s₀) (hsub hm).2.le hmM (fun u hu => ?_) fun u hu =>
      (hsub ⟨hm.1.trans_le hu.1, hu.2.trans_lt hM.2⟩).1.2
    have h3 : r.tip u ∈ closedBall (r.tip t) δ \ circle := by
      rcases le_total u t with h4 | h4
      · exact hlu ⟨h1.trans_le hu.1, h4⟩
      · exact (hsub ⟨hab.1.trans_le h4, hu.2.trans_lt hM.2⟩).1.1
    exact ⟨h3.1, fun h4 => h3.2 (hS h4)⟩
  have both : ∀ S ⊆ circle, IsCompact S → stableAway (pt '' (r.tip '' Icc 0 t ∪ S)) (pt '' (r.tip '' Icc 0 s ∪ S)) B := by
    intro S hS hSc
    rcases le_total t s with h3 | h3
    · exact key t s h3 hab hs le_rfl h3 S hS hSc
    · exact away_symm (key s t h3 hs hab h3 le_rfl S hS hSc)
  have e1 := both ∅ (empty_subset _) isCompact_empty
  have e2 := both circle Subset.rfl (isCompact_sphere _ _)
  simp only [union_empty] at e1
  simp only [image_union] at e2
  rw [h.arc_trace, h.arc_trace]
  refine ⟨e1, e2, ?_⟩
  have hpB : pole ∉ B := pole_not_image
  ext x
  constructor
  · rintro ⟨h3, h4⟩; exact ⟨fun h5 => h3 ((e1.2 pole hpB x h4).2 h5), h4⟩
  · rintro ⟨h3, h4⟩; exact ⟨fun h5 => h3 ((e1.2 pole hpB x h4).1 h5), h4⟩

end IGBlueprint.Lib.N47_2Fin
