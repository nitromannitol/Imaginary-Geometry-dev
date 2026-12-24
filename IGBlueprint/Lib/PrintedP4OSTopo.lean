import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N11_4PathJan

/-!
# The plane topology of the one-sided finiteness

`K` is a component of the union of the traces and the real line, `E` is the rest of that union.  The component of the
complement of `K` at `z₀` is seen near `K` only through the component of the complement of both, by Janiszewski's
theorem.  In the coordinate `(w - z₀)⁻¹` it is a component of the complement of a compact set on the sphere, which is
covered by finitely many paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.PrintedIV.OneSidedTopo

open IGBlueprint

/-! ### Paths -/

/-- The closure of a line with limits at both ends is a path. -/
lemma pathImage {x : ℝ → ℂ} (hx : Continuous x) {p q : ℂ} (h0 : Tendsto x atBot (𝓝 p))
    (h1 : Tendsto x atTop (𝓝 q)) :
    ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) ∧ f '' Icc 0 1 = closure (range x) := by
  set g : ℝ → ℝ := fun u => (1 - u)⁻¹ - u⁻¹ with hg
  have hgc : ContinuousOn g (Ioo 0 1) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun u hu => (sub_pos.2 hu.2).ne').sub
      (continuousOn_id.inv₀ fun u hu => hu.1.ne')
  have hbot : Tendsto g (𝓝[>] 0) atBot := by
    have h2 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[>] 0) (𝓝 (1 - 0)⁻¹) :=
      (((continuous_const.sub continuous_id).tendsto (0 : ℝ)).inv₀ (by norm_num)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun u : ℝ => -u⁻¹) (𝓝[>] 0) atBot := tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
    exact (h2.add_atBot h3).congr fun u => (sub_eq_add_neg _ _).symm
  have htop : Tendsto g (𝓝[<] 1) atTop := by
    have h2 : Tendsto (fun u : ℝ => -u⁻¹) (𝓝[<] 1) (𝓝 (-1⁻¹)) :=
      ((tendsto_id.inv₀ one_ne_zero).neg).mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun u (hu : u < 1) => mem_Ioi.2 (sub_pos.2 hu)
    have h3 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[<] 1) atTop := tendsto_inv_nhdsGT_zero.comp h4
    exact (h3.atTop_add h2).congr fun u => (sub_eq_add_neg _ _).symm
  have hc : ContinuousOn (x ∘ g) (Ioo 0 1) := hx.comp_continuousOn hgc
  set f := extendFrom (Ioo (0 : ℝ) 1) (x ∘ g) with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    continuousOn_Icc_extendFrom_Ioo hc (h0.comp hbot) (h1.comp htop)
  have hfr : EqOn f (x ∘ g) (Ioo 0 1) := fun r hr => extendFrom_extends hc r hr
  have hsur : f '' Ioo 0 1 = range x := by
    rw [hfr.image_eq]
    apply Subset.antisymm
    · rintro _ ⟨u, -, rfl⟩
      exact mem_range_self _
    rintro _ ⟨y, rfl⟩
    have h2 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    have h3 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨a, ha, ha'⟩ := ((hbot.eventually (eventually_le_atBot y)).and h2).exists
    obtain ⟨b, hb, hb'⟩ := ((htop.eventually (eventually_ge_atTop y)).and h3).exists
    obtain ⟨u, hu, e⟩ := isPreconnected_Ioo.intermediate_value ha' hb' hgc ⟨ha, hb⟩
    exact ⟨u, hu, congrArg x e⟩
  refine ⟨f, hfc, Subset.antisymm ?_ ?_⟩
  · have h2 : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    rw [← h2, ← hsur]
    exact ContinuousOn.image_closure (h2.symm ▸ hfc)
  · refine closure_minimal ?_ (isCompact_Icc.image_of_continuousOn hfc).isClosed
    rw [← hsur]
    exact image_mono Ioo_subset_Icc_self

/-- A finite union of paths is compact and locally connected. -/
lemma lc_of_paths {ι : Type*} [Finite ι] (f : ι → ℝ → ℂ) (hf : ∀ i, ContinuousOn (f i) (Icc 0 1)) :
    IsCompact (⋃ i, f i '' Icc (0 : ℝ) 1) ∧ LocallyConnectedSpace (⋃ i, f i '' Icc (0 : ℝ) 1 : Set ℂ) := by
  have hk : IsCompact (⋃ i, f i '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hf i)
  refine ⟨hk, ?_⟩
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  haveI : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  set S := ⋃ i, f i '' Icc (0 : ℝ) 1 with hS
  let φ : ι × Icc (0 : ℝ) 1 → S := fun p =>
    ⟨f p.1 p.2, mem_iUnion.2 ⟨p.1, mem_image_of_mem _ p.2.2⟩⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_prod_of_discrete_left.2 fun i => (hf i).restrict
  have hsur : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 hy
    exact ⟨(i, ⟨u, hu⟩), Subtype.ext e⟩
  exact ((hφ.isClosedMap.isQuotientMap hφ hsur).isCoinducing).locallyConnectedSpace

/-! ### The component at one point of a finite union -/

/-- The component of a finite union of closed connected sets is the union of those which meet it, and the others stay
away from it. -/
lemma comp_pieces {ι : Type*} [Finite ι] (S : ι → Set ℂ) (hc : ∀ i, IsClosed (S i))
    (hp : ∀ i, IsPreconnected (S i)) (a : ℂ) :
    ∃ J : Set ι, connectedComponentIn (⋃ i, S i) a = ⋃ i ∈ J, S i ∧
      IsClosed (⋃ i ∈ J, S i) ∧ IsClosed (⋃ i ∈ Jᶜ, S i) ∧
      Disjoint (⋃ i ∈ J, S i) (⋃ i ∈ Jᶜ, S i) ∧ (⋃ i ∈ J, S i) ∪ (⋃ i ∈ Jᶜ, S i) = ⋃ i, S i := by
  set C := connectedComponentIn (⋃ i, S i) a with hC
  set J : Set ι := {i | (S i ∩ C).Nonempty} with hJ
  have hsub : ∀ i ∈ J, S i ⊆ C := by
    rintro i ⟨x, hx, hxC⟩
    rw [hC, connectedComponentIn_eq hxC]
    exact (hp i).subset_connectedComponentIn hx (subset_iUnion S i)
  have he : C = ⋃ i ∈ J, S i := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset hsub)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hx)
    exact mem_biUnion (show i ∈ J from ⟨x, hi, hx⟩) hi
  refine ⟨J, he, (toFinite J).isClosed_biUnion fun i _ => hc i,
    (toFinite Jᶜ).isClosed_biUnion fun i _ => hc i, ?_, ?_⟩
  · rw [← he, disjoint_iUnion₂_right]
    exact fun i hi => disjoint_left.2 fun x hx hxS => hi ⟨x, hxS, hx⟩
  · rw [← biUnion_union, union_compl_self, biUnion_univ]

lemma preconnected_norm {s : Set ℝ} (hs : IsPreconnected s) (h0 : ∀ t ∈ s, 0 < t) :
    IsPreconnected {w : ℂ | ‖w‖ ∈ s} := by
  have h1 : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 1
  have h2 : {w : ℂ | ‖w‖ ∈ s} = (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (s ×ˢ sphere (0 : ℂ) 1) := by
    ext w
    constructor
    · intro hw
      have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0 _ hw).ne'
      refine ⟨(‖w‖, w / ‖w‖), ⟨hw, ?_⟩, mul_div_cancel₀ _ hn⟩
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (h0 _ hw).ne']
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      show ‖(t : ℂ) * u‖ ∈ s
      rw [norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg (h0 t ht).le]
      exact ht
  rw [h2]
  exact (hs.prod h1).image _ (by fun_prop)

/-! ### The coordinate about `z₀` -/

/-- `(w - z₀)⁻¹` on the sphere. -/
def mob (z0 : ℂ) : Sph ≃ₜ Sph where
  toFun x := invert (translate (-z0) x)
  invFun x := translate z0 (invert x)
  left_inv x := by
    have hi : ∀ y : Sph, invert (invert y) = y := fun y => by
      induction y using OnePoint.rec with
      | infty => simp [invert, pole, pt]
      | coe z =>
        by_cases hz : z = 0
        · subst hz
          simp [invert, pole, pt]
        · simp [invert, pole, pt, hz]
    have ht : ∀ y : Sph, translate z0 (translate (-z0) y) = y := fun y => by
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z => exact congrArg OnePoint.some (by ring)
    show translate z0 (invert (invert (translate (-z0) x))) = x
    rw [hi, ht]
  right_inv x := by
    have hi : ∀ y : Sph, invert (invert y) = y := fun y => by
      induction y using OnePoint.rec with
      | infty => simp [invert, pole, pt]
      | coe z =>
        by_cases hz : z = 0
        · subst hz
          simp [invert, pole, pt]
        · simp [invert, pole, pt, hz]
    have ht : ∀ y : Sph, translate (-z0) (translate z0 y) = y := fun y => by
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z => exact congrArg OnePoint.some (by ring)
    show invert (translate (-z0) (translate z0 (invert x))) = x
    rw [ht, hi]
  continuous_toFun := Lib.SphereTopology.continuous_invert.comp (Lib.N5_2.continuous_translate _)
  continuous_invFun := (Lib.N5_2.continuous_translate _).comp Lib.SphereTopology.continuous_invert

lemma mob_pt {z0 w : ℂ} (h : w ≠ z0) : mob z0 (pt w) = pt (w - z0)⁻¹ := by
  show invert (pt (w + -z0)) = _
  rw [← sub_eq_add_neg]
  show (if w - z0 = 0 then pole else pt (w - z0)⁻¹) = _
  rw [if_neg (sub_ne_zero.2 h)]

lemma mob_self (z0 : ℂ) : mob z0 (pt z0) = pole := by
  show invert (pt (z0 + -z0)) = _
  rw [add_neg_cancel]
  exact if_pos rfl

lemma closure_pt_image {s : Set ℂ} (hs : IsBounded s) : closure (pt '' s) = pt '' closure s :=
  Subset.antisymm
    (closure_minimal (image_mono subset_closure)
      (hs.isCompact_closure.image (OnePoint.continuous_coe (X := ℂ))).isClosed)
    (image_closure_subset_closure_image (OnePoint.continuous_coe (X := ℂ)))

/-- The component at `z₀` of the complement of `K`, seen in the coordinate about `z₀`. -/
lemma mem_dom {K : Set ℂ} (hK : IsClosed K) {z0 : ℂ} (hz : z0 ∉ K)
    (hb : IsBounded ((fun w => (w - z0)⁻¹) '' K)) (w : ℂ) :
    w ∈ connectedComponentIn Kᶜ z0 ↔ w = z0 ∨
      pt ((w - z0)⁻¹) ∈ connectedComponentIn (pt '' closure ((fun w => (w - z0)⁻¹) '' K))ᶜ pole := by
  set M : ℂ → ℂ := fun w => (w - z0)⁻¹ with hM
  set W := connectedComponentIn Kᶜ z0 with hW
  set Kh := closure (pt '' K) with hKh
  have hemb : IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  have hmem : ∀ u : ℂ, pt u ∈ Kh ↔ u ∈ K := fun u => by
    change u ∈ pt ⁻¹' closure (pt '' K) ↔ _
    rw [← hemb.closure_eq_preimage_closure_image, hK.closure_eq]
  have himg : mob z0 '' Kh = pt '' closure (M '' K) := by
    have h1 : mob z0 '' (pt '' K) = pt '' (M '' K) := by
      rw [image_image, image_image]
      exact image_congr fun u hu => mob_pt fun e => hz (e ▸ hu)
    rw [hKh, (mob z0).image_closure, h1, closure_pt_image hb]
  have hz0h : pt z0 ∈ Khᶜ := fun h => hz ((hmem _).1 h)
  have hΩ : connectedComponentIn (pt '' closure (M '' K))ᶜ pole = mob z0 '' connectedComponentIn Khᶜ (pt z0) := by
    rw [(mob z0).image_connectedComponentIn hz0h, mob_self, image_compl_eq (mob z0).bijective, himg]
  have hz0W : z0 ∈ W := mem_connectedComponentIn hz
  have key : ∀ u : ℂ, pt u ∈ connectedComponentIn Khᶜ (pt z0) ↔ u ∈ W := by
    intro u
    constructor
    swap
    · intro hu
      refine (isPreconnected_connectedComponentIn.image pt
        (OnePoint.continuous_coe (X := ℂ)).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hz0W) ?_ (mem_image_of_mem _ hu)
      rintro _ ⟨v, hv, rfl⟩ h
      exact connectedComponentIn_subset _ _ hv ((hmem _).1 h)
    intro hu
    by_cases hpole : pole ∈ Kh
    · have h1 : connectedComponentIn Khᶜ (pt z0) ⊆ range (pt : ℂ → Sph) := fun y hy => by
        induction y using OnePoint.rec with
        | infty => exact absurd hpole (connectedComponentIn_subset _ _ hy)
        | coe v => exact mem_range_self v
      have h2 : IsPreconnected (pt ⁻¹' connectedComponentIn Khᶜ (pt z0)) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
          OnePoint.isOpenEmbedding_coe.isOpenMap h1
      exact h2.subset_connectedComponentIn (mem_connectedComponentIn hz0h)
        (fun v hv h => connectedComponentIn_subset _ _ hv ((hmem v).2 h)) hu
    obtain ⟨R, hR0, hR⟩ : ∃ R > 0, K ⊆ closedBall 0 R := by
      have h1 : Kh ⊆ range (pt : ℂ → Sph) := fun y hy => by
        induction y using OnePoint.rec with
        | infty => exact absurd hy hpole
        | coe v => exact mem_range_self v
      have h2 : IsCompact (pt ⁻¹' Kh) :=
        (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff h1).2 isClosed_closure.isCompact
      obtain ⟨R, hR⟩ := h2.isBounded.subset_closedBall 0
      exact ⟨max R 1, lt_max_of_lt_right one_pos,
        fun v hv => closedBall_subset_closedBall (le_max_left _ _) (hR ((hmem v).2 hv))⟩
    set X : Set ℂ := {v | ‖v‖ ∈ Ioi R} with hX
    have hXc : IsPreconnected X := preconnected_norm isPreconnected_Ioi fun t ht => hR0.trans ht
    have hXK : X ⊆ Kᶜ := fun v hv h => (not_le.2 (show R < ‖v‖ from hv)) (mem_closedBall_zero_iff.1 (hR h))
    have hnb : IsOpen (insert pole (pt '' X) : Set Sph) := by
      have h1 : (insert pole (pt '' X) : Set Sph) = (pt '' closedBall (0 : ℂ) R)ᶜ := by
        ext y
        induction y using OnePoint.rec with
        | infty =>
          exact iff_of_true (mem_insert _ _) (OnePoint.infty_notMem_image_coe)
        | coe v =>
          change (pt v ∈ insert pole (pt '' X)) ↔ pt v ∉ pt '' closedBall (0 : ℂ) R
          rw [mem_insert_iff, or_iff_right (show pt v ≠ pole from OnePoint.coe_ne_infty v),
            hemb.injective.mem_set_image, hemb.injective.mem_set_image, mem_closedBall_zero_iff, not_le]
          rfl
      rw [h1]
      exact OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    have hWo : IsOpen W := hK.isOpen_compl.connectedComponentIn
    have hW'o : IsOpen (Kᶜ \ W) := by
      refine isOpen_iff_mem_nhds.2 fun v hv => ?_
      refine mem_of_superset (hK.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hv.1))
        fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyW => hv.2 ?_⟩
      rw [hW, connectedComponentIn_eq hyW, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hv.1
    have hop : ∀ s : Set ℂ, IsOpen s → IsOpen (pt '' s) := fun s hs => OnePoint.isOpenEmbedding_coe.isOpenMap s hs
    have hsplit : ∃ S T : Set Sph, IsOpen S ∧ IsOpen T ∧ Disjoint S T ∧ Khᶜ ⊆ S ∪ T ∧ pt z0 ∈ S ∧
        ∀ v, pt v ∈ S → v ∈ W := by
      have hsub : ∀ s : Set ℂ, ∀ v, pt v ∈ pt '' s ↔ v ∈ s := fun s v => hemb.injective.mem_set_image
      have hne : ∀ s : Set ℂ, pole ∉ pt '' s := fun s => OnePoint.infty_notMem_image_coe
      have hcov : ∀ v : ℂ, pt v ∈ Khᶜ → pt v ∈ pt '' W ∨ pt v ∈ pt '' (Kᶜ \ W) := fun v hv => by
        by_cases h : v ∈ W
        · exact Or.inl ((hsub _ _).2 h)
        · exact Or.inr ((hsub _ _).2 ⟨fun k => hv ((hmem v).2 k), h⟩)
      have hdis : Disjoint (pt '' W) (pt '' (Kᶜ \ W)) :=
        (disjoint_image_iff hemb.injective).2 disjoint_sdiff_right
      by_cases hXW : X ⊆ W
      · refine ⟨pt '' W ∪ insert pole (pt '' X), pt '' (Kᶜ \ W), (hop _ hWo).union hnb, hop _ hW'o, ?_, ?_,
          Or.inl ((hsub _ _).2 hz0W), ?_⟩
        · refine disjoint_union_left.2 ⟨hdis, disjoint_insert_left.2 ⟨hne _, hdis.mono_left (image_mono hXW)⟩⟩
        · intro y hy
          induction y using OnePoint.rec with
          | infty => exact Or.inl (Or.inr (mem_insert _ _))
          | coe v => exact (hcov v hy).imp Or.inl id
        · rintro v (h | h)
          · exact (hsub _ _).1 h
          rcases h with h | h
          · exact absurd h (OnePoint.coe_ne_infty v)
          · exact hXW ((hsub _ _).1 h)
      · have hXW' : X ⊆ Kᶜ \ W := fun v hv => ⟨hXK hv, fun hvW => hXW fun y hy => by
          rw [hW, connectedComponentIn_eq hvW]
          exact hXc.subset_connectedComponentIn hv hXK hy⟩
        refine ⟨pt '' W, pt '' (Kᶜ \ W) ∪ insert pole (pt '' X), hop _ hWo, (hop _ hW'o).union hnb, ?_, ?_,
          (hsub _ _).2 hz0W, fun v h => (hsub _ _).1 h⟩
        · exact disjoint_union_right.2 ⟨hdis, disjoint_insert_right.2
            ⟨hne _, hdis.mono_right (image_mono hXW')⟩⟩
        · intro y hy
          induction y using OnePoint.rec with
          | infty => exact Or.inr (Or.inr (mem_insert _ _))
          | coe v => exact (hcov v hy).imp id Or.inl
    obtain ⟨S, T, hSo, hTo, hST, hcov, hzS, hS⟩ := hsplit
    exact hS u (isPreconnected_connectedComponentIn.subset_left_of_subset_union hSo hTo hST
      ((connectedComponentIn_subset _ _).trans hcov) ⟨pt z0, mem_connectedComponentIn hz0h, hzS⟩ hu)
  by_cases hw : w = z0
  · exact iff_of_true (hw ▸ hz0W) (Or.inl hw)
  rw [or_iff_right hw, hΩ, ← mob_pt hw, (mob z0).injective.mem_set_image, key]

/-- A set which covers the finite frontier points away from `0` covers the whole frontier. -/
lemma frontier_cover {F A : Set ℂ} (hF : IsCompact F) (hFc : IsPreconnected F) (hFn : F.Nontrivial)
    (hA : IsClosed A)
    (h : ∀ x ∈ F, x ≠ 0 → pt x ∈ frontier (connectedComponentIn (pt '' F)ᶜ pole) → x ∈ A) :
    frontier (connectedComponentIn (pt '' F)ᶜ pole) ⊆ pt '' A := by
  set Ω := connectedComponentIn (pt '' F)ᶜ pole with hΩ
  have hFs : IsClosed (pt '' F) := (hF.image (OnePoint.continuous_coe (X := ℂ))).isClosed
  have hΩo : IsOpen Ω := by
    haveI := Lib.SphereTopology.locallyConnectedSpace_sph
    exact hFs.isOpen_compl.connectedComponentIn
  have hpF : pole ∈ (pt '' F)ᶜ := OnePoint.infty_notMem_image_coe
  have hfr : ∀ p ∈ frontier Ω, ∃ x ∈ F, pt x = p := by
    intro p hp
    rw [hΩo.frontier_eq] at hp
    by_contra hn
    have hpc : p ∈ (pt '' F)ᶜ := fun ⟨x, hx, e⟩ => hn ⟨x, hx, e⟩
    haveI := Lib.SphereTopology.locallyConnectedSpace_sph
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hp.1 _ hFs.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hpc)
    have h1 : connectedComponentIn (pt '' F)ᶜ p = Ω := by
      rw [connectedComponentIn_eq hy1, hΩ, ← connectedComponentIn_eq hy2]
    exact hp.2 (h1 ▸ mem_connectedComponentIn hpc)
  intro p hp
  obtain ⟨x, hx, rfl⟩ := hfr p hp
  refine mem_image_of_mem pt ?_
  by_cases hx0 : x = 0
  swap
  · exact h x hx hx0 hp
  subst hx0
  refine hA.closure_eq ▸ Metric.mem_closure_iff.2 fun r hr => ?_
  by_contra hn
  set B : Set ℂ := {v | ‖v‖ ∈ Ioo 0 r} with hB
  have hBc : IsPreconnected (pt '' B) :=
    (preconnected_norm isPreconnected_Ioo fun t ht => ht.1).image _ (OnePoint.continuous_coe (X := ℂ)).continuousOn
  have hBfr : ∀ y ∈ pt '' B, y ∉ frontier Ω := by
    rintro _ ⟨v, hv, rfl⟩ hy
    obtain ⟨x, hx, e⟩ := hfr _ hy
    have e' : x = v := OnePoint.coe_injective e
    subst e'
    exact hn ⟨x, h x hx (norm_pos_iff.1 hv.1) hy, by rw [dist_zero_left]; exact hv.2⟩
  have hmeet : (pt '' B ∩ Ω).Nonempty := by
    have h1 : pt (0 : ℂ) ∈ pt '' ball (0 : ℂ) r := mem_image_of_mem _ (mem_ball_self hr)
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := mem_closure_iff.1 (frontier_subset_closure hp) _
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) h1
    refine ⟨pt v, mem_image_of_mem _ ⟨norm_pos_iff.2 fun e => ?_, mem_ball_zero_iff.1 hv⟩, hy⟩
    exact connectedComponentIn_subset _ _ hy (mem_image_of_mem _ (e ▸ hx))
  have hBΩ : pt '' B ⊆ Ω := by
    refine hBc.subset_of_closure_inter_subset hΩo (by rwa [inter_comm] at hmeet ⊢) ?_
    rintro y ⟨hy, hyB⟩
    by_contra hyΩ
    exact hBfr y hyB (hΩo.frontier_eq ▸ ⟨hy, hyΩ⟩)
  have hFB : ∀ y ∈ F, y ∈ ball (0 : ℂ) r → y = 0 := fun y hy hyr => by
    by_contra h0
    exact connectedComponentIn_subset _ _
      (hBΩ (mem_image_of_mem _ ⟨norm_pos_iff.2 h0, mem_ball_zero_iff.1 hyr⟩)) (mem_image_of_mem _ hy)
  obtain ⟨y, hy, hy0⟩ := hFn.exists_ne (0 : ℂ)
  have hsub : F ⊆ ball (0 : ℂ) r ∪ (closedBall (0 : ℂ) (r / 2))ᶜ := fun v _ => by
    by_cases hv : v ∈ ball (0 : ℂ) r
    · exact Or.inl hv
    refine Or.inr fun hv' => hv ?_
    exact closedBall_subset_ball (half_lt_self hr) hv'
  obtain ⟨v, hv, hv1, hv2⟩ := hFc _ _ isOpen_ball isClosed_closedBall.isOpen_compl hsub
    ⟨0, hx, mem_ball_self hr⟩ ⟨y, hy, fun hy' => hy0 (hFB y hy (closedBall_subset_ball (half_lt_self hr) hy'))⟩
  have := hFB v hv hv1
  subst this
  exact hv2 (mem_closedBall_self (half_pos hr).le)

/-! ### Janiszewski -/

/-- Near a point of `K`, the component at `z₀` of the complement of `K` is the component of the complement of both.
`K` need not be connected: it is enough that it lies in one component of the complement of `E`. -/
lemma near_comp_of_subset {K E V : Set ℂ} (hK : IsClosed K) (hE : IsClosed E) (hKE : Disjoint K E)
    {a : ℂ} (hKO : K ⊆ connectedComponentIn Eᶜ a)
    (hlow : ∀ w ∈ K ∪ E, 0 ≤ w.im) (hVc : IsPreconnected V) (hVE : Disjoint V E)
    {z0 w : ℂ} (hz0 : z0 ∈ V) (haK : a ∈ K) (ha : a ∈ closure V) (hw : w ∈ K) :
    ∀ᶠ q in 𝓝 w, q ∈ connectedComponentIn Kᶜ z0 → q ∈ connectedComponentIn (K ∪ E)ᶜ z0 := by
  set O := connectedComponentIn Eᶜ a with hO
  have haE : a ∈ Eᶜ := fun h => disjoint_left.1 hKE haK h
  have hOo : IsOpen O := hE.isOpen_compl.connectedComponentIn
  have hzO : z0 ∈ O := by
    obtain ⟨q0, hq0, hqV⟩ := mem_closure_iff.1 ha O hOo (mem_connectedComponentIn haE)
    rw [hO, connectedComponentIn_eq hq0]
    exact hVc.subset_connectedComponentIn hqV (fun v hv h => disjoint_left.1 hVE hv h) hz0
  filter_upwards [hOo.mem_nhds (hKO hw)] with q hqO hqW
  set W := connectedComponentIn Kᶜ z0 with hW
  have hz0K : z0 ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, hqW⟩
  have hWo : IsOpen W := hK.isOpen_compl.connectedComponentIn
  have pO : JoinedIn O z0 q :=
    (hOo.isConnected_iff_isPathConnected.1 ⟨⟨z0, hzO⟩, isPreconnected_connectedComponentIn⟩).joinedIn
      _ hzO _ hqO
  have pW : JoinedIn W z0 q :=
    (hWo.isConnected_iff_isPathConnected.1
      ⟨⟨z0, mem_connectedComponentIn hz0K⟩, isPreconnected_connectedComponentIn⟩).joinedIn
      _ (mem_connectedComponentIn hz0K) _ hqW
  obtain ⟨γ, hγ⟩ := pO
  obtain ⟨δ, hδ⟩ := pW
  obtain ⟨R, hR⟩ := ((isCompact_range γ.continuous).union (isCompact_range δ.continuous)).isBounded.subset_closedBall 0
  set v : ℂ := -(((max R 0 + 1 : ℝ) : ℂ) * Complex.I) with hv
  have hvim : v.im < 0 := by
    rw [hv]
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    linarith [le_max_right R 0]
  have hvn : v ∉ range γ ∪ range δ := fun h => by
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    have h2 := (Complex.abs_im_le_norm v).trans h1
    rw [abs_of_neg hvim] at h2
    have h3 : v.im = -(max R 0 + 1) := by
      rw [hv]
      simp
    linarith [le_max_left R 0]
  have hvKE : v ∉ K ∪ E := fun h => (not_le.2 hvim) (hlow v h)
  have hcl : ∀ C : Set ℂ, IsClosed C → IsClosed (pt '' C ∪ {pole} : Set Sph) := fun C hC => by
    have h1 : (pt '' C ∪ {pole} : Set Sph)ᶜ = pt '' Cᶜ := by
      ext y
      induction y using OnePoint.rec with
      | infty =>
        exact iff_of_false (fun h => h (Or.inr rfl)) OnePoint.infty_notMem_image_coe
      | coe u =>
        have i : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
        change pt u ∉ pt '' C ∪ {pole} ↔ pt u ∈ pt '' Cᶜ
        rw [mem_union, mem_singleton_iff, or_iff_left (show pt u ≠ pole from OnePoint.coe_ne_infty u),
          i.mem_set_image, i.mem_set_image]
        rfl
    exact ⟨h1 ▸ OnePoint.isOpenEmbedding_coe.isOpenMap _ hC.isOpen_compl⟩
  have hj : ∀ C : Set ℂ, C ⊆ K ∪ E → ∀ (β : Path z0 q), (∀ t, β t ∉ C) → v ∉ range β →
      JoinedIn ((pt '' C ∪ {pole}) ∪ {pt v})ᶜ (pt z0) (pt q) := by
    intro C _ β hβ hvβ
    refine ⟨β.map (OnePoint.continuous_coe (X := ℂ)), fun t => ?_⟩
    have i : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
    change pt (β t) ∉ (pt '' C ∪ {pole}) ∪ {pt v}
    rintro ((h | h) | h)
    · exact hβ t (i.mem_set_image.1 h)
    · exact OnePoint.coe_ne_infty _ h
    · exact hvβ ⟨t, i h⟩
  have hsm : ∀ C : Set ℂ, v ∉ C → pt v ∉ (pt '' C ∪ {pole} : Set Sph) := fun C hC h => by
    have i : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
    rcases h with h | h
    · exact hC (i.mem_set_image.1 h)
    · exact OnePoint.coe_ne_infty _ h
  have h1 := hj K subset_union_left δ (fun t h => connectedComponentIn_subset _ _ (hδ t) h)
    fun h => hvn (Or.inr h)
  have h2 := hj E subset_union_right γ (fun t h => connectedComponentIn_subset _ _ (hγ t) h)
    fun h => hvn (Or.inl h)
  have hAB : IsPreconnected ((pt '' K ∪ {pole}) ∩ (pt '' E ∪ {pole}) : Set Sph) := by
    have : ((pt '' K ∪ {pole}) ∩ (pt '' E ∪ {pole}) : Set Sph) = {pole} := by
      have h0 : (pt '' K) ∩ (pt '' E) = (∅ : Set Sph) :=
        ((disjoint_image_iff (show Function.Injective (pt : ℂ → Sph) from OnePoint.coe_injective)).2 hKE).inter_eq
      rw [← inter_union_distrib_right, h0, empty_union]
    rw [this]
    exact isPreconnected_singleton
  obtain ⟨β, hβ⟩ := Lib.N11_4Path.sph_janiszewski (hcl K hK) (hcl E hE)
    (hsm K fun h => hvKE (Or.inl h)) (hsm E fun h => hvKE (Or.inr h)) hAB h1 h2
  have hrg : range β ⊆ range (pt : ℂ → Sph) := by
    rintro _ ⟨t, rfl⟩
    have := hβ t
    induction h : β t using OnePoint.rec with
    | infty => exact absurd (Or.inl (Or.inr h)) this
    | coe u => exact mem_range_self u
  have hpre : IsPreconnected (pt ⁻¹' range β) :=
    (isPreconnected_range β.continuous).preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap hrg
  refine hpre.subset_connectedComponentIn (show pt z0 ∈ range β from ⟨0, β.source⟩) (fun u hu => ?_)
    (show pt q ∈ range β from ⟨1, β.target⟩)
  obtain ⟨t, ht⟩ := hu
  rintro (h | h)
  · exact hβ t (Or.inl (Or.inl (ht ▸ mem_image_of_mem _ h)))
  · exact hβ t (Or.inr (Or.inl (ht ▸ mem_image_of_mem _ h)))

lemma near_comp {K E V : Set ℂ} (hK : IsClosed K) (hE : IsClosed E) (hKE : Disjoint K E)
    (hKc : IsPreconnected K) (hlow : ∀ w ∈ K ∪ E, 0 ≤ w.im) (hVc : IsPreconnected V) (hVE : Disjoint V E)
    {z0 a w : ℂ} (hz0 : z0 ∈ V) (haK : a ∈ K) (ha : a ∈ closure V) (hw : w ∈ K) :
    ∀ᶠ q in 𝓝 w, q ∈ connectedComponentIn Kᶜ z0 → q ∈ connectedComponentIn (K ∪ E)ᶜ z0 :=
  near_comp_of_subset hK hE hKE
    (hKc.subset_connectedComponentIn haK fun _ hv h => disjoint_left.1 hKE hv h) hlow hVc hVE hz0 haK ha hw

/-- Unbounded connected sets off a compact set all lie in one component of its complement. -/
lemma subset_comp_of_unbounded {K E : Set ℂ} (hE : IsCompact E) (hKE : Disjoint K E)
    (hK : ∀ x ∈ K, ¬IsBounded (connectedComponentIn K x)) {a : ℂ} (haK : a ∈ K) :
    K ⊆ connectedComponentIn Eᶜ a := by
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
  have hfar : IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
    rcases lt_or_ge R 0 with h | h
    · rw [closedBall_eq_empty.2 h, compl_empty]
      exact isPreconnected_univ
    have e : (closedBall (0 : ℂ) R)ᶜ = {w : ℂ | ‖w‖ ∈ Ioi R} :=
      Set.ext fun w => by simp
    rw [e]
    exact preconnected_norm isPreconnected_Ioi fun t ht => h.trans_lt ht
  have hsub : (closedBall (0 : ℂ) R)ᶜ ⊆ Eᶜ := compl_subset_compl.2 hR
  have key : ∀ x ∈ K, ∃ y ∈ (closedBall (0 : ℂ) R)ᶜ, y ∈ connectedComponentIn Eᶜ x := fun x hx => by
    obtain ⟨y, hy, hyR⟩ : ∃ y ∈ connectedComponentIn K x, y ∈ (closedBall (0 : ℂ) R)ᶜ := by
      by_contra h
      push Not at h
      exact hK x hx (isBounded_closedBall.subset fun y hy => not_not.1 (h y hy))
    exact ⟨y, hyR, isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
      (fun v hv h => disjoint_left.1 hKE (connectedComponentIn_subset _ _ hv) h) hy⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := key x hx
  obtain ⟨y', hy', hay⟩ := key a haK
  have h1 : y' ∈ connectedComponentIn Eᶜ y :=
    hfar.subset_connectedComponentIn hy hsub hy'
  rw [connectedComponentIn_eq hay, ← connectedComponentIn_eq h1, ← connectedComponentIn_eq hxy]
  exact mem_connectedComponentIn fun h => disjoint_left.1 hKE hx h

/-! ### The components which are not compact -/

/-- The components of a finite union of closed connected sets which are not compact: what is left is compact, each of
them stays unbounded in their union, and in the coordinate at `z₀` their union has a connected closure. -/
lemma noncompact_facts {ι : Type*} [Finite ι] (S : ι → Set ℂ) (hc : ∀ i, IsClosed (S i))
    (hp : ∀ i, IsPreconnected (S i)) {z0 : ℂ} (hz0 : z0 ∉ ⋃ i, S i) {F K : Set ℂ} (hF : F = ⋃ i, S i)
    (hK : K = {x ∈ F | ¬IsCompact (connectedComponentIn F x)}) :
    IsCompact (F \ K) ∧ (∀ x ∈ K, ¬IsBounded (connectedComponentIn K x)) ∧
      IsPreconnected (closure ((fun w => (w - z0)⁻¹) '' K)) := by
  have hFc : IsClosed F := hF ▸ isClosed_iUnion_of_finite hc
  have hSF : ∀ i, S i ⊆ F := fun i => hF ▸ subset_iUnion S i
  have hclosed : ∀ x ∈ F, IsClosed (connectedComponentIn F x) := fun x hx => by
    refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) (closure_minimal (connectedComponentIn_subset _ _) hFc)
  have hunb : ∀ x ∈ K, ¬IsBounded (connectedComponentIn F x) := fun x hx h => by
    rw [hK] at hx
    exact hx.2 (Metric.isCompact_of_isClosed_isBounded (hclosed x hx.1) h)
  have hsat : ∀ x ∈ K, connectedComponentIn F x ⊆ K := fun x hx y hy => by
    rw [hK] at hx ⊢
    refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
    rw [← connectedComponentIn_eq hy]
    exact hx.2
  have hxF : ∀ x ∈ K, x ∈ F := fun x hx => by
    rw [hK] at hx
    exact hx.1
  refine ⟨?_, fun x hx h => ?_, ?_⟩
  · have e : F \ K = ⋃ i ∈ {i | S i ⊆ F \ K}, S i := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun i hi => hi)
      have hxS := hx.1
      rw [hF] at hxS
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxS
      refine mem_biUnion (show S i ⊆ F \ K from fun y hy => ⟨hSF i hy, fun hyK => hx.2 ?_⟩) hi
      have h1 : S i ⊆ connectedComponentIn F y := (hp i).subset_connectedComponentIn hy (hSF i)
      exact hsat y hyK (h1 hi)
    rw [e]
    refine (toFinite _).isCompact_biUnion fun i hi => ?_
    rcases (S i).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]
      exact isCompact_empty
    have hxd := hi hx
    have hco : IsCompact (connectedComponentIn F x) := by
      by_contra h
      exact hxd.2 (by rw [hK]; exact ⟨hxd.1, h⟩)
    exact hco.of_isClosed_subset (hc i) ((hp i).subset_connectedComponentIn hx (hSF i))
  · exact hunb x hx (h.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hxF x hx)) (hsat x hx)))
  · set M : ℂ → ℂ := fun w => (w - z0)⁻¹ with hM
    rcases K.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
    · rw [h0, image_empty, closure_empty]
      exact isPreconnected_empty
    have h0 : ∀ x ∈ K, (0 : ℂ) ∈ closure (M '' connectedComponentIn F x) := fun x hx => by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨w, hw, hwR⟩ : ∃ w ∈ connectedComponentIn F x, ‖z0‖ + ε⁻¹ < ‖w‖ := by
        by_contra h
        push Not at h
        exact hunb x hx ((isBounded_closedBall (x := (0 : ℂ)) (r := ‖z0‖ + ε⁻¹)).subset fun w hw =>
          mem_closedBall_zero_iff.2 (h w hw))
      refine ⟨M w, mem_image_of_mem _ hw, ?_⟩
      have h1 : ε⁻¹ < ‖w - z0‖ := by
        have := norm_sub_norm_le w z0
        linarith
      rw [dist_zero_left, hM]
      simp only [norm_inv]
      exact inv_lt_of_inv_lt₀ hε h1
    have hpre : ∀ x ∈ K, IsPreconnected (insert 0 (M '' connectedComponentIn F x)) := fun x hx => by
      have h1 : IsPreconnected (M '' connectedComponentIn F x) := by
        refine isPreconnected_connectedComponentIn.image _ fun w hw => ?_
        refine ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 fun e => hz0 ?_)).continuousWithinAt
        have e' : w = z0 := e
        exact hF ▸ e' ▸ connectedComponentIn_subset _ _ hw
      exact h1.subset_closure (subset_insert _ _) (insert_subset (h0 x hx) subset_closure)
    have hU : IsPreconnected (⋃₀ ((fun x => insert 0 (M '' connectedComponentIn F x)) '' K)) := by
      refine isPreconnected_sUnion 0 _ ?_ ?_
      · rintro _ ⟨x, -, rfl⟩
        exact mem_insert _ _
      · rintro _ ⟨x, hx, rfl⟩
        exact hpre x hx
    have e : closure (M '' K) = closure (⋃₀ ((fun x => insert 0 (M '' connectedComponentIn F x)) '' K)) := by
      apply Subset.antisymm
      · refine closure_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, mem_image_of_mem _ hx, mem_insert_of_mem _ (mem_image_of_mem _ (mem_connectedComponentIn (hxF x hx)))⟩
      · refine closure_minimal (sUnion_subset ?_) isClosed_closure
        rintro _ ⟨x, hx, rfl⟩
        have h1 : M '' connectedComponentIn F x ⊆ M '' K := image_mono (hsat x hx)
        exact insert_subset (closure_mono h1 (h0 x hx)) (h1.trans subset_closure)
    rw [e]
    exact hU.closure

end IGBlueprint.PrintedIV.OneSidedTopo
