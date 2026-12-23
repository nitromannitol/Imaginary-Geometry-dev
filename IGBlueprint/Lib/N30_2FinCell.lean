import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N30_1Chart
import InteractingSLE.Foundations.Complex.Kernel

/-! Cells of a rational disc cut by a random continuum. The cell containing a fixed centre is
simply connected, its compact subsets are observed, and it has a normalized Riemann map that is
measurable in the continuum (Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology MeasureTheory
open InteractingSLE
open scoped ComplexOrder
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N30_2Fin

/-- Every component of an open planar set is simply connected when all components of the
complement are unbounded. -/
theorem isSimplyConnected_component {W : Set ℂ} (hW : IsOpen W) (hne : Wᶜ.Nonempty)
    (hunb : ∀ z ∈ Wᶜ, ¬ IsBounded (connectedComponentIn Wᶜ z)) {y : ℂ} (hy : y ∈ W) :
    IsSimplyConnected (connectedComponentIn W y) := by
  set U := connectedComponentIn W y with hUdef
  have hUo : IsOpen U := hW.connectedComponentIn
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hy
  have hUS : U ⊆ W := connectedComponentIn_subset _ _
  have hFU : Wᶜ ⊆ Uᶜ := compl_subset_compl.2 hUS
  refine isSimplyConnected_of_forall_not_isBounded hUo hUc fun a ha => ?_
  obtain ⟨b, hbF, hbK⟩ : ∃ b ∈ Wᶜ, b ∈ connectedComponentIn Uᶜ a := by
    by_cases haF : a ∈ Wᶜ
    · exact ⟨a, haF, mem_connectedComponentIn ha⟩
    · have haW : a ∈ W := not_not.1 haF
      set U' := connectedComponentIn W a
      have hU'o : IsOpen U' := hW.connectedComponentIn
      have haU' : a ∈ U' := mem_connectedComponentIn haW
      have hdisj : Disjoint U U' := by
        rw [Set.disjoint_left]
        intro w hwU hwU'
        have e1 : U = connectedComponentIn W w := connectedComponentIn_eq hwU
        have e2 : U' = connectedComponentIn W w := connectedComponentIn_eq hwU'
        exact ha (by rw [e1, ← e2]; exact haU')
      have hU'ne : U' ≠ univ := fun h => by
        obtain ⟨z, hz⟩ := hne
        exact hz (connectedComponentIn_subset _ _ (h ▸ mem_univ z))
      obtain ⟨b, hb⟩ := nonempty_frontier_iff.2 ⟨⟨a, haU'⟩, hU'ne⟩
      have hbU' : b ∉ U' := fun h => by
        rw [frontier, hU'o.interior_eq] at hb; exact hb.2 h
      have hbF : b ∈ Wᶜ := by
        intro hbHS
        have hnb : connectedComponentIn W b ∈ 𝓝 b :=
          hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hbHS)
        obtain ⟨w, hwb, hwU'⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hb) _ hnb
        have e1 : connectedComponentIn W b = connectedComponentIn W w := connectedComponentIn_eq hwb
        have e2 : U' = connectedComponentIn W w := connectedComponentIn_eq hwU'
        exact hbU' (by rw [e2, ← e1]; exact mem_connectedComponentIn hbHS)
      have hcl : closure U' ⊆ Uᶜ := fun z hz hzU =>
        Set.disjoint_left.1 (hdisj.closure_right hUo) hzU hz
      have hsub := (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure haU') hcl
      exact ⟨b, hbF, hsub (frontier_subset_closure hb)⟩
  have hsub : connectedComponentIn Wᶜ b ⊆ connectedComponentIn Uᶜ a := by
    rw [connectedComponentIn_eq hbK]
    exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hbF) ((connectedComponentIn_subset _ _).trans hFU))
  exact fun hbd => hunb b hbF (hbd.subset hsub)

/-- The component containing `c` of the disc `B(q,s)` off `K`. -/
def cell (q : ℂ) (s : ℝ) (c : ℂ) (K : Set ℂ) : Set ℂ := connectedComponentIn (ball q s \ K) c

theorem cell_subset (q : ℂ) (s : ℝ) (c : ℂ) (K : Set ℂ) : cell q s c K ⊆ ball q s \ K :=
  connectedComponentIn_subset _ _

theorem isOpen_cell {q : ℂ} {s : ℝ} {c : ℂ} {K : Set ℂ} (hK : IsClosed K) : IsOpen (cell q s c K) :=
  (isOpen_ball.sdiff hK).connectedComponentIn

/-- The outward ray from a point off the disc. -/
theorem unbounded_outside {q z : ℂ} {s : ℝ} (hs : 0 < s) (hz : z ∉ ball q s) {F : Set ℂ}
    (hF : (ball q s)ᶜ ⊆ F) : ¬ IsBounded (connectedComponentIn F z) := by
  have hd : s ≤ ‖z - q‖ := by rw [mem_ball, dist_eq_norm, not_lt] at hz; exact hz
  let g : ℝ → ℂ := fun t => q + (t : ℂ) * (z - q)
  have hg : Continuous g := by fun_prop
  have hsub : g '' Ici 1 ⊆ F := by
    rintro _ ⟨t, ht, rfl⟩
    apply hF
    rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
    have h1 : ‖g t - q‖ = t * ‖z - q‖ := by
      simp only [g, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (zero_le_one.trans ht)]
    rw [h1]
    nlinarith [mem_Ici.1 ht]
  have hz1 : z ∈ g '' Ici 1 := ⟨1, self_mem_Ici, by simp [g]⟩
  have hc := (isPreconnected_Ici.image g hg.continuousOn).subset_connectedComponentIn hz1 hsub
  intro hb
  obtain ⟨R, hR⟩ := (hb.subset hc).subset_closedBall q
  have h2 : g (max 1 ((|R|+1)/s)) ∈ closedBall q R := hR ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩
  rw [mem_closedBall, dist_eq_norm] at h2
  have h1 : ‖g (max 1 ((|R|+1)/s)) - q‖ = max 1 ((|R|+1)/s) * ‖z - q‖ := by
    simp only [g, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  rw [h1] at h2
  have h3 : (|R|+1)/s * s ≤ max 1 ((|R|+1)/s) * ‖z - q‖ :=
    mul_le_mul (le_max_right _ _) hd hs.le (zero_le_one.trans (le_max_left _ _))
  rw [div_mul_cancel₀ _ hs.ne'] at h3
  linarith [le_abs_self R]

theorem isSimplyConnected_cell {q : ℂ} {s : ℝ} {c : ℂ} {K : Set ℂ} (hK : IsClosed K)
    (hKc : IsPreconnected K) (hout : ¬ K ⊆ ball q s) (hc : c ∈ ball q s \ K) :
    IsSimplyConnected (cell q s c K) := by
  have hs : 0 < s := pos_of_mem_ball hc.1
  obtain ⟨w, hwK, hw⟩ := not_subset.1 hout
  have hcompl : (ball q s \ K)ᶜ = (ball q s)ᶜ ∪ K := by
    ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_union]; tauto
  refine isSimplyConnected_component (isOpen_ball.sdiff hK) ⟨w, fun h => hw h.1⟩ (fun z hz => ?_) hc
  rw [hcompl] at hz ⊢
  by_cases hzb : z ∈ ball q s
  · have hzK : z ∈ K := hz.resolve_left (fun h => h hzb)
    have hwz : w ∈ connectedComponentIn ((ball q s)ᶜ ∪ K) z :=
      hKc.subset_connectedComponentIn hzK subset_union_right hwK
    rw [connectedComponentIn_eq hwz]
    exact unbounded_outside hs hw subset_union_left
  · exact unbounded_outside hs hzb subset_union_left

/-- The cell is relatively closed in the cut disc. -/
theorem mem_cell_of_mem_closure {q : ℂ} {s : ℝ} {c : ℂ} {K : Set ℂ} (hK : IsClosed K) {z : ℂ}
    (hz : z ∈ closure (cell q s c K)) (hzW : z ∈ ball q s \ K) : z ∈ cell q s c K := by
  have hW : IsOpen (ball q s \ K) := isOpen_ball.sdiff hK
  obtain ⟨w, hwz, hwc⟩ := mem_closure_iff_nhds.1 hz _
    (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzW))
  have e1 : connectedComponentIn (ball q s \ K) z = connectedComponentIn (ball q s \ K) w :=
    connectedComponentIn_eq hwz
  have e2 : cell q s c K = connectedComponentIn (ball q s \ K) w := connectedComponentIn_eq hwc
  rw [e2, ← e1]
  exact mem_connectedComponentIn hzW

/-! ### Measurability -/

section Meas

variable {X : Type*} [MeasurableSpace X] {K : X → Set ℂ}

/-- Compact inclusion in the random cell is observed. -/
theorem measurableSet_closedBall_subset_cell (hKcl : ∀ x, IsClosed (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    (q : ℂ) (s : ℝ) (c a : ℂ) (t : ℝ) :
    MeasurableSet {x | closedBall a t ⊆ cell q s c (K x)} := by
  have hW (a : ℂ) (t : ℝ) : MeasurableSet {x | closedBall a t ⊆ ball q s \ K x} := by
    have he : {x | closedBall a t ⊆ ball q s \ K x} =
        {_x : X | closedBall a t ⊆ ball q s} ∩ {x | Disjoint (closedBall a t) (K x)} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, subset_sdiff]
    rw [he]
    exact (MeasurableSet.const _).inter (hK a t)
  rcases lt_or_ge t 0 with ht | ht
  · simp [closedBall_eq_empty.2 ht]
  have hmem : MeasurableSet {x | a ∈ cell q s c (K x)} := by
    have he : {x | a ∈ cell q s c (K x)} = ⋃ n : ℕ,
        {x | a ∈ connectedComponentIn (ratDiscUnion (ratDiscIndices (ball q s \ K x) n)) c} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro ha
        have hWo : IsOpen (ball q s \ K x) := isOpen_ball.sdiff (hKcl x)
        have hc : c ∈ ball q s \ K x := by
          by_contra hc
          rw [cell, connectedComponentIn_eq_empty hc] at ha
          exact ha
        have hcc : c ∈ cell q s c (K x) := mem_connectedComponentIn hc
        obtain ⟨n, hn⟩ := exists_mem_connectedComponentIn_ratDiscUnion (hWo.connectedComponentIn (x := c))
          (isConnected_connectedComponentIn_iff.2 hc) hcc ha
        refine ⟨n, connectedComponentIn_mono _ (ratDiscUnion_mono fun k hk => ?_) hn⟩
        rw [mem_ratDiscIndices] at hk ⊢
        exact ⟨hk.1, hk.2.trans (cell_subset _ _ _ _)⟩
      · rintro ⟨n, hn⟩
        exact connectedComponentIn_mono _ (ratDiscUnion_ratDiscIndices_subset _ _) hn
    rw [he]
    refine MeasurableSet.iUnion fun n => ?_
    exact measurableSet_setOfPred.2 (measurable_comp_ratDiscIndices hW
      (fun S => a ∈ connectedComponentIn (ratDiscUnion S) c) n)
  have he : {x | closedBall a t ⊆ cell q s c (K x)} =
      {x | closedBall a t ⊆ ball q s \ K x} ∩ {x | a ∈ cell q s c (K x)} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · exact fun h => ⟨h.trans (cell_subset _ _ _ _), h (mem_closedBall_self ht)⟩
    · rintro ⟨h1, h2⟩
      have e : cell q s c (K x) = connectedComponentIn (ball q s \ K x) a := connectedComponentIn_eq h2
      rw [e]
      exact (convex_closedBall a t).isPreconnected.subset_connectedComponentIn (mem_closedBall_self ht) h1
  rw [he]
  exact (hW a t).inter hmem

/-- The parameters at which the cell is a proper simply connected domain with centre `c`. -/
def cellOK (q : ℂ) (s : ℝ) (c : ℂ) (K : X → Set ℂ) : Set X :=
  {x | c ∈ ball q s \ K x ∧ ¬ K x ⊆ closedBall q s}

theorem measurableSet_cellOK (hKcl : ∀ x, IsClosed (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    (q : ℂ) (s : ℝ) (c : ℂ) : MeasurableSet (cellOK q s c K) := by
  have h1 : {x | c ∈ ball q s \ K x} = {_x : X | c ∈ ball q s} ∩ {x | Disjoint (closedBall c 0) (K x)} := by
    ext x; simp [closedBall_zero]
  have h2 : {x | ¬ K x ⊆ closedBall q s} =
      ⋃ k : {k : ℕ // closedBall (ratDiscCenter k) (ratDiscRadius k) ⊆ (closedBall q s)ᶜ},
        {x | Disjoint (closedBall (ratDiscCenter k) (ratDiscRadius k)) (K x)}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_subset]
    constructor
    · rintro ⟨z, hzK, hz⟩
      obtain ⟨k, hzk, hk⟩ := exists_ratDisc isClosed_closedBall.isOpen_compl hz
      exact ⟨⟨k, hk⟩, fun hd => Set.disjoint_left.1 hd (ball_subset_closedBall hzk) hzK⟩
    · rintro ⟨⟨k, hk⟩, hd⟩
      obtain ⟨z, hz, hzK⟩ := not_disjoint_iff.1 hd
      exact ⟨z, hzK, hk hz⟩
  have he : cellOK q s c K = {x | c ∈ ball q s \ K x} ∩ {x | ¬ K x ⊆ closedBall q s} := rfl
  rw [he, h1, h2]
  exact ((MeasurableSet.const _).inter (hK _ _)).inter (MeasurableSet.iUnion fun k => (hK _ _).compl)

open Classical in
/-- The cell, replaced by a fixed disc at the parameters where it is not used. -/
def cell' (q : ℂ) (s : ℝ) (c : ℂ) (K : X → Set ℂ) (x : X) : Set ℂ :=
  if x ∈ cellOK q s c K then cell q s c (K x) else ball c 1

/-- **Measurable normalized Riemann maps of the cells.** -/
theorem exists_cell_map (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    (q : ℂ) (s : ℝ) (c : ℂ) :
    ∃ F : X → ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, Measurable fun x => F x z) ∧
      ∀ x ∈ cellOK q s c K, IsConformalBijection (F x) (ball 0 1) (cell q s c (K x)) ∧
        F x 0 = c ∧ 0 < deriv (F x) 0 := by
  have hOKm := measurableSet_cellOK hKcl hK q s c
  have hcase : ∀ x, x ∈ cellOK q s c K → cell' q s c K x = cell q s c (K x) := fun x hx => ite_eq_left hx
  have hcase' : ∀ x, x ∉ cellOK q s c K → cell' q s c K x = ball c 1 := fun x hx => ite_eq_right hx
  have hprops : ∀ x, IsOpen (cell' q s c K x) ∧ IsConnected (cell' q s c K x) ∧
      IsSimplyConnected (cell' q s c K x) ∧ cell' q s c K x ≠ univ ∧ c ∈ cell' q s c K x := by
    intro x
    by_cases hx : x ∈ cellOK q s c K
    · rw [hcase x hx]
      refine ⟨isOpen_cell (hKcl x), isConnected_connectedComponentIn_iff.2 hx.1,
        isSimplyConnected_cell (hKcl x) (hKc x) (fun h => hx.2 (h.trans ball_subset_closedBall)) hx.1,
        fun h => ?_, mem_connectedComponentIn hx.1⟩
      exact hx.2 fun z hz => absurd hz ((cell_subset q s c (K x) (h ▸ mem_univ z)).2)
    · rw [hcase' x hx]
      refine ⟨isOpen_ball, ⟨⟨c, mem_ball_self one_pos⟩, (convex_ball c 1).isPreconnected⟩,
        isSimplyConnected_ball c one_pos, fun h => ?_, mem_ball_self one_pos⟩
      have : c + 1 ∈ ball c 1 := h ▸ mem_univ _
      simp at this
  have hmeas : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | closedBall a t ⊆ cell' q s c K x} := by
    intro a t
    have he : {x | closedBall a t ⊆ cell' q s c K x} =
        (cellOK q s c K ∩ {x | closedBall a t ⊆ cell q s c (K x)}) ∪
          ((cellOK q s c K)ᶜ ∩ {_x : X | closedBall a t ⊆ ball c 1}) := by
      ext x
      by_cases hx : x ∈ cellOK q s c K
      · simp only [mem_ofPred_eq, hcase x hx, mem_union, mem_inter_iff, hx, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false]
      · simp only [mem_ofPred_eq, hcase' x hx, mem_union, mem_inter_iff, hx, false_and, mem_compl_iff,
          not_false_eq_true, true_and, false_or]
    rw [he]
    exact (hOKm.inter (measurableSet_closedBall_subset_cell hKcl hK q s c a t)).union
      (hOKm.compl.inter (MeasurableSet.const _))
  obtain ⟨F, hF, hFm, -⟩ := exists_measurable_normalizedRiemannMap (fun x => (hprops x).1)
    (fun x => (hprops x).2.1) (fun x => (hprops x).2.2.1) (fun x => (hprops x).2.2.2.1)
    (fun x => (hprops x).2.2.2.2) hmeas
  exact ⟨F, hFm, fun x hx => by rw [← hcase x hx]; exact hF x⟩

end Meas

end IGBlueprint.Lib.N30_2Fin
