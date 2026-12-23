import IGBlueprint.Lib.N50_2FinTyp
import IGBlueprint.Lib.N48_1FinPos

/-!
# Node 50.2: the targets of clean hosts are dense

`upper_of_lower`: the change of the colors turns a clean disk of the past into a clean disk of the future. `clean_right`: with positive probability
a disk of the future is clean. `mk_list`: a list in the half-plane from a dense countable set. `exStep`: the step `ExStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit dl swp law_swp measurable_swp geo_ae same_window lens_code)
open IGBlueprint.Lib.N48_1Fin (diskAt_spec)

variable {K : ℝ}

/-- **A clean disk of the past is a clean disk of the future** of the field with the exchanged colors. -/
theorem upper_of_lower (hK : narrow K) {G : HGraph} {z : ℂ} {L R : PlaneField → Ray} {h : PlaneField} (p : N48_1Fin.Past K G z L R h) {l : Lens}
    (hl : l.cleanLower (dual K) z (wls (L h) (R h))) :
    ∃ l' : Lens, l'.cleanUpper (dual K) z (wls (L (swp (dual K) h)) (R (swp (dual K) h))) ∧ l'.window z = l.window z := by
  obtain ⟨N, -, -, -, -, H⟩ := p.lens hK
  obtain ⟨h1, h2, h3, h4⟩ := hl
  obtain ⟨hF, -, -⟩ := H l h1 h2
  obtain ⟨A, B, M, nA, nB, w1, w2, -⟩ := p.turn.walls
  have ec := N36_2Fin.chartAt_dl l (-N - 1) z
  have eA : ∀ n, planeBranch z (A.addIndex n).sequence = planeBranch z A.sequence := fun n => by
    rw [N48_1Fin.branch_eq nA, ← N48_1Fin.branch_eq nA 0, N26_1Fin.addIndex_zero]
  have eB : ∀ n, planeBranch z (B.addIndex n).sequence = planeBranch z B.sequence := fun n => by
    rw [N48_1Fin.branch_eq nB, ← N48_1Fin.branch_eq nB 0, N26_1Fin.addIndex_zero]
  rw [w1] at h4
  obtain ⟨f1, f2⟩ := hF
  rw [w2] at f1 ⊢
  refine ⟨_, ⟨f1, f2, by rw [ec]; exact h3, ?_⟩, ?_⟩
  · intro s
    cases s
    · have h6 : (∀ x ∈ l.chartAt z '' closure Side.left.physicalRay, (planeBranch z (B.addIndex M).sequence).visits x = 1) ∧
        Disjoint (bank (l.chartAt z) Side.left) (planeBranch z A.sequence).trace := h4 .left
      rw [eB] at h6
      show (∀ x ∈ (dl l (-N - 1)).chartAt z '' closure Side.left.physicalRay, (planeBranch z B.sequence).visits x = 1) ∧
        Disjoint (bank ((dl l (-N - 1)).chartAt z) Side.left) (planeBranch z (A.addIndex (-M - 1)).sequence).trace
      rw [eA, ec]; exact h6
    · have h6 : (∀ x ∈ l.chartAt z '' closure Side.right.physicalRay, (planeBranch z A.sequence).visits x = 1) ∧
        Disjoint (bank (l.chartAt z) Side.right) (planeBranch z (B.addIndex M).sequence).trace := h4 .right
      rw [eB] at h6
      show (∀ x ∈ (dl l (-N - 1)).chartAt z '' closure Side.right.physicalRay, (planeBranch z (A.addIndex (-M - 1)).sequence).visits x = 1) ∧
        Disjoint (bank ((dl l (-N - 1)).chartAt z) Side.right) (planeBranch z B.sequence).trace
      rw [eA, ec]; exact h6
  · refine TopologicalSpace.Opens.ext ?_
    show points _ = points _
    rw [N34_5FinPrj.points_window, N34_5FinPrj.points_window, N36_2Fin.physical_dl]

/-- **A list in the half-plane** from a countable dense set. -/
theorem mk_list {A : Set ℂ} (hA : A ⊆ H) (hd : H ⊆ closure A) (hc : A.Countable) : ∃ q : SeedList, inHalf q ∧ ∀ i, q i ∈ A := by
  have hi : A.Infinite := fun hf => by
    rw [hf.isClosed.closure_eq] at hd
    refine (infinite_range_of_injective (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) fun a b h => ?_) (hf.subset ?_)
    · simpa using h
    · rintro _ ⟨n, rfl⟩
      refine hd ?_
      show 0 < (((n : ℂ) + 1) * Complex.I).im
      simp; positivity
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
  have hr : range (fun n => (e n : ℂ)) = A := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  exact ⟨fun n => e n, ⟨⟨by rw [hr]; exact hA, by rw [hr]; exact hd⟩, Subtype.val_injective.comp e.injective⟩, fun i => (e i).2⟩

theorem ray_cl (s : Side) : closure s.physicalRay ⊆ closure half := IGBlueprint.Lib.N5_2Fin.ray_closure_half s

/-- The chart of a clean disk is an open map. -/
theorem up_open_image {l : Lens} (hv : l.valid) {z : ℂ} (hi : InjOn (l.chartAt z) (closure half)) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ H) :
    IsOpen ((fun y => l.project y + z) '' U) := by
  have h1 : DifferentiableOn ℂ (fun y => l.project y + z) U := ((N36_2Fin.prj_diff hv).mono hs).add_const z
  refine IGBlueprint.Lib.N24_3Fin.isOpen_image hU h1 fun x hx y hy e => ?_
  refine OnePoint.coe_injective (hi (subset_closure ⟨x, hs hx, rfl⟩) (subset_closure ⟨y, hs hy, rfl⟩) ?_)
  show l.chartAt z (pt x) = l.chartAt z (pt y)
  rw [N34_5FinPrj.chartAt_pt hv _ (hs hx), N34_5FinPrj.chartAt_pt hv _ (hs hy)]; exact congrArg pt e

/-- **The step `ExStep`.** -/
theorem exStep : ExStep := by
  intro I K Φ hK H1
  have hk := flw hK.1
  have h2K := N48_1Fin.dual_wide hK
  obtain ⟨q, hq, -⟩ := N34_5Fin.exists_sites (fun _ => 0) 0
  choose L R hLR using fun j => N36_2Fin.exists_two hk (q j)
  have hR : Rays K q L R := ⟨hq.dense.1, hLR⟩
  have hP := isProb_plaw (good hk)
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  have gA := geo_ae I.h343 I.h344 hk hq hLR
  obtain ⟨w, hw⟩ := N48_1Fin.clean_pos (P := plaw (sd (dual K))) (h := id) (z := q 0) hk h2K hF
    (by have := (hLR 0).1; unfold N32_3Fin.Smp at this; rwa [N36_2Fin.per hk] at this)
    (by have := (hLR 0).2; unfold N32_3Fin.Smp at this; rwa [N36_2Fin.per hk] at this) (by
    filter_upwards [gA] with h G
    exact G.many h2K 0 .left)
  have aeA := (((H1 q L R hR).and (siteStep I K q L R hK hR)).and gA)
  rw [← law_swp hk] at aeA
  have aeB := ae_of_ae_map (measurable_swp hk).aemeasurable aeA
  obtain ⟨h, ⟨hin, hcl⟩, ⟨⟨h1, h2⟩, G⟩, p⟩ := (((frequently_ae_mem_iff.2 hw.ne').and_eventually
    (aeB.and (N48_1Fin.past_ae I.h344 hK (N48_3Fin.fill_dev hK.1 I.h362).cont (hLR 0))))).exists
  obtain ⟨l, hl, -⟩ := upper_of_lower hK p hcl
  set h' := swp (dual K) h with hh'
  have hv : l.valid := hl.1.1.1
  -- each label in the window
  have key : ∀ j, q j ∈ points (l.window (q 0)) → ∃ y ∈ H, l.chartAt (q 0) (pt y) = pt (q j) ∧ Φ y := by
    intro j hj
    have hfit : Fit (dual K) (L 0 h') (R 0 h') l := ⟨hl.1, hl.2.1⟩
    obtain ⟨g1, g2⟩ := same_window G hfit hj
    obtain ⟨g3, g4⟩ := N36_2Fin.disk_ex G g1
    have g5 := lens_code G hfit g3 g2
    have ech : EqOn (l.chartAt (q 0)) ((hst K q L R h' 0 j).inC) (closure half) := fun x hx => by
      rw [← N36_2Fin.rdc_code l (q 0) hx, g5]
      exact N36_2Fin.rdc_code _ (q 0) hx
    have hc : (hst K q L R h' 0 j).clean := by
      refine ⟨(G.prj_act (N36_2Fin.site hq j) 0).2 g1, g3.1, g3.2, hl.2.2.1.congr ech, fun s => ?_⟩
      have hp : ∀ s : Side, closure s.physicalRay ⊆ closure half := fun s => ray_cl s
      have e1 : (hst K q L R h' 0 j).inC '' closure s.physicalRay = l.chartAt (q 0) '' closure s.physicalRay :=
        (image_congr fun x hx => ech (hp s hx)).symm
      have e2 : bank (hst K q L R h' 0 j).inC s = bank (l.chartAt (q 0)) s :=
        (image_congr fun x hx => ech (hp s (subset_closure hx))).symm
      have e3 := hl.2.2.2 s
      refine ⟨fun x hx => e3.1 x (e1 ▸ hx), ?_⟩
      show Disjoint (bank (hst K q L R h' 0 j).inC s) _
      rw [e2]; exact e3.2
    have S := h2 0 j hc
    exact ⟨_, S.q_mem, (ech (subset_closure ⟨_, S.q_mem, rfl⟩)).trans S.q_eq, h1 0 j hc⟩
  -- the targets are dense
  obtain ⟨z, hz, hzA⟩ := mk_list (A := {y | y ∈ H ∧ Φ y ∧ ∃ j, l.chartAt (q 0) (pt y) = pt (q j)}) (fun y hy => hy.1) (by
    intro y hy
    rw [mem_closure_iff]
    intro U hU hyU
    have o1 := up_open_image hv hl.2.2.1 (z := q 0) (hU.inter (isOpen_lt continuous_const Complex.continuous_im : IsOpen H)) inter_subset_right
    obtain ⟨x, ⟨t, ht, et⟩, j, hj⟩ := hq.dense.1.inter_open_nonempty _ o1 ⟨_, mem_image_of_mem _ ⟨hyU, hy⟩⟩
    have e1 : l.chartAt (q 0) (pt t) = pt (q j) := by
      rw [N34_5FinPrj.chartAt_pt hv _ ht.2, hj]; exact congrArg pt et
    have h3 : q j ∈ points (l.window (q 0)) := by
      have h4 : pt (q j) ∈ l.chartAt (q 0) '' half := ⟨_, ⟨t, ht.2, rfl⟩, e1⟩
      rw [N34_5FinPrj.img_window hv] at h4
      obtain ⟨v, hv1, e2⟩ := h4
      rwa [← OnePoint.coe_injective e2]
    obtain ⟨y', hy', e3, h5⟩ := key j h3
    have e4 : t = y' := OnePoint.coe_injective (hl.2.2.1 (subset_closure ⟨t, ht.2, rfl⟩) (subset_closure ⟨y', hy', rfl⟩) (e1.trans e3.symm))
    exact ⟨t, ht.1, ht.2, e4 ▸ h5, j, e1⟩) (by
    refine MapsTo.countable_of_injOn (f := fun y => l.project y + q 0) (t := range q) ?_ ?_ (countable_range q)
    rotate_left
    · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ e
      refine OnePoint.coe_injective (hl.2.2.1 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) ?_)
      show l.chartAt (q 0) (pt x) = l.chartAt (q 0) (pt y)
      rw [N34_5FinPrj.chartAt_pt hv _ hx, N34_5FinPrj.chartAt_pt hv _ hy]; exact congrArg pt e
    · rintro y ⟨hy, -, j, e⟩
      rw [N34_5FinPrj.chartAt_pt hv _ hy] at e
      exact ⟨j, (OnePoint.coe_injective e).symm⟩)
  exact ⟨z, hz, fun i => (hzA i).2.1⟩

end IGBlueprint.Lib.N50_2Fin
