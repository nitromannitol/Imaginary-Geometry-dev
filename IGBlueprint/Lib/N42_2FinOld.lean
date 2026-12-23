import IGBlueprint.Lib.N42_2_PrefixField
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N72_10Scalar

/-!
# Node 42.2: the normal word of the old wall data, and the prefix relation is measurable

`inner_fits`: when a word fits the wall data `b`, so does the word `b.innerWord K`, whose marks are
`0` and the genuine jumps of the data. Marks of weight zero and repeated marks of the first word
disappear here.
`measurable_prefix`: the pairs of curves with `D` an initial part of `p` form a Borel set.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real unitInterval

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

/-- Equal heights off a finite set give equal cumulative weights. -/
theorem cum_of_heights {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    {F : Set ℝ} (hF : F.Finite) (h : ∀ y ∉ F, w.heights k y = v.heights k y) (s : Side) {r : ℝ}
    (hr : 0 ≤ r) : w.cum s r = v.cum s r := by
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (F ∪ N7_3Fin.spots w s ∪ N7_3Fin.spots v s)).Finite :=
    ((hF.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)).preimage
      fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
  have hne : ∀ᶠ z in 𝓝[>] r, z ∉ (fun z : ℝ => s.sign * z) ⁻¹'
      (F ∪ N7_3Fin.spots w s ∪ N7_3Fin.spots v s) := by
    have h1 := (hfin.sdiff (t := {r})).isClosed.isOpen_compl.mem_nhds (x := r) (fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzr hzF
    exact hz ⟨hzF, ne_of_gt hzr⟩
  obtain ⟨z, h1, h2, h3, h4⟩ := ((N7_3Fin.cum_right_cont hw s r).and
    ((N7_3Fin.cum_right_cont hv s r).and (hne.and self_mem_nhdsWithin))).exists
  have hz : 0 < z := hr.trans_lt h4
  have hss : s.sign * (s.sign * z) = z := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  simp only [mem_preimage, mem_union, not_or, Finset.mem_coe] at h3
  have h5 := h _ h3.1.1
  rw [N7_3Fin.heights_cum hw s (by rw [hss]; exact hz) (N7_3Fin.not_spot h3.1.2),
    N7_3Fin.heights_cum hv s (by rw [hss]; exact hz) (N7_3Fin.not_spot h3.2), hss, h1, h2] at h5
  have h6 := mul_left_cancel₀ (mul_ne_zero (N7_3Fin.sign_ne s) (N7_3Fin.lam_pos hk).ne') h5
  linarith

/-- **The normal word fits the same wall data.** -/
theorem inner_fits {K : ℝ} (hK : 0 < K) {v : Word} {b : Steps} (hm : Fits422 K v b) :
    Fits422 K (b.innerWord K) b := by
  obtain ⟨hv, hb, hfit⟩ := hm
  have hbx : (b.exchangeBanks (π * chi (dual K))).valid := exchange_valid422 _ _ hb
  have ho : (b.innerWord K).ordered := N5_2.word_ordered _ _ _ _
  have hinv : ∀ y : ℝ, -(-y⁻¹)⁻¹ = y := fun y => by rw [inv_neg, neg_neg, inv_inv]
  -- the heights of the two words agree off a finite set
  set F : Set ℝ := (b.innerWord K).marks ∪ ↑(b.exchangeBanks (π * chi (dual K))).changes ∪
    ↑((v.outerSteps K).changes.image fun y => -y⁻¹) ∪ {0} with hFd
  have hF : F.Finite := (((N5_2Fin.finite_marks _).union (Finset.finite_toSet _)).union
    (Finset.finite_toSet _)).union (finite_singleton 0)
  have hh : ∀ y ∉ F, (b.innerWord K).heights K y = v.heights K y := by
    intro y hy
    simp only [hFd, mem_union, not_or, Finset.mem_coe, mem_singleton_iff] at hy
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hy
    have e1 : (b.innerWord K).heights K y = (b.exchangeBanks (π * chi (dual K))).value y := by
      show ((b.exchangeBanks (π * chi (dual K))).word K 0 0).heights K y = _
      rw [N5_2Fin.heights_value hK hbx 0 0 h4 (by rwa [add_zero]), add_zero]
      ring
    have h5 : -y⁻¹ ∉ b.changes := fun h => h2 (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨_, h, hinv y⟩))
    have h6 : -y⁻¹ ∉ (v.outerSteps K).changes := fun h => h3 (Finset.mem_image.2 ⟨_, h, hinv y⟩)
    rw [e1]
    show -b.value (-y⁻¹) + (if y < 0 then -(π * chi (dual K)) else π * chi (dual K)) = _
    rw [hfit _ h5 h6]
    show -(-v.heights K (-(-y⁻¹)⁻¹) + (if -y⁻¹ < 0 then -(-π * chi (dual K)) else -π * chi (dual K))) +
      _ = _
    rw [hinv]
    rcases lt_or_gt_of_ne h4 with h | h
    · have h7 : ¬ -y⁻¹ < 0 := not_lt.2 (neg_nonneg.2 (inv_nonpos.2 h.le))
      rw [ite_eq_right h7, ite_eq_left h]
      ring
    · have h7 : -y⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 h)
      rw [ite_eq_left h7, ite_eq_right (not_lt.2 h.le)]
      ring
  have hleg : (b.innerWord K).legal := ⟨ho, fun s r hr => by
    rw [cum_of_heights hK ho hv.1 hF hh s hr]
    exact hv.2 s r hr⟩
  have houter : ∀ v : Word, (v.outerSteps K).valid := fun v =>
    exchange_valid422 _ _ (wallData_valid422 K v)
  refine ⟨hleg, hb, fun y hy hy' => ?_⟩
  refine value_eq422 hb (houter _) (b.changes ∪ (v.outerSteps K).changes ∪
    insert 0 (hF.toFinset.image fun y => -y⁻¹)) (fun z hz => ?_) y hy hy'
  simp only [Finset.mem_union, Finset.mem_insert, not_or] at hz
  have hzF : -z⁻¹ ∉ F := fun h => hz.2.2 (Finset.mem_image.2
    ⟨_, hF.mem_toFinset.2 h, hinv z⟩)
  rw [hfit z hz.1.1 hz.1.2]
  show -v.heights K (-z⁻¹) + _ = -(b.innerWord K).heights K (-z⁻¹) + _
  rw [hh _ hzF]

/-- **The prefix relation is a Borel set.** -/
theorem measurable_prefix : MeasurableSet {p : Curve × Curve | p.1.Prefix p.2} := by
  have key : ∀ D p : Curve, D.Prefix p ↔ ∀ n : ℕ, ∃ m : ℕ,
      dist D (p.part 0 ((denseSeq I m : I) : ℝ)) < 1 / ((n : ℝ) + 1) := by
    intro D p
    have hg : Continuous fun t : I => p.part 0 (t : ℝ) :=
      (N5_4.continuous_prefix p).comp continuous_subtype_val
    have h1 : D.Prefix p ↔ D ∈ range fun t : I => p.part 0 (t : ℝ) :=
      ⟨fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, e⟩⟩
    have h2 : (range fun t : I => p.part 0 (t : ℝ)) =
        closure (range ((fun t : I => p.part 0 (t : ℝ)) ∘ denseSeq I)) := by
      refine Subset.antisymm ?_
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩) (isCompact_range hg).isClosed)
      exact hg.range_subset_closure_image_dense (denseRange_denseSeq I) |>.trans
        (closure_mono (by rw [range_comp]))
    rw [h1, h2, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨m, rfl⟩, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, h3⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩
  have e : {p : Curve × Curve | p.1.Prefix p.2} = ⋂ n : ℕ, ⋃ m : ℕ,
      {p : Curve × Curve | dist p.1 (p.2.part 0 ((denseSeq I m : I) : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact key p.1 p.2
  rw [e]
  have hp : ∀ t : ℝ, Measurable fun c : Curve => c.part 0 t := fun t =>
    CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((0, t) : ℝ × ℝ))))
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    measurableSet_lt (measurable_fst.dist ((hp _).comp measurable_snd)) measurable_const

end IGBlueprint.Lib.N42_2
