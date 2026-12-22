import IGBlueprint.S35TargetsData
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 35.3: a common prefix after the split gives equal prefixes up to the split

* `available_mono`: if two points can be reached together after a prefix, they can be reached
  together after every shorter prefix.
* `availSet_eq`: the times of a curve at which the two points are available, read from a prefix
  at whose end they are not.
* `splitAt35`: if two curves have a common prefix at whose end the points are separated, their
  prefixes up to the split are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical Pointwise

namespace IGBlueprint.Lib.N35_3

theorem prefix_trace_mono (a : Curve) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1) :
    (a.part 0 t₁).trace ⊆ (a.part 0 t₂).trace := by
  rw [N15_1.trace_part a le_rfl h0 (h12.trans h2), N15_1.trace_part a le_rfl (h0.trans h12) h2]
  exact image_mono (Icc_subset_Icc le_rfl h12)

theorem available_mono (U : Region) (v u : Sph) (a : Curve) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁)
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1) (h : availableTogether U v u a t₂) :
    availableTogether U v u a t₁ := by
  have hs := prefix_trace_mono a h0 h12 h2
  obtain ⟨hv, hu, A, ⟨z, hz, rfl⟩, hvA, huA⟩ := h
  have hd : U \ (a.part 0 t₂).trace ⊆ U \ (a.part 0 t₁).trace := diff_subset_diff_right hs
  have hc := connectedComponentIn_mono z hd
  exact ⟨fun h => hv (hs h), fun h => hu (hs h), _, ⟨z, hd hz, rfl⟩,
    closure_mono hc hvA, closure_mono hc huA⟩

/-- Availability depends only on the prefix. -/
theorem available_congr (U : Region) (v u : Sph) (a b : Curve) {t s : ℝ}
    (h : a.part 0 t = b.part 0 s) :
    availableTogether U v u a t ↔ availableTogether U v u b s := by
  unfold availableTogether
  rw [h]

theorem availSet_eq (U : Region) (v u : Sph) (a : Curve) {t : ℝ} (ht : t ∈ unitInterval)
    (hn : ¬ availableTogether U v u a t) :
    insert 0 {r ∈ unitInterval | availableTogether U v u a r} =
      t • insert (0 : ℝ) {x ∈ unitInterval | availableTogether U v u a (t * x)} := by
  ext r
  constructor
  · rintro (rfl | ⟨hr, ha⟩)
    · exact ⟨0, mem_insert _ _, by simp⟩
    · have hrt : r < t := by
        by_contra hc
        exact hn (available_mono U v u a ht.1 (not_lt.1 hc) hr.2 ha)
      have ht0 : 0 < t := hr.1.trans_lt hrt
      have he : t * (r / t) = r := mul_div_cancel₀ r ht0.ne'
      refine ⟨r / t, mem_insert_of_mem _ ⟨⟨div_nonneg hr.1 ht.1, (div_le_one ht0).2 hrt.le⟩, ?_⟩, ?_⟩
      · rw [he]; exact ha
      · exact he
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | ⟨hx, ha⟩
    · left; simp
    · right
      exact ⟨unitInterval.mul_mem ht hx, ha⟩

theorem splitAt35 (U : Region) (v u : Sph) (a b : Curve)
    (t s : ℝ) (ht : t ∈ unitInterval) (hs : s ∈ unitInterval)
    (he : a.part 0 t = b.part 0 s) (hn : ¬ availableTogether U v u a t) :
    agreeToSplit U v u a b := by
  have hp : ∀ x ∈ unitInterval, a.part 0 (t * x) = b.part 0 (s * x) := fun x hx => by
    rw [← N1_1.part_part a ht hx, ← N1_1.part_part b hs hx, he]
  have hX : {x ∈ unitInterval | availableTogether U v u b (s * x)} =
      {x ∈ unitInterval | availableTogether U v u a (t * x)} := by
    ext x
    exact and_congr_right fun hx => (available_congr U v u a b (hp x hx)).symm
  have hm : sSup (insert (0 : ℝ) {x ∈ unitInterval | availableTogether U v u a (t * x)}) ∈
      unitInterval := by
    have hb : ∀ x ∈ insert (0 : ℝ) {x ∈ unitInterval | availableTogether U v u a (t * x)},
        x ≤ 1 := by
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.2
    exact ⟨le_csSup ⟨1, hb⟩ (mem_insert _ _), csSup_le (insert_nonempty _ _) hb⟩
  unfold agreeToSplit Curve.toSplit
  rw [availSet_eq U v u a ht hn,
    availSet_eq U v u b hs (fun h => hn ((available_congr U v u a b he).2 h)), hX,
    Real.sSup_smul_of_nonneg ht.1, Real.sSup_smul_of_nonneg hs.1]
  exact hp _ hm

end IGBlueprint.Lib.N35_3
