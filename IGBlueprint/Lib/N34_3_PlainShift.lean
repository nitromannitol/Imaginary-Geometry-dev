import IGBlueprint.ContourCells
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N42_1WordField

/-!
# The quarter period shift of the pocket heights (node 34.3 card 14 step 6, node 34.4)

A pocket of the chord carries the heights `-λ(1-k/2)` on the negative half line and
`-λ` on the positive half line. Raised by `π χ / 2` (a quarter of the period) they are
the plain heights `λ', -λ'` of the dual parameter `16/k`. No upper bound on `k` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint

/-- The two heights after the shift. -/
theorem pocket_heights_shift (k : ℝ) (hk : 0 < k) :
    -lam k*(1-k/2) + π*chi k/2 = lam (dual k) ∧ -lam k + π*chi k/2 = -lam (dual k) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r^2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  have hs : Real.sqrt (r^2) = r := Real.sqrt_sq hr.le
  have hl : lam (r^2) = π / r := by
    show π / Real.sqrt (r^2) = π / r
    rw [hs]
  have hc : chi (r^2) = 2/r - r/2 := by
    show 2 / Real.sqrt (r^2) - Real.sqrt (r^2) / 2 = 2/r - r/2
    rw [hs]
  have hd : lam (dual (r^2)) = π*r/4 := by
    have h4 : Real.sqrt (16/r^2) = 4/r := by
      rw [show (16:ℝ)/r^2 = (4/r)^2 by ring, Real.sqrt_sq (by positivity)]
    show π / Real.sqrt (16/r^2) = π*r/4
    rw [h4]; field_simp
  rw [hl, hc, hd]
  constructor <;> · field_simp; ring

/-- Step 6: raised by a quarter period the pocket heights are the plain dual ones. -/
theorem pocket_plain_shift (k : ℝ) (hk : 0 < k) :
    Measurable (fun g : HField => shift g (π*chi k/2)) ∧
      ((⟨fun x => if x < 0 then -lam k*(1-k/2) else -lam k, {0}⟩ : Steps).law).map
          (fun g => shift g (π*chi k/2)) =
        (plainHeights (dual k)).law := by
  refine ⟨N25_2.measurable_add_fld _, ?_⟩
  set b : Steps := ⟨fun x => if x < 0 then -lam k*(1-k/2) else -lam k, {0}⟩ with hb
  set b' : Steps := plainHeights (dual k) with hb'
  have valid : ∀ u v : ℝ, (⟨fun x => if x < 0 then u else v, {0}⟩ : Steps).valid := by
    intro u v y hy
    have hy0 : y ≠ 0 := by simpa using hy
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      have hz' : z < 0 := hz
      simp [hz', h]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
      simp [hz', not_lt.2 h.le]
  have hm := N42_1WordField.steps_mean_spec (b := b) (valid _ _)
  have hm' := N42_1WordField.steps_mean_spec (b := b') (valid _ _)
  set c : ℝ := π*chi k/2 with hc
  have hloc : LocallyIntegrableOn b.mean (points hWin) :=
    hm.1.continuousOn.locallyIntegrableOn hWin.isOpen.measurableSet
  have h2 : InteractingSLE.IsBoundedHarmonicExtension b'.value (b'.changes : Set ℝ)
      (fun z => b.mean z + c) := by
    obtain ⟨hh, ⟨C, hC⟩, hl⟩ := hm
    refine ⟨fun z hz => (hh z hz).add (InnerProductSpace.harmonicAt_const _),
      ⟨C + |c|, fun z hz => (abs_add_le _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => ?_⟩
    have e : b'.value x = b.value x + c := by
      change (if x < 0 then lam (dual k) else -lam (dual k)) =
        (if x < 0 then -lam k*(1-k/2) else -lam k) + c
      obtain ⟨h1, h2⟩ := pocket_heights_shift k hk
      split_ifs
      · exact h1.symm
      · exact h2.symm
    rw [e]
    exact (hl x hx).add_const c
  have heq : EqOn (fun z => b.mean z + c) b'.mean QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (b'.changes.finite_toSet) hm' h2
  have e : ∀ φ : HTest, ∫ x, b'.mean x * φ x = ∫ x, (fun z => b.mean z - (-c)) x * φ x :=
      fun φ => by
    congr 1
    funext x
    by_cases hx : x ∈ points hWin
    · have h3 : b.mean x + c = b'.mean x := heq hx
      change b'.mean x * φ x = (b.mean x - (-c)) * φ x
      rw [sub_neg_eq_add, h3]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm)
      rw [this, mul_zero, mul_zero]
  have hlaw : gffLaw hWin b'.mean = gffLaw hWin (fun z => b.mean z - (-c)) := by
    unfold gffLaw GFF
    simp_rw [e]
  change (gffLaw hWin b.mean).map (fun g => shift g c) = gffLaw hWin b'.mean
  rw [hlaw, N14_1.gffLaw_sub_const hloc (-c), neg_neg]

end IGBlueprint.Lib.N34_3
