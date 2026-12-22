import IGBlueprint.S42FirstData
import IGBlueprint.Lib.N27_3ShoreWordMeas
import IGBlueprint.Lib.N42_1WordReads

/-! The inner word of a recorded word and angle depends measurably on both. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped Real Classical

namespace IGBlueprint.Lib.N42_2

open N2_3KK InteractingSLE.Exist.Staged

/-- The signed steps of a word and an angle. -/
def angleSteps (K θ : ℝ) (w : Word) : Steps :=
  ((w.wallData (dual K)).withHeight (-θ*chi (dual K))).exchangeBanks (π*chi (dual K))

theorem angleSteps_valid (K θ : ℝ) (w : Word) : (angleSteps K θ w).valid := by
  intro y hy
  have h0 : y ≠ 0 := fun h => hy (by simp [angleSteps, Steps.exchangeBanks, h])
  have hb : -y⁻¹ ∉ w.breaks := by
    intro h
    refine hy ?_
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨-y⁻¹, h, ?_⟩)
    show -(-y⁻¹)⁻¹ = y
    rw [inv_neg, inv_inv, neg_neg]
  have hm : -y⁻¹ ∉ N7_1H.marksF w := by
    intro h
    exact hb (by simpa [N7_1H.marksF, Word.breaks, Finset.union_comm, List.toFinset_append] using h)
  have hloc := N7_1H.stepsOf_valid (dual K) w (-y⁻¹) hm
  have hc : Tendsto (fun z : ℝ => -z⁻¹) (𝓝 y) (𝓝 (-y⁻¹)) := (continuousAt_inv₀ h0).neg
  have hsgn : ∀ᶠ z in 𝓝 y, (z < 0 ↔ y < 0) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact ⟨fun _ => h, fun _ => hz⟩
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact ⟨fun h' => absurd h' (not_lt.2 (le_of_lt hz)), fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [hc.eventually hloc, hsgn] with z hz hs
  change -(w.heights (dual K) (-z⁻¹) + -θ*chi (dual K)) +
      (if z < 0 then -(π*chi (dual K)) else π*chi (dual K))
    = -(w.heights (dual K) (-y⁻¹) + -θ*chi (dual K)) +
      (if y < 0 then -(π*chi (dual K)) else π*chi (dual K))
  have hz' : w.heights (dual K) (-z⁻¹) = w.heights (dual K) (-y⁻¹) := hz
  rw [hz']
  simp only [hs]

theorem measurable_innerWord (K : ℝ) :
    Measurable fun p : ℝ × Word =>
      ((p.2.wallData (dual K)).withHeight (-p.1*chi (dual K))).innerWord K := by
  apply N42_1WordReads.measurable_of_fixed_counts
  intro nL nR
  let q (a : ℝ × WordData nL nR) : Fin (nL+nR+1) → ℝ := Fin.cons 0 (Fin.append a.2.1.1 a.2.1.2)
  let pt (i : ℕ) (a : ℝ × WordData nL nR) : ℝ :=
    if h : i < nL+nR+1 then -(q a ⟨i,h⟩)⁻¹ else 0
  have hq : ∀ j, Measurable fun a => q a j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [q, Fin.cons_zero]; exact measurable_const
    · simp only [q, Fin.cons_succ]
      refine Fin.addCases (fun l => ?_) (fun r => ?_) i
      · simp only [Fin.append_left]
        exact (measurable_pi_apply l).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
      · simp only [Fin.append_right]
        exact (measurable_pi_apply r).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hp : ∀ i, Measurable (pt i) := by
    intro i
    by_cases h : i < nL+nR+1
    · simp only [pt, dif_pos h]; exact ((hq _).inv).neg
    · simp only [pt, dif_neg h]; exact measurable_const
  have hbreaks : ∀ a : ℝ × WordData nL nR,
      (wordOf a.2).breaks = Finset.univ.image (q a) := by
    intro a
    ext x
    simp only [Word.breaks, wordOf, Finset.mem_insert, List.mem_toFinset, List.mem_map,
      List.mem_append, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨m, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩)
      · exact ⟨0, by simp [q, h]⟩
      · exact ⟨(Fin.castAdd nR i).succ, by simp [q]⟩
      · exact ⟨(Fin.natAdd nL j).succ, by simp [q]⟩
    · rintro ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact Or.inl (by simp [q])
      · refine Or.inr ?_
        refine Fin.addCases (fun l => ?_) (fun r => ?_) i
        · exact ⟨_, Or.inl ⟨l, rfl⟩, by simp [q]⟩
        · exact ⟨_, Or.inr ⟨r, rfl⟩, by simp [q]⟩
  have hJ : ∀ a : ℝ × WordData nL nR, (angleSteps K a.1 (wordOf a.2)).changes
      = (Finset.range (nL+nR+1)).image fun i => pt i a := by
    intro a
    change insert 0 ((wordOf a.2).breaks.image fun x => -x⁻¹) = _
    rw [hbreaks]
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro (h | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨0, by omega, by simp [pt, q, h]⟩
      · exact ⟨j.1, j.2, dif_pos j.2⟩
    · rintro ⟨i, hi, rfl⟩
      exact Or.inr ⟨_, ⟨⟨i,hi⟩, rfl⟩, by simp only [pt]; rw [dif_pos hi]⟩
  have hv : Measurable fun z : (ℝ × WordData nL nR) × ℝ =>
      (angleSteps K z.1.1 (wordOf z.1.2)).value z.2 := by
    have hw : Measurable fun z : (ℝ × WordData nL nR) × ℝ =>
        (wordOf z.1.2).heights (dual K) (-z.2⁻¹) := by
      have h1 : Measurable fun z : (ℝ × WordData nL nR) × ℝ =>
          (-z.2⁻¹, wordOf z.1.2) :=
        (measurable_snd.inv.neg).prodMk
          (N4_6.measurable_wordOf.comp (measurable_snd.comp measurable_fst))
      exact (N42_1WordReads.measurable_heights (dual K)).comp h1
    change Measurable fun z : (ℝ × WordData nL nR) × ℝ =>
      -((wordOf z.1.2).heights (dual K) (-z.2⁻¹) + -z.1.1*chi (dual K)) +
        (if z.2 < 0 then -(π*chi (dual K)) else π*chi (dual K))
    refine (hw.add ?_).neg.add (Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      measurable_const measurable_const)
    exact ((measurable_fst.comp measurable_fst).neg).mul_const _
  exact N27_3.measurable_steps_word (n := nL+nR+1) (p := pt) hp
    (b := fun a => angleSteps K a.1 (wordOf a.2)) hJ (fun a => angleSteps_valid K a.1 _) hv
    (x := fun _ => (0 : ℝ)) measurable_const K 0

end IGBlueprint.Lib.N42_2
