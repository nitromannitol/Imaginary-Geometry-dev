import IGBlueprint.Lib.N49_2FinCov
import IGBlueprint.Lib.N51_1FinLst

/-!
# Node 57.2, `InRootStep`: the word at a full fusion

At the time of a full fusion all marks of the circular word lie at one angle, just below or just above the driver (`Col`). `turns_col`: turn
the path such that the driver starts at `0` and keep one mark; this takes the law of this word to the law of the word `os s 0 0 K` with one mark.
`ker_col`: so the kernel at `os s 0 0 K` is the image of the kernel at the word of the fusion. The text follows `N49_2FinCvw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N49_1Fin (ow sum_ow ordered_ow harm_ow)
open IGBlueprint.Lib.N49_2Fin (km km' km'_eq km_V cont_km measurable_km' kmQ measurable_kmQ past_km poisson_km os vs oK rK)
open IGBlueprint.Lib.N36_2Fin.Rad (live_one Turns kernel_image rot cis_add chi_eq)

variable {K c q μ β : ℝ} {s : Side} {r : Radial} {d : CircleWord}

/-- All marks of the word are at one angle beside the driver. -/
structure Col (K : ℝ) (s : Side) (d : CircleWord) : Prop where
  off : ∀ i, d.offset i = 0
  tot : d.total = K - 6
  gap : ∀ i, d.gap i = s.select (2 * π) 0

theorem Col.v (h : Col K s d) (i : d.Idx) : d.v i = d.w + s.select (2 * π) 0 := by
  have h1 := h.gap i
  unfold CircleWord.gap at h1
  rw [h.off, add_zero] at h1
  linarith

theorem Col.ord (h : Col K s d) : d.ordered := by
  refine ⟨fun i j _ => by rw [h.gap, h.gap], fun i => ?_⟩
  rw [h.gap]
  cases s
  · exact ⟨by show (0:ℝ) ≤ 2 * π; positivity, le_rfl⟩
  · exact ⟨le_rfl, by show (0:ℝ) ≤ 2 * π; positivity⟩

theorem live_same (hd : ∀ i j, d.gap i = d.gap j) (ht : -2 < d.total) : ¬d.killed := by
  have key : ∀ x, -2 < d.atGap x := fun x => by
    by_cases h : ∃ i, d.gap i = x
    · obtain ⟨i, hi⟩ := h
      have : d.atGap x = d.total := Finset.sum_congr rfl fun j _ => ite_eq_left ((hd j i).trans hi)
      rw [this]; exact ht
    · push Not at h
      have : d.atGap x = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right (h j)
      rw [this]; norm_num
  rintro (h | h)
  · exact absurd h (not_le.2 (key _))
  · exact absurd h (not_le.2 (key _))

theorem Col.live (hK : narrow K) (h : Col K s d) : ¬d.killed :=
  live_same (fun i j => by rw [h.gap, h.gap]) (by rw [h.tot]; linarith [hK.1])

/-- The word with one mark, from the word of the fusion. -/
abbrev od (s : Side) (d : CircleWord) (c K : ℝ) : CircleWord := ow d.w (d.w + s.select (2 * π) 0) c K

theorem od_norm (s : Side) (d : CircleWord) (K : ℝ) : od s d (-d.w) K = os s 0 0 K := by
  unfold od os ow vs; congr 1 <;> ring

theorem od_gap (s : Side) (w : ℝ) : w + s.select (2 * π) 0 - w ∈ Icc 0 (2 * π) := by
  rw [add_sub_cancel_left]
  cases s
  · exact ⟨by show (0:ℝ) ≤ 2 * π; positivity, le_rfl⟩
  · exact ⟨le_rfl, by show (0:ℝ) ≤ 2 * π; positivity⟩

variable (k : d.Idx)

theorem gap_kmd (h : Col K s d) (j : (od s d c K).Idx) : (km k c r).gap (od s d c K) j = r.gap d k := by
  have : j = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst this
  funext t
  show r.V k t + (c - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (r.W t + c) = r.V k t + d.offset k - r.W t
  rw [h.off]; push_cast; ring

theorem force_kmd (h : Col K s d) {t : ℝ≥0} (hr : ∀ i, cotInt (r.gap d i) t = cotInt (r.gap d k) t) :
    ∑ j, (od s d c K).ρ j * cotInt ((km k c r).gap (od s d c K) j) t = ∑ j, d.ρ j * cotInt (r.gap d j) t := by
  rw [sum_ow, gap_kmd k h]
  simp only [hr]
  rw [← Finset.sum_mul]
  exact congrArg (· * _) h.tot.symm

theorem solves_kmd (hK : narrow K) (h : Col K s d) {B : Angle} (hs : r.solves q μ d B) : (km k c r).solves q μ (od s d c K) B := by
  have hsame := fun (i j : d.Idx) (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ r.life) => N21_1Pair.radial_same_gap_persist hs (i := i) (j := j)
    (by rw [h.gap, h.gap]) t ht
  have hcot := fun (i j : d.Idx) (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ r.life) => N21_1Pair.radial_cotInt_eq_of_same_gap hs (i := i) (j := j)
    (by rw [h.gap, h.gap]) ht
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hs
  have hc := cont_km (i := k) (c := c) (r := r) ⟨h1, h2⟩
  have hK4 := hK.1
  refine ⟨⟨hc.1, hc.2, fun j hj => km_V (by have : 1 ≤ j := hj; omega), fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨congrArg (· + c) h6, fun j => ?_⟩
    show (if j = 0 then _ else _) = if j = 0 then _ else _
    rw [h7 k]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    have hsib : N35_2Fin.Sib d (r.atCut d t) := N35_2Fin.sib_atCut (N35_2Fin.sib_refl d) r t
    have h9 : r.V k t - r.W t ∈ Icc 0 (2 * π) := by
      have h9 := h6.2 (hsib.lab k)
      rw [N35_2Fin.cut_gap hsib] at h9
      have e : r.gap d k t = r.V k t + d.offset k - r.W t := rfl
      rwa [e, h.off, add_zero] at h9
    refine ⟨?_, ?_, fun j => ⟨?_, ?_⟩, ?_⟩
    · exact ordered_ow (c := c) h9
    · refine iff_of_false (live_one hK4 _ _) fun he => live_same (fun i j => ?_) ?_ (h7.2 he)
      · obtain ⟨i, rfl⟩ := hsib.lab.surjective i
        obtain ⟨j, rfl⟩ := hsib.lab.surjective j
        rw [N35_2Fin.cut_gap hsib, N35_2Fin.cut_gap hsib]; exact hsame i j t ht
      · rw [hsib.total_eq, h.tot]; linarith
    · rw [gap_kmd k h]; exact (h8 _).1
    · rw [gap_kmd k h]
      have hj : j = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst hj
      have h11 := (h8 k).2
      rw [h.v] at h11
      show r.V k t + (c - 2 * π) = d.w + s.select (2 * π) 0 + (c - 2 * π) + _
      rw [h11]; ring
    · rw [force_kmd k h fun i => hcot i k t ht]
      show r.W t + c = d.w + c + _ + _ - _
      rw [h10]; ring

theorem radial_kmd (hq : 0 < q) (hK : narrow K) (h : Col K s d) : radial q μ (od s d c K) = (radial q μ d).map (km' k c) := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq h.ord (h.live hK)
  refine N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq (ordered_ow (od_gap s d.w))) ⟨⟨_, _, P⟩, F, km' k c ∘ X, _, ⟨hP,
    (measurable_km' _ c).comp hX, hB, fun t => ?_, ?_⟩, ((measurable_km' _ c).comp hX).aemeasurable, ?_⟩
  · have : (fun ω => (km' k c (X ω)).past t) = kmQ k c ∘ fun ω => (X ω).past t := by
      funext ω; rw [km'_eq (hXc ω), past_km]; rfl
    show Measurable[F t] (fun ω => (km' k c (X ω)).past t)
    rw [this]; exact (measurable_kmQ _ c).comp (hA t)
  · filter_upwards [hs] with ω hω
    show (km' k c (X ω)).solves _ _ _ _
    rw [km'_eq (hXc ω)]; exact solves_kmd k hK h hω
  · rw [← hL, Measure.map_map (measurable_km' _ c) hX]

/-- Along almost every path the marks stay at one angle, and the path lives for all times. -/
theorem same_ae (hq : 0 < q) (hK : narrow K) (h : Col K s d) : ∀ᵐ r ∂radial q μ d, r ∈ Cset ∧ r.life = ⊤ ∧
    ∀ (i j : d.Idx) (t : ℝ≥0), r.gap d i t = r.gap d j t := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq h.ord (h.live hK)
  have hT : MeasurableSet {r : Radial | r ∈ Cset ∧ r.life = ⊤ ∧ ∀ (i j : d.Idx) (n : ℕ),
      r.V i (N36_2Fin.Rad.ds n) = r.V j (N36_2Fin.Rad.ds n)} := by
    refine measurableSet_Cset.inter ((OneUnique.measurable_life (measurableSet_singleton _)).inter ?_)
    have e : {r : Radial | ∀ (i j : d.Idx) (n : ℕ), r.V i (N36_2Fin.Rad.ds n) = r.V j (N36_2Fin.Rad.ds n)} =
        ⋂ (i : d.Idx) (j : d.Idx) (n : ℕ), {r | r.V i (N36_2Fin.Rad.ds n) = r.V j (N36_2Fin.Rad.ds n)} := by
      ext r; simp only [mem_iInter]; rfl
    show MeasurableSet {r : Radial | ∀ (i j : d.Idx) (n : ℕ), r.V i (N36_2Fin.Rad.ds n) = r.V j (N36_2Fin.Rad.ds n)}
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (N35_2Fin.measurable_V _ _) (N35_2Fin.measurable_V _ _)
  have key : ∀ᵐ r ∂radial q μ d, r ∈ {r : Radial | r ∈ Cset ∧ r.life = ⊤ ∧ ∀ (i j : d.Idx) (n : ℕ),
      r.V i (N36_2Fin.Rad.ds n) = r.V j (N36_2Fin.Rad.ds n)} := by
    rw [← hL]
    refine (ae_map_iff hX.aemeasurable hT).2 ?_
    filter_upwards [hs] with ω hω
    have hsame := fun (i j : d.Idx) (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ (X ω).life) => N21_1Pair.radial_same_gap_persist hω (i := i) (j := j)
      (by rw [h.gap, h.gap]) t ht
    have hl : (X ω).life = ⊤ := by
      by_contra hne
      have ht : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
      have h1 := (hω.2 _ ht.le).2.1.2 ht
      have hsib : N35_2Fin.Sib d ((X ω).atCut d (X ω).life.toNNReal) := N35_2Fin.sib_atCut (N35_2Fin.sib_refl d) _ _
      refine live_same (fun i j => ?_) ?_ h1
      · obtain ⟨i, rfl⟩ := hsib.lab.surjective i
        obtain ⟨j, rfl⟩ := hsib.lab.surjective j
        rw [N35_2Fin.cut_gap hsib, N35_2Fin.cut_gap hsib]; exact hsame i j _ ht.le
      · rw [hsib.total_eq, h.tot]; linarith [hK.1]
    refine ⟨hXc ω, hl, fun i j n => ?_⟩
    have h2 := hsame i j (N36_2Fin.Rad.ds n) (by rw [hl]; exact le_top)
    unfold Radial.gap at h2
    rw [h.off, h.off] at h2; linarith
  filter_upwards [key] with r hr
  refine ⟨hr.1, hr.2.1, fun i j t => ?_⟩
  have h1 := congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (hr.1.2 i) (hr.1.2 j)
    (by rintro _ ⟨n, rfl⟩; exact hr.2.2 i j n)) t
  show r.V i t + d.offset i - r.W t = r.V j t + d.offset j - r.W t
  rw [h1, h.off, h.off]

end IGBlueprint.Lib.N57_2Fin
