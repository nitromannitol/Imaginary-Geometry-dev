import IGBlueprint.Lib.N78_LastBanks
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Pockets

/-!
# Node 78.2: the boundary arcs beside the middle line

`trace_tail` reads the trace of the part of a simple curve after one of its points.
`leg_down` and `leg_up` place a boundary arc, a segment of the left edge followed by a tail, on
one side of the middle line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N77_4 (Cross extPath extPath_left extPath_mid extPath_right mem_range_extPath)

theorem trace_tail {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (inj : InjOn F unitInterval)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((Curve.ofFun F).between (F τ) (Curve.ofFun F).finish).trace = F '' Icc τ 1 := by
  obtain ⟨φ, mono, surj, run⟩ := N5_2Fin.exists_clock hF
  have run' : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), (Curve.ofFun F).run (φ ⟨s, hs⟩) = F s :=
    fun s hs => run ⟨s, hs⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have φc : Continuous φ := mono.continuous_of_surjective surj
  have φ1 : φ ⟨1, one⟩ = ⟨1, one⟩ := by
    obtain ⟨u, hu⟩ := surj ⟨1, one⟩
    refine le_antisymm (φ ⟨1, one⟩).2.2 ?_
    have := mono (show u ≤ (⟨1, one⟩ : unitInterval) from u.2.2)
    rw [hu] at this
    exact this
  have times : ∀ a (ha : a ∈ Icc (0 : ℝ) 1), (Curve.ofFun F).firstTime {F a} = φ ⟨a, ha⟩ := by
    intro a ha
    have set_eq : {t ∈ unitInterval | (Curve.ofFun F).run t ∈ ({F a} : Set Sph)} =
        {(φ ⟨a, ha⟩ : ℝ)} := by
      ext t
      constructor
      · rintro ⟨ht, e⟩
        obtain ⟨u, hu⟩ := surj ⟨t, ht⟩
        have : F u = F a := by
          rw [← run u, hu]
          exact e
        have ua : u = ⟨a, ha⟩ := Subtype.ext (inj u.2 ha this)
        rw [mem_singleton_iff, ← ua, hu]
      · rintro rfl
        exact ⟨(φ ⟨a, ha⟩).2, run' a ha⟩
    unfold Curve.firstTime
    rw [set_eq]
    exact (csInf_pair _ _).trans (inf_eq_right.2 (φ ⟨a, ha⟩).2.2)
  have fin : (Curve.ofFun F).finish = F 1 := by
    show (Curve.ofFun F).run 1 = F 1
    have := run' 1 one
    rwa [φ1] at this
  unfold Curve.between
  rw [fin, times τ hτ, times 1 one, φ1,
    N15_1.trace_part _ (φ ⟨τ, hτ⟩).2.1 (φ ⟨τ, hτ⟩).2.2 le_rfl]
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨(φ ⟨τ, hτ⟩).2.1.trans ht.1, ht.2⟩
    obtain ⟨u, hu⟩ := surj ⟨t, tI⟩
    by_cases h : τ ≤ (u : ℝ)
    · exact ⟨u, ⟨h, u.2.2⟩, by rw [← run u, hu]⟩
    · have le : φ u ≤ φ ⟨τ, hτ⟩ := mono (show (u : ℝ) ≤ τ from (not_le.1 h).le)
      rw [hu] at le
      have : t = φ ⟨τ, hτ⟩ := le_antisymm le ht.1
      exact ⟨τ, ⟨le_rfl, hτ.2⟩, by rw [this, run' τ hτ]⟩
  · rintro _ ⟨s, hs, rfl⟩
    have sI : s ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hs.1, hs.2⟩
    exact ⟨φ ⟨s, sI⟩, ⟨mono (show τ ≤ s from hs.1), (φ ⟨s, sI⟩).2.2⟩, run' s sI⟩

section Sides

variable {m H y : ℝ} {x w g : ℝ → ℂ}

theorem middle_ray (hm : 0 < m) (hx : Cross m H x) {z : ℂ} (zr : z.re ≤ 0) (zi : z.im = H) :
    z ∈ range (extPath x) := by
  refine mem_range_extPath.2 (Or.inl ⟨z.re, zr, ?_⟩)
  apply Complex.ext <;> simp [hx.zero, zi]

theorem middle_left (hx : Cross m H x) {z : ℂ} (hz : z ∈ range (extPath x)) (zr : z.re < 0) :
    z.im = H := by
  rcases mem_range_extPath.1 hz with ⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · simp [hx.zero]
  · exact absurd zr (not_lt.2 (hx.re t ht).1)
  · rw [add_re, hx.one, ofReal_re] at zr
    have := (hx.re 1 (right_mem_Icc.2 zero_le_one)).1
    rw [hx.one] at this
    linarith

/-- The boundary segment below the start of the middle line is below it. -/
theorem seg_down (hm : 0 < m) (hx : Cross m H x) {z : ℂ} (zr : z.re = 0) (zi : z.im ≤ H) :
    z ∈ closure (downSet (extPath x)) := by
  have L := hx.properLine hm
  rcases zi.lt_or_eq with h | h
  · have c : z ∈ closure ((fun t : ℝ => z - (t : ℂ)) '' Ioi 0) := by
      have cont : Continuous fun t : ℝ => z - (t : ℂ) := by fun_prop
      have mem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
      have := image_closure_subset_closure_image cont
        (mem_image_of_mem (fun t : ℝ => z - (t : ℂ)) mem)
      simpa using this
    refine closure_mono ?_ c
    rintro _ ⟨t, ht, rfl⟩
    refine L.mem_downSet_of_ray fun s hs r => ?_
    have re : (z - (t : ℂ) - (s : ℂ) * I).re < 0 := by
      simp [zr]
      exact ht
    have := middle_left hx r re
    simp at this
    linarith
  · exact (L.subset_closure_sides (middle_ray hm hx zr.le h)).2

theorem seg_up (hm : 0 < m) (hx : Cross m H x) {z : ℂ} (zr : z.re = 0) (zi : H ≤ z.im) :
    z ∈ closure (upSet (extPath x)) := by
  have L := hx.properLine hm
  rcases zi.lt_or_eq with h | h
  · have c : z ∈ closure ((fun t : ℝ => z - (t : ℂ)) '' Ioi 0) := by
      have cont : Continuous fun t : ℝ => z - (t : ℂ) := by fun_prop
      have mem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
      have := image_closure_subset_closure_image cont
        (mem_image_of_mem (fun t : ℝ => z - (t : ℂ)) mem)
      simpa using this
    refine closure_mono ?_ c
    rintro _ ⟨t, ht, rfl⟩
    refine L.mem_upSet_of_ray fun s hs r => ?_
    have re : (z - (t : ℂ) + (s : ℂ) * I).re < 0 := by
      simp [zr]
      exact ht
    have := middle_left hx r re
    simp at this
    linarith
  · exact (L.subset_closure_sides (middle_ray hm hx zr.le h.symm)).1

theorem leg_cases (w0 : w 0 = (y : ℂ) * I) (wg : w '' Icc 0 1 ⊆ range (extPath g))
    (w1 : ∀ s : ℝ, 0 ≤ s → w 1 + (s : ℂ) ∈ range (extPath g)) {z : ℂ}
    (hz : z ∈ range (extPath (legPath H y w))) :
    (z.re ≤ 0 ∧ z.im = H) ∨ (z.re = 0 ∧ z.im ∈ uIcc H y) ∨ z ∈ range (extPath g) := by
  have e0 : legPath H y w 0 = (H : ℂ) * I := by
    rw [legPath, if_pos (by norm_num)]
    norm_num
  have e1 : legPath H y w 1 = w 1 := by
    rw [legPath, if_neg (by norm_num)]
    norm_num
  rcases mem_range_extPath.1 hz with ⟨s, hs, rfl⟩ | h | ⟨s, hs, rfl⟩
  · exact Or.inl (by simp [e0, hs])
  · rw [leg_image H y w w0] at h
    rcases h with ⟨t, ht, rfl⟩ | h
    · exact Or.inr (Or.inl (by simp [ht]))
    · exact Or.inr (Or.inr (wg h))
  · exact Or.inr (Or.inr (by rw [e1]; exact w1 s hs))

theorem leg_down (hm : 0 < m) (hx : Cross m H x) (le : y ≤ H) (w0 : w 0 = (y : ℂ) * I)
    (wg : w '' Icc 0 1 ⊆ range (extPath g))
    (w1 : ∀ s : ℝ, 0 ≤ s → w 1 + (s : ℂ) ∈ range (extPath g))
    (hg : range (extPath g) ⊆ closure (downSet (extPath x))) :
    range (extPath (legPath H y w)) ⊆ closure (downSet (extPath x)) := by
  intro z hz
  rcases leg_cases w0 wg w1 hz with ⟨zr, zi⟩ | ⟨zr, zi⟩ | h
  · exact ((hx.properLine hm).subset_closure_sides (middle_ray hm hx zr zi)).2
  · rw [uIcc_of_ge le] at zi
    exact seg_down hm hx zr zi.2
  · exact hg h

theorem leg_up (hm : 0 < m) (hx : Cross m H x) (le : H ≤ y) (w0 : w 0 = (y : ℂ) * I)
    (wg : w '' Icc 0 1 ⊆ range (extPath g))
    (w1 : ∀ s : ℝ, 0 ≤ s → w 1 + (s : ℂ) ∈ range (extPath g))
    (hg : range (extPath g) ⊆ closure (upSet (extPath x))) :
    range (extPath (legPath H y w)) ⊆ closure (upSet (extPath x)) := by
  intro z hz
  rcases leg_cases w0 wg w1 hz with ⟨zr, zi⟩ | ⟨zr, zi⟩ | h
  · exact ((hx.properLine hm).subset_closure_sides (middle_ray hm hx zr zi)).1
  · rw [uIcc_of_le le] at zi
    exact seg_up hm hx zr zi.1
  · exact hg h

end Sides

end IGBlueprint.Lib.N78_LastChamber
