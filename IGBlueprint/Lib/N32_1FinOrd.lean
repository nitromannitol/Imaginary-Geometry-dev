import IGBlueprint.Lib.N32_1FinIdx
import IGBlueprint.Lib.N32_1FinSwap

/-!
# Node 32.1: the order of the merging rays

* `idx_chart`: a ray which follows the lower (upper) wall arrives above (below) in a chart at the merger.
* `antiStep`: the step `AntiStep`, by the comparison of the two charts at the merger.
* `idx_same`: two rays which merge before they reach the third one follow the same wall.
* `transStep`: the step `TransStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v w : ℂ} {c d : ℤ} {i j : Fin 2} {s t r : ℝ}

/-- The side of arrival for the two walls. -/
def sg (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem sg_or (i : Fin 2) : sg i = 1 ∨ sg i = -1 := by
  unfold sg; split_ifs <;> simp

theorem idx_chart (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (h : Idx e c u v i)
    (hm : Mat (pth e u) (pth e v) s t) {F : Flattening} (hF : F.straight (pass (pth e v)) t) :
    ∀ᶠ r in 𝓝 s, 0 ≤ sg i * (F.F (pth e u r)).im := by
  obtain ⟨a, b, hb, hp, hst, -, -, -, h1⟩ := idx_path W hu hv h
  obtain ⟨E, hE⟩ := h1 s t hm
  have nL := W.nL v hv
  have h2 : b s = line (e v) (c + (i.val : ℤ)) t := by
    have := hE ⟨s, self_mem_Ici⟩
    rwa [iso_base] at this
  have hF' : F.straight (pass (prj v (line (e v) (c + (i.val : ℤ))))) t := by rw [prj_line nL]; exact hF
  have h3 := line_sides (properLine nL _) hF'
  rw [← h2] at h3
  filter_upwards [hb.continuousAt.eventually h3] with r hr
  have h4 : Complex.exp (b r) + v = pth e u r := congrFun hp r
  rw [h4] at hr
  have h5 := hst r
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have h6 : ¬ (F.F (pth e u r)).im < 0 := fun h7 => not_down_up nL (hr.2.1 h7) (by simpa using h5.1)
    simpa [sg] using h6
  · have h6 : ¬ 0 < (F.F (pth e u r)).im := fun h7 => not_up_down nL (hr.1.1 h7) (by simpa using h5.2)
    simpa [sg] using h6

/-- The least merging times. -/
theorem least (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∃ s t, Mat (pth e u) (pth e v) s t ∧ ∀ s' t', Mat (pth e u) (pth e v) s' t' → s ≤ s' ∧ t ≤ t' :=
  exists_least (W.ridge hu) (W.ridge hv) huv (W.neL u hu v hv huv) (W.neL v hv u hu huv.symm) (W.mL u hu v hv)

/-- Two rays do not follow the same wall of each other. -/
theorem idx_excl (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (h : Idx e 0 u v i)
    (h' : Idx e 0 v u i) : False := by
  obtain ⟨s, t, hm, hl⟩ := least W hu hv huv
  have hx := W.ridge hu
  have hy := W.ridge hv
  obtain ⟨F, hF⟩ := exists_flat (hy.arc t)
  obtain ⟨G, hG⟩ := exists_flat (hx.arc s)
  have h1 := idx_chart W hu hv h hm hF
  have h2 := idx_chart W hv hu h' hm.symm hG
  have e1 := prj_line (W.nL v hv) 0 v
  have h3 := side_swap (z := v) (properLine (W.nL v hv) 0) hx.cont (by rw [e1]; exact hm) (by rw [e1]; exact hF) hG
    (sg_or i) h1
  rw [hm.pos] at h3
  have h4 := (straight_mv hF).mono fun r hr => hr.2
  obtain ⟨s', hs', t', -, hm'⟩ := run_back hx hy (W.cL u hu v hv) hm.pos hG (nhdsWithin_le_nhds (by
    filter_upwards [h2, h4, hy.cont.continuousAt.eventually h3] with r h5 h6 h7
    have h8 := h7 (by rw [h6, mul_zero])
    have h9 := le_antisymm h8 h5
    rcases sg_or i with h10 | h10 <;> rw [h10] at h9 <;> linarith))
  exact absurd (hl s' t' hm').1 (not_le.2 hs')

/-- **Step `AntiStep`.** -/
theorem antiStep : AntiStep := by
  intro k e e' S W u hu v hv huv
  have h1 := idx_one W hu hv huv 0
  have h2 := idx_one W hv hu huv.symm 0
  constructor
  · intro h h'
    exact idx_excl W hu hv huv h.2 h'.2
  · intro h
    refine ⟨huv, by_contra fun h3 => idx_excl W hu hv huv (h1.2 h3) (h2.2 fun h4 => h ⟨huv.symm, h4⟩)⟩

/-- Before the merger no arc of a ray runs in a lift of the other one. -/
theorem no_run_before (W : World k e e' S) (hu : u ∈ S) (hw : w ∈ S) {b : ℝ → ℂ} (hb : Continuous b)
    (hp : prj w b = pth e u) {p q : ℝ} (hpq : p < q) (hq : ∀ s t, Mat (pth e u) (pth e w) s t → q < s) (m : ℤ) :
    ¬ b '' Icc p q ⊆ range (line (e w) m) := by
  intro h
  have nw := W.nL w hw
  obtain ⟨r, hr, s, hs, h1⟩ := exists_run (z := w) (properLine nw m) hb
    (fun r => by rw [hp]; exact (W.ridge hu).arc r) hpq h
  have h2 := prj_eq (z := w) hs
  rw [prj_line nw, hp] at h1 h2
  have h3 := h1.resolve_right (W.cL w hw u hu s r h2).norev
  have h4 := (mat_of_rule (W.ridge hw) (W.ridge hu) (W.cL w hw u hu) h3).symm
  exact absurd (hq _ _ h4) (not_lt.2 hr.2)

/-- A path which does not run in two closed sets leaves both. -/
theorem exists_off {b : ℝ → ℂ} (hb : Continuous b) {A B : Set ℂ} (hA : IsClosed A) {p q : ℝ} (hpq : p < q)
    (h1 : ∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ¬ b '' Icc p' q' ⊆ A)
    (h2 : ∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ¬ b '' Icc p' q' ⊆ B) : ∃ r ∈ Icc p q, b r ∉ A ∧ b r ∉ B := by
  obtain ⟨_, ⟨r₁, hr₁, rfl⟩, h3⟩ := not_subset.1 (h1 p ((p + q) / 2) le_rfl (by linarith) (by linarith))
  obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 (hA.isOpen_compl.preimage hb) r₁ h3
  have h5 : r₁ < min q (r₁ + ε / 2) := lt_min (by linarith [hr₁.2]) (by linarith)
  obtain ⟨_, ⟨r₂, hr₂, rfl⟩, h6⟩ := not_subset.1 (h2 r₁ (min q (r₁ + ε / 2)) hr₁.1 h5 (min_le_left _ _))
  refine ⟨r₂, ⟨hr₁.1.trans hr₂.1, hr₂.2.trans (min_le_left _ _)⟩, h4 ?_, h6⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr₂.1])]
  linarith [hr₂.2.trans (min_le_right _ _)]

theorem closed_line {E : PlaneRay} (hE : Nice E) (m : ℤ) : IsClosed (range (line E m)) := by
  obtain ⟨hU, hD, -, hcov, -⟩ := (properLine hE m).sides
  rw [← isOpen_compl_iff, ← hcov]; exact hU.union hD

/-- **Two rays which merge before the first reaches the third follow the same wall.** -/
theorem idx_same (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hm : Mat (pth e u) (pth e v) s t) (hs : ∀ s' t', Mat (pth e u) (pth e w) s' t' → s < s') {s₀ t₀ : ℝ}
    (h0 : Mat (pth e u) (pth e w) s₀ t₀) (hl : ∀ s' t', Mat (pth e u) (pth e w) s' t' → s₀ ≤ s')
    (hi : Idx e 0 u w i) (hj : Idx e 0 v w j) : i = j := by
  obtain ⟨l, hg, hT⟩ := hi
  obtain ⟨l', hg', hT'⟩ := hj
  have hx := W.ridge hu
  have hy := W.ridge hv
  have nw := W.nL w hw
  obtain ⟨n, hn⟩ := tailShift w _ u _ v l l' s t hx hy hg.lift hg'.lift hm
  have cs := ck_mem hx s
  have ct := ck_mem hy t
  have h1 := tailIndex _ _ (W.hub hw) l l' _ _ n _ _ ⟨cs.1.le, cs.2⟩ ⟨ct.1.le, ct.2⟩ hT hT' hn
  obtain ⟨hb, hp⟩ := lift_path hx hg.lift
  have hss := hs _ _ h0
  have hno := fun m p' q' (_ : s ≤ p') (h2 : p' < q') (h3 : q' ≤ (s + s₀) / 2) =>
    no_run_before W hu hw hb hp h2 (fun a b hab => by linarith [hl a b hab]) m
  obtain ⟨r, hr, h2, h3⟩ := exists_off hb (closed_line nw 0) (by linarith : s < (s + s₀) / 2) (hno 0) (hno (0 + 1))
  have hrI : ck hx r ∈ Ico (ck hx s) 1 := ⟨(ck_strictMono hx).monotone hr.1, (ck_mem hx r).2⟩
  have h4 := gap_of_strip nw (hg.strip _ ⟨(ck_mem hx r).1.le, (ck_mem hx r).2⟩) h2 h3
  obtain ⟨E, hE⟩ := hn
  have h5 := hE ⟨_, hrI⟩
  have h6 := hg'.strip _ ⟨ct.1.le.trans (E ⟨_, hrI⟩).2.1, (E ⟨_, hrI⟩).2.2⟩
  have h7 : l' (E ⟨_, hrI⟩) = l (ck hx r) + turn (-n) := by
    rw [h5]; unfold turn; push_cast; ring
  rw [h7] at h6
  have h8 := gapOnce _ _ (W.hub hw) 0 _ _ h4 h6
  exact Fin.ext (by omega)

/-- **Step `TransStep`.** -/
theorem transStep : TransStep := by
  intro k e e' S W u hu v hv w hw h1 h2
  have anti := fun a ha b hb hab => antiStep k e e' S W a ha b hb hab
  have huw : u ≠ w := by
    rintro rfl
    exact (anti u hu v hv h1.1).1 h1 h2
  refine by_contra fun hn => ?_
  have h3 : Lt e w u := by_contra fun h => hn ((anti u hu w hw huw).2 h)
  have h4 : ¬ Lt e v u := (anti u hu v hv h1.1).1 h1
  have h5 : ¬ Lt e w v := (anti v hv w hw h2.1).1 h2
  have i4 : Idx e 0 v u 1 := (idx_one W hv hu h1.1.symm 0).2 fun h => h4 ⟨h1.1.symm, h⟩
  have i5 : Idx e 0 w v 1 := (idx_one W hw hv h2.1.symm 0).2 fun h => h5 ⟨h2.1.symm, h⟩
  have i6 : Idx e 0 u w 1 := (idx_one W hu hw huw 0).2 fun h => hn ⟨huw, h⟩
  obtain ⟨t₁, s₁, m1, l1⟩ := least W hv hu h1.1.symm
  obtain ⟨t₂, r₂, m2, l2⟩ := least W hv hw h2.1
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd (idx_same W hv hu hw m1 (fun a b hab => h.trans_le (l2 a b hab).1) m2 (fun a b hab => (l2 a b hab).1)
      h2.2 i6) (by decide)
  · subst h
    have hx := W.ridge hu
    have hy := W.ridge hw
    obtain ⟨F, hF⟩ := exists_flat ((W.ridge hv).arc t₁)
    obtain ⟨G, hG⟩ := exists_flat (hx.arc s₁)
    have hm : Mat (pth e u) (pth e w) s₁ r₂ := m1.symm.trans m2
    have c1 := idx_chart W hu hv h1.2 m1.symm hF
    have c2 := idx_chart W hw hv i5 m2.symm hF
    have c3 := idx_chart W hw hu h3.2 hm.symm hG
    have e1 := prj_line (W.nL v hv) 0 v
    have c4 := side_swap (z := v) (properLine (W.nL v hv) 0) hx.cont (by rw [e1]; exact m1.symm)
      (by rw [e1]; exact hF) hG (sg_or 0) c1
    rw [hm.pos] at c4
    obtain ⟨s', hs', r', -, hm'⟩ := run_back hx hy (W.cL u hu w hw) hm.pos hG (nhdsWithin_le_nhds (by
      filter_upwards [c2, c3, hy.cont.continuousAt.eventually c4] with r c5 c6 c7
      simp only [sg, one_ne_zero, ite_true, ite_false, one_mul] at c5 c6 c7
      exact le_antisymm (c7 (by linarith)) c6))
    exact absurd (idx_same W hu hw hv hm' (fun a b hab => hs'.trans_le (l1 b a hab.symm).2) m1.symm
      (fun a b hab => (l1 b a hab.symm).2) h1.2 i5) (by decide)
  · exact absurd (idx_same W hv hw hu m2 (fun a b hab => h.trans_le (l1 a b hab).1) m1 (fun a b hab => (l1 a b hab).1)
      i4 h3.2) (by decide)

end IGBlueprint.Lib.N32_1Fin
