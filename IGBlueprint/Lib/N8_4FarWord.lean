import IGBlueprint.Lib.N8_2NewRoot
import IGBlueprint.Lib.N8_2Lift
import IGBlueprint.Lib.N8_2Totals
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N6_4Hloc

/-!
# Node 8.4: a far mark on the right of a word

The right-hand version of the far-mark lemmas of node 8.2: re-rooting keeps a mark which lies far
to the right, shifted by the new root, and such a mark does not change whether the word is ready.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE N8_2Up N8_2NewRoot N8_2Lift

/-- `w` with one more mark `(x,c)` at the end of its right list. -/
def farRight (w : Word) (x c : ℝ) : Word := ⟨w.left, w.right ++ [(x, c)]⟩

theorem swap_farRight (w : Word) (x c : ℝ) : (farRight w x c).swap = farLeft w.swap (-x) c := by
  apply word_ext
  · simp [farRight, farLeft, Word.swap]
  · rfl

theorem ready_farRight_iff {w : Word} {x c : ℝ} (hx : ∀ p ∈ w.right, p.1 ≤ x) (hx0 : 0 < x) :
    (farRight w x c).ready ↔ w.ready := by
  have h : (farLeft w.swap (-x) c).ready ↔ w.swap.ready := by
    refine ready_farLeft_iff (fun p hp => ?_) (neg_lt_zero.2 hx0)
    simp only [Word.swap, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact neg_le_neg (hx q hq)
  rw [← swap_farRight] at h
  constructor
  · intro hr
    have := N5_4.swap_ready _ (h.1 (N5_4.swap_ready _ hr))
    rwa [N6_4.swap_swap'] at this
  · intro hr
    have := N5_4.swap_ready _ (h.2 (N5_4.swap_ready _ hr))
    rwa [N6_4.swap_swap'] at this

theorem lim_eq_of_eqOn_lt {b b' : ℝ → ℝ} {xf y : ℝ} (h : ∀ q, q < xf → b' q = b q) (hy : y < xf) :
    PiecewiseConstantBoundaryData.leftLim b' y = PiecewiseConstantBoundaryData.leftLim b y ∧
      PiecewiseConstantBoundaryData.rightLim b' y = PiecewiseConstantBoundaryData.rightLim b y := by
  have hev : b' =ᶠ[𝓝 y] b := by
    filter_upwards [Iio_mem_nhds hy] with q hq using h q hq
  have hl : b' =ᶠ[𝓝[<] y] b := hev.filter_mono nhdsWithin_le_nhds
  have hr : b' =ᶠ[𝓝[>] y] b := hev.filter_mono nhdsWithin_le_nhds
  constructor
  · unfold PiecewiseConstantBoundaryData.leftLim limUnder
    rw [Filter.map_congr hl]
  · unfold PiecewiseConstantBoundaryData.rightLim limUnder
    rw [Filter.map_congr hr]

theorem jumpSet_insert_max {b b' : ℝ → ℝ} {J J' : Finset ℝ} {xf : ℝ}
    (hJ' : ∀ y, y ∈ J' ↔ y = xf ∨ y ∈ J) (hJ : ∀ y ∈ J, y < xf)
    (hsame : ∀ q, q < xf → b' q = b q)
    (hjump : PiecewiseConstantBoundaryData.leftLim b' xf ≠
      PiecewiseConstantBoundaryData.rightLim b' xf) :
    PiecewiseConstantBoundaryData.jumpSet b' J' =
      insert xf (PiecewiseConstantBoundaryData.jumpSet b J) := by
  ext y
  simp only [PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter, Finset.mem_insert, hJ' y]
  by_cases hy : y = xf
  · subst hy
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨Or.inl rfl, hjump⟩⟩
  · have hlim := fun hyJ : y ∈ J => lim_eq_of_eqOn_lt hsame (hJ y hyJ)
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 hy
      · obtain ⟨e1, e2⟩ := hlim h1
        exact Or.inr ⟨h1, by rwa [← e1, ← e2]⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact absurd h1 hy
      · obtain ⟨e1, e2⟩ := hlim h1
        exact ⟨Or.inr h1, by rwa [e1, e2]⟩

theorem sort_insert_max {S : Finset ℝ} {xf : ℝ} (h : ∀ y ∈ S, y < xf) :
    (insert xf S).sort = S.sort ++ [xf] := by
  have hnot : xf ∉ S := fun hx => lt_irrefl _ (h xf hx)
  have hp : (S.sort ++ [xf]).Pairwise (· < ·) := by
    refine List.pairwise_append.2 ⟨(Finset.sortedLT_sort S).pairwise, List.pairwise_singleton _ _,
      fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    exact hb ▸ h a ((Finset.mem_sort _).1 ha)
  have hperm : (insert xf S).sort.Perm (S.sort ++ [xf]) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (hp.imp fun hab => ne_of_lt hab)).2 fun a => ?_
    simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_singleton]
    tauto
  exact hperm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (lt_asymm hba))
    (Finset.sortedLT_sort _).pairwise hp

/-- **A new maximal jump adds the last right mark.** -/
theorem word_farRight {b b' : ℝ → ℝ} {J J' : Finset ℝ} {k x θ xf c : ℝ}
    (hJ : PiecewiseConstantBoundaryData.jumpSet b' J' =
      insert xf (PiecewiseConstantBoundaryData.jumpSet b J))
    (hmax : ∀ y ∈ PiecewiseConstantBoundaryData.jumpSet b J, y < xf) (hxf : x < xf)
    (hlim : ∀ y, y < xf →
      PiecewiseConstantBoundaryData.leftLim b' y = PiecewiseConstantBoundaryData.leftLim b y ∧
        PiecewiseConstantBoundaryData.rightLim b' y = PiecewiseConstantBoundaryData.rightLim b y)
    (hjump : (PiecewiseConstantBoundaryData.rightLim b' xf -
      PiecewiseConstantBoundaryData.leftLim b' xf) / sleLambda k = c) :
    Steps.word ⟨b', J'⟩ k x θ = farRight (Steps.word ⟨b, J⟩ k x θ) (xf - x) c := by
  have hfr : (PiecewiseConstantBoundaryData.jumpSet b' J').filter (x < ·) =
      insert xf ((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)) := by
    rw [hJ, Finset.filter_insert, if_pos hxf]
  have hfl : (PiecewiseConstantBoundaryData.jumpSet b' J').filter (· < x) =
      (PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x) := by
    rw [hJ, Finset.filter_insert, if_neg (not_lt.2 hxf.le)]
  have hsort : ((PiecewiseConstantBoundaryData.jumpSet b' J').filter (x < ·)).sort =
      ((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)).sort ++ [xf] := by
    rw [hfr]
    exact sort_insert_max fun y hy => hmax y (Finset.mem_filter.1 hy).1
  have hmapR : (((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)).sort.map fun y =>
      (y - x, (PiecewiseConstantBoundaryData.rightLim b' y -
        PiecewiseConstantBoundaryData.leftLim b' y) / sleLambda k)) =
      ((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)).sort.map fun y =>
        (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
          PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k) := by
    refine List.map_congr_left fun y hy => ?_
    have hy' := hmax y (Finset.mem_filter.1 ((Finset.mem_sort _).1 hy)).1
    simp only [(hlim y hy').1, (hlim y hy').2]
  have hmapL : (((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)).sort.map fun y =>
      (y - x, (PiecewiseConstantBoundaryData.rightLim b' y -
        PiecewiseConstantBoundaryData.leftLim b' y) / sleLambda k)) =
      ((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)).sort.map fun y =>
        (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
          PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k) := by
    refine List.map_congr_left fun y hy => ?_
    have hy' : y < x := (Finset.mem_filter.1 ((Finset.mem_sort _).1 hy)).2
    simp only [(hlim y (hy'.trans hxf)).1, (hlim y (hy'.trans hxf)).2]
  have hx := hlim x hxf
  apply word_ext
  · show (Steps.word ⟨b', J'⟩ k x θ).left = (Steps.word ⟨b, J⟩ k x θ).left
    rw [word_left b' J' k x θ, word_left b J k x θ, hfl, hx.1, hmapL]
  · show (Steps.word ⟨b', J'⟩ k x θ).right = (Steps.word ⟨b, J⟩ k x θ).right ++ [(xf - x, c)]
    rw [word_right b' J' k x θ, word_right b J k x θ]
    simp only [hsort, List.map_append, List.map_cons, List.map_nil, hjump, hx.2, hmapR,
      List.cons_append]

theorem sumRight (l : Marks) (q : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => (l.get i).1 ≤ q), (l.get i).2 =
      (l.map fun p => if p.1 ≤ q then p.2 else 0).sum := by
  rw [Finset.sum_filter]
  exact N8_2Wall.sum_get l fun p => if p.1 ≤ q then p.2 else 0

theorem heights_farRight_below (w : Word) {xf q : ℝ} (c k : ℝ) (hq : q < xf) :
    (farRight w xf c).heights k q = w.heights k q := by
  have e : (farRight w xf c).right = w.right ++ [(xf, c)] := rfl
  simp only [Word.heights, InteractingSLE.forceBoundaryData, Word.xL, Word.ρL, Word.xR, Word.ρR]
  erw [sumRight (farRight w xf c).right q, sumRight w.right q]
  rw [e]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, not_le.2 hq, ↓reduceIte, add_zero]
  try rfl

theorem heights_farRight_above (w : Word) {xf q : ℝ} (c k : ℝ) (hq : xf < q) (hxf : 0 < xf) :
    (farRight w xf c).heights k q = w.heights k q + Real.pi / Real.sqrt k * c := by
  have e : (farRight w xf c).right = w.right ++ [(xf, c)] := rfl
  have hq0 : ¬ q < 0 := not_lt.2 (hxf.trans hq).le
  simp only [Word.heights, InteractingSLE.forceBoundaryData, Word.xR, Word.ρR, hq0, ↓reduceIte]
  erw [sumRight (farRight w xf c).right q, sumRight w.right q]
  rw [e]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hq.le, ↓reduceIte, add_zero]
  ring

theorem heights_eq_of_above (w : Word) (k : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hrr : ∀ p ∈ w.right, p.1 < r) :
    w.heights k r = (Real.pi / Real.sqrt k) * (1 + (w.right.map Prod.snd).sum) := by
  have hmap : (w.right.map fun p => if p.1 ≤ r then p.2 else 0) = w.right.map Prod.snd :=
    List.map_congr_left fun p hp => if_pos (hrr p hp).le
  simp only [Word.heights, InteractingSLE.forceBoundaryData, Word.xR, Word.ρR, not_lt.2 hr0.le,
    ↓reduceIte]
  erw [sumRight w.right r]
  rw [hmap]

theorem heights_const_above (w : Word) (k : ℝ) {xf : ℝ} (hxf0 : 0 < xf)
    (hR : ∀ p ∈ w.right, p.1 < xf) : ∀ᶠ q in 𝓝 xf, w.heights k q = w.heights k xf := by
  have h1 : ∀ᶠ q in 𝓝 xf, 0 < q := Ioi_mem_nhds hxf0
  have h2 : ∀ᶠ q in 𝓝 xf, ∀ p ∈ w.right.toFinset, p.1 < q :=
    (Filter.eventually_all_finset _).2 fun p hp => Ioi_mem_nhds (hR p (List.mem_toFinset.1 hp))
  filter_upwards [h1, h2] with q hq0 hq
  rw [heights_eq_of_above w k hq0 (fun p hp => hq p (List.mem_toFinset.2 hp)),
    heights_eq_of_above w k hxf0 hR]

theorem mem_breaks_farRight (w : Word) (xf c y : ℝ) :
    y ∈ (farRight w xf c).breaks ↔ y = xf ∨ y ∈ w.breaks := by
  simp only [Word.breaks, farRight, Finset.mem_insert, List.mem_toFinset, List.map_append,
    List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
  tauto

theorem breaks_lt {w : Word} {xf : ℝ} (hxf0 : 0 < xf) (hL : ∀ p ∈ w.left, p.1 < xf)
    (hR : ∀ p ∈ w.right, p.1 < xf) : ∀ y ∈ w.breaks, y < xf := by
  intro y hy
  simp only [Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map,
    List.mem_append] at hy
  rcases hy with rfl | ⟨p, hp | hp, rfl⟩
  · exact hxf0
  · exact hL p hp
  · exact hR p hp

/-- **Re-rooting keeps a mark far to the right.** -/
theorem atNewRoot_farRight {k : ℝ} (hk : 0 < k) (w : Word) {xf c x : ℝ} (hc : c ≠ 0)
    (hxf0 : 0 < xf) (hxfx : x < xf) (hL : ∀ p ∈ w.left, p.1 < xf) (hR : ∀ p ∈ w.right, p.1 < xf) :
    (farRight w xf c).atNewRoot k x = farRight (w.atNewRoot k x) (xf - x) c := by
  have hlam : Real.pi / Real.sqrt k ≠ 0 := div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 hk).ne'
  have hsame : ∀ q, q < xf → (farRight w xf c).heights k q = w.heights k q :=
    fun q hq => heights_farRight_below w c k hq
  have hconst := heights_const_above w k hxf0 hR
  have hcl : ∀ᶠ q in 𝓝[<] xf, w.heights k q = w.heights k xf :=
    hconst.filter_mono nhdsWithin_le_nhds
  have hcr : ∀ᶠ q in 𝓝[>] xf, w.heights k q = w.heights k xf :=
    hconst.filter_mono nhdsWithin_le_nhds
  have hl : PiecewiseConstantBoundaryData.leftLim ((farRight w xf c).heights k) xf =
      w.heights k xf := by
    unfold PiecewiseConstantBoundaryData.leftLim
    apply lim_of_eventually_const
    filter_upwards [hcl, self_mem_nhdsWithin] with q hq hq'
    rw [hsame q hq', hq]
  have hr : PiecewiseConstantBoundaryData.rightLim ((farRight w xf c).heights k) xf =
      w.heights k xf + Real.pi / Real.sqrt k * c := by
    unfold PiecewiseConstantBoundaryData.rightLim
    apply lim_of_eventually_const
    filter_upwards [hcr, self_mem_nhdsWithin] with q hq hq'
    rw [heights_farRight_above w c k hq' hxf0, hq]
  have hjump : (PiecewiseConstantBoundaryData.rightLim ((farRight w xf c).heights k) xf -
      PiecewiseConstantBoundaryData.leftLim ((farRight w xf c).heights k) xf) / sleLambda k =
        c := by
    rw [hr, hl, add_sub_cancel_left]
    exact mul_div_cancel_left₀ c hlam
  have hne : PiecewiseConstantBoundaryData.leftLim ((farRight w xf c).heights k) xf ≠
      PiecewiseConstantBoundaryData.rightLim ((farRight w xf c).heights k) xf := by
    rw [hl, hr]
    intro h
    have h0 : Real.pi / Real.sqrt k * c = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hlam h1
    · exact hc h1
  have hlt := breaks_lt hxf0 hL hR
  have hJ := jumpSet_insert_max (mem_breaks_farRight w xf c) hlt hsame hne
  have hmax : ∀ y ∈ PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks, y < xf :=
    fun y hy => hlt y (Finset.mem_filter.1 hy).1
  unfold Word.atNewRoot
  exact word_farRight hJ hmax hxfx (fun y hy => lim_eq_of_eqOn_lt hsame hy) hjump

end IGBlueprint.Lib.N8_4
