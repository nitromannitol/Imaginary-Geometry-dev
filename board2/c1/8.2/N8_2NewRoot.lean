import IGBlueprint.Lib.N8_2Up

/-!
# Node 8.2, C1: re-rooting keeps the far mark (C1 board draft, not compiled)

Proof of `N8_2Up.NewRootFar k` for `0 < k` from the definitions of `InteractingSLE.flowLineXL`,
`flowLineRhoL`, `flowLineXR`, `flowLineRhoR` and `forceBoundaryData`.

* `word_left`, `word_right`: the two lists of `Steps.word` through the sorted jump sets.
* `word_far`: if the jump set gains a new minimum `xf < x`, with one-sided limits unchanged beyond
  `xf` and jump `sleLambda k * c` at `xf`, the word at `x` gains `(xf - x, c)` as its last left mark.
* `heights_far_right`, `heights_far_left`, `heights_const_near`: the heights of `farLeft w xf c` equal
  those of `w` beyond `xf`, and drop by `π / √k * c` before `xf`, where `w`'s heights are locally
  constant.
* `newRootFar`: the interface `N8_2Up.NewRootFar k`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2NewRoot

open IGBlueprint IGBlueprint.Lib InteractingSLE N8_2Up

/-! ### Lists through sorted finite sets -/

theorem word_ext {w₁ w₂ : Word} (hl : w₁.left = w₂.left) (hr : w₁.right = w₂.right) : w₁ = w₂ := by
  cases w₁
  cases w₂
  exact congrArg₂ Word.mk hl hr

theorem ofFn_cons_pair {m : ℕ} (a₁ a₂ : ℝ) (f₁ f₂ : Fin m → ℝ) :
    List.ofFn (fun i : Fin (m + 1) =>
      ((Fin.cons a₁ f₁ : Fin (m + 1) → ℝ) i, (Fin.cons a₂ f₂ : Fin (m + 1) → ℝ) i)) =
      (a₁, a₂) :: List.ofFn fun i => (f₁ i, f₂ i) := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem ofFn_orderEmb_rev {α : Type} (s : Finset ℝ) (g : ℝ → α) :
    List.ofFn (fun i : Fin s.card => g (s.orderEmbOfFin rfl (Fin.rev i))) =
      (s.sort.map g).reverse := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_map]
    have e : (List.map g s.sort).length - 1 - n = s.card - (n + 1) := by
      simp only [List.length_map, Finset.length_sort]
      omega
    simp only [Finset.orderEmbOfFin_apply, Fin.getElem_fin, Fin.val_rev, e]

theorem ofFn_orderEmb {α : Type} (s : Finset ℝ) (g : ℝ → α) :
    List.ofFn (fun i : Fin s.card => g (s.orderEmbOfFin rfl i)) = s.sort.map g := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    rw [List.getElem_ofFn, List.getElem_map]
    simp only [Finset.orderEmbOfFin_apply, Fin.getElem_fin]

/-- The left list of a word at a new root, through the sorted jumps before the root. -/
theorem word_left (b : ℝ → ℝ) (J : Finset ℝ) (k x θ : ℝ) :
    (Steps.word ⟨b, J⟩ k x θ).left =
      (0, -(PiecewiseConstantBoundaryData.leftLim b x + θ * QuantumZipper.chiC k) /
          sleLambda k - 1) ::
        (((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)).sort.map fun y =>
          (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
            PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k)).reverse := by
  refine (ofFn_cons_pair _ _ _ _).trans ?_
  exact congrArg (List.cons _)
    (ofFn_orderEmb_rev ((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)) fun y =>
      (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
        PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k))

/-- The right list of a word at a new root, through the sorted jumps after the root. -/
theorem word_right (b : ℝ → ℝ) (J : Finset ℝ) (k x θ : ℝ) :
    (Steps.word ⟨b, J⟩ k x θ).right =
      (0, (PiecewiseConstantBoundaryData.rightLim b x + θ * QuantumZipper.chiC k) /
          sleLambda k - 1) ::
        (((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)).sort.map fun y =>
          (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
            PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k)) := by
  refine (ofFn_cons_pair _ _ _ _).trans ?_
  exact congrArg (List.cons _)
    (ofFn_orderEmb ((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)) fun y =>
      (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
        PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k))

/-! ### One-sided limits -/

theorem lim_eq_of_eqOn {b b' : ℝ → ℝ} {xf y : ℝ} (h : ∀ q, xf < q → b' q = b q) (hy : xf < y) :
    PiecewiseConstantBoundaryData.leftLim b' y = PiecewiseConstantBoundaryData.leftLim b y ∧
      PiecewiseConstantBoundaryData.rightLim b' y = PiecewiseConstantBoundaryData.rightLim b y := by
  have hev : b' =ᶠ[𝓝 y] b := by
    filter_upwards [Ioi_mem_nhds hy] with q hq using h q hq
  have hl : b' =ᶠ[𝓝[<] y] b := hev.filter_mono nhdsWithin_le_nhds
  have hr : b' =ᶠ[𝓝[>] y] b := hev.filter_mono nhdsWithin_le_nhds
  constructor
  · unfold PiecewiseConstantBoundaryData.leftLim limUnder
    rw [Filter.map_congr hl]
  · unfold PiecewiseConstantBoundaryData.rightLim limUnder
    rw [Filter.map_congr hr]

theorem lim_of_eventually_const {b : ℝ → ℝ} {l : Filter ℝ} [l.NeBot] {C : ℝ}
    (h : ∀ᶠ q in l, b q = C) : limUnder l b = C :=
  (tendsto_const_nhds.congr' (h.mono fun _ hq => hq.symm)).limUnder_eq

/-! ### A new minimal jump -/

theorem jumpSet_insert {b b' : ℝ → ℝ} {J J' : Finset ℝ} {xf : ℝ}
    (hJ' : ∀ y, y ∈ J' ↔ y = xf ∨ y ∈ J) (hJ : ∀ y ∈ J, xf < y)
    (hright : ∀ q, xf < q → b' q = b q)
    (hjump : PiecewiseConstantBoundaryData.leftLim b' xf ≠
      PiecewiseConstantBoundaryData.rightLim b' xf) :
    PiecewiseConstantBoundaryData.jumpSet b' J' =
      insert xf (PiecewiseConstantBoundaryData.jumpSet b J) := by
  ext y
  simp only [PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter, Finset.mem_insert, hJ' y]
  by_cases hy : y = xf
  · subst hy
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨Or.inl rfl, hjump⟩⟩
  · have hlim := fun hyJ : y ∈ J => lim_eq_of_eqOn hright (hJ y hyJ)
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 hy
      · obtain ⟨e1, e2⟩ := hlim h1
        exact Or.inr ⟨h1, by rwa [← e1, ← e2]⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact absurd h1 hy
      · obtain ⟨e1, e2⟩ := hlim h1
        exact ⟨Or.inr h1, by rwa [e1, e2]⟩

/-- **A new minimal jump adds the last left mark.** -/
theorem word_far {b b' : ℝ → ℝ} {J J' : Finset ℝ} {k x θ xf c : ℝ}
    (hJ : PiecewiseConstantBoundaryData.jumpSet b' J' =
      insert xf (PiecewiseConstantBoundaryData.jumpSet b J))
    (hmin : ∀ y ∈ PiecewiseConstantBoundaryData.jumpSet b J, xf < y) (hxf : xf < x)
    (hlim : ∀ y, xf < y →
      PiecewiseConstantBoundaryData.leftLim b' y = PiecewiseConstantBoundaryData.leftLim b y ∧
        PiecewiseConstantBoundaryData.rightLim b' y = PiecewiseConstantBoundaryData.rightLim b y)
    (hjump : (PiecewiseConstantBoundaryData.rightLim b' xf -
      PiecewiseConstantBoundaryData.leftLim b' xf) / sleLambda k = c) :
    Steps.word ⟨b', J'⟩ k x θ = farLeft (Steps.word ⟨b, J⟩ k x θ) (xf - x) c := by
  have hfl : (PiecewiseConstantBoundaryData.jumpSet b' J').filter (· < x) =
      insert xf ((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)) := by
    rw [hJ, Finset.filter_insert, if_pos hxf]
  have hfr : (PiecewiseConstantBoundaryData.jumpSet b' J').filter (x < ·) =
      (PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·) := by
    rw [hJ, Finset.filter_insert, if_neg (not_lt.2 hxf.le)]
  have hnot : xf ∉ (PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x) := fun h =>
    lt_irrefl xf (hmin xf (Finset.mem_filter.1 h).1)
  have hsort : ((PiecewiseConstantBoundaryData.jumpSet b' J').filter (· < x)).sort =
      xf :: ((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)).sort := by
    rw [hfl]
    exact Finset.sort_insert _ (fun y hy => (hmin y (Finset.mem_filter.1 hy).1).le) hnot
  have hmapL : (((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)).sort.map fun y =>
      (y - x, (PiecewiseConstantBoundaryData.rightLim b' y -
        PiecewiseConstantBoundaryData.leftLim b' y) / sleLambda k)) =
      ((PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x)).sort.map fun y =>
        (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
          PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k) := by
    refine List.map_congr_left fun y hy => ?_
    have hy' := hmin y (Finset.mem_filter.1 ((Finset.mem_sort _).1 hy)).1
    simp only [(hlim y hy').1, (hlim y hy').2]
  have hmapR : (((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)).sort.map fun y =>
      (y - x, (PiecewiseConstantBoundaryData.rightLim b' y -
        PiecewiseConstantBoundaryData.leftLim b' y) / sleLambda k)) =
      ((PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·)).sort.map fun y =>
        (y - x, (PiecewiseConstantBoundaryData.rightLim b y -
          PiecewiseConstantBoundaryData.leftLim b y) / sleLambda k) := by
    refine List.map_congr_left fun y hy => ?_
    have hy' : x < y := (Finset.mem_filter.1 ((Finset.mem_sort _).1 hy)).2
    simp only [(hlim y (hxf.trans hy')).1, (hlim y (hxf.trans hy')).2]
  have hx := hlim x hxf
  apply word_ext
  · show (Steps.word ⟨b', J'⟩ k x θ).left = (Steps.word ⟨b, J⟩ k x θ).left ++ [(xf - x, c)]
    rw [word_left b' J' k x θ, word_left b J k x θ]
    simp only [hsort, List.map_cons, List.reverse_cons, hjump, hx.1, hmapL, List.cons_append]
  · show (Steps.word ⟨b', J'⟩ k x θ).right = (Steps.word ⟨b, J⟩ k x θ).right
    rw [word_right b' J' k x θ, word_right b J k x θ, hfr, hx.2, hmapR]

/-! ### The heights of a word with a far left mark -/

theorem sumLeft (l : Marks) (q : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => q < (l.get i).1), (l.get i).2 =
      (l.map fun p => if q < p.1 then p.2 else 0).sum := by
  rw [Finset.sum_filter]
  exact N8_2Wall.sum_get l fun p => if q < p.1 then p.2 else 0

theorem heights_far_right (w : Word) {xf q : ℝ} (c k : ℝ) (hq : xf < q) :
    (farLeft w xf c).heights k q = w.heights k q := by
  have e : (farLeft w xf c).left = w.left ++ [(xf, c)] := rfl
  simp only [Word.heights, InteractingSLE.forceBoundaryData, Word.xL, Word.ρL, Word.xR, Word.ρR]
  erw [sumLeft (farLeft w xf c).left q, sumLeft w.left q]
  rw [e]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, not_lt.2 hq.le, ↓reduceIte, add_zero]
  try rfl

theorem heights_far_left (w : Word) {xf q : ℝ} (c k : ℝ) (hq : q < xf) (hxf : xf < 0) :
    (farLeft w xf c).heights k q = w.heights k q - Real.pi / Real.sqrt k * c := by
  have e : (farLeft w xf c).left = w.left ++ [(xf, c)] := rfl
  have hq0 : q < 0 := hq.trans hxf
  simp only [Word.heights, InteractingSLE.forceBoundaryData, Word.xL, Word.ρL, hq0, ↓reduceIte]
  erw [sumLeft (farLeft w xf c).left q, sumLeft w.left q]
  rw [e]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hq, ↓reduceIte, add_zero]
  ring

theorem heights_eq_of_near (w : Word) (k : ℝ) {r : ℝ} (hr0 : r < 0)
    (hrl : ∀ p ∈ w.left, r < p.1) :
    w.heights k r = -(Real.pi / Real.sqrt k) * (1 + (w.left.map Prod.snd).sum) := by
  have hmap : (w.left.map fun p => if r < p.1 then p.2 else 0) = w.left.map Prod.snd :=
    List.map_congr_left fun p hp => if_pos (hrl p hp)
  simp only [Word.heights, InteractingSLE.forceBoundaryData, Word.xL, Word.ρL, hr0, ↓reduceIte]
  erw [sumLeft w.left r]
  rw [hmap]

theorem heights_const_near (w : Word) (k : ℝ) {xf : ℝ} (hxf0 : xf < 0)
    (hL : ∀ p ∈ w.left, xf < p.1) : ∀ᶠ q in 𝓝 xf, w.heights k q = w.heights k xf := by
  have h1 : ∀ᶠ q in 𝓝 xf, q < 0 := Iio_mem_nhds hxf0
  have h2 : ∀ᶠ q in 𝓝 xf, ∀ p ∈ w.left.toFinset, q < p.1 :=
    (Filter.eventually_all_finset _).2 fun p hp => Iio_mem_nhds (hL p (List.mem_toFinset.1 hp))
  filter_upwards [h1, h2] with q hq0 hq
  rw [heights_eq_of_near w k hq0 (fun p hp => hq p (List.mem_toFinset.2 hp)),
    heights_eq_of_near w k hxf0 hL]

theorem mem_breaks_farLeft (w : Word) (xf c y : ℝ) :
    y ∈ (farLeft w xf c).breaks ↔ y = xf ∨ y ∈ w.breaks := by
  simp only [Word.breaks, farLeft, Finset.mem_insert, List.mem_toFinset, List.map_append,
    List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
  tauto

theorem breaks_gt {w : Word} {xf : ℝ} (hxf0 : xf < 0) (hL : ∀ p ∈ w.left, xf < p.1)
    (hR : ∀ p ∈ w.right, xf < p.1) : ∀ y ∈ w.breaks, xf < y := by
  intro y hy
  simp only [Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map,
    List.mem_append] at hy
  rcases hy with rfl | ⟨p, hp | hp, rfl⟩
  · exact hxf0
  · exact hL p hp
  · exact hR p hp

/-- **Re-rooting keeps the far mark** (`N8_2Up.NewRootFar`). -/
theorem newRootFar (k : ℝ) : NewRootFar k := by
  intro hk w xf c x hc hxf0 hxfx hL hR
  have hlam : Real.pi / Real.sqrt k ≠ 0 := div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 hk).ne'
  have hright : ∀ q, xf < q → (farLeft w xf c).heights k q = w.heights k q :=
    fun q hq => heights_far_right w c k hq
  have hconst := heights_const_near w k hxf0 hL
  have hcl : ∀ᶠ q in 𝓝[<] xf, w.heights k q = w.heights k xf :=
    hconst.filter_mono nhdsWithin_le_nhds
  have hcr : ∀ᶠ q in 𝓝[>] xf, w.heights k q = w.heights k xf :=
    hconst.filter_mono nhdsWithin_le_nhds
  have hl : PiecewiseConstantBoundaryData.leftLim ((farLeft w xf c).heights k) xf =
      w.heights k xf - Real.pi / Real.sqrt k * c := by
    unfold PiecewiseConstantBoundaryData.leftLim
    apply lim_of_eventually_const
    filter_upwards [hcl, self_mem_nhdsWithin] with q hq hq'
    rw [heights_far_left w c k hq' hxf0, hq]
  have hr : PiecewiseConstantBoundaryData.rightLim ((farLeft w xf c).heights k) xf =
      w.heights k xf := by
    unfold PiecewiseConstantBoundaryData.rightLim
    apply lim_of_eventually_const
    filter_upwards [hcr, self_mem_nhdsWithin] with q hq hq'
    rw [hright q hq', hq]
  have hjump : (PiecewiseConstantBoundaryData.rightLim ((farLeft w xf c).heights k) xf -
      PiecewiseConstantBoundaryData.leftLim ((farLeft w xf c).heights k) xf) / sleLambda k = c := by
    rw [hr, hl, sub_sub_cancel]
    exact mul_div_cancel_left₀ c hlam
  have hne : PiecewiseConstantBoundaryData.leftLim ((farLeft w xf c).heights k) xf ≠
      PiecewiseConstantBoundaryData.rightLim ((farLeft w xf c).heights k) xf := by
    rw [hl, hr]
    intro h
    have h0 : Real.pi / Real.sqrt k * c = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hlam h1
    · exact hc h1
  have hgt := breaks_gt hxf0 hL hR
  have hJ := jumpSet_insert (mem_breaks_farLeft w xf c) hgt hright hne
  have hmin : ∀ y ∈ PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks, xf < y :=
    fun y hy => hgt y (Finset.mem_filter.1 hy).1
  unfold Word.atNewRoot
  exact word_far hJ hmin hxfx (fun y hy => lim_eq_of_eqOn hright hy) hjump

end IGBlueprint.Lib.N8_2NewRoot
