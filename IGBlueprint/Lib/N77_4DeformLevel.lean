import IGBlueprint.Lib.N77_4DeformGap

/-! Node 77.4: the lifts of a crossing pair as one sequence of lines, ordered from bottom to top,
and the number of lines through a point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

/-- The translation by `j` turns. -/
def turn (j : ℤ) : ℂ := ((fullTurn * j : ℝ) : ℂ) * I

theorem turn_re (j : ℤ) : (turn j).re = 0 := by simp [turn]

theorem turn_im (j : ℤ) : (turn j).im = fullTurn * j := by simp [turn]

theorem turn_add (j k : ℤ) : turn (j + k) = turn j + turn k := by
  simp only [turn]
  push_cast
  ring

theorem turn_zero : turn 0 = 0 := by simp [turn]

theorem fullTurn_pos' : (0 : ℝ) < fullTurn := by
  unfold fullTurn
  positivity

/-- A nondegenerate arc of `f` lies on `g`. -/
def Shares (f g : ℝ → ℂ) : Prop := ∃ s u : ℝ, s < u ∧ f '' Icc s u ⊆ range g

theorem Shares.add {f g : ℝ → ℂ} {c : ℂ} (h : Shares (fun t => f t + c) (fun t => g t + c)) :
    Shares f g := by
  obtain ⟨s, u, hsu, H⟩ := h
  refine ⟨s, u, hsu, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨r, hr⟩ := H ⟨t, ht, rfl⟩
  exact ⟨r, add_right_cancel hr⟩

theorem upSet_add (f : ℝ → ℂ) (θ : ℝ) :
    upSet (fun t => f t + (θ : ℂ) * I) = (fun z => z + (θ : ℂ) * I) '' upSet f := by
  set e : ℂ ≃ₜ ℂ := Homeomorph.addRight ((θ : ℂ) * I) with he
  have ev : ∀ z, e z = z + (θ : ℂ) * I := fun _ => rfl
  have hr : (range fun t => f t + (θ : ℂ) * I)ᶜ = e '' (range f)ᶜ := by
    rw [e.image_compl, ← range_comp]
    rfl
  have cc : ∀ x, connectedComponentIn (e '' (range f)ᶜ) (e x)
      = e '' connectedComponentIn (range f)ᶜ x := by
    intro x
    by_cases hx : x ∈ (range f)ᶜ
    · exact (e.image_connectedComponentIn hx).symm
    · rw [connectedComponentIn_eq_empty hx, image_empty,
        connectedComponentIn_eq_empty (mt e.injective.mem_set_image.1 hx)]
  have key : ∀ (z : ℂ) (y : ℝ),
      z + (θ : ℂ) * I ∈ connectedComponentIn (range fun t => f t + (θ : ℂ) * I)ᶜ
          (((y + θ : ℝ) : ℂ) * I)
        ↔ z ∈ connectedComponentIn (range f)ᶜ ((y : ℂ) * I) := by
    intro z y
    have : (((y + θ : ℝ) : ℂ) * I) = e ((y : ℂ) * I) := by
      rw [ev]
      push_cast
      ring
    rw [this, hr, cc, ← ev, e.injective.mem_set_image]
  ext w
  constructor
  · intro hw
    refine ⟨w - (θ : ℂ) * I, ?_, by ring⟩
    have := (tendsto_atTop_add_const_right atTop θ tendsto_id).eventually hw
    refine this.mono fun y hy => ?_
    exact (key _ y).1 (by rwa [sub_add_cancel])
  · rintro ⟨z, hz, rfl⟩
    have := (tendsto_atTop_add_const_right atTop (-θ) tendsto_id).eventually hz
    refine this.mono fun y hy => ?_
    have := (key z (y + -θ)).2 hy
    rwa [neg_add_cancel_right] at this

theorem Above.add {f g : ℝ → ℂ} (h : Above f g) (θ : ℝ) :
    Above (fun t => f t + (θ : ℂ) * I) (fun t => g t + (θ : ℂ) * I) := by
  show range (fun t => g t + (θ : ℂ) * I) ⊆ closure (upSet fun t => f t + (θ : ℂ) * I)
  rw [upSet_add]
  rintro _ ⟨t, rfl⟩
  exact map_mem_closure (f := fun z : ℂ => z + (θ : ℂ) * I) (continuous_id.add continuous_const)
    (h (mem_range_self t)) (mapsTo_image _ _)

theorem proper_add {f : ℝ → ℂ} (h : ProperLine f) (θ : ℝ) :
    ProperLine (fun t => f t + (θ : ℂ) * I) := by
  have e : (fun t => (f t + (θ : ℂ) * I).re) = fun t => (f t).re := by
    funext t
    simp
  refine ⟨h.cont.add continuous_const, fun a b hab => h.inj (add_right_cancel hab), ?_, ?_⟩
  · show Tendsto (fun t => (f t + (θ : ℂ) * I).re) atBot atBot
    rw [e]
    exact h.lo
  · show Tendsto (fun t => (f t + (θ : ℂ) * I).re) atTop atTop
    rw [e]
    exact h.hi

/-- Two crossing strands, their translates interlaced: `u` from the height `d`, `v` from the
height `f`, above `u` and below the next translate of `u`. -/
structure Walls (m d f : ℝ) (u v : ℝ → ℂ) : Prop where
  hm : 0 < m
  hdf : d < f
  hfd : f < d + fullTurn
  U : Cross m d u
  V : Cross m f v
  ult : ∀ t ∈ Ico (0 : ℝ) 1, (u t).re < m
  vlt : ∀ t ∈ Ico (0 : ℝ) 1, (v t).re < m
  uav : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j : ℤ,
    u t ≠ (d : ℂ) * I + turn j ∧ u t ≠ (f : ℂ) * I + turn j
  vav : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j : ℤ,
    v t ≠ (d : ℂ) * I + turn j ∧ v t ≠ (f : ℂ) * I + turn j
  ab : Above (extPath u) (extPath v)
  ba : Above (fun t => extPath v t + turn (-1)) (extPath u)
  nsh : ¬ Shares (extPath u) (extPath v)
  nsh' : ¬ Shares (fun t => extPath v t + turn (-1)) (extPath u)

/-- The `n`-th line from the bottom: `u + n/2` turns or `v + n/2` turns. -/
def line (u v : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  (if n % 2 = 0 then extPath u t else extPath v t) + turn (n / 2)

theorem line_even (u v : ℝ → ℂ) (j : ℤ) : line u v (2 * j) = fun t => extPath u t + turn j := by
  funext t
  rw [line, if_pos (by omega), show 2 * j / 2 = j by omega]

theorem line_odd (u v : ℝ → ℂ) (j : ℤ) :
    line u v (2 * j + 1) = fun t => extPath v t + turn j := by
  funext t
  rw [line, if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

theorem line_add_two (u v : ℝ → ℂ) (n k : ℤ) (t : ℝ) :
    line u v (n + 2 * k) t = line u v n t + turn k := by
  rw [line, line, show (n + 2 * k) % 2 = n % 2 by omega, show (n + 2 * k) / 2 = n / 2 + k by omega,
    turn_add, add_assoc]

/-- The numbers of the lines through `z`. -/
def through (u v : ℝ → ℂ) (z : ℂ) : Set ℤ := {n | z ∈ range (line u v n)}

/-- The largest number of lines through one point, `0` if that is at most one. -/
def lev (u v : ℝ → ℂ) : ℕ :=
  open Classical in
  if ∃ z, 2 ≤ (through u v z).ncard then sSup (range fun z => (through u v z).ncard) else 0

namespace Walls

variable {m d f : ℝ} {u v : ℝ → ℂ}

theorem proper (W : Walls m d f u v) (n : ℤ) : ProperLine (line u v n) := by
  have hu := W.U.properLine W.hm
  have hv := W.V.properLine W.hm
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · rw [line_even]
    exact proper_add hu _
  · rw [line_odd]
    exact proper_add hv _

theorem above_succ (W : Walls m d f u v) (n : ℤ) : Above (line u v n) (line u v (n + 1)) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · rw [line_even, line_odd]
    exact Above.add W.ab _
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, line_odd, line_even]
    have := Above.add W.ba (fullTurn * ((j + 1 : ℤ) : ℝ))
    have e1 : (fun t => extPath v t + turn (-1) + ((fullTurn * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ) * I)
        = fun t => extPath v t + turn j := by
      funext t
      change extPath v t + turn (-1) + turn (j + 1) = _
      rw [add_assoc, ← turn_add, show -1 + (j + 1) = j by ring]
    rw [e1] at this
    exact this

theorem above (W : Walls m d f u v) {n k : ℤ} (h : n ≤ k) : Above (line u v n) (line u v k) := by
  refine Int.le_induction (motive := fun k _ => Above (line u v n) (line u v k)) ?_
    (fun k _ ih => ?_) k h
  · exact fun z hz => ((W.proper n).subset_closure_sides hz).1
  · exact Above.trans (W.proper n) (W.proper k) ih (W.above_succ k)

/-- A line between two others passes through their common points. -/
theorem between (W : Walls m d f u v) {z : ℂ} {i n k : ℤ} (hi : i ∈ through u v z)
    (hk : k ∈ through u v z) (hin : i ≤ n) (hnk : n ≤ k) : n ∈ through u v z := by
  have hn := W.proper n
  by_contra hc
  have h : z ∈ upSet (line u v n) ∪ downSet (line u v n) := by
    rw [hn.sides.2.2.2.1]
    exact hc
  rcases h with h | h
  · exact Set.disjoint_left.1 hn.disjoint_closure_down h
      (Above.dual (W.proper i) hn (W.above hin) hi)
  · exact Set.disjoint_left.1 hn.disjoint_closure_up h (W.above hnk hk)

/-- The lines through a point are near to it in number. -/
theorem through_bound (W : Walls m d f u v) :
    ∃ C : ℕ, ∀ (z : ℂ), ∀ n ∈ through u v z, |z.im / fullTurn - ((n / 2 : ℤ) : ℝ)| ≤ C := by
  have hb : ∀ (y : ℝ → ℂ) (hy : ℝ), Cross m hy y →
      ∃ B : ℝ, ∀ z ∈ range (extPath y), |z.im| ≤ B := by
    intro y hy Y
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_im.norm.comp_continuousOn Y.cont)).bddAbove
    have B1 : ∀ t ∈ Icc (0 : ℝ) 1, |(y t).im| ≤ B := fun t ht => hB ⟨t, ht, rfl⟩
    refine ⟨B, fun z hz => ?_⟩
    rcases mem_range_extPath.1 hz with ⟨s, hs, e⟩ | ⟨t, ht, e⟩ | ⟨s, hs, e⟩
    · rw [← e, add_im, ofReal_im, add_zero]
      exact B1 0 (left_mem_Icc.2 zero_le_one)
    · exact e ▸ B1 t ht
    · rw [← e, add_im, ofReal_im, add_zero]
      exact B1 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨B₁, h1⟩ := hb u d W.U
  obtain ⟨B₂, h2⟩ := hb v f W.V
  refine ⟨⌈max B₁ B₂ / fullTurn⌉₊, fun z n hn => ?_⟩
  have key : |z.im - fullTurn * ((n / 2 : ℤ) : ℝ)| ≤ max B₁ B₂ := by
    obtain ⟨t, ht⟩ := hn
    have e : (z - turn (n / 2)).im = z.im - fullTurn * ((n / 2 : ℤ) : ℝ) := by
      rw [sub_im, turn_im]
    rw [← e]
    unfold line at ht
    split_ifs at ht
    · refine (h1 _ ⟨t, ?_⟩).trans (le_max_left _ _)
      rw [← ht, add_sub_cancel_right]
    · refine (h2 _ ⟨t, ?_⟩).trans (le_max_right _ _)
      rw [← ht, add_sub_cancel_right]
  have hT := fullTurn_pos'
  refine le_trans ?_ (Nat.le_ceil _)
  have : z.im / fullTurn - ((n / 2 : ℤ) : ℝ)
      = (z.im - fullTurn * ((n / 2 : ℤ) : ℝ)) / fullTurn := by
    field_simp
  rw [this, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right key hT.le

theorem through_subset (W : Walls m d f u v) :
    ∃ C : ℕ, ∀ z : ℂ, through u v z ⊆
      Ico (2 * (⌊z.im / fullTurn⌋ - C - 1)) (2 * (⌊z.im / fullTurn⌋ - C - 1) + (4 * C + 6)) := by
  obtain ⟨C, hC⟩ := W.through_bound
  refine ⟨C, fun z n hn => ?_⟩
  have h := abs_le.1 (hC z n hn)
  have a := Int.floor_le (z.im / fullTurn)
  have b := Int.lt_floor_add_one (z.im / fullTurn)
  have lo : ⌊z.im / fullTurn⌋ - C - 1 ≤ n / 2 := by
    have : ((⌊z.im / fullTurn⌋ - C - 1 : ℤ) : ℝ) ≤ ((n / 2 : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith [h.2]
    exact Int.cast_le.1 this
  have hi : n / 2 < ⌊z.im / fullTurn⌋ + C + 2 := by
    have : ((n / 2 : ℤ) : ℝ) < ((⌊z.im / fullTurn⌋ + C + 2 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_two]
      linarith [h.1]
    exact Int.cast_lt.1 this
  rw [mem_Ico]
  omega

theorem through_finite (W : Walls m d f u v) (z : ℂ) : (through u v z).Finite := by
  obtain ⟨C, hC⟩ := W.through_subset
  exact (finite_Ico _ _).subset (hC z)

theorem bdd (W : Walls m d f u v) : BddAbove (range fun z => (through u v z).ncard) := by
  obtain ⟨C, hC⟩ := W.through_subset
  refine ⟨4 * C + 6, ?_⟩
  rintro _ ⟨z, rfl⟩
  refine (ncard_le_ncard (hC z) (finite_Ico _ _)).trans_eq ?_
  rw [← Finset.coe_Ico, ncard_coe_finset, Int.card_Ico, add_sub_cancel_left]
  omega

theorem ncard_le_lev (W : Walls m d f u v) (z : ℂ) (h : 0 < lev u v) :
    (through u v z).ncard ≤ lev u v := by
  unfold lev at h ⊢
  split_ifs at h ⊢
  · exact le_csSup W.bdd ⟨z, rfl⟩
  · exact absurd h (lt_irrefl 0)

theorem two_le_lev (W : Walls m d f u v) (h : 0 < lev u v) : 2 ≤ lev u v := by
  unfold lev at h ⊢
  split_ifs at h ⊢ with hz
  · obtain ⟨z, hz⟩ := hz
    exact hz.trans (le_csSup W.bdd ⟨z, rfl⟩)
  · exact absurd h (lt_irrefl 0)

theorem lev_lt {n : ℕ} (hn : 0 < n) (h : ∀ z, (through u v z).ncard < n) : lev u v < n := by
  unfold lev
  split_ifs with hz
  · have : sSup (range fun z => (through u v z).ncard) ≤ n - 1 := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      have := h z
      show (through u v z).ncard ≤ n - 1
      omega
    omega
  · exact hn

theorem lev_eq_zero (h : ∀ z, (through u v z).ncard ≤ 1) : lev u v = 0 := by
  unfold lev
  rw [if_neg]
  rintro ⟨z, hz⟩
  have := h z
  omega

end Walls

end IGBlueprint.Lib.N77_4
