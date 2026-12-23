import IGBlueprint.Lib.N77_4DeformLevel

/-! Node 77.4: the level of a crossing pair drops after two pushes. Each push replaces one strand by
a path through the centres of the gap between the two lifts of the other strand. The drop is stable
under small perturbations. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

theorem proper_embedding {f : ℝ → ℂ} (hf : ProperLine f) : IsEmbedding f := by
  have hco : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    have : ∀ F : Filter ℝ, Tendsto (re ∘ f) F atBot ∨ Tendsto (re ∘ f) F atTop →
        Tendsto f F (cocompact ℂ) := by
      intro F h
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      rcases h with h | h
      · exact tendsto_atTop_mono (fun t => (neg_le_abs _).trans (abs_re_le_norm (f t)))
          (tendsto_neg_atBot_atTop.comp h)
      · exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (abs_re_le_norm (f t))) h
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨this _ (Or.inl hf.lo), this _ (Or.inr hf.hi)⟩
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hf.cont hf.inj
    (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, hco⟩).isClosedMap).isEmbedding

/-- A nondegenerate arc which lies on a proper line and on another set gives a shared arc. -/
theorem shares_of_arc {f h g : ℝ → ℂ} (hf : ProperLine f) {s u : ℝ} (hsu : s ≤ u)
    (hg : ContinuousOn g (Icc s u)) (hne : g s ≠ g u)
    (H : ∀ t ∈ Icc s u, g t ∈ range f ∧ g t ∈ range h) : Shares f h := by
  set K := f ⁻¹' (g '' Icc s u) with hK
  have hfK : f '' K = g '' Icc s u := by
    rw [hK, image_preimage_eq_of_subset]
    rintro _ ⟨t, ht, rfl⟩
    exact (H t ht).1
  have hKc : IsPreconnected K := by
    refine (proper_embedding hf).isInducing.isPreconnected_image.1 ?_
    rw [hfK]
    exact isPreconnected_Icc.image g hg
  obtain ⟨a, ha⟩ := (H s (left_mem_Icc.2 hsu)).1
  obtain ⟨b, hb⟩ := (H u (right_mem_Icc.2 hsu)).1
  have aK : a ∈ K := ⟨s, left_mem_Icc.2 hsu, ha.symm⟩
  have bK : b ∈ K := ⟨u, right_mem_Icc.2 hsu, hb.symm⟩
  have hab : a ≠ b := fun e => hne (by rw [← ha, ← hb, e])
  refine ⟨min a b, max a b, min_lt_max.2 hab, ?_⟩
  have sub : uIcc a b ⊆ K := hKc.ordConnected.uIcc_subset aK bK
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨r, hr, e⟩ := sub ht
  rw [← e]
  exact (H r hr).2

theorem shares_symm {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Shares f g) :
    Shares g f := by
  obtain ⟨s, u, hsu, H⟩ := h
  refine shares_of_arc (g := f) hg hsu.le hf.cont.continuousOn (fun e => hsu.ne (hf.inj e))
    fun t ht => ⟨H ⟨t, ht, rfl⟩, mem_range_self t⟩

theorem extPath_add (u : ℝ → ℂ) (c : ℂ) :
    extPath (fun t => u t + c) = fun t => extPath u t + c := by
  funext t
  simp only [extPath]
  ring

theorem Cross.shift {m h : ℝ} {u : ℝ → ℂ} (H : Cross m h u) (k : ℤ) :
    Cross m (h + fullTurn * (k : ℝ)) (fun t => u t + turn k) where
  cont := H.cont.add continuousOn_const
  inj := fun a ha b hb e => H.inj ha hb (add_right_cancel e)
  zero := by
    rw [H.zero, turn]
    push_cast
    ring
  re := fun t ht => by
    rw [add_re, turn_re, add_zero]
    exact H.re t ht
  one := by
    rw [add_re, turn_re, add_zero]
    exact H.one

theorem turn_neg_add (z : ℂ) : z + turn (-1) + turn 1 = z := by
  rw [add_assoc, ← turn_add, show (-1 : ℤ) + 1 = 0 from rfl, turn_zero, add_zero]

theorem turn_add_neg (z : ℂ) : z + turn 1 + turn (-1) = z := by
  rw [add_assoc, ← turn_add, show (1 : ℤ) + -1 = 0 from rfl, turn_zero, add_zero]

theorem turn_height (d : ℝ) (j : ℤ) :
    ((d + fullTurn : ℝ) : ℂ) * I + turn j = (d : ℂ) * I + turn (j + 1) := by
  simp only [turn]
  push_cast
  ring

namespace Walls

variable {m d f : ℝ} {u v : ℝ → ℂ}

theorem swap (W : Walls m d f u v) :
    Walls m f (d + fullTurn) v (fun t => u t + turn 1) := by
  have e2 : (fun t => extPath (fun s => u s + turn 1) t + turn (-1)) = extPath u := by
    funext t
    rw [extPath_add]
    exact turn_add_neg _
  have e1 : (fun t => extPath v t + turn (-1) + turn 1) = extPath v := by
    funext t
    exact turn_neg_add _
  refine
    { hm := W.hm, hdf := W.hfd, hfd := by linarith [W.hdf], U := W.V, V := ?_, ult := W.vlt
      vlt := ?_, uav := ?_, vav := ?_, ab := ?_, ba := ?_, nsh := ?_, nsh' := ?_ }
  · have := W.U.shift 1
    rwa [Int.cast_one, mul_one] at this
  · intro t ht
    rw [add_re, turn_re, add_zero]
    exact W.ult t ht
  · intro t ht j
    refine ⟨(W.vav t ht j).2, ?_⟩
    rw [turn_height]
    exact (W.vav t ht (j + 1)).1
  · intro t ht j
    constructor
    · intro e
      refine (W.uav t ht (j - 1)).2 ?_
      have et : turn j = turn (j - 1) + turn 1 := by rw [← turn_add, sub_add_cancel]
      rw [et, ← add_assoc] at e
      exact add_right_cancel e
    · rw [turn_height, turn_add, ← add_assoc]
      exact fun e => (W.uav t ht j).1 (add_right_cancel e)
  · rw [extPath_add]
    have h : Above (fun t => extPath v t + turn (-1) + turn 1) (fun t => extPath u t + turn 1) :=
      Above.add W.ba (fullTurn * ((1 : ℤ) : ℝ))
    rwa [e1] at h
  · rw [e2]
    exact W.ab
  · rw [extPath_add]
    intro h
    refine W.nsh' (Shares.add (c := turn 1) ?_)
    rwa [e1]
  · rw [e2]
    exact W.nsh

theorem unswap (W : Walls m f (d + fullTurn) v (fun t => u t + turn 1)) (hu : Cross m d u) :
    Walls m d f u v := by
  have e2 : (fun t => extPath (fun s => u s + turn 1) t + turn (-1)) = extPath u := by
    funext t
    rw [extPath_add]
    exact turn_add_neg _
  have hdf : d < f := by linarith [W.hfd]
  refine
    { hm := W.hm, hdf := hdf, hfd := W.hdf, U := hu, V := W.U, ult := ?_, vlt := W.ult
      uav := ?_, vav := ?_, ab := ?_, ba := ?_, nsh := ?_, nsh' := ?_ }
  · intro t ht
    have := W.vlt t ht
    rwa [add_re, turn_re, add_zero] at this
  · intro t ht j
    constructor
    · intro e
      refine (W.vav t ht j).2 ?_
      rw [turn_height, turn_add, e, add_assoc]
    · intro e
      refine (W.vav t ht (j + 1)).1 ?_
      rw [turn_add, e, add_assoc]
  · intro t ht j
    refine ⟨?_, (W.uav t ht j).1⟩
    have := (W.uav t ht (j - 1)).2
    rwa [turn_height, sub_add_cancel] at this
  · have := W.ba
    rwa [e2] at this
  · have h : Above (fun t => extPath v t + turn (-1))
        (fun t => extPath (fun s => u s + turn 1) t + turn (-1)) :=
      Above.add W.ab (fullTurn * ((-1 : ℤ) : ℝ))
    rwa [e2] at h
  · have := W.nsh'
    rwa [e2] at this
  · intro h
    refine W.nsh (Shares.add (c := turn (-1)) ?_)
    rwa [e2]

theorem line_u (u v : ℝ → ℂ) : line u v 0 = extPath u := by
  have := line_even u v 0
  rw [mul_zero] at this
  rw [this]
  funext t
  rw [turn_zero, add_zero]

theorem line_v (u v : ℝ → ℂ) : line u v 1 = extPath v := by
  have := line_odd u v 0
  rw [mul_zero, zero_add] at this
  rw [this]
  funext t
  rw [turn_zero, add_zero]

/-- The height at which the `n`-th line starts. -/
def hgt (d f : ℝ) (n : ℤ) : ℝ := (if n % 2 = 0 then d else f) + fullTurn * ((n / 2 : ℤ) : ℝ)

theorem hgt_cast (d f : ℝ) (n : ℤ) :
    ((hgt d f n : ℝ) : ℂ) * I = (((if n % 2 = 0 then d else f : ℝ)) : ℂ) * I + turn (n / 2) := by
  simp only [hgt, turn]
  push_cast
  ring

theorem hgt_inj (hdf : d < f) (hfd : f < d + fullTurn) : Function.Injective (hgt d f) := by
  intro i k e
  have hT := fullTurn_pos'
  have mixed : ∀ a b : ℤ, d + fullTurn * (a : ℝ) ≠ f + fullTurn * (b : ℝ) := by
    intro a b h
    have h1 : (0 : ℝ) < fullTurn * ((a - b : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 : fullTurn * ((a - b : ℤ) : ℝ) < fullTurn * 1 := by
      push_cast
      linarith
    have p1 : (0 : ℤ) < a - b := Int.cast_pos.1 (pos_of_mul_pos_right h1 hT.le)
    have p2 : a - b < 1 := by
      have := lt_of_mul_lt_mul_left h2 hT.le
      exact_mod_cast this
    omega
  unfold hgt at e
  split_ifs at e with hi hk hk
  · have : ((i / 2 : ℤ) : ℝ) = ((k / 2 : ℤ) : ℝ) := mul_left_cancel₀ hT.ne' (add_left_cancel e)
    have := Int.cast_injective this
    omega
  · exact absurd e (mixed _ _)
  · exact absurd e.symm (mixed _ _)
  · have : ((i / 2 : ℤ) : ℝ) = ((k / 2 : ℤ) : ℝ) := mul_left_cancel₀ hT.ne' (add_left_cancel e)
    have := Int.cast_injective this
    omega

theorem line_mid (u v : ℝ → ℂ) (n : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    line u v n t = (if n % 2 = 0 then u t else v t) + turn (n / 2) := by
  rw [line, extPath_mid u ht, extPath_mid v ht]

theorem line_low (W : Walls m d f u v) (n : ℤ) {t : ℝ} (ht : t ≤ 0) :
    line u v n t = ((hgt d f n : ℝ) : ℂ) * I + (t : ℂ) := by
  rw [line, extPath_left u ht, extPath_left v ht, W.U.zero, W.V.zero, hgt_cast]
  split_ifs <;> ring

theorem line_high (u v : ℝ → ℂ) (n : ℤ) {t : ℝ} (ht : 1 ≤ t) :
    line u v n t = line u v n 1 + ((t - 1 : ℝ) : ℂ) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [line_mid u v n h1, line, extPath_right u ht, extPath_right v ht]
  split_ifs <;> ring

theorem re_low (W : Walls m d f u v) (n : ℤ) {t : ℝ} (ht : t ≤ 0) : (line u v n t).re = t := by
  rw [W.line_low n ht, add_re, re_ofReal_mul, I_re, mul_zero, zero_add, ofReal_re]

theorem re_mid (W : Walls m d f u v) (n : ℤ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (line u v n t).re ∈ Ico 0 m := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  rw [line_mid u v n ht', add_re, turn_re, add_zero]
  split_ifs
  · exact ⟨(W.U.re t ht').1, W.ult t ht⟩
  · exact ⟨(W.V.re t ht').1, W.vlt t ht⟩

theorem re_end (W : Walls m d f u v) (n : ℤ) : (line u v n 1).re = m := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [line_mid u v n h1, add_re, turn_re, add_zero]
  split_ifs
  · exact W.U.one
  · exact W.V.one

theorem re_high (W : Walls m d f u v) (n : ℤ) {t : ℝ} (ht : 1 ≤ t) :
    (line u v n t).re = m + (t - 1) := by
  rw [line_high u v n ht, add_re, W.re_end, ofReal_re]

/-- A line reaches the right edge only at time `1`. -/
theorem param_end (W : Walls m d f u v) (n : ℤ) {t : ℝ} (h : (line u v n t).re = m) : t = 1 := by
  have hm := W.hm
  rcases le_or_gt t 0 with h0 | h0
  · rw [W.re_low n h0] at h
    linarith
  rcases lt_or_ge t 1 with h1 | h1
  · have := (W.re_mid n ⟨h0.le, h1⟩).2
    linarith
  · rw [W.re_high n h1] at h
    linarith

theorem ends_adj (W : Walls m d f u v) (n : ℤ) : line u v n 1 ≠ line u v (n + 1) 1 := by
  intro e
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have rays : ∀ t ∈ Icc (1 : ℝ) 2, line u v n t = line u v (n + 1) t := fun t ht => by
    rw [line_high u v n ht.1, line_high u v (n + 1) ht.1, e]
  have sh : ∀ (a b : ℝ → ℂ), ProperLine a → (∀ t ∈ Icc (1 : ℝ) 2, a t = b t) → Shares a b := by
    intro a b ha hab
    refine ⟨1, 2, by norm_num, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, (hab t ht).symm⟩
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · rw [line_even, line_odd] at rays
    refine W.nsh (sh _ _ (W.U.properLine W.hm) fun t ht => ?_)
    exact add_right_cancel (rays t ht)
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, line_even, line_odd] at rays
    have hv := proper_add (W.V.properLine W.hm) (fullTurn * ((-1 : ℤ) : ℝ))
    refine W.nsh' (sh _ _ hv fun t ht => ?_)
    change extPath v t + turn (-1) = extPath u t
    have := rays t ht
    have ej : turn (j + 1) = turn j + turn 1 := turn_add j 1
    rw [ej] at this
    have this' : extPath v t = extPath u t + turn 1 :=
      add_right_cancel (b := turn j) (this.trans (by ring))
    rw [this', turn_add_neg]

theorem ends_ne (W : Walls m d f u v) {i k : ℤ} (hik : i < k) : line u v i 1 ≠ line u v k 1 := by
  intro e
  have hi : i ∈ through u v (line u v i 1) := mem_range_self (1 : ℝ)
  have hk : k ∈ through u v (line u v i 1) := by
    rw [e]
    exact mem_range_self (1 : ℝ)
  obtain ⟨s, hs⟩ := W.between hi hk (n := i + 1) (by omega) (by omega)
  have : s = 1 := W.param_end (i + 1) (by rw [hs, W.re_end])
  rw [this] at hs
  exact W.ends_adj i hs.symm

/-- A point on two lines is in the interior of each of them. -/
theorem interior (W : Walls m d f u v) {z : ℂ} {i k : ℤ} (hik : i ≠ k) (hi : i ∈ through u v z)
    (hk : k ∈ through u v z) : ∃ t ∈ Ioo (0 : ℝ) 1, z = line u v i t := by
  obtain ⟨t, ht⟩ := hi
  obtain ⟨s, hs⟩ := hk
  refine ⟨t, ?_, ht.symm⟩
  have hm := W.hm
  have off : ∀ (a b : ℤ) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 → line u v a r ≠ ((hgt d f b : ℝ) : ℂ) * I := by
    intro a b r hr e
    rw [line_mid u v a (Ioo_subset_Icc_self hr), hgt_cast] at e
    have et : turn (b / 2) = turn (b / 2 - a / 2) + turn (a / 2) := by
      rw [← turn_add, sub_add_cancel]
    rw [et, ← add_assoc] at e
    have e' := add_right_cancel e
    split_ifs at e'
    · exact (W.uav r hr _).1 e'
    · exact (W.uav r hr _).2 e'
    · exact (W.vav r hr _).1 e'
    · exact (W.vav r hr _).2 e'
  by_contra hc
  have h : t ≤ 0 ∨ 1 ≤ t := by
    rcases le_or_gt t 0 with a | a
    · exact Or.inl a
    · exact Or.inr (not_lt.1 fun b => hc ⟨a, b⟩)
  rcases h with t0 | t1
  · have zr : z.re = t := by rw [← ht, W.re_low i t0]
    rcases le_or_gt s 0 with s0 | s0
    · have ei := congrArg Complex.im (ht.trans hs.symm)
      rw [W.line_low i t0, W.line_low k s0] at ei
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        add_zero] at ei
      exact hik (hgt_inj W.hdf W.hfd ei)
    rcases lt_or_ge s 1 with s1 | s1
    · have := (W.re_mid k ⟨s0.le, s1⟩).1
      rw [hs, zr] at this
      have t00 : t = 0 := le_antisymm t0 this
      refine off k i s ⟨s0, s1⟩ ?_
      rw [hs, ← ht, W.line_low i t0, t00, ofReal_zero, add_zero]
    · have := W.re_high k s1
      rw [hs, zr] at this
      linarith
  · have zr : z.re = m + (t - 1) := by rw [← ht, W.re_high i t1]
    rcases le_or_gt s 0 with s0 | s0
    · have := W.re_low k s0
      rw [hs, zr] at this
      linarith
    rcases lt_or_ge s 1 with s1 | s1
    · have := (W.re_mid k ⟨s0.le, s1⟩).2
      rw [hs, zr] at this
      linarith
    · have := W.re_high k s1
      rw [hs, zr] at this
      have ts : t = s := by linarith
      have e : line u v i 1 = line u v k 1 := by
        have := ht.trans hs.symm
        rw [line_high u v i t1, line_high u v k s1, ts] at this
        exact add_right_cancel this
      rcases lt_or_gt_of_ne hik with h | h
      · exact W.ends_ne h e
      · exact W.ends_ne h e.symm

/-- The open gap between the lines `-1` and `1` meets no line of the same parity. -/
theorem gap_off (W : Walls m d f u v) {z : ℂ}
    (h : z ∈ upSet (line u v (-1)) ∩ downSet (line u v 1)) {k : ℤ} (hk : k % 2 = 1) :
    k ∉ through u v z := by
  intro hz
  rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with c | c
  · exact Set.disjoint_left.1 (W.proper (-1)).disjoint_closure_down h.1
      (Above.dual (W.proper k) (W.proper (-1)) (W.above c) hz)
  · exact Set.disjoint_left.1 (W.proper 1).disjoint_closure_up h.2 (W.above c hz)

/-- One path through the gap between the lines `-1` and `1`, replacing `u`. -/
theorem centre (W : Walls m d f u v) : ∃ y : ℝ → ℂ, Walls m d f y v ∧ y 1 = u 1 ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      (y t ∈ u '' Ioo 0 1 ∧
        ((y t ∈ range (line u v (-1)) ∧ y t ∈ range (line u v 1)) ∨
          ((y t ∈ range (line u v (-1)) ∨ y t ∈ range (line u v 1)) ∧ (y t).re = 0 ∧
            (y t).im ∈ Icc (f - fullTurn) f))) ∨
      (y t ∈ upSet (line u v (-1)) ∩ downSet (line u v 1) ∧ (y t).re ∈ Ioo 0 m) := by
  have l1 : line u v 1 = extPath v := line_v u v
  have l0 : line u v 0 = extPath u := line_u u v
  have lm : line u v (-1) = fun t => extPath v t + turn (-1) := by
    have := line_odd u v (-1)
    rwa [show 2 * (-1 : ℤ) + 1 = -1 from rfl] at this
  set w : ℝ → ℂ := fun t => v t + turn (-1) with hw
  have ew : extPath w = line u v (-1) := by rw [lm, hw, extPath_add]
  have Ww : Cross m (f + fullTurn * ((-1 : ℤ) : ℝ)) w := W.V.shift (-1)
  have ef : f + fullTurn * ((-1 : ℤ) : ℝ) = f - fullTurn := by
    push_cast
    ring
  rw [ef] at Ww
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ends : ∀ a ∈ Icc (0 : ℝ) 1, (a = 0 ∨ a = 1) → ∀ k : ℤ, k ≠ 0 →
      u a ∉ range (line u v k) := by
    intro a ha h01 k hk hz
    have h0 : (0 : ℤ) ∈ through u v (u a) := ⟨a, by rw [l0, extPath_mid u ha]⟩
    obtain ⟨t, ht, e⟩ := W.interior hk.symm h0 hz
    rw [l0, extPath_mid u (Ioo_subset_Icc_self ht)] at e
    have := W.U.inj ha (Ioo_subset_Icc_self ht) e
    rcases h01 with h | h
    · exact ht.1.ne (h.symm.trans this)
    · exact ht.2.ne (this.symm.trans h)
  have hpu : ProperLine (extPath u) := W.U.properLine W.hm
  have hpv : ProperLine (extPath v) := W.V.properLine W.hm
  have hpw : ProperLine (extPath w) := by
    rw [ew]
    exact W.proper (-1)
  have wx : Above (extPath w) (extPath u) := by
    rw [ew, lm]
    exact W.ba
  obtain ⟨y, Y, y1, ylt, types, -, -⟩ := exists_gapCentre (x := u) (v := v) (w := w) W.hm W.U W.V Ww
    (by linarith [W.hfd]) W.hdf W.ult W.vlt
    (fun t ht => by
      rw [hw, add_re, turn_re, add_zero]
      exact W.vlt t ht)
    (by rw [← l1]; exact ends 0 h01 (Or.inl rfl) 1 (by norm_num))
    (by rw [ew]; exact ends 0 h01 (Or.inl rfl) (-1) (by norm_num))
    (by rw [← l1]; exact ends 1 h11 (Or.inr rfl) 1 (by norm_num))
    (by rw [ew]; exact ends 1 h11 (Or.inr rfl) (-1) (by norm_num))
    W.ab (Above.dual hpu hpv W.ab) wx (Above.dual hpw hpu wx)
  rw [ew, ← l1] at types
  refine ⟨y, ?_, y1, types⟩
  have hpy : ProperLine (extPath y) := Y.properLine W.hm
  have y0 : y 0 = u 0 := Y.zero.trans W.U.zero.symm
  have Hmem : ∀ z ∈ range (extPath y),
      z ∈ range (extPath u) ∨ z ∈ upSet (line u v (-1)) ∩ downSet (line u v 1) := by
    intro z hz
    rcases mem_range_extPath.1 hz with ⟨s, hs, e⟩ | ⟨t, ht, e⟩ | ⟨s, hs, e⟩
    · exact Or.inl (mem_range_extPath.2 (Or.inl ⟨s, hs, y0 ▸ e⟩))
    · rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact Or.inl (mem_range_extPath.2 (Or.inr (Or.inl ⟨0, h01, by rw [← y0, h0, e]⟩)))
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact Or.inl (mem_range_extPath.2 (Or.inr (Or.inl ⟨1, h11, by rw [← y1, ← h1, e]⟩)))
      rcases types t ⟨h0, h1⟩ with ⟨⟨r, hr, er⟩, -⟩ | ⟨g, -⟩
      · refine Or.inl (mem_range_extPath.2 (Or.inr (Or.inl ⟨r, Ioo_subset_Icc_self hr, ?_⟩)))
        rw [er, e]
      · exact Or.inr (e ▸ g)
    · exact Or.inl (mem_range_extPath.2 (Or.inr (Or.inr ⟨s, hs, y1 ▸ e⟩)))
  have C : ∀ w' : ℝ → ℂ, (∀ z ∈ range w', z ∉ upSet (line u v (-1)) ∩ downSet (line u v 1)) →
      Shares (extPath y) w' → Shares (extPath u) w' := by
    rintro w' hw' ⟨s, s', hss, H⟩
    obtain ⟨a, b, ha, hab, hb, hcase⟩ : ∃ a b : ℝ, s ≤ a ∧ a < b ∧ b ≤ s' ∧
        (b ≤ 0 ∨ 1 ≤ a ∨ (0 < a ∧ b < 1)) := by
      rcases lt_or_ge s 0 with c | c
      · exact ⟨s, min s' 0, le_rfl, lt_min hss c, min_le_left _ _, Or.inl (min_le_right _ _)⟩
      rcases lt_or_ge 1 s' with c' | c'
      · exact ⟨max s 1, s', le_max_left _ _, max_lt hss c', le_rfl,
          Or.inr (Or.inl (le_max_right _ _))⟩
      exact ⟨s + (s' - s) / 3, s' - (s' - s) / 3, by linarith, by linarith, by linarith,
        Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
    have H' : ∀ t ∈ Icc a b, extPath y t ∈ range w' := fun t ht =>
      H ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, rfl⟩
    rcases hcase with c | c | ⟨c0, c1⟩
    · refine ⟨a, b, hab, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have t0 : t ≤ 0 := ht.2.trans c
      rw [extPath_left u t0, ← y0, ← extPath_left y t0]
      exact H' t ht
    · refine ⟨a, b, hab, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have t1 : 1 ≤ t := c.trans ht.1
      rw [extPath_right u t1, ← y1, ← extPath_right y t1]
      exact H' t ht
    · have mid : ∀ t ∈ Icc a b, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
        ⟨c0.trans_le ht.1, ht.2.trans_lt c1⟩
      refine shares_of_arc (g := extPath y) hpu hab.le hpy.cont.continuousOn
        (fun e => hab.ne (hpy.inj e)) fun t ht => ⟨?_, H' t ht⟩
      have tm := mid t ht
      have ey : extPath y t = y t := extPath_mid y (Ioo_subset_Icc_self tm)
      rcases types t tm with ⟨⟨r, hr, er⟩, -⟩ | ⟨g, -⟩
      · rw [ey, ← er]
        exact image_subset_range_extPath u ⟨r, Ioo_subset_Icc_self hr, rfl⟩
      · exact absurd (ey ▸ g) (hw' _ (H' t ht))
  have offv : ∀ z ∈ range (extPath v), z ∉ upSet (line u v (-1)) ∩ downSet (line u v 1) := by
    intro z hz g
    have : z ∈ upSet (line u v 1) ∪ downSet (line u v 1) := Or.inr g.2
    rw [(W.proper 1).sides.2.2.2.1, l1] at this
    exact this hz
  have offw : ∀ z ∈ range (extPath w), z ∉ upSet (line u v (-1)) ∩ downSet (line u v 1) := by
    intro z hz g
    have : z ∈ upSet (line u v (-1)) ∪ downSet (line u v (-1)) := Or.inl g.1
    rw [(W.proper (-1)).sides.2.2.2.1, ← ew] at this
    exact this hz
  refine
    { hm := W.hm, hdf := W.hdf, hfd := W.hfd, U := Y, V := W.V, ult := ylt, vlt := W.vlt
      uav := ?_, vav := W.vav, ab := ?_, ba := ?_, nsh := ?_, nsh' := ?_ }
  · intro t ht j
    rcases types t ht with ⟨⟨r, hr, er⟩, -⟩ | ⟨-, hre⟩
    · rw [← er]
      exact W.uav r hr j
    · constructor <;>
      · intro e
        rw [e, add_re, re_ofReal_mul, I_re, mul_zero, turn_re, add_zero] at hre
        exact lt_irrefl _ hre.1
  · refine above_of_subset_down hpv hpy fun z hz => ?_
    rcases Hmem z hz with h | h
    · exact Above.dual hpu hpv W.ab h
    · exact subset_closure (l1 ▸ h.2)
  · show range (extPath y) ⊆ closure (upSet fun t => extPath v t + turn (-1))
    rw [← lm]
    intro z hz
    rcases Hmem z hz with h | h
    · rw [ew] at wx
      exact wx h
    · exact subset_closure h.1
  · exact fun h => W.nsh (C _ offv h)
  · intro h
    rw [← lm, ← ew] at h
    have h1 := C _ offw (shares_symm hpw hpy h)
    have h2 := shares_symm hpu hpw h1
    rw [ew, lm] at h2
    exact W.nsh' h2

end Walls

end IGBlueprint.Lib.N77_4
