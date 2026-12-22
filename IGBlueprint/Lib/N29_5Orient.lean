import IGBlueprint.Lib.N29_5Root
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N29_5Crosses

/-!
# Node 29.5: the orientation of the disk parametrization of a cell

The counterclockwise arc of the circle from the left pin to the right pin is carried onto the
wall `a`. The proof compares winding numbers: the parametrization is conformal in the
logarithmic coordinate, and the winding number of the loop `a` forwards, `c` backwards, is read
off from the far behaviour of the two lines.
-/

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1
open scoped Real

namespace IGBlueprint.Lib.N29_5
open IGBlueprint

variable {a b c : Passage} {u₁ u₂ v₁ v₂ : ℝ}

/-! ## Continuous arguments -/

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_mul {x y : ℝ} {z w : ℂ} (hx : ArgOf x z) (hy : ArgOf y w) :
    ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
  have e : cis (x + y) = cis x * cis y := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [norm_mul, e]
  calc z * w = ((‖z‖ : ℂ) * cis x) * ((‖w‖ : ℂ) * cis y) := by rw [← hx.2, ← hy.2]
    _ = _ := by push_cast; ring

theorem argOf_pi_neg {x : ℝ} {z : ℂ} (hx : ArgOf x z) : ArgOf (π + x) (-z) := by
  have h : ArgOf π (-1 : ℂ) := by
    have := argOf_arg (show (-1 : ℂ) ≠ 0 by norm_num)
    rwa [Complex.arg_neg_one] at this
  simpa using argOf_mul h hx

theorem argOf_periodic {x : ℝ} {z : ℂ} (hx : ArgOf x z) (j : ℤ) :
    ArgOf (x + j * fullTurn) z := by
  refine ⟨hx.1, ?_⟩
  have e : cis (x + j * fullTurn) = cis x := by
    unfold cis fullTurn
    rw [show ((x + j * (2 * π) : ℝ) : ℂ) * I = x * I + j * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e]
  exact hx.2

theorem argOf_sub {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ k : ℤ, y - x = k * fullTurn := by
  have h : cis y = cis x := by
    have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
    exact mul_left_cancel₀ h0 (hy.2.symm.trans hx.2)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  unfold fullTurn
  linarith

theorem const_of_int_on {I : Set ℝ} (hI : IsPreconnected I) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    (h : ∀ s ∈ I, ∃ k : ℤ, g s = k * fullTurn) : ∀ s ∈ I, ∀ t ∈ I, g s = g t := by
  have key : ∀ s ∈ I, ∀ t ∈ I, ¬ g s < g t := by
    intro s hs t ht hlt
    obtain ⟨k, hk⟩ := h s hs
    obtain ⟨m, hm⟩ := h t ht
    have h2 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have hkm : k < m := by
      rw [hk, hm] at hlt
      exact_mod_cast lt_of_mul_lt_mul_right hlt h2.le
    have hle : g s + fullTurn / 2 ≤ g t := by
      have : ((k + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      push_cast at this
      rw [hk, hm]
      nlinarith
    obtain ⟨r, hr, e⟩ := (hI.image g hg).ordConnected.out (mem_image_of_mem g hs)
      (mem_image_of_mem g ht) ⟨by linarith, hle⟩
    obtain ⟨n, hn⟩ := h r hr
    rw [e, hk] at hn
    have h3 : ((2 * (n - k) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      apply mul_right_cancel₀ h2.ne'
      push_cast
      linarith
    have h4 : 2 * (n - k) = 1 := by exact_mod_cast h3
    omega
  intro s hs t ht
  exact le_antisymm (not_lt.1 (key t ht s hs)) (not_lt.1 (key s hs t ht))

/-- A continuous argument of `z - f t` on `I`. -/
def ArgOn (β : ℝ → ℝ) (f : ℝ → ℂ) (z : ℂ) (I : Set ℝ) : Prop :=
  ContinuousOn β I ∧ ∀ t ∈ I, ArgOf (β t) (z - f t)

theorem arg_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    (x * y).arg = x.arg + y.arg := by
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  have hx0 : x ≠ 0 := fun h => by rw [h] at hx; simp at hx
  have hy0 : y ≠ 0 := fun h => by rw [h] at hy; simp at hy
  exact (Complex.arg_mul_eq_add_arg_iff hx0 hy0).2
    ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- `β` is, near the end `l`, the principal argument of `ε (z - f t)` shifted by `κ`. -/
def Normed (ε : ℂ) (κ : ℝ) (l : Filter ℝ) (f : ℝ → ℂ) (z : ℂ) (β : ℝ → ℝ) : Prop :=
  ∀ᶠ t in l, β t = κ + (ε * (z - f t)).arg

/-- A normalized argument moves with the base point. -/
theorem shift_arg {f : ℝ → ℂ} {I : Set ℝ} {l : Filter ℝ} {ε : ℂ} {κ : ℝ} {β : ℝ → ℝ} {z0 z : ℂ}
    (hf : Continuous f) (hβ : ArgOn β f z0 I) (hclose : ∀ t ∈ I, ‖z - z0‖ < ‖z0 - f t‖)
    (hl : I ∈ l) (hfar : Tendsto (fun t => (ε * (z0 - f t)).re) l atTop)
    (hN : Normed ε κ l f z0 β) :
    ArgOn (fun t => β t + (1 + (z - z0) / (z0 - f t)).arg) f z I ∧
      Normed ε κ l f z (fun t => β t + (1 + (z - z0) / (z0 - f t)).arg) := by
  have h0 : ∀ t ∈ I, z0 - f t ≠ 0 := fun t ht => (hβ.2 t ht).1
  have hre : ∀ t ∈ I, 0 < (1 + (z - z0) / (z0 - f t)).re := by
    intro t ht
    have h1 : ‖(z - z0) / (z0 - f t)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 t ht))]
      exact hclose t ht
    have h2 := (abs_le.1 (Complex.abs_re_le_norm ((z - z0) / (z0 - f t)))).1
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hprod : ∀ t ∈ I, (z0 - f t) * (1 + (z - z0) / (z0 - f t)) = z - f t := by
    intro t ht
    rw [mul_add, mul_one, mul_div_cancel₀ _ (h0 t ht)]
    ring
  refine ⟨⟨?_, fun t ht => ?_⟩, ?_⟩
  · refine hβ.1.add fun t ht => ?_
    have h1 : ContinuousWithinAt (fun s => 1 + (z - z0) / (z0 - f s)) I t :=
      continuousWithinAt_const.add (continuousWithinAt_const.div
        (continuousWithinAt_const.sub hf.continuousWithinAt) (h0 t ht))
    exact (Complex.continuousAt_arg (Or.inl (hre t ht))).comp_continuousWithinAt
      (f := fun s => 1 + (z - z0) / (z0 - f s)) h1
  · have h1 := argOf_mul (hβ.2 t ht)
      (argOf_arg (z := 1 + (z - z0) / (z0 - f t)) fun h => by
        have := hre t ht
        rw [h] at this
        simp at this)
    rwa [hprod t ht] at h1
  · filter_upwards [hN, hl, hfar.eventually_gt_atTop 0] with t ht htI hpos
    have h1 := arg_mul_of_re_pos hpos (hre t htI)
    rw [mul_assoc, hprod t htI] at h1
    rw [ht, h1, add_assoc]

/-- Two normalized arguments on a ray agree. -/
theorem normed_unique {f : ℝ → ℂ} {I : Set ℝ} {l : Filter ℝ} [l.NeBot] {ε z : ℂ} {κ : ℝ}
    {β β' : ℝ → ℝ} (hI : IsPreconnected I) (hl : I ∈ l) (h : ArgOn β f z I)
    (h' : ArgOn β' f z I) (n : Normed ε κ l f z β) (n' : Normed ε κ l f z β') :
    ∀ s ∈ I, β s = β' s := by
  intro s hs
  obtain ⟨t, ⟨ht, ht'⟩, htI⟩ := ((n.and n').and hl).exists
  have hc := const_of_int_on hI (g := fun r => β' r - β r) (h'.1.sub h.1)
    (fun r hr => argOf_sub (h.2 r hr) (h'.2 r hr)) s hs t htI
  simp only [ht, ht', sub_self] at hc
  linarith

/-! ## The two rays meeting at a pin -/

theorem isClosed_image_line {f : ℝ → ℂ} (hf : ProperLine f) {I : Set ℝ} (hI : IsClosed I) :
    IsClosed (f '' I) := by
  have h : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded, IsOrderBornology.cobounded_eq, tendsto_sup]
    constructor
    · refine tendsto_atTop_mono (fun t => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) ?_
      exact tendsto_neg_atBot_atTop.comp hf.lo
    · exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hf.hi
  exact h.isClosedMap I hI

/-- Normalized arguments of the two lines which agree at the parameters of the pin. -/
def Bal (fa fc : ℝ → ℂ) (Ia Ic : Set ℝ) (sa sc : ℝ) (l : Filter ℝ) (ε : ℂ) (κ : ℝ) (z : ℂ) :
    Prop :=
  ∃ βa βc, ArgOn βa fa z Ia ∧ ArgOn βc fc z Ic ∧ Normed ε κ l fa z βa ∧
    Normed ε κ l fc z βc ∧ βa sa = βc sc

section Balance
variable {fa fc : ℝ → ℂ} {Ia Ic : Set ℝ} {sa sc : ℝ} {l : Filter ℝ} {ε : ℂ} {κ : ℝ}

theorem bal_move (ha : Continuous fa) (hc : Continuous fc)
    (hsa : sa ∈ Ia) (hsc : sc ∈ Ic) (hpin : fa sa = fc sc) (hla : Ia ∈ l) (hlc : Ic ∈ l)
    (hfa : ∀ z : ℂ, Tendsto (fun t => (ε * (z - fa t)).re) l atTop)
    (hfc : ∀ z : ℂ, Tendsto (fun t => (ε * (z - fc t)).re) l atTop) {z0 z : ℂ}
    (ca : ∀ t ∈ Ia, ‖z - z0‖ < ‖z0 - fa t‖) (cc : ∀ t ∈ Ic, ‖z - z0‖ < ‖z0 - fc t‖)
    (h : Bal fa fc Ia Ic sa sc l ε κ z0) : Bal fa fc Ia Ic sa sc l ε κ z := by
  obtain ⟨βa, βc, A, C, na, nc, e⟩ := h
  obtain ⟨A', na'⟩ := shift_arg ha A ca hla (hfa z0) na
  obtain ⟨C', nc'⟩ := shift_arg hc C cc hlc (hfc z0) nc
  refine ⟨_, _, A', C', na', nc', ?_⟩
  simp only [e, hpin]

theorem bal_connected (ha : ProperLine fa) (hc : ProperLine fc) (hIa : IsClosed Ia)
    (hIc : IsClosed Ic)
    (hsa : sa ∈ Ia) (hsc : sc ∈ Ic) (hpin : fa sa = fc sc) (hla : Ia ∈ l) (hlc : Ic ∈ l)
    (hfa : ∀ z : ℂ, Tendsto (fun t => (ε * (z - fa t)).re) l atTop)
    (hfc : ∀ z : ℂ, Tendsto (fun t => (ε * (z - fc t)).re) l atTop) {S : Set ℂ}
    (hS : IsPreconnected S) (hoff : S ⊆ (fa '' Ia ∪ fc '' Ic)ᶜ) {z0 z1 : ℂ} (h0 : z0 ∈ S)
    (h1 : z1 ∈ S) (h : Bal fa fc Ia Ic sa sc l ε κ z0) : Bal fa fc Ia Ic sa sc l ε κ z1 := by
  classical
  set C := fa '' Ia ∪ fc '' Ic with hC
  have hCcl : IsClosed C := (isClosed_image_line ha hIa).union (isClosed_image_line hc hIc)
  have hCne : C.Nonempty := ⟨fa sa, Or.inl (mem_image_of_mem _ hsa)⟩
  have loc : ∀ z ∈ Cᶜ, ∀ᶠ y in 𝓝 z,
      (Bal fa fc Ia Ic sa sc l ε κ y ↔ Bal fa fc Ia Ic sa sc l ε κ z) := by
    intro z hz
    have hd : 0 < infDist z C := (hCcl.notMem_iff_infDist_pos hCne).1 hz
    filter_upwards [Metric.ball_mem_nhds z (half_pos hd)] with y hy
    have hyz : ‖y - z‖ < infDist z C / 2 := by rwa [← dist_eq_norm]
    have far : ∀ q ∈ C, infDist z C ≤ ‖z - q‖ := fun q hq => by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hq
    have far' : ∀ q ∈ C, infDist z C / 2 ≤ ‖y - q‖ := fun q hq => by
      have h1 := far q hq
      have h2 : ‖z - q‖ ≤ ‖z - y‖ + ‖y - q‖ := norm_sub_le_norm_sub_add_norm_sub z y q
      rw [norm_sub_rev z y] at h2
      linarith
    constructor
    · intro hb
      refine bal_move ha.cont hc.cont hsa hsc hpin hla hlc hfa hfc (fun t ht => ?_)
        (fun t ht => ?_) hb
      · rw [norm_sub_rev]; exact hyz.trans_le (far' _ (Or.inl (mem_image_of_mem _ ht)))
      · rw [norm_sub_rev]; exact hyz.trans_le (far' _ (Or.inr (mem_image_of_mem _ ht)))
    · intro hb
      refine bal_move ha.cont hc.cont hsa hsc hpin hla hlc hfa hfc (fun t ht => ?_)
        (fun t ht => ?_) hb
      · exact hyz.trans_le ((half_le_self hd.le).trans (far _ (Or.inl (mem_image_of_mem _ ht))))
      · exact hyz.trans_le ((half_le_self hd.le).trans (far _ (Or.inr (mem_image_of_mem _ ht))))
  let F : ℂ → Bool := fun z => decide (Bal fa fc Ia Ic sa sc l ε κ z)
  have hF : ContinuousOn F S := by
    intro z hz
    refine (continuousAt_const (y := F z)).congr ?_ |>.continuousWithinAt
    filter_upwards [loc z (hoff hz)] with y hy
    exact (decide_eq_decide.2 hy).symm
  have := hS.constant hF h0 h1
  exact (decide_eq_decide.1 this).1 h

/-- A point far out, beyond the real parts of both rays, balances. -/
theorem bal_of_re_pos (ha : Continuous fa) (hc : Continuous fc) (hpin : fa sa = fc sc)
    {z : ℂ} (hε0 : ε ≠ 0) (hε : ArgOf κ ε⁻¹) (hla : Ia ∈ l) (hlc : Ic ∈ l)
    (hεa : ∀ t ∈ Ia, 0 < (ε * (z - fa t)).re)
    (hεc : ∀ t ∈ Ic, 0 < (ε * (z - fc t)).re) : Bal fa fc Ia Ic sa sc l ε κ z := by
  have key : ∀ (f : ℝ → ℂ) (I : Set ℝ), Continuous f → (∀ t ∈ I, 0 < (ε * (z - f t)).re) →
      ArgOn (fun t => κ + (ε * (z - f t)).arg) f z I := by
    intro f I hf hp
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · refine continuousWithinAt_const.add ?_
      exact (Complex.continuousAt_arg (Or.inl (hp t ht))).comp_continuousWithinAt
        (f := fun s => (ε : ℂ) * (z - f s))
        (continuous_const.mul (continuous_const.sub hf)).continuousWithinAt
    · have h0 : ε * (z - f t) ≠ 0 := fun h => by
        have := hp t ht
        rw [h] at this
        simp at this
      have h1 := argOf_mul hε (argOf_arg h0)
      rwa [← mul_assoc, inv_mul_cancel₀ hε0, one_mul] at h1
  exact ⟨_, _, key fa Ia ha hεa, key fc Ic hc hεc, Eventually.of_forall fun _ => rfl,
    Eventually.of_forall fun _ => rfl, by simp only [hpin]⟩

end Balance

/-! ## The region off both rays -/

theorem far_mem_upSet {f : ℝ → ℂ} (hf : ProperLine f) (R : ℝ) :
    ∀ᶠ Y : ℝ in atTop, (R : ℂ) + (Y : ℂ) * I ∈ upSet f := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound R R
  filter_upwards [eventually_ge_atTop H] with Y hY
  refine hf.mem_upSet_of_ray fun t ht ⟨s, hs⟩ => ?_
  have hre : (f s).re = R := by rw [hs]; simp
  have him : (f s).im = Y + t := by rw [hs]; simp
  have h := (abs_lt.1 (hH s (by rw [hre]; exact ⟨le_refl _, le_refl _⟩))).2
  linarith

theorem bddAbove_re_Iic {f : ℝ → ℂ} (hf : ProperLine f) (s : ℝ) :
    ∃ M, ∀ t ∈ Iic s, (f t).re ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_le_atBot (0 : ℝ)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := T) (b := s)).exists_bound_of_continuousOn
    hf.cont.continuousOn
  refine ⟨max C 0, fun t ht => ?_⟩
  rcases le_total t T with h | h
  · exact (hT t h).trans (le_max_right _ _)
  · exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      ((hC t ⟨h, ht⟩).trans (le_max_left _ _))

theorem bddBelow_re_Ici {f : ℝ → ℂ} (hf : ProperLine f) (s : ℝ) :
    ∃ M, ∀ t ∈ Ici s, M ≤ (f t).re := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_ge_atTop (0 : ℝ)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn
    hf.cont.continuousOn
  refine ⟨min (-C) 0, fun t ht => ?_⟩
  rcases le_total T t with h | h
  · exact (min_le_right _ _).trans (hT t h)
  · exact (min_le_left _ _).trans
      (abs_le.1 ((Complex.abs_re_le_norm _).trans (hC t ⟨ht, h⟩))).1

theorem logit_between {u m : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (0 : ℝ) 1) (h : u < m) :
    logit u < logit m := logit_lt_logit hu hm h

/-- The set off the rays through which the winding numbers are transported. -/
theorem cell_bridge (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    ∃ (S : Set ℂ) (zb : ℂ), IsPreconnected S ∧
      dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ⊆ S ∧ upSet c.pos ⊆ S ∧
      (∀ z ∈ S, z ∈ range a.pos → False) ∧
      (∀ z ∈ S, z ∈ range c.pos → z = zb) ∧
      (∃ r ∈ Ioo u₁ u₂, c.pos (logit r) = zb) := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  set D := dia ⁻¹' cell a c u₁ u₂ v₁ v₂ with hD
  set r := (u₁ + u₂) / 2 with hr
  have hrI : r ∈ Ioo u₁ u₂ := ⟨by rw [hr]; linarith [e.lt], by rw [hr]; linarith [e.lt]⟩
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hrI.1, hrI.2.trans_le e.u2.2⟩
  set zb := c.pos (logit r) with hzb
  have hdz : dia zb = phi c.pos r := (phi_of_mem c.pos hr01).symm
  have hDimg : D = diaInv '' cell a c u₁ u₂ v₁ v₂ := by
    ext z
    constructor
    · exact fun hz => ⟨dia z, hz, diaInv_dia z⟩
    · rintro ⟨w, hw, rfl⟩
      change dia (diaInv w) ∈ cell a c u₁ u₂ v₁ v₂
      rwa [dia_diaInv (cell_diamond e hw)]
  have hDpre : IsPreconnected D := by
    rw [hDimg]
    exact (cell_props e hs ho).2.1.image _ (continuousOn_diaInv.mono (cell_diamond e))
  have hzbD : zb ∈ closure D := by
    have h1 : phi c.pos r ∈ closure (cell a c u₁ u₂ v₁ v₂) := by
      rw [cell_closure e hs ho]
      exact Or.inr (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hrI)))
    have hd : phi c.pos r ∈ diamond := hdz ▸ dia_mem zb
    have h2 : ContinuousWithinAt diaInv (cell a c u₁ u₂ v₁ v₂) (phi c.pos r) :=
      ((continuousOn_diaInv.continuousAt (isOpen_diamond.mem_nhds hd))).continuousWithinAt
    have h3 := h2.mem_closure_image h1
    rwa [← hDimg, ← hdz, diaInv_dia] at h3
  have hup := (hc.subset_closure_sides (mem_range_self (logit r))).1
  have hupre : IsPreconnected (upSet c.pos) := hc.sides.2.2.2.2.1
  have S1 : IsPreconnected (D ∪ {zb}) :=
    hDpre.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hzbD))
  have S2 : IsPreconnected (upSet c.pos ∪ {zb}) :=
    hupre.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hup))
  have hDsub : ∀ z ∈ D, z ∈ upSet a.pos ∧ z ∈ downSet c.pos := by
    intro z hz
    obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := cell_gap e hs ho hz
    exact ⟨dia_injective ep ▸ hp, dia_injective eq ▸ hq⟩
  have hupa : upSet c.pos ⊆ upSet a.pos := Above.up_subset ha hc (above_ac hs)
  have hzba : zb ∉ range a.pos := by
    rintro ⟨s, es⟩
    refine e.miss r hrI ⟨logistic s, Ioo_subset_Icc_self (logistic_mem s), ?_⟩
    rw [phi_logistic, es, hdz]
  refine ⟨(D ∪ {zb}) ∪ (upSet c.pos ∪ {zb}), zb,
    S1.union zb (Or.inr rfl) (Or.inr rfl) S2, fun z hz => Or.inl (Or.inl hz),
    fun z hz => Or.inr (Or.inl hz), fun z hz hza => ?_, fun z hz hzc => ?_, r, hrI, rfl⟩
  · rcases hz with (hz | hz) | (hz | hz)
    · exact notMem_of_mem_up ha (hDsub z hz).1 hza
    · exact hzba (hz ▸ hza)
    · exact notMem_of_mem_up ha (hupa hz) hza
    · exact hzba (hz ▸ hza)
  · rcases hz with (hz | hz) | (hz | hz)
    · exact (notMem_of_mem_down hc (hDsub z hz).2 hzc).elim
    · exact hz
    · exact (notMem_of_mem_up hc hz hzc).elim
    · exact hz

/-! ## Full lines -/

/-- A continuous argument of `z - f t` on the whole line, with turn number `j`. -/
structure FullArg (f : ℝ → ℂ) (z : ℂ) (j : ℤ) (β : ℝ → ℝ) : Prop where
  cont : Continuous β
  arg : ∀ t, ArgOf (β t) (z - f t)
  bot : ∀ᶠ t in atBot, β t = (z - f t).arg
  top : ∀ᶠ t in atTop, β t = π + (f t - z).arg + j * fullTurn

theorem exists_fullArg {f : ℝ → ℂ} {z : ℂ} {j : ℤ} (h : LineArg f z j) :
    ∃ β, FullArg f z j β := by
  obtain ⟨β, h1, h2, h3, h4⟩ := h
  exact ⟨β, h1, h2, h3, h4⟩

section Rays
variable {f : ℝ → ℂ} {z : ℂ} {j : ℤ} {β : ℝ → ℝ}

theorem FullArg.left (h : FullArg f z j β) (I : Set ℝ) :
    ArgOn β f z I ∧ Normed 1 0 atBot f z β := by
  refine ⟨⟨h.cont.continuousOn, fun t _ => h.arg t⟩, ?_⟩
  filter_upwards [h.bot] with t ht
  rw [ht, one_mul, zero_add]

theorem FullArg.right (h : FullArg f z j β) (I : Set ℝ) :
    ArgOn (fun t => β t + (-j : ℤ) * fullTurn) f z I ∧
      Normed (-1) π atTop f z (fun t => β t + (-j : ℤ) * fullTurn) := by
  refine ⟨⟨(h.cont.add continuous_const).continuousOn,
    fun t _ => argOf_periodic (h.arg t) (-j)⟩, ?_⟩
  filter_upwards [h.top] with t ht
  rw [ht, neg_one_mul, neg_sub]
  push_cast
  ring

end Rays

theorem tendsto_re_left {f : ℝ → ℂ} (hf : ProperLine f) (z : ℂ) :
    Tendsto (fun t => ((1 : ℂ) * (z - f t)).re) atBot atTop := by
  have h := tendsto_atTop_add_const_left atBot z.re (tendsto_neg_atBot_atTop.comp hf.lo)
  refine h.congr fun t => ?_
  simp [sub_eq_add_neg]

theorem tendsto_re_right {f : ℝ → ℂ} (hf : ProperLine f) (z : ℂ) :
    Tendsto (fun t => ((-1 : ℂ) * (z - f t)).re) atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (-z.re) hf.hi
  refine h.congr fun t => ?_
  simp [sub_eq_add_neg]

/-- The balance at the left pin. -/
theorem cell_left (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c)
    {w : ℂ} (hw : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ∨ w ∈ upSet c.pos) {s r : ℝ}
    (hr : ∃ u ∈ Ioo (0 : ℝ) 1, u = u₁ ∧ logit u = r) (hpin : a.pos s = c.pos r)
    {βa βc : ℝ → ℝ} {ja jc : ℤ} (A : FullArg a.pos w ja βa) (C : FullArg c.pos w jc βc) :
    βa s = βc r := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨S, zb, hS, hDS, hupS, hSa, hSc, q, hq, hqz⟩ := cell_bridge e hs ho
  obtain ⟨u, hu, hu1, hur⟩ := hr
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hq.1, hq.2.trans_le e.u2.2⟩
  have hrq : r < logit q := hur ▸ logit_between hu hq01 (hu1 ▸ hq.1)
  have hoff : S ⊆ (a.pos '' Iic s ∪ c.pos '' Iic r)ᶜ := by
    rintro z hz (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hSa _ hz (mem_range_self t)
    · have h1 := hSc _ hz (mem_range_self t)
      rw [← hqz] at h1
      exact (hc.inj h1 ▸ (mem_Iic.1 ht)).not_gt hrq
  obtain ⟨Ma, hMa⟩ := bddAbove_re_Iic ha s
  obtain ⟨Mc, hMc⟩ := bddAbove_re_Iic hc r
  set R := max Ma Mc + 1 with hR
  obtain ⟨Y, hY⟩ := (far_mem_upSet hc R).exists
  set z0 : ℂ := (R : ℂ) + (Y : ℂ) * I with hz0
  have hz0re : z0.re = R := by simp [hz0]
  have far : Bal a.pos c.pos (Iic s) (Iic r) s r atBot 1 0 z0 := by
    refine bal_of_re_pos ha.cont hc.cont hpin one_ne_zero ?_ (Iic_mem_atBot s) (Iic_mem_atBot r)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [inv_one]
      simpa using argOf_arg (one_ne_zero (α := ℂ))
    · rw [one_mul, sub_re, hz0re]
      linarith [hMa t ht, le_max_left Ma Mc]
    · rw [one_mul, sub_re, hz0re]
      linarith [hMc t ht, le_max_right Ma Mc]
  have hwS : w ∈ S := hw.elim (fun h => hDS h) (fun h => hupS h)
  obtain ⟨γa, γc, A', C', na, nc, eq⟩ := bal_connected ha hc isClosed_Iic isClosed_Iic
    self_mem_Iic self_mem_Iic hpin (Iic_mem_atBot s) (Iic_mem_atBot r) (tendsto_re_left ha)
    (tendsto_re_left hc) hS hoff (hupS hY) hwS far
  obtain ⟨A1, A2⟩ := A.left (Iic s)
  obtain ⟨C1, C2⟩ := C.left (Iic r)
  rw [← normed_unique isPreconnected_Iic (Iic_mem_atBot s) A' A1 na A2 s self_mem_Iic,
    ← normed_unique isPreconnected_Iic (Iic_mem_atBot r) C' C1 nc C2 r self_mem_Iic]
  exact eq

/-- The balance at the right pin. -/
theorem cell_right (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c)
    {w : ℂ} (hw : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ∨ w ∈ upSet c.pos) {s r : ℝ}
    (hr : ∃ u ∈ Ioo (0 : ℝ) 1, u = u₂ ∧ logit u = r) (hpin : a.pos s = c.pos r)
    {βa βc : ℝ → ℝ} {ja jc : ℤ} (A : FullArg a.pos w ja βa) (C : FullArg c.pos w jc βc) :
    βa s + (-ja : ℤ) * fullTurn = βc r + (-jc : ℤ) * fullTurn := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨S, zb, hS, hDS, hupS, hSa, hSc, q, hq, hqz⟩ := cell_bridge e hs ho
  obtain ⟨u, hu, hu2, hur⟩ := hr
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hq.1, hq.2.trans_le e.u2.2⟩
  have hqr : logit q < r := hur ▸ logit_between hq01 hu (hu2 ▸ hq.2)
  have hoff : S ⊆ (a.pos '' Ici s ∪ c.pos '' Ici r)ᶜ := by
    rintro z hz (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hSa _ hz (mem_range_self t)
    · have h1 := hSc _ hz (mem_range_self t)
      rw [← hqz] at h1
      exact (hc.inj h1 ▸ (mem_Ici.1 ht)).not_gt hqr
  obtain ⟨Ma, hMa⟩ := bddBelow_re_Ici ha s
  obtain ⟨Mc, hMc⟩ := bddBelow_re_Ici hc r
  set R := min Ma Mc - 1 with hR
  obtain ⟨Y, hY⟩ := (far_mem_upSet hc R).exists
  set z0 : ℂ := (R : ℂ) + (Y : ℂ) * I with hz0
  have hz0re : z0.re = R := by simp [hz0]
  have far : Bal a.pos c.pos (Ici s) (Ici r) s r atTop (-1) π z0 := by
    refine bal_of_re_pos ha.cont hc.cont hpin (neg_ne_zero.2 one_ne_zero) ?_ (Ici_mem_atTop s)
      (Ici_mem_atTop r) (fun t ht => ?_) (fun t ht => ?_)
    · have h := argOf_arg (show (-1 : ℂ) ≠ 0 by norm_num)
      rw [Complex.arg_neg_one] at h
      rwa [inv_neg_one]
    · rw [neg_one_mul, neg_sub, sub_re, hz0re]
      linarith [hMa t ht, min_le_left Ma Mc]
    · rw [neg_one_mul, neg_sub, sub_re, hz0re]
      linarith [hMc t ht, min_le_right Ma Mc]
  have hwS : w ∈ S := hw.elim (fun h => hDS h) (fun h => hupS h)
  obtain ⟨γa, γc, A', C', na, nc, eq⟩ := bal_connected ha hc isClosed_Ici isClosed_Ici
    self_mem_Ici self_mem_Ici hpin (Ici_mem_atTop s) (Ici_mem_atTop r) (tendsto_re_right ha)
    (tendsto_re_right hc) hS hoff (hupS hY) hwS far
  obtain ⟨A1, A2⟩ := A.right (Ici s)
  obtain ⟨C1, C2⟩ := C.right (Ici r)
  rw [← normed_unique isPreconnected_Ici (Ici_mem_atTop s) A' A1 na A2 s self_mem_Ici,
    ← normed_unique isPreconnected_Ici (Ici_mem_atTop r) C' C1 nc C2 r self_mem_Ici]
  exact eq

/-! ## The argument of the pin ratio along a line -/

theorem tendsto_arg_diff {ι : Type*} {l : Filter ι} {g : ι → ℂ} (w v : ℂ)
    (hg : Tendsto (fun x => (g x).re) l atTop) :
    Tendsto (fun x => (g x + w).arg - (g x + v).arg) l (𝓝 0) := by
  have h1 : Tendsto (fun x => (g x + w) / (g x + v)) l (𝓝 1) := by
    have hc : Tendsto g l (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun x => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hg
    have := tendsto_ratio_one (-w) (-v) hc
    simpa only [sub_neg_eq_add] using this
  have h2 : Tendsto (fun x => ((g x + w) / (g x + v)).arg) l (𝓝 0) := by
    have h := (Complex.continuousAt_arg (x := 1) (Or.inl (by simp))).tendsto.comp h1
    rwa [Complex.arg_one] at h
  refine h2.congr' ?_
  have hp : ∀ u : ℂ, ∀ᶠ x in l, 0 < (g x + u).re := fun u => by
    filter_upwards [hg.eventually_gt_atTop (-u.re)] with x hx
    rw [add_re]; linarith
  filter_upwards [hp w, hp v, h1.eventually (isOpen_lt continuous_const
    Complex.continuous_re |>.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp))] with x hw hv hr
  have h0 : g x + v ≠ 0 := fun h => by rw [h] at hv; simp at hv
  have h3 := arg_mul_of_re_pos hv hr
  rw [mul_div_cancel₀ _ h0] at h3
  linarith

/-- The argument of the pin ratio along one line, in the disk parameter. -/
theorem exists_ratioArg {f : ℝ → ℂ} (hf : ProperLine f) {w v : ℂ} {jw jv : ℤ}
    {βw βv : ℝ → ℝ} (W : FullArg f w jw βw) (V : FullArg f v jv βv) :
    ∃ β : ℝ → ℝ, ContinuousOn β (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ArgOf (β t) (cellR w v (phi f t))) ∧ β 0 = 0 ∧
      β 1 = (jw - jv : ℤ) * fullTurn ∧ ∀ t ∈ Ioo (0 : ℝ) 1, β t = βw (logit t) - βv (logit t) := by
  classical
  set L : ℝ := (jw - jv : ℤ) * fullTurn with hL
  set β : ℝ → ℝ := fun t =>
    if t ≤ 0 then 0 else if 1 ≤ t then L else βw (logit t) - βv (logit t) with hβ
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, β t = βw (logit t) - βv (logit t) := fun t ht => by
    rw [hβ]; simp [not_le.2 ht.1, not_le.2 ht.2]
  have h0 : β 0 = 0 := by simp [hβ]
  have h1 : β 1 = L := by
    rw [hβ]; simp [not_le.2 (zero_lt_one (α := ℝ))]
  have hbot : Tendsto (fun s => βw s - βv s) atBot (𝓝 0) := by
    have hre : Tendsto (fun s => (-f s).re) atBot atTop := tendsto_neg_atBot_atTop.comp hf.lo
    refine (tendsto_arg_diff w v hre).congr' ?_
    filter_upwards [W.bot, V.bot] with s hs hs'
    rw [hs, hs', neg_add_eq_sub, neg_add_eq_sub]
  have htop : Tendsto (fun s => βw s - βv s) atTop (𝓝 L) := by
    have h := (tendsto_arg_diff (-w) (-v) hf.hi).add_const L
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [W.top, V.top] with s hs hs'
    rw [hs, hs', ← sub_eq_add_neg, ← sub_eq_add_neg, hL]
    push_cast
    ring
  have hIoo : ContinuousOn β (Ioo 0 1) := by
    have h : ContinuousOn (fun t => βw (logit t) - βv (logit t)) (Ioo 0 1) :=
      (W.cont.comp_continuousOn continuousOn_logit).sub
        (V.cont.comp_continuousOn continuousOn_logit)
    exact h.congr hmid
  have lim0 : ContinuousWithinAt β (Ioo 0 1) 0 := by
    change Tendsto β (𝓝[Ioo 0 1] 0) (𝓝 (β 0))
    rw [h0]
    refine ((hbot.comp tendsto_logit_zero).mono_left
      (nhdsWithin_mono _ Ioo_subset_Ioi_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hmid t ht).symm
  have lim1 : ContinuousWithinAt β (Ioo 0 1) 1 := by
    change Tendsto β (𝓝[Ioo 0 1] 1) (𝓝 (β 1))
    rw [h1]
    refine ((htop.comp tendsto_logit_one).mono_left
      (nhdsWithin_mono _ Ioo_subset_Iio_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hmid t ht).symm
  have hcont : ContinuousOn β (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h
      refine (continuousWithinAt_insert_self.2 lim0).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with s hs hs1
      rcases hs.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hs1⟩
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'
      refine (continuousWithinAt_insert_self.2 lim1).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with s hs hs0
      rcases hs.2.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hs0, h⟩
    · exact (hIoo.continuousAt (Ioo_mem_nhds h h')).continuousWithinAt
  refine ⟨β, hcont, fun t ht => ?_, h0, h1, hmid⟩
  rcases phi_cases f ht with ⟨rfl, p⟩ | ⟨rfl, p⟩ | ⟨hm, p⟩
  · rw [p, cellR_of_notMem _ _ neg_one_notMem_diamond, h0]
    simpa using argOf_arg (one_ne_zero (α := ℂ))
  · rw [p, cellR_of_notMem _ _ one_notMem_diamond, h1, hL]
    have h := argOf_periodic (argOf_arg (one_ne_zero (α := ℂ))) (jw - jv)
    rwa [Complex.arg_one, zero_add] at h
  · rw [p, cellR_dia, hmid t hm]
    set s := logit t
    have hw := W.arg s
    have hv := V.arg s
    have hinv : ArgOf (-βv s) (v - f s)⁻¹ := by
      refine ⟨inv_ne_zero hv.1, ?_⟩
      have e : cis (-βv s) = (cis (βv s))⁻¹ := by
        unfold cis
        rw [← Complex.exp_neg]
        push_cast
        ring_nf
      rw [norm_inv, e, Complex.ofReal_inv, ← mul_inv, ← hv.2]
    have h := argOf_mul hw hinv
    rw [← sub_eq_add_neg, ← div_eq_mul_inv] at h
    have e : (f s - w) / (f s - v) = (w - f s) / (v - f s) := by
      rw [← neg_sub w, ← neg_sub v, neg_div_neg_eq]
    rwa [e]

/-! ## The winding number of the cell loop -/

/-- The argument of the pin ratio turns once along `a` forwards and `c` backwards. -/
theorem cell_winding (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c)
    {w v : ℂ} (hw : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂) (hva : v ∈ upSet a.pos)
    (hvc : v ∈ upSet c.pos) :
    ∃ βA βC : ℝ → ℝ, ContinuousOn βA (Icc 0 1) ∧ ContinuousOn βC (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ArgOf (βA t) (cellR w v (phi a.pos t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ArgOf (βC t) (cellR w v (phi c.pos t))) ∧
      (βA v₂ - βA v₁) - (βC u₂ - βC u₁) = fullTurn := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  have hwa : w ∈ upSet a.pos ∧ w ∈ downSet c.pos := by
    obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := cell_gap e hs ho hw
    exact ⟨dia_injective ep ▸ hp, dia_injective eq ▸ hq⟩
  obtain ⟨βaw, Aw⟩ := exists_fullArg ((lineArg_sides ha).1 w hwa.1)
  obtain ⟨βcw, Cw⟩ := exists_fullArg ((lineArg_sides hc).2 w hwa.2)
  obtain ⟨βav, Av⟩ := exists_fullArg ((lineArg_sides ha).1 v hva)
  obtain ⟨βcv, Cv⟩ := exists_fullArg ((lineArg_sides hc).1 v hvc)
  obtain ⟨βA, cA, hA, a0, a1, am⟩ := exists_ratioArg ha Aw Av
  obtain ⟨βC, cC, hC, c0, c1, cm⟩ := exists_ratioArg hc Cw Cv
  refine ⟨βA, βC, cA, cC, hA, hC, ?_⟩
  have hvlt := e.vlt hs ho
  have pin : ∀ (p q : ℝ), p ∈ Ioo (0 : ℝ) 1 → q ∈ Ioo (0 : ℝ) 1 → phi a.pos p = phi c.pos q →
      a.pos (logit p) = c.pos (logit q) := by
    intro p q hp hq h
    rw [phi_of_mem a.pos hp, phi_of_mem c.pos hq] at h
    exact dia_injective h
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have ends : ∀ p q : ℝ, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 → phi a.pos p = phi c.pos q →
      (p = 0 ↔ q = 0) ∧ (p = 1 ↔ q = 1) := by
    intro p q hp hq h
    have val : ∀ (f : ℝ → ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        (phi f t = -1 ↔ t = 0) ∧ (phi f t = 1 ↔ t = 1) := by
      intro f t ht
      rcases phi_cases f ht with ⟨rfl, p⟩ | ⟨rfl, p⟩ | ⟨hm, p⟩ <;> rw [p]
      · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨fun h => (hne h).elim, fun h => (zero_ne_one h).elim⟩⟩
      · exact ⟨⟨fun h => (hne h.symm).elim, fun h => (one_ne_zero h).elim⟩,
          ⟨fun _ => rfl, fun _ => rfl⟩⟩
      · refine ⟨⟨fun h => ?_, fun h => (hm.1.ne' h).elim⟩,
          ⟨fun h => ?_, fun h => (hm.2.ne h).elim⟩⟩
        · exact (neg_one_notMem_diamond (h ▸ dia_mem _)).elim
        · exact (one_notMem_diamond (h ▸ dia_mem _)).elim
    constructor
    · rw [← (val a.pos p hp).1, ← (val c.pos q hq).1, h]
    · rw [← (val a.pos p hp).2, ← (val c.pos q hq).2, h]
  have left : βA v₁ = βC u₁ := by
    obtain ⟨z0, -⟩ := ends v₁ u₁ e.v1 e.u1 e.e1
    rcases e.v1.1.eq_or_lt with h | h
    · rw [← h, z0.1 h.symm, a0, c0]
    have hv1 : v₁ ∈ Ioo (0 : ℝ) 1 := ⟨h, hvlt.trans_le e.v2.2⟩
    have hu1 : u₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne e.u1.1 fun h' => h.ne' (z0.2 h'.symm), e.lt.trans_le e.u2.2⟩
    have hp := pin _ _ hv1 hu1 e.e1
    have h1 := cell_left e hs ho (Or.inl hw) ⟨u₁, hu1, rfl, rfl⟩ hp Aw Cw
    have h2 := cell_left e hs ho (Or.inr hvc) ⟨u₁, hu1, rfl, rfl⟩ hp Av Cv
    rw [am _ hv1, cm _ hu1, h1, h2]
  have right : βA v₂ = βC u₂ + fullTurn := by
    obtain ⟨-, z1⟩ := ends v₂ u₂ e.v2 e.u2 e.e2
    rcases e.v2.2.eq_or_lt with h | h
    · rw [h, z1.1 h, a1, c1]
      push_cast
      ring
    have hv2 : v₂ ∈ Ioo (0 : ℝ) 1 := ⟨e.v1.1.trans_lt hvlt, h⟩
    have hu2 : u₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨e.u1.1.trans_lt e.lt, lt_of_le_of_ne e.u2.2 fun h' => h.ne (z1.2 h')⟩
    have hp := pin _ _ hv2 hu2 e.e2
    have h1 := cell_right e hs ho (Or.inl hw) ⟨u₂, hu2, rfl, rfl⟩ hp Aw Cw
    have h2 := cell_right e hs ho (Or.inr hvc) ⟨u₂, hu2, rfl, rfl⟩ hp Av Cv
    push_cast at h1 h2
    rw [am _ hv2, cm _ hu2]
    linarith
  rw [left, right]
  ring

/-! ## Orientation -/

theorem argOf_exp (z : ℂ) : ArgOf z.im (Complex.exp z) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  unfold cis
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem continuousOn_invFunOn_line {f : ℝ → ℂ} {s : Set ℝ} (hs : IsCompact s)
    (hc : ContinuousOn f s) (hi : InjOn f s) :
    ContinuousOn (Function.invFunOn f s) (f '' s) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (t ∩ s),
    ((hs.inter_left ht).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
    exact ⟨mem_image_of_mem _ ⟨hy, hx⟩, mem_image_of_mem _ hx⟩
  · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, h2⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hx], h2⟩

theorem cis_two_pi_add (t : ℝ) : cis (t + 2 * π) = cis t := by
  unfold cis
  rw [show ((t + 2 * π : ℝ) : ℂ) * I = t * I + 2 * π * I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- The counterclockwise arc from the left pin to the right pin is carried into the wall `a`. -/
theorem cell_orient (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c)
    {u v : ℂ} {h σ : ℂ → ℂ} (P : CellParam a c u₁ u₂ v₁ v₂ u v h σ) {θp θq : ℝ}
    (hpq : θp < θq) (hq : θq < θp + 2 * π) (hx : h (cis θp) = phi a.pos v₁)
    (hy : h (cis θq) = phi a.pos v₂) :
    ∀ θ ∈ Ioo θp θq, h (cis θ) ∈ phi a.pos '' Ioo v₁ v₂ := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  have hvlt := e.vlt hs ho
  have I01a : Icc v₁ v₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.v1.1 e.v2.2
  have I01c : Icc u₁ u₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.u1.1 e.u2.2
  set x := phi a.pos v₁ with hxd
  set y := phi a.pos v₂ with hyd
  set ΩA := phi a.pos '' Ioo v₁ v₂ with hΩA
  set ΩC := phi c.pos '' Ioo u₁ u₂ with hΩC
  have hcis : ∀ θ : ℝ, cis θ ∈ closedBall (0 : ℂ) 1 ∧ cis θ ∉ Metric.ball (0 : ℂ) 1 := by
    intro θ
    have : ‖cis θ‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I θ
    rw [mem_closedBall_zero_iff, mem_ball_zero_iff, this]
    exact ⟨le_rfl, lt_irrefl _⟩
  have hcisc : Continuous cis := by unfold cis; fun_prop
  have hcont : Continuous fun θ => h (cis θ) :=
    P.cont.comp_continuous hcisc fun θ => (hcis θ).1
  have cisinj : ∀ s t : ℝ, |s - t| < 2 * π → cis s = cis t → s = t := by
    intro s t hst hcs
    unfold cis at hcs
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcs
    have h1 := congrArg Complex.im hk
    simp at h1
    have h2 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [show (k : ℝ) * (2 * π) = s - t by linarith]
    have h3 : |k| < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
    have h4 : k = 0 := Int.abs_lt_one_iff.1 h3
    rw [h4] at h1
    simpa using h1
  have heq : ∀ s t : ℝ, |s - t| < 2 * π → h (cis s) = h (cis t) → s = t := fun s t hst hh =>
    cisinj s t hst (P.inj (hcis s).1 (hcis t).1 hh)
  have honloop : ∀ θ : ℝ, h (cis θ) ∈ loop a c u₁ u₂ v₁ v₂ := by
    intro θ
    have h1 : h (cis θ) ∈ h '' closedBall 0 1 := mem_image_of_mem _ (hcis θ).1
    rw [P.image_closed] at h1
    refine h1.resolve_left fun h2 => ?_
    rw [← P.image_open] at h2
    obtain ⟨z, hz, ez⟩ := h2
    have := P.inj (ball_subset_closedBall hz) (hcis θ).1 ez
    exact (hcis θ).2 (this ▸ hz)
  have split : ∀ z ∈ loop a c u₁ u₂ v₁ v₂, z ≠ x → z ≠ y → z ∈ ΩA ∨ z ∈ ΩC := by
    rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) hzx hzy
    · exact Or.inl ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => hzx (by rw [hxd, h]),
        lt_of_le_of_ne hr.2 fun h => hzy (by rw [hyd, h])⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => hzx (by rw [hxd, e.e1, h]),
        lt_of_le_of_ne hr.2 fun h => hzy (by rw [hyd, e.e2, h])⟩, rfl⟩
  -- the two open arcs are separated
  have clA : closure ΩA ⊆ phi a.pos '' Icc v₁ v₂ :=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn (continuous_phi ha).continuousOn).isClosed
  have clC : closure ΩC ⊆ phi c.pos '' Icc u₁ u₂ :=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn (continuous_phi hc).continuousOn).isClosed
  have sepA : ∀ z ∈ ΩA, z ∉ closure ΩC := by
    rintro z ⟨r, hr, rfl⟩ h
    exact e.mid_a hs ho hr (image_mono I01c (clC h))
  have sepC : ∀ z ∈ ΩC, z ∉ closure ΩA := by
    rintro z ⟨r, hr, rfl⟩ h
    obtain ⟨s, hs', es⟩ := clA h
    exact e.miss r hr ⟨s, I01a hs', es⟩
  have dich : ∀ K : Set ℂ, IsPreconnected K → K ⊆ ΩA ∪ ΩC → K ⊆ ΩA ∨ K ⊆ ΩC := by
    intro K hK hsub
    by_cases h1 : K ⊆ ΩA
    · exact Or.inl h1
    by_cases h2 : K ⊆ ΩC
    · exact Or.inr h2
    exfalso
    obtain ⟨z, hz, hzn⟩ := not_subset.1 h1
    obtain ⟨z', hz', hzn'⟩ := not_subset.1 h2
    obtain ⟨p, hpK, hpU, hpV⟩ := hK (closure ΩC)ᶜ (closure ΩA)ᶜ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl
      (fun p hp => (hsub hp).imp (sepA p) (sepC p))
      ⟨z', hz', sepA z' ((hsub hz').resolve_right hzn')⟩
      ⟨z, hz, sepC z ((hsub hz).resolve_left hzn)⟩
    rcases hsub hpK with h | h
    · exact hpV (subset_closure h)
    · exact hpU (subset_closure h)
  set F : ℝ → ℂ := fun θ => h (cis θ) with hF
  have hFp : F θp = x := hx
  have hFq : F θq = y := hy
  have hFp' : F (θp + 2 * π) = x := by
    show h (cis (θp + 2 * π)) = x
    rw [cis_two_pi_add]; exact hx
  have hFne : ∀ s t : ℝ, |s - t| < 2 * π → s ≠ t → F s ≠ F t := fun s t hst hne hh =>
    hne (heq s t hst hh)
  have K1sub : F '' Ioo θp θq ⊆ ΩA ∪ ΩC := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine split _ (honloop θ) (hFp ▸ ?_) (hFq ▸ ?_)
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.1.ne'
      · linarith [hθ.1, Real.two_pi_pos]
      · linarith [hθ.2]
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.2.ne
      · linarith [hθ.1]
      · linarith [hθ.2, Real.two_pi_pos]
  have K2sub : F '' Ioo θq (θp + 2 * π) ⊆ ΩA ∪ ΩC := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine split _ (honloop θ) (hFp' ▸ ?_) (hFq ▸ ?_)
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.2.ne
      · linarith [hθ.1]
      · linarith [hθ.2, Real.two_pi_pos]
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.1.ne'
      · linarith [hθ.1, Real.two_pi_pos]
      · linarith [hθ.2]
  have K1pre : IsPreconnected (F '' Ioo θp θq) := isPreconnected_Ioo.image _ hcont.continuousOn
  have K2pre : IsPreconnected (F '' Ioo θq (θp + 2 * π)) :=
    isPreconnected_Ioo.image _ hcont.continuousOn
  intro θ hθ
  have hmem : F θ ∈ F '' Ioo θp θq := mem_image_of_mem _ hθ
  rcases dich _ K1pre K1sub with H | H1
  · exact H hmem
  exfalso
  have H2 : F '' Ioo θq (θp + 2 * π) ⊆ ΩA := by
    set r := (v₁ + v₂) / 2 with hr
    have hrI : r ∈ Ioo v₁ v₂ := ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩
    have hrA : phi a.pos r ∈ ΩA := mem_image_of_mem _ hrI
    have hr01 : r ∈ Icc (0 : ℝ) 1 := I01a (Ioo_subset_Icc_self hrI)
    have hrloop : phi a.pos r ∈ loop a c u₁ u₂ v₁ v₂ :=
      Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hrI))
    have hrim : phi a.pos r ∈ h '' closedBall 0 1 := by
      rw [P.image_closed]; exact Or.inr hrloop
    obtain ⟨ζ, hζ, eζ⟩ := hrim
    have hζ1 : ‖ζ‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_)
      have h1 : phi a.pos r ∈ cell a c u₁ u₂ v₁ v₂ := by
        rw [← P.image_open]
        exact ⟨ζ, mem_ball_zero_iff.2 hlt, eζ⟩
      obtain ⟨hopen, -, -, -, hfr⟩ := cell_props e hs ho
      rw [← hfr, hopen.frontier_eq] at hrloop
      exact hrloop.2 h1
    have hcarg : cis ζ.arg = ζ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rwa [hζ1, Complex.ofReal_one, one_mul] at this
    set t := toIcoMod Real.two_pi_pos θp ζ.arg with ht
    have htI : t ∈ Ico θp (θp + 2 * π) := toIcoMod_mem_Ico _ _ _
    have hct : cis t = ζ := by
      rw [← hcarg, ht, toIcoMod]
      unfold cis
      rw [show ((ζ.arg - toIcoDiv Real.two_pi_pos θp ζ.arg • (2 * π) : ℝ) : ℂ) * I =
          (ζ.arg : ℂ) * I - (toIcoDiv Real.two_pi_pos θp ζ.arg : ℂ) * (2 * π * I) by
        push_cast [zsmul_eq_mul]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hFt : F t = phi a.pos r := by
      show h (cis t) = _
      rw [hct]; exact eζ
    have htp : t ≠ θp := fun h' => by
      rw [h', hFp, hxd] at hFt
      exact hrI.1.ne (injOn_phi ha e.v1 hr01 hFt)
    have htq : t ≠ θq := fun h' => by
      rw [h', hFq, hyd] at hFt
      exact hrI.2.ne' (injOn_phi ha e.v2 hr01 hFt)
    have ht2 : t ∈ Ioo θq (θp + 2 * π) := by
      refine ⟨lt_of_le_of_ne (not_lt.1 fun hlt => ?_) htq.symm, htI.2⟩
      have : F t ∈ ΩC := H1 (mem_image_of_mem _ ⟨lt_of_le_of_ne htI.1 htp.symm, hlt⟩)
      rw [hFt] at this
      exact sepA _ hrA (subset_closure this)
    rcases dich _ K2pre K2sub with H | H
    · exact H
    · have : F t ∈ ΩC := H (mem_image_of_mem _ ht2)
      rw [hFt] at this
      exact (sepA _ hrA (subset_closure this)).elim
  -- the wrong orientation contradicts the winding number
  set w : ℂ := diaInv (h 0) with hwd
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0cl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall h0ball
  have h0cell : h 0 ∈ cell a c u₁ u₂ v₁ v₂ := by
    rw [← P.image_open]; exact mem_image_of_mem _ h0ball
  have h0d : h 0 ∈ diamond := cell_diamond e h0cell
  have hdw : dia w = h 0 := dia_diaInv h0d
  have hwD : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ := by
    show dia w ∈ cell a c u₁ u₂ v₁ v₂
    rw [hdw]; exact h0cell
  have hwa : w ∈ upSet a.pos ∧ w ∈ downSet c.pos := by
    obtain ⟨⟨p, hp, ep⟩, q, hq', eq⟩ := cell_gap e hs ho hwD
    exact ⟨dia_injective ep ▸ hp, dia_injective eq ▸ hq'⟩
  obtain ⟨βA, βC, cA, cC, hA, hC, hturn⟩ := cell_winding e hs ho hwD P.va P.vc
  have huv : u ≠ v := fun h' =>
    disjoint_left.1 (disjoint_up_down ha) P.va (h' ▸ P.ua)
  have hwv : w ≠ v := fun h' =>
    disjoint_left.1 (disjoint_up_down hc) P.vc (h' ▸ hwa.2)
  have hwu : w ≠ u := fun h' =>
    disjoint_left.1 (disjoint_up_down ha) hwa.1 (h' ▸ P.ua)
  set K : ℂ := (u - v) / (w - v) with hKd
  have hK0 : K ≠ 0 := div_ne_zero (sub_ne_zero.2 huv) (sub_ne_zero.2 hwv)
  have himg : ∀ z ∈ closedBall (0 : ℂ) 1,
      h z ∈ cell a c u₁ u₂ v₁ v₂ ∨ h z ∈ loop a c u₁ u₂ v₁ v₂ := by
    intro z hz
    have : h z ∈ h '' closedBall 0 1 := mem_image_of_mem _ hz
    rwa [P.image_closed] at this
  have hne_v : ∀ z ∈ closedBall (0 : ℂ) 1, h z ∈ diamond → diaInv (h z) ≠ v := by
    intro z hz hd hv
    have hdv : dia v = h z := by rw [← hv]; exact dia_diaInv hd
    rcases himg z hz with h1 | h1
    · obtain ⟨-, q, hq', eq⟩ := cell_gap e hs ho h1
      have : v ∈ downSet c.pos := dia_injective (eq.trans hdv.symm) ▸ hq'
      exact disjoint_left.1 (disjoint_up_down hc) P.vc this
    · rcases (loop_mem_diamond_or e h1).2 hd with ⟨q, hq', eq⟩ | ⟨q, hq', eq⟩
      · exact notMem_of_mem_up ha P.va (dia_injective (eq.trans hdv.symm) ▸ hq')
      · exact notMem_of_mem_up hc P.vc (dia_injective (eq.trans hdv.symm) ▸ hq')
  have hR0 : cellR u v (h 0) = (w - u) / (w - v) := cellR_of_mem u v h0d
  have hR : ∀ z ∈ closedBall (0 : ℂ) 1,
      cellR u v (h z) - cellR u v (h 0) = K * cellR w v (h z) := by
    intro z hz
    rw [hR0, hKd]
    have h1 : w - v ≠ 0 := sub_ne_zero.2 hwv
    by_cases hd : h z ∈ diamond
    · have h2 : diaInv (h z) - v ≠ 0 := sub_ne_zero.2 (hne_v z hz hd)
      rw [cellR_of_mem u v hd, cellR_of_mem w v hd]
      field_simp
      ring
    · rw [cellR_of_notMem u v hd, cellR_of_notMem w v hd]
      field_simp
      ring
  have hσ0 : σ 0 ≠ 0 := by
    intro h'
    have h1 := P.sq 0 h0cl
    rw [h', hR0] at h1
    simp [sub_eq_zero, hwu, hwv] at h1
  have hplus : ∀ z ∈ closedBall (0 : ℂ) 1, σ z + σ 0 ≠ 0 := by
    intro z hz h'
    have e1 : σ z = -σ 0 := eq_neg_of_add_eq_zero_left h'
    have h1 := hR z hz
    rw [P.sq z hz, P.sq 0 h0cl, e1, neg_sq, sub_self] at h1
    have h2 : cellR w v (h z) = 0 := (mul_eq_zero.1 h1.symm).resolve_left hK0
    have hd : h z ∈ diamond := by
      by_contra hd
      rw [cellR_of_notMem w v hd] at h2
      exact one_ne_zero h2
    rw [cellR_of_mem w v hd, div_eq_zero_iff, sub_eq_zero, sub_eq_zero] at h2
    have h3 : h z = h 0 := by
      rcases h2 with h2 | h2
      · rw [← hdw, ← h2, dia_diaInv hd]
      · exact (hne_v z hz hd h2).elim
    have h4 := P.inj hz h0cl h3
    rw [h4] at h'
    exact hσ0 (add_self_eq_zero.1 h')
  set m : ℂ → ℂ := fun z => dslope σ 0 z * (σ z + σ 0) with hm
  have hdiff : DifferentiableAt ℂ σ 0 := P.shol.differentiableAt (isOpen_ball.mem_nhds h0ball)
  have hds : ∀ z ∈ closedBall (0 : ℂ) 1, dslope σ 0 z ≠ 0 := by
    intro z hz h'
    by_cases hz0 : z = 0
    · rw [hz0, dslope_same] at h'
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball P.shol
        (P.sinj.mono ball_subset_closedBall) h0ball h'
    · have h1 := sub_smul_dslope σ 0 z
      rw [h', smul_zero] at h1
      exact hz0 (P.sinj hz h0cl (sub_eq_zero.1 h1.symm))
  have hmc : ContinuousOn m (closedBall 0 1) :=
    ((continuousOn_dslope (closedBall_mem_nhds 0 one_pos)).2 ⟨P.scont, hdiff⟩).mul
      (P.scont.add continuousOn_const)
  obtain ⟨Lg, Lc, Le⟩ := exists_log_closedBall hmc
    (fun z hz => mul_ne_zero (hds z hz) (hplus z hz))
  have hfact : ∀ z ∈ closedBall (0 : ℂ) 1, K * cellR w v (h z) = z * m z := by
    intro z hz
    rw [← hR z hz, P.sq z hz, P.sq 0 h0cl]
    have h1 := sub_smul_dslope σ 0 z
    rw [sub_zero, smul_eq_mul] at h1
    show _ = z * (dslope σ 0 z * (σ z + σ 0))
    rw [← mul_assoc, h1]
    ring
  set γ : ℝ → ℝ := fun θ => θ + (Lg (cis θ)).im - K.arg with hγ
  have γc : Continuous γ :=
    (continuous_id.add (Complex.continuous_im.comp
      (Lc.comp_continuous hcisc fun θ => (hcis θ).1))).sub continuous_const
  have γa : ∀ θ, ArgOf (γ θ) (cellR w v (F θ)) := by
    intro θ
    have hz := (hcis θ).1
    have e1 : cellR w v (F θ) = Complex.exp (θ * I + Lg (cis θ) - Complex.log K) := by
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hK0, Le _ hz, eq_div_iff hK0, mul_comm]
      exact hfact _ hz
    have e2 : γ θ = (θ * I + Lg (cis θ) - Complex.log K).im := by
      simp [hγ, Complex.log_im]
    rw [e1, e2]
    exact argOf_exp _
  have γturn : γ (θp + 2 * π) - γ θp = fullTurn := by
    simp only [hγ, cis_two_pi_add]
    unfold fullTurn
    ring
  -- the other continuous argument, along the two arcs
  have mapC : MapsTo F (Icc θp θq) (phi c.pos '' Icc u₁ u₂) := by
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, hFp, hxd, e.e1]; exact mem_image_of_mem _ (left_mem_Icc.2 e.lt.le)
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, hFq, hyd, e.e2]; exact mem_image_of_mem _ (right_mem_Icc.2 e.lt.le)
    exact image_mono Ioo_subset_Icc_self (H1 (mem_image_of_mem _ ⟨h1, h2⟩))
  have mapA : MapsTo F (Icc θq (θp + 2 * π)) (phi a.pos '' Icc v₁ v₂) := by
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, hFq, hyd]; exact mem_image_of_mem _ (right_mem_Icc.2 hvlt.le)
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, hFp', hxd]; exact mem_image_of_mem _ (left_mem_Icc.2 hvlt.le)
    exact image_mono Ioo_subset_Icc_self (H2 (mem_image_of_mem _ ⟨h1, h2⟩))
  have injC : InjOn (phi c.pos) (Icc u₁ u₂) := (injOn_phi hc).mono I01c
  have injA : InjOn (phi a.pos) (Icc v₁ v₂) := (injOn_phi ha).mono I01a
  set U : ℝ → ℝ := fun t => Function.invFunOn (phi c.pos) (Icc u₁ u₂) (F t) with hU
  set V : ℝ → ℝ := fun t => Function.invFunOn (phi a.pos) (Icc v₁ v₂) (F t) with hV
  have Uc : ContinuousOn U (Icc θp θq) :=
    (continuousOn_invFunOn_line isCompact_Icc (continuous_phi hc).continuousOn injC).comp
      hcont.continuousOn mapC
  have Vc : ContinuousOn V (Icc θq (θp + 2 * π)) :=
    (continuousOn_invFunOn_line isCompact_Icc (continuous_phi ha).continuousOn injA).comp
      hcont.continuousOn mapA
  have Um : ∀ t ∈ Icc θp θq, U t ∈ Icc u₁ u₂ ∧ phi c.pos (U t) = F t := fun t ht =>
    ⟨Function.invFunOn_mem (mapC ht), Function.invFunOn_eq (mapC ht)⟩
  have Vm : ∀ t ∈ Icc θq (θp + 2 * π), V t ∈ Icc v₁ v₂ ∧ phi a.pos (V t) = F t := fun t ht =>
    ⟨Function.invFunOn_mem (mapA ht), Function.invFunOn_eq (mapA ht)⟩
  have I1 : θp ∈ Icc θp θq := left_mem_Icc.2 hpq.le
  have I2 : θq ∈ Icc θp θq := right_mem_Icc.2 hpq.le
  have J1 : θq ∈ Icc θq (θp + 2 * π) := left_mem_Icc.2 hq.le
  have J2 : θp + 2 * π ∈ Icc θq (θp + 2 * π) := right_mem_Icc.2 hq.le
  have Up : U θp = u₁ := injC (Um _ I1).1 (left_mem_Icc.2 e.lt.le)
    ((Um _ I1).2.trans (hFp.trans (hxd.trans e.e1)))
  have Uq : U θq = u₂ := injC (Um _ I2).1 (right_mem_Icc.2 e.lt.le)
    ((Um _ I2).2.trans (hFq.trans (hyd.trans e.e2)))
  have Vq : V θq = v₂ := injA (Vm _ J1).1 (right_mem_Icc.2 hvlt.le)
    ((Vm _ J1).2.trans (hFq.trans hyd))
  have Vp : V (θp + 2 * π) = v₁ := injA (Vm _ J2).1 (left_mem_Icc.2 hvlt.le)
    ((Vm _ J2).2.trans (hFp'.trans hxd))
  set β : ℝ → ℝ := fun t => if t ≤ θq then βC (U t) else βC u₂ + (βA (V t) - βA v₂) with hβ
  have β1 : ∀ t ∈ Icc θp θq, β t = βC (U t) := fun t ht => by rw [hβ]; exact if_pos ht.2
  have β2 : ∀ t ∈ Icc θq (θp + 2 * π), β t = βC u₂ + (βA (V t) - βA v₂) := by
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · subst h1
      rw [β1 _ I2, Uq, Vq, sub_self, add_zero]
    · rw [hβ]; exact if_neg (not_le.2 h1)
  have βc : ContinuousOn β (Icc θp (θp + 2 * π)) := by
    rw [← Icc_union_Icc_eq_Icc hpq.le hq.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (cC.comp Uc fun t ht => I01c (Um t ht).1).congr β1
    · exact (continuousOn_const.add ((cA.comp Vc fun t ht => I01a (Vm t ht).1).sub
        continuousOn_const)).congr β2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, βC u₂ - βA v₂ = k * fullTurn := by
    have h1 := hA v₂ e.v2
    have h2 := hC u₂ e.u2
    rw [← e.e2] at h2
    exact argOf_sub h1 h2
  have βa : ∀ t ∈ Icc θp (θp + 2 * π), ArgOf (β t) (cellR w v (F t)) := by
    intro t ht
    rcases le_total t θq with h1 | h1
    · have ht1 : t ∈ Icc θp θq := ⟨ht.1, h1⟩
      rw [β1 t ht1, ← (Um t ht1).2]
      exact hC _ (I01c (Um t ht1).1)
    · have ht2 : t ∈ Icc θq (θp + 2 * π) := ⟨h1, ht.2⟩
      rw [β2 t ht2, ← (Vm t ht2).2,
        show βC u₂ + (βA (V t) - βA v₂) = βA (V t) + k * fullTurn by rw [← hk]; ring]
      exact argOf_periodic (hA _ (I01a (Vm t ht2).1)) k
  have IJ : θp ∈ Icc θp (θp + 2 * π) := left_mem_Icc.2 (by linarith [Real.two_pi_pos])
  have IJ' : θp + 2 * π ∈ Icc θp (θp + 2 * π) := right_mem_Icc.2 (by linarith [Real.two_pi_pos])
  have hcst := const_of_int_on isPreconnected_Icc (g := fun t => β t - γ t)
    (βc.sub γc.continuousOn) (fun t ht => argOf_sub (γa t) (βa t ht)) _ IJ _ IJ'
  have βturn : β (θp + 2 * π) - β θp = -fullTurn := by
    rw [β2 _ J2, β1 _ I1, Vp, Up]
    linarith
  have : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  linarith

end IGBlueprint.Lib.N29_5
