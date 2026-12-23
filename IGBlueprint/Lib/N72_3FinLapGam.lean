import IGBlueprint.Lib.N72_3FinLapFil
import IGBlueprint.Lib.N72_3FinLapLin

/-!
# Node 72.3: the periodic line of a wall

`Wl A a`: a simple path from `A a + 2π` through `A a` to `0` which meets its translates only there. `gam A a` is the line of the translates of the first piece
`A '' [0,a]`, run from the left to the right. `rest_down`: the remainder of the wall lies below the line. `right_down`: a disk which has a piece of the wall as its
right side lies below. `left_false`: the cut point is not on the left side of a disk.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_3Fin.Lap

open IGBlueprint.Lib.N29_1

/-- A wall and its cut. -/
structure Wl (A : ℝ → ℂ) (a : ℝ) : Prop where
  cont : ContinuousOn A (Icc 0 1)
  inj : InjOn A (Icc 0 1)
  mem : a ∈ Ioc (0 : ℝ) 1
  fin : A 0 = A a + 2 * π
  one : A 1 = 0
  im : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (A t).im
  once : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, 1 ≤ n → A t' = A t + 2 * π * n → n = 1 ∧ A t = A a

/-- The line of the translates of the first piece. -/
def gam (A : ℝ → ℂ) (a : ℝ) (t : ℝ) : ℂ := A (a * (1 - Int.fract t)) + 2 * π * ⌊t⌋

namespace Wl

variable {A : ℝ → ℂ} {a : ℝ} (W : Wl A a)
include W

theorem sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans W.mem.2⟩

theorem par (t : ℝ) : a * (1 - Int.fract t) ∈ Ioc 0 a := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  have h3 := W.mem.1
  exact ⟨by nlinarith, by nlinarith⟩

omit W in
theorem gam_eq (t : ℝ) : gam A a t = (A (a * (1 - Int.fract t)) - 2 * π * (Int.fract t : ℝ)) + 2 * π * (t : ℝ) := by
  unfold gam
  have : (t : ℂ) = ((⌊t⌋ + Int.fract t : ℝ) : ℂ) := by rw [Int.floor_add_fract]
  rw [this]; push_cast; ring

omit W in
theorem gam_int (t : ℝ) (n : ℤ) : gam A a (t + n) = gam A a t + 2 * π * n := by
  unfold gam
  rw [Int.fract_add_intCast, Int.floor_add_intCast]; push_cast; ring

/-- On the first period the line is the first piece, backwards. -/
theorem gam_on {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : gam A a t = A (a * (1 - t)) := by
  rcases ht.2.eq_or_lt with e | e
  · subst e; unfold gam; simp [W.fin]
  · unfold gam
    rw [Int.fract_eq_self.2 ⟨ht.1, e⟩, Int.floor_eq_zero_iff.2 ⟨ht.1, e⟩]; simp

theorem gam_par {u : ℝ} (hu : u ∈ Icc (0 : ℝ) a) : gam A a (1 - u / a) = A u := by
  have ha := W.mem.1
  have h1 : u / a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 ha.le, (div_le_one ha).2 hu.2⟩
  rw [W.gam_on ⟨by linarith [h1.2], by linarith [h1.1]⟩]
  congr 1; field_simp; ring

theorem cont_gam : Continuous (gam A a) := by
  have ha := W.mem.1
  have h1 : ContinuousOn (fun u : ℝ => A (a * (1 - u)) - 2 * π * (u : ℂ)) (Icc 0 1) := by
    refine ContinuousOn.sub (W.cont.comp (by fun_prop) fun u hu => W.sub ⟨?_, ?_⟩) (by fun_prop)
    · nlinarith [hu.2]
    · nlinarith [hu.1]
  have h2 : Continuous ((fun u : ℝ => A (a * (1 - u)) - 2 * π * (u : ℂ)) ∘ Int.fract) := h1.comp_fract'' (by simp [W.fin])
  have h3 : gam A a = fun t => ((fun u : ℝ => A (a * (1 - u)) - 2 * π * (u : ℂ)) ∘ Int.fract) t + 2 * π * (t : ℝ) := funext gam_eq
  rw [h3]
  exact h2.add (by fun_prop)

theorem inj_gam : Function.Injective (gam A a) := by
  have key : ∀ t t' : ℝ, gam A a t = gam A a t' → ⌊t'⌋ ≤ ⌊t⌋ := fun t t' e => by
    by_contra hn
    push Not at hn
    have h1 := W.par t
    have h2 := W.par t'
    unfold gam at e
    obtain ⟨-, h3⟩ := W.once _ (W.sub (Ioc_subset_Icc_self h2)) _ (W.sub (Ioc_subset_Icc_self h1)) (⌊t'⌋ - ⌊t⌋) (by omega) (by push_cast; linear_combination e)
    obtain ⟨h4, -⟩ := W.once _ (W.sub (Ioc_subset_Icc_self h2)) _ (W.sub (Ioc_subset_Icc_self h1)) (⌊t'⌋ - ⌊t⌋) (by omega) (by push_cast; linear_combination e)
    have h5 : (⌊t'⌋ : ℂ) = ⌊t⌋ + 1 := by exact_mod_cast (by omega : ⌊t'⌋ = ⌊t⌋ + 1)
    have h6 : A (a * (1 - Int.fract t)) = A 0 := by rw [W.fin, ← h3]; rw [h5] at e; linear_combination e
    have := W.inj (W.sub (Ioc_subset_Icc_self h1)) ⟨le_rfl, zero_le_one⟩ h6
    linarith [h1.1]
  intro t t' e
  have h1 : ⌊t⌋ = ⌊t'⌋ := (key t' t e.symm).antisymm (key t t' e)
  have h2 : A (a * (1 - Int.fract t)) = A (a * (1 - Int.fract t')) := by unfold gam at e; rw [h1] at e; exact add_right_cancel e
  have h3 := W.inj (W.sub (Ioc_subset_Icc_self (W.par t))) (W.sub (Ioc_subset_Icc_self (W.par t'))) h2
  have h4 := mul_left_cancel₀ W.mem.1.ne' h3
  rw [← Int.floor_add_fract t, ← Int.floor_add_fract t', h1]; linarith

theorem bdd : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ < M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn W.cont).isBounded.exists_norm_le
  refine ⟨|M| + 1, by positivity, fun t ht => ?_⟩
  linarith [hM _ ⟨t, ht, rfl⟩, le_abs_self M]

theorem gam_im (t : ℝ) : (gam A a t).im = (A (a * (1 - Int.fract t))).im := by
  unfold gam
  rw [show (2 * π * (⌊t⌋ : ℂ)) = ((2 * π * ⌊t⌋ : ℝ) : ℂ) by push_cast; ring, Complex.add_im, Complex.ofReal_im, add_zero]

theorem im_nonneg (t : ℝ) : 0 ≤ (gam A a t).im := by
  rw [W.gam_im]; exact W.im _ (W.sub (Ioc_subset_Icc_self (W.par t)))

theorem line : ProperLine (gam A a) := by
  obtain ⟨M, hM, h1⟩ := W.bdd
  have hp := Real.two_pi_pos
  have h2 : ∀ t, |(gam A a t).re - 2 * π * t| ≤ M + 2 * π := fun t => by
    have e : (gam A a t).re - 2 * π * t = (A (a * (1 - Int.fract t))).re - 2 * π * Int.fract t := by
      have h3 : (gam A a t).re = (A (a * (1 - Int.fract t))).re + 2 * π * ⌊t⌋ := by
        unfold gam
        rw [show (2 * π * (⌊t⌋ : ℂ)) = ((2 * π * ⌊t⌋ : ℝ) : ℂ) by push_cast; ring, Complex.add_re, Complex.ofReal_re]
      have h4 := Int.floor_add_fract t
      rw [h3]; linear_combination (2 * π) * h4
    rw [e]
    have h5 := (Complex.abs_re_le_norm _).trans (h1 _ (W.sub (Ioc_subset_Icc_self (W.par t)))).le
    have h6 := Int.fract_nonneg t
    have h7 := (Int.fract_lt_one t).le
    refine (abs_sub _ _).trans (add_le_add h5 ?_)
    rw [abs_of_nonneg (by positivity)]; nlinarith
  refine ⟨W.cont_gam, W.inj_gam, ?_, ?_⟩
  · have h3 : Tendsto (fun t : ℝ => 2 * π * t + (M + 2 * π)) atBot atBot := tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hp)
    exact tendsto_atBot_mono (fun t => by show (gam A a t).re ≤ _; linarith [(abs_le.1 (h2 t)).2]) h3
  · have h3 : Tendsto (fun t : ℝ => 2 * π * t + -(M + 2 * π)) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hp)
    exact tendsto_atTop_mono (fun t => by show _ ≤ (gam A a t).re; linarith [(abs_le.1 (h2 t)).1]) h3

theorem mem_range {z : ℂ} : z ∈ range (gam A a) ↔ ∃ u ∈ Icc (0 : ℝ) a, ∃ n : ℤ, z = A u + 2 * π * n := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, Ioc_subset_Icc_self (W.par t), ⌊t⌋, rfl⟩
  · rintro ⟨u, hu, n, rfl⟩; exact ⟨1 - u / a + n, by rw [gam_int, W.gam_par hu]⟩

theorem range_add {z : ℂ} (n : ℤ) (h : z ∈ range (gam A a)) : z + 2 * π * n ∈ range (gam A a) := by
  obtain ⟨t, rfl⟩ := h; exact ⟨t + n, gam_int t n⟩

/-! ### The lower side -/

theorem not_up {z : ℂ} (h : z ∈ closure (downSet (gam A a))) : z ∉ upSet (gam A a) := fun h1 => by
  obtain ⟨o, -, d, -⟩ := W.line.sides
  obtain ⟨w, h2, h3⟩ := mem_closure_iff.1 h _ o h1
  exact disjoint_left.1 d h2 h3

theorem down_of {z : ℂ} (h : z ∈ closure (downSet (gam A a))) (h1 : z ∉ range (gam A a)) : z ∈ downSet (gam A a) := by
  obtain ⟨-, -, -, c, -⟩ := W.line.sides
  have h2 : z ∈ upSet (gam A a) ∪ downSet (gam A a) := by rw [c]; exact h1
  exact h2.resolve_left (W.not_up h)

theorem low_sub : {z : ℂ | z.im < 0} ⊆ downSet (gam A a) := by
  obtain ⟨o1, o2, d, c, -, -, -, ⟨Y, hY⟩⟩ := W.line.sides
  refine low_pre.subset_right_of_subset_union o1 o2 d (fun z hz => ?_) ⟨((min Y (-1) : ℝ) : ℂ) * Complex.I, ?_, hY _ (min_le_left _ _)⟩
  · rw [c]; rintro ⟨t, rfl⟩; exact absurd (W.im_nonneg t) (not_le.2 hz)
  · show (((min Y (-1) : ℝ) : ℂ) * Complex.I).im < 0
    simp

theorem real_down {x : ℝ} (h : (x : ℂ) ∉ range (gam A a)) : (x : ℂ) ∈ downSet (gam A a) := W.down_of (closure_mono W.low_sub low_adh) h

theorem im_up {z : ℂ} (h : z ∈ upSet (gam A a)) : 0 < z.im := by
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · exact W.not_up (subset_closure (W.low_sub h1)) h
  · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h1])
    rw [e] at h; exact W.not_up (closure_mono W.low_sub low_adh) h

theorem rest_off {t : ℝ} (ht : t ∈ Ioc a 1) : A t ∉ range (gam A a) := fun h => by
  obtain ⟨u, hu, n, e⟩ := W.mem_range.1 h
  have h0 := W.mem.1
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨h0.le, W.mem.2⟩
  rcases lt_trichotomy n 0 with h1 | h1 | h1
  · obtain ⟨-, h2⟩ := W.once t ht1 u (W.sub hu) (-n) (by omega) (by push_cast; linear_combination -e)
    exact ht.1.ne' (W.inj ht1 ha1 h2)
  · subst h1
    have := W.inj ht1 (W.sub hu) (by rw [e]; simp)
    linarith [ht.1, hu.2]
  · obtain ⟨h2, h3⟩ := W.once u (W.sub hu) t ht1 n (by omega) e
    have : t = 0 := W.inj ht1 ⟨le_rfl, zero_le_one⟩ (by rw [e, h2, h3, W.fin]; push_cast; ring)
    linarith [ht.1]

/-- **The remainder of the wall lies below the line.** -/
theorem rest_down {t : ℝ} (ht : t ∈ Ioc a 1) : A t ∈ downSet (gam A a) := by
  obtain ⟨o1, o2, d, c, -⟩ := W.line.sides
  have h1 : IsPreconnected (A '' Ioc a 1) := isPreconnected_Ioc.image _ (W.cont.mono fun s hs => ⟨by linarith [hs.1, W.mem.1], hs.2⟩)
  have h2 : A 1 ∈ downSet (gam A a) := by
    have h3 := W.rest_off (t := 1) ⟨ht.1.trans_le ht.2, le_rfl⟩
    rw [W.one, ← Complex.ofReal_zero] at h3 ⊢
    exact W.real_down h3
  have h4 : A 1 ∈ A '' Ioc a 1 := mem_image_of_mem A ⟨ht.1.trans_le ht.2, le_rfl⟩
  refine h1.subset_right_of_subset_union o1 o2 d ?_ ⟨A 1, h4, h2⟩ (mem_image_of_mem A ht)
  rintro _ ⟨s, hs, rfl⟩; rw [c]; exact W.rest_off hs

/-! ### The disks -/

variable {Φ : ℂ → ℂ} {β : ℝ → ℝ}

omit W in
theorem H_pre : IsPreconnected QuantumZipper.H := ((convex_Ioi (0 : ℝ)).is_linear_preimage Complex.imLm.isLinear).isPreconnected

theorem side (hd : ContinuousOn Φ QuantumZipper.H) (hm : ∀ w ∈ QuantumZipper.H, Φ w ∉ range (gam A a)) :
    MapsTo Φ QuantumZipper.H (upSet (gam A a)) ∨ MapsTo Φ QuantumZipper.H (downSet (gam A a)) := by
  obtain ⟨o1, o2, d, c, -⟩ := W.line.sides
  have h1 : Φ '' QuantumZipper.H ⊆ upSet (gam A a) ∪ downSet (gam A a) := by rintro _ ⟨w, hw, rfl⟩; rw [c]; exact hm w hw
  rcases (H_pre.image _ hd).subset_or_subset o1 o2 d h1 with h | h
  · exact Or.inl fun w hw => h ⟨w, hw, rfl⟩
  · exact Or.inr fun w hw => h ⟨w, hw, rfl⟩

theorem not_up_of (hm : MapsTo Φ QuantumZipper.H (upSet (gam A a))) {x t : ℝ} (h : Tendsto Φ (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (A t))) : t ∉ Ioc a 1 := fun ht => by
  obtain ⟨-, o2, d, -⟩ := W.line.sides
  have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := N43_5Fin.Two.neBot x
  obtain ⟨w, h1, h2⟩ := ((h.eventually (o2.mem_nhds (W.rest_down ht))).and self_mem_nhdsWithin).exists
  exact disjoint_left.1 d (hm h2) h1

theorem im_lt {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ < M) (t : ℝ) : |(gam A a t).im| < M := by
  rw [W.gam_im]; exact (Complex.abs_im_le_norm _).trans_lt (hM _ (W.sub (Ioc_subset_Icc_self (W.par t))))

/-- **A disk with a piece of the wall on its right lies below the line.** -/
theorem right_down (hd : DifferentiableOn ℂ Φ QuantumZipper.H) (hi : InjOn Φ QuantumZipper.H) {M : ℝ} (hM : ∀ w ∈ QuantumZipper.H, ‖Φ w‖ < M)
    (hm : ∀ w ∈ QuantumZipper.H, Φ w ∉ range (gam A a)) (hβ : StrictMonoOn β (Ioi 0)) (hβ1 : ∀ x > 0, β x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x > 0, Tendsto Φ (𝓝[QuantumZipper.H] ((x : ℝ) : ℂ)) (𝓝 (A (β x)))) : MapsTo Φ QuantumZipper.H (downSet (gam A a)) := by
  refine (W.side hd.continuousOn hm).resolve_left fun h => ?_
  obtain ⟨M', -, hM'⟩ := W.bdd
  have ha := W.mem.1
  have h1 : ∀ x > 0, β x ∈ Icc 0 a := fun x hx => ⟨(hβ1 x hx).1, not_lt.1 fun h2 => W.not_up_of h (hb x hx) ⟨h2, (hβ1 x hx).2⟩⟩
  have h2 := orient_up W.line (M := max M M') (fun t => (W.im_lt hM' t).trans_le (le_max_right _ _)) hd hi h
    (fun w hw => ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans_lt ((hM w hw).trans_le (le_max_left _ _))) (L := 0) (R := 3) (q := fun x => 1 - β x / a)
    fun x hx => by rw [W.gam_par (h1 x hx.1)]; exact hb x hx.1
  have h3 := h2 (a := 1) ⟨by norm_num, by norm_num⟩ (b := 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h4 := hβ (a := 1) (by simp) (b := 2) (by simp) (by norm_num)
  have h5 := div_lt_div_of_pos_right h4 ha
  simp only at h3; linarith

/-- **The cut is not on the left side of a disk.** -/
theorem left_false (hd : DifferentiableOn ℂ Φ QuantumZipper.H) (hi : InjOn Φ QuantumZipper.H) {M : ℝ} (hM : ∀ w ∈ QuantumZipper.H, ‖Φ w‖ < M)
    (hm : ∀ w ∈ QuantumZipper.H, Φ w ∉ range (gam A a)) (hβ : StrictMonoOn β (Ioi 0)) (hβ1 : ∀ x > 0, β x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x > 0, Tendsto Φ (𝓝[QuantumZipper.H] ((-x : ℝ) : ℂ)) (𝓝 (A (β x)))) {y : ℝ} (hy : 0 < y) (hya : β y = a) : False := by
  obtain ⟨M', -, hM'⟩ := W.bdd
  have ha := W.mem.1
  have h : MapsTo Φ QuantumZipper.H (downSet (gam A a)) := (W.side hd.continuousOn hm).resolve_left fun h => by
    have h1 : (0 : ℝ) < y + 1 := by linarith
    exact W.not_up_of h (hb _ h1) ⟨by rw [← hya]; exact hβ hy h1 (by linarith), (hβ1 _ h1).2⟩
  have h1 : ∀ x > 0, x < y → β x ∈ Icc 0 a := fun x hx hxy => ⟨(hβ1 x hx).1, by rw [← hya]; exact (hβ hx hy hxy).le⟩
  have h2 := orient_down W.line (M := max M M') (fun t => (W.im_lt hM' t).trans_le (le_max_right _ _)) hd hi h
    (fun w hw => by
      have := (abs_le.1 (Complex.abs_im_le_norm (Φ w))).1
      have := (hM w hw).trans_le (le_max_left M M')
      linarith) (L := -y) (R := 0) (q := fun x => 1 - β (-x) / a)
    fun x hx => by
      have h3 : 0 < -x := by linarith [hx.2]
      rw [W.gam_par (h1 _ h3 (by linarith [hx.1]))]
      have := hb _ h3
      rwa [neg_neg] at this
  have h3 := h2 (a := -(y/2)) ⟨by linarith, by linarith⟩ (b := -(y/3)) ⟨by linarith, by linarith⟩ (by linarith)
  have h4 := hβ (a := y/3) (by simp [hy]) (b := y/2) (by simp [hy]) (by linarith)
  have h5 := div_lt_div_of_pos_right h4 ha
  simp only [neg_neg] at h3; linarith

end Wl

end IGBlueprint.Lib.N72_3Fin.Lap
