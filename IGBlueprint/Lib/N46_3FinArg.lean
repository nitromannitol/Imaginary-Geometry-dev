import IGBlueprint.Lib.N29_1LineArgSide

/-!
# Node 46.3: the argument along a proper path

`Pp f`: a continuous path whose real part goes from minus to plus infinity; it may have double points. The integer `LineArg f z j` of node 29.1
exists for such a path (`exists_arg`), is constant on connected sets off the path (`arg_conn`), is `0` above and `-1` below the path on a
vertical line (`arg_above`, `arg_below`), and depends for a point far to the right only on the last part of the path (`arg_tail`).
The proofs of the first part are those of `N29_1LineArg`, without injectivity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.Ar

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1

/-- A proper path from the left to the right. -/
structure Pp (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  lo : Tendsto (Complex.re ∘ f) atBot atBot
  hi : Tendsto (Complex.re ∘ f) atTop atTop

/-- Over a bounded range of real parts the path is bounded. -/
theorem Pp.times {f : ℝ → ℂ} (h : Pp f) (r : ℝ) : ∃ A B : ℝ, ∀ t, |(f t).re| ≤ r → t ∈ Icc A B := by
  obtain ⟨A, hA⟩ := eventually_atBot.1 (h.lo.eventually (eventually_lt_atBot (-r)))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h.hi.eventually (eventually_gt_atTop r))
  refine ⟨A, B, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra hn
    have := hA t (not_le.1 hn).le
    exact absurd ht (not_le.2 (lt_abs.2 (.inr (by simp only [Function.comp] at this; linarith))))
  · by_contra hn
    exact absurd ht (not_le.2 (lt_abs.2 (.inl (hB t (not_le.1 hn).le))))

theorem Pp.closed {f : ℝ → ℂ} (h : Pp f) : IsClosed (range f) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨A, B, hAB⟩ := h.times (|z.re| + 1)
  have h1 : range f ⊆ {w | |z.re| + 1 ≤ |w.re|} ∪ f '' Icc A B := by
    rintro _ ⟨t, rfl⟩
    rcases le_total (|z.re| + 1) |(f t).re| with h | h
    · exact .inl h
    · exact .inr ⟨t, hAB t h, rfl⟩
  have h2 : IsClosed ({w : ℂ | |z.re| + 1 ≤ |w.re|} ∪ f '' Icc A B) :=
    (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re)).union (isCompact_Icc.image h.cont).isClosed
  rcases closure_minimal h1 h2 hz with h3 | ⟨t, -, h3⟩
  · have h3 : |z.re| + 1 ≤ |z.re| := h3
    linarith
  · exact ⟨t, h3⟩

/-! ### The proofs of 29.1 without injectivity -/

theorem own_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z :=
  ⟨h, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem turn_arg {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (π + x) (-z) := by
  have he := argOf_product (z := (-1 : ℂ)) (w := z) (x := π) (y := x)
    (by simpa only [Complex.arg_neg_one] using own_arg (z := (-1 : ℂ)) (by norm_num)) h
  simpa only [neg_one_mul] using he

/-- Every off-line point has a well-defined integer branch change. -/
theorem exists_arg {f : ℝ → ℂ} (hf : Pp f) {z : ℂ} (hz : z ∉ range f) :
    ∃ j : ℤ, LineArg f z j := by
  have hn (t : ℝ) : z - f t ≠ 0 := sub_ne_zero.2 fun h => hz ⟨t,h.symm⟩
  let _ : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
  obtain ⟨L,hL,hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℝ))
    (show SimplyConnectedSpace (univ : Set ℝ) from inferInstance) isOpen_univ (continuous_const.sub hf.cont).continuousOn (by
      rintro ⟨t,-,ht⟩; exact hn t ht)
  let a := fun t => (L t).im
  have ha : Continuous a := Complex.continuous_im.comp (continuousOn_univ.1 hL)
  have hA (t : ℝ) : ArgOf (a t) (z - f t) := by
    have he := hLe (mem_univ t)
    change Complex.exp (L t) = z-f t at he
    rw [← he]
    exact argOf_exp_im (L t)
  obtain ⟨u,hu⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot z.re))
  obtain ⟨v,hv⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop z.re))
  let b := fun t => (z - f t).arg
  let c := fun t => π + (f t - z).arg
  have hbpos (t : ℝ) (ht : t ∈ Iic u) : 0 < (z - f t).re := by
    rw [Complex.sub_re]; exact sub_pos.2 (hu t ht)
  have hcpos (t : ℝ) (ht : t ∈ Ici v) : 0 < (f t - z).re := by
    rw [Complex.sub_re]; exact sub_pos.2 (hv t ht)
  have hb : ContinuousOn b (Iic u) := Complex.continuousOn_arg.comp
    (continuous_const.sub hf.cont).continuousOn (fun t ht => Complex.mem_slitPlane_iff.2 (Or.inl (hbpos t ht)))
  have hc : ContinuousOn c (Ici v) := continuousOn_const.add (Complex.continuousOn_arg.comp
    (hf.cont.sub continuous_const).continuousOn (fun t ht => Complex.mem_slitPlane_iff.2 (Or.inl (hcpos t ht))))
  have hB (t : ℝ) : ArgOf (b t) (z - f t) := own_arg (hn t)
  have hC (t : ℝ) : ArgOf (c t) (z - f t) := by
    simpa only [neg_sub] using turn_arg (own_arg (sub_ne_zero.2 (fun h => hz ⟨t,h⟩)))
  obtain ⟨m,hm⟩ := ArcTurn.argOf_sub (hA u) (hB u)
  obtain ⟨n,hn'⟩ := ArcTurn.argOf_sub (hA v) (hC v)
  refine ⟨n-m, fun t => a t - m * fullTurn, ha.sub continuous_const,
    fun t => ?_, ?_, ?_⟩
  · have h := (argOf_add_int_mul (-m)).2 (hA t)
    simpa only [Int.cast_neg, neg_mul, sub_eq_add_neg] using h
  · filter_upwards [eventually_le_atBot u] with t ht
    have he := arg_lifts_sub_const isPreconnected_Iic ha.continuousOn hb
      (fun t _ => ⟨hA t,hB t⟩) ht (mem_Iic.2 le_rfl)
    change a t - b t = a u - b u at he
    change a t - m * fullTurn = b t
    linarith
  · filter_upwards [eventually_ge_atTop v] with t ht
    have he := arg_lifts_sub_const isPreconnected_Ici ha.continuousOn hc
      (fun t _ => ⟨hA t,hC t⟩) ht (mem_Ici.2 le_rfl)
    change a t - c t = a v - c v at he
    change a t - m * fullTurn = c t + ((n-m : ℤ) : ℝ) * fullTurn
    push_cast
    linarith

/-- A nearby pole has the same branch change: the ratio of its two vectors remains
in the right half-plane for the entire directed line. -/
theorem arg_loc {f : ℝ → ℂ} (hf : Pp f) {z : ℂ} {n : ℤ} (hz : LineArg f z n) :
    ∀ᶠ w in 𝓝 z, LineArg f w n := by
  obtain ⟨a,ha,hA,hal,har⟩ := hz
  have hz' : z ∉ range f := fun ⟨t,ht⟩ => (hA t).1 (sub_eq_zero.2 ht.symm)
  have hclosed : IsClosed (range f) := hf.closed
  obtain ⟨δ,hδ,hsep⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl z hz'
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  let R := fun t => (w - f t)/(z - f t)
  have hr (t : ℝ) : 0 < (R t).re := by
    have hd : δ ≤ ‖z - f t‖ := by
      by_contra hn
      exact hsep (show f t ∈ Metric.ball z δ by rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev]; exact lt_of_not_ge hn) ⟨t,rfl⟩
    have hR : R t = 1 + (w-z)/(z-f t) := by
      dsimp [R]; field_simp [(hA t).1]; ring
    have hlt : ‖(w-z)/(z-f t)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hA t).1)]
      exact (show ‖w-z‖ < δ from by simpa only [Metric.mem_ball,dist_eq_norm] using hw).trans_le hd
    rw [hR,Complex.add_re,Complex.one_re]
    linarith [Complex.abs_re_le_norm ((w-z)/(z-f t)), neg_abs_le ((w-z)/(z-f t)).re]
  have hRc : Continuous R := (continuous_const.sub hf.cont).div (continuous_const.sub hf.cont) fun t => (hA t).1
  let b := fun t => a t + (R t).arg
  have hb : Continuous b := ha.add <| continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hr t)))).comp hRc.continuousAt
  have hB (t : ℝ) : ArgOf (b t) (w-f t) := by
    have he : w-f t = (z-f t)*R t := by dsimp [R]; field_simp [(hA t).1]
    rw [he]
    exact argOf_product (hA t) (own_arg (fun h => by simpa [h] using hr t))
  refine ⟨b,hb,hB,?_,?_⟩
  · filter_upwards [hal,hf.lo.eventually (eventually_lt_atBot z.re),hf.lo.eventually (eventually_lt_atBot w.re)] with t ht htz htw
    apply arg_close_eq (hB t) (own_arg (hB t).1)
    have H (y : ℂ) (hy : 0 < y.re) : |y.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy)
    have h1 := H (z-f t) (by rw [Complex.sub_re]; exact sub_pos.2 htz)
    have h2 := H (w-f t) (by rw [Complex.sub_re]; exact sub_pos.2 htw)
    have h3 := H _ (hr t)
    rw [show b t = (z-f t).arg + (R t).arg by dsimp [b]; rw [ht], fullTurn, abs_lt]
    rw [abs_lt] at h1 h2 h3
    constructor <;> linarith
  · filter_upwards [har,hf.hi.eventually (eventually_gt_atTop z.re),hf.hi.eventually (eventually_gt_atTop w.re)] with t ht htz htw
    have hright := (argOf_add_int_mul n).2 (turn_arg (own_arg (z := f t-w) (sub_ne_zero.2 fun h => (hB t).1 (sub_eq_zero.2 h.symm))))
    have he : -(f t-w) = w-f t := neg_sub _ _
    rw [he] at hright
    apply arg_close_eq (hB t) hright
    have H (y : ℂ) (hy : 0 < y.re) : |y.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy)
    have h1 := H (f t-z) (by rw [Complex.sub_re]; exact sub_pos.2 htz)
    have h2 := H (f t-w) (by rw [Complex.sub_re]; exact sub_pos.2 htw)
    have h3 := H _ (hr t)
    rw [show b t = π + (f t-z).arg + n * fullTurn + (R t).arg by dsimp [b]; rw [ht], fullTurn, abs_lt]
    rw [abs_lt] at h1 h2 h3
    constructor <;> linarith

/-- The integer branch change is constant throughout a connected component of the complement. -/
theorem arg_conn {f : ℝ → ℂ} (hf : Pp f) {A : Set ℂ}
    (hA : IsPreconnected A) (hsub : A ⊆ (range f)ᶜ) {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A)
    {j : ℤ} (hj : LineArg f z j) : LineArg f w j := by
  let S (n : ℤ) : Set ℂ := {w | LineArg f w n}
  have hS (n : ℤ) : IsOpen (S n) := isOpen_iff_mem_nhds.2 fun w hw => arg_loc hf hw
  let B := ⋃ n : {n : ℤ // n ≠ j}, S n
  have hB : IsOpen B := isOpen_iUnion fun n => hS n
  have hdis : Disjoint (S j) B := by
    refine Set.disjoint_left.2 fun w hw hwb => ?_
    obtain ⟨n,hn⟩ := mem_iUnion.1 hwb
    exact n.2 (lineArg_unique hn hw)
  have hcov : A ⊆ S j ∪ B := by
    intro w hw
    obtain ⟨n,hn⟩ := exists_arg hf (hsub hw)
    by_cases h : n = j
    · exact Or.inl (h ▸ hn)
    · exact Or.inr (mem_iUnion.2 ⟨⟨n,h⟩,hn⟩)
  exact hA.subset_left_of_subset_union (hS j) hB hdis hcov ⟨z,hz,hj⟩ hw

/-- A branch cut pointing either upward or downward provides an explicit normalization. -/
theorem arg_rot {f : ℝ → ℂ} (hf : Pp f) {z : ℂ} {ε : ℝ} {j : ℤ}
    (hε : |ε| = π/2) (hj : π + j*fullTurn = 2*ε)
    (h : ∀ t, cis (-ε)*(z-f t) ∈ Complex.slitPlane) : LineArg f z j := by
  let R := fun t => cis (-ε)*(z-f t)
  have hne (t : ℝ) : R t ≠ 0 := fun he => by simpa [R,he] using h t
  let a := fun t => ε + (R t).arg
  have hA (t : ℝ) : ArgOf (a t) (z-f t) := by
    have hc : ArgOf ε (cis ε) := ⟨Complex.exp_ne_zero _, by rw [norm_cis]; simp⟩
    have he : cis ε * R t = z-f t := by
      dsimp [R]
      rw [← mul_assoc, mul_comm (cis ε), cis_neg_mul_cis,one_mul]
    rw [← he]
    exact argOf_product hc ⟨hne t,(Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hRc : Continuous R := continuous_const.mul (continuous_const.sub hf.cont)
  have ha : Continuous a := continuous_const.add <| continuous_iff_continuousAt.2 fun t => by
    have ht : R t ∈ Complex.slitPlane := h t
    exact (Complex.continuousAt_arg ht).comp hRc.continuousAt
  have hb := abs_le.1 hε.le
  refine ⟨a,ha,hA,?_,?_⟩
  · filter_upwards [hf.lo.eventually (eventually_lt_atBot z.re)] with t ht
    apply arg_close_eq (hA t) ⟨(hA t).1,(Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have h1 := Complex.arg_mem_Ioc (R t)
    have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (z-f t).re by rw [Complex.sub_re]; exact sub_pos.2 ht))
    rw [abs_lt] at h2
    rw [fullTurn,abs_lt]
    dsimp [a]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hb.1,hb.2,Real.pi_pos]
  · filter_upwards [hf.hi.eventually (eventually_gt_atTop z.re)] with t ht
    apply arg_close_eq (hA t)
    · have hπ := argOf_product (x := π) (y := (f t-z).arg) (z := (-1 : ℂ)) (w := f t-z)
        (by rw [← Complex.arg_neg_one]; exact ⟨by norm_num,(Complex.norm_mul_exp_arg_mul_I _).symm⟩)
        ⟨sub_ne_zero.2 fun h => (hA t).1 (sub_eq_zero.2 h.symm),(Complex.norm_mul_exp_arg_mul_I _).symm⟩
      simpa only [neg_one_mul,neg_sub] using (argOf_add_int_mul j).2 hπ
    · have h1 := Complex.arg_mem_Ioc (R t)
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (f t-z).re by rw [Complex.sub_re]; exact sub_pos.2 ht))
      rw [abs_lt] at h2
      rw [fullTurn,abs_lt]
      unfold fullTurn at hj
      dsimp [a]
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hb.1,hb.2,Real.pi_pos]

/-! ### Values -/

theorem arg_above {f : ℝ → ℂ} (hf : Pp f) {z : ℂ} (h : ∀ t, (f t).re = z.re → (f t).im < z.im) : LineArg f z 0 := by
  apply arg_rot hf (ε := π/2) (abs_of_pos (by positivity)) (by simp; ring)
  have hcis : cis (-(π/2)) = -Complex.I := by unfold cis; push_cast; simpa only [neg_div] using Complex.exp_neg_pi_div_two_mul_I
  intro t
  rw [hcis, Complex.mem_slitPlane_iff]
  by_cases ht : (f t).re = z.re
  · left; simpa using h t ht
  · right
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, zero_mul, zero_add, one_mul, neg_mul, ne_eq, neg_eq_zero, sub_eq_zero]
    exact fun e => ht e.symm

theorem arg_below {f : ℝ → ℂ} (hf : Pp f) {z : ℂ} (h : ∀ t, (f t).re = z.re → z.im < (f t).im) : LineArg f z (-1) := by
  apply arg_rot hf (ε := -(π/2)) (by rw [abs_neg, abs_of_pos (by positivity)]) (by unfold fullTurn; push_cast; ring)
  have hcis : cis (-(-(π/2))) = Complex.I := by rw [neg_neg]; unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
  intro t
  rw [hcis, Complex.mem_slitPlane_iff]
  by_cases ht : (f t).re = z.re
  · left; simpa using h t ht
  · right
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, zero_mul, zero_add, one_mul, neg_mul, ne_eq, neg_eq_zero, sub_eq_zero]
    exact fun e => ht e.symm

/-- **The last part decides** for a point which lies to the right of the first part. -/
theorem arg_tail {f g : ℝ → ℂ} (hg : Pp g) {z : ℂ} {t₀ : ℝ} {n : ℤ} (e : ∀ t, t₀ ≤ t → f t = g t) (h1 : ∀ t ≤ t₀, (f t).re < z.re)
    (h2 : ∀ t ≤ t₀, (g t).re < z.re) (hf : Continuous f) (h : LineArg f z n) : LineArg g z n := by
  obtain ⟨a, ha, hA, hal, har⟩ := h
  have hpos : ∀ {k : ℝ → ℂ}, (∀ t ≤ t₀, (k t).re < z.re) → ∀ t ∈ Iic t₀, z - k t ∈ Complex.slitPlane := fun hk t ht =>
    Complex.mem_slitPlane_iff.2 (.inl (by rw [Complex.sub_re]; exact sub_pos.2 (hk t ht)))
  have hb : ContinuousOn (fun t => (z - g t).arg) (Iic t₀) := Complex.continuousOn_arg.comp (continuous_const.sub hg.cont).continuousOn (hpos h2)
  have hb' : ContinuousOn (fun t => (z - f t).arg) (Iic t₀) := Complex.continuousOn_arg.comp (continuous_const.sub hf).continuousOn (hpos h1)
  have h3 : a t₀ = (z - g t₀).arg := by
    obtain ⟨s, hs, hs'⟩ := (hal.and (eventually_le_atBot t₀)).exists
    have h4 := arg_lifts_sub_const isPreconnected_Iic ha.continuousOn hb'
      (fun t ht => ⟨hA t, own_arg (Complex.slitPlane_ne_zero (hpos h1 t ht))⟩) (mem_Iic.2 hs') (mem_Iic.2 le_rfl)
    simp only [hs, sub_self] at h4
    rw [← e t₀ le_rfl]; linarith
  refine ⟨fun t => if t ≤ t₀ then (z - g t).arg else a t, ?_, fun t => ?_, ?_, ?_⟩
  · refine continuous_if_le continuous_id continuous_const hb ha.continuousOn fun t ht => ?_
    rw [show t = t₀ from ht, h3]
  · by_cases ht : t ≤ t₀
    · simp only [ht, ite_true]; exact own_arg (Complex.slitPlane_ne_zero (hpos h2 t ht))
    · simp only [ht, ite_false]; rw [← e t (not_le.1 ht).le]; exact hA t
  · filter_upwards [eventually_le_atBot t₀] with t ht
    simp only [ht, ite_true]
  · filter_upwards [har, eventually_gt_atTop t₀] with t h4 h5
    simp only [not_le.2 h5, ite_false]; rw [h4, e t h5.le]

end IGBlueprint.Lib.N46_3Fin.Ar
