import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.ArcTurn

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The continuous argument of the vector from a directed proper line to a point
is normalized at its left end, and compared with the right-end branch. -/
def LineArg (f : ℝ → ℂ) (z : ℂ) (j : ℤ) : Prop :=
  ∃ a : ℝ → ℝ, Continuous a ∧ (∀ t, ArgOf (a t) (z - f t)) ∧
    (∀ᶠ t in atBot, a t = (z - f t).arg) ∧
    (∀ᶠ t in atTop, a t = π + (f t - z).arg + j * fullTurn)

private theorem principal_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z :=
  ⟨h, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

private theorem arg_neg_pi {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (π + x) (-z) := by
  have he := argOf_product (z := (-1 : ℂ)) (w := z) (x := π) (y := x)
    (by simpa only [Complex.arg_neg_one] using principal_arg (z := (-1 : ℂ)) (by norm_num)) h
  simpa only [neg_one_mul] using he

/-- Continuous lifts of the same vector have a constant difference of full turns. -/
theorem arg_lifts_sub_const {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) {a b : X → ℝ} {v : X → ℂ}
    (ha : ContinuousOn a A) (hb : ContinuousOn b A)
    (harg : ∀ t ∈ A, ArgOf (a t) (v t) ∧ ArgOf (b t) (v t)) {s t : X}
    (hs : s ∈ A) (ht : t ∈ A) : a s - b s = a t - b t :=
  connected_turn_constant (X := X) (U := A) (d := fun t => a t - b t) hA (ha.sub hb)
    (fun u hu => ArcTurn.argOf_sub (harg u hu).1 (harg u hu).2) hs ht

theorem arg_close_eq {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z)
    (h : |a - b| < fullTurn) : a = b := by
  obtain ⟨j,hj⟩ := ArcTurn.argOf_sub ha hb
  have hP : 0 < fullTurn := by unfold fullTurn; positivity
  by_contra hn
  have hne : j ≠ 0 := fun h0 => by rw [h0, Int.cast_zero, zero_mul, sub_eq_zero] at hj; exact hn hj
  have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [hj, abs_mul, abs_of_pos hP] at h
  nlinarith

/-- Every off-line point has a well-defined integer branch change. -/
theorem exists_lineArg {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∉ range f) :
    ∃ j : ℤ, LineArg f z j := by
  have hn (t : ℝ) : z - f t ≠ 0 := sub_ne_zero.2 fun h => hz ⟨t,h.symm⟩
  letI : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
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
  have hB (t : ℝ) : ArgOf (b t) (z - f t) := principal_arg (hn t)
  have hC (t : ℝ) : ArgOf (c t) (z - f t) := by
    simpa only [neg_sub] using arg_neg_pi (principal_arg (sub_ne_zero.2 (fun h => hz ⟨t,h⟩)))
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

/-- The normalized integer branch change is unique. -/
theorem lineArg_unique {f : ℝ → ℂ} {z : ℂ} {m n : ℤ}
    (hm : LineArg f z m) (hn : LineArg f z n) : m = n := by
  obtain ⟨a,ha,hA,hal,har⟩ := hm
  obtain ⟨b,hb,hB,hbl,hbr⟩ := hn
  obtain ⟨s,hs,hs'⟩ := (hal.and hbl).exists
  obtain ⟨t,ht,ht'⟩ := (har.and hbr).exists
  have he := arg_lifts_sub_const isPreconnected_univ ha.continuousOn hb.continuousOn
    (fun t _ => ⟨hA t,hB t⟩) (mem_univ s) (mem_univ t)
  rw [hs,hs',ht,ht'] at he
  have hp : 0 < fullTurn := by unfold fullTurn; positivity
  have he' : (m : ℝ) = n := by nlinarith
  exact_mod_cast he'

/-- A nearby pole has the same branch change: the ratio of its two vectors remains
in the right half-plane for the entire directed line. -/
theorem lineArg_locally {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} {n : ℤ} (hz : LineArg f z n) :
    ∀ᶠ w in 𝓝 z, LineArg f w n := by
  obtain ⟨a,ha,hA,hal,har⟩ := hz
  have hz' : z ∉ range f := fun ⟨t,ht⟩ => (hA t).1 (sub_eq_zero.2 ht.symm)
  have hclosed : IsClosed (range f) := by
    rw [← isOpen_compl_iff, ← hf.sides.2.2.2.1]
    exact hf.sides.1.union hf.sides.2.1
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
    exact argOf_product (hA t) (principal_arg (fun h => by simpa [h] using hr t))
  refine ⟨b,hb,hB,?_,?_⟩
  · filter_upwards [hal,hf.lo.eventually (eventually_lt_atBot z.re),hf.lo.eventually (eventually_lt_atBot w.re)] with t ht htz htw
    apply arg_close_eq (hB t) (principal_arg (hB t).1)
    have H (y : ℂ) (hy : 0 < y.re) : |y.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy)
    have h1 := H (z-f t) (by rw [Complex.sub_re]; exact sub_pos.2 htz)
    have h2 := H (w-f t) (by rw [Complex.sub_re]; exact sub_pos.2 htw)
    have h3 := H _ (hr t)
    rw [show b t = (z-f t).arg + (R t).arg by dsimp [b]; rw [ht], fullTurn, abs_lt]
    rw [abs_lt] at h1 h2 h3
    constructor <;> linarith
  · filter_upwards [har,hf.hi.eventually (eventually_gt_atTop z.re),hf.hi.eventually (eventually_gt_atTop w.re)] with t ht htz htw
    have hright := (argOf_add_int_mul n).2 (arg_neg_pi (principal_arg (z := f t-w) (sub_ne_zero.2 fun h => (hB t).1 (sub_eq_zero.2 h.symm))))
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

end IGBlueprint.Lib.N29_1
