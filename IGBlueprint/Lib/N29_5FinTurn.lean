import IGBlueprint.Lib.N29_1W
import QuantumZipper.Proofs.Complex.TopoDegree

/-!
# Node 29.5: turns of planar paths

`turn u a b z` is the increment over `[a,b]` of a continuous logarithm of `u - z`. For two paths with
the same ends the difference of their turns is constant in `z` on every connected set off both
paths, and it vanishes on unbounded ones.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N29_5Fin

/-- `L` is a continuous logarithm of `u - z` on `[a,b]`. -/
def LiftOn (u : ℝ → ℂ) (a b : ℝ) (z : ℂ) (L : ℝ → ℂ) : Prop :=
  ContinuousOn L (Icc a b) ∧ ∀ t ∈ Icc a b, Complex.exp (L t) = u t - z

theorem LiftOn.mono {u : ℝ → ℂ} {a b c d : ℝ} {z : ℂ} {L : ℝ → ℂ} (h : LiftOn u a b z L)
    (hs : Icc c d ⊆ Icc a b) : LiftOn u c d z L :=
  ⟨h.1.mono hs, fun t ht => h.2 t (hs ht)⟩

theorem exists_liftOn {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) {z : ℂ}
    (hz : ∀ t ∈ Icc a b, u t ≠ z) : ∃ L, LiftOn u a b z L := by
  have hm : ∀ t : unitInterval, a + (b - a) * (t : ℝ) ∈ Icc a b := fun t => by
    have h1 := t.2.1
    have h2 := t.2.2
    constructor <;> nlinarith
  let γ : C(unitInterval, ℂ) := ⟨fun t => u (a + (b - a) * (t : ℝ)) - z,
    (hu.comp_continuous (by fun_prop) hm).sub continuous_const⟩
  obtain ⟨L, hL⟩ := QuantumZipper.CA.Topo.exists_lift_exp γ
    (fun t => sub_ne_zero.2 (hz _ (hm t)))
  refine ⟨fun s => L (projIcc 0 1 zero_le_one ((s - a) / (b - a))), ?_, fun t ht => ?_⟩
  · exact (L.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
  · have hI : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hab),
        div_le_one_of_le₀ (sub_le_sub_right ht.2 _) (sub_nonneg.2 hab)⟩
    rw [hL]
    show u (a + (b - a) * ((projIcc 0 1 zero_le_one ((t - a) / (b - a)) : unitInterval) : ℝ)) - z = _
    rw [projIcc_of_mem _ hI]
    congr 2
    rcases eq_or_ne b a with h | h
    · subst h
      have : t = b := le_antisymm ht.2 ht.1
      simp [this]
    · have := sub_ne_zero.2 h
      field_simp
      ring

/-- A continuous function with exponential one is constant on a preconnected set. -/
theorem const_of_exp_one {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {d : X → ℂ} (hd : ContinuousOn d S) (he : ∀ x ∈ S, Complex.exp (d x) = 1) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : d x = d y := by
  refine hS.induction₂ (fun a b => d a = d b) (fun a ha => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) hx hy
  have h1 := (hd a ha).eventually (ball_mem_nhds (d a) one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with b hb hbS
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (he a ha)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (he b hbS)
  rw [dist_eq_norm, hn, hm, ← sub_mul, norm_mul, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_ofNat] at hb
  have h2 : ‖((m : ℂ) - n)‖ < 1 := by
    by_contra h
    have := Real.pi_gt_three
    nlinarith [not_lt.1 h]
  rw [← Int.cast_sub, Complex.norm_intCast] at h2
  have h3 : m - n = 0 := by
    have : |m - n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [hn, hm, sub_eq_zero.1 h3]

/-- The increment of a continuous logarithm of `u - z`. -/
def turn (u : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ L, LiftOn u a b z L then h.choose b - h.choose a else 0

theorem LiftOn.turn_eq {u : ℝ → ℂ} {a b : ℝ} {z : ℂ} {L : ℝ → ℂ} (h : LiftOn u a b z L)
    (hab : a ≤ b) : turn u a b z = L b - L a := by
  have hex : ∃ L, LiftOn u a b z L := ⟨L, h⟩
  have hc := hex.choose_spec
  have key := const_of_exp_one (d := fun t => hex.choose t - L t) (isPreconnected_Icc (a := a) (b := b))
    (hc.1.sub h.1) (fun t ht => by
      have h1 := h.2 t ht
      rw [Complex.exp_sub, hc.2 t ht, h1, div_self]
      rw [← h1]; exact Complex.exp_ne_zero _)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [turn, dite_eq_left hex]
  linear_combination -key

theorem turn_congr {u v : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : EqOn u v (Icc a b)) (z : ℂ) :
    turn u a b z = turn v a b z := by
  have e : ∀ L, LiftOn u a b z L ↔ LiftOn v a b z L := fun L =>
    and_congr_right fun _ => forall₂_congr fun t ht => by rw [h ht]
  by_cases hex : ∃ L, LiftOn u a b z L
  · obtain ⟨L, hL⟩ := hex
    rw [hL.turn_eq hab, ((e L).1 hL).turn_eq hab]
  · have hex' : ¬ ∃ L, LiftOn v a b z L := fun ⟨L, hL⟩ => hex ⟨L, (e L).2 hL⟩
    rw [turn, turn, dite_eq_right hex, dite_eq_right hex']

/-- A change of clock does not change the turn. -/
theorem turn_comp {u : ℝ → ℂ} {a b c d : ℝ} {ψ : ℝ → ℝ} {z : ℂ} (hab : a ≤ b) (hcd : c ≤ d)
    (hu : ContinuousOn u (Icc a b)) (hz : ∀ t ∈ Icc a b, u t ≠ z)
    (hψ : ContinuousOn ψ (Icc c d)) (hm : MapsTo ψ (Icc c d) (Icc a b)) (h0 : ψ c = a)
    (h1 : ψ d = b) : turn (u ∘ ψ) c d z = turn u a b z := by
  obtain ⟨L, hL⟩ := exists_liftOn hab hu hz
  have h : LiftOn (u ∘ ψ) c d z (L ∘ ψ) := ⟨hL.1.comp hψ hm, fun t ht => hL.2 _ (hm ht)⟩
  rw [h.turn_eq hcd, hL.turn_eq hab]
  simp only [Function.comp, h0, h1]

theorem one_sub_mem_slit {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.2
  left
  have := (Complex.abs_re_le_norm w).trans_lt hw
  have := (abs_lt.1 this).2
  simp
  linarith

/-- The turn for a nearby base point. -/
theorem turn_near {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) {z₀ : ℂ}
    (hz : ∀ t ∈ Icc a b, u t ≠ z₀) : ∀ᶠ z in 𝓝 z₀, turn u a b z =
      turn u a b z₀ + (Complex.log (1 - (z - z₀) / (u b - z₀)) -
        Complex.log (1 - (z - z₀) / (u a - z₀))) := by
  have hK : IsCompact (u '' Icc a b) := isCompact_Icc.image_of_continuousOn hu
  have hz₀ : z₀ ∉ u '' Icc a b := by rintro ⟨t, ht, h⟩; exact hz t ht h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z₀ hz₀
  have hfar : ∀ t ∈ Icc a b, δ ≤ ‖u t - z₀‖ := fun t ht => by
    by_contra h
    exact hball (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h) ⟨t, ht, rfl⟩
  filter_upwards [ball_mem_nhds z₀ hδ] with z hzb
  rw [mem_ball, dist_eq_norm] at hzb
  obtain ⟨L, hL⟩ := exists_liftOn hab hu hz
  have hsm : ∀ t ∈ Icc a b, ‖(z - z₀) / (u t - z₀)‖ < 1 := fun t ht => by
    have h1 := hfar t ht
    rw [norm_div, div_lt_one (hδ.trans_le h1)]
    exact hzb.trans_le h1
  have hL' : LiftOn u a b z (fun t => L t + Complex.log (1 - (z - z₀) / (u t - z₀))) := by
    refine ⟨hL.1.add ?_, fun t ht => ?_⟩
    · refine ContinuousOn.clog (continuousOn_const.sub (continuousOn_const.div
        (hu.sub continuousOn_const) fun t ht => sub_ne_zero.2 (hz t ht))) fun t ht =>
          one_sub_mem_slit (hsm t ht)
    · have hne : u t - z₀ ≠ 0 := sub_ne_zero.2 (hz t ht)
      rw [Complex.exp_add, hL.2 t ht,
        Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slit (hsm t ht)))]
      field_simp
      ring
  rw [hL'.turn_eq hab, hL.turn_eq hab]
  ring

/-- The turn around a far point. -/
theorem turn_far {u : ℝ → ℂ} {a b R : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hR : ∀ t ∈ Icc a b, ‖u t‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) : turn u a b z =
      Complex.log (1 - u b / z) - Complex.log (1 - u a / z) := by
  have h0 : 0 < ‖z‖ := (norm_nonneg (u a)).trans_lt ((hR a (left_mem_Icc.2 hab)).trans_lt hz)
  have hz0 : z ≠ 0 := norm_pos_iff.1 h0
  have hsm : ∀ t ∈ Icc a b, ‖u t / z‖ < 1 := fun t ht => by
    rw [norm_div, div_lt_one h0]
    exact (hR t ht).trans_lt hz
  have hL : LiftOn u a b z (fun t => Complex.log (-z) + Complex.log (1 - u t / z)) := by
    refine ⟨continuousOn_const.add (ContinuousOn.clog
      (continuousOn_const.sub (hu.div_const _)) fun t ht => one_sub_mem_slit (hsm t ht)),
      fun t ht => ?_⟩
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hz0),
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slit (hsm t ht)))]
    field_simp
    ring
  rw [hL.turn_eq hab]
  ring

section Pair

variable {u v : ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
  (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc c d)) (h0 : u a = v c) (h1 : u b = v d)
include hab hcd hu hv h0 h1

/-- **The difference of the turns of two paths with the same ends is constant on connected sets.** -/
theorem turn_sub_const {S : Set ℂ} (hS : IsPreconnected S) (hSu : ∀ t ∈ Icc a b, u t ∉ S)
    (hSv : ∀ t ∈ Icc c d, v t ∉ S) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    turn u a b z - turn v c d z = turn u a b w - turn v c d w := by
  refine hS.induction₂ (fun z w => turn u a b z - turn v c d z = turn u a b w - turn v c d w)
    (fun z₀ hz₀ => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hz hw
  have e1 := turn_near hab hu (z₀ := z₀) fun t ht h => hSu t ht (h ▸ hz₀)
  have e2 := turn_near hcd hv (z₀ := z₀) fun t ht h => hSv t ht (h ▸ hz₀)
  filter_upwards [mem_nhdsWithin_of_mem_nhds e1, mem_nhdsWithin_of_mem_nhds e2] with z h3 h4
  rw [h3, h4, h0, h1]
  ring

/-- On an unbounded connected set the two turns agree. -/
theorem turn_eq_of_unbounded {S : Set ℂ} (hS : IsPreconnected S) (hSu : ∀ t ∈ Icc a b, u t ∉ S)
    (hSv : ∀ t ∈ Icc c d, v t ∉ S) (hSb : ¬ IsBounded S) {z : ℂ} (hz : z ∈ S) :
    turn u a b z = turn v c d z := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨w, hw, hwR⟩ : ∃ w ∈ S, max R₁ R₂ < ‖w‖ := by
    by_contra h
    push Not at h
    exact hSb (isBounded_iff_forall_norm_le.2 ⟨_, h⟩)
  have h2 := turn_sub_const hab hcd hu hv h0 h1 hS hSu hSv hz hw
  rw [turn_far hab hu hR₁ ((le_max_left _ _).trans_lt hwR),
    turn_far hcd hv hR₂ ((le_max_right _ _).trans_lt hwR), h0, h1, sub_self] at h2
  exact sub_eq_zero.1 h2

end Pair

/-! ### The two half circles -/

/-- The upper half circle from `-1` to `1`. -/
def topArc (t : ℝ) : ℂ := Complex.exp ((Real.pi * (1 - t) : ℝ) * Complex.I)

/-- The lower half circle from `-1` to `1`. -/
def botArc (t : ℝ) : ℂ := Complex.exp ((Real.pi * (1 + t) : ℝ) * Complex.I)

theorem continuous_topArc : Continuous topArc := by unfold topArc; fun_prop

theorem continuous_botArc : Continuous botArc := by unfold botArc; fun_prop

theorem topArc_zero : topArc 0 = -1 := by simp [topArc, Complex.exp_pi_mul_I]

theorem topArc_one : topArc 1 = 1 := by simp [topArc]

theorem botArc_zero : botArc 0 = -1 := by simp [botArc, Complex.exp_pi_mul_I]

theorem botArc_one : botArc 1 = 1 := by
  have : ((Real.pi * (1 + 1) : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [botArc, this, Complex.exp_two_pi_mul_I]

theorem norm_topArc (t : ℝ) : ‖topArc t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_botArc (t : ℝ) : ‖botArc t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem topArc_im {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (topArc t).im := by
  rw [topArc, Complex.exp_ofReal_mul_I_im]
  have := Real.pi_pos
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])

theorem botArc_im {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (botArc t).im ≤ 0 := by
  rw [botArc, Complex.exp_ofReal_mul_I_im]
  have h1 : Real.pi * (1 + t) = Real.pi * t + Real.pi := by ring
  rw [h1, Real.sin_add_pi]
  have := Real.pi_pos
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * t) (by nlinarith [ht.1])
    (by nlinarith [ht.2])
  linarith

/-- **The two half circles differ by one full turn inside the disc.** -/
theorem turn_bot_sub_top {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    turn botArc 0 1 z - turn topArc 0 1 z = 2 * Real.pi * Complex.I := by
  have hb : ∀ {f : ℝ → ℂ}, (∀ t, ‖f t‖ = 1) → ∀ t ∈ Icc (0 : ℝ) 1, f t ∉ ball (0 : ℂ) 1 := by
    intro f hf t _ h
    rw [mem_ball_zero_iff, hf] at h
    exact lt_irrefl _ h
  rw [turn_sub_const zero_le_one zero_le_one continuous_botArc.continuousOn
    continuous_topArc.continuousOn (by rw [botArc_zero, topArc_zero])
    (by rw [botArc_one, topArc_one]) (convex_ball (0 : ℂ) 1).isPreconnected (hb norm_botArc)
    (hb norm_topArc) hz (mem_ball_self one_pos)]
  have h1 : LiftOn botArc 0 1 0 (fun t => ((Real.pi * (1 + t) : ℝ) : ℂ) * Complex.I) :=
    ⟨by fun_prop, fun t _ => by rw [sub_zero]; rfl⟩
  have h2 : LiftOn topArc 0 1 0 (fun t => ((Real.pi * (1 - t) : ℝ) : ℂ) * Complex.I) :=
    ⟨by fun_prop, fun t _ => by rw [sub_zero]; rfl⟩
  rw [h1.turn_eq zero_le_one, h2.turn_eq zero_le_one]
  push_cast
  ring

end IGBlueprint.Lib.N29_5Fin
