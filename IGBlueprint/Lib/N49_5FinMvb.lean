import IGBlueprint.Lib.N49_5FinMv

/-!
# Node 49.5: the comparison map is an embedding

See `N49_5FinMv`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up bb bb_pt bb_pole bb_inj bb_cont bb_norm_lt bb_norm_real bb_ne_one bb_seed bb_eq_zero up_ne up_inj up_cont ex_up up_half cover_up dual_seed sub_star_ne star_sub_ne)
open IGBlueprint.Lib.N59_2Fin (ex wc ex_pt ex_pole wc_pole continuousAt_ex continuousAt_wc coverOut_of_ne coverOut_of_eq kap mob ec norm_ec_le closure_half_im)
open IGBlueprint.Lib.N60_2Fin (up_wc up_zero up_closure)

variable {u v : ℂ} {x y : Sph} {η : ℝ}

theorem siz_eq (h : x ≠ pt 0) : siz x = ‖ex x‖ := ite_eq_right h
theorem siz_zero : siz (pt 0) = 0 := ite_eq_left rfl
theorem siz_nonneg (x : Sph) : 0 ≤ siz x := by
  unfold siz; split_ifs; exacts [le_rfl, norm_nonneg _]

theorem reg_iff (h : 0 < η) : x ∈ Reg η ↔ x ∈ closure half ∧ η ≤ siz x := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rw [siz_eq h2]; exact h3⟩
  · rintro ⟨h1, h2⟩
    have h3 : x ≠ pt 0 := fun e => by rw [e, siz_zero] at h2; linarith
    exact ⟨h1, h3, by rw [siz_eq h3] at h2; exact h2⟩

theorem reg_mono {η' : ℝ} (h : η' ≤ η) : Reg η ⊆ Reg η' := fun _ hx => ⟨hx.1, hx.2.1, h.trans hx.2.2⟩

theorem pole_reg (h : η ≤ 1) : pole ∈ Reg η :=
  ⟨N17_2Chart.pole_mem, OnePoint.infty_ne_coe 0, by rw [ex_pole, norm_one]; exact h⟩

theorem mv_def (h : x ≠ pt 0) : mv u v x = up (lg x + Complex.log (rat u v (ex x))) := ite_eq_right h

theorem mv_ne (h : x ≠ pt 0) : mv u v x ≠ pt 0 := by rw [mv_def h]; exact up_ne _

section Reg

variable (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) (hx : x ∈ Reg η)
include hu hN hx

theorem slit_at : rat u v (ex x) ∈ Complex.slitPlane ∧ 5 / 8 ≤ ‖rat u v (ex x)‖ ∧ ‖rat u v (ex x)‖ ≤ 11 / 8 :=
  rat_slit hu hx.2.2 (norm_ex_le hx.1 hx.2.1) hN

theorem rat_ne : rat u v (ex x) ≠ 0 := Complex.slitPlane_ne_zero (slit_at hu hN hx).1

theorem ex_mv : ex (mv u v x) = ex x * rat u v (ex x) := by
  rw [mv_def hx.2.1, ex_up, Complex.exp_add, Complex.exp_log (rat_ne hu hN hx), exp_lg]

/-- The size changes by a factor at most two. -/
theorem siz_mv : siz x / 2 ≤ siz (mv u v x) ∧ siz (mv u v x) ≤ 2 * siz x := by
  obtain ⟨-, h1, h2⟩ := slit_at hu hN hx
  rw [siz_eq hx.2.1, siz_eq (mv_ne hx.2.1), ex_mv hu hN hx, norm_mul]
  constructor <;> nlinarith [norm_nonneg (ex x)]

include hv

theorem ex_mv' : ex (mv u v x) = bb (-v⁻¹) (coverOut u x) := by
  rw [ex_mv hu hN hx, mul_comm, ex_bb hu hx.2.1]
  exact rat_mul hu hv (cover_mem hu hx.1 hx.2.1) (by rw [← ex_bb hu hx.2.1]; exact ex_ne x)

theorem mv_mem : mv u v x ∈ closure half := by
  rw [mv_def hx.2.1]
  refine up_closure ?_
  have h1 : ‖Complex.exp (lg x + Complex.log (rat u v (ex x)))‖ ≤ 1 := by
    rw [← ex_up, ← mv_def hx.2.1, ex_mv' hu hv hN hx]
    have hq := cover_mem hu hx.1 hx.2.1
    rcases N5_2Fin.closure_half_cases' hq with ⟨w, hw, e⟩ | e | ⟨t, e⟩
    · rw [← e]; exact (bb_norm_lt (dual_seed hv).1 hw).le
    · rw [e]; show ‖bb _ pole‖ ≤ 1; rw [bb_pole]; simp
    · rw [e]; exact (bb_norm_real (dual_seed hv).1 t).le
  rw [Complex.norm_exp] at h1
  exact Real.exp_le_one_iff.1 h1

/-- **The comparison map lies over the identity.** -/
theorem cover_mv : coverOut v (mv u v x) = coverOut u x := by
  refine bb_inj (dual_seed hv).1 (cover_mem hv (mv_mem hu hv hN hx) (mv_ne hx.2.1)) (cover_mem hu hx.1 hx.2.1) ?_
  rw [← ex_bb hv (mv_ne hx.2.1), ex_mv' hu hv hN hx]

theorem mv_reg : mv u v x ∈ Reg (η / 2) :=
  (reg_iff (half_pos hN.1)).2 ⟨mv_mem hu hv hN hx, by
    have := (siz_mv hu hN hx).1
    have h2 : η ≤ siz x := ((reg_iff hN.1).1 hx).2
    linarith⟩

omit hu hv hN in
theorem lg_mv : lg (mv u v x) = lg x + Complex.log (rat u v (ex x)) := by rw [mv_def hx.2.1, lg_up]

/-- **The inverse.** -/
theorem mv_inv : mv v u (mv u v x) = x := by
  have h0 := mv_ne (u := u) (v := v) hx.2.1
  have h1 := rat_ne hu hN hx
  rw [mv_def h0, lg_mv hx]
  have h2 : rat v u (ex (mv u v x)) = (rat u v (ex x))⁻¹ := by
    have h3 := rat_mul hv hu (cover_mem hu hx.1 hx.2.1) (by rw [← ex_mv' hu hv hN hx]; exact ex_ne _)
    rw [← ex_mv' hu hv hN hx, ← ex_bb hu hx.2.1] at h3
    rw [ex_mv hu hN hx] at h3 ⊢
    refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ (ex_ne x) ?_)
    rw [one_mul]
    calc _ = rat v u (ex x * rat u v (ex x)) * (ex x * rat u v (ex x)) := by ring
      _ = _ := h3
  rw [h2, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (slit_at hu hN hx).1)]
  rw [show lg x + Complex.log (rat u v (ex x)) + -Complex.log (rat u v (ex x)) = lg x by ring]
  exact up_lg hx.2.1

end Reg

theorem mv_inj (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) : InjOn (mv u v) (Reg η) := fun x hx y hy e => by
  rw [← mv_inv hu hv hN hx, e, mv_inv hu hv hN hy]

theorem mv_pole (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) : mv u v pole = pole := by
  have hp := pole_reg hN.2.1
  have h1 := rat_mul hu hv (q := pole) N17_2Chart.pole_mem (by rw [bb_pole]; exact one_ne_zero)
  rw [bb_pole, bb_pole, mul_one] at h1
  rw [mv_def hp.2.1, ex_pole, h1, Complex.log_one, add_zero, up_lg hp.2.1]

theorem rat_cont (E : ℂ) (hE : E ≠ 0) (hr : rat u v E ≠ 0) : ContinuousAt (rat u v) E ∧ DifferentiableAt ℂ (rat u v) E := by
  have hd : (-u⁻¹ - star (-v⁻¹)) - (star (-u⁻¹) - star (-v⁻¹)) * E ≠ 0 := fun h => hr (by unfold rat; rw [h, div_zero])
  have : DifferentiableAt ℂ (rat u v) E := by
    unfold rat
    refine DifferentiableAt.div ?_ ?_ hd
    · exact (differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id hE)
    · exact (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  exact ⟨this.continuousAt, this⟩

theorem mv_at (h0 : x ≠ pt 0) (hr : rat u v (ex x) ∈ Complex.slitPlane) : ContinuousAt (mv u v) x := by
  have h1 : ContinuousAt (fun x => up (lg x + Complex.log (rat u v (ex x)))) x := by
    refine up_cont.continuousAt.comp ((continuousAt_const.mul (continuousAt_wc h0)).add ?_)
    refine ContinuousAt.clog ?_ hr
    exact ContinuousAt.comp (g := rat u v) (rat_cont _ (ex_ne x) (Complex.slitPlane_ne_zero hr)).1 (continuousAt_ex h0)
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with y hy
  exact (mv_def hy).symm

theorem mv_cont (hu : u ∈ H) (hN : Near u v η) : ContinuousOn (mv u v) (Reg η) := fun _ hx =>
  (mv_at hx.2.1 (slit_at hu hN hx).1).continuousWithinAt

theorem ex_half (h : x ∈ half) : ‖ex x‖ < 1 := by
  obtain ⟨w, hw, rfl⟩ := h
  have h0 : w ≠ 0 := N59_2Fin.ne_zero_of_H hw
  rw [ex_pt h0]; exact N59_2Fin.norm_ec_lt hw

theorem ex_norm_one (h : x ∈ closure half) (h0 : x ≠ pt 0) (hn : x ∉ half) : ‖ex x‖ = 1 := by
  rcases N5_2Fin.closure_half_cases' h with ⟨w, hw, e⟩ | rfl | ⟨t, rfl⟩
  · exact absurd ⟨w, hw, e⟩ hn
  · show ‖ex pole‖ = 1; rw [ex_pole, norm_one]
  · have ht : (t : ℂ) ≠ 0 := fun h => h0 (congrArg pt h)
    show ‖ex (pt t)‖ = 1
    rw [ex_pt ht, N59_2Fin.coverTurn_real]; exact Complex.norm_exp_ofReal_mul_I _

theorem half_iff (h : x ∈ closure half) (h0 : x ≠ pt 0) : x ∈ half ↔ ‖ex x‖ < 1 :=
  ⟨ex_half, fun h1 => by_contra fun h2 => by rw [ex_norm_one h h0 h2] at h1; exact lt_irrefl _ h1⟩

theorem cover_half (hu : u ∈ H) (hx : x ∈ closure half) (h0 : x ≠ pt 0) : coverOut u x ∈ half ↔ x ∈ half := by
  rw [half_iff hx h0, ex_bb hu h0]
  have hq := cover_mem hu hx h0
  constructor
  · rintro ⟨w, hw, e⟩; rw [← e]; exact bb_norm_lt (dual_seed hu).1 hw
  · intro h
    rcases N5_2Fin.closure_half_cases' hq with ⟨w, hw, e⟩ | e | ⟨t, e⟩
    · exact ⟨w, hw, e⟩
    · rw [e] at h; change ‖bb _ pole‖ < 1 at h; rw [bb_pole, norm_one] at h; exact absurd h (lt_irrefl _)
    · rw [e, bb_norm_real (dual_seed hu).1] at h; exact absurd h (lt_irrefl _)

/-- The interior goes to the interior. -/
theorem mv_half (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) (hx : x ∈ Reg η) : mv u v x ∈ half ↔ x ∈ half := by
  rw [← cover_half hv (mv_mem hu hv hN hx) (mv_ne hx.2.1), cover_mv hu hv hN hx, cover_half hu hx.1 hx.2.1]

/-- **The comparison map is conformal inside.** -/
theorem mv_diff (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) {z : ℂ} (hx : pt z ∈ Reg η) (hz : z ∈ H) :
    mv u v (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord (mv u v)) z := by
  have h1 : mv u v (pt z) ∈ half := (mv_half hu hv hN hx).2 ⟨z, hz, rfl⟩
  have hp : mv u v (pt z) ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ h1)
  refine ⟨hp, ?_⟩
  have hz0 : z ≠ 0 := N59_2Fin.ne_zero_of_H hz
  set T : ℂ → ℂ := fun w => coverTurn w + Complex.log (rat u v (Complex.exp (coverTurn w))) with hT
  have hf : ∀ w : ℂ, w ≠ 0 → mv u v (pt w) = up (T w) := fun w hw => by
    have h2 : pt w ≠ pt 0 := N59_2Fin.pt_ne hw
    rw [mv_def h2, ex_pt hw]
    congr 1
    show Complex.I * wc (pt w) + _ = coverTurn w + _
    rw [N59_2Fin.wc_pt hw]; unfold coverTurn; ring
  have hT0 : T z ≠ 0 := fun h => hp (by rw [hf z hz0, h, up_zero])
  have hs := (slit_at hu hN hx).1
  rw [ex_pt hz0] at hs
  have ht : DifferentiableAt ℂ coverTurn z := by unfold coverTurn; exact (differentiableAt_const _).div differentiableAt_id hz0
  have hTd : DifferentiableAt ℂ T z := by
    refine ht.add (DifferentiableAt.clog ?_ hs)
    exact DifferentiableAt.comp z (rat_cont _ (Complex.exp_ne_zero _) (Complex.slitPlane_ne_zero hs)).2 ht.cexp
  have hd : DifferentiableAt ℂ (fun w => -(-Complex.I * T w)⁻¹) z :=
    ((hTd.const_mul _).inv (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hT0)).neg
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz0, hTd.continuousAt.eventually_ne hT0] with w hw hw'
  show value (mv u v (pt w)) = _
  rw [hf w hw]
  unfold up
  rw [N59_2Fin.exchange_of_ne (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hw')]
  rfl

end IGBlueprint.Lib.N49_5Fin
