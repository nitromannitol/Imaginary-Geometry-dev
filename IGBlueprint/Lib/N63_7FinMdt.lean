import IGBlueprint.Lib.N63_7FinPol
import IGBlueprint.Lib.N63_7FinDefs
import IGBlueprint.Lib.N57_2FinAer

/-!
# Node 63.7, `MainStep`: the deterministic part

`main_det`: if after small times `T n` the completed arrival of the later field is its bank, and 63.6 holds for the two arrivals, then the completed
arrival of a root word is its bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Is Rcut Stp liftC)
open IGBlueprint.Lib.N49_2Fin (FineR ix lvl ul cr)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- `compatible` of 63.6 for the two ends of the cut. -/
theorem cmp' {K : ℝ} {s : Side} {c : OneCut} {ρ R : ℝ} (hK : narrow K) (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) (hu : ‖(c.u)⁻¹‖ < R) (θ : ℝ)
    (g : HField) : N63_6Fin.Comp (Ea R) (Eb c R) Ob (outwardArrival K (s.rootWord K) c.u θ g) (outwardArrival K .bare c.v θ (c.field K g)) :=
  cmp hK h hR hRρ hu θ g

/-- Early tips are outside a half-disk. -/
theorem early_out {r : Radial} {v : ℂ} (hw : Whole r) (hA : AllGen r.W) (hv : v ∈ H) (h0 : r.W 0 = 2 * v.arg) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ t < δ, toOut v (pt (r.tip t)) ∉ (Ea R).room Ob := by
  have h1 : Continuous fun t => toOut v (pt (r.tip t)) :=
    N17_2Rev.continuous_exchange.comp ((N59_2Fin.continuous_diskToHalf v hv).comp (OnePoint.continuous_coe.comp hw.tip_cont))
  have h2 : toOut v (pt (r.tip 0)) = pole := by
    rw [← N57_2Fin.lc_exp hA v h0, N57_2Fin.lc_zero hA, mul_zero, Complex.exp_zero, mul_one, out_base hv]
  have h3 : IsOpen (pt '' closedBall (0:ℂ) R)ᶜ := (ball_closed R).isOpen_compl
  have h4 : (fun t => toOut v (pt (r.tip t))) ⁻¹' (pt '' closedBall (0:ℂ) R)ᶜ ∈ 𝓝 (0:ℝ≥0) := (h3.preimage h1).mem_nhds (by
    show toOut v (pt (r.tip 0)) ∉ _
    rw [h2]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h)
  obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 h4
  refine ⟨ε.toNNReal, Real.toNNReal_pos.2 hε, fun t ht h6 => ?_⟩
  obtain ⟨z, h7, -, h8⟩ := (room_a hR).1 h6
  refine h5 (show t ∈ ball (0:ℝ≥0) ε from ?_) ⟨z, mem_closedBall_zero_iff.2 h8.le, h7.symm⟩
  rw [mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
  exact Real.lt_toNNReal_iff_coe_lt.1 ht

theorem joined_start {a : Arrival} (h : N63_6Fin.Pcs a) {j : ℕ} (hj : j ≤ a.turns + 1) : (N63_6Fin.joined a j).start = pt a.z := by
  induction j with
  | zero => exact h.slit.start
  | succ j ih => rw [N63_6Fin.joined_succ, N43_3Fin.join_start (h.glue (by omega))]; exact ih (by omega)

variable {K : ℝ} {s : Side} {v : ℂ} {g : HField} {T : ℕ → ℝ≥0} {Z : BankPair} {e : Side}

theorem main_det (hK : narrow K) (hv : v ∈ H) (hF : FineR s v (RR K s v g)) (hA : AllGen (RR K s v g).W)
    (hc : ∀ ε > 0, ∃ t < ε, Rcut (RR K s v g) t) (hT : Tendsto T atTop (𝓝 0)) (hl : ∀ᶠ n in atTop, (cr K s v g (T n)).gap = lvl s n)
    (hZ : Is Z (liftC (RR K s v g))) (hO : ContinuousOn (coverDisk v) Z.closed) {r' : ℕ → Radial} {Z' : ℕ → BankPair}
    (hS : ∀ᶠ n in atTop, Stp (RR K s v g) (T n) (r' n) (ul s n) (Z' n))
    (h636 : ∀ n, (cr K s v g (T n)).separated → ∀ E E' : SharedEnd, ∀ O,
      let a := outw K s v e g
      let b := outwardArrival K .bare (ul s n) (e.θ + π) ((cr K s v g (T n)).field K g)
      N63_6Fin.Comp E E' O a b → a.regularHit → b.regularHit → E.stop O (completed a) = E'.stop O (completed b))
    (h633 : ∀ n, (cr K s v g (T n)).separated →
      let b := outwardArrival K .bare (ul s n) (e.θ + π) ((cr K s v g (T n)).field K g)
      b.regularHit ∧ completed b = (Z' n e).map (coverOut (ul s n)))
    (ha : (outw K s v e g).regularHit) (hP : Pcp (outw K s v e g)) : completed (outw K s v e g) = (Z e).map (coverOut v) := by
  have hw := hF.whole'
  have oZ := out_cont hv hO e
  have hsub : ((Z e).map (coverOut v)).trace ⊆ closure half := by
    rw [N4_1.trace_map_compact (N9_8.isClosed_trace _).isCompact subset_rfl oZ]
    rintro _ ⟨q, hq, rfl⟩; exact cover_out hv (hZ.sub (N47_2Fin.walk_closed e hq))
  have hz : 0 ≤ (-v⁻¹).im := (N57_2Fin.neg_inv_mem hv).le
  refine lim_eq (hP.toPcs.joined le_rfl).1 hsub (done_pole hP) (bank_pole hw hA hv hF.start hc hZ hO e) (z := -v⁻¹) (z' := -v⁻¹) (joined_start hP.toPcs le_rfl)
    (bank_start hv hZ hO (N57_2Fin.lift_end hA hw) e) hz hz ?_
  refine Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop ‖v⁻¹‖] with R hR
  have hR0 : 0 < R := (norm_nonneg _).trans_lt hR
  -- the radius of the comparison
  obtain ⟨ρ, h1, h2, h3⟩ : ∃ ρ : ℝ, 2 * R < ρ ∧ Kd * ‖v⁻¹‖ < ρ ∧ ‖v⁻¹‖ < ρ / 2 :=
    ⟨max (2 * R) (max (Kd * ‖v⁻¹‖) (2 * ‖v⁻¹‖)) + 1, (le_max_left _ _).trans_lt (lt_add_one _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _), by
      have := (le_max_right (Kd * ‖v⁻¹‖) (2 * ‖v⁻¹‖)).trans (le_max_right (2 * R) _); linarith⟩
  have hB := base_ev hv hF hA hT hl h2 h3
  obtain ⟨δ, hδ, hout⟩ := early_out hw hA hv hF.start hR0
  obtain ⟨u, hu, hcu⟩ := hc δ hδ
  obtain ⟨n, ⟨⟨hCh, hS'⟩, hTn⟩, hln⟩ := (((hB.and hS).and (hT.eventually_lt_const hcu.1)).and hl).exists
  have hCh : Chd s (cr K s v g (T n)) ρ := hCh
  have hvn : (cr K s v g (T n)).v = ul s n := by unfold OneCut.v ul; rw [hln]
  have hsep := hCh.cu.sep
  obtain ⟨hb, h5⟩ := h633 n hsep
  have hC := cmp' hK hCh hR0 h1 hR (e.θ + π) g
  rw [hvn] at hC
  have h4 := h636 n hsep _ _ _ hC ha hb
  have hut : T n + (u - T n) = u := add_tsub_cancel_of_le hTn.le
  have h6 := stop_bank hCh hR0 h1 hR hw (hvn ▸ hS') hZ hO (tsub_pos_of_lt hTn) (by show Rcut _ (T n + _); rw [hut]; exact hcu)
    (by show toOut v (pt ((RR K s v g).tip (T n + _))) ∉ _; rw [hut]; exact hout u hu) e
  rw [hvn] at h6
  exact h4.trans ((congrArg _ h5).trans h6.symm)

end IGBlueprint.Lib.N63_7Fin
