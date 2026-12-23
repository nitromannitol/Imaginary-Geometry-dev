import IGBlueprint.Lib.N72_4FinUsePie
import IGBlueprint.Lib.N72_4FinUseCln
import IGBlueprint.Lib.N72_4FinUseClk
import IGBlueprint.Lib.N4_1ChainStage
import IGBlueprint.Lib.N10_5
import IGBlueprint.Lib.N5_4Transfer
import IGBlueprint.Lib.N40_4FinOwn
import InteractingSLE.Spec.ZhanGT4.D9Upper

/-!
# Node 72.4, the restarts: the size of the restart

`small_drive`: the driver and the time of a small piece. `unzip_le`: the inverse map moves points by a small amount. `later_small`: the restarted path stays small.
`go`: the part of the path after a restart is an ordinary graph in the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Carrier Sample later)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N63_6Fin (hd)
open QuantumZipper (fwdHull)

variable {X : Stage} {w : Word} {κ : ℝ} {T q : ℝ≥0}

theorem small_drive (h : Reg w X) (hl : (T : ℝ≥0∞) < X.life) (hκ : 0 < κ) (hη : ∀ s ≤ T, ‖X.η s‖ ≤ κ) :
    (∀ r ≤ T, |X.W r| ≤ 7 * κ) ∧ Real.sqrt T ≤ κ := by
  have hW := drv_c h
  have hW0 : X.toDrive.realDriver 0 = 0 := N4_1Chain.realDriver_zero h.zero
  rcases (zero_le (a := T)).eq_or_lt with h0 | h0
  · subst h0
    refine ⟨fun r hr => ?_, by simpa using hκ.le⟩
    rw [le_antisymm hr zero_le, h.zero, abs_zero]; positivity
  have hK : fwdHull X.toDrive.realDriver T ⊆ closedBall ((0 : ℝ) : ℂ) κ := by
    rw [N4_1Chain.trace_hull h.fr.1 h.zero h.cont h.gen hl.le le_rfl (.inr h0)]
    intro z hz
    rw [Complex.ofReal_zero, mem_closedBall_zero_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun R hR => ?_
    refine (mem_ball_zero_iff.1 (InteractingSLE.fillH_subset_ball (hκ.trans hR) ?_ hz)).le
    refine (closure_minimal ?_ isClosed_closedBall).trans (closedBall_subset_ball hR)
    rintro _ ⟨s, hs, rfl⟩
    exact mem_closedBall_zero_iff.2 (hη s hs.2)
  refine ⟨fun r hr => ?_, ?_⟩
  · have h1 := InteractingSLE.ZhanGT4.abs_driver_sub_le hW T.coe_nonneg hκ hK (by rw [hW0]; simpa using hκ.le)
      (s := (r : ℝ)) ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr⟩
    rw [sub_zero] at h1
    unfold Drive.realDriver at h1
    rwa [Real.toNNReal_coe] at h1
  · have h1 := InteractingSLE.HPHull.hcap_le_rad_sq ⟨_, InteractingSLE.isHPHull_fwdHull hW T.coe_nonneg⟩ hK
    rw [InteractingSLE.hcap_fwdHull hW hW0 T.coe_nonneg] at h1
    rw [Real.sqrt_le_left hκ.le]
    linarith [T.coe_nonneg]

theorem unzip_le (h : Reg w X) (hl : (T : ℝ≥0∞) < X.life) (hκ : 0 < κ) (hη : ∀ s ≤ T, ‖X.η s‖ ≤ κ) (hq : q ≤ T) {z : ℂ} (hz : z ∈ H) :
    ‖X.unzip q z‖ ≤ ‖z‖ + 176 * κ := by
  obtain ⟨h1, h2⟩ := small_drive h hl hκ hη
  have h3 := N5_4.norm_unzip_sub_le h.fr.1 h.zero (fun r hr => h1 r (hr.trans hq)) hz
  have h4 : Real.sqrt q ≤ κ := (Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 hq)).trans h2
  have h5 := norm_le_norm_add_norm_sub' (X.unzip q z) z
  linarith

/-- The restarted path stays small if the driver moves a little. -/
theorem later_small (R : N43_1Fin.Rst X (later X w q) q) {m : ℝ} {u : ℝ≥0} (hl : ((q + u : ℝ≥0) : ℝ≥0∞) < X.life)
    (hW : ∀ r ≤ u, |X.W (q + r) - X.W q| ≤ m) (hu : Real.sqrt u ≤ m) {s : ℝ≥0} (hs : s ≤ u) : ‖(later X w q).η s‖ ≤ 4 * m := by
  have hl' : (s : ℝ≥0∞) < (later X w q).life := by
    show _ < X.life - q
    refine lt_tsub_iff_right.2 ?_
    rw [← ENNReal.coe_add, add_comm]
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by gcongr)) hl
  have h1 := N10_5.norm_eta_le_of_lt R.gb R.Wb R.b0 (fun r hr => hW r (hr.trans hs)) hl'
  have h2 : Real.sqrt s ≤ m := (Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 hs)).trans hu
  linarith

/-! ### The restart -/

variable {k h h' r z Q a β : ℝ} {G : HField} {S U : Set Sample}

/-- The marks of the restart. -/
theorem reword_tw (X : Stage) (t : ℝ≥0) : X.reword (.adjacent h h') t = tw h h' (X.V .left 0 t - X.W t) (X.V .right 0 t - X.W t) := by
  simp [Stage.reword, Word.adjacent, tw, Drive.left, Drive.right, Word.ρL, Word.ρR]

/-- The restart is regular. -/
theorem later_ok (hX : Reg w X) (hG : N62_4.futureStage X q ∈ N4_6Gen.Gen) (ho : (X.reword w q).ordered) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life) :
    N43_1Fin.Rst X (later X w q) q ∧ Reg (X.reword w q) (later X w q) := by
  have R := N62_8Fin.later_rst hX hG hq0 hq
  refine ⟨R, N62_8Fin.later_reg hX hG hq0 hq ho fun s hs t ht hst => ?_⟩
  have h1 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
  have h2 : X.η (q + s) = X.η (q + t) := OnePoint.coe_injective ((h1 s).symm.trans ((congrArg (fun z => X.zipChart q (pt z)) hst).trans (h1 t)))
  have h3 : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) ≤ X.life - q → ((q + u : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun hu => by
    rw [ENNReal.coe_add]
    exact (add_le_add_right hu _).trans (add_tsub_cancel_of_le hq.le).le
  exact add_left_cancel (hX.inj (h3 hs) (h3 ht) h2)

/-- The past of a restart. -/
theorem past_of (hX : Reg w X) {b : Stage} (R : N43_1Fin.Rst X b q) : Past k G (X.active k G q) (X.zipChart q) (X.unzip q) fun z => -N40_4Fin.lg X q z where
  sem := by
    obtain ⟨h1, h2⟩ := R.unzip_spec
    refine ⟨h1, ?_, ?_, R.unzip_diff.congr fun y hy => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨v, hv, rfl⟩ e
      change X.zipChart q (pt y) = X.zipChart q (pt v) at e
      rw [h2 y hy, h2 v hv] at e
      rw [R.unzip_inj hy hv (OnePoint.coe_injective e)]
    · rintro _ ⟨y, hy, rfl⟩
      have h3 : X.unzip q y ∈ H \ fwdHull X.toDrive.realDriver q := R.unzip_image ▸ mem_image_of_mem _ hy
      exact ⟨_, h3.1, (h2 y hy).symm⟩
    · show value (X.zipChart q (pt y)) = _
      rw [h2 y hy]; rfl
  eqn := R.unzip_spec.2
  lift := N40_4Fin.lg_lift hX q
  fld := by
    show pullAdd _ _ _ _ = pullAdd _ _ _ _
    congr 1
    funext y
    show _ = -chi k * -N40_4Fin.lg X q y
    rw [neg_mul_neg]; rfl

/-- **A part of the path after a restart is an ordinary graph.** -/
theorem go (hU : N65_1Fin.MarkSet k U) (hSU : S ⊆ U) (hpol : ∀ p ∈ S, p.1.legal → Cln p.1 p.2.1) (hh : -2 < h) (hh' : -2 < h') (hX : Reg w X) (hl : X.life = ⊤)
    {θ : ℝ≥0 → ℝ} (hθ : Th X θ) (R : N43_1Fin.Rst X (later X w q) q) (hbr : Reg (X.reword w q) (later X w q))
    (hm : (X.reword w q, (X.liftedFuture q, X.active k G q)) ∈ S) (ha : a ≤ 0) (hβ : 0 ≤ β) (hr : 0 < r) (hL : Loc k h h' r S a β (X.active k G q))
    (hs : ∀ y ∈ H, ‖y‖ < r → ‖X.unzip q y‖ < Q) {f : Fld (hb z Q)}
    (hf : restrictField (N6_3Nest.semiCap Q).inside G = coordField (N6_3Nest.semiCap Q).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    {u : ℝ≥0} (hu : 0 < u) (hsm : ∀ s ≤ u, ‖(later X w q).η s‖ < r/4) :
    Rg k S f (nw h h' r a β) ((X.path.part (θ q) (θ (q + u))).map (translate (z : ℂ))) fun _ F C v =>
      ∃ y ∈ hd (1/2), pt ((later X w q).η u) = pt (ln r y) ∧ C.run v = pt (le y) ∧ F (pt (le y)) = translate (z : ℂ) (pt (X.η (q + u))) := by
  have hbl : (later X w q).life = ⊤ := by show X.life - q = ⊤; rw [hl]; exact ENNReal.top_sub_coe
  obtain ⟨θ', hθ'⟩ := exists_th hbr hbl
  have hp : X.liftedFuture q = (later X w q).path := N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
  rw [hp] at hm
  have hg := (hU.good _ (hSU hm)).1
  have e := rest_part R hθ hθ' hg.upper hu
  have hin : (later X w q).path.run '' Icc 0 (θ' u) ⊆ pt '' ball 0 (r/4) := by
    rw [hθ'.run_image]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, mem_ball_zero_iff.2 (hsm s hs.2), rfl⟩
  have ht : θ' u ∈ Ioo (0:ℝ) 1 := ⟨by rw [← hθ'.zero]; exact hθ'.mono hu, hθ'.lt u⟩
  have H := piece (z := z) hU hSU (fun p hp hl => (hpol p hp hl).1) hh hh' ha hβ hr (past_of (k := k) (G := G) hX R) (hSU hm) hL hs hf ht hin
  rw [← e, hθ'.run, N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift u] at H
  exact H

end IGBlueprint.Lib.N72_4Fin.Use
