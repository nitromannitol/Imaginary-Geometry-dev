import IGBlueprint.Lib.N72_8FinWca
import IGBlueprint.Lib.N72_8FinDryDefs

/-!
# Node 72.8: `CarryStep` from the weaker text `DiskRayL`

`WallMeet` allows each angle `ang p s m n`, so the exact angle `0` of `DiskRay` is not needed: with the angle `lat p m n / chi` in the disk the frame has the angle `ang p s (j + m) (j + n)`.
`ball_aeL`, `runs_of_conL`: adapted copies of `Wca.ball_ae`, `Wca.runs_of_con` (task U8WC). **`carryStepL : DiskRayL → ChartRay → WallMeet`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good Root hK0 T Rec used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (one dfl rcd fut crc)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N72_7Fin.Fnr (Fm emb_val)
open Lst (bar fm_H)
open Wca

variable {p : ConeProfile} {e : N72_2Fin.Frame} {z : Rec} {c : ℂ} {r : ℝ} {ω : ℂ → ℝ} {j : ℤ} {x : DiskPair} {d : IGBlueprint.ConeCollision} {S : WalkTests} {s : Side}

/-- **The walls run in the chart along listed rays of the frame.** -/
def ConL (p : ConeProfile) (e : N72_2Fin.Frame) (z : ℕ → ℂ) (s : Side) (c : ℂ) (r : ℝ) (j : ℤ) (x : DiskPair) : Prop :=
  AllGen (drv p x) → Tendsto (Lst.bar (drv p x)).tip atTop (𝓝 0) → ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) (Lst.bar (drv p x)) Y Z q V →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∈ ball c r, (Z s).run t = pt w → ∃ m n : ℤ, ∃ i, ∃ σ ∈ Lv (dual p.K) (ang p s (j + m) (j + n)) (dat p e) (z i) (out p e x),
      Germ (fun v => Fp e (rcd p x) (value ((Z s).run v))) (Xr (dual p.K) (ang p s (j + m) (j + n)) (dat p e) (z i) (out p e x)) t σ

theorem ang_lat (p : ConeProfile) (s : Side) (j m n : ℤ) : ang p s (j + m) (j + n) - lat p m n / chi (dual p.K) = ang p s j j - 0 := by
  unfold ang lat; push_cast; ring

theorem ball_aeL (h1 : DiskRayL) (h2 : ChartRay) (hp : Fit p) (he : e.Good p) (hω : ContinuousOn ω (points e.overlap)) (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z)
    (hread : ∀ h : DiskField, coordField e.overlap (Gc e) e.θ (chi p.K) (e.field h) =
      restrictField e.overlap h + regular e.overlap (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖))
    {z : ℕ → ℂ} (hz : denseList hWin z) (s : Side) (hr0 : 0 < r) (hr : r < 1/2) (hcB : closedBall c r ⊆ H) (k : ℕ) (j : ℤ) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → rcd p x ∈ Gd e ω c r k j → ConL p e z s c r j x := by
  have := N72_4Fin.prob_marked hp
  have hB : ball c r ⊆ H := ball_subset_closedBall.trans hcB
  obtain ⟨ρ, u, mρ, mu, eρ, hF, hu, hcond⟩ := cut_law hp
  have mB : MeasurableSet (ρ ⁻¹' Fus) := mρ meas_fus
  by_cases h0 : markedLaw p (ρ ⁻¹' Fus) = 0
  · filter_upwards [hF, measure_eq_zero_iff_ae_notMem.1 h0] with x a b hf
    exact absurd (a hf) b
  obtain ⟨hi, hlaw⟩ := hcond h0
  set ν := ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Fus) with hν
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure h0
  have ac : ν ≪ markedLaw p := cond_absolutelyContinuous
  obtain ⟨b, hb, P, hP, hP1, hP2, hP3, hP4⟩ := h1 p hp s c r hr0 hr hcB
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  obtain ⟨Q, hQ, Q1, Q2, Q3, Q4, Q5⟩ := exists_glue (Γ := HField) (ν := ν) mρ.aemeasurable (mu.mono_ac ac) hi (P := P) (hP1.trans hlaw.symm)
  -- from the law of the pair to the glued law
  have up : ∀ {C : DiskPair → Prop}, (∀ᵐ x ∂markedLaw p, C x) → ∀ᵐ y ∂Q, C y.1 := fun {C} h => by
    have h' : ∀ᵐ x ∂Q.map Prod.fst, C x := by rw [Q1]; exact ac.ae_le h
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  have mo : AEMeasurable (out p e) (markedLaw p) := (N56_9Fin.meas_out _).comp_aemeasurable he.meas
  have mh : AEMeasurable (fun y : DiskPair × HField => out p e y.1) Q := by
    have : AEMeasurable (out p e) (Q.map Prod.fst) := by rw [Q1]; exact mo.mono_ac ac
    exact this.comp_measurable measurable_fst
  have lh : Q.map (fun y : DiskPair × HField => out p e y.1) ≪ (dat p e).law := by
    refine Measure.AbsolutelyContinuous.mk fun S mS hS => ?_
    rw [Measure.map_apply_of_aemeasurable mh mS]
    have a1 : ∀ᵐ x ∂markedLaw p, out p e x ∉ S := out_ae he (measure_eq_zero_iff_ae_notMem.1 hS)
    exact measure_eq_zero_iff_ae_notMem.2 (up a1)
  have hgen : ∀ᵐ x ∂markedLaw p, AllGen x.1.W := N72_3Fin.pairStep p hp _ ((N72_3Fin.ae_all used72 hp).mono fun r h => h.2.gen)
  have hsh : ∀ {y : Rec}, y ∈ Gd e ω c r k j → Sht e.overlap ω c r j y := fun hy => sht_of_gd hω hA hr0 hB hy
  -- the two fields
  have hfld : ∀ᵐ y ∂Q, ρ y.1 ∈ Gd e ω c r k j → restrictField (win (ball c r)) y.2 =
      coordField (win (ball c r)) (Fp e (ρ y.1)) (arc e (ρ y.1)) (chi (dual p.K)) (shift (out p e y.1) ((ang p s j j - 0) * chi (dual p.K))) := by
    filter_upwards [Q2 {y | restrictField (win (ball c r)) y.2 = dfl p 0 y.1.2 s (win (ball c r))} hP3, up hgen, up eρ, up hu] with y a1 a2 a3 a4 hy
    have a1' : restrictField (win (ball c r)) y.2 = dfl p 0 (u y.1).2 s (win (ball c r)) := a1
    have hS := hsh hy
    rw [a3] at hS ⊢
    obtain ⟨b1, b2, b3⟩ := rcd_maps (p := p) (x := y.1) a2.cont
    have e1 : (fut p y.1).1.W 0 = y.1.1.W (T p y.1.1) := by
      show y.1.1.W (_ + 0) = _
      rw [add_zero]; rfl
    have hpt : points (win (ball c r)) = ball c r := Rid.ball_pts _ _
    have e2 := Slr.dfl_turn p (y.1.1.W (T p y.1.1)) (-(y.1.1.W (T p y.1.1))) (Lst.cst p * y.1.1.W (T p y.1.1)) (fut p y.1).2 s (B := win (ball c r)) (by rw [hpt]; exact hB)
      (by rw [hpt]; exact Slr.crc_inj_any _ hr)
    rw [neg_neg, add_neg_cancel, Lst.cst_eq hp, show -(chi (dual p.K) + p.circular.strength p.K) * -(y.1.1.W (T p y.1.1)) -
      (chi (dual p.K) + p.circular.strength p.K) * y.1.1.W (T p y.1.1) = 0 by ring, N21_2Fin.shift_zero] at e2
    rw [a1', a4.2, e1, Lst.cst_eq hp, e2, fld_same hp he hω hA hread hr hB hS s a2 b1 b2 b3]
    unfold coordField
    refine N14_1.pullAdd_congrOn (fun w hw => ?_) (fun w _ => rfl) _
    rw [hpt] at hw; exact (fp_eq hS hw).symm
  have key := ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : ℤ => h2 (dual p.K) (N47_2Fin.dual_flowing hp.1.1) (lat p m n / chi (dual p.K)) (ang p s (j + m) (j + n)) b (dat p e) hb (N47_2Fin.outerSteps_valid p.K e.word) z z hz hz (DiskPair × HField) Rec Q
    (fun y => ρ y.1) Prod.snd (fun y => out p e y.1) (mρ.comp measurable_fst).aemeasurable measurable_snd.aemeasurable mh Q4 (Q3 ▸ hP2) lh c r hWin (Gd e ω c r k j)
    (Fp e) (arc e) hr0 hB subset_rfl (meas_gd hω hr0 hB k j) (fun w hw => meas_fp he (hB hw)) (fun y hy => fp_facts he (hsh hy) hr hB) (by rw [ang_lat p]; exact hfld)
  have fin : ∀ᵐ y ∂Q, ρ y.1 ∈ Gd e ω c r k j → ρ y.1 = rcd p y.1 → ConL p e z s c r j y.1 := by
    filter_upwards [key, Q2 {y | AllGen y.1.1.W → Tendsto (Lst.bar y.1.1.W).tip atTop (𝓝 0) → WallsRunL p b z y.2 y.1.1.W s (ball c r)} (hP4 z hz), up hu]
      with y a1 a2 a3 hy hr1 g1 g2 Y Z q V hR t ht w hw hZ
    have a2' : AllGen (u y.1).1.W → Tendsto (Lst.bar (u y.1).1.W).tip atTop (𝓝 0) → WallsRunL p b z y.2 (u y.1).1.W s (ball c r) := a2
    rw [a3.1] at a2'
    obtain ⟨m, n, i, τ, hτ, hG⟩ := a2' g1 g2 Y Z q V hR t ht w hw hZ
    have hpos := hG.pos
    have hin : Xr (dual p.K) (lat p m n / chi (dual p.K)) b (z i) y.2 τ ∈ ball c r := by
      rw [hpos]
      show value ((Z s).run t) ∈ _
      rw [hZ]; exact hw
    obtain ⟨i', σ, hσ, hG'⟩ := a1 m n hy i τ hτ hin
    rw [hr1] at hG'
    exact ⟨m, n, i', σ, hσ, (N65_4Fin.germ_map hG _).trans hG'⟩
  have fin' := ae_of_cond mB (Q5 (fun x => ρ x ∈ Gd e ω c r k j → ρ x = rcd p x → ConL p e z s c r j x) fin)
  filter_upwards [fin', hF, eρ] with x a1 a2 a3 hf hx
  exact a1 (a2 hf) (by rw [a3]; exact hx) a3

/-- **From the wall to the bank** (not random). -/
theorem runs_of_conL (hp : Fit p) (he : e.Good p) (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z) (hω : ContinuousOn ω (points e.overlap)) {zz : ℕ → ℂ} (hg : Good p x.1)
    (hs : shape p x (banks p x)) (hd : Cur p S x d)
    (hC : ∀ (k : ℕ) (r : ℚ) (n : ℕ) (j : ℤ), 0 < (r : ℝ) → (r : ℝ) < 1/2 → closedBall (ctr k) r ⊆ H → rcd p x ∈ Gd e ω (ctr k) r n j → ConL p e zz s (ctr k) r j x)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hcs : (banks p x s).run c = seam d s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) (hi : (banks p x s).run t ∈ d.embed '' half)
    (hO : coneProjection ((banks p x s).run t) ∈ e.O) : ∃ m n : ℤ, ∃ i, Runs p e x (ang p s m n) (zz i) (banks p x s) t := by
  have g := hg.sound.gen
  obtain ⟨φ, f1, f2, f3, f4⟩ := Lst.bank_clock hg hp hs hd hc hcs
  have hemb : ∀ y ∈ H, d.embed (pt y) = pt (Fm x.1.W (T p x.1) y) := fun y hy => Rra.eq_pt_of_value (fm_H g hy) (emb_val hg hd.rcd (le_of_lt hy))
  obtain ⟨-, ⟨w, hw, rfl⟩, hw1⟩ := hi
  have ht' : t ∈ Icc 0 c := Ioo_subset_Icc_self ht
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, (d.walls s).run u ∈ closure half := fun u hu => (hd.root.walls s).2.2.1.trans hd.root.sub ⟨u, hu, rfl⟩
  have hw0 : (d.walls s).run (φ t) = pt w := N72_6Fin.emb_inj hg hd.rcd (hcl _ (Ioo_subset_Icc_self (f3 ht))) (subset_closure ⟨w, hw, rfl⟩) ((f4 t ht').trans hw1.symm)
  -- the point is in the window
  have hP := fm_H (T := T p x.1) g hw
  obtain ⟨b1, -, b3⟩ := rcd_maps (p := p) (x := x) g.cont
  have e1 : Complex.exp (coverTurn (Fm x.1.W (T p x.1) w)) = prj (rcd p x) w := by
    rw [← Goi.proj_plane hP, Slr.proj_fm g hw]; unfold prj cc; rw [b1, b3]
  have hwO : prj (rcd p x) w ∈ points e.overlap := by
    have h1 : pt (prj (rcd p x) w) ∈ e.O ∩ disc := by
      rw [← e1]
      refine ⟨?_, _, ?_, rfl⟩
      · rw [← N72_6Fin.cone_pt (Goi.ne0 hP), ← hemb w hw, hw1]; exact hO
      · show _ ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact N72_6Fin.Car.turn_neg hP
    rw [← he.inter] at h1
    obtain ⟨y, hy, e2⟩ := h1
    exact OnePoint.coe_injective e2 ▸ hy
  obtain ⟨k, r, n, j, r0, r1, r2, r3, r4⟩ := pick_ball hA hw hwO
  have hB : ball (ctr k) r ⊆ H := ball_subset_closedBall.trans r2
  have hSh := sht_of_gd hω hA r0 hB r4
  -- the driver from `0`
  have hw' := N61_2Fin.whole_rest ⟨hg.sound.life, hg.sound.valid, hg.sound.zero, hg.sound.cont⟩ g (T p x.1)
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root (u := fut p x) rfl rfl rfl
  have hR := N72_4Fin.root_u (u := (bar (fut p x).1.W, (fut p x).2)) ⟨hF.recs, hF.W, hF.field, hF.start, hF.finish, hF.sub, hF.path, hF.root⟩
  have g' : AllGen (fut p x).1.W := N28_1Fin.allGen_shift g (T p x.1)
  have e3 : (fun u => -(fut p x).1.W 0 + (fut p x).1.W u) = drv p x := funext fun u => add_comm _ _
  have g1 : AllGen (drv p x) := by have := N68_3Fin.allGen_turn g' (-(fut p x).1.W 0); rwa [e3] at this
  have hlim : Tendsto (bar (fut p x).1.W).tip atTop (𝓝 0) := hw'.lim
  have g2 : Tendsto (bar (drv p x)).tip atTop (𝓝 0) := by
    have h1 := (N68_3Fin.rot_whole (N72_3Fin.Roo.whole_of (r := bar (fut p x).1.W) g' hlim rfl) g' (-(fut p x).1.W 0)).lim
    unfold Radial.tip at h1 ⊢
    rwa [show (N68_3Fin.rot (-(fut p x).1.W 0) (bar (fut p x).1.W)).W = (bar (drv p x)).W from e3] at h1
  have hR' := N72_3Fin.Roo.root_turn (r := bar (drv p x)) (s := bar (fut p x).1.W) (b := (fut p x).1.W 0) g1 g2 (funext fun u => by
    show (fut p x).1.W u = (fut p x).1.W 0 + ((fut p x).1.W u + -(fut p x).1.W 0); ring) hR
  obtain ⟨m, l, i, σ, hσ, hG⟩ := hC k r n j r0 r1 r2 r4 g1 g2 d.future d.walls d.foot d.lastDisk hR' (φ t) (f3 ht) w r3 hw0
  -- the bank and the wall
  refine ⟨j + m, j + l, i, σ, hσ, Germ.trans (y := fun v => Fp e (rcd p x) (value ((d.walls s).run v))) ?_ hG⟩
  have hnear : ∀ᶠ v in 𝓝 t, v ∈ Icc 0 c ∧ (d.walls s).run (φ v) ∈ pt '' ball (ctr k) r := by
    have h1 : Icc 0 c ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h2 : ContinuousAt (fun v => (d.walls s).run (φ v)) t := (N17_2Window.continuous_run _).continuousAt.comp (f1.continuousAt h1)
    exact (eventually_mem_set.2 h1).and (h2.eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (show (d.walls s).run (φ t) ∈ _ by rw [hw0]; exact ⟨w, r3, rfl⟩)))
  obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  rw [Real.closedBall_eq_Icc] at h3
  have hI : Icc (t - ε) (t + ε) ⊆ Icc 0 c := fun v hv => (h3 hv).1
  refine ⟨ε, hε, φ, rfl, f1.mono hI, f2.mono hI, fun v hv => ?_⟩
  obtain ⟨h4, y, hy, h5⟩ := h3 hv
  show Fp e (rcd p x) (value ((d.walls s).run (φ v))) = value (tof e ((banks p x s).run v))
  rw [← f4 v h4, ← h5, hemb y (hB hy), tof_fm he g (hB hy) (hSh.1 hy)]
  exact fp_eq hSh hy

/-- **`CarryStep` with the weaker text.** -/
theorem carryStepL : DiskRayL → ChartRay → WallMeet := by
  intro h1 h2 p hp e he z hz S hS
  obtain ⟨ω, hω, hA, -, hread⟩ := he.read
  have key : ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ (s : Side) (k : ℕ) (r : ℚ) (n : ℕ) (j : ℤ), 0 < (r : ℝ) → (r : ℝ) < 1/2 → closedBall (Wca.ctr k) r ⊆ H →
      x.1.fullFusion (N72_3Fin.markedWord p) (N72_3Fin.T p x.1) → N72_4Fin.rcd p x ∈ Wca.Gd e ω (Wca.ctr k) r n j → ConL p e z s (Wca.ctr k) r j x := by
    have _ := N62_8Fin.countable_side
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun k => ae_all_iff.2 fun r => ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    by_cases hr : 0 < (r : ℝ) ∧ (r : ℝ) < 1/2 ∧ closedBall (Wca.ctr k) r ⊆ H
    · filter_upwards [ball_aeL h1 h2 hp he hω hA hread hz s hr.1 hr.2.1 hr.2.2 n j] with x hx _ _ _ using hx
    · exact ae_of_all _ fun x a b c => (hr ⟨a, b, c⟩).elim
  filter_upwards [key, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x a1 a2 hf hs d hd s c hc hcs r hr hi hO
  exact runs_of_conL hp he hA hω (a2 hf) hs hd (fun k r n j r0 r1 r2 h => a1 s k r n j r0 r1 r2 hf h) hc hcs hr hi hO


end IGBlueprint.Lib.N72_8Fin.Dry
