import IGBlueprint.Lib.N72_8FinWcaFld
import IGBlueprint.Lib.N72_8FinLstFld
import IGBlueprint.Lib.N72_4FinAsm
import IGBlueprint.Lib.N61_1Joint
import IGBlueprint.Lib.N72_4FinLndLaw

/-!
# Node 72.8, `LandAcc`: the turns over the circle, read from the record

`Bad`: a measurable set of pairs (record, turn). Each section is a null set (`bad_sec`). For the record of a pair with a collision a turn off the section goes into the open half-plane under the
embedding (`off_bad`). `exc_skip`: the end of an excursion of a sample is a landing after a jump, in the sense of 61.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1RestartMean (recW measurable_recCode)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N72_3Fin (T Rec Good markedWord)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_exp em_nonneg)
open IGBlueprint.Lib.N72_4Fin (rcd)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open Wca (prj cc cc_eq cc_mem lastW meas_last rcd_maps)

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- The point above the turn `y`, at the height `1 / (n+1)`. -/
def up (n : ℕ) (y : ℝ) : ℂ := (y : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem up_im (n : ℕ) (y : ℝ) : (up n y).im = 1 / ((n : ℝ) + 1) := by
  unfold up
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

theorem up_mem (n : ℕ) (y : ℝ) : up n y ∈ H := by show 0 < (up n y).im; rw [up_im]; positivity

theorem up_lim (y : ℝ) : Tendsto (fun n => up n y) atTop (𝓝 (y : ℂ)) := by
  have h := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I |>.const_add (y : ℂ)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  exact h

theorem prj_meas (n : ℕ) : Measurable fun v : Rec × ℝ => prj v.1 (up n v.2) := by
  have h1 : Measurable fun v : Rec × ℝ => cc v.1 (up n v.2) := by
    have e : (fun v : Rec × ℝ => cc v.1 (up n v.2)) = fun v => Complex.exp (Complex.I * ((lastW v.1 : ℂ) + fullTurn * up n v.2)) := rfl
    rw [e]
    have m1 : Measurable fun v : Rec × ℝ => ((lastW v.1 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (meas_last.comp measurable_fst)
    have m2 : Measurable fun v : Rec × ℝ => up n v.2 := ((Complex.measurable_ofReal.comp measurable_snd).add_const _)
    exact Complex.measurable_exp.comp ((m1.add (m2.const_mul _)).const_mul _)
  have h := measurable_diskInvRead.comp ((measurable_recCode.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).prodMk h1))
  have e : (fun v : Rec × ℝ => prj v.1 (up n v.2)) = diskInvRead ∘ fun v : Rec × ℝ => (InteractingSLE.Sec2.Assembly.enc v.1.2.1.1, v.1.1, cc v.1 (up n v.2)) :=
    funext fun v => (ite_eq_left (cc_mem (up_mem n v.2))).symm
  rw [e]; exact h

/-- The pairs (record, turn) such that the turn does not go into the open disc. -/
def Rim : Set (Rec × ℝ) := {v | ∃ m N : ℕ, ∀ n, N ≤ n → ‖prj v.1 (up n v.2)‖ ≤ 1 - 1 / ((m : ℝ) + 1)}ᶜ

theorem rim_meas : MeasurableSet Rim := by
  unfold Rim
  refine MeasurableSet.compl ?_
  have e : {v : Rec × ℝ | ∃ m N : ℕ, ∀ n, N ≤ n → ‖prj v.1 (up n v.2)‖ ≤ 1 - 1 / ((m : ℝ) + 1)} =
      ⋃ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {v : Rec × ℝ | ‖prj v.1 (up n v.2)‖ ≤ 1 - 1 / ((m : ℝ) + 1)} := by
    ext v; simp only [mem_iUnion, mem_iInter]; rfl
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_le (prj_meas n).norm measurable_const

/-- **The bad pairs**: the part of `Rim` over the records for which it is a null set. -/
def Bad : Set (Rec × ℝ) := Rim ∩ {v | volume (Prod.mk v.1 ⁻¹' Rim) = 0}

theorem bad_meas : MeasurableSet Bad :=
  rim_meas.inter (((measurable_measure_prodMk_left rim_meas).comp measurable_fst) (measurableSet_singleton 0))

theorem bad_sec (r : Rec) : volume (Prod.mk r ⁻¹' Bad) = 0 := by
  by_cases h : volume (Prod.mk r ⁻¹' Rim) = 0
  · exact measure_mono_null (fun y hy => hy.1) h
  · exact measure_mono_null (fun y hy => (h hy.2).elim) measure_empty

/-! ### The record of a pair -/

theorem prj_em (g : AllGen x.1.W) {y : ℂ} (hy : 0 ≤ y.im) : prj (rcd p x) y = Complex.exp (Complex.I * em x.1.W (T p x.1) y) := by
  obtain ⟨b1, -, b3⟩ := rcd_maps (p := p) (x := x) g.cont
  rw [em_exp g hy]; unfold prj; rw [b1, cc_eq, b3]

theorem prj_nrm (g : AllGen x.1.W) {y : ℂ} (hy : 0 ≤ y.im) : ‖prj (rcd p x) y‖ = Real.exp (-(em x.1.W (T p x.1) y).im) := by
  rw [prj_em g hy, Complex.norm_exp]; congr 1; simp

theorem em_low (g : AllGen x.1.W) (y : ℝ) : 0 ≤ (em x.1.W (T p x.1) y).im :=
  (N23_1.radialCoverInv_spec g.cont (g.gen0 (T p x.1))).2.2.1 (em_nonneg (θ := x.1.W) (T := T p x.1) (by simp))

theorem nrm_lim (g : AllGen x.1.W) (y : ℝ) : Tendsto (fun n => ‖prj (rcd p x) (up n y)‖) atTop (𝓝 (Real.exp (-(em x.1.W (T p x.1) y).im))) := by
  have h1 : Tendsto (fun n => em x.1.W (T p x.1) (up n y)) atTop (𝓝 (em x.1.W (T p x.1) y)) := by
    have h2 : ContinuousWithinAt (em x.1.W (T p x.1)) {z | 0 ≤ z.im} y := em_cont g _ (by simp)
    exact h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨up_lim y, Eventually.of_forall fun n => le_of_lt (show 0 < (up n y).im from up_mem n y)⟩)
  refine ((Real.continuous_exp.tendsto _).comp ((Complex.continuous_im.tendsto _).comp h1).neg).congr fun n => ?_
  exact (prj_nrm g (le_of_lt (show 0 < (up n y).im from up_mem n y))).symm

theorem rim_iff (g : AllGen x.1.W) (y : ℝ) : (rcd p x, y) ∈ Rim ↔ (em x.1.W (T p x.1) y).im = 0 := by
  have hl := nrm_lim (p := p) g y
  have h0 := em_low (p := p) g y
  constructor
  · intro h
    by_contra hne
    have h1 : 0 < (em x.1.W (T p x.1) y).im := lt_of_le_of_ne h0 (Ne.symm hne)
    have h2 : Real.exp (-(em x.1.W (T p x.1) y).im) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (show Real.exp (-(em x.1.W (T p x.1) y).im) < 1 - 1 / ((m : ℝ) + 1) by linarith)))
    exact h ⟨m, N, fun n hn => (hN n hn).le⟩
  · rintro h ⟨m, N, hN⟩
    rw [h, neg_zero, Real.exp_zero] at hl
    have h1 := le_of_tendsto hl (eventually_atTop.2 ⟨N, hN⟩)
    have h2 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- **Off the bad set the turn goes into the open half-plane.** -/
theorem off_bad (hg : Good p x.1) (hd : d.record p x) (hN : N72_4Fin.harmonicNullIn d.chart (frontier disc)) {y : ℝ} (hy : (rcd p x, y) ∉ Bad) : d.embed (realPt y) ∈ half := by
  have g := hg.sound.gen
  have h1 : volume (Prod.mk (rcd p x) ⁻¹' Rim) = 0 := by
    refine measure_mono_null (fun u hu => ?_) (N72_4Fin.null_turns hN)
    have h2 := (rim_iff g u).1 hu
    have hc := N72_4Fin.cut_eq hd
    obtain ⟨-, -, -, -, a, -⟩ := hd.1
    show d.chart (IGBlueprint.ConeCollision.raw (realPt u)) ∈ frontier disc
    rw [a, hc, N72_4Fin.raw_cpt, N72_5Fin.frontier_disc_eq]
    have h3 := prj_em (p := p) g (y := (u : ℂ)) (by simp)
    obtain ⟨b1, -, b3⟩ := rcd_maps (p := p) (x := x) g.cont
    refine ⟨prj (rcd p x) u, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, prj_nrm g (by simp), h2, neg_zero, Real.exp_zero]
    · show pt _ = pt (radialInv x.1.W (T p x.1) (cis (x.1.W (T p x.1)) * cis (fullTurn * u)))
      unfold prj; rw [b1, cc_eq, b3]
      congr 3
      unfold cis fullTurn; congr 1; push_cast; ring
  have h2 : (em x.1.W (T p x.1) y).im ≠ 0 := fun h => hy ⟨(rim_iff g y).2 h, h1⟩
  have h3 : 0 < (em x.1.W (T p x.1) y).im := lt_of_le_of_ne (em_low g y) (Ne.symm h2)
  have h4 : (N72_7Fin.Fnr.Fm x.1.W (T p x.1) y) ∈ H := by
    show 0 < (N72_7Fin.Fnr.Fm x.1.W (T p x.1) y).im
    unfold N72_7Fin.Fnr.Fm
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h3 (Complex.normSq_pos.2 fun e => h2 (by rw [e]; rfl))
  exact ⟨_, h4, (Rra.eq_pt_of_value h4 (N72_7Fin.Fnr.emb_val hg hd (z := (y : ℂ)) (by simp))).symm⟩

/-! ### The excursions of a sample -/

/-- **The end of an excursion on the left is a landing after a jump.** -/
theorem exc_skip {X : Curve} {N : Set ℝ} (hX : X.Simple) (ho : N72_4Fin.Lnd.LandsOff N X) {α τ y : ℝ} (h0 : 0 ≤ α) (hατ : α < τ) (hτ : τ ≤ 1) (hy : y < 0)
    (hr : X.run τ = realPt y) (hh : ∀ u ∈ Ioo α τ, X.run u ∈ half) : N61_1.skips X .left τ y := by
  have hτI : τ ∈ unitInterval := ⟨h0.trans hατ.le, hτ⟩
  have hKc : IsClosed (X.run '' Icc 0 α) := (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run X).mono (Icc_subset_Icc le_rfl (hατ.le.trans hτ)))).isClosed
  have hyK : realPt y ∉ X.run '' Icc 0 α := by
    rintro ⟨r, h, e⟩
    rw [← hr] at e
    have := hX ⟨h.1, h.2.trans (hατ.le.trans hτ)⟩ hτI e
    linarith [h.2]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt)) y hyK
  refine ⟨⟨h0.trans_lt hατ, hτ⟩, hr, ?_, -y - δ, ?_, ?_⟩
  · show 0 < (-1 : ℝ) * y; linarith
  · show -y - δ < (-1 : ℝ) * y; linarith
  rintro z ⟨r, h, e⟩
  show (-1 : ℝ) * z ≤ _
  have hrα : r ≤ α := by
    by_contra hn
    exact N7_3Fin.realPt_not_half z (e ▸ hh r ⟨not_le.1 hn, h.2⟩)
  have hrI : r ∈ unitInterval := ⟨h.1, h.2.le.trans hτ⟩
  have hzK : realPt z ∈ X.run '' Icc 0 α := ⟨r, ⟨h.1, hrα⟩, e⟩
  by_contra hn
  have h1 : z ≤ y - δ := by
    by_contra h2
    refine hball ?_ hzK
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t', ht', e'⟩ := ho.order .left z y r (by show 0 < (-1 : ℝ) * y; linarith) (by show (-1 : ℝ) * y < -1 * z; linarith) hrI e ⟨τ, hτI, hr⟩
  have := hX ⟨ht'.1, ht'.2.le.trans hrI.2⟩ hτI (e'.trans hr.symm)
  linarith [ht'.2, h.2]

end IGBlueprint.Lib.N72_8Fin.Ljf
