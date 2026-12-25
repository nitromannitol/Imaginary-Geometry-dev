import IGBlueprint.Lib.PrintedR4AEndData
import IGBlueprint.Lib.PrintedR4AEndDrift
import IGBlueprint.Lib.PrintedR4AEndWord

/-!
# The processes of one coupling, restarted at a clock time, and the driver of the added solution

For a level `n` and a clock time `q` the stopped processes at the levels `n + k` give data for the
drift of the added force point. The drifts agree on growing intervals, so their integrals have a
limit, and the noise after the clock time plus that limit drives the solver of the random word.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open QuantumZipper.StrongMarkov (smPath smShift)
open InteractingSLE InteractingSLE.Girsanov
open InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2 InteractingSLE.Sec7.RandRestart
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndFamily

open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndMart
  IGBlueprint.PrintedIV.EndSigma

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {B W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω}
  {T : ℕ → Ω → ℝ≥0∞}

/-- What is fixed: one coupling with its stopping times and its noise for the larger filtration. -/
structure Ctx (a α β : ℝ) (z : ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (P : Measure Ω) (𝓕 𝓖 : Filtration ℝ≥0 mΩ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G H : Set Ω)
    (T : ℕ → Ω → ℝ≥0∞) : Prop where
  S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G
  h : Times 𝓖 G ζ H T
  hle : 𝓕 ≤ 𝓖
  hB : IsFilteredBrownianReal 𝓖 B P
  hH : ∀ᵐ ω ∂P, ω ∈ H

variable (c : Ctx a α β z xL xR ρL ρR P 𝓕 𝓖 B W VL VR ζ G H T)

include c in
/-- The clock of the noise free martingale. -/
theorem clock : EndClock.Data 𝓖 P (fun n ω => sig H T z B W VL VR xL xR n ω)
    (Mx a α β z xL xR ρL ρR H W VL VR) (sx z H W) :=
  clock_data c.S c.h c.hle c.hB c.hH

/-- The data of the drift at level `n + k`, started at the clock time `q` of level `n`. -/
def fam (n : ℕ) (q : ℝ≥0) (k : ℕ) : In 𝓖 where
  ξ := xiS H T z W (n + k)
  Wt := wS H T W (n + k)
  ck := fun s ω => sx z H W (min s (sig H T z B W VL VR xL xR (n + k) ω)) ω
  τ := fun ω => (clock c).tau n q ω
  ρ := fun ω => sig H T z B W VL VR xL xR (n + k) ω
  L := lev xL xR z (n + k)
  adξ := fun t => meas_xiS c.S c.h c.hle (n + k) t
  adW := fun t => meas_wS c.S c.h c.hle (n + k) t
  adk := fun t => (clock c).ads (n + k) t
  cξ := fun ω => cont_xiS c.S c.h (n + k) ω
  cW := fun ω => cont_wS c.S c.h (n + k) ω
  ckc := fun ω => (clock c).conts (n + k) ω
  pos := fun t ω => im_xiS_pos c.S c.h (n + k) t ω
  hτ := (clock c).isStoppingTime_tau n q
  hρ := (clock c).stop (n + k)
  le := fun ω => ((clock c).tau_le n q ω).trans (sig_mono c.S c.h ω (Nat.le_add_right n k))
  hL := by
    have h1 : 0 ≤ ∑ i, |xx xL xR i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h2 : 0 ≤ (z.im)⁻¹ := inv_nonneg.2 c.S.hz.le
    have h3 : (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold lev
    linarith
  him := fun ω s hs => by
    by_cases hω : ω ∈ H
    · have h1 := size_le c.S c.h (n + k) hω hs
      unfold size at h1
      have j : 0 ≤ ∑ i, jj H T W VL VR (n + k) i (min s (tau H T (n + k) ω)) ω :=
        Finset.sum_nonneg fun i _ => jj_nonneg _ _ _ _
      have v : 0 ≤ ∑ i, |vS H T VL VR (n + k) i s ω| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith [abs_nonneg (wS H T W (n + k) s ω), abs_nonneg (bS H T B (n + k) s ω),
        NNReal.coe_nonneg (min s (tau H T (n + k) ω))]
    · have e : xiS H T z W (n + k) s ω = z := by
        unfold xiS stp
        rw [if_neg hω]
      rw [e]
      have h1 : 0 ≤ ∑ i, |xx xL xR i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h3 : (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_nonneg _
      unfold lev
      linarith

theorem ext_fam (n : ℕ) (q : ℝ≥0) {k k' : ℕ} (hk : k ≤ k') (ω : Ω) :
    In.Ext (fam c n q k) (fam c n q k') ω := by
  have hm : sig H T z B W VL VR xL xR (n + k) ω ≤ sig H T z B W VL VR xL xR (n + k') ω :=
    sig_mono c.S c.h ω (Nat.add_le_add_left hk n)
  have hL : lev xL xR z (n + k) ≤ lev xL xR z (n + k') := by
    have : ((n + k : ℕ) : ℝ) ≤ ((n + k' : ℕ) : ℝ) := Nat.cast_le.2 (Nat.add_le_add_left hk n)
    unfold lev
    linarith
  have h1 : ∀ s ≤ sig H T z B W VL VR xL xR (n + k) ω, s ≤ tau H T (n + k) ω :=
    fun s hs => hs.trans (sig_le_tau _ _)
  have h2 : ∀ s ≤ sig H T z B W VL VR xL xR (n + k) ω, s ≤ tau H T (n + k') ω :=
    fun s hs => (hs.trans hm).trans (sig_le_tau _ _)
  refine ⟨rfl, hm, hL, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · change s ≤ sig H T z B W VL VR xL xR (n + k) ω at hs
    change xiS H T z W (n + k') s ω = xiS H T z W (n + k) s ω
    by_cases hω : ω ∈ H
    · rw [xiS_eq (n + k') hω (h2 s hs), xiS_eq (n + k) hω (h1 s hs)]
    · unfold xiS stp
      rw [if_neg hω, if_neg hω]
  · change s ≤ sig H T z B W VL VR xL xR (n + k) ω at hs
    change wS H T W (n + k') s ω = wS H T W (n + k) s ω
    unfold wS stp
    by_cases hω : ω ∈ H
    · rw [if_pos hω, if_pos hω, min_eq_left (h2 s hs), min_eq_left (h1 s hs)]
    · rw [if_neg hω, if_neg hω]
  · change s ≤ sig H T z B W VL VR xL xR (n + k) ω at hs
    change sx z H W (min s (sig H T z B W VL VR xL xR (n + k') ω)) ω
      = sx z H W (min s (sig H T z B W VL VR xL xR (n + k) ω)) ω
    rw [min_eq_left hs, min_eq_left (hs.trans hm)]

theorem hck_fam (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) (s : ℝ≥0) (h1 : (fam c n q k).τ ω ≤ s)
    (h2 : s ≤ (fam c n q k).ρ ω) :
    (fam c n q k).ck s ω - (fam c n q k).ck ((fam c n q k).τ ω) ω
      = ∫ r in ((fam c n q k).τ ω : ℝ)..s, 4 * (((fam c n q k).ξ r.toNNReal ω)⁻¹).im ^ 2 := by
  set τ := (fam c n q k).τ ω with hτ
  have h2' : s ≤ sig H T z B W VL VR xL xR (n + k) ω := h2
  have h3 : τ ≤ sig H T z B W VL VR xL xR (n + k) ω := h1.trans h2'
  change sx z H W (min s (sig H T z B W VL VR xL xR (n + k) ω)) ω
      - sx z H W (min τ (sig H T z B W VL VR xL xR (n + k) ω)) ω
    = ∫ r in (τ : ℝ)..s, clk (xiS H T z W (n + k) r.toNNReal ω)
  rw [min_eq_left h2', min_eq_left h3]
  by_cases hω : ω ∈ H
  · have hi : ∀ a b : ℝ, IntervalIntegrable
        (fun r : ℝ => clk (xiS H T z W (n + k) r.toNNReal ω)) volume a b := fun a b =>
      (cont_comp c.S c.h clk (fun w hw => cont_clk hw) (n + k) ω).intervalIntegrable _ _
    rw [sx_eq c.S c.h (n + k) hω (h2'.trans (sig_le_tau _ _)),
      sx_eq c.S c.h (n + k) hω (h3.trans (sig_le_tau _ _)),
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  · have hs : s = 0 := le_antisymm (h2'.trans_eq (sig_off (n + k) hω)) (zero_le)
    have ht : τ = 0 := le_antisymm (h3.trans_eq (sig_off (n + k) hω)) (zero_le)
    rw [hs, ht, sub_self, intervalIntegral.integral_same]

/-- The drift of level `n + k` as a function of real time. -/
def th (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) (r : ℝ) : ℝ := (fam c n q k).θ α β r.toNNReal ω

/-- The time up to which level `n + k` acts. -/
def sg (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  (fam c n q k).σ ((fam c n q k).side ω) ω

theorem sg_mono (n : ℕ) (q : ℝ≥0) (ω : Ω) : Monotone fun k => sg c n q k ω := fun _ _ hk =>
  In.σ_le_σ (ext_fam c n q hk ω)

theorem meas_th (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) : StronglyMeasurable (th c n q k ω) := by
  have he : (fam c n q k).side ω ≠ 0 := by
    rcases (fam c n q k).side_or ω with h | h <;> rw [h] <;> norm_num
  refine Measurable.stronglyMeasurable ?_
  unfold th In.θ
  refine Measurable.ite ?_ (((fam c n q k).cont_Fe α β he ω).measurable.comp
    measurable_real_toNNReal) measurable_const
  refine MeasurableSet.inter (measurableSet_lt measurable_const ?_)
    (measurableSet_le ?_ measurable_const)
  all_goals first
    | exact measurable_real_toNNReal
    | exact measurable_coe_nnreal_real.comp measurable_real_toNNReal
    | exact measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal

theorem th_agree (n : ℕ) (q : ℝ≥0) {k k' : ℕ} (hk : k ≤ k') (ω : Ω) {r : ℝ}
    (hr : r ∈ Icc 0 (sg c n q k ω : ℝ)) : th c n q k' ω r = th c n q k ω r := by
  have h : r.toNNReal ≤ sg c n q k ω :=
    (Real.toNNReal_le_toNNReal hr.2).trans_eq Real.toNNReal_coe
  exact In.θ_agree (ext_fam c n q hk ω) α β h

theorem exists_F (n : ℕ) (q : ℝ≥0) (ω : Ω) : ∃ F : ℝ → ℝ, Continuous F ∧
    ∀ t, 0 ≤ t → Tendsto (fun k => ∫ r in (0 : ℝ)..t, th c n q k ω r) atTop (𝓝 (F t)) := by
  refine exists_limit_drift' (c := fun k => (sg c n q k ω : ℝ))
    (C := fun k => (fam c n q k).bd α β) (E := (|β| + |α|) ^ 2) (fun k => meas_th c n q k ω)
    (fun k r => (fam c n q k).abs_θ_le α β _ _)
    (fun _ _ hk => NNReal.coe_le_coe.2 (sg_mono c n q ω hk)) (fun _ => NNReal.coe_nonneg _)
    (fun m k hk r hr => th_agree c n q hk ω hr) (fun k r hr => ?_) fun k t ht => ?_
  · exact if_neg fun h => not_lt.2 h.2 (Real.lt_toNNReal_iff_coe_lt.2 hr)
  · have h := (fam c n q k).quadInt_θ_le α β (hck_fam c n q k) t.toNNReal ω
    unfold quadInt at h
    rwa [Real.coe_toNNReal t ht] at h

/-- The limit of the integrals of the drifts. -/
def F (n : ℕ) (q : ℝ≥0) (ω : Ω) : ℝ → ℝ := Classical.choose (exists_F c n q ω)

theorem cont_F (n : ℕ) (q : ℝ≥0) (ω : Ω) : Continuous (F c n q ω) :=
  (Classical.choose_spec (exists_F c n q ω)).1

theorem tendsto_F (n : ℕ) (q : ℝ≥0) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => ∫ r in (0 : ℝ)..t, th c n q k ω r) atTop (𝓝 (F c n q ω t)) :=
  (Classical.choose_spec (exists_F c n q ω)).2 t ht

/-- The driver of the added solution. -/
def X (n : ℕ) (q : ℝ≥0) (ω : Ω) (t : ℝ≥0) : ℝ :=
  B ((clock c).tau n q ω + t) ω - B ((clock c).tau n q ω) ω
    + (F c n q ω (((clock c).tau n q ω + t : ℝ≥0) : ℝ) - F c n q ω ((clock c).tau n q ω : ℝ))

theorem cont_X (n : ℕ) (q : ℝ≥0) (ω : Ω) : Continuous (X c n q ω) := by
  have h : Continuous fun t : ℝ≥0 => (clock c).tau n q ω + t := continuous_const.add continuous_id
  exact (((c.S.Bc ω).comp h).sub continuous_const).add
    (((cont_F c n q ω).comp (NNReal.continuous_coe.comp h)).sub continuous_const)

theorem tendsto_X (n : ℕ) (q : ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun k => smPath (girsanovProcess B ((fam c n q k).θ α β))
      (fun ω => (clock c).tau n q ω) ω t) atTop (𝓝 (X c n q ω t)) := by
  have h : ∀ s : ℝ≥0, Tendsto (fun k => drift ((fam c n q k).θ α β) s ω) atTop
      (𝓝 (F c n q ω s)) := fun s => tendsto_F c n q ω (NNReal.coe_nonneg s)
  have e : (fun k => smPath (girsanovProcess B ((fam c n q k).θ α β))
        (fun ω => (clock c).tau n q ω) ω t)
      = fun k => B ((clock c).tau n q ω + t) ω - B ((clock c).tau n q ω) ω
        + (drift ((fam c n q k).θ α β) ((clock c).tau n q ω + t) ω
          - drift ((fam c n q k).θ α β) ((clock c).tau n q ω) ω) := by
    funext k
    simp only [smPath, smShift, girsanovProcess]
    ring
  rw [e]
  exact tendsto_const_nhds.add ((h _).sub (h _))

/-- Up to the time up to which level `n + k` acts, the driver is the noise plus its drift. -/
theorem X_eq (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) {t : ℝ≥0}
    (ht : (clock c).tau n q ω + t ≤ sg c n q k ω) :
    X c n q ω t = B ((clock c).tau n q ω + t) ω - B ((clock c).tau n q ω) ω
      + ∫ r in ((clock c).tau n q ω : ℝ)..(((clock c).tau n q ω + t : ℝ≥0) : ℝ),
          th c n q k ω r := by
  have key : ∀ s : ℝ≥0, s ≤ sg c n q k ω → F c n q ω s = ∫ r in (0 : ℝ)..s, th c n q k ω r := by
    intro s hs
    refine tendsto_nhds_unique (tendsto_F c n q ω (NNReal.coe_nonneg s))
      (tendsto_atTop_of_eventually_const (i₀ := k) fun j hj => ?_)
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg s)] at hr
    exact th_agree c n q hj ω ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 hs)⟩
  have hi : ∀ a b : ℝ, IntervalIntegrable (th c n q k ω) volume a b := fun a b => by
    refine (intervalIntegrable_const (c := (fam c n q k).bd α β)).mono_fun'
      (meas_th c n q k ω).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    show ‖th c n q k ω r‖ ≤ (fam c n q k).bd α β
    rw [Real.norm_eq_abs]
    exact (fam c n q k).abs_θ_le α β _ _
  unfold X
  rw [key _ ht, key _ (le_self_add.trans ht),
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

/-- **The solver of a random word known at the clock time, driven by the added driver.** -/
theorem ae_sol (n : ℕ) (q : ℝ≥0) {mL mR : ℕ} {σL : Fin mL → ℝ} {σR : Fin mR → ℝ}
    {p : Ω → MWord mL mR}
    (hp : Measurable[((clock c).isStoppingTime_tau n q).measurableSpace] p)
    (hgood : ∀ᵐ ω ∂P, GoodWord σL σR (p ω)) :
    ∀ᵐ ω ∂P,
      IsIntegratedSLEPath a (p ω).1 (p ω).2 σL σR
          (cw (maxCode a σL σR (p ω) (enc (X c n q ω))))
          (cvL (maxCode a σL σR (p ω) (enc (X c n q ω))))
          (cvR (maxCode a σL σR (p ω) (enc (X c n q ω)))) (X c n q ω)
          (lifeMax a σL σR (p ω) (enc (X c n q ω))) ∧
        0 < lifeMax a σL σR (p ω) (enc (X c n q ω)) ∧
        TraceEvent (cw (maxCode a σL σR (p ω) (enc (X c n q ω))))
          (lifeMax a σL σR (p ω) (enc (X c n q ω))) ∧
        ∀ T : ℝ≥0, (T : ℝ≥0∞) = lifeMax a σL σR (p ω) (enc (X c n q ω)) →
          ∃ w₀ : ℝ, Tendsto (cw (maxCode a σL σR (p ω) (enc (X c n q ω)))) (𝓝[<] T) (𝓝 w₀) := by
  have hsub : ∀ k ω, (fam c n q k).ρ ω ≤ ((n + k : ℕ) : ℝ≥0) := fun k ω => sig_le _ _
  refine ae_solution_of_drift (θ := fun k => (fam c n q k).θ α β) c.S.ha c.hB c.S.Bc
    ((clock c).isStoppingTime_tau n q) hp hgood
    (fun k => (fam c n q k).isStronglyProgressive_θ α β) (fun k => (fam c n q k).bd α β)
    (fun k t ω => (fam c n q k).abs_θ_le α β t ω)
    (fun k => (fam c n q k).isRiemannRegular_θ α β) (fun k => ((n + k : ℕ) : ℝ≥0) + 1)
    (fun k t ω ht => (fam c n q k).θ_eq_zero α β ω (hsub k ω)
      (lt_of_lt_of_le (lt_add_one _) ht)) (C0 := (|β| + |α|) ^ 2)
    (fun k ω => (fam c n q k).quadInt_θ_le α β (hck_fam c n q k) _ ω)
    (ae_of_all _ fun ω => cont_X c n q ω) (ae_of_all _ fun ω t => tendsto_X c n q ω t)

end IGBlueprint.PrintedIV.EndFamily
