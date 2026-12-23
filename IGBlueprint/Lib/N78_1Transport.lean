import IGBlueprint.Lib.N78_1NearWall
import IGBlueprint.S04Local
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_11ExitReader
import IGBlueprint.Lib.N27_5FinKer
import IGBlueprint.Lib.N27_5SitesBase
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N35_1BranchPlane
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N6_4FinCorr
import IGBlueprint.Lib.N7_4BayesRestrict
import IGBlueprint.Lib.N27_1CorridorPlace
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.CurveRepMeasurable

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology

open IGBlueprint.Lib.N22_1Fin (exitCurve measurable_exitCurve Starts starts_of exitCurve_eq)
open InteractingSLE.GFF (restrictDist)

local instance : BorelSpace Sph := ⟨rfl⟩

local notation "I" => unitInterval
local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-! ### Prefixes of a path and the clock of its life -/

def clockOf (S : ℕ → ℝ) : ℝ → ℝ :=
  open Classical in
  if BddAbove (range S) then fun τ => (⨆ n, S n) + Real.log τ
  else fun τ => Real.log τ - Real.log (1 - τ)

def pre (u : ℂ) (A : ℝ → ℂ) (s : ℝ) (τ : ℝ) : Sph :=
  if τ ≤ 0 then pt u else pt (A (s + Real.log τ))

theorem pre_continuous {u : ℂ} {A : ℝ → ℂ} {s T : ℝ} (hbot : Tendsto A atBot (𝓝 u))
    (hA : ContinuousOn A (Iic T)) (hs : s < T) : ContinuousOn (pre u A s) I := by
  have hptc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with h0 | h0
  · subst h0
    have hlim : Tendsto (pre u A s) (𝓝[>] 0) (𝓝 (pt u)) := by
      have h1 : Tendsto (fun x => s + Real.log x) (𝓝[>] (0:ℝ)) atBot :=
        tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero
      refine Tendsto.congr' ?_ ((hptc.tendsto u).comp (hbot.comp h1))
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (if_neg (not_le.2 (show (0:ℝ) < x from hx))).symm
    have h2 : ContinuousWithinAt (pre u A s) (Ici 0) 0 := by
      rw [← continuousWithinAt_Ioi_iff_Ici]
      unfold ContinuousWithinAt
      rw [show pre u A s 0 = pt u from if_pos le_rfl]
      exact hlim
    exact h2.mono fun x hx => hx.1
  · have hlog : s + Real.log τ < T := by
      have := Real.log_nonpos hτ.1 hτ.2
      linarith
    have h1 : ContinuousAt (fun x => s + Real.log x) τ :=
      continuousAt_const.add (Real.continuousAt_log (ne_of_gt h0))
    have h2 : ContinuousAt (fun x => A (s + Real.log x)) τ :=
      ContinuousAt.comp (g := A) (f := fun x => s + Real.log x)
        (hA.continuousAt (Iic_mem_nhds hlog)) h1
    have hca : ContinuousAt (fun x => pt (A (s + Real.log x))) τ := hptc.continuousAt.comp h2
    refine (hca.congr ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds h0] with x hx
    exact (if_neg (not_le.2 hx)).symm

theorem clocked_clockOf {A : ℝ → ℂ} {S : ℕ → ℝ} (hstrict : ∀ n, S n < S (n+1)) :
    Clocked A S (clockOf S) := by
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => (hstrict n).le
  by_cases hbdd : BddAbove (range S)
  · rw [clockOf, if_pos hbdd]
    set L := ⨆ n, S n with hL
    have hTL : ∀ n, S n < L := fun n => lt_of_lt_of_le (hstrict n) (le_ciSup hbdd _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact continuousOn_const.add (Real.continuousOn_log.mono fun τ hτ => ne_of_gt hτ.1)
    · intro a ha b _ hab
      have := Real.log_lt_log ha.1 hab
      linarith
    · exact tendsto_atBot_add_const_left _ L Real.tendsto_log_nhdsGT_zero
    · intro τ hτ
      have : L + Real.log τ < L := by
        have := Real.log_neg hτ.1 hτ.2; linarith
      obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup this
      exact ⟨n, hn.le⟩
    · intro n
      have h1 : Tendsto (fun τ => L + Real.log τ) (𝓝 1) (𝓝 L) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto.const_add L
        rwa [Real.log_one, add_zero] at this
      exact (h1.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hTL n))
    · rintro t ⟨n, hn⟩
      have htL : t < L := lt_of_le_of_lt hn (hTL n)
      refine ⟨Real.exp (t - L), ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩, ?_⟩
      beta_reduce
      rw [Real.log_exp]; ring
  · rw [clockOf, if_neg hbdd]
    have hTt : Tendsto S atTop atTop := tendsto_atTop_atTop_of_monotone' hmono hbdd
    have hlive : ∀ t : ℝ, ∃ n, t ≤ S n := fun t => (hTt.eventually_ge_atTop t).exists
    refine ⟨?_, ?_, ?_, fun τ _ => hlive _, ?_, ?_⟩
    · refine (Real.continuousOn_log.mono fun τ hτ => ne_of_gt hτ.1).sub
        (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun τ hτ => ?_)
      exact ne_of_gt (show (0:ℝ) < 1 - τ by linarith [hτ.2])
    · intro p hp q hq hpq
      have h1 := Real.log_lt_log hp.1 hpq
      have h2 := Real.log_lt_log (show (0:ℝ) < 1 - q by linarith [hq.2])
        (show 1 - q < 1 - p by linarith)
      beta_reduce
      linarith
    · have h1 : Tendsto (fun τ => -Real.log (1 - τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have h2 : ContinuousAt (fun τ : ℝ => -Real.log (1 - τ)) 0 :=
          ((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg
        have := h2.tendsto
        simp only [sub_zero, Real.log_one, neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact Real.tendsto_log_nhdsGT_zero.atBot_add h1
    · intro n
      have h1 : Tendsto (fun τ : ℝ => Real.log (1 - τ)) (𝓝[<] 1) atBot := by
        refine Real.tendsto_log_nhdsGT_zero.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 : Tendsto (fun τ : ℝ => 1 - τ) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact show (0:ℝ) < 1 - τ by linarith [show τ < 1 from hτ]
      have h2 : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto
        rw [Real.log_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h4 : Tendsto (fun τ => Real.log τ - Real.log (1 - τ)) (𝓝[<] 1) atTop :=
        h2.add_atTop (tendsto_neg_atBot_atTop.comp h1)
      exact h4.eventually_gt_atTop _
    · intro t _
      have he := Real.exp_pos t
      have h1 : (0:ℝ) < 1 + Real.exp t := by linarith
      refine ⟨Real.exp t / (1 + Real.exp t), ⟨div_pos he h1, (div_lt_one h1).2 (by linarith)⟩, ?_⟩
      have h2 : 1 - Real.exp t / (1 + Real.exp t) = (1 + Real.exp t)⁻¹ := by
        field_simp
        ring
      beta_reduce
      rw [h2, Real.log_div he.ne' h1.ne', Real.log_inv, Real.log_exp]
      ring

/-- The prefixes of a path that lands converge to the whole path read on the clock of its life. -/
theorem prefix_tendsto {u : ℂ} {y : ℝ} {A : ℝ → ℂ} {S : ℕ → ℝ} (hstrict : ∀ n, S n < S (n+1))
    (hA : ∀ n, ContinuousOn A (Iic (S n))) (hbot : Tendsto A atBot (𝓝 u))
    (hland : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ S n) → S i < t → sdist (pt (A t)) (pt (y:ℂ)) < ε) :
    ContinuousOn (whole u y A (clockOf S)) I ∧
      Tendsto (fun i => Curve.ofFun (pre u A (S i))) atTop
        (𝓝 (Curve.ofFun (whole u y A (clockOf S)))) := by
  have hcl := clocked_clockOf (A := A) hstrict
  have hQ := whole_continuous (y := y) (u := u) hcl hstrict hA hbot hland
  refine ⟨hQ, ?_⟩
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => (hstrict n).le
  set Q := whole u y A (clockOf S) with hQdef
  by_cases hbdd : BddAbove (range S)
  · set L := ⨆ n, S n with hL
    have hTL : ∀ n, S n < L := fun n => lt_of_lt_of_le (hstrict n) (le_ciSup hbdd _)
    have hc : clockOf S = fun τ => L + Real.log τ := by rw [clockOf, if_pos hbdd]
    set a : ℕ → ℝ := fun i => Real.exp (S i - L) with ha
    have ha0 : ∀ i, 0 < a i := fun i => Real.exp_pos _
    have ha1 : ∀ i, a i < 1 := fun i => Real.exp_lt_one_iff.2 (by linarith [hTL i])
    have hmaps : ∀ i, MapsTo (fun τ => a i * τ) I I := fun i τ hτ =>
      ⟨mul_nonneg (ha0 i).le hτ.1, mul_le_one₀ (ha1 i).le hτ.1 hτ.2⟩
    have hGc : ∀ i, ContinuousOn (fun τ => Q (a i * τ)) I := fun i =>
      hQ.comp (continuous_const.mul continuous_id).continuousOn (hmaps i)
    have hgi : ∀ i, Curve.ofFun (pre u A (S i)) = Curve.ofFun (fun τ => Q (a i * τ)) := by
      intro i
      refine ofFun_congr fun τ hτ => ?_
      unfold pre
      rcases le_or_gt τ 0 with h0 | h0
      · have : τ = 0 := le_antisymm h0 hτ.1
        rw [if_pos h0, this, mul_zero, hQdef]
        exact (if_pos le_rfl).symm
      · have hm : a i * τ ∈ Ioo (0:ℝ) 1 :=
          ⟨mul_pos (ha0 i) h0, lt_of_le_of_lt (mul_le_of_le_one_right (ha0 i).le hτ.2) (ha1 i)⟩
        rw [if_neg (not_le.2 h0), hQdef, whole_mid hm, hc, ha]
        beta_reduce
        rw [Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp]
        congr 2
        ring
    have hTt : Tendsto S atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
    have hat : Tendsto a atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp (hTt.sub_const L)
      rwa [sub_self, Real.exp_zero] at this
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc : UniformContinuousOn Q I := isCompact_Icc.uniformContinuousOn_of_continuous hQ
    have hε' : 0 < ε / Real.pi := div_pos hε Real.pi_pos
    obtain ⟨δ, hδ, hQδ⟩ := Metric.uniformContinuousOn_iff_le.1 huc _ hε'
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hat δ hδ
    refine ⟨N, fun i hi => ?_⟩
    rw [hgi i]
    refine lt_of_le_of_lt (N8_4Fin.dist_ofFun (hGc i) hQ hε'.le fun τ hτ => ?_) ?_
    · refine hQδ _ (hmaps i hτ) _ hτ ?_
      have h1 := hN i hi
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ha1 i])] at h1
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
      · have : τ - a i * τ = (1 - a i) * τ := by ring
        rw [this]
        exact (mul_le_of_le_one_right (by linarith [ha1 i]) hτ.2).trans h1.le
      · have := mul_le_of_le_one_left hτ.1 (ha1 i).le
        linarith
    · have : Real.pi / 2 * (ε / Real.pi) = ε / 2 := by
        field_simp
      rw [this]
      linarith
  · have hTt : Tendsto S atTop atTop := tendsto_atTop_atTop_of_monotone' hmono hbdd
    have hc : clockOf S = fun τ => Real.log τ - Real.log (1 - τ) := by rw [clockOf, if_neg hbdd]
    set a : ℕ → ℝ := fun i => Real.exp (S i) with ha
    have ha0 : ∀ i, 0 ≤ a i := fun i => (Real.exp_pos _).le
    have hinf : Tendsto a atTop atTop := Real.tendsto_exp_atTop.comp hTt
    set P : RawCurve := ⟨fun t => Q t, hQ.comp_continuous continuous_subtype_val Subtype.prop⟩ with hP
    have hQP : Curve.ofFun Q = Curve.ofRaw P := N1_2.ofFun_eq_ofRaw fun t => rfl
    have hgi : ∀ i, Curve.ofFun (pre u A (S i)) =
        Curve.ofRaw (P.comp (N34_3.shrink (a i) (ha0 i))) := by
      intro i
      set G : ℝ → Sph := fun τ => Q (a i * τ / (1 + a i * τ)) with hG
      have h1 : Curve.ofFun (pre u A (S i)) = Curve.ofFun G := by
        refine ofFun_congr fun τ hτ => ?_
        unfold pre
        rcases le_or_gt τ 0 with h0 | h0
        · have : τ = 0 := le_antisymm h0 hτ.1
          rw [if_pos h0, hG, this]
          beta_reduce
          rw [mul_zero, zero_div, hQdef]
          exact (if_pos le_rfl).symm
        · have hp : 0 < a i * τ := mul_pos (Real.exp_pos _) h0
          have h1p : (0:ℝ) < 1 + a i * τ := by linarith
          have hm : a i * τ / (1 + a i * τ) ∈ Ioo (0:ℝ) 1 :=
            ⟨div_pos hp h1p, (div_lt_one h1p).2 (by linarith)⟩
          have h2 : 1 - a i * τ / (1 + a i * τ) = (1 + a i * τ)⁻¹ := by
            field_simp
            ring
          rw [if_neg (not_le.2 h0), hG]
          beta_reduce
          rw [hQdef, whole_mid hm, hc]
          beta_reduce
          rw [h2, Real.log_div hp.ne' h1p.ne', Real.log_inv, sub_neg_eq_add,
            sub_add_cancel, Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp]
      rw [h1]
      exact N1_2.ofFun_eq_ofRaw fun t => rfl
    rw [hQP, show (fun i => Curve.ofFun (pre u A (S i)))
        = fun i => Curve.ofRaw (P.comp (N34_3.shrink (a i) (ha0 i))) from funext hgi]
    exact (CurveMeas.directedLimit_iff _ _).1 (N34_3.tendsto_shrink P ha0 hinf)

theorem clockOf_congr {S T : ℕ → ℝ} (h : ∀ t, (∃ n, t ≤ S n) ↔ (∃ n, t ≤ T n)) :
    clockOf S = clockOf T := by
  have key : ∀ (S T : ℕ → ℝ), (∀ t, (∃ n, t ≤ S n) → (∃ n, t ≤ T n)) → BddAbove (range T) →
      BddAbove (range S) ∧ (⨆ n, S n) ≤ ⨆ n, T n := by
    intro S T h hT
    have hb : ∀ n, S n ≤ ⨆ n, T n := fun n => by
      obtain ⟨m, hm⟩ := h (S n) ⟨n, le_rfl⟩
      exact hm.trans (le_ciSup hT m)
    exact ⟨⟨_, by rintro _ ⟨n, rfl⟩; exact hb n⟩, ciSup_le hb⟩
  have h1 := key S T fun t => (h t).1
  have h2 := key T S fun t => (h t).2
  unfold clockOf
  by_cases hS : BddAbove (range S)
  · have hT := (h2 hS).1
    rw [if_pos hS, if_pos hT, le_antisymm (h1 hT).2 (h2 hS).2]
  · have hT : ¬ BddAbove (range T) := fun hT => hS (h1 hT).1
    rw [if_neg hS, if_neg hT]

/-- Two increasing sequences of times of a path which stays off the landing point have the same
life once the path lands along the first. -/
theorem live_eq {A : ℝ → ℂ} {S T : ℕ → ℝ} {y : ℝ} (hS : ∀ n, S n < S (n+1))
    (hT : ∀ n, T n < T (n+1)) (hTS : ∀ n, ∃ m, T n ≤ S m) (hA : ∀ n, ContinuousOn A (Iic (S n)))
    (hH : ∀ t, (∃ n, t ≤ S n) → A t ∈ H)
    (hland : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → sdist (pt (A t)) (pt (y:ℂ)) < ε) :
    ∀ t, (∃ n, t ≤ S n) ↔ (∃ n, t ≤ T n) := by
  intro t
  constructor
  · intro ht
    by_contra hc
    push Not at hc
    have hbdd : BddAbove (range T) := ⟨t, by rintro _ ⟨n, rfl⟩; exact (hc n).le⟩
    set L := ⨆ n, T n with hL
    have hTL : Tendsto T atTop (𝓝 L) :=
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (hT n).le) hbdd
    have hLt : L ≤ t := ciSup_le fun n => (hc n).le
    obtain ⟨m, hm⟩ := ht
    have hAL : ContinuousAt A L :=
      (hA (m+1)).continuousAt (Iic_mem_nhds (lt_of_le_of_lt (hLt.trans hm) (hS m)))
    have h1 : Tendsto (fun n => pt (A (T n))) atTop (𝓝 (pt (A L))) :=
      (OnePoint.continuous_coe.tendsto _).comp (hAL.tendsto.comp hTL)
    have h2 : Tendsto (fun n => pt (A (T n))) atTop (𝓝 (pt (y:ℂ))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨i, hi⟩ := hland ε hε
      refine ⟨i+1, fun n hn => ?_⟩
      exact lt_of_le_of_lt (dist_le_sdist _ _)
        (hi _ ⟨n, le_rfl⟩ (strictMono_nat_of_lt_succ hT (by omega)))
    have h3 : A L = (y:ℂ) := OnePoint.coe_injective (tendsto_nhds_unique h1 h2)
    have h4 := hH L ⟨m, hLt.trans hm⟩
    rw [h3] at h4
    have h5 : 0 < ((y:ℂ)).im := h4
    simp at h5
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := hTS n
    exact ⟨m, hn.trans hm⟩

/-! ### The event of a ray near its seed -/

def NearRay (u : ℂ) (γ : Ray) : Prop :=
  ∃ y : ℝ, |y - u.re| < u.im ∧ Ray.lands hWin u γ (realPt y) ∧
    let α := Ray.limitPath hWin u γ
    α.start = pt u ∧ α.finish = pt (y : ℂ) ∧
      α.openTrace ⊆ pt '' (H ∩ Metric.ball (u.re : ℂ) (5 / 2 * u.im)) ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)

theorem around_eq {u : ℂ} (hu : u.im = 1) : around hWin u = Vw := by
  unfold around
  rw [if_neg N27_1.hWin_ne_top, if_neg N27_1.hWin_ne_top]
  congr 1
  ext w
  show 0 < (w + u).im ↔ 0 < (w + Complex.I).im
  simp [hu]

def Wset (n : ℕ) : Set ℂ :=
  {w | -1 + 1/((n:ℝ)+3) < w.im} ∩ Metric.ball (-Complex.I) (5/2 - 1/((n:ℝ)+3))

def Wn (n : ℕ) : Window := win (Wset n)

theorem isOpen_Wset (n : ℕ) : IsOpen (Wset n) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball

theorem points_Wn (n : ℕ) : points (Wn n) = Wset n := (isOpen_Wset n).interior_eq

theorem third (n : ℕ) : 0 < 1/((n:ℝ)+3) ∧ 1/((n:ℝ)+3) ≤ 1/3 ∧ 1/(((n+1:ℕ):ℝ)+3) < 1/((n:ℝ)+3) := by
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  exact one_div_lt_one_div_of_lt (by linarith) (by push_cast; linarith)

theorem zero_Wset (n : ℕ) : (0:ℂ) ∈ Wset n := by
  obtain ⟨h1, h2, -⟩ := third n
  refine ⟨?_, ?_⟩
  · show -1 + 1/((n:ℝ)+3) < (0:ℂ).im
    rw [Complex.zero_im]; linarith
  · rw [Metric.mem_ball, dist_zero_left, norm_neg, Complex.norm_I]; linarith

theorem closure_Wset (n : ℕ) : closure (Wset n) ⊆ Wset (n+1) ∧ IsCompact (closure (Wset n)) := by
  obtain ⟨h1, h2, h3⟩ := third n
  have hsub : closure (Wset n) ⊆ {w : ℂ | -1 + 1/((n:ℝ)+3) ≤ w.im} ∩
      Metric.closedBall (-Complex.I) (5/2 - 1/((n:ℝ)+3)) := by
    refine closure_minimal (fun w hw => ⟨?_, Metric.ball_subset_closedBall hw.2⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter Metric.isClosed_closedBall)
    have h : -1 + 1/((n:ℝ)+3) < w.im := hw.1
    exact h.le
  refine ⟨fun w hw => ?_, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (hsub.trans inter_subset_right)⟩
  obtain ⟨ha, hb⟩ := hsub hw
  have ha' : -1 + 1/((n:ℝ)+3) ≤ w.im := ha
  refine ⟨?_, ?_⟩
  · show -1 + 1/(((n+1:ℕ):ℝ)+3) < w.im
    linarith
  · rw [Metric.mem_closedBall] at hb
    rw [Metric.mem_ball]
    linarith

theorem Wset_im {n : ℕ} {w : ℂ} (h : w ∈ Wset n) : -1 < w.im := by
  have h1 : -1 + 1/((n:ℝ)+3) < w.im := h.1
  have := (third n).1
  linarith

theorem insideC_W (n : ℕ) : insideCompactly (Wn n) (Wn (n+1)) := by
  rw [insideCompactly, points_Wn, points_Wn]
  exact ⟨(closure_Wset n).2, (closure_Wset n).1⟩

theorem insideC_V (n : ℕ) : insideCompactly (Wn n) Vw := by
  rw [insideCompactly, points_Wn]
  exact ⟨(closure_Wset n).2,
    fun w hw => N27_1.mem_aroundI.2 (Wset_im ((closure_Wset n).1 hw))⟩

theorem exitW (n : ℕ) {U : Window} (h : insideCompactly (Wn n) U) : exitWindow (Wn n) U := by
  have h0 : (0:ℂ) ∈ Wset n := zero_Wset n
  refine ⟨by rw [points_Wn]; exact h0, ?_, h⟩
  rw [points_Wn]
  refine ⟨⟨0, h0⟩, Convex.isPreconnected ?_⟩
  exact (convex_halfSpace_im_gt _).inter (convex_ball _ _)

def jn (n : ℕ) : ℕ := Classical.epsilon fun j => insideCompactly (Wn n) (exhauster Vw j)

theorem jn_spec (hex : Exhausts Vw (exhauster Vw)) (n : ℕ) :
    insideCompactly (Wn n) (exhauster Vw (jn n)) := by
  refine Classical.epsilon_spec (p := fun j => insideCompactly (Wn n) (exhauster Vw j)) ?_
  have hmono : Monotone fun i => points (exhauster Vw i) :=
    monotone_nat_of_le_succ fun i => subset_closure.trans (hex.1 i).2.2
  obtain ⟨j, hj⟩ := (closure_Wset n).2.elim_directed_cover (fun i => points (exhauster Vw i))
    (fun i => (exhauster Vw i).isOpen)
    (by rw [hex.2]
        have := (insideC_V n).2
        rwa [points_Wn] at this)
    hmono.directed_le
  refine ⟨j, ?_⟩
  rw [insideCompactly, points_Wn]
  exact ⟨(closure_Wset n).2, hj⟩

/-! ### A regular ray from the seed `i` -/

structure GoodRay (γ : Ray) : Prop where
  cons : Ray.consistent (exhauster Vw) γ
  geo : ∀ i, (γ i).geometricTo (Ray.endTime Vw γ i)
  simple : ∀ i, (γ i).simpleLiftTo (Ray.endTime Vw γ i)
  reg : ∀ i, γ i ∈ N22_1.PrefixRegular

def sS (γ : Ray) (n : ℕ) : ℝ := Ray.endTime Vw γ n
def tT (γ : Ray) (n : ℕ) : ℝ := (γ (jn n)).exitTime (Wn n)
def path (γ : Ray) (t : ℝ) : ℂ := Ray.atPoint hWin Complex.I γ t

section Good

variable {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ)

include hex hg

theorem sS_strict (n : ℕ) : sS γ n < sS γ (n+1) := by
  obtain ⟨hmono, hstep⟩ := N27_1.mono_step_of_consistent hex hg.cons
  refine lt_of_le_of_ne (hmono (Nat.le_succ n)) fun he => ?_
  have h1 := (hg.cons n).1
  have h2 := (hg.cons (n+1)).1
  have hηc : ContinuousOn (γ n).η (Iic (sS γ n)) := (hg.geo n).2.2.1
  have hmem : (γ n).η (sS γ n) ∈ closure (points (exhauster Vw n)) := by
    have hcw : ContinuousWithinAt (γ n).η (Iio (sS γ n)) (sS γ n) :=
      (hηc (sS γ n) self_mem_Iic).mono Iio_subset_Iic_self
    exact hcw.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun r hr => h1.2.1 r hr
  have hin' := (hex.1 n).2.2 hmem
  have h3 : (γ (n+1)).η (sS γ n) = (γ n).η (sS γ n) := hstep n _ le_rfl
  have h4 : (γ (n+1)).η (sS γ (n+1)) ∉ points (exhauster Vw (n+1)) := h2.1
  have he' : sS γ n = sS γ (n+1) := he
  rw [← he', h3] at h4
  exact h4 hin'

theorem path_eq {n : ℕ} {t : ℝ} (ht : t ≤ sS γ n) : path γ t = (γ n).η t + Complex.I := by
  obtain ⟨hmono, hstep⟩ := N27_1.mono_step_of_consistent hex hg.cons
  have hne : {m | t ≤ Ray.endTime Vw γ m}.Nonempty := ⟨n, ht⟩
  have hm := Nat.sInf_mem hne
  have hle : sInf {m | t ≤ Ray.endTime Vw γ m} ≤ n := Nat.sInf_le ht
  rw [path, N27_1.atPoint_eq_eta, N27_1.eta_agree_of_step hmono hstep hle hm]

theorem path_cont (n : ℕ) : ContinuousOn (path γ) (Iic (sS γ n)) :=
  (((hg.geo n).2.2.1).add continuousOn_const).congr fun _ ht => path_eq hex hg ht

theorem path_bot : Tendsto (path γ) atBot (𝓝 Complex.I) := by
  have h1 : Tendsto (fun t => (γ 0).η t + Complex.I) atBot (𝓝 Complex.I) := by
    simpa using (hg.geo 0).1.add_const Complex.I
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (sS γ 0)] with t ht
  exact (path_eq hex hg ht).symm

theorem path_H {t : ℝ} (ht : ∃ n, t ≤ sS γ n) : path γ t ∈ H := by
  obtain ⟨n, hn⟩ := ht
  rw [path_eq hex hg hn]
  have h1 := (hg.cons n).1
  have hηc : ContinuousOn (γ n).η (Iic (sS γ n)) := (hg.geo n).2.2.1
  have hmem : (γ n).η t ∈ points Vw := by
    rcases lt_or_eq_of_le hn with h | h
    · exact ((hex.1 n).1.2.2.2.trans' subset_closure) (h1.2.1 t h)
    · refine (hex.1 n).1.2.2.2 ?_
      have hcw : ContinuousWithinAt (γ n).η (Iio (sS γ n)) (sS γ n) :=
        (hηc (sS γ n) self_mem_Iic).mono Iio_subset_Iic_self
      rw [h]
      exact hcw.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun r hr => h1.2.1 r hr
  have h2 := N27_1.mem_aroundI.1 hmem
  show 0 < ((γ n).η t + Complex.I).im
  simp only [Complex.add_im, Complex.I_im]
  linarith

theorem path_loc {a b : ℝ} (hab : a < b) (hlive : ∀ t ∈ Icc a b, ∃ n, t ≤ sS γ n) :
    ¬ ∀ t ∈ Icc a b, path γ t = path γ a := by
  intro hcon
  obtain ⟨n, hn⟩ := hlive b ⟨hab.le, le_rfl⟩
  obtain ⟨l, hlc, hli, hle⟩ := hg.simple n
  have hη : ∀ t ∈ Icc a b, (γ n).η t = (γ n).η a := fun t ht => by
    have h1 := path_eq hex hg (ht.2.trans hn)
    have h2 := path_eq hex hg (hab.le.trans hn)
    have h3 := hcon t ht
    rw [h1, h2] at h3
    exact add_right_cancel h3
  have hsub : Icc a b ⊆ Iic (sS γ n) := fun t ht => ht.2.trans hn
  have hex1 : ∀ t ∈ Icc a b, ∃ k : ℤ, l t = l a + k * (2 * (Real.pi : ℂ) * Complex.I) := by
    intro t ht
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [hle t (hsub ht), hle a (hsub ⟨le_rfl, hab.le⟩), hη t ht]
  have hcount : (l '' Icc a b).Countable := by
    refine (countable_range fun k : ℤ => l a + k * (2 * (Real.pi : ℂ) * Complex.I)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := hex1 t ht
    exact ⟨k, hk.symm⟩
  have hinj' : InjOn l (Icc a b) := hli.mono hsub
  have : (Icc a b).Countable :=
    Set.MapsTo.countable_of_injOn (mapsTo_image l _) hinj' hcount
  exact absurd (Cardinal.Real.Ioo_countable_iff.1 (this.mono Ioo_subset_Icc_self)) (not_le.2 hab)

theorem ray_cont (j : ℕ) : Continuous (γ j).η ∧ Tendsto (γ j).η atBot (𝓝 0) := by
  refine ⟨?_, (hg.geo j).1⟩
  exact (hg.reg j).1.1.2

/-- The exit of the window `n`. -/
theorem exit_W (n : ℕ) : (γ (jn n)).η (tT γ n) ∉ Wset n ∧
    (∀ s < tT γ n, (γ (jn n)).η s ∈ Wset n) ∧ tT γ n ≤ sS γ (jn n) := by
  have hin := jn_spec hex n
  have hS : (γ (jn n)).η (sS γ (jn n)) ∉ Wset n := by
    intro h
    refine (hg.cons (jn n)).1.1 (hin.2 (subset_closure ?_))
    rw [points_Wn]; exact h
  obtain ⟨hc, h0⟩ := ray_cont hex hg (jn n)
  obtain ⟨h1, h2⟩ := N35_1.first_hit (e := γ (jn n)) (V := Wn n)
    (by rw [points_Wn]; exact zero_Wset n) hc h0
    ⟨sS γ (jn n), by rw [points_Wn]; exact hS⟩
  simp only [points_Wn] at h1 h2
  refine ⟨h1, h2, le_of_not_gt fun h => hS (h2 _ h)⟩

theorem path_W {n : ℕ} {t : ℝ} (ht : t ≤ tT γ n) : (γ (jn n)).η t = path γ t - Complex.I := by
  rw [path_eq hex hg (ht.trans (exit_W hex hg n).2.2), add_sub_cancel_right]

theorem tT_strict (n : ℕ) : tT γ n < tT γ (n+1) := by
  by_contra! h
  obtain ⟨-, h2, -⟩ := exit_W hex hg n
  obtain ⟨h1', -, -⟩ := exit_W hex hg (n+1)
  have hc := (ray_cont hex hg (jn n)).1
  have hcl : (γ (jn n)).η (tT γ (n+1)) ∈ closure (Wset n) := by
    rcases lt_or_eq_of_le h with h | h
    · exact subset_closure (h2 _ h)
    · rw [h]
      exact (hc.continuousAt.continuousWithinAt (s := Iio (tT γ n))).mem_closure
        (by rw [closure_Iio]; exact self_mem_Iic) fun r hr => h2 r hr
  refine h1' ?_
  rw [path_W hex hg le_rfl, ← path_W hex hg h]
  exact (closure_Wset n).1 hcl

theorem tT_le (n : ℕ) : ∃ m, tT γ n ≤ sS γ m := ⟨jn n, (exit_W hex hg n).2.2⟩

theorem path_cont_T (n : ℕ) : ContinuousOn (path γ) (Iic (tT γ n)) :=
  (path_cont hex hg (jn n)).mono (Iic_subset_Iic.2 (exit_W hex hg n).2.2)

/-- A time up to which the ray stays in the half disk comes before a window exit. -/
theorem le_tT {t : ℝ} (ht : ∃ n, t ≤ sS γ n)
    (hQ : ∀ s ≤ t, path γ s - Complex.I ∈ Metric.ball (-Complex.I) (5/2)) : ∃ n, t ≤ tT γ n := by
  obtain ⟨m, hm⟩ := ht
  obtain ⟨hc, h0⟩ := ray_cont hex hg m
  have h00 : ∀ᶠ s in atBot, (γ m).η s ∈ Wset 0 :=
    h0.eventually ((isOpen_Wset 0).mem_nhds (zero_Wset 0))
  obtain ⟨s0, hs0⟩ := eventually_atBot.1 h00
  have hmono : Monotone Wset := monotone_nat_of_le_succ fun n =>
    subset_closure.trans (closure_Wset n).1
  have hsm : ∀ s ≤ t, (γ m).η s = path γ s - Complex.I := fun s hs => by
    rw [path_eq hex hg (hs.trans hm), add_sub_cancel_right]
  obtain ⟨n, hn⟩ := ((isCompact_Icc (a := s0) (b := t)).image hc).elim_directed_cover Wset
    isOpen_Wset (by
      rintro _ ⟨s, hs, rfl⟩
      have hb := hQ s hs.2
      have hH := path_H hex hg (t := s) ⟨m, hs.2.trans hm⟩
      rw [← hsm s hs.2] at hb
      have him : -1 < ((γ m).η s).im := by
        have h1 : 0 < (path γ s).im := hH
        rw [hsm s hs.2, Complex.sub_im, Complex.I_im]
        linarith
      rw [Metric.mem_ball] at hb
      have hδ : 0 < min (((γ m).η s).im + 1) (5/2 - dist ((γ m).η s) (-Complex.I)) :=
        lt_min (by linarith) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine mem_iUnion.2 ⟨n, ?_⟩
      have h3 : 1/((n:ℝ)+3) ≤ 1/((n:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 := lt_of_le_of_lt h3 hn
      have h5 := lt_of_lt_of_le h4 (min_le_left _ _)
      have h6 := lt_of_lt_of_le h4 (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · show -1 + 1/((n:ℝ)+3) < ((γ m).η s).im
        linarith
      · rw [Metric.mem_ball]; linarith) hmono.directed_le
  refine ⟨n, le_of_not_gt fun hlt => ?_⟩
  obtain ⟨h1, -, -⟩ := exit_W hex hg n
  refine h1 ?_
  rw [path_W hex hg le_rfl, ← hsm _ hlt.le]
  rcases le_or_gt (tT γ n) s0 with h | h
  · exact hmono (Nat.zero_le n) (hs0 _ h)
  · exact hn ⟨_, ⟨h.le, hlt.le⟩, rfl⟩

theorem noPause_pre {s : ℝ} (hs : ∃ n, s ≤ sS γ n) :
    ∀ x y : I, x < y → ¬ ∀ z ∈ Icc x y, pre Complex.I (path γ) s z = pre Complex.I (path γ) s x := by
  intro x y hxy h
  have hxy' : (x:ℝ) < y := hxy
  have hx0 : (0:ℝ) ≤ x := x.2.1
  have hz : ((x:ℝ) + y)/2 ∈ I := ⟨by linarith, by linarith [x.2.2, y.2.2]⟩
  set x' : I := ⟨((x:ℝ) + y)/2, hz⟩ with hx'
  have hx'0 : (0:ℝ) < x' := by show (0:ℝ) < ((x:ℝ) + y)/2; linarith
  have hxx' : x ≤ x' := by show (x:ℝ) ≤ ((x:ℝ) + y)/2; linarith
  have hx'y : (x':ℝ) < y := by show ((x:ℝ) + y)/2 < y; linarith
  have hy0 : (0:ℝ) < y := hx'0.trans hx'y
  obtain ⟨n, hn⟩ := hs
  have hlog : Real.log y ≤ 0 := Real.log_nonpos y.2.1 y.2.2
  have hab : s + Real.log x' < s + Real.log y := by
    have := Real.log_lt_log hx'0 hx'y
    linarith
  refine path_loc hex hg hab (fun t ht => ⟨n, ht.2.trans (by linarith)⟩) fun t ht => ?_
  have hz1 : (x':ℝ) ≤ Real.exp (t - s) := by
    rw [← Real.exp_log hx'0]; exact Real.exp_le_exp.2 (by linarith [ht.1])
  have hz2 : Real.exp (t - s) ≤ y := by
    rw [← Real.exp_log hy0]; exact Real.exp_le_exp.2 (by linarith [ht.2])
  set z : I := ⟨Real.exp (t - s), (Real.exp_pos _).le, hz2.trans y.2.2⟩ with hzz
  have h1 := h z ⟨hxx'.trans hz1, hz2⟩
  have h2 := h x' ⟨hxx', hx'y.le⟩
  have h3 := h1.trans h2.symm
  unfold pre at h3
  rw [if_neg (not_le.2 hx'0), if_neg (not_le.2 (show (0:ℝ) < z from Real.exp_pos _))] at h3
  have h4 := OnePoint.coe_injective h3
  rwa [show (z:ℝ) = Real.exp (t - s) from rfl, Real.log_exp, add_sub_cancel] at h4

theorem noPause_whole {y : ℝ} {S : ℕ → ℝ} {c : ℝ → ℝ} (hc : Clocked (path γ) S c)
    (hlive : ∀ t, (∃ n, t ≤ S n) → ∃ n, t ≤ sS γ n) (hmS : Monotone S) :
    ∀ x y' : I, x < y' → ¬ ∀ z ∈ Icc x y',
      whole Complex.I y (path γ) c z = whole Complex.I y (path γ) c x := by
  intro x y' hxy h
  have hxy' : (x:ℝ) < y' := hxy
  have hx0 : (0:ℝ) ≤ x := x.2.1
  have hy1 : (y':ℝ) ≤ 1 := y'.2.2
  set p : ℝ := (2*(x:ℝ) + y')/3 with hp
  set r : ℝ := ((x:ℝ) + 2*y')/3 with hr
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨by rw [hp]; linarith, by rw [hp]; linarith⟩
  have hrI : r ∈ Ioo (0:ℝ) 1 := ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩
  have hpr : p < r := by rw [hp, hr]; linarith
  have hab : c p < c r := hc.mono hpI hrI hpr
  obtain ⟨n, hn⟩ := hc.live r hrI
  have hval : ∀ t ∈ Icc (c p) (c r), path γ t = path γ (c p) := by
    intro t ht
    obtain ⟨τ, hτ, hτt⟩ := hc.surj t ⟨n, ht.2.trans hn⟩
    have hτp : p ≤ τ := le_of_not_gt fun hlt => by
      have := hc.mono hτ hpI hlt
      rw [hτt] at this; exact absurd ht.1 (not_le.2 this)
    have hτr : τ ≤ r := le_of_not_gt fun hlt => by
      have := hc.mono hrI hτ hlt
      rw [hτt] at this; exact absurd ht.2 (not_le.2 this)
    have hmem : ∀ w, w ∈ Ioo (0:ℝ) 1 → p ≤ w → w ≤ r →
        pt (path γ (c w)) = whole Complex.I y (path γ) c x := by
      intro w hw h1 h2
      have hwI : w ∈ I := ⟨hw.1.le, hw.2.le⟩
      have h3 := h ⟨w, hwI⟩ ⟨show (x:ℝ) ≤ w by rw [hp] at h1; linarith,
        show w ≤ (y':ℝ) by rw [hr] at h2; linarith⟩
      rw [← h3, whole_mid hw]
    have h4 := (hmem τ hτ hτp hτr).trans (hmem p hpI le_rfl hpr.le).symm
    rw [hτt] at h4
    exact OnePoint.coe_injective h4
  exact path_loc hex hg hab (fun t ht => hlive t ⟨n, ht.2.trans hn⟩) hval

theorem geom_I (i : ℕ) : Ray.geometry hWin Complex.I γ i =
    Curve.ofFun (pre Complex.I (path γ) (sS γ i)) := by
  have hGc : ContinuousOn (pre Complex.I (path γ) (sS γ i)) I :=
    pre_continuous (path_bot hex hg) (path_cont hex hg (i+1)) (sS_strict hex hg i)
  set f0 : ℝ → Sph := fun τ => if τ ≤ 0 then pt 0 else pt ((γ i).η (sS γ i + Real.log τ)) with hf0
  have hfg : ∀ τ ∈ I, translate Complex.I (f0 τ) = pre Complex.I (path γ) (sS γ i) τ := by
    intro τ hτ
    rw [hf0]
    unfold pre
    beta_reduce
    split
    · change pt (0 + Complex.I) = pt Complex.I
      rw [zero_add]
    · have hlog : Real.log τ ≤ 0 := Real.log_nonpos hτ.1 hτ.2
      rw [path_eq hex hg (n := i) (t := sS γ i + Real.log τ) (by linarith)]
      rfl
  have hfc : ContinuousOn f0 I := by
    refine ((N5_2.continuous_translate (-Complex.I)).comp_continuousOn hGc).congr fun τ hτ => ?_
    change f0 τ = translate (-Complex.I) (pre Complex.I (path γ) (sS γ i) τ)
    rw [← hfg τ hτ, translate_neg_translate]
  change ((γ i).prefixTo (sS γ i)).map (translate Complex.I) = _
  have hpre : (γ i).prefixTo (sS γ i) = Curve.ofFun f0 := rfl
  rw [hpre, N5_2.map_ofFun hfc (N5_2.continuous_translate Complex.I)]
  exact ofFun_congr fun τ hτ => hfg τ hτ

end Good

/-! ### The curves up to the window exits -/

def dseq (γ : Ray) (n : ℕ) : Curve := (exitCurve (Wn n) (γ (jn n))).map (translate Complex.I)

theorem measurable_toSeed : Measurable fun c : Curve => c.map (translate Complex.I) :=
  (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate Complex.I)).measurable

theorem measurable_dseq : Measurable dseq :=
  measurable_pi_iff.2 fun n =>
    measurable_toSeed.comp ((measurable_exitCurve (Wn n)).comp (measurable_pi_apply (jn n)))

theorem dseq_eq {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ) (n : ℕ) :
    dseq γ n = Curve.ofFun (pre Complex.I (path γ) (tT γ n)) := by
  obtain ⟨-, h0⟩ := ray_cont hex hg (jn n)
  have hst : γ (jn n) ∈ Starts :=
    starts_of ⟨(hg.reg (jn n)).1.1.1, (hg.reg (jn n)).1.1.2, (hg.reg (jn n)).1.2⟩ h0
  have hGc : ContinuousOn (pre Complex.I (path γ) (tT γ n)) I :=
    pre_continuous (path_bot hex hg) (path_cont hex hg (jn n + 1))
      (lt_of_le_of_lt (exit_W hex hg n).2.2 (sS_strict hex hg _))
  set f0 : ℝ → Sph :=
    fun τ => if τ ≤ 0 then pt 0 else pt ((γ (jn n)).η (tT γ n + Real.log τ)) with hf0
  have hfg : ∀ τ ∈ I, translate Complex.I (f0 τ) = pre Complex.I (path γ) (tT γ n) τ := by
    intro τ hτ
    rw [hf0]
    unfold pre
    beta_reduce
    split
    · change pt (0 + Complex.I) = pt Complex.I
      rw [zero_add]
    · have hlog : Real.log τ ≤ 0 := Real.log_nonpos hτ.1 hτ.2
      rw [path_W hex hg (n := n) (t := tT γ n + Real.log τ) (by linarith)]
      change pt (path γ _ - Complex.I + Complex.I) = _
      rw [sub_add_cancel]
  have hfc : ContinuousOn f0 I := by
    refine ((N5_2.continuous_translate (-Complex.I)).comp_continuousOn hGc).congr fun τ hτ => ?_
    change f0 τ = translate (-Complex.I) (pre Complex.I (path γ) (tT γ n) τ)
    rw [← hfg τ hτ, translate_neg_translate]
  have he : exitCurve (Wn n) (γ (jn n)) = Curve.ofFun f0 := by
    rw [exitCurve_eq (Wn n) hst]
    rfl
  rw [dseq, he, N5_2.map_ofFun hfc (N5_2.continuous_translate Complex.I)]
  exact ofFun_congr fun τ hτ => hfg τ hτ

/-- The translated window, in the coordinates of the half plane. -/
def Oz (n : ℕ) : Set ℂ := {z | z - Complex.I ∈ Wset n}

def shut (n : ℕ) : Set Sph := (pt '' Oz n)ᶜ

theorem isClosed_shut (n : ℕ) : IsClosed (shut n) :=
  (OnePoint.isOpen_image_coe.2
    ((isOpen_Wset n).preimage (continuous_id.sub continuous_const))).isClosed_compl

theorem pt_shut {n : ℕ} {z : ℂ} : pt z ∈ shut n ↔ z - Complex.I ∉ Wset n := by
  show pt z ∉ pt '' Oz n ↔ _
  rw [show (pt z ∈ pt '' Oz n) = (z ∈ Oz n) from
    propext (OnePoint.coe_injective.mem_set_image)]
  rfl

def Tail (d : ℕ → Curve) (α : Curve) : Prop :=
  ∀ j : ℕ, ∃ n, ∀ m, n ≤ m → ∀ r : ℚ, (r:ℝ) ∈ I → (d m).firstTime (shut n) < r →
    dist ((d m).run r) α.finish ≤ 1/((j:ℝ)+1)

theorem run_eq_proj (c : Curve) : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  unfold Curve.run
  split_ifs with h h0
  · rw [projIcc_of_mem _ h]
  · rw [projIcc_of_le_left _ h0.le]
    rfl
  · have h1 : (1:ℝ) ≤ t := by
      rcases not_and_or.1 h with h | h
      · exact absurd (not_lt.1 h0) h
      · exact (not_le.1 h).le
    rw [projIcc_of_right_le _ h1]
    rfl

theorem continuous_run (c : Curve) : Continuous c.run := by
  rw [run_eq_proj]
  exact c.rep.continuous.comp continuous_projIcc

theorem tail_iff {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ) {α : Curve} {y : ℝ}
    (hy : α.finish = pt (y:ℂ)) :
    Tail (dseq γ) α ↔ ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ tT γ n) → tT γ i < t →
      sdist (pt (path γ t)) (pt (y:ℂ)) < ε := by
  have hTmono : StrictMono (tT γ) := strictMono_nat_of_lt_succ (tT_strict hex hg)
  have key : ∀ n m, n ≤ m → ∃ φ : I ≃o I,
      (∀ t : I, (dseq γ m).run t = pre Complex.I (path γ) (tT γ m) (φ t)) ∧
      ∀ r : I, ((dseq γ m).firstTime (shut n) < r ↔ Real.exp (tT γ n - tT γ m) < φ r) := by
    intro n m hnm
    have hGc : ContinuousOn (pre Complex.I (path γ) (tT γ m)) I :=
      pre_continuous (path_bot hex hg) (path_cont hex hg (jn m + 1))
        (lt_of_le_of_lt (exit_W hex hg m).2.2 (sS_strict hex hg _))
    obtain ⟨φ, hφ⟩ := N28_4.run_param_of_noPause hGc
      (noPause_pre hex hg (tT_le hex hg m))
    have hrun : ∀ t : I, (dseq γ m).run t = pre Complex.I (path γ) (tT γ m) (φ t) := by
      intro t
      rw [dseq_eq hex hg m]
      exact hφ t
    refine ⟨φ, hrun, fun r => ?_⟩
    have hTnm : tT γ n ≤ tT γ m := hTmono.monotone hnm
    set τn : I := ⟨Real.exp (tT γ n - tT γ m), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩ with hτn
    have hτ0 : (0:ℝ) < τn := Real.exp_pos _
    have hmemτ : (dseq γ m).run (φ.symm τn) ∈ shut n := by
      rw [hrun, φ.apply_symm_apply]
      unfold pre
      rw [if_neg (not_le.2 hτ0), show (τn:ℝ) = Real.exp (tT γ n - tT γ m) from rfl,
        Real.log_exp, add_sub_cancel, pt_shut, ← path_W hex hg le_rfl]
      exact (exit_W hex hg n).1
    have hlow : ∀ t : I, (dseq γ m).run t ∈ shut n → φ.symm τn ≤ t := by
      intro t ht
      by_contra! hlt
      have h1 : φ t < τn := by
        have := φ.strictMono hlt
        rwa [φ.apply_symm_apply] at this
      rw [hrun] at ht
      unfold pre at ht
      split at ht
      · rw [pt_shut, sub_self] at ht
        exact ht (zero_Wset n)
      · rename_i h0
        have h2 : Real.log (φ t) < tT γ n - tT γ m := by
          have := Real.log_lt_log (not_le.1 h0) (show ((φ t : I):ℝ) < τn from h1)
          rwa [show (τn:ℝ) = Real.exp (tT γ n - tT γ m) from rfl, Real.log_exp] at this
        have h3 : tT γ m + Real.log (φ t) < tT γ n := by linarith
        rw [pt_shut, ← path_W hex hg h3.le] at ht
        exact ht ((exit_W hex hg n).2.1 _ h3)
    have hft : (dseq γ m).firstTime (shut n) = (φ.symm τn : ℝ) := by
      unfold Curve.firstTime
      refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr ⟨(φ.symm τn).2, hmemτ⟩))
        (le_csInf (insert_nonempty _ _) ?_)
      · rintro x (rfl | hx)
        · exact zero_le_one
        · exact hx.1.1
      · rintro x (rfl | hx)
        · exact (φ.symm τn).2.2
        · exact hlow ⟨x, hx.1⟩ hx.2
    rw [hft]
    show (φ.symm τn) < r ↔ τn < φ r
    rw [← φ.lt_iff_lt, φ.apply_symm_apply]
  constructor
  · intro h ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / (Real.pi/2) from
      div_pos hε (by positivity))
    obtain ⟨n, hn⟩ := h j
    refine ⟨n, fun t ⟨m', hm'⟩ ht => ?_⟩
    set m := max n m' with hm
    have htm : t ≤ tT γ m := hm'.trans (hTmono.monotone (le_max_right _ _))
    obtain ⟨φ, hrun, hft⟩ := key n m (le_max_left _ _)
    set w : I := ⟨Real.exp (t - tT γ m), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩ with hw
    set r0 : I := φ.symm w with hr0
    have hφr : φ r0 = w := φ.apply_symm_apply w
    have hlt : (dseq γ m).firstTime (shut n) < r0 := by
      rw [hft, hφr]
      exact Real.exp_lt_exp.2 (by linarith)
    have hft0 : 0 ≤ (dseq γ m).firstTime (shut n) := by
      unfold Curve.firstTime
      refine le_csInf (insert_nonempty _ _) ?_
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    have hclosed : IsClosed {x : ℝ | dist ((dseq γ m).run x) α.finish ≤ 1/((j:ℝ)+1)} :=
      isClosed_le ((continuous_run _).dist continuous_const) continuous_const
    have hsub : Ioo ((dseq γ m).firstTime (shut n)) (r0:ℝ) ∩ range ((↑) : ℚ → ℝ) ⊆
        {x : ℝ | dist ((dseq γ m).run x) α.finish ≤ 1/((j:ℝ)+1)} := by
      rintro _ ⟨hx, q, rfl⟩
      exact hn m (le_max_left _ _) q ⟨hft0.trans hx.1.le, hx.2.le.trans r0.2.2⟩ hx.1
    have hmem : (r0:ℝ) ∈ {x : ℝ | dist ((dseq γ m).run x) α.finish ≤ 1/((j:ℝ)+1)} := by
      refine closure_minimal hsub hclosed ?_
      have h1 := Rat.denseRange_cast.open_subset_closure_inter
        (isOpen_Ioo (a := (dseq γ m).firstTime (shut n)) (b := (r0:ℝ)))
      have h2 := closure_mono h1
      rw [closure_closure, closure_Ioo hlt.ne] at h2
      exact h2 ⟨hlt.le, le_rfl⟩
    have hmem' : dist ((dseq γ m).run (r0:ℝ)) α.finish ≤ 1/((j:ℝ)+1) := hmem
    rw [hrun, hφr, hy] at hmem'
    unfold pre at hmem'
    rw [if_neg (not_le.2 (show (0:ℝ) < w from Real.exp_pos _)),
      show (w:ℝ) = Real.exp (t - tT γ m) from rfl, Real.log_exp, add_sub_cancel] at hmem'
    refine lt_of_le_of_lt (CurveBorel.sdist_le_dist _ _) ?_
    have h3 := lt_of_le_of_lt hmem' hj
    rw [lt_div_iff₀ (by positivity)] at h3
    linarith
  · intro h j
    obtain ⟨i, hi⟩ := h (1/((j:ℝ)+1)) (by positivity)
    refine ⟨i, fun m hm r hr hlt => ?_⟩
    obtain ⟨φ, hrun, hft⟩ := key i m hm
    have h1 := (hft ⟨r, hr⟩).1 hlt
    have h0 : (0:ℝ) < φ ⟨r, hr⟩ := (Real.exp_pos _).trans h1
    have h2 : tT γ i - tT γ m < Real.log (φ ⟨r, hr⟩) := by
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 : Real.log (φ ⟨r, hr⟩) ≤ 0 := Real.log_nonpos h0.le (φ ⟨r, hr⟩).2.2
    have h4 := hi (tT γ m + Real.log (φ ⟨r, hr⟩)) ⟨m, by linarith⟩ (by linarith)
    have h5 := hrun ⟨r, hr⟩
    change (dseq γ m).run (r:ℝ) = _ at h5
    rw [h5, hy]
    unfold pre
    rw [if_neg (not_le.2 h0)]
    exact (dist_le_sdist _ _).trans h4.le

/-! ### The Borel event -/

def seedDom : Set ℂ := H ∩ Metric.ball 0 (5/2)

def Props (y : ℝ) (α : Curve) : Prop :=
  |y| < 1 ∧ α.start = pt Complex.I ∧ α.finish = pt (y:ℂ) ∧ α.openTrace ⊆ pt '' seedDom ∧
    ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)

def event : Set (ℕ → Curve) :=
  {d | (∃ α, Tendsto d atTop (𝓝 α)) ∧ (∃ y, Props y (limUnder atTop d)) ∧
    Tail d (limUnder atTop d)}

theorem isOpen_seedDom : IsOpen (pt '' seedDom) :=
  OnePoint.isOpen_image_coe.2 ((isOpen_lt continuous_const Complex.continuous_im).inter
    Metric.isOpen_ball)

theorem sigma_iff (α : Curve) :
    (∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)) ↔
    ∃ σ : ℚ, (σ:ℝ) ∈ Ioo (0:ℝ) 1 ∧ ∀ a b : I, (σ:ℝ) ≤ (b:ℝ) → a ≠ b → α.rep a ≠ α.rep b := by
  have hrun : ∀ a : I, α.run a = α.rep a := fun a => by
    rw [run_eq_proj]
    beta_reduce
    rw [projIcc_val]
  constructor
  · rintro ⟨σ, hσ, hinj, hdis⟩
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hσ.2
    refine ⟨s, ⟨hσ.1.trans hs1, hs2⟩, fun a b hb hab he => ?_⟩
    rw [← hrun, ← hrun] at he
    have hbσ : (b:ℝ) ∈ Icc σ 1 := ⟨hs1.le.trans hb, b.2.2⟩
    rcases lt_or_ge (a:ℝ) σ with h | h
    · exact Set.disjoint_left.1 hdis ⟨a, ⟨a.2.1, h⟩, rfl⟩ (he ▸ ⟨b, hbσ, rfl⟩)
    · exact hab (Subtype.ext (hinj ⟨h, a.2.2⟩ hbσ he))
  · rintro ⟨s, hs, h⟩
    have h' : ∀ a b : ℝ, a ∈ I → b ∈ I → (s:ℝ) ≤ b → α.run a = α.run b → a = b := by
      intro a b ha hb hsb he
      by_contra hab
      refine h ⟨a, ha⟩ ⟨b, hb⟩ hsb (fun e => hab (congrArg Subtype.val e)) ?_
      rw [← hrun, ← hrun]; exact he
    refine ⟨s, hs, fun a ha b hb he => ?_, Set.disjoint_left.2 ?_⟩
    · exact h' a b ⟨hs.1.le.trans ha.1, ha.2⟩ ⟨hs.1.le.trans hb.1, hb.2⟩ hb.1 he
    · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
      have := h' a b ⟨ha.1, ha.2.le.trans hs.2.le⟩ ⟨hs.1.le.trans hb.1, hb.2⟩ hb.1 he.symm
      rw [this] at ha
      exact absurd hb.1 (not_le.2 ha.2)

theorem measurable_rep_at (a : I) : Measurable fun c : Curve => c.rep a :=
  (continuous_eval_const a).measurable.comp Lib.CurveRepMeasurable.measurable_rep

theorem measurableSet_openTrace :
    MeasurableSet {α : Curve | α.openTrace ⊆ pt '' seedDom} := by
  have e : {α : Curve | α.openTrace ⊆ pt '' seedDom} =
      ⋂ k : ℕ, Curve.rep ⁻¹' {p : RawCurve |
        MapsTo p {t : I | (t:ℝ) ∈ Icc (1/((k:ℝ)+3)) (1 - 1/((k:ℝ)+3))} (pt '' seedDom)} := by
    ext α
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
    constructor
    · intro h k t ht
      have h0 := (third k).1
      have h1 : α.run t = α.rep t := by
        rw [run_eq_proj]; beta_reduce; rw [projIcc_val]
      rw [← h1]
      exact h ⟨t, ⟨h0.trans_le ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩, rfl⟩
    · rintro h _ ⟨t, ht, rfl⟩
      have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
      have h3 : 1/((k:ℝ)+3) ≤ 1/((k:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 := lt_of_le_of_lt h3 hk
      have h5 := lt_of_lt_of_le h4 (min_le_left _ _)
      have h6 := lt_of_lt_of_le h4 (min_le_right _ _)
      have h7 := h k (show (⟨t, htI⟩ : I) ∈ _ from ⟨h5.le, by show t ≤ 1 - 1/((k:ℝ)+3); linarith⟩)
      have h1 : α.run t = α.rep ⟨t, htI⟩ := by
        rw [run_eq_proj]; beta_reduce; rw [projIcc_of_mem _ htI]
      rwa [h1]
  rw [e]
  refine MeasurableSet.iInter fun k => Lib.CurveRepMeasurable.measurable_rep
    (ContinuousMap.isOpen_setOf_mapsTo ?_ isOpen_seedDom).measurableSet
  exact (isClosed_Icc.preimage continuous_subtype_val).isCompact

theorem measurableSet_sigma :
    MeasurableSet {α : Curve | ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧
      Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)} := by
  simp only [sigma_iff]
  have e : {α : Curve | ∃ σ : ℚ, (σ:ℝ) ∈ Ioo (0:ℝ) 1 ∧
      ∀ a b : I, (σ:ℝ) ≤ (b:ℝ) → a ≠ b → α.rep a ≠ α.rep b} =
      ⋃ σ : ℚ, {_α : Curve | (σ:ℝ) ∈ Ioo (0:ℝ) 1} ∩
        (⋃ k : ℕ, Curve.rep ⁻¹' {p : RawCurve | ∃ x : I × I, (σ:ℝ) ≤ (x.2:ℝ) ∧
          1/((k:ℝ)+1) ≤ dist x.1 x.2 ∧ p x.1 = p x.2})ᶜ := by
    ext α
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_preimage, not_exists,
      not_and]
    refine exists_congr fun σ => and_congr_right fun _ => ?_
    constructor
    · intro h k x hx hd
      refine h x.1 x.2 hx fun hh => ?_
      rw [hh, dist_self] at hd
      exact absurd hd (not_le.2 (by positivity))
    · intro h a b hb hab
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hab)
      exact h k (a, b) hb hk.le
  rw [e]
  refine MeasurableSet.iUnion fun σ => (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun k => Lib.CurveRepMeasurable.measurable_rep ?_).compl
  have hC : IsClosed {q : RawCurve × (I × I) | (σ:ℝ) ≤ (q.2.2:ℝ) ∧
      1/((k:ℝ)+1) ≤ dist q.2.1 q.2.2 ∧ q.1 q.2.1 = q.1 q.2.2} := by
    refine (isClosed_le continuous_const (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))).inter ((isClosed_le continuous_const
      ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))) (continuous_eval.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)))))
  have := isClosedMap_fst_of_compactSpace _ hC
  refine (IsClosed.measurableSet ?_)
  convert this using 1
  ext p
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]

theorem measurableSet_props : MeasurableSet {α : Curve | ∃ y, Props y α} := by
  have e : {α : Curve | ∃ y, Props y α} =
      {α : Curve | α.start = pt Complex.I} ∩
      Curve.finish ⁻¹' ((fun y : ℝ => pt (y:ℂ)) '' Ioo (-1) 1) ∩
      {α : Curve | α.openTrace ⊆ pt '' seedDom} ∩
      {α : Curve | ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧
        Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)} := by
    ext α
    constructor
    · rintro ⟨y, hy, h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, y, abs_lt.1 hy, h2.symm⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, y, hy, h2⟩, h3⟩, h4⟩
      exact ⟨y, abs_lt.2 hy, h1, h2.symm, h3, h4⟩
  rw [e]
  refine (((N1_1.measurable_start (measurableSet_singleton _)).inter
    (N1_1.measurable_finish ?_)).inter measurableSet_openTrace).inter measurableSet_sigma
  exact measurableSet_Ioo.image_of_continuousOn_injOn
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    (OnePoint.coe_injective.comp Complex.ofReal_injective).injOn

theorem measurable_lim : Measurable fun d : ℕ → Curve => limUnder atTop d :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (d : ℕ → Curve) => d n)
    fun n => (measurable_pi_apply n).stronglyMeasurable).measurable

theorem measurableSet_event : MeasurableSet event := by
  have h1 : MeasurableSet {d : ℕ → Curve | ∃ α, Tendsto d atTop (𝓝 α)} :=
    measurableSet_exists_tendsto (l := atTop) (f := fun (n : ℕ) (d : ℕ → Curve) => d n)
      fun n => measurable_pi_apply n
  have h3 : MeasurableSet {d : ℕ → Curve | Tail d (limUnder atTop d)} := by
    unfold Tail
    simp only [setOf_forall, setOf_exists]
    refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun hr => ?_
    have e : {d : ℕ → Curve | (d m).firstTime (shut n) < (r:ℝ) →
        dist ((d m).run r) (limUnder atTop d).finish ≤ 1/((j:ℝ)+1)} =
        {d : ℕ → Curve | (d m).firstTime (shut n) < (r:ℝ)}ᶜ ∪
        {d : ℕ → Curve | dist ((d m).rep ⟨r, hr⟩) (limUnder atTop d).finish ≤ 1/((j:ℝ)+1)} := by
      ext d
      have h : (d m).run r = (d m).rep ⟨r, hr⟩ := by
        rw [run_eq_proj]; beta_reduce; rw [projIcc_of_mem _ hr]
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, h, imp_iff_not_or]
    rw [e]
    refine (measurableSet_lt ((N37_3.measurable_firstTime (isClosed_shut n)).comp
      (measurable_pi_apply m)) measurable_const).compl.union (measurableSet_le ?_ measurable_const)
    exact ((measurable_rep_at _).comp (measurable_pi_apply m)).dist
      (N1_1.measurable_finish.comp measurable_lim)
  exact h1.inter ((measurable_lim measurableSet_props).inter h3)

/-! ### The event and the ray -/

theorem limit_eq {u : ℂ} {γ : Ray} {β : Curve}
    (h : Tendsto (Ray.geometry hWin u γ) atTop (𝓝 β)) : Ray.limitPath hWin u γ = β := by
  have hd : directedLimit atTop (Ray.geometry hWin u γ) β :=
    (CurveMeas.directedLimit_iff _ _).2 h
  have hd' : directedLimit atTop (Ray.geometry hWin u γ) (Ray.limitPath hWin u γ) :=
    Classical.epsilon_spec (p := fun c => directedLimit atTop (Ray.geometry hWin u γ) c) ⟨_, hd⟩
  exact tendsto_nhds_unique ((CurveMeas.directedLimit_iff _ _).1 hd') h

theorem lands_iff {u : ℂ} (hu : u.im = 1) (γ : Ray) (w : Sph) :
    Ray.lands hWin u γ w ↔ ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ sS γ n) → sS γ i < t →
      sdist (pt (path γ t + (u - Complex.I))) w < ε := by
  have h : ∀ t, Ray.atPoint hWin u γ t = path γ t + (u - Complex.I) := by
    intro t
    rw [path, N27_1.atPoint_eq_eta, N27_1.atPoint_eq_eta, around_eq hu]
    ring
  unfold Ray.lands
  simp only [h, around_eq hu]
  rfl

theorem lands_translate (a : ℂ) {A : ℝ → ℂ} {w : ℂ} {T : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → sdist (pt (A t)) (pt w) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t →
      sdist (pt (A t + a)) (pt (w + a)) < ε := by
  intro ε hε
  have huc : UniformContinuous (translate a) :=
    CompactSpace.uniformContinuous_of_continuous (N5_2.continuous_translate a)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 huc (ε / (Real.pi/2))
    (div_pos hε (by positivity))
  obtain ⟨i, hi⟩ := h δ hδ
  refine ⟨i, fun t ht hlt => ?_⟩
  have h1 := hd (lt_of_le_of_lt (dist_le_sdist _ _) (hi t ht hlt))
  refine lt_of_le_of_lt (CurveBorel.sdist_le_dist _ _) ?_
  rw [lt_div_iff₀ (by positivity)] at h1
  have h2 : dist (translate a (pt (A t))) (translate a (pt w)) =
      dist (pt (A t + a)) (pt (w + a)) := rfl
  rw [h2] at h1
  linarith

theorem props_map (a x y : ℂ) {α β : Curve} {S S' : Set ℂ} (ψ : I ≃o I)
    (h : ∀ t : I, β.run t = translate a (α.run (ψ t))) (hS : ∀ z ∈ S, z + a ∈ S')
    (hα : α.start = pt x ∧ α.finish = pt y ∧ α.openTrace ⊆ pt '' S ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)) :
    β.start = pt (x + a) ∧ β.finish = pt (y + a) ∧ β.openTrace ⊆ pt '' S' ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn β.run (Icc σ 1) ∧ Disjoint (β.run '' Ico 0 σ) (β.run '' Icc σ 1) := by
  obtain ⟨h1, h2, h3, σ, hσ, h4, h5⟩ := hα
  have h0 : ψ 0 = 0 := ψ.map_bot
  have h1' : ψ 1 = 1 := ψ.map_top
  have htinj : Function.Injective (translate a) := fun p q hpq => by
    have := congrArg (translate (-a)) hpq
    rwa [translate_neg_translate, translate_neg_translate] at this
  have hstart : β.start = pt (x + a) := by
    have e := h 0
    rw [h0] at e
    change β.run ((0:I):ℝ) = _
    rw [e]
    change translate a α.start = _
    rw [h1]; rfl
  have hfin : β.finish = pt (y + a) := by
    have e := h 1
    rw [h1'] at e
    change β.run ((1:I):ℝ) = _
    rw [e]
    change translate a α.finish = _
    rw [h2]; rfl
  refine ⟨hstart, hfin, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    set t' : I := ⟨t, ht.1.le, ht.2.le⟩ with ht'
    have h6 : (0:I) < ψ t' := by
      rw [← h0]; exact ψ.strictMono (show (0:I) < t' from ht.1)
    have h7 : ψ t' < 1 := by
      rw [← h1']; exact ψ.strictMono (show t' < 1 from ht.2)
    obtain ⟨z, hz, he⟩ := h3 ⟨(ψ t' : ℝ), ⟨h6, h7⟩, rfl⟩
    refine ⟨z + a, hS z hz, ?_⟩
    change _ = β.run (t':ℝ)
    rw [h t', ← he]; rfl
  · set σ' : I := ψ.symm ⟨σ, hσ.1.le, hσ.2.le⟩ with hσ'
    have hψσ : ψ σ' = ⟨σ, hσ.1.le, hσ.2.le⟩ := ψ.apply_symm_apply _
    have hσ'0 : (0:I) < σ' := by
      rw [← ψ.lt_iff_lt, h0, hψσ]; exact hσ.1
    have hσ'1 : σ' < 1 := by
      rw [← ψ.lt_iff_lt, h1', hψσ]; exact hσ.2
    have hge : ∀ b : ℝ, ∀ hb : b ∈ I, (σ':ℝ) ≤ b → (ψ ⟨b, hb⟩ : ℝ) ∈ Icc σ 1 := by
      intro b hb hle
      have : ψ σ' ≤ ψ ⟨b, hb⟩ := ψ.monotone hle
      rw [hψσ] at this
      exact ⟨this, (ψ ⟨b, hb⟩).2.2⟩
    refine ⟨σ', ⟨hσ'0, hσ'1⟩, ?_, ?_⟩
    · intro p hp q hq he
      have hpI : p ∈ I := ⟨σ'.2.1.trans hp.1, hp.2⟩
      have hqI : q ∈ I := ⟨σ'.2.1.trans hq.1, hq.2⟩
      have e1 := h ⟨p, hpI⟩
      have e2 := h ⟨q, hqI⟩
      change β.run p = _ at e1
      change β.run q = _ at e2
      rw [e1, e2] at he
      have h8 := h4 (hge p hpI hp.1) (hge q hqI hq.1) (htinj he)
      exact congrArg Subtype.val (ψ.injective (Subtype.ext h8))
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
      have hpI : p ∈ I := ⟨hp.1, hp.2.le.trans σ'.2.2⟩
      have hqI : q ∈ I := ⟨σ'.2.1.trans hq.1, hq.2⟩
      have e1 := h ⟨p, hpI⟩
      have e2 := h ⟨q, hqI⟩
      change β.run p = _ at e1
      change β.run q = _ at e2
      rw [e1, e2] at he
      have hlt : (ψ ⟨p, hpI⟩ : ℝ) < σ := by
        have : ψ ⟨p, hpI⟩ < ψ σ' := ψ.strictMono hp.2
        rwa [hψσ] at this
      exact Set.disjoint_left.1 h5 ⟨_, ⟨(ψ ⟨p, hpI⟩).2.1, hlt⟩, rfl⟩
        ⟨_, hge q hqI hq.1, htinj he⟩

/-- A regular ray near the seed `u` of height one is near every such seed. -/
theorem near_shift {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ) {u v : ℂ}
    (hu : u.im = 1) (hv : v.im = 1) (h : NearRay u γ) : NearRay v γ := by
  obtain ⟨y, hy, hl, hα⟩ := h
  have hure : u - Complex.I = (u.re : ℂ) := by
    refine Complex.ext (by simp) (by simp [hu])
  have hvre : v - Complex.I = (v.re : ℂ) := by
    refine Complex.ext (by simp) (by simp [hv])
  set y0 : ℝ := y - u.re with hy0
  have hl' := (lands_iff hu γ _).1 hl
  have hlI : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ sS γ n) → sS γ i < t →
      sdist (pt (path γ t)) (pt (y0:ℂ)) < ε := by
    intro ε hε
    have := lands_translate (-(u - Complex.I)) (A := fun t => path γ t + (u - Complex.I))
      (w := (y:ℂ)) (T := sS γ) hl' ε hε
    have e1 : (y:ℂ) + -(u - Complex.I) = (y0:ℂ) := by
      rw [hure, hy0]; push_cast; ring
    simpa only [add_neg_cancel_right, e1] using this
  obtain ⟨hQ, hlim⟩ := prefix_tendsto (y := y0) (sS_strict hex hg) (path_cont hex hg)
    (path_bot hex hg) hlI
  set F : ℝ → Sph := whole Complex.I y0 (path γ) (clockOf (sS γ)) with hF
  have hcl : Clocked (path γ) (sS γ) (clockOf (sS γ)) := clocked_clockOf (sS_strict hex hg)
  have hFnp : ∀ x y' : I, x < y' → ¬ ∀ z ∈ Icc x y', F z = F x :=
    noPause_whole hex hg (y := y0) hcl (fun t ht => ht)
      (monotone_nat_of_le_succ fun n => (sS_strict hex hg n).le)
  have hlimv : ∀ w : ℂ, w.im = 1 → Ray.limitPath hWin w γ =
      Curve.ofFun (translate (w - Complex.I) ∘ F) := by
    intro w hw
    refine limit_eq ?_
    have e : Ray.geometry hWin w γ = fun i =>
        (Curve.ofFun (pre Complex.I (path γ) (sS γ i))).map (translate (w - Complex.I)) := by
      funext i
      rw [← geom_I hex hg i]
      have h1 : Ray.geometry hWin w γ i =
          (Ray.code Vw γ i).map (translate w) := by
        unfold Ray.geometry
        rw [around_eq hw]
      have h2 : Ray.geometry hWin Complex.I γ i = (Ray.code Vw γ i).map (translate Complex.I) := rfl
      have hGc : ContinuousOn (pre Complex.I (path γ) (sS γ i)) I :=
        pre_continuous (path_bot hex hg) (path_cont hex hg (i+1)) (sS_strict hex hg i)
      set f0 : ℝ → Sph := fun τ => if τ ≤ 0 then pt 0 else pt ((γ i).η (sS γ i + Real.log τ))
        with hf0
      have hfg : ∀ τ ∈ I, translate Complex.I (f0 τ) = pre Complex.I (path γ) (sS γ i) τ := by
        intro τ hτ
        rw [hf0]
        unfold pre
        beta_reduce
        split
        · change pt (0 + Complex.I) = pt Complex.I
          rw [zero_add]
        · have hlog : Real.log τ ≤ 0 := Real.log_nonpos hτ.1 hτ.2
          rw [path_eq hex hg (n := i) (t := sS γ i + Real.log τ) (by linarith)]
          rfl
      have hfc : ContinuousOn f0 I := by
        refine ((N5_2.continuous_translate (-Complex.I)).comp_continuousOn hGc).congr fun τ hτ => ?_
        change f0 τ = translate (-Complex.I) (pre Complex.I (path γ) (sS γ i) τ)
        rw [← hfg τ hτ, translate_neg_translate]
      have hcode : Ray.code Vw γ i = Curve.ofFun f0 := rfl
      have hcomp : ∀ z : ℂ, (Curve.ofFun f0).map (translate z) = Curve.ofFun (translate z ∘ f0) :=
        fun z => N5_2.map_ofFun hfc (N5_2.continuous_translate z)
      have hI : Ray.geometry hWin Complex.I γ i = Curve.ofFun (translate Complex.I ∘ f0) := by
        rw [h2, hcode, hcomp]
      have hIc : ContinuousOn (translate Complex.I ∘ f0) I :=
        (N5_2.continuous_translate Complex.I).comp_continuousOn hfc
      rw [h1, hcode, hcomp, hI, N5_2.map_ofFun hIc (N5_2.continuous_translate _)]
      refine ofFun_congr fun τ _ => ?_
      change translate w (f0 τ) = translate (w - Complex.I) (translate Complex.I (f0 τ))
      induction f0 τ using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change pt (z + w) = pt (z + Complex.I + (w - Complex.I))
        congr 1; ring
    rw [e]
    have h2 := ((N17_2Chart.continuous_mapCurve
      (N5_2.continuous_translate (w - Complex.I))).tendsto _).comp hlim
    rw [N5_2.map_ofFun hQ (N5_2.continuous_translate _)] at h2
    exact h2
  set Fu : ℝ → Sph := translate (u - Complex.I) ∘ F with hFu
  set Fv : ℝ → Sph := translate (v - Complex.I) ∘ F with hFv
  have htinj : ∀ a : ℂ, Function.Injective (translate a) := fun a p q hpq => by
    have := congrArg (translate (-a)) hpq
    rwa [translate_neg_translate, translate_neg_translate] at this
  have hnp : ∀ a : ℂ, ContinuousOn (translate a ∘ F) I ∧
      ∀ x y' : I, x < y' → ¬ ∀ z ∈ Icc x y', (translate a ∘ F) z = (translate a ∘ F) x := fun a =>
    ⟨(N5_2.continuous_translate a).comp_continuousOn hQ,
      fun x y' hxy hc => hFnp x y' hxy fun z hz => htinj a (hc z hz)⟩
  obtain ⟨φu, hφu⟩ := N28_4.run_param_of_noPause (hnp (u - Complex.I)).1 (hnp (u - Complex.I)).2
  obtain ⟨φv, hφv⟩ := N28_4.run_param_of_noPause (hnp (v - Complex.I)).1 (hnp (v - Complex.I)).2
  have hrun : ∀ t : I, (Curve.ofFun Fv).run t =
      translate (v - u) ((Curve.ofFun Fu).run (φv.trans φu.symm t)) := by
    intro t
    rw [hFv, hFu, hφv t, hφu]
    have e : φu (φv.trans φu.symm t) = φv t := φu.apply_symm_apply _
    rw [e]
    change translate (v - Complex.I) (F (φv t)) =
      translate (v - u) (translate (u - Complex.I) (F (φv t)))
    induction F (φv t) using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change pt (z + (v - Complex.I)) = pt (z + (u - Complex.I) + (v - u))
      congr 1; ring
  have hvu : v - u = ((v.re - u.re : ℝ) : ℂ) := by
    refine Complex.ext (by simp) (by simp [hu, hv])
  rw [hlimv u hu] at hα
  have hS : ∀ z ∈ H ∩ Metric.ball (u.re : ℂ) (5 / 2 * u.im),
      z + (v - u) ∈ H ∩ Metric.ball (v.re : ℂ) (5 / 2 * v.im) := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, ?_⟩
    · change 0 < (z + (v - u)).im
      rw [hvu, Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz1
    · rw [Metric.mem_ball, Complex.dist_eq] at hz2 ⊢
      rw [hvu, hv]
      rw [hu] at hz2
      have e : z + ((v.re - u.re : ℝ):ℂ) - (v.re:ℂ) = z - (u.re:ℂ) := by push_cast; ring
      rwa [e]
  have hβ := props_map (v - u) u (y:ℂ) (φv.trans φu.symm) hrun hS hα
  have hyv : (y:ℂ) + (v - u) = ((y0 + v.re : ℝ) : ℂ) := by
    rw [hvu, hy0]; push_cast; ring
  have huv : u + (v - u) = v := by ring
  rw [hyv, huv] at hβ
  refine ⟨y0 + v.re, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_right, hv]
    rwa [hu] at hy
  · refine (lands_iff hv γ _).2 ?_
    have := lands_translate (v - Complex.I) (A := path γ) (w := (y0:ℂ)) (T := sS γ) hlI
    have e1 : (y0:ℂ) + (v - Complex.I) = ((y0 + v.re : ℝ) : ℂ) := by
      rw [hvre]; push_cast; ring
    rw [e1] at this
    exact this
  · rw [hlimv v hv]
    exact hβ

theorem ball_re_I : H ∩ Metric.ball (Complex.I.re : ℂ) (5 / 2 * Complex.I.im) = seedDom := by
  simp [seedDom]

theorem near_mem {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ)
    (h : NearRay Complex.I γ) : dseq γ ∈ event := by
  obtain ⟨y, hy, hl, hα⟩ := h
  rw [ball_re_I] at hα
  rw [Complex.I_re, sub_zero, Complex.I_im] at hy
  have hlI : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ sS γ n) → sS γ i < t →
      sdist (pt (path γ t)) (pt (y:ℂ)) < ε := by
    have := (lands_iff Complex.I_im γ _).1 hl
    simpa only [sub_self, add_zero, realPt] using this
  obtain ⟨hQ, hlim⟩ := prefix_tendsto (y := y) (sS_strict hex hg) (path_cont hex hg)
    (path_bot hex hg) hlI
  set F : ℝ → Sph := whole Complex.I y (path γ) (clockOf (sS γ)) with hF
  have hcl : Clocked (path γ) (sS γ) (clockOf (sS γ)) := clocked_clockOf (sS_strict hex hg)
  have hgeo : Ray.geometry hWin Complex.I γ = fun i =>
      Curve.ofFun (pre Complex.I (path γ) (sS γ i)) := funext (geom_I hex hg)
  have hlp : Ray.limitPath hWin Complex.I γ = Curve.ofFun F := limit_eq (by rw [hgeo]; exact hlim)
  rw [hlp] at hα
  have htr : (Curve.ofFun F).trace = F '' I := N5_2.trace_ofFun hQ
  have hdom : ∀ t, (∃ n, t ≤ sS γ n) → path γ t ∈ seedDom := by
    intro t ht
    have hH := path_H hex hg ht
    obtain ⟨τ, hτ, hτt⟩ := hcl.surj t ht
    have hmem : pt (path γ t) ∈ (Curve.ofFun F).trace := by
      rw [htr]
      refine ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, ?_⟩
      rw [hF, whole_mid hτ, hτt]
    obtain ⟨s, hs, he⟩ := hmem
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · have h1 : (Curve.ofFun F).run s = pt Complex.I := by rw [← h0]; exact hα.1
      rw [h1] at he
      rw [← OnePoint.coe_injective he]
      refine ⟨show 0 < Complex.I.im by simp, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; norm_num
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · have h2 : (Curve.ofFun F).run s = pt (y:ℂ) := by rw [h1]; exact hα.2.1
      rw [h2] at he
      rw [← OnePoint.coe_injective he] at hH
      have h3 : 0 < ((y:ℂ)).im := hH
      simp at h3
    · obtain ⟨z, hz, hze⟩ := hα.2.2.1 ⟨s, ⟨h0, h1⟩, rfl⟩
      rw [he] at hze
      rwa [← OnePoint.coe_injective hze]
  have hlive : ∀ t, (∃ n, t ≤ sS γ n) ↔ (∃ n, t ≤ tT γ n) := by
    intro t
    constructor
    · intro ht
      refine le_tT hex hg ht fun s hs => ?_
      obtain ⟨n, hn⟩ := ht
      have h1 := (hdom s ⟨n, hs.trans hn⟩).2
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [Metric.mem_ball, Complex.dist_eq, sub_neg_eq_add, sub_add_cancel]
      exact h1
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := tT_le hex hg n
      exact ⟨m, hn.trans hm⟩
  have hce := clockOf_congr hlive
  have hlT : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ tT γ n) → tT γ i < t →
      sdist (pt (path γ t)) (pt (y:ℂ)) < ε := by
    intro ε hε
    obtain ⟨i, hi⟩ := hlI ε hε
    obtain ⟨n, hn⟩ := (hlive (sS γ i)).1 ⟨i, le_rfl⟩
    exact ⟨n, fun t ht hlt => hi t ((hlive t).2 ht) (lt_of_le_of_lt hn hlt)⟩
  have hlimT := (prefix_tendsto (y := y) (tT_strict hex hg) (path_cont_T hex hg)
    (path_bot hex hg) hlT).2
  rw [← hce, ← hF] at hlimT
  have hd : Tendsto (dseq γ) atTop (𝓝 (Curve.ofFun F)) := by
    rw [show dseq γ = fun n => Curve.ofFun (pre Complex.I (path γ) (tT γ n)) from
      funext (dseq_eq hex hg)]
    exact hlimT
  have hL : limUnder atTop (dseq γ) = Curve.ofFun F := hd.limUnder_eq
  refine ⟨⟨_, hd⟩, ⟨y, ?_⟩, ?_⟩
  · rw [hL]
    exact ⟨hy, hα⟩
  · rw [hL]
    exact (tail_iff hex hg hα.2.1).2 hlT

theorem mem_near {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ)
    (h : dseq γ ∈ event) : NearRay Complex.I γ := by
  obtain ⟨⟨β, hβ⟩, ⟨y, hP⟩, htail⟩ := h
  have hL : limUnder atTop (dseq γ) = β := hβ.limUnder_eq
  rw [hL] at hP htail
  obtain ⟨hy, hα⟩ := hP
  have hlT := (tail_iff hex hg hα.2.1).1 htail
  have hlive := live_eq (y := y) (sS_strict hex hg) (tT_strict hex hg) (tT_le hex hg)
    (path_cont hex hg) (fun t ht => path_H hex hg ht) hlT
  have hce := clockOf_congr hlive
  have hlimT := (prefix_tendsto (y := y) (tT_strict hex hg) (path_cont_T hex hg)
    (path_bot hex hg) hlT).2
  have hlI : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ sS γ n) → sS γ i < t →
      sdist (pt (path γ t)) (pt (y:ℂ)) < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := hlT ε hε
    obtain ⟨i, hi⟩ := tT_le hex hg n
    exact ⟨i, fun t ht hlt => hn t ((hlive t).1 ht) (lt_of_le_of_lt hi hlt)⟩
  have hlim := (prefix_tendsto (y := y) (sS_strict hex hg) (path_cont hex hg)
    (path_bot hex hg) hlI).2
  rw [← hce] at hlimT
  have hd : Tendsto (dseq γ) atTop
      (𝓝 (Curve.ofFun (whole Complex.I y (path γ) (clockOf (sS γ))))) := by
    rw [show dseq γ = fun n => Curve.ofFun (pre Complex.I (path γ) (tT γ n)) from
      funext (dseq_eq hex hg)]
    exact hlimT
  have he : β = Curve.ofFun (whole Complex.I y (path γ) (clockOf (sS γ))) :=
    tendsto_nhds_unique hβ hd
  have hgeo : Ray.geometry hWin Complex.I γ = fun i =>
      Curve.ofFun (pre Complex.I (path γ) (sS γ i)) := funext (geom_I hex hg)
  have hlp : Ray.limitPath hWin Complex.I γ = β := limit_eq (by rw [hgeo, he]; exact hlim)
  refine ⟨y, ?_, ?_, ?_⟩
  · rwa [Complex.I_re, sub_zero, Complex.I_im]
  · refine (lands_iff Complex.I_im γ _).2 ?_
    simpa only [sub_self, add_zero, realPt] using hlI
  · rw [hlp, ball_re_I]
    exact hα

/-! ### The field on the window -/

theorem good_ae (q : ℝ) (hk : flowing q) (m : ℂ → ℝ) (hU : properData Vw m) :
    ∀ᵐ x ∂maximal (Seed.flow q 0 0) Vw m, GoodRay x.1 := by
  have h23 : N27_1.H23 := IGBlueprint.n23_1
  have hp := N27_1.flow_good' hk
  obtain ⟨hex, -, hst, -⟩ := N27_5.maximal_exit_law hp hU
  obtain ⟨-, -, hlaw⟩ := N27_1.maximal_spec N30_2Fin.h22 hp hU
  have hgeo := N27_1.SimpleLink.ae_geometricTo_of_exitLaws hlaw fun i =>
    N27_1.exitJoint_spec N30_2Fin.h22 hp hU (hex.1 i).1
  have hsl := N27_1.FreshLift.ae_simpleLift_stages N30_2Fin.h22 h23 hp
    (show (Seed.flow q 0 0).q < 4 from hk.2) hU
  filter_upwards [hst, hgeo, hsl] with x h1 h2 h3
  exact ⟨h1.1, h2, h3, fun i => (h1.2 i).1⟩

theorem snd_law (q : ℝ) (hk : flowing q) (m : ℂ → ℝ) (hU : properData Vw m)
    (hex : Exhausts Vw (exhauster Vw)) :
    (maximal (Seed.flow q 0 0) Vw m).map Prod.snd = gffLaw Vw m := by
  have hp := N27_1.flow_good' hk
  obtain ⟨-, -, -, hlaw⟩ := N27_5.maximal_exit_law hp hU
  have hV := exitW 0 (insideC_V 0)
  have h := hlaw (Wn 0) (jn 0) hV (jn_spec hex 0)
  have hJ := (N27_1.exitJoint_spec N30_2Fin.h22 hp hU hV).1
  have h1 := N22_1Fin.gff_map_eq hU hJ
  rw [← h1, ← h.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h.1]
  rfl

theorem transport_near (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (L R c : ℝ) (u : ℂ) (hu1 : u.im = 1)
    (hfar : 3 * u.im < |u.re|) (hR : 0 < u.re → R = c) (hL : u.re < 0 → L = c)
    (h : 0 < maximal (Seed.flow q 0 0) Vw (fun _ => c) {y | NearRay Complex.I y.1}) :
    0 < ((maximal (Seed.flow q 0 0) (around hWin u)
      (fun w => R + (L - R) * ((w + u).arg / Real.pi))).map Prod.fst) {γ | NearRay u γ} := by
  have hk : flowing q := ⟨hq.1, hq.2⟩
  have hp := N27_1.flow_good' hk
  set p := Seed.flow q 0 0 with hpdef
  set m1 : ℂ → ℝ := fun _ => c with hm1
  set m2 : ℂ → ℝ := fun w => R + (L - R) * ((w + u).arg / Real.pi) with hm2
  have hU1 : properData Vw m1 := N27_1.properData_aroundI c
  have hU2 : properData Vw m2 := by
    have hm : Harmonic (points hWin) (fun z : ℂ => R + (L - R) * (z.arg / Real.pi)) := by
      intro z hz
      have h := (Lib.N7_4.harmonicOnNhd_arg_H z hz).const_smul (c := (L - R) / Real.pi)
      have h2 := (InnerProductSpace.harmonicAt_const (x := z) R).add h
      have e : (fun z : ℂ => R + (L - R) * (z.arg / Real.pi)) =
          (fun _ => R) + ((L - R) / Real.pi) • fun w : ℂ => w.arg := by
        funext w
        simp [div_mul_eq_mul_div, mul_div_assoc]
      rw [e]; exact h2
    have hc : IsConnected (points hWin) :=
      ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
    have huH : u ∈ points hWin := by show 0 < u.im; rw [hu1]; norm_num
    have h := Lib.N30_2Around.properData_around (U := hWin) (z := u) 0 Lib.N6_4Fin.greenian_hWin
      N27_1.hWin_ne_top hc hm huH
    rw [around_eq hu1] at h
    simpa only [add_zero] using h
  rw [around_eq hu1]
  obtain ⟨hex, -, -, hlaw1⟩ := N27_5.maximal_exit_law hp hU1
  obtain ⟨-, -, -, hlaw2⟩ := N27_5.maximal_exit_law hp hU2
  set M1 := maximal p Vw m1 with hM1
  set M2 := maximal p Vw m2 with hM2
  have hgood1 : ∀ᵐ x ∂M1, GoodRay x.1 := good_ae q hk m1 hU1
  have hgood2 : ∀ᵐ x ∂M2, GoodRay x.1 := good_ae q hk m2 hU2
  have hGraph : PlaneGraph p :=
    (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).1
  have hreader : ∀ n, ∃ A : Window, A ≤ Wn (n+1) ∧ ∃ k : ModField A p.r → Curve,
      Measurable k ∧ ∀ J : Measure (ExitPair Vw), ExitPrescription p m1 (Wn n) J →
        ∀ᵐ x ∂J, k (reduceField p.r (restrictDist A x.2)) = x.1.exitPath (Wn n) := by
    intro n
    obtain ⟨A, hA, -, k, hkm, hkJ, -⟩ := N29_11.exit_reader_two_sided p hp (U := Vw) (V := Wn n)
      (O := Wn (n+1)) (m := m1) hU1 (exitW n (insideC_V n)) (exitW (n+1) (insideC_V (n+1)))
      (insideC_W n) hGraph
    exact ⟨A, hA, k, hkm, hkJ⟩
  choose A hA k hkm hkJ using hreader
  have hAV : ∀ n, A n ≤ Vw := fun n =>
    (hA n).trans (subset_closure.trans (insideC_V (n+1)).2)
  set D : ℕ → Fld Vw → Curve := fun n h =>
    (k n (reduceField p.r (restrictDist (A n) h))).map (translate Complex.I) with hD
  have hstarts : ∀ e : PlaneRay, e ∈ N22_1.PrefixRegular → Tendsto e.η atBot (𝓝 0) → e ∈ Starts :=
    fun e he h0 => starts_of ⟨he.1.1.1, he.1.1.2, he.1.2⟩ h0
  -- reading of the first family
  have h1 : ∀ n, ∀ᵐ x ∂M1,
      k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) (x.1 (jn n)) := by
    intro n
    have hV := exitW n (insideC_V n)
    have hl := hlaw1 (Wn n) (jn n) hV (jn_spec hex n)
    have hJ := hkJ n _ (N27_1.exitJoint_spec N30_2Fin.h22 hp hU1 hV)
    rw [← hl.2] at hJ
    filter_upwards [ae_of_ae_map hl.1 hJ, hgood1] with x hx hg
    have hreg := hg.reg (jn n)
    have hpc : N20_0.planeContinuous (x.1 (jn n)) = x.1 (jn n) := by
      unfold N20_0.planeContinuous
      rw [if_pos hreg.1]
    obtain ⟨hc, h0⟩ := ray_cont hex hg (jn n)
    have hst := hstarts _ hreg h0
    rw [hx, exitCurve_eq (Wn n) hst]
    change ((N20_0.planeContinuous (x.1 (jn n))).exitRay (Wn n)).exitPath (Wn n) = _
    rw [hpc]
    refine N35_1.exitPath_exitRay (by rw [points_Wn]; exact zero_Wset n)
      subset_rfl hc h0 ⟨_, by rw [points_Wn]; exact (exit_W hex hg n).1⟩
  -- the exit ray of a regular stage
  have hexit : ∀ (γ : Ray), GoodRay γ → ∀ n,
      exitCurve (Wn n) ((N20_0.planeContinuous (γ (jn n))).exitRay (Wn n)) =
        exitCurve (Wn n) (γ (jn n)) := by
    intro γ hg n
    have hreg := hg.reg (jn n)
    have hpc : N20_0.planeContinuous (γ (jn n)) = γ (jn n) := by
      unfold N20_0.planeContinuous
      rw [if_pos hreg.1]
    obtain ⟨hc, h0⟩ := ray_cont hex hg (jn n)
    have hst := hstarts _ hreg h0
    rw [hpc]
    have hst' : (γ (jn n)).exitRay (Wn n) ∈ Starts := by
      have hm : Continuous (min ((γ (jn n)).exitTime (Wn n))) :=
        continuous_const.min continuous_id
      refine starts_of ⟨hreg.1.1.1.comp hm, hreg.1.1.2.comp hm, hreg.1.2.comp hm⟩ ?_
      refine h0.congr' ?_
      filter_upwards [eventually_le_atBot ((γ (jn n)).exitTime (Wn n))] with t ht
      show _ = (γ (jn n)).η (min ((γ (jn n)).exitTime (Wn n)) t)
      rw [min_eq_right ht]
    rw [exitCurve_eq (Wn n) hst', exitCurve_eq (Wn n) hst]
    refine N35_1.exitPath_exitRay (by rw [points_Wn]; exact zero_Wset n)
      subset_rfl hc h0 ⟨_, by rw [points_Wn]; exact (exit_W hex hg n).1⟩
  -- transfer to the second family
  have h2 : ∀ n, ∀ᵐ x ∂M2,
      k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) (x.1 (jn n)) := by
    intro n
    have hV := exitW n (insideC_V n)
    have hl1 := hlaw1 (Wn n) (jn n) hV (jn_spec hex n)
    have hl2 := hlaw2 (Wn n) (jn n) hV (jn_spec hex n)
    set J1 := exitJoint p m1 (Wn n) Vw with hJ1
    set J2 := exitJoint p m2 (Wn n) Vw with hJ2
    have hOV : Wn (n+1) ≤ Vw := subset_closure.trans (insideC_V (n+1)).2
    have hres : ∀ h : Fld Vw, restrictDist (A n) (restrictField (Wn (n+1)) h) =
        restrictDist (A n) h := fun h => by
      rw [N25_2.restrictField_eq hOV, N25_2.restrictDist_restrictDist (hA n) hOV]
    have hkmeas : Measurable fun z : Fld (Wn (n+1)) =>
        k n (reduceField p.r (restrictDist (A n) z)) :=
      (hkm n).comp ((show Measurable (reduceField (U := A n) p.r) from fun _ h => h).comp
        (InteractingSLE.GFF.measurable_restrictDist (A n)))
    set E : Set (Fld (Wn (n+1)) × Curve) :=
      {z | k n (reduceField p.r (restrictDist (A n) z.1)) = z.2} with hE
    have hEm : MeasurableSet E := measurableSet_eq_fun (hkmeas.comp measurable_fst) measurable_snd
    have hkmeas' : Measurable fun x : ExitPair Vw =>
        k n (reduceField p.r (restrictDist (A n) x.2)) :=
      (hkm n).comp ((show Measurable (reduceField (U := A n) p.r) from fun _ h => h).comp
        ((InteractingSLE.GFF.measurable_restrictDist (A n)).comp measurable_snd))
    have hF : MeasurableSet {x : ExitPair Vw |
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) x.1} :=
      measurableSet_eq_fun hkmeas' ((measurable_exitCurve (Wn n)).comp measurable_fst)
    have hJ1a : ∀ᵐ x ∂J1,
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) x.1 := by
      rw [← hl1.2]
      refine (ae_map_iff hl1.1 hF).2 ?_
      filter_upwards [h1 n, hgood1] with x hx hg
      change _ = exitCurve (Wn n) ((N20_0.planeContinuous (x.1 (jn n))).exitRay (Wn n))
      rw [hexit x.1 hg n]
      exact hx
    have hac := N27_5Fin.exit_ac hp (U := Vw) (U' := Vw) (V := Wn n) (O := Wn (n+1))
      (m := m2) (m' := m1) hU2 hU1 (by rw [points_Wn]; exact zero_Wset n)
      (exitW n (insideC_V n)).2.1 (insideC_W n) (insideC_V (n+1)) (insideC_V (n+1))
    have hobs : Measurable (N27_5Fin.obs (U := Vw) (Wn n) (Wn (n+1))) :=
      N27_5Fin.measurable_obs hOV
    have hE1 : ∀ᵐ z ∂J1.map (N27_5Fin.obs (Wn n) (Wn (n+1))), z ∈ E := by
      refine (ae_map_iff hobs.aemeasurable hEm).2 ?_
      filter_upwards [hJ1a] with x hx
      show k n (reduceField p.r (restrictDist (A n) (restrictField (Wn (n+1)) x.2))) =
        exitCurve (Wn n) x.1
      rw [hres]; exact hx
    have hE2 := (ae_map_iff hobs.aemeasurable hEm).1 (hac.ae_le hE1)
    have hJ2a : ∀ᵐ x ∂J2,
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) x.1 := by
      filter_upwards [hE2] with x hx
      have hx' : k n (reduceField p.r (restrictDist (A n) (restrictField (Wn (n+1)) x.2))) =
        exitCurve (Wn n) x.1 := hx
      rwa [hres] at hx'
    rw [← hl2.2] at hJ2a
    filter_upwards [ae_of_ae_map hl2.1 hJ2a, hgood2] with x hx hg
    rw [hx]
    exact hexit x.1 hg n
  have hread : ∀ (M : Measure (Ray × Fld Vw)), (∀ᵐ x ∂M, GoodRay x.1) →
      (∀ n, ∀ᵐ x ∂M,
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) (x.1 (jn n))) →
      ∀ᵐ x ∂M, (dseq x.1 ∈ event ↔ (fun n => D n x.2) ∈ event) := by
    intro M _ h
    filter_upwards [ae_all_iff.2 h] with x hx
    have e : dseq x.1 = fun n => D n x.2 := by
      funext n
      rw [hD]
      beta_reduce
      rw [hx n]
      rfl
    rw [e]
  -- the two field laws on the window
  have hs1 : M1.map Prod.snd = gffLaw Vw m1 := snd_law q hk m1 hU1 hex
  have hs2 : M2.map Prod.snd = gffLaw Vw m2 := snd_law q hk m2 hU2 hex
  set C : Corridor := ⟨win (H ∩ Metric.ball 0 (23/8)), win (H ∩ Metric.ball 0 (11/4)), -1, 1,
    fun z => z - Complex.I, fun _ => 0⟩ with hC
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hpo : points C.outer = H ∩ Metric.ball 0 (23/8) := (hHo.inter Metric.isOpen_ball).interior_eq
  have hpb : points C.obs = H ∩ Metric.ball 0 (11/4) := (hHo.inter Metric.isOpen_ball).interior_eq
  have hconn : ∀ r : ℝ, 1 < r → IsConnected (H ∩ Metric.ball (0:ℂ) r) := fun r hr => by
    refine ⟨⟨Complex.I, show 0 < Complex.I.im by simp, ?_⟩,
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; exact hr
  have hcontact : ∀ x : ℝ, x ∈ C.contacts → |x| ≤ 11/4 := by
    intro x hx
    have h1 : (x:ℂ) ∈ closure (points C.obs) := hx
    rw [hpb] at h1
    have h2 := Metric.closure_ball_subset_closedBall (closure_mono inter_subset_right h1)
    rwa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h2
  have hIoo : Ioo (-2:ℝ) 2 ⊆ C.contacts := by
    intro x hx
    show (x:ℂ) ∈ closure (points C.obs)
    rw [hpb]
    have hlim : Tendsto (fun s : ℝ => (x:ℂ) + s * Complex.I) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
      have h : Continuous fun s : ℝ => (x:ℂ) + s * Complex.I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have := h.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with s hs
    refine ⟨?_, ?_⟩
    · show 0 < ((x:ℂ) + s * Complex.I).im
      simpa using hs.1
    · rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1]
      have := abs_lt.2 hx
      linarith [hs.2]
  have hfV : ∀ z ∈ H, z - Complex.I ∈ points Vw := by
    intro z hz
    refine N27_1.mem_aroundI.2 ?_
    have h : 0 < z.im := hz
    rw [Complex.sub_im, Complex.I_im]; linarith
  have hfits : C.fits Vw := by
    refine ⟨hU1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpo]; exact ⟨hHo.inter Metric.isOpen_ball, hconn _ (by norm_num)⟩
    · rw [hpo]; exact inter_subset_left
    · rw [hpb]; exact ⟨hHo.inter Metric.isOpen_ball, hconn _ (by norm_num)⟩
    · rw [hpb]
      exact (isCompact_closedBall (0:ℂ) (11/4)).of_isClosed_subset isClosed_closure
        ((closure_mono inter_subset_right).trans Metric.closure_ball_subset_closedBall)
    · rw [hpb, hpo]
      rintro z ⟨hz, hzH⟩
      have h2 := Metric.closure_ball_subset_closedBall (closure_mono inter_subset_right hz)
      exact ⟨hzH, Metric.closedBall_subset_ball (by norm_num) h2⟩
    · rw [hpb, hpo]
      exact inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num))
    · show (-1:ℝ) ≠ 1
      norm_num
    · exact interior_maximal hIoo isOpen_Ioo (show (-1:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)
    · exact interior_maximal hIoo isOpen_Ioo (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)
    · exact (differentiable_id.sub_const _).differentiableOn
    · exact sub_left_injective.injOn
    · intro z hz
      rw [hpo] at hz
      exact hfV z hz.1
    · refine ⟨continuousOn_const, fun z _ => ?_⟩
      have e : deriv C.f z = 1 := ((hasDerivAt_id z).sub_const Complex.I).deriv
      rw [e]
      refine ⟨one_ne_zero, ?_⟩
      rw [norm_one, Complex.ofReal_one, one_mul]
      show (1:ℂ) = cis 0
      simp [cis]
    · intro x hx
      have hx' := hcontact x hx
      refine ⟨1/16, by norm_num, ?_, ?_⟩
      · rw [hpo]
        rintro z ⟨hz1, hz2⟩
        refine ⟨hz2, ?_⟩
        rw [Metric.mem_ball] at hz1 ⊢
        have h3 := dist_triangle z (x:ℂ) 0
        rw [dist_zero_right (x:ℂ), Complex.norm_real, Real.norm_eq_abs] at h3
        linarith
      · intro t _ K hK hKc
        have ht : (t:ℂ) - Complex.I ∉ K := fun h => by
          have h2 := N27_1.mem_aroundI.1 (hK h)
          simp at h2
        have h3 : Tendsto (fun z : ℂ => z - Complex.I) (𝓝[H] (t:ℂ)) (𝓝 ((t:ℂ) - Complex.I)) :=
          ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
        exact h3.eventually (hKc.isClosed.isOpen_compl.mem_nhds ht)
  set lm : ℝ := Real.pi / Real.sqrt q with hlm
  have hlm0 : 0 < lm := div_pos Real.pi_pos (Real.sqrt_pos.2 hq.1)
  set w : Word := ⟨[(0, -1 - c/lm)], [(0, c/lm - 1)]⟩ with hw
  have hword : w.ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b _
      have : a = b := by
        have h1 : w.left.length = 1 := rfl
        exact Fin.ext (by have := a.2; have := b.2; omega)
      rw [this]
    · intro i
      have h1 : w.left.length = 1 := rfl
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact le_of_eq rfl
    · intro a b _
      have : a = b := by
        have h1 : w.right.length = 1 := rfl
        exact Fin.ext (by have := a.2; have := b.2; omega)
      rw [this]
    · intro i
      have h1 : w.right.length = 1 := rfl
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact le_of_eq rfl
  have hheights : ∀ x : ℝ, x ≠ 0 → w.heights q x = c := by
    intro x hx
    have hl1 : w.left.length = 1 := rfl
    have hr1 : w.right.length = 1 := rfl
    have hxL : ∀ i, w.xL i = 0 ∧ w.ρL i = -1 - c/lm := fun i => by
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact ⟨rfl, rfl⟩
    have hxR : ∀ i, w.xR i = 0 ∧ w.ρR i = c/lm - 1 := fun i => by
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact ⟨rfl, rfl⟩
    have hsum : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → ℝ) (a : ℝ), (∀ i, f i = a) →
        ∑ i, f i = a := by
      intro n hn f a hf
      subst hn
      simp [hf]
    unfold Word.heights InteractingSLE.forceBoundaryData
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos h, Finset.filter_true_of_mem (fun i _ => by rw [(hxL i).1]; exact h),
        hsum _ hl1 w.ρL _ fun i => (hxL i).2, ← hlm]
      rw [show -(Real.pi / Real.sqrt q) = -lm from rfl]
      field_simp
      ring
    · rw [if_neg (not_lt.2 h.le), Finset.filter_true_of_mem (fun i _ => by
        rw [(hxR i).1]; exact h.le), hsum _ hr1 w.ρR _ fun i => (hxR i).2]
      rw [show Real.pi / Real.sqrt q = lm from rfl]
      field_simp
      ring
  have hmean : ∀ z ∈ H, w.mean q z = c := by
    have hspec := Lib.N4_1.mean_spec' q w
    obtain ⟨v, hv, huniq⟩ :=
      InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
        (κ := q) (ρL := w.ρL) (ρR := w.ρR) (vL := w.xL) (vR := w.xR)
    have hcst : InteractingSLE.IsBoundedHarmonicExtension (w.heights q) w.marks (fun _ => c) := by
      refine ⟨fun z _ => InnerProductSpace.harmonicAt_const c, ⟨|c|, fun _ _ => le_rfl⟩, ?_⟩
      intro x hx
      have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact mem_insert _ _)
      rw [hheights x hx0]
      exact tendsto_const_nhds
    intro z hz
    exact (huniq _ hspec hz).trans (huniq _ hcst hz).symm
  have hHev : ∀ t : ℂ, ∀ᶠ z in 𝓝[H] t, z ∈ H := fun t => self_mem_nhdsWithin
  have hmatch1 : C.matched q w m1 := by
    intro x _
    refine ⟨1, one_pos, fun t _ => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hHev t] with z hz
    show (0:ℝ) = c - chi q * 0 - w.mean q z
    rw [hmean z hz]; ring
  have hmatch2 : C.matched q w m2 := by
    intro x hx
    have hx' := hcontact x hx
    refine ⟨1/16, by norm_num, fun t ht => ?_⟩
    have htabs : |t| < 23/8 := by
      have h1 : |t - x| < 1/16 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := abs_sub_abs_le_abs_sub t x
      linarith
    obtain ⟨ht1, ht2⟩ := abs_lt.1 htabs
    set a : ℝ := u.re with ha
    have hua : u = (a:ℂ) + Complex.I := Complex.ext (by simp [ha]) (by simp [hu1])
    have hfar' : 3 < |a| := by rwa [hu1, mul_one] at hfar
    have hval : ∀ z : ℂ, m2 (C.f z) = R + (L - R) * ((z + a).arg / Real.pi) := by
      intro z
      show R + (L - R) * ((z - Complex.I + u).arg / Real.pi) = _
      rw [show z - Complex.I + u = z + (a:ℂ) by rw [hua]; ring]
    have htend : Tendsto (fun z : ℂ => R + (L - R) * ((z + a).arg / Real.pi)) (𝓝[H] (t:ℂ))
        (𝓝 c) := by
      have hshift : Tendsto (fun z : ℂ => z + (a:ℂ)) (𝓝[H] (t:ℂ)) (𝓝 (((t + a : ℝ)) : ℂ)) := by
        have h : Continuous fun z : ℂ => z + (a:ℂ) := continuous_id.add continuous_const
        have := (h.tendsto (t:ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
        rwa [← Complex.ofReal_add] at this
      rcases lt_abs.1 hfar' with hpos | hneg
      · have hta : 0 < t + a := by linarith
        have h1 : Tendsto (fun z : ℂ => (z + a).arg) (𝓝[H] (t:ℂ)) (𝓝 0) := by
          have h2 := (Complex.continuousAt_arg (x := ((t + a : ℝ) : ℂ))
            (Complex.ofReal_mem_slitPlane.2 hta)).tendsto.comp hshift
          rwa [Complex.arg_ofReal_of_nonneg hta.le] at h2
        have h3 := ((h1.div_const Real.pi).const_mul (L - R)).const_add R
        rw [zero_div, mul_zero, add_zero, hR (by linarith)] at h3
        rw [hR (by linarith)]
        exact h3
      · have hta : t + a < 0 := by linarith
        have h1 : Tendsto (fun z : ℂ => (z + a).arg) (𝓝[H] (t:ℂ)) (𝓝 Real.pi) := by
          have h2 : Tendsto (fun z : ℂ => z + (a:ℂ)) (𝓝[H] (t:ℂ))
              (𝓝[{z : ℂ | 0 ≤ z.im}] (((t + a : ℝ)) : ℂ)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨hshift, ?_⟩
            filter_upwards [hHev t] with z hz
            have h : 0 < z.im := hz
            show 0 ≤ (z + (a:ℂ)).im
            rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h.le
          exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
            (z := ((t + a : ℝ) : ℂ)) (by simpa using hta) (by simp)).comp h2
        have h3 := ((h1.div_const Real.pi).const_mul (L - R)).const_add R
        rw [div_self Real.pi_ne_zero, mul_one, add_sub_cancel] at h3
        rw [← hL (by linarith)]
        exact h3
    have h4 := htend.sub_const c
    rw [sub_self] at h4
    refine h4.congr' ?_
    filter_upwards [hHev t] with z hz
    show R + (L - R) * ((z + a).arg / Real.pi) - c = m2 (C.f z) - chi q * 0 - w.mean q z
    rw [hval, hmean z hz]; ring
  have hcomp := (IGBlueprint.n4_1 q hq.1).2
  have he1 := hcomp C Vw w m1 hfits hword hU1.2.2.2.2 hmatch1
  have he2 := hcomp C Vw w m2 hfits hword hU2.2.2.2.2 hmatch2
  set Tm : Fld Vw → Fld C.obs := coordField C.obs C.f C.a (chi q) with hTm
  have hac : (gffLaw Vw m1).map Tm ≪ (gffLaw Vw m2).map Tm := he1.1.trans he2.2
  have hBV : ∀ n z, z ∈ points (A n) → z + Complex.I ∈ points C.obs := by
    intro n z hz
    have h1 : z ∈ Wset (n+1) := by
      rw [← points_Wn]; exact hA n hz
    rw [hpb]
    refine ⟨?_, ?_⟩
    · have := Wset_im h1
      show 0 < (z + Complex.I).im
      rw [Complex.add_im, Complex.I_im]; linarith
    · have h2 := h1.2
      rw [Metric.mem_ball, Complex.dist_eq, sub_neg_eq_add] at h2
      rw [Metric.mem_ball, dist_zero_right]
      linarith [(third (n+1)).1]
  have hfo : DifferentiableOn ℂ C.f (points C.obs) := (differentiable_id.sub_const _).differentiableOn
  have hfm : MapsTo C.f (points C.obs) (points Vw) := by
    intro z hz
    rw [hpb] at hz
    exact hfV z hz.1
  have hgd : ∀ n, DifferentiableOn ℂ (fun z : ℂ => z + Complex.I) (points (A n)) := fun n =>
    (differentiable_id.add_const _).differentiableOn
  have hcoord : ∀ n (h : Fld Vw),
      pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0) (Tm h) = restrictDist (A n) h := by
    intro n h
    have h1 := N4_6FieldCompose.pullAdd_comp (U := Vw) (V := C.obs) (W := A n) (f := C.f)
      (g := fun z => z + Complex.I) (a := fun z => -chi q * C.a z) (b := fun _ => 0)
      hfo sub_left_injective.injOn hfm
      (show ContinuousOn (fun z => -chi q * C.a z) (points C.obs) from
        (continuousOn_const : ContinuousOn (fun _ : ℂ => -chi q * (0:ℝ)) (points C.obs)))
      (hgd n) (add_left_injective _).injOn (hBV n) continuousOn_const h
    have h2 : (C.f ∘ fun z => z + Complex.I) = id := by
      funext z
      show z + Complex.I - Complex.I = z
      ring
    have h3 : (fun z => (fun z => -chi q * C.a z) ((fun z => z + Complex.I) z) + (0:ℝ)) =
        fun _ => 0 := by
      funext z
      show -chi q * 0 + 0 = 0
      ring
    change pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0)
      (pullAdd C.obs C.f (fun z => -chi q * C.a z) h) = _
    rw [h1, h2, h3, N21_2.pullAdd_id_restrict (hAV n), N25_2.restrictField_eq (hAV n)]
  set D' : Fld C.obs → ℕ → Curve := fun g n =>
    (k n (reduceField p.r (pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0) g))).map
      (translate Complex.I) with hD'
  have hD'm : Measurable D' := by
    refine measurable_pi_iff.2 fun n => measurable_toSeed.comp ((hkm n).comp
      ((show Measurable (reduceField (U := A n) p.r) from fun _ h => h).comp ?_))
    have hm := N27_1.CorridorPlace.measurable_coordField (U := C.obs) (V := A n)
      (f := fun z => z + Complex.I) (a := fun _ => (0:ℝ)) 0 (hgd n) (add_left_injective _).injOn
      (hBV n) continuousOn_const
    have e : coordField (U := C.obs) (A n) (fun z => z + Complex.I) (fun _ => (0:ℝ)) 0 =
        pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0) := by
      funext g
      show pullAdd (A n) (fun z => z + Complex.I) (fun _ => -(0:ℝ) * 0) g = _
      rw [mul_zero]
    rwa [e] at hm
  have hTmm : Measurable Tm := by
    exact N27_1.CorridorPlace.measurable_coordField (chi q) hfo sub_left_injective.injOn hfm continuousOn_const
  have hDD : ∀ h : Fld Vw, (fun n => D n h) = D' (Tm h) := by
    intro h
    funext n
    rw [hD, hD']
    beta_reduce
    rw [hcoord n h]
  set G : Set (Fld C.obs) := D' ⁻¹' event with hG
  have hGm : MeasurableSet G := hD'm measurableSet_event
  have hsame : ∀ (M : Measure (Ray × Fld Vw)) (m : ℂ → ℝ), M.map Prod.snd = gffLaw Vw m →
      (∀ᵐ x ∂M, (dseq x.1 ∈ event ↔ (fun n => D n x.2) ∈ event)) →
      M {x | dseq x.1 ∈ event} = (gffLaw Vw m).map Tm G := by
    intro M m hs hr
    rw [Measure.map_apply hTmm hGm, ← hs, Measure.map_apply measurable_snd (hTmm hGm)]
    refine measure_congr ?_
    filter_upwards [hr] with x hx
    have e : (dseq x.1 ∈ event) = (Tm x.2 ∈ G) := by
      rw [hG, mem_preimage, ← hDD]
      exact propext hx
    exact e
  have hm1' := hsame M1 m1 hs1 (hread M1 hgood1 h1)
  have hm2' := hsame M2 m2 hs2 (hread M2 hgood2 h2)
  have hpos1 : 0 < M1 {x | dseq x.1 ∈ event} := by
    refine lt_of_lt_of_le h (measure_mono_ae ?_)
    filter_upwards [hgood1] with x hg hx
    exact near_mem hex hg hx
  have hpos2 : 0 < M2 {x | dseq x.1 ∈ event} := by
    rw [hm2']
    rw [hm1'] at hpos1
    exact pos_iff_ne_zero.2 fun h0 => hpos1.ne' (hac h0)
  refine lt_of_lt_of_le hpos2 ((measure_mono_ae ?_).trans
    (Measure.le_map_apply measurable_fst.aemeasurable _))
  filter_upwards [hgood2] with x hg hx
  exact near_shift hex hg Complex.I_im hu1 (mem_near hex hg hx)

end IGBlueprint.Lib.N78_1
