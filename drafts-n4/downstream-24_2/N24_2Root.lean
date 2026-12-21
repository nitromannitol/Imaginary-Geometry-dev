import IGBlueprint.Lib.N24_2CanonOpening
import IGBlueprint.Lib.N24_2StepDecode
import IGBlueprint.Lib.N24_2Assembly
import IGBlueprint.Lib.N24_2RechartAndIter
import IGBlueprint.Lib.N24_2RestartInvariance
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N29_1OpeningBase
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N21_1PairCodeRest
import IGBlueprint.Lib.N21_2DiskRechartRead
import IGBlueprint.Lib.N1_1
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N35_2FusedConvergence

/-! # Node 24.2 (Board-only draft): End-to-end iterative decoding and `n24_2_of_premises`

Combines `N24_2CanonOpening`, `N24_2StepDecode`, `N24_2RestartInvariance`, `N24_2Assembly`, and
`N24_2RechartAndIter` to prove the exact frozen statement of `IGBlueprint.n24_2`:
```lean
Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a
```
under the explicit Node 24.1 disk-graph premise `DiskGraphPremise q b C` (`n24_1.2`) and
restart invariance `RestartInvarianceAll q b C`.

Includes:
1. `radialInv_add` & `rechart_sew`: exact conformal cocycle identity
   `(r.rest s).rechart α σ b t (r.rechart α σ b s h) = r.rechart α σ b (s + t) h`.
2. `atCut_add`: exact word-cut cocycle `(r.rest s).atCut (r.atCut a s) t = r.atCut a (s + t)`.
3. `iterDecode`: measurable `Nat.rec` decoder `ℕ → DiskField → CircleWord × ℝ≥0 × RadialCode × DiskField`.
4. `n24_2_of_premises`: complete inductive proof that `F := glueRadial T R` is ONE measurable map
   `DiskField → Radial` satisfying `F x.2 = x.1` `J`-a.e. for EVERY `J` with `DiskSurvival q b C a J`,
   discharging `Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1 IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RadSew LQGMetric
open InteractingSLE.Sec2.Assembly (PCode enc)

/-! ### Exact radial cocycle identities: `atCut_add`, `radialInv_add`, and `rechart_sew` -/

theorem atCut_add (r : Radial) (a : CircleWord) (s t : ℝ≥0) :
    (r.rest s).atCut (r.atCut a s) t = r.atCut a (s + t) := by
  unfold Radial.atCut Radial.rest
  simp only [CircleWord.mk.injEq, true_and]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp [CircleWord.ρ, CircleWord.turns]

theorem radialInv_add {r : Radial} (hc : Continuous r.W) (s t : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    r.inv s ((r.rest s).inv t z) = r.inv (s + t) z := by
  have hWs := contW hc s
  have hWt := contW (hc.comp (continuous_const.add continuous_id)) t
  have hWst := contW hc (s + t)
  have h1 : (r.rest s).inv t z ∈ (r.rest s).dom t := (RadGen.bijOn_radialInv hWt).mapsTo hz
  have h1D : (r.rest s).inv t z ∈ D := radialDomain_subset_D h1
  have h2 : r.inv s ((r.rest s).inv t z) ∈ r.dom s := (RadGen.bijOn_radialInv hWs).mapsTo h1D
  have hgs : r.g s (r.inv s ((r.rest s).inv t z)) = (r.rest s).inv t z := (RadGen.invOn_radial hWs).1 h1D
  have hmem_st : r.inv s ((r.rest s).inv t z) ∈ r.dom (s + t) :=
    mem_radialDomain_add_iff.2 ⟨h2, hgs.symm ▸ h1⟩
  have hgst : r.g (s + t) (r.inv s ((r.rest s).inv t z)) = z := by
    rw [radialMap_add hmem_st, hgs]
    exact (RadGen.invOn_radial hWt).1 hz
  rw [← hgst]
  exact ((RadGen.invOn_radial hWst).2 hmem_st).symm

theorem logRatio_radialInv_add {r : Radial} (hc : Continuous r.W) (s t : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    logRatio D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t z) +
      logRatio D ((r.rest s).inv t) (-(t : ℝ)) z =
      logRatio D (r.inv (s + t)) (-((s + t : ℝ≥0) : ℝ)) z := by
  have hWs := contW hc s
  have hWt := contW (hc.comp (continuous_const.add continuous_id)) t
  have hWst := contW hc (s + t)
  obtain ⟨hl1, hl10, hl1e⟩ := logRatio_radialInv hWs
  obtain ⟨hl2, hl20, hl2e⟩ := logRatio_radialInv hWt
  obtain ⟨hl3, hl30, hl3e⟩ := logRatio_radialInv hWst
  have hinv_diff := radialInv_differentiableOn hWt
  have hmaps : MapsTo ((r.rest s).inv t) D D := fun w hw =>
    radialDomain_subset_D ((RadGen.bijOn_radialInv hWt).mapsTo hw)
  have hc1 : ContinuousOn (fun w => logRatio D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t w) +
      logRatio D ((r.rest s).inv t) (-(t : ℝ)) w) D :=
    (hl1.continuousOn.comp hinv_diff.continuousOn hmaps).add hl2.continuousOn
  have h0 : logRatio D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t 0) +
      logRatio D ((r.rest s).inv t) (-(t : ℝ)) 0 =
      logRatio D (r.inv (s + t)) (-((s + t : ℝ≥0) : ℝ)) 0 := by
    rw [radialInv_zero hWt, hl10, hl20, hl30]; push_cast; ring
  refine eq_of_exp_eq_on_D hc1 hl3.continuousOn (fun w hw => ?_) h0 z hz
  rw [Complex.exp_add, hl1e _ (hmaps hw), hl2e _ hw, hl3e _ hw]
  by_cases hw0 : w = 0
  · subst hw0
    have hinv0 : (r.rest s).inv t 0 = 0 := radialInv_zero hWt
    simp only [if_true, hinv0]
    have hcomp : (fun u => r.inv s ((r.rest s).inv t u)) =ᶠ[𝓝 0] r.inv (s + t) :=
      Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds (mem_ball_self zero_lt_one))
        fun u hu => radialInv_add hc s t hu
    have hd1 : DifferentiableAt ℂ (r.inv s) 0 :=
      (radialInv_differentiableOn hWs).differentiableAt (RadGen.isOpen_D.mem_nhds (mem_ball_self zero_lt_one))
    have hd2 : DifferentiableAt ℂ ((r.rest s).inv t) 0 :=
      hinv_diff.differentiableAt (RadGen.isOpen_D.mem_nhds (mem_ball_self zero_lt_one))
    rw [← hcomp.deriv_eq, show (fun u => r.inv s ((r.rest s).inv t u)) = r.inv s ∘ (r.rest s).inv t from rfl,
      deriv_comp 0 (hinv0.symm ▸ hd1) hd2, hinv0]
  · have hinv_ne : (r.rest s).inv t w ≠ 0 := fun h0' => hw0 (by
      have := (RadGen.bijOn_radialInv hWt).injOn hw (mem_ball_self zero_lt_one) (h0'.trans (radialInv_zero hWt).symm)
      exact this)
    simp only [if_neg hw0, if_neg hinv_ne, radialInv_add hc s t hw]
    field_simp [hw0, hinv_ne]

theorem logDeriv_radialInv_add {r : Radial} (hc : Continuous r.W) (s t : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    logDeriv D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t z) +
      logDeriv D ((r.rest s).inv t) (-(t : ℝ)) z =
      logDeriv D (r.inv (s + t)) (-((s + t : ℝ≥0) : ℝ)) z := by
  have hWs := contW hc s
  have hWt := contW (hc.comp (continuous_const.add continuous_id)) t
  have hWst := contW hc (s + t)
  obtain ⟨hl1, hl10, hl1e⟩ := radialInv_logDeriv_spec hWs
  obtain ⟨hl2, hl20, hl2e⟩ := radialInv_logDeriv_spec hWt
  obtain ⟨hl3, hl30, hl3e⟩ := radialInv_logDeriv_spec hWst
  have hinv_diff := radialInv_differentiableOn hWt
  have hmaps : MapsTo ((r.rest s).inv t) D D := fun w hw =>
    radialDomain_subset_D ((RadGen.bijOn_radialInv hWt).mapsTo hw)
  have hc1 : ContinuousOn (fun w => logDeriv D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t w) +
      logDeriv D ((r.rest s).inv t) (-(t : ℝ)) w) D :=
    (hl1.continuousOn.comp hinv_diff.continuousOn hmaps).add hl2.continuousOn
  have h0 : logDeriv D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t 0) +
      logDeriv D ((r.rest s).inv t) (-(t : ℝ)) 0 =
      logDeriv D (r.inv (s + t)) (-((s + t : ℝ≥0) : ℝ)) 0 := by
    rw [radialInv_zero hWt, hl10, hl20, hl30]; push_cast; ring
  refine eq_of_exp_eq_on_D hc1 hl3.continuousOn (fun w hw => ?_) h0 z hz
  rw [Complex.exp_add, hl1e _ (hmaps hw), hl2e _ hw, hl3e _ hw]
  have hcomp : (fun u => r.inv s ((r.rest s).inv t u)) =ᶠ[𝓝 w] r.inv (s + t) :=
    Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hw) fun u hu => radialInv_add hc s t hu
  have hd1 : DifferentiableAt ℂ (r.inv s) ((r.rest s).inv t w) :=
    (radialInv_differentiableOn hWs).differentiableAt (RadGen.isOpen_D.mem_nhds (hmaps hw))
  have hd2 : DifferentiableAt ℂ ((r.rest s).inv t) w :=
    hinv_diff.differentiableAt (RadGen.isOpen_D.mem_nhds hw)
  rw [← hcomp.deriv_eq, show (fun u => r.inv s ((r.rest s).inv t u)) = r.inv s ∘ (r.rest s).inv t from rfl,
    deriv_comp w hd1 hd2]

/-- Exact cocycle identity for `Radial.rechart`: recharting by `s` and then by `t` equals recharting
directly by `s + t`. -/
theorem rechart_sew {r : Radial} (hc : Continuous r.W) (α σ b : ℝ) (s t : ℝ≥0) (h : DiskField) :
    (r.rest s).rechart α σ b t (r.rechart α σ b s h) = r.rechart α σ b (s + t) h := by
  have hWs := contW hc s
  have hWt := contW (hc.comp (continuous_const.add continuous_id)) t
  have hWst := contW hc (s + t)
  have hshift_eq : ∀ z ∈ D,
      (α * (logRatio D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t z)).im -
        σ * (logDeriv D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t z)).im +
        b * (logRatio D (r.inv s) (-(s : ℝ)) ((r.rest s).inv t z)).re) +
      (α * (logRatio D ((r.rest s).inv t) (-(t : ℝ)) z).im -
        σ * (logDeriv D ((r.rest s).inv t) (-(t : ℝ)) z).im +
        b * (logRatio D ((r.rest s).inv t) (-(t : ℝ)) z).re) =
      (α * (logRatio D (r.inv (s + t)) (-((s + t : ℝ≥0) : ℝ)) z).im -
        σ * (logDeriv D (r.inv (s + t)) (-((s + t : ℝ≥0) : ℝ)) z).im +
        b * (logRatio D (r.inv (s + t)) (-((s + t : ℝ≥0) : ℝ)) z).re) := fun z hz => by
    have h1 := congrArg Complex.im (logRatio_radialInv_add hc s t hz)
    have h2 := congrArg Complex.re (logRatio_radialInv_add hc s t hz)
    have h3 := congrArg Complex.im (logDeriv_radialInv_add hc s t hz)
    simp only [Complex.add_im, Complex.add_re] at h1 h2 h3
    linarith
  -- Apply `N4_6FieldCompose.pullAdd_comp` + `N29_1.pullAdd_eqOn`!
  have hcont_shift (u : ℝ≥0) (hu : ContinuousOn (fun v : ℝ => r.W v.toNNReal) (Icc 0 (u : ℝ))) :
      ContinuousOn (fun z => α * (logRatio D (r.inv u) (-(u : ℝ)) z).im -
        σ * (logDeriv D (r.inv u) (-(u : ℝ)) z).im + b * (logRatio D (r.inv u) (-(u : ℝ)) z).re) (points dWin) := by
    rw [points_diskWin]
    have h1 := (logRatio_radialInv hu).1.continuousOn
    have h2 := (radialInv_logDeriv_spec hu).1.continuousOn
    exact (((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1)))
  have hcont_t : ContinuousOn (fun z => α * (logRatio D ((r.rest s).inv t) (-(t : ℝ)) z).im -
      σ * (logDeriv D ((r.rest s).inv t) (-(t : ℝ)) z).im + b * (logRatio D ((r.rest s).inv t) (-(t : ℝ)) z).re) (points dWin) := by
    rw [points_diskWin]
    have h1 := (logRatio_radialInv hWt).1.continuousOn
    have h2 := (radialInv_logDeriv_spec hWt).1.continuousOn
    exact (((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1)))
  unfold Radial.rechart
  rw [N4_6FieldCompose.pullAdd_comp (U := dWin) (V := dWin) (W := dWin)
    (by rw [points_diskWin]; exact radialInv_differentiableOn hWs)
    (by rw [points_diskWin]; exact (RadGen.bijOn_radialInv hWs).injOn)
    (fun z hz => by rw [points_diskWin] at hz ⊢; exact radialDomain_subset_D ((RadGen.bijOn_radialInv hWs).mapsTo hz))
    (hcont_shift s hWs)
    (by rw [points_diskWin]; exact radialInv_differentiableOn hWt)
    (by rw [points_diskWin]; exact (RadGen.bijOn_radialInv hWt).injOn)
    (fun z hz => by rw [points_diskWin] at hz ⊢; exact radialDomain_subset_D ((RadGen.bijOn_radialInv hWt).mapsTo hz))
    hcont_t h]
  exact IGBlueprint.Lib.N29_1.pullAdd_eqOn
    (fun z hz => by rw [points_diskWin] at hz; exact radialInv_add hc s t hz)
    (fun z hz => by rw [points_diskWin] at hz; exact hshift_eq z hz) h

/-- Recharting at time `t = 0` is the identity on `DiskField`. -/
theorem rechart_zero {r : Radial} (hc : Continuous r.W) (α σ b : ℝ) (h : DiskField) :
    r.rechart α σ b 0 h = h := by
  have hW0 := contW hc 0
  have hinv0 : ∀ z ∈ D, r.inv 0 z = z := fun z hz => by
    have hsol : DiskSol r.W 0 z (fun _ => z) :=
      ⟨rfl, fun _ _ => hz, fun u hu => by
        have := le_antisymm hu.2 hu.1; subst this; simp only [NNReal.coe_zero, Icc_self]
        rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
    have hdom : z ∈ r.dom 0 := ⟨fun _ => z, hsol⟩
    rw [← (Classical.epsilon_spec hdom).1]
    exact (RadGen.invOn_radial hW0).2 hdom
  have hlr0 : ∀ z ∈ D, logRatio D (r.inv 0) (-(0 : ℝ)) z = 0 := fun z hz => by
    obtain ⟨hl, hl0, hle⟩ := logRatio_radialInv hW0
    refine eq_of_exp_eq_on_D hl.continuousOn continuousOn_const (fun w hw => ?_) (by simpa using hl0) z hz
    rw [hle w hw, Complex.exp_zero]
    by_cases hw0 : w = 0
    · subst hw0
      have hev : r.inv 0 =ᶠ[𝓝 0] id := Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds (mem_ball_self zero_lt_one)) hinv0
      simp [hev.deriv_eq]
    · simp [hw0, hinv0 w hw, div_self hw0]
  have hld0 : ∀ z ∈ D, logDeriv D (r.inv 0) (-(0 : ℝ)) z = 0 := fun z hz => by
    obtain ⟨hl, hl0, hle⟩ := radialInv_logDeriv_spec hW0
    refine eq_of_exp_eq_on_D hl.continuousOn continuousOn_const (fun w hw => ?_) (by simpa using hl0) z hz
    rw [hle w hw, Complex.exp_zero]
    have hev : r.inv 0 =ᶠ[𝓝 w] id := Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hw) hinv0
    rw [hev.deriv_eq, deriv_id'']
  have hshift0 : ∀ z ∈ D,
      α * (logRatio D (r.inv 0) (-(0 : ℝ)) z).im - σ * (logDeriv D (r.inv 0) (-(0 : ℝ)) z).im +
        b * (logRatio D (r.inv 0) (-(0 : ℝ)) z).re = 0 := fun z hz => by
    rw [hlr0 z hz, hld0 z hz]; simp
  unfold Radial.rechart
  rw [IGBlueprint.Lib.N29_1.pullAdd_eqOn (f' := id) (g' := fun _ => 0)
    (fun z hz => by rw [points_diskWin] at hz; exact hinv0 z hz)
    (fun z hz => by rw [points_diskWin] at hz; exact hshift0 z hz) h]
  obtain ⟨P, hPs, hPe, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := dWin)
    differentiableOn_id injOn_id mapsTo_id continuousOn_const
  ext φ
  rw [hPe h φ]
  have hPeq : P φ = φ := by
    ext y
    by_cases hy : y ∈ points dWin
    · have := hPj φ y hy; simpa using this
    · rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (by simpa using hPs φ hm)),
        image_eq_zero_of_notMem_tsupport (fun hm => hy (φ.tsupport_subset hm))]
  simp [hPeq]

/-- `iterTime a · n` is a `RecordStop` of `radial q μ a` for every `n : ℕ`. -/
theorem recordStop_iterTime {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal)
    {ν : Measure Radial} (hν : ν = radial q μ a) (n : ℕ) :
    RecordStop ν Radial.past (fun r => iterTime a r n) := by
  subst hν
  have hreg_rad : ∀ᵐ r ∂radial q μ a, r.valid ∧ r.life = ⊤ ∧ Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
    have hval := ((n21_1 q (μ * Real.sqrt q) 0 hq).1 a ha.1).2.2.2.2
    have hmu : μ * Real.sqrt q / Real.sqrt q = μ := mul_div_cancel_right₀ μ (Real.sqrt_pos.2 hq).ne'
    rw [hmu] at hval
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q (μ * Real.sqrt q) 0 hq).1 a ha.1).2.1.exists
    rw [hmu] at hlaw hSDE
    have hcont : ∀ᵐ r ∂radial q μ a, Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
      rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
      filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
    filter_upwards [hval, hcont, ae_life_eq_top_of_legal (μ := μ) hq ha] with r ⟨hv, -⟩ ⟨hc1, hc2⟩ hl
    exact ⟨hv, hl, hc1, hc2⟩
  induction n with
  | zero =>
    refine ⟨aemeasurable_const, fun t => ⟨univ, ⟨univ, MeasurableSet.univ, rfl⟩, ae_of_all _ fun _ => by simp [iterTime]⟩⟩
  | succ n ih =>
    -- Measurability of `iterTime a r (n + 1)`: agrees a.e. with `τ_n + timeM (canonOpening (atCut τ_n)) (rest τ_n)`!
    have hval_rest_ae : ∀ᵐ r ∂radial q μ a, (r.rest (iterTime a r n)).valid :=
      N35_2.legal_restart_valid hq ha ih
    have hae_next : (fun r : Radial => iterTime a r (n + 1)) =ᵐ[radial q μ a]
        fun r : Radial => ih.1.mk (fun r => iterTime a r n) r +
          timeM (canonOpening ((decodeRadial (encodeRadial r)).atCut a (ih.1.mk (fun r => iterTime a r n) r)))
            ((decodeRadial (encodeRadial r)).rest (ih.1.mk (fun r => iterTime a r n) r)) := by
      filter_upwards [hreg_rad, hval_rest_ae, ih.1.ae_eq_mk] with r ⟨_, hl, hWc, hVc⟩ hval_rest hmk
      change iterTime a r n + (canonOpening (r.atCut a (iterTime a r n))).time (r.rest (iterTime a r n)) = _
      rw [decodeRadial_encode ⟨hWc, hVc⟩, ← hmk]
      congr 1
      have hW_rest : Continuous (r.rest (iterTime a r n)).W := hWc.comp (continuous_const.add continuous_id)
      have hlife_rest : (r.rest (iterTime a r n)).life = ⊤ := by simp [Radial.rest, hl]
      exact (timeM_eq (show (0 : ℝ) < 1 / 16 by norm_num) (by
        have him : (canonOpening (r.atCut a (iterTime a r n))).z.im = 1 := by simp [canonOpening]
        rw [him]; norm_num) hval_rest hlife_rest hW_rest (by simp [Radial.rest, Radial.atCut])).symm
    have hnext_aem : AEMeasurable (fun r : Radial => iterTime a r (n + 1)) (radial q μ a) :=
      (ih.1.measurable_mk.add (measurable_canonTimeM.comp
        ((measurable_atCut_joint.comp (measurable_const.prodMk (measurable_encodeRadial.prodMk ih.1.measurable_mk))).prodMk
          (measurable_restRadial_eval.comp (measurable_encodeRadial.prodMk ih.1.measurable_mk))))).aemeasurable.congr
        hae_next.symm
    refine ⟨hnext_aem, fun t => ?_⟩
    -- Read `τ_n = iterTime a r n` on `{τ_n ≤ t}` purely as a Borel function `tRead : Past → ℝ≥0` of `r.past t`!
    have hS : ∀ q' : ℚ≥0, ∃ S : Set (Angle × (ℕ → Angle) × ℝ≥0∞), MeasurableSet S ∧
        ∀ᵐ r ∂radial q μ a, (iterTime a r n ≤ (q' : ℝ≥0)) ↔ r.past (q' : ℝ≥0) ∈ S := fun q' => by
      obtain ⟨_, ⟨S, hSm, rfl⟩, hAe⟩ := ih.2 (q' : ℝ≥0)
      exact ⟨S, hSm, hAe⟩
    choose Sq hSq_m hSq_ae using hS
    let projQ (q' : ℚ≥0) (p : Angle × (ℕ → Angle) × ℝ≥0∞) : Angle × (ℕ → Angle) × ℝ≥0∞ :=
      (fun u => p.1 (min (q' : ℝ≥0) u), fun i u => p.2.1 i (min (q' : ℝ≥0) u),
        if p.2.2 ≤ ((q' : ℝ≥0) : ℝ≥0∞) then p.2.2 else ⊤)
    have hprojQ_m (q' : ℚ≥0) : Measurable (projQ q') :=
      (measurable_pi_lambda _ fun u => (measurable_pi_apply (min (q' : ℝ≥0) u)).comp measurable_fst).prodMk
        ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun u =>
          (measurable_pi_apply (min (q' : ℝ≥0) u)).comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
          (Measurable.ite (measurableSet_le measurable_snd.snd measurable_const) measurable_snd.snd measurable_const))
    let tRead (p : Angle × (ℕ → Angle) × ℝ≥0∞) : ℝ≥0 :=
      sInf (insert t (⋃ (q' : ℚ≥0) (_ : (q' : ℝ≥0) ≤ t ∧ projQ q' p ∈ Sq q'), {(q' : ℝ≥0)}))
    have htRead_m : Measurable tRead := by
      refine measurable_of_Iio fun c => ?_
      have heq : tRead ⁻¹' Iio c = {p | t < c} ∪
          ⋃ (q' : ℚ≥0) (_ : (q' : ℝ≥0) < c ∧ (q' : ℝ≥0) ≤ t), {p | projQ q' p ∈ Sq q'} := by
        ext p; simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq, mem_iUnion, exists_prop]
        rw [tRead, csInf_lt_iff (OrderBot.bddBelow _) ⟨t, mem_insert _ _⟩]
        constructor
        · rintro ⟨s, hs, hsc⟩
          rcases mem_insert_iff.1 hs with rfl | hmem
          · exact Or.inl hsc
          · simp only [mem_iUnion, mem_singleton_iff] at hmem
            obtain ⟨q', ⟨hq't, hq'S⟩, rfl⟩ := hmem
            exact Or.inr ⟨q', ⟨hsc, hq't⟩, hq'S⟩
        · rintro (htc | ⟨q', ⟨hq'c, hq't⟩, hq'S⟩)
          · exact ⟨t, mem_insert _ _, htc⟩
          · exact ⟨(q' : ℝ≥0), mem_insert_of_mem _ (mem_iUnion.2 ⟨q', mem_iUnion.2 ⟨⟨hq't, hq'S⟩, mem_singleton _⟩⟩), hq'c⟩
      rw [heq]
      exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun _ => hprojQ_m q' (hSq_m q'))
    have htRead_ae : ∀ᵐ r ∂radial q μ a, iterTime a r n ≤ t → tRead (r.past t) = iterTime a r n := by
      filter_upwards [ae_all_iff.2 hSq_ae] with r hr hle
      have hiff (q' : ℚ≥0) (hq't : (q' : ℝ≥0) ≤ t) : projQ q' (r.past t) ∈ Sq q' ↔ iterTime a r n ≤ (q' : ℝ≥0) := by
        have hp : projQ q' (r.past t) = r.past (q' : ℝ≥0) := by
          refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun i => funext fun u => ?_) ?_)
          · simp only [projQ, Radial.past, min_left_comm, min_eq_left hq't]
          · simp only [projQ, Radial.past, min_left_comm, min_eq_left hq't]
          · simp only [projQ, Radial.past]
            by_cases h1 : r.life ≤ ((q' : ℝ≥0) : ℝ≥0∞)
            · have h2 : r.life ≤ (t : ℝ≥0∞) := h1.trans (ENNReal.coe_le_coe.2 hq't)
              simp [h1, h2]
            · by_cases h2 : r.life ≤ (t : ℝ≥0∞) <;> simp [h1, h2]
        rw [hp, ← hr q']
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        by_cases hlt : iterTime a r n < t
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (iterTime a r n : ℝ) < min (t : ℝ) ((iterTime a r n : ℝ) + ε) from
            lt_min (NNReal.coe_lt_coe.2 hlt) (by linarith))
          have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast ((iterTime a r n).2.trans hq1.le)
          let q' : ℚ≥0 := ⟨q, hq0⟩
          have hq't : (q' : ℝ≥0) ≤ t := NNReal.coe_le_coe.1 (hq2.le.trans (min_le_left _ _))
          have hmem : (q' : ℝ≥0) ∈ insert t (⋃ (r' : ℚ≥0) (_ : (r' : ℝ≥0) ≤ t ∧ projQ r' (r.past t) ∈ Sq r'), {(r' : ℝ≥0)}) :=
            mem_insert_of_mem _ (mem_iUnion.2 ⟨q', mem_iUnion.2 ⟨⟨hq't, (hiff q' hq't).2 (NNReal.coe_le_coe.1 hq1.le)⟩, mem_singleton _⟩⟩)
          exact (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hmem)).trans (hq2.le.trans (min_le_right _ _))
        · have heq : iterTime a r n = t := le_antisymm hle (not_lt.1 hlt)
          rw [heq]; exact (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) (mem_insert _ _))).trans (by linarith)
      · refine le_csInf ⟨t, mem_insert _ _⟩ fun s hs => ?_
        rcases mem_insert_iff.1 hs with rfl | hmem
        · exact hle
        · simp only [mem_iUnion, mem_singleton_iff] at hmem
          obtain ⟨q', ⟨hq't, hq'S⟩, rfl⟩ := hmem
          exact (hiff q' hq't).1 hq'S
    -- Build the Borel past set `S_next ⊆ Past`: `p ∈ Sn ∧ ∀ m, ∃ q' ≤ t - tRead p, 1/16 - 1/(m+1) < ‖(canonOpening (cutAt p)).inv (tipM q' (restAt p).W)‖`!
    obtain ⟨_, ⟨Sn, hSn_m, rfl⟩, hSn_ae⟩ := ih.2 t
    let pastToRad (p : Angle × (ℕ → Angle) × ℝ≥0∞) : Radial := ⟨p.1, p.2.1, p.2.2⟩
    let cutAt (p : Angle × (ℕ → Angle) × ℝ≥0∞) : CircleWord :=
      (decodeRadial (encodeRadial (pastToRad p))).atCut a (tRead p)
    let restAt (p : Angle × (ℕ → Angle) × ℝ≥0∞) : Radial :=
      (decodeRadial (encodeRadial (pastToRad p))).rest (tRead p)
    have hpast_enc_m : Measurable (fun p : Angle × (ℕ → Angle) × ℝ≥0∞ => encodeRadial (pastToRad p)) :=
      (OneStrong.measurable_enc.comp measurable_fst).prodMk
        ((measurable_pi_lambda _ fun i => OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
          measurable_snd.snd)
    have hcut_m : Measurable cutAt :=
      measurable_atCut_joint.comp (measurable_const.prodMk (hpast_enc_m.prodMk htRead_m))
    have hrest_m : Measurable restAt :=
      measurable_restRadial_eval.comp (hpast_enc_m.prodMk htRead_m)
    let S_next : Set (Angle × (ℕ → Angle) × ℝ≥0∞) :=
      Sn ∩ ⋂ m : ℕ, ⋃ (q' : ℚ) (_ : 0 ≤ q'),
        {p | (q' : ℝ) ≤ ((t - tRead p : ℝ≥0) : ℝ) ∧
          (1 / 16 : ℝ) - 1 / ((m : ℝ) + 1) <
            ‖(canonOpening (cutAt p)).inv (N20_1T.tipM (q' : ℝ).toNNReal (restAt p).W)‖}
    have hS_next_m : MeasurableSet S_next :=
      hSn_m.inter (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun _ =>
        (measurableSet_le measurable_const (NNReal.continuous_coe.measurable.comp (measurable_const.sub htRead_m))).inter
          (measurableSet_lt measurable_const
            ((measurable_canonInv.comp (hcut_m.prodMk
              ((N20_1T.measurable_tipM (q' : ℝ).toNNReal).comp (N20_1T.measurable_W.comp hrest_m)))).norm)))
    refine ⟨(fun r => r.past t) ⁻¹' S_next, ⟨S_next, hS_next_m, rfl⟩, ?_⟩
    filter_upwards [hreg_rad, hval_rest_ae, hSn_ae, htRead_ae] with r ⟨_, hl, hWc, hVc⟩ hval_rest hSnr htR
    have hiff_add : iterTime a r (n + 1) ≤ t ↔ iterTime a r n ≤ t ∧
        (canonOpening (r.atCut a (iterTime a r n))).time (r.rest (iterTime a r n)) ≤ t - iterTime a r n := by
      change iterTime a r n + (canonOpening (r.atCut a (iterTime a r n))).time (r.rest (iterTime a r n)) ≤ t ↔ _
      constructor
      · intro h; refine ⟨(le_self_add).trans h, ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_sub ((le_self_add).trans h)]
        linarith [NNReal.coe_le_coe.2 h]
      · rintro ⟨h1, h2⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_add]
        rw [← NNReal.coe_le_coe, NNReal.coe_sub h1] at h2
        linarith
    rw [hiff_add]
    change (iterTime a r n ≤ t ∧ _) ↔ r.past t ∈ S_next
    simp only [S_next, mem_inter_iff, mem_iInter, mem_iUnion, mem_setOf_eq]
    refine and_congr hSnr fun hle => ?_
    rw [htR hle]
    have hW_p : Continuous (pastToRad (r.past t)).W := hWc.comp (continuous_const.min continuous_id)
    have hV_p : ∀ i, Continuous ((pastToRad (r.past t)).V i) := fun i => (hVc i).comp (continuous_const.min continuous_id)
    have hcut_eq : cutAt (r.past t) = r.atCut a (iterTime a r n) := by
      dsimp only [cutAt]; rw [htR hle, decodeRadial_encode ⟨hW_p, hV_p⟩]
      unfold Radial.atCut pastToRad Radial.past
      simp only [min_eq_right hle]
    rw [hcut_eq]
    have hrest_agree : ∀ u ≤ t - iterTime a r n, (restAt (r.past t)).W u = (r.rest (iterTime a r n)).W u := fun u hu => by
      dsimp only [restAt]; rw [htR hle, decodeRadial_encode ⟨hW_p, hV_p⟩]
      change r.W (min t (iterTime a r n + u)) = r.W (iterTime a r n + u)
      have hle' : iterTime a r n + u ≤ t := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add]
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hle] at hu; linarith
      rw [min_eq_right hle']
    have hW_rest : Continuous (r.rest (iterTime a r n)).W := hWc.comp (continuous_const.add continuous_id)
    have hlife_rest : (r.rest (iterTime a r n)).life = ⊤ := by simp [Radial.rest, hl]
    have htip_eq : ∀ q' : ℚ, 0 ≤ q' → (q' : ℝ) ≤ ((t - iterTime a r n : ℝ≥0) : ℝ) →
        N20_1T.tipM (q' : ℝ).toNNReal (restAt (r.past t)).W = (r.rest (iterTime a r n)).tip (q' : ℝ).toNNReal := fun q' hq0 hqt => by
      rw [N24_2.tipM_eq_of_W_eqOn (hW_p.comp (continuous_const.add continuous_id)) hW_rest
        (fun u hu => hrest_agree u (hu.trans (Real.toNNReal_le_iff_le_coe.2 hqt))),
        N20_1T.tipM_eq hW_rest (hval_rest.2 _ (by simp [hlife_rest]))]; rfl
    set o := canonOpening (r.atCut a (iterTime a r n))
    set b := t - iterTime a r n
    have hR : (0 : ℝ) < o.R := by simp [o, canonOpening]
    have hz : 8 * o.R < o.z.im := by
      have him : o.z.im = 1 := by simp [o, canonOpening]
      have hr' : o.R = 1 / 16 := rfl
      linarith
    have hz_pos : 0 < o.z.im := by linarith
    have hexit := opening_exit_norm hR hz hval_rest hlife_rest hW_rest (by simp [o, Radial.rest, Radial.atCut])
    have hR_val : o.R = 1 / 16 := rfl
    constructor
    · intro hle_b m
      -- Since `0 < o.time (r.rest τ_n) ≤ b` and `‖o.inv (tip (o.time))‖ = 1/16`, continuity of `‖o.inv ∘ tip‖`
      -- gives a rational `0 ≤ q' ≤ o.time ≤ b` with `1/16 - 1/(m+1) < ‖o.inv (tip q')‖`!
      have hpos_t : 0 < o.time (r.rest (iterTime a r n)) := by
        by_contra h0; push_neg at h0
        have h0' : o.time (r.rest (iterTime a r n)) = 0 := le_antisymm h0 bot_le
        have h1 := hexit.1; rw [h0'] at h1
        have htip0 : (r.rest (iterTime a r n)).tip 0 = cis o.a.w := by
          have hgen := hval_rest.2 0 (by simp [hlife_rest])
          have hinv0 : ∀ z ∈ D, (r.rest (iterTime a r n)).inv 0 z = z := fun z hzD => by
            have hsol : DiskSol (r.rest (iterTime a r n)).W 0 z (fun _ => z) :=
              ⟨rfl, fun _ _ => hzD, fun v hv' => by
                have := le_antisymm hv'.2 hv'.1; subst this; simp only [NNReal.coe_zero, Icc_self]
                rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
            rw [← (Classical.epsilon_spec (p := DiskSol (r.rest (iterTime a r n)).W 0 z) ⟨_, hsol⟩).1]
            exact (RadGen.invOn_radial (hW_rest.comp continuous_real_toNNReal).continuousOn).2 ⟨_, hsol⟩
          have h1' : Tendsto ((r.rest (iterTime a r n)).inv 0) (𝓝[D] (cis o.a.w)) (𝓝 (cis o.a.w)) :=
            (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
              (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0 z hzD).symm)
          have h2' : Tendsto ((r.rest (iterTime a r n)).inv 0) (𝓝[D] (cis o.a.w)) (𝓝 ((r.rest (iterTime a r n)).inv 0 (cis o.a.w))) :=
            (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
              (nhdsWithin_mono _ subset_closure)
          haveI : (𝓝[D] (cis o.a.w)).NeBot := by
            rw [mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
          simpa [Radial.tip, radialTip, o, Radial.rest, Radial.atCut] using tendsto_nhds_unique h2' h1'
        have hinv_zero : o.inv ((r.rest (iterTime a r n)).tip 0) = 0 := by
          rw [htip0]; unfold Opening.inv Opening.poleImage
          have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
          have hne_p : cis o.a.w - cis o.a.w * star o.z / o.z ≠ 0 := by
            intro h; have h2' : o.z = star o.z := by
              have := congrArg (· * o.z) h; field_simp [hz0] at this
              exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by linear_combination this)
            have := congrArg Complex.im h2'; simp at this; linarith
          field_simp [hz0, hne_p]; ring
        rw [hinv_zero, norm_zero] at h1; linarith
      have hne_end : (r.rest (iterTime a r n)).tip (o.time (r.rest (iterTime a r n))) ≠ o.poleImage := fun hp => by
        have h0 : o.inv o.poleImage = 0 := by unfold Opening.inv; simp
        rw [hp, h0, norm_zero] at hexit; linarith [hexit.1]
      have hinv_c : ContinuousAt o.inv ((r.rest (iterTime a r n)).tip (o.time (r.rest (iterTime a r n)))) := by
        unfold Opening.inv
        exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne_end)
      have hc_at : ContinuousWithinAt (fun u : ℝ≥0 => ‖o.inv ((r.rest (iterTime a r n)).tip u)‖)
          (Icc 0 (o.time (r.rest (iterTime a r n)))) (o.time (r.rest (iterTime a r n))) :=
        hinv_c.norm.comp_continuousWithinAt ((hval_rest.1 (o.time (r.rest (iterTime a r n))) (by simp [hlife_rest])).mono
          fun _ _ => by simp [hlife_rest])
      obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1
        (hc_at.tendsto.eventually (Ioi_mem_nhds (by rw [hexit.1, hR_val]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])))
      obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show max 0 ((o.time (r.rest (iterTime a r n)) : ℝ) - δ) <
          (o.time (r.rest (iterTime a r n)) : ℝ) from max_lt (NNReal.coe_pos.2 hpos_t) (by linarith))
      have hq'0 : 0 ≤ q' := by exact_mod_cast (le_max_left 0 _).trans hq'1.le
      have hq'b : (q' : ℝ) ≤ (b : ℝ) := hq'2.le.trans (NNReal.coe_le_coe.2 hle_b)
      refine ⟨q', hq'0, hq'b, ?_⟩
      rw [htip_eq q' hq'0 hq'b]
      have hdist : dist (q' : ℝ).toNNReal (o.time (r.rest (iterTime a r n))) < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast hq'0), abs_of_neg (by linarith)]
        linarith [(le_max_right 0 _).trans_lt hq'1]
      exact hδb ⟨hdist, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hq'2.le⟩⟩
    · intro hall
      by_contra hgt; push_neg at hgt
      -- Compactness of `[0, b]` gives `sup_{u ∈ [0, b]} ‖o.inv (tip u)‖ < o.R = 1/16`, contradicting `hall m` for large `m`!
      have hne_all : ∀ u ∈ Icc 0 b, (r.rest (iterTime a r n)).tip u ≠ o.poleImage := fun u hu hp => by
        -- Same first-hit pole avoidance as `isStoppingTime_stopCap` (if `tip u = poleImage` at first time `u₀ ≤ b < o.time`,
        -- then `‖o.inv (tip v)‖ → ∞` as `v ↑ u₀`, contradicting `hexit.2`)!
        have htip_c : ContinuousOn (r.rest (iterTime a r n)).tip (Icc 0 b) :=
          hval_rest.1.mono fun _ _ => by simp [hlife_rest]
        let Bad : Set ℝ≥0 := {v ∈ Icc 0 b | (r.rest (iterTime a r n)).tip v = o.poleImage}
        have hBad_cl : IsClosed Bad := isClosed_Icc.inter (htip_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        let u₀ := sInf Bad
        have hu₀_mem : u₀ ∈ Bad := hBad_cl.csInf_mem ⟨u, hu, hp⟩ (OrderBot.bddBelow _)
        have hu₀_pos : 0 < u₀ := by
          by_contra h0'; push_neg at h0'
          have h0'' : u₀ = 0 := le_antisymm h0' bot_le
          have hgen := hval_rest.2 0 (by simp [hlife_rest])
          have hinv0 : ∀ z ∈ D, (r.rest (iterTime a r n)).inv 0 z = z := fun z hzD => by
            have hsol : DiskSol (r.rest (iterTime a r n)).W 0 z (fun _ => z) :=
              ⟨rfl, fun _ _ => hzD, fun v hv' => by
                have := le_antisymm hv'.2 hv'.1; subst this; simp only [NNReal.coe_zero, Icc_self]
                rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
            rw [← (Classical.epsilon_spec (p := DiskSol (r.rest (iterTime a r n)).W 0 z) ⟨_, hsol⟩).1]
            exact (RadGen.invOn_radial (hW_rest.comp continuous_real_toNNReal).continuousOn).2 ⟨_, hsol⟩
          have htip0 : (r.rest (iterTime a r n)).tip 0 = cis o.a.w := by
            have h1' : Tendsto ((r.rest (iterTime a r n)).inv 0) (𝓝[D] (cis o.a.w)) (𝓝 (cis o.a.w)) :=
              (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
                (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0 z hzD).symm)
            have h2' : Tendsto ((r.rest (iterTime a r n)).inv 0) (𝓝[D] (cis o.a.w)) (𝓝 ((r.rest (iterTime a r n)).inv 0 (cis o.a.w))) :=
              (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
                (nhdsWithin_mono _ subset_closure)
            haveI : (𝓝[D] (cis o.a.w)).NeBot := by
              rw [mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
            simpa [Radial.tip, radialTip, o, Radial.rest, Radial.atCut] using tendsto_nhds_unique h2' h1'
          have h1' := hu₀_mem.2; rw [h0'', htip0] at h1'; unfold Opening.poleImage at h1'
          have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
          have h2' : o.z = star o.z := by
            have := congrArg (· * o.z) h1'; field_simp [hz0] at this
            exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by linear_combination this)
          have := congrArg Complex.im h2'; simp at this; linarith
        have hnum_ne : o.poleImage * star o.z - o.poleImage * o.z ≠ 0 := by
          rw [show o.poleImage * star o.z - o.poleImage * o.z = o.poleImage * (star o.z - o.z) by ring]
          have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
          refine mul_ne_zero (by unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0) ?_
          intro h; have := congrArg Complex.im h; simp at this; linarith
        have hlim_tip : Tendsto (r.rest (iterTime a r n)).tip (𝓝[<] u₀) (𝓝 o.poleImage) := by
          rw [← hu₀_mem.2]
          exact (htip_c u₀ hu₀_mem.1).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2
            (mem_of_superset (Ioo_mem_nhdsLT hu₀_pos) fun v hv' => ⟨hv'.1.le, hv'.2.le.trans hu₀_mem.1.2⟩)))
        have hnum_pos : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ := norm_pos_iff.2 hnum_ne
        have hev1 := (((hlim_tip.mul tendsto_const_nhds).sub tendsto_const_nhds).norm).eventually (Ioi_mem_nhds (half_pos hnum_pos))
        have hev2 := (by simpa using (hlim_tip.sub tendsto_const_nhds).norm :
          Tendsto (fun v => ‖(r.rest (iterTime a r n)).tip v - o.poleImage‖) (𝓝[<] u₀) (𝓝 0)).eventually
          (Iio_mem_nhds (by positivity : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)))
        haveI : (𝓝[<] u₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu₀_pos⟩
        obtain ⟨v, hvlt, hv1, hv2⟩ := ((self_mem_nhdsWithin.and hev1).and hev2).exists
        have hv_ne : (r.rest (iterTime a r n)).tip v ≠ o.poleImage := fun h => not_lt_of_ge (csInf_le (OrderBot.bddBelow _)
          ⟨⟨bot_le, hvlt.1.le.trans hu₀_mem.1.2⟩, h⟩) hvlt.1
        have hbig : o.R < ‖o.inv ((r.rest (iterTime a r n)).tip v)‖ := by
          unfold Opening.inv; rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hv_ne))]
          have := mul_lt_mul_of_pos_left hv2 hR
          have hsimp : o.R * (‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)) =
              ‖o.poleImage * star o.z - o.poleImage * o.z‖ / 4 := by field_simp [hR.ne']
          linarith
        linarith [hexit.2 v ((hvlt.1.trans_le hu₀_mem.1.2).trans_lt hgt)]
      have hcont_norm : ContinuousOn (fun u : ℝ≥0 => ‖o.inv ((r.rest (iterTime a r n)).tip u)‖) (Icc 0 b) :=
        (ContinuousOn.comp (fun v ⟨u, hu, huv⟩ => by
          subst huv; unfold Opening.inv
          exact (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hne_all u hu))).continuousWithinAt)
          (hval_rest.1.mono fun _ _ => by simp [hlife_rest]) (mapsTo_image _ _)).norm
      obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 bot_le⟩ hcont_norm
      have hlt_R : ‖o.inv ((r.rest (iterTime a r n)).tip u₀)‖ < o.R := hexit.2 u₀ (hu₀.2.trans_lt hgt)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt_R)
      obtain ⟨q', hq'0, hq'b, hq'gt⟩ := hall m
      rw [htip_eq q' hq'0 hq'b] at hq'gt
      have hle_max := hmax ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hq'b⟩
      linarith [hR_val]

/-- Helper: `atCut` of `stopRadialCode Δ (encodeRadial r)` at `Δ` equals `r.atCut a Δ`. -/
theorem atCut_stopRadialCode_eq (a : CircleWord) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (Δ : ℝ≥0) :
    (decodeRadial (stopRadialCode Δ (encodeRadial r))).atCut a Δ = r.atCut a Δ := by
  have hW : (decodeRadial (stopRadialCode Δ (encodeRadial r))).W Δ = r.W Δ := by
    change decodeAngle (enc (fun s => decodeAngle (enc r.W) (min Δ s))) Δ = r.W Δ
    rw [decodeAngle_enc ((continuous_decodeAngle _).comp (continuous_const.min continuous_id)),
      min_self, decodeAngle_enc hc.1]
  have hV (i : ℕ) : (decodeRadial (stopRadialCode Δ (encodeRadial r))).V i Δ = r.V i Δ := by
    change decodeAngle (enc (fun s => decodeAngle (enc (r.V i)) (min Δ s))) Δ = r.V i Δ
    rw [decodeAngle_enc ((continuous_decodeAngle _).comp (continuous_const.min continuous_id)),
      min_self, decodeAngle_enc (hc.2 i)]
  unfold Radial.atCut
  rw [hW]; congr 1; apply List.ext_getElem (by simp)
  intro i hi1 hi2; simp [hV i]

/-- Helper: `decodeRadial (stopRadialCode Δ (encodeRadial r))` agrees with `r` on `[0, Δ]`. -/
theorem stopRadialCode_agree {r : Radial} (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (Δ : ℝ≥0) :
    ∀ u ≤ Δ, (decodeRadial (stopRadialCode Δ (encodeRadial r))).W u = r.W u ∧
      ∀ i, (decodeRadial (stopRadialCode Δ (encodeRadial r))).V i u = r.V i u := fun u hu => by
  constructor
  · change decodeAngle (enc (fun s => decodeAngle (enc r.W) (min Δ s))) u = r.W u
    rw [decodeAngle_enc ((continuous_decodeAngle _).comp (continuous_const.min continuous_id)),
      min_eq_right hu, decodeAngle_enc hc.1]
  · intro i
    change decodeAngle (enc (fun s => decodeAngle (enc (r.V i)) (min Δ s))) u = r.V i u
    rw [decodeAngle_enc ((continuous_decodeAngle _).comp (continuous_const.min continuous_id)),
      min_eq_right hu, decodeAngle_enc (hc.2 i)]

/-- Helper: `rechart` depends only on `r.W` up to time `Δ`, so `stopRadialCode Δ (encodeRadial r)`
gives the exact same rechart at time `Δ` as `r`. -/
theorem rechart_stopRadialCode_eq {α σ b : ℝ}
    {rechartF : (PCode × ℝ≥0) × DiskField → DiskField}
    (hrechartEq : ∀ (r : Radial), Continuous r.W → ∀ (t : ℝ≥0) (h : DiskField),
      rechartF ((enc r.W, t), h) = r.rechart α σ b t h)
    {r : Radial} (hc : Continuous r.W) (Δ : ℝ≥0) (h : DiskField) :
    rechartF (((stopRadialCode Δ (encodeRadial r)).1, Δ), h) = r.rechart α σ b Δ h := by
  let r' : Radial := ⟨fun s => r.W (min Δ s), fun _ _ => 0, ⊤⟩
  have hrc : Continuous r'.W := hc.comp (continuous_const.min continuous_id)
  have heq_code : (stopRadialCode Δ (encodeRadial r)).1 = enc r'.W := by
    change enc (fun s => decodeAngle (enc r.W) (min Δ s)) = enc (fun s => r.W (min Δ s))
    congr 1; funext s; rw [decodeAngle_enc hc]
  rw [heq_code, hrechartEq r' hrc Δ h]
  -- Since `r'.W` and `r.W` agree on `[0, Δ]`, `r'.inv Δ = r.inv Δ` on `D`, hence `r'.rechart ... Δ = r.rechart ... Δ`!
  have hW_eq : EqOn r'.W r.W (Iic Δ) := fun s hs => by simp [r', min_eq_right hs]
  have hinv_eq : EqOn (r'.inv Δ) (r.inv Δ) D := fun z hz => by
    have hdom_iff : ∀ w, w ∈ r'.dom Δ ↔ w ∈ r.dom Δ := fun w =>
      ⟨fun ⟨y, hy⟩ => ⟨y, (diskSol_congr_driver hW_eq).1 hy⟩,
       fun ⟨y, hy⟩ => ⟨y, (diskSol_congr_driver hW_eq).2 hy⟩⟩
    have hg_eq : ∀ w ∈ r.dom Δ, r'.g Δ w = r.g Δ w := fun w hw => by
      obtain ⟨y, hy⟩ := hw
      exact (radialMap_eq ((diskSol_congr_driver hW_eq).2 hy)).trans (radialMap_eq hy).symm
    have hw1 : r.inv Δ z ∈ r.dom Δ := (RadGen.bijOn_radialInv (contW hc Δ)).mapsTo hz
    have hgs : r'.g Δ (r.inv Δ z) = z := by rw [hg_eq _ hw1]; exact (RadGen.invOn_radial (contW hc Δ)).1 hz
    rw [← hgs]; exact (RadGen.invOn_radial (contW hrc Δ)).2 ((hdom_iff _).2 hw1)
  have hlr_eq : EqOn (logRatio D (r'.inv Δ) (-(Δ : ℝ))) (logRatio D (r.inv Δ) (-(Δ : ℝ))) D := by
    obtain ⟨hl1, hl10, hl1e⟩ := logRatio_radialInv (contW hrc Δ)
    obtain ⟨hl2, hl20, hl2e⟩ := logRatio_radialInv (contW hc Δ)
    refine eq_of_exp_eq_on_D hl1.continuousOn hl2.continuousOn (fun w hw => ?_) (hl10.trans hl20.symm)
    rw [hl1e w hw, hl2e w hw]
    by_cases hw0 : w = 0
    · subst hw0
      have hev : r'.inv Δ =ᶠ[𝓝 0] r.inv Δ := Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds (mem_ball_self zero_lt_one)) hinv_eq
      simp [hev.deriv_eq]
    · simp [hw0, hinv_eq hw]
  have hld_eq : EqOn (logDeriv D (r'.inv Δ) (-(Δ : ℝ))) (logDeriv D (r.inv Δ) (-(Δ : ℝ))) D := by
    obtain ⟨hl1, hl10, hl1e⟩ := radialInv_logDeriv_spec (contW hrc Δ)
    obtain ⟨hl2, hl20, hl2e⟩ := radialInv_logDeriv_spec (contW hc Δ)
    refine eq_of_exp_eq_on_D hl1.continuousOn hl2.continuousOn (fun w hw => ?_) (hl10.trans hl20.symm)
    rw [hl1e w hw, hl2e w hw]
    have hev : r'.inv Δ =ᶠ[𝓝 w] r.inv Δ := Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hw) hinv_eq
    rw [hev.deriv_eq]
  unfold Radial.rechart
  exact IGBlueprint.Lib.N29_1.pullAdd_eqOn
    (fun z hz => by rw [points_diskWin] at hz; exact hinv_eq hz)
    (fun z hz => by rw [points_diskWin] at hz; rw [hlr_eq hz, hld_eq hz]) h

/-! ### Full end-to-end iterative Node 24.2 theorem from explicit premises -/

/-- All-word restart invariance premise (discharged by `N24_2RestartInvariance.exists_restartInvariance`). -/
def RestartInvarianceAll (q b C : ℝ) : Prop :=
  ∀ (a : CircleWord) (J : Measure DiskPair) (τ : Radial → ℝ≥0),
    a.legal → DiskSurvival q b C a J → RecordStop (J.map Prod.fst) Radial.past τ →
      RestartInvarianceProp q b C a J τ

/-- **End-to-end Node 24.2 theorem from explicit premises**:
Given `DiskGraphPremise q b C` (`n24_1.2`) and `RestartInvarianceAll q b C`, ONE measurable
`F : DiskField → Radial` (built by `Nat.rec` iteration of the jointly Borel canonical step decoder
`U : CircleWord × DiskField → ℝ≥0 × RadialCode` + `glueRadial`) recovers `x.1` from `x.2` almost
surely under EVERY `J` satisfying `DiskSurvival q b C a J`, hence proving
`Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a`. -/
theorem n24_2_of_premises {q b C : ℝ} (hq : 0 < q)
    (h24_1 : DiskGraphPremise q b C)
    (hRestart : RestartInvarianceAll q b C)
    {a : CircleWord} (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a := by
  -- 1. Build ONE jointly measurable canonical step decoder `U : CircleWord × DiskField → ℝ≥0 × RadialCode`
  --    working for EVERY legal `a'` and EVERY `J'` satisfying `DiskSurvival q b C a' J'`!
  let G : CircleWord × DiskPair → ℝ≥0 × RadialCode := fun p =>
    (timeM (canonOpening p.1) p.2.1,
      stopRadialCode (timeM (canonOpening p.1) p.2.1) (encodeRadial p.2.1))
  have hGm : Measurable G :=
    (measurable_canonTimeM.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_stopRadialCode_eval.comp
        ((measurable_encodeRadial.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_canonTimeM.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))
  have hPerWord : ∀ a' : CircleWord, a'.legal →
      ∃ g : DiskField → ℝ≥0 × RadialCode, Measurable g ∧
        ∀ J' : Measure DiskPair, DiskSurvival q b C a' J' → ∀ᵐ x ∂J', g x.2 = G (a', x) := by
    intro a' ha'
    obtain ⟨sT, sP, hsTm, hsPm, hsP_cont, hdec⟩ :=
      exists_universal_step_decoder hq (canonOpening_valid ha') h24_1
    refine ⟨fun h => (sT h, stopRadialCode (sT h) (encodeRadial (sP h))),
      hsTm.prodMk (measurable_stopRadialCode_eval.comp ((measurable_encodeRadial.comp hsPm).prodMk hsTm)),
      fun J' hJ' => ?_⟩
    have hval1 := ((n21_1 q b C hq).1 a' ha'.1).2.2.2.2
    have hreg : ∀ᵐ x ∂J', x.1.valid ∧ x.1.life = ⊤ ∧ (Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = a'.w := by
      have hcont : ∀ᵐ r ∂radial q (b / Real.sqrt q) a', (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.W 0 = a'.w := by
        obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a' ha'.1).2.1.exists
        have hm_full : MeasurableSet {r : Radial | (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.W 0 = a'.w} :=
          IGBlueprint.Lib.RadTransfer.measurableSet_cont.inter
            (((measurable_pi_apply 0).comp N20_1T.measurable_W) (measurableSet_singleton a'.w))
        rw [← hlaw, ae_map_iff hXm hm_full]
        filter_upwards [hSDE.2.2.2.2, hSDE.2.2.1.1.eval_zero_ae_eq_zero] with ω hs hb0
        exact ⟨⟨hs.1.1, hs.1.2.1⟩, (radial_initial_state hs hb0).1⟩
      have h1 := ae_of_ae_map measurable_fst.aemeasurable (hJ'.2.1.1.symm ▸ hval1.and hcont)
      filter_upwards [h1, hJ'.2.2.1] with x ⟨⟨hv1, -⟩, hc, hw0⟩ hl
      exact ⟨hv1, hl, hc, hw0⟩
    filter_upwards [hdec J' hJ', hreg] with x ⟨hT, hWV⟩ ⟨hv, hl, hc, hw0⟩
    have htm : timeM (canonOpening a') x.1 = (canonOpening a').time x.1 :=
      timeM_eq (by norm_num [canonOpening]) (by simp [canonOpening]; norm_num) hv hl hc.1 hw0
    refine Prod.ext (hT.trans htm.symm) ?_
    rw [hT, htm]
    have hcont_sP : Continuous (sP x.2).W ∧ ∀ i, Continuous ((sP x.2).V i) :=
      hsP_cont x.2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · unfold stopAngleCode; congr 1; funext s
      rw [decodeAngle_enc hcont_sP.1, decodeAngle_enc hc.1]
      exact (hWV (min ((canonOpening a').time x.1) s) (min_le_left _ _)).1
    · funext i; unfold stopAngleCode; congr 1; funext s
      rw [decodeAngle_enc (hcont_sP.2 i), decodeAngle_enc (hc.2 i)]
      exact (hWV (min ((canonOpening a').time x.1) s) (min_le_left _ _)).2 i
    · simp [stopRadialCode, encodeRadial, hl]
  obtain ⟨U, hUm, hU⟩ := exists_jointly_measurable_universal_decoder hq hGm hPerWord
  -- 2. Jointly measurable rechart reader for `(a, q, b)`
  obtain ⟨rechartF, hrechartM, hrechartEq⟩ :=
    exists_jointly_measurable_rechart_read a q b
  -- 3. `Nat.rec` measurable iterative state `(a_n, T_n, R_n, h_n)`
  let stepFn : (CircleWord × ℝ≥0 × RadialCode × DiskField) →
      (CircleWord × ℝ≥0 × RadialCode × DiskField) := fun st =>
    let u := U (st.1, st.2.2.2)
    ( (decodeRadial u.2).atCut st.1 u.1,
      st.2.1 + u.1,
      pasteRadialCode st.2.1 st.2.2.1 u.2,
      rechartF ((u.2.1, u.1), st.2.2.2) )
  have hstep_m : Measurable stepFn := by
    have hUm' : Measurable fun st : CircleWord × ℝ≥0 × RadialCode × DiskField => U (st.1, st.2.2.2) :=
      hUm.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    refine (measurable_atCut_joint.comp (measurable_fst.prodMk
        ((measurable_snd.comp hUm').prodMk (measurable_fst.comp hUm')))).prodMk
      (((measurable_fst.comp measurable_snd).add (measurable_fst.comp hUm')).prodMk
        ((measurable_pasteRadialCode.comp ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk (measurable_snd.comp hUm')))).prodMk
          (hrechartM.comp (((measurable_fst.comp (measurable_snd.comp hUm')).prodMk
            (measurable_fst.comp hUm')).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  let initCode : RadialCode := (enc (fun _ => a.w), fun i => enc (fun _ => if hi : i < a.data.length then a.v ⟨i, hi⟩ else 0), ⊤)
  let state : ℕ → DiskField → CircleWord × ℝ≥0 × RadialCode × DiskField := fun n =>
    Nat.rec (fun h => (a, 0, initCode, h)) (fun _ prev h => stepFn (prev h)) n
  have hstate_m : ∀ n, Measurable (state n) := fun n => by
    induction n with
    | zero => exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    | succ n ih => exact hstep_m.comp ih
  let Tn : ℕ → DiskField → ℝ≥0 := fun n h => (state n h).2.1
  let Rn : ℕ → DiskField → Radial := fun n h => decodeRadial (state n h).2.2.1
  let F : DiskField → Radial := glueRadial Tn Rn
  have hFm : Measurable F :=
    measurable_glueRadial (fun n => (measurable_fst.comp measurable_snd).comp (hstate_m n))
      (fun n => measurable_decodeRadial.comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (hstate_m n)))
  -- 4. Universal recovery: for EVERY `J'` with `DiskSurvival q b C a J'`, `F x.2 = x.1` `J'`-a.e.!
  refine n24_2_of_universal_graph hq ha hFm (fun J' hJ' => ?_) J hJ
  have hcont_J' : ∀ᵐ x ∂J', Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
    obtain ⟨e, F', X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
    have h1 : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, r ∈ IGBlueprint.Lib.RadTransfer.Cont := by
      rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
      filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
    exact ae_of_ae_map measurable_fst.aemeasurable (hJ'.2.1.1.symm ▸ h1)
  have hrest_val_step : ∀ n : ℕ, ∀ᵐ x ∂J', (x.1.rest (iterTime a x.1 n)).valid := fun n =>
    ae_of_ae_map measurable_fst.aemeasurable
      (hJ'.2.1.1.symm ▸ N35_2.legal_restart_valid hq ha (recordStop_iterTime hq ha rfl n))
  have hstep_ae : ∀ n : ℕ, ∀ᵐ x ∂J',
      (state n x.2).1 = x.1.atCut a (iterTime a x.1 n) ∧
      (state n x.2).2.1 = iterTime a x.1 n ∧
      (∀ s ≤ iterTime a x.1 n, (decodeRadial (state n x.2).2.2.1).W s = x.1.W s ∧
        ∀ i, (decodeRadial (state n x.2).2.2.1).V i s = x.1.V i s) ∧
      (state n x.2).2.2.2 = x.1.rechart (a.strength q) (chi q) b (iterTime a x.1 n) x.2 := by
    intro n
    induction n with
    | zero =>
      -- Base case `n = 0`: `iterTime a r 0 = 0`, `atCut a 0 = a`, `rechart ... 0 h = h`!
      have hreg0 : ∀ᵐ x ∂J', (Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i)) ∧
          x.1.W 0 = a.w ∧ (∀ i : a.Idx, x.1.V i.1 0 = a.v i) ∧
          (∀ i, ¬ i < a.data.length → x.1.V i 0 = 0) := by
        obtain ⟨e, F', X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
        have hm0 : MeasurableSet {r : Radial | (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧
            r.W 0 = a.w ∧ (∀ i : a.Idx, r.V i.1 0 = a.v i) ∧ (∀ i, ¬ i < a.data.length → r.V i 0 = 0)} :=
          IGBlueprint.Lib.RadTransfer.measurableSet_cont.inter
            ((((measurable_pi_apply 0).comp N20_1T.measurable_W) (measurableSet_singleton a.w)).inter
              ((MeasurableSet.iInter fun i : a.Idx =>
                ((measurable_pi_apply 0).comp ((measurable_pi_apply i.1).comp IGBlueprint.Lib.N20_1Z.measurable_V))
                  (measurableSet_singleton (a.v i))).inter
                (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
                  ((measurable_pi_apply 0).comp ((measurable_pi_apply i).comp IGBlueprint.Lib.N20_1Z.measurable_V))
                    (measurableSet_singleton 0))))
        have h1 : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧
            r.W 0 = a.w ∧ (∀ i : a.Idx, r.V i.1 0 = a.v i) ∧ (∀ i, ¬ i < a.data.length → r.V i 0 = 0) := by
          rw [← hlaw, ae_map_iff hXm hm0]
          filter_upwards [hSDE.2.2.2.2, hSDE.2.2.1.1.eval_zero_ae_eq_zero] with ω hs hb0
          have hi := radial_initial_state hs hb0
          exact ⟨⟨hs.1.1, hs.1.2.1⟩, hi.1, fun i => hi.2 i, fun i hni => congrFun (hs.1.2.2.1 i (not_lt.1 hni)) 0⟩
        exact ae_of_ae_map measurable_fst.aemeasurable (hJ'.2.1.1.symm ▸ h1)
      filter_upwards [hreg0] with x ⟨hc, hw0, hv0, hv0'⟩
      refine ⟨?_, rfl, ?_, ?_⟩
      · unfold iterTime Radial.atCut; simp only [hw0]
        cases a with
        | mk w data =>
          simp only [CircleWord.mk.injEq, true_and]
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          simp [hv0 ⟨i, by simpa using hi1⟩, CircleWord.v, CircleWord.ρ, CircleWord.turns]
      · intro s hs
        have hs0 : s = 0 := le_antisymm hs bot_le
        subst hs0
        refine ⟨by simp [state, initCode, decodeRadial, decodeAngle_enc continuous_const, hw0], fun i => ?_⟩
        simp only [state, initCode, decodeRadial, decodeAngle_enc continuous_const]
        split_ifs with hi
        · exact (hv0 ⟨i, hi⟩).symm
        · exact (hv0' i hi).symm
      · exact (rechart_zero hc.1 (a.strength q) (chi q) b x.2).symm
    | succ n ih =>
      -- Apply `hRestart` at the `RecordStop` `τ_n := iterTime a · n` and disintegrate `hU`!
      have hτn : RecordStop (J'.map Prod.fst) Radial.past (fun r => iterTime a r n) :=
        recordStop_iterTime hq ha hJ'.2.1.1 n
      obtain ⟨K, hGiven, hK_ds⟩ := hRestart a J' (fun r => iterTime a r n) ha hJ' hτn
      -- Disintegrate `U (z.2.2, y.2) = G (z.2.2, y)` via `Given`!
      have hGood_step : ∀ᵐ x ∂J',
          U (x.1.atCut a (iterTime a x.1 n),
            x.1.rechart (a.strength q) (chi q) b (iterTime a x.1 n) x.2) =
          G (x.1.atCut a (iterTime a x.1 n), restartPair a q b (fun r => iterTime a r n) x) := by
        obtain ⟨κ, hκ, hκK, hcomp⟩ := N1_1.map_pair_eq_compProd hGiven
        letI := hκ
        let S : Set ((ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord) × DiskPair) :=
          {p | U (p.1.2.2, p.2.2) = G (p.1.2.2, p.2)}
        have hSm : MeasurableSet S :=
          measurableSet_eq_fun
            (hUm.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd)))
            (hGm.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
        have hS_comp : ∀ᵐ p ∂(J'.map fun x => x.1.record a (iterTime a x.1 n)) ⊗ₘ κ, p ∈ S := by
          rw [Measure.ae_compProd_iff hSm]
          filter_upwards [hK_ds, hκK] with z ⟨hleg, hds⟩ hκz
          rw [hκz]
          exact hU z.2.2 hleg (K z) hds
        rw [← hcomp] at hS_comp
        exact (ae_map_iff (hGiven.1.prodMk hGiven.2.1) hSm).1 hS_comp
      filter_upwards [ih, hGood_step, hJ'.2.2.1, hcont_J', hrest_val_step n] with x ⟨ha_n, hT_n, hR_n, hh_n⟩ hU_x hl hcx hrv
      have hrest_step := hU_x
      rw [← ha_n, ← hh_n] at hrest_step
      have hrc : Continuous (x.1.rest (iterTime a x.1 n)).W ∧ ∀ i, Continuous ((x.1.rest (iterTime a x.1 n)).V i) :=
        ⟨hcx.1.comp (continuous_const.add continuous_id), fun i => (hcx.2 i).comp (continuous_const.add continuous_id)⟩
      have hrl : (x.1.rest (iterTime a x.1 n)).life = ⊤ := by simp [Radial.rest, hl]
      have hrw0 : (x.1.rest (iterTime a x.1 n)).W 0 = (x.1.atCut a (iterTime a x.1 n)).w := by
        simp [Radial.rest, Radial.atCut]
      -- Unpack `stepFn (state n x.2)` using `hrest_step` + `decodeRadial_pasteRadialCode_agree` + `atCut_add` + `rechart_sew`!
      have hΔT : (U ((state n x.2).1, (state n x.2).2.2.2)).1 =
          (canonOpening (x.1.atCut a (iterTime a x.1 n))).time (x.1.rest (iterTime a x.1 n)) := by
        rw [hrest_step]
        exact timeM_eq (by norm_num [canonOpening]) (by simp [canonOpening]; norm_num) hrv hrl hrc.1 hrw0
      have hT_succ : (state (n + 1) x.2).2.1 = iterTime a x.1 (n + 1) := by
        change (state n x.2).2.1 + (U ((state n x.2).1, (state n x.2).2.2.2)).1 = _
        rw [hT_n, hΔT]; rfl
      have hU2 : (U ((state n x.2).1, (state n x.2).2.2.2)).2 =
          stopRadialCode ((canonOpening (x.1.atCut a (iterTime a x.1 n))).time (x.1.rest (iterTime a x.1 n)))
            (encodeRadial (x.1.rest (iterTime a x.1 n))) := by
        have h1 := congrArg Prod.snd hrest_step
        change _ = stopRadialCode (timeM _ _) _ at h1
        have htm : timeM (canonOpening (x.1.atCut a (iterTime a x.1 n))) (x.1.rest (iterTime a x.1 n)) =
            (canonOpening (x.1.atCut a (iterTime a x.1 n))).time (x.1.rest (iterTime a x.1 n)) :=
          timeM_eq (by norm_num [canonOpening]) (by simp [canonOpening]; norm_num) hrv hrl hrc.1 hrw0
        rwa [htm] at h1
      refine ⟨?_, hT_succ, ?_, ?_⟩
      · change (decodeRadial (U ((state n x.2).1, (state n x.2).2.2.2)).2).atCut (state n x.2).1
            (U ((state n x.2).1, (state n x.2).2.2.2)).1 = x.1.atCut a (iterTime a x.1 (n + 1))
        rw [ha_n, hU2, hΔT]
        exact (atCut_stopRadialCode_eq _ hrc _).trans (atCut_add x.1 a (iterTime a x.1 n) _)
      · intro s hs
        exact decodeRadial_pasteRadialCode_agree hcx (hT_n ▸ hR_n)
          (hU2 ▸ stopRadialCode_agree hrc _) s (hT_succ ▸ hs)
      · change rechartF (((U ((state n x.2).1, (state n x.2).2.2.2)).2.1,
            (U ((state n x.2).1, (state n x.2).2.2.2)).1), (state n x.2).2.2.2) = _
        rw [hh_n, hU2, hΔT, rechart_stopRadialCode_eq hrechartEq hrc.1,
          rechart_sew hcx.1 (a.strength q) (chi q) b (iterTime a x.1 n) _ x.2]
        rfl
  -- Glue all `n : ℕ` using `tendsto_iterTime_atTop` and `glueRadial_eq`!
  have hall := ae_all_iff.2 hstep_ae
  have hall_rv := ae_all_iff.2 hrest_val_step
  filter_upwards [hall, hJ'.2.2.1, hcont_J', hall_rv] with x hx hl hcont hrest_val
  refine glueRadial_eq hcont hl ?_ (fun n t ht => ?_)
  · have hTeq : (fun n => (Tn n x.2 : ℝ)) = fun n => (iterTime a x.1 n : ℝ) :=
      funext fun n => congrArg NNReal.toReal (hx n).2.1
    rw [hTeq]
    exact tendsto_iterTime_atTop a hl hcont.1 hrest_val
  · exact (hx n).2.2.1 t ((hx n).2.1 ▸ ht)

/-- **Single-premise Node 24.2 theorem**: depends ONLY on `DiskGraphPremise q b C` (`n24_1.2`),
discharging `RestartInvarianceAll q b C` internally via `exists_restartInvariance`! -/
theorem n24_2_of_diskGraph {q b C : ℝ} (hq : 0 < q)
    (h24_1 : DiskGraphPremise q b C)
    {a : CircleWord} (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a := by
  refine n24_2_of_premises hq h24_1 (fun a' J' τ' ha' hJ' hτ' => ?_) ha J hJ
  obtain ⟨rechartF, hrechartM, hrechartEq⟩ :=
    exists_jointly_measurable_rechart_read a' q b
  exact exists_restartInvariance hq ha' hJ' hτ' hrechartM hrechartEq

end IGBlueprint.Lib.N24_2
