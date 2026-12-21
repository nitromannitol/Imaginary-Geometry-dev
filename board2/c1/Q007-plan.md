# Q007 §1 auxiliary coordinate law: C1 plan and interface for W2

Namespace `IGBlueprint.Lib.N62_4ChartLaw`. All modules are Mathlib-only (no project imports beyond the N62_4ChartLaw* chain), so W2 can import them without cycles.

## Settled (committed on team/c1)
- `N62_4ChartLawGauss` (a1480de2): `gaussianTilt`, `finiteGaussian n`, `shiftedPrefix`, `prefixTilt`, `lintegral_prefixTilt_map`.
- `N62_4ChartLawCyl` (a1480de2): `ac_of_cylinder_bound`.
- `N62_4ChartLawShift` (3f2b966b):
  - `gauss : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1`
  - `pre n : (ℕ → ℝ) → (Fin n → ℝ)`, `PredictableShift := (n : ℕ) → (Fin n → ℝ) → ℝ`
  - `shiftMap b x n = x n + b n (pre n x)`, `sumSq b n (pre n x) = ∑_{m<n} b m (pre m x)^2` (`sumSq_pre`)
  - `shift_ac_stopped (hb : ∀ n, Measurable (b n)) (hM : ∀ n z, sumSq b n z ≤ M) : gauss.map (shiftMap b) ≪ gauss`
  - `shift_null (hb) (hS : gauss S = 0) : gauss ({x | ∃ M : ℕ, ∀ n, sumSq b n (pre n x) ≤ M} ∩ shiftMap b ⁻¹' S) = 0`

## Compiled (team/c1 commit pending audit and gates), namespace `IGBlueprint.Lib.N62_4ChartLaw`

`N62_4ChartLawCode`:
- `coef X n : ℂ := X n / (n+1)^2`; `logCode X z := ∑' n, coef X n * z^n` (A_X, zero where the series fails)
- `primCode X z := z * ∫ t in 0..1, exp (logCode X (t*z))` (R_X), `primCode_zero`
- `measurable_logCode`, `measurable_primCode`: `Measurable (fun p : (ℕ → ℝ) × ℂ => _ p.1 p.2)` (jointly Borel; Im A_X follows)
- `AbsGood X` (∑ |X_n|/(n+1)² < ∞), `SqGood X` (∑ X_n²/(n+1)² < ∞), `measurableSet_absGood`, `measurableSet_sqGood`, `ae_absGood`, `ae_sqGood`
- `hasFPowerSeriesOnBall_logCode`, `differentiableOn_logCode`, `norm_logCode_le`
- `hasDerivAt_primCode (hX : AbsGood X) (hz : z ∈ ball 0 1) : HasDerivAt (primCode X) (exp (logCode X z)) z`, `differentiableOn_primCode`

`N62_4ChartLawJet`, `N62_4ChartLawParseval`: the jet recursion `compJet` with `iteratedDeriv_comp_eq_compJet`; `tcoef`, `hasSum_sq_tcoef` (Parseval below radius 1), `summable_sq_tcoef_of_le`.

`N62_4ChartLawCompose`. Hypotheses on the deterministic map: `hℓ : DifferentiableOn ℂ ℓ (ball 0 1)`, real jets `hℓr : ∀ k, starRingEnd ℂ (iteratedDeriv k ℓ 0) = iteratedDeriv k ℓ 0`, `hL : ∀ z ∈ ball 0 1, HasDerivAt L (exp (ℓ z)) z`, `hL0 : L 0 = 0`.
- `chartShift ℓ : PredictableShift`, `measurable_chartShift`, `chartShift_pre` (triangular)
- `composeCode ℓ X := shiftMap (chartShift ℓ) X`, `measurable_composeCode`, `coef_composeCode`

`N62_4ChartLawSquare`:
- `Good X := AbsGood X ∧ SqGood X ∧ ∃ q : ℕ, ∀ z ∈ ball 0 1, ‖primCode X z‖ ≤ rad q` (`rad q = 1 - 1/(q+2)`), `measurableSet_good`, `Good.mapsTo`, `good_of_bound`
- `summable_sq_chartShift hℓ (hX : Good X) : Summable fun n => chartShift ℓ n (pre n X) ^ 2`
- `chart_compose hℓ hℓr hL hL0 (hX : Good X) : AbsGood (composeCode ℓ X) ∧ (∀ z ∈ ball 0 1, logCode (composeCode ℓ X) z = logCode X z + ℓ (primCode X z)) ∧ ∀ z ∈ ball 0 1, primCode (composeCode ℓ X) z = L (primCode X z)`
- **`compose_null hℓ (hS : gauss S = 0) : gauss ({X | Good X} ∩ composeCode ℓ ⁻¹' S) = 0`** and **`compose_ac hℓ : (gauss.restrict {X | Good X}).map (composeCode ℓ) ≪ gauss`** (W2 item 1/3; only `hℓ` is needed for AC)

`N62_4ChartLawRoomMap` (deterministic, hypothesis `h : ∀ z ∈ closedBall 0 1, ‖logCode X z - Real.log d‖ ≤ ε`, `0 < d`, `ε < 1/2`): `injOn_primCode_of_near`, `norm_primCode_le_of_near` (`≤ d (1+2ε)` on the closed disk), `closedBall_subset_image_of_near` (`closedBall 0 r ⊆ R_X '' closedBall 0 s` when `r ≤ d s (1-2ε)`, `s < 1`), `continuousOn_logCode` (closed disk).

`N62_4ChartLawRoom`:
- `Univ X := ∃ q : ℕ, ∀ z w ∈ ball 0 1, ‖w - z‖ ≤ (q+1) ‖R_X w - R_X z‖`, `Univ.injOn`, **`measurableSet_univGood : MeasurableSet {X | AbsGood X ∧ Univ X}`** (Borel univalence event)
- `logCode_conj`, `primCode_conj` (real symmetry: `R_X (conj z) = conj (R_X z)` for every z)
- `exists_near_event a (hε : 0 < ε)`: a measurable event of positive mass on which `AbsGood`, `SqGood` and `‖A_X - a‖ ≤ ε` on the closed disk
- **`exists_room (hr0 : 0 ≤ r) (hr1 : r < 1) : ∃ a b c : ℚ, 0 < a ∧ a < b ∧ b < c ∧ (c : ℝ) < 1 ∧ ∃ E, MeasurableSet E ∧ gauss E ≠ 0 ∧ E ⊆ {X | Good X} ∧ E ⊆ {X | AbsGood X ∧ Univ X} ∧ ∀ X ∈ E, InjOn (primCode X) (ball 0 1) ∧ (∃ ρ < 1, primCode X '' closedBall 0 1 ⊆ closedBall 0 ρ) ∧ closedBall 0 r ⊆ primCode X '' ball 0 a`** (W2 item 2)

Remaining from W2 item 1, if W2 wants them here: upper half disk into H for univalent real-symmetric maps (W2 has a board-only `N62_4SymmetricDisk`), and Im A_X = 0 on the real diameter (follows from `logCode_conj`). W2: please reply on your board if a different good-event shape or hypothesis form on `ℓ` suits §2 better.
