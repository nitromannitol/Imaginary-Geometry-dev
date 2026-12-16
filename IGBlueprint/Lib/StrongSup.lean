import IGBlueprint.Lib.StrongSupA

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # The comparison supermartingale (answer 021-strong, section 2)

`PairData` packages two solutions seen through their mean width `S` (finite variation, density
`σ`), mean gap `X = M + ∫ μ_X` with `M` a martingale once stopped, and the absolute
differences `Lx, Ly, Lz` (finite variation, densities `ℓx, ℓy, ℓz`), up to a stopping time
`τ ≤ T`. Before `τ` the bounds of `gen_le` hold (`Cond`), and the paths are bounded.

`PairData.supermartingale`: `e^{-K (t ∧ τ)} D(t ∧ τ)` is a supermartingale, where
`D = S^{-α} (f(u) Lx + g(u) Ly + η Lz)` and `u = X/S`. -/

namespace IGBlueprint.Lib.StrongW

open PathAC Semimart

theorem integral_cutAt_eq {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (c a b : ℝ) :
    ∫ v in a..b, cutAt c f v = ∫ v in (min a c)..(min b c), f v := by
  have hci := intervalIntegrable_cutAt hf c
  rw [← intervalIntegral.integral_interval_sub_left (hci c b) (hci c a), integral_cutAt,
    integral_cutAt, intervalIntegral.integral_interval_sub_left (hf c _) (hf c _)]

namespace Wts

variable {l r : ℝ} (w : Wts l r)

/-- The bounds of `gen_le` at one time. -/
def Cond (K₀ S σ X μX Lx Ly Lz ℓx ℓy ℓz h k : ℝ) : Prop :=
  0 < S ∧ X / S ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ h ∧ 0 ≤ k ∧ 0 ≤ Lx ∧ 0 ≤ Ly ∧ 0 ≤ Lz ∧
  4 / S ^ 2 ≤ X / S * h + (1 - X / S) * k ∧
  |X / S * h / (X / S * h + (1 - X / S) * k) - (1 - X / S)| ≤ w.δ ∧
  ℓx ≤ -(2 + l) * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz) ∧
  ℓy ≤ |l| * h * Lx - (2 + r) * k * Ly + K₀ * (Lx + Ly + Lz) ∧
  ℓz ≤ |l| * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz) ∧
  |σ - 2 * S * (X / S * h + (1 - X / S) * k)| ≤ K₀ ∧
  |(μX - X / S * σ) / S - (X / S * h + (1 - X / S) * k) *
    J l r (X / S) (X / S * h / (X / S * h + (1 - X / S) * k))| ≤ K₀ / S

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Two solutions near each other, up to a stopping time. -/
structure PairData (K₀ : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (S X M Lx Ly Lz : ℝ≥0 → Ω → ℝ) (σ μX ℓx ℓy ℓz h k : ℝ → Ω → ℝ) (m N V T : ℝ) :
    Prop where
  hm : 0 < m
  hN : 0 ≤ N
  hT : 0 ≤ T
  S_ge : ∀ t ω, m ≤ S t ω
  S_prim : ∀ ω, IsPrim (rp S ω) fun v => σ v ω
  Lx_prim : ∀ ω, IsPrim (rp Lx ω) fun v => ℓx v ω
  Ly_prim : ∀ ω, IsPrim (rp Ly ω) fun v => ℓy v ω
  Lz_prim : ∀ ω, IsPrim (rp Lz ω) fun v => ℓz v ω
  X_cont : ∀ ω, Continuous fun t => X t ω
  μX_int : ∀ ω (a b : ℝ), IntervalIntegrable (fun v => μX v ω) volume a b
  X_eq : ∀ (p q : ℝ≥0) ω, X q ω - X p ω = (M q ω - M p ω) + ∫ v in (p : ℝ)..q, μX v ω
  mart : Martingale (fun t ω => M (min t (τ ω)) ω) 𝓕 P
  stop : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)
  τ_le : ∀ ω, (τ ω : ℝ) ≤ T
  S_ad : StronglyAdapted 𝓕 S
  X_ad : StronglyAdapted 𝓕 X
  Lx_ad : StronglyAdapted 𝓕 Lx
  Ly_ad : StronglyAdapted 𝓕 Ly
  Lz_ad : StronglyAdapted 𝓕 Lz
  M_bdd : ∀ t ω, t ≤ τ ω → |M t ω| ≤ N
  X_bdd : ∀ t ω, t ≤ τ ω → |X t ω| ≤ N
  Lx_bdd : ∀ t ω, t ≤ τ ω → |Lx t ω| ≤ N
  Ly_bdd : ∀ t ω, t ≤ τ ω → |Ly t ω| ≤ N
  Lz_bdd : ∀ t ω, t ≤ τ ω → |Lz t ω| ≤ N
  var : ∀ ω, ∫ v in (0 : ℝ)..τ ω,
    (|σ v ω| + |μX v ω| + |ℓx v ω| + |ℓy v ω| + |ℓz v ω|) ≤ V
  cond : ∀ ω, ∀ᵐ v : ℝ ∂volume, 0 ≤ v → v < (τ ω : ℝ) →
    w.Cond K₀ (rp S ω v) (σ v ω) (rp X ω v) (μX v ω) (rp Lx ω v) (rp Ly ω v) (rp Lz ω v)
      (ℓx v ω) (ℓy v ω) (ℓz v ω) (h v ω) (k v ω)

/-- The density bound constant. -/
def Cq (K : ℝ) (m N : ℝ) : ℝ :=
  (K * m ^ (-w.α) * ((1 + |w.g0| + w.η) * N) + w.α * m ^ (-w.α - 1) * ((1 + |w.g0| + w.η) * N) +
    m ^ (-w.α) * (1 + |w.g0| + w.η)) +
  (K * m ^ (-w.α - 1) * ((|w.f'| + |w.g'|) * N) +
    (w.α + 1) * m ^ (-w.α - 1 - 1) * ((|w.f'| + |w.g'|) * N) +
    m ^ (-w.α - 1) * (|w.f'| + |w.g'|))

/-- The bound for `Q₁` and `Q₂`. -/
def CQ (m N : ℝ) : ℝ :=
  m ^ (-w.α) * ((1 + |w.g0| + w.η) * N) + m ^ (-w.α - 1) * ((|w.f'| + |w.g'|) * N)

theorem hα0 : 0 < w.α := by linarith [w.hc, w.hcα]

theorem exp_le_one {K : ℝ} (hK : 0 ≤ K) {v : ℝ} (hv : 0 ≤ v) : Real.exp (-K * v) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith)

/-- The sum controlled by `var`. -/
def Gs (σ μX ℓx ℓy ℓz : ℝ → Ω → ℝ) (ω : Ω) (v : ℝ) : ℝ :=
  |σ v ω| + |μX v ω| + |ℓx v ω| + |ℓy v ω| + |ℓz v ω|

theorem Gs_nonneg (σ μX ℓx ℓy ℓz : ℝ → Ω → ℝ) (ω : Ω) (v : ℝ) :
    0 ≤ Gs σ μX ℓx ℓy ℓz ω v := by unfold Gs; positivity

namespace PairData

variable {w}
variable {K₀ : ℝ} {τ : Ω → ℝ≥0} {S X M Lx Ly Lz : ℝ≥0 → Ω → ℝ}
  {σ μX ℓx ℓy ℓz h k : ℝ → Ω → ℝ} {m N V T : ℝ}
  (hp : w.PairData K₀ P 𝓕 τ S X M Lx Ly Lz σ μX ℓx ℓy ℓz h k m N V T)
include hp

theorem rp_bdd {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t ω, t ≤ τ ω → |Y t ω| ≤ N) (ω : Ω) {v : ℝ}
    (hv0 : 0 ≤ v) (hvτ : v ≤ τ ω) : |rp Y ω v| ≤ N := by
  rw [rp_of_nonneg _ _ hv0]
  exact hY _ _ (NNReal.coe_le_coe.1 hvτ)

theorem rp_S_ge (ω : Ω) (v : ℝ) : m ≤ rp S ω v := hp.S_ge _ _

theorem rpow_le {α' : ℝ} (hα' : α' ≤ 0) (ω : Ω) (v : ℝ) :
    rp S ω v ^ α' ≤ m ^ α' :=
  Real.rpow_le_rpow_of_nonpos hp.hm (hp.rp_S_ge ω v) hα'

theorem rpow_nonneg' (α' : ℝ) (ω : Ω) (v : ℝ) : 0 ≤ rp S ω v ^ α' :=
  Real.rpow_nonneg (hp.hm.le.trans (hp.rp_S_ge ω v)) _

theorem abs_A_le (ω : Ω) {v : ℝ} (hv0 : 0 ≤ v) (hvτ : v ≤ τ ω) :
    |rp Lx ω v + w.g0 * rp Ly ω v + w.η * rp Lz ω v| ≤ (1 + |w.g0| + w.η) * N := by
  have h1 := hp.rp_bdd hp.Lx_bdd ω hv0 hvτ
  have h2 := hp.rp_bdd hp.Ly_bdd ω hv0 hvτ
  have h3 := hp.rp_bdd hp.Lz_bdd ω hv0 hvτ
  have hη := w.hη
  calc _ ≤ |rp Lx ω v + w.g0 * rp Ly ω v| + |w.η * rp Lz ω v| := abs_add_le _ _
    _ ≤ |rp Lx ω v| + |w.g0 * rp Ly ω v| + |w.η * rp Lz ω v| := by
        gcongr; exact abs_add_le _ _
    _ = |rp Lx ω v| + |w.g0| * |rp Ly ω v| + w.η * |rp Lz ω v| := by
        rw [abs_mul, abs_mul, abs_of_pos hη]
    _ ≤ N + |w.g0| * N + w.η * N := by gcongr
    _ = _ := by ring

theorem abs_B_le (ω : Ω) {v : ℝ} (hv0 : 0 ≤ v) (hvτ : v ≤ τ ω) :
    |w.f' * rp Lx ω v + w.g' * rp Ly ω v| ≤ (|w.f'| + |w.g'|) * N := by
  have h1 := hp.rp_bdd hp.Lx_bdd ω hv0 hvτ
  have h2 := hp.rp_bdd hp.Ly_bdd ω hv0 hvτ
  calc _ ≤ |w.f'| * |rp Lx ω v| + |w.g'| * |rp Ly ω v| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ |w.f'| * N + |w.g'| * N := by gcongr
    _ = _ := by ring

theorem abs_Q1_le {K : ℝ} (hK : 0 ≤ K) (ω : Ω) {v : ℝ} (hv0 : 0 ≤ v) (hvτ : v ≤ τ ω) :
    |w.Q1 K (rp S ω) (rp Lx ω) (rp Ly ω) (rp Lz ω) v| ≤ w.CQ m N := by
  unfold Q1 CQ
  have he := exp_le_one hK hv0
  have hs := hp.rpow_le (α' := -w.α) (by linarith [hα0 w]) ω v
  have hs0 := hp.rpow_nonneg' (-w.α) ω v
  have hA := hp.abs_A_le ω hv0 hvτ
  have hM : 0 ≤ m ^ (-w.α - 1) * ((|w.f'| + |w.g'|) * N) :=
    mul_nonneg (Real.rpow_nonneg hp.hm.le _) (mul_nonneg (by positivity) hp.hN)
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hs0]
  have : Real.exp (-K * v) * rp S ω v ^ (-w.α) ≤ m ^ (-w.α) := by
    have := mul_le_mul he hs hs0 zero_le_one; linarith
  have := mul_le_mul this hA (abs_nonneg _) (Real.rpow_nonneg hp.hm.le _)
  linarith

theorem abs_Q2_le {K : ℝ} (hK : 0 ≤ K) (ω : Ω) {v : ℝ} (hv0 : 0 ≤ v) (hvτ : v ≤ τ ω) :
    |w.Q2 K (rp S ω) (rp Lx ω) (rp Ly ω) v| ≤ w.CQ m N := by
  unfold Q2 CQ
  have he := exp_le_one hK hv0
  have hs := hp.rpow_le (α' := -w.α - 1) (by linarith [hα0 w]) ω v
  have hs0 := hp.rpow_nonneg' (-w.α - 1) ω v
  have hB := hp.abs_B_le ω hv0 hvτ
  have hM : 0 ≤ m ^ (-w.α) * ((1 + |w.g0| + w.η) * N) :=
    mul_nonneg (Real.rpow_nonneg hp.hm.le _) (mul_nonneg (by linarith [abs_nonneg w.g0, w.hη])
      hp.hN)
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hs0]
  have : Real.exp (-K * v) * rp S ω v ^ (-w.α - 1) ≤ m ^ (-w.α - 1) := by
    have := mul_le_mul he hs hs0 zero_le_one; linarith
  have := mul_le_mul this hB (abs_nonneg _) (Real.rpow_nonneg hp.hm.le _)
  linarith

theorem abs_q1_le {K : ℝ} (hK : 0 ≤ K) (ω : Ω) {v : ℝ} (hv0 : 0 ≤ v) (hvτ : v ≤ τ ω) :
    |w.q1 K (rp S ω) (fun v => σ v ω) (rp Lx ω) (rp Ly ω) (rp Lz ω) (fun v => ℓx v ω)
      (fun v => ℓy v ω) (fun v => ℓz v ω) v| ≤ w.Cq K m N * (1 + Gs σ μX ℓx ℓy ℓz ω v) := by
  unfold q1
  have he := exp_le_one hK hv0
  have hα := hα0 w
  have hs := hp.rpow_le (α' := -w.α) (by linarith) ω v
  have hs0 := hp.rpow_nonneg' (-w.α) ω v
  have hs' := hp.rpow_le (α' := -w.α - 1) (by linarith) ω v
  have hs'0 := hp.rpow_nonneg' (-w.α - 1) ω v
  have hA := hp.abs_A_le ω hv0 hvτ
  have key := abs_q_scalar (K := K) (β := w.α) (c := -w.α) (e := Real.exp (-K * v))
    (s := rp S ω v ^ (-w.α)) (s' := rp S ω v ^ (-w.α - 1)) (σ := σ v ω)
    (A := rp Lx ω v + w.g0 * rp Ly ω v + w.η * rp Lz ω v)
    (Z := ℓx v ω + w.g0 * ℓy v ω + w.η * ℓz v ω) hK (by rw [abs_neg, abs_of_pos hα])
    (Real.exp_pos _).le he hs0 hs hs'0 hs' hA
  have hZ : |ℓx v ω + w.g0 * ℓy v ω + w.η * ℓz v ω| ≤
      (1 + |w.g0| + w.η) * (1 + Gs σ μX ℓx ℓy ℓz ω v) := by
    have hη := w.hη
    have hG : |ℓx v ω| + |ℓy v ω| + |ℓz v ω| ≤ 1 + Gs σ μX ℓx ℓy ℓz ω v := by
      unfold Gs; linarith [abs_nonneg (σ v ω), abs_nonneg (μX v ω)]
    calc _ ≤ |ℓx v ω + w.g0 * ℓy v ω| + |w.η * ℓz v ω| := abs_add_le _ _
      _ ≤ |ℓx v ω| + |w.g0 * ℓy v ω| + |w.η * ℓz v ω| := by
          gcongr; exact abs_add_le _ _
      _ = |ℓx v ω| + |w.g0| * |ℓy v ω| + w.η * |ℓz v ω| := by
          rw [abs_mul, abs_mul, abs_of_pos hη]
      _ ≤ (1 + |w.g0| + w.η) * (|ℓx v ω| + |ℓy v ω| + |ℓz v ω|) := by
          nlinarith [abs_nonneg (ℓx v ω), abs_nonneg (ℓy v ω), abs_nonneg (ℓz v ω),
            abs_nonneg w.g0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  have hG1 : 1 ≤ 1 + Gs σ μX ℓx ℓy ℓz ω v := by linarith [Gs_nonneg σ μX ℓx ℓy ℓz ω v]
  have hσG : |σ v ω| ≤ 1 + Gs σ μX ℓx ℓy ℓz ω v := by
    unfold Gs; linarith [abs_nonneg (μX v ω), abs_nonneg (ℓx v ω), abs_nonneg (ℓy v ω),
      abs_nonneg (ℓz v ω)]
  have hm0 := Real.rpow_nonneg hp.hm.le (-w.α)
  have hm1 := Real.rpow_nonneg hp.hm.le (-w.α - 1)
  have hm2 := Real.rpow_nonneg hp.hm.le (-w.α - 1 - 1)
  have hAN : 0 ≤ (1 + |w.g0| + w.η) * N := mul_nonneg (by linarith [abs_nonneg w.g0, w.hη]) hp.hN
  have hBN : 0 ≤ (|w.f'| + |w.g'|) * N := mul_nonneg (by positivity) hp.hN
  set G := 1 + Gs σ μX ℓx ℓy ℓz ω v
  have t1 : K * m ^ (-w.α) * ((1 + |w.g0| + w.η) * N) ≤
      K * m ^ (-w.α) * ((1 + |w.g0| + w.η) * N) * G :=
    le_mul_of_one_le_right (by positivity) hG1
  have t2 : w.α * m ^ (-w.α - 1) * ((1 + |w.g0| + w.η) * N) * |σ v ω| ≤
      w.α * m ^ (-w.α - 1) * ((1 + |w.g0| + w.η) * N) * G :=
    mul_le_mul_of_nonneg_left hσG (by positivity)
  have t3 : m ^ (-w.α) * |ℓx v ω + w.g0 * ℓy v ω + w.η * ℓz v ω| ≤
      m ^ (-w.α) * ((1 + |w.g0| + w.η) * G) := mul_le_mul_of_nonneg_left hZ hm0
  have t4 : 0 ≤ (K * m ^ (-w.α - 1) * ((|w.f'| + |w.g'|) * N) +
      (w.α + 1) * m ^ (-w.α - 1 - 1) * ((|w.f'| + |w.g'|) * N) +
      m ^ (-w.α - 1) * (|w.f'| + |w.g'|)) * G := by
    have : 0 ≤ G := by linarith
    positivity
  unfold Cq
  linarith

theorem abs_q2_le {K : ℝ} (hK : 0 ≤ K) (ω : Ω) {v : ℝ} (hv0 : 0 ≤ v) (hvτ : v ≤ τ ω) :
    |w.q2 K (rp S ω) (fun v => σ v ω) (rp Lx ω) (rp Ly ω) (fun v => ℓx v ω)
      (fun v => ℓy v ω) v| ≤ w.Cq K m N * (1 + Gs σ μX ℓx ℓy ℓz ω v) := by
  unfold q2
  have he := exp_le_one hK hv0
  have hα := hα0 w
  have hs := hp.rpow_le (α' := -w.α - 1) (by linarith) ω v
  have hs0 := hp.rpow_nonneg' (-w.α - 1) ω v
  have hs' := hp.rpow_le (α' := -w.α - 1 - 1) (by linarith) ω v
  have hs'0 := hp.rpow_nonneg' (-w.α - 1 - 1) ω v
  have hB := hp.abs_B_le ω hv0 hvτ
  have key := abs_q_scalar (K := K) (β := w.α + 1) (c := -w.α - 1) (e := Real.exp (-K * v))
    (s := rp S ω v ^ (-w.α - 1)) (s' := rp S ω v ^ (-w.α - 1 - 1)) (σ := σ v ω)
    (A := w.f' * rp Lx ω v + w.g' * rp Ly ω v)
    (Z := w.f' * ℓx v ω + w.g' * ℓy v ω) hK
    (by rw [show -w.α - 1 = -(w.α + 1) by ring, abs_neg, abs_of_pos (by linarith)])
    (Real.exp_pos _).le he hs0 hs hs'0 hs' hB
  have hG1 : 1 ≤ 1 + Gs σ μX ℓx ℓy ℓz ω v := by linarith [Gs_nonneg σ μX ℓx ℓy ℓz ω v]
  have hσG : |σ v ω| ≤ 1 + Gs σ μX ℓx ℓy ℓz ω v := by
    unfold Gs; linarith [abs_nonneg (μX v ω), abs_nonneg (ℓx v ω), abs_nonneg (ℓy v ω),
      abs_nonneg (ℓz v ω)]
  have hZ : |w.f' * ℓx v ω + w.g' * ℓy v ω| ≤ (|w.f'| + |w.g'|) * (1 + Gs σ μX ℓx ℓy ℓz ω v) := by
    have hG : |ℓx v ω| + |ℓy v ω| ≤ 1 + Gs σ μX ℓx ℓy ℓz ω v := by
      unfold Gs; linarith [abs_nonneg (σ v ω), abs_nonneg (μX v ω), abs_nonneg (ℓz v ω)]
    calc _ ≤ |w.f'| * |ℓx v ω| + |w.g'| * |ℓy v ω| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ (|w.f'| + |w.g'|) * (|ℓx v ω| + |ℓy v ω|) := by
          nlinarith [abs_nonneg (ℓx v ω), abs_nonneg (ℓy v ω), abs_nonneg w.f', abs_nonneg w.g']
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  have hm0 := Real.rpow_nonneg hp.hm.le (-w.α)
  have hm1 := Real.rpow_nonneg hp.hm.le (-w.α - 1)
  have hm2 := Real.rpow_nonneg hp.hm.le (-w.α - 1 - 1)
  have hAN : 0 ≤ (1 + |w.g0| + w.η) * N := mul_nonneg (by linarith [abs_nonneg w.g0, w.hη]) hp.hN
  have hBN : 0 ≤ (|w.f'| + |w.g'|) * N := mul_nonneg (by positivity) hp.hN
  set G := 1 + Gs σ μX ℓx ℓy ℓz ω v
  have t1 : K * m ^ (-w.α - 1) * ((|w.f'| + |w.g'|) * N) ≤
      K * m ^ (-w.α - 1) * ((|w.f'| + |w.g'|) * N) * G :=
    le_mul_of_one_le_right (by positivity) hG1
  have t2 : (w.α + 1) * m ^ (-w.α - 1 - 1) * ((|w.f'| + |w.g'|) * N) * |σ v ω| ≤
      (w.α + 1) * m ^ (-w.α - 1 - 1) * ((|w.f'| + |w.g'|) * N) * G :=
    mul_le_mul_of_nonneg_left hσG (by positivity)
  have t3 : m ^ (-w.α - 1) * |w.f' * ℓx v ω + w.g' * ℓy v ω| ≤
      m ^ (-w.α - 1) * ((|w.f'| + |w.g'|) * G) := mul_le_mul_of_nonneg_left hZ hm1
  have t4 : 0 ≤ (K * m ^ (-w.α) * ((1 + |w.g0| + w.η) * N) +
      w.α * m ^ (-w.α - 1) * ((1 + |w.g0| + w.η) * N) +
      m ^ (-w.α) * (1 + |w.g0| + w.η)) * G := by
    have : 0 ≤ G := by linarith
    have : 0 ≤ 1 + |w.g0| + w.η := by linarith [abs_nonneg w.g0, w.hη]
    positivity
  unfold Cq
  linarith

end PairData

end Wts

end IGBlueprint.Lib.StrongW
