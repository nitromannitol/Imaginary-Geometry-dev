import IGBlueprint.Lib.N9_4EndsGen
import IGBlueprint.Lib.N9_4Base
import IGBlueprint.Lib.N2_6Moment
import IGBlueprint.Lib.N2_6Core
import InteractingSLE.Spec.Supplement.LPProbReflect

/-!
# Node 9.4: two terminal totals at most `-2`

The sum of the test function of node 2.6 and of its mirror image, weighted by powers of the
starting position, is a supermartingale after adding a small multiple of the logarithm of the
gap between the two outer force processes.  So the expected logarithm of the gap is bounded up
to the localizing times.  On an infinite lifetime without a collision with an outer force
process the gap grows like the square root of time, which is impossible.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Finset
open scoped NNReal ENNReal Classical
open InteractingSLE.Ito (itoGen)

namespace IGBlueprint.Lib.N9_4

open IGBlueprint IGBlueprint.Lib.N2_6

variable {nL nR : ℕ}

/-! ### The mirrored data -/

/-- The data seen from the left. -/
def swapD (D : ObsData nL nR) : ObsData nR nL :=
  ⟨D.q, D.p, D.η, D.θ, D.k, D.l, D.ρ, D.jM, D.iP⟩

variable (D : ObsData nL nR)

theorem oW_swap (z : Co nL nR × ℝ) : oW (swapD D) (mir nL nR z) = -(oW D z) := by
  show -z.1.1 + Real.sqrt D.q * -z.2 = -(z.1.1 + Real.sqrt D.q * z.2)
  ring

theorem oP_swap (z : Co nL nR × ℝ) : oP (swapD D) (mir nL nR z) = -(oM D z) := rfl

theorem oM_swap (z : Co nL nR × ℝ) : oM (swapD D) (mir nL nR z) = -(oP D z) := rfl

theorem oG_swap (z : Co nL nR × ℝ) : oG (swapD D) (mir nL nR z) = oG D z := by
  unfold oG
  rw [oP_swap, oM_swap]
  ring

theorem oN_swap (z : Co nL nR × ℝ) : oN (swapD D) (mir nL nR z) = oW D z - oM D z := by
  unfold oN
  rw [oP_swap, oW_swap]
  ring

theorem lam_mir (z : Co nL nR × ℝ) :
    mirCo nL nR (N2_6.lam D z) = N2_6.lam (swapD D) (mir nL nR z) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · show -(∑ j, D.l j / (oW D z - z.1.2.1 j) + ∑ i, D.ρ i / (oW D z - z.1.2.2 i)) =
      ∑ i, D.ρ i / (oW (swapD D) (mir nL nR z) - (-z.1.2.2 i)) +
        ∑ j, D.l j / (oW (swapD D) (mir nL nR z) - (-z.1.2.1 j))
    rw [oW_swap, neg_add, add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← div_neg]
      congr 1
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← div_neg]
      congr 1
      ring
  · show -(2 / (z.1.2.2 i - oW D z)) = 2 / (-z.1.2.2 i - oW (swapD D) (mir nL nR z))
    rw [oW_swap, ← div_neg]
    congr 1
    ring
  · show -(2 / (z.1.2.1 j - oW D z)) = 2 / (-z.1.2.1 j - oW (swapD D) (mir nL nR z))
    rw [oW_swap, ← div_neg]
    congr 1
    ring

/-! ### The region, the gauge and the sum -/

/-- The region where both observables are smooth. -/
def reg : Set (Co nL nR × ℝ) := obsRegion D ∩ mir nL nR ⁻¹' obsRegion (swapD D)

/-- Minus the smaller of the two ratios. -/
def gg (z : Co nL nR × ℝ) : ℝ := max (gauge D z) (gauge (swapD D) (mir nL nR z))

/-- The two-sided observable. -/
def phi (c₁ c₂ : ℝ) (z : Co nL nR × ℝ) : ℝ :=
  c₁ * obs D z + c₂ * obs (swapD D) (mir nL nR z)

theorem isOpen_reg : IsOpen (reg D) :=
  (isOpen_obsRegion D).inter ((isOpen_obsRegion (swapD D)).preimage (mir nL nR).continuous)

theorem continuousOn_gg : ContinuousOn (gg D) (reg D) := by
  have h1 : ContinuousOn (gauge D) (reg D) := (continuousOn_gauge D).mono inter_subset_left
  have h2 : ContinuousOn (fun z => gauge (swapD D) (mir nL nR z)) (reg D) :=
    (continuousOn_gauge (swapD D)).comp (mir nL nR).continuous.continuousOn fun _ hz => hz.2
  exact h1.sup h2

theorem compl_reg_nonempty : (reg D)ᶜ.Nonempty :=
  (compl_obsRegion_nonempty D).mono (compl_subset_compl.2 inter_subset_left)

theorem contDiffOn_one (hθ : 0 < D.θ) : ContDiffOn ℝ 3 (obs D) (reg D) :=
  (contDiffOn_obs D hθ).mono inter_subset_left

theorem contDiffOn_two (hθ : 0 < D.θ) :
    ContDiffOn ℝ 3 (obs (swapD D) ∘ mir nL nR) (reg D) :=
  (contDiffOn_obs (swapD D) hθ).comp (mir nL nR).contDiff.contDiffOn fun _ hz => hz.2

theorem contDiffOn_phi (hθ : 0 < D.θ) (c₁ c₂ : ℝ) : ContDiffOn ℝ 3 (phi D c₁ c₂) (reg D) :=
  (contDiffOn_const.mul (contDiffOn_one D hθ)).add (contDiffOn_const.mul (contDiffOn_two D hθ))

theorem measurable_phi (c₁ c₂ : ℝ) : Measurable (phi D c₁ c₂) :=
  ((measurable_obs D).const_mul c₁).add
    (((measurable_obs (swapD D)).comp (mir nL nR).continuous.measurable).const_mul c₂)

/-! ### The drift -/

/-- The first weight. -/
def cc₁ (p a b : ℝ) : ℝ := ((a + (1 - p) / 2) / (a + b + 2 * ((1 - p) / 2))) ^ (1 - p)

/-- The second weight. -/
def cc₂ (p a b : ℝ) : ℝ := (1 - (a + (1 - p) / 2) / (a + b + 2 * ((1 - p) / 2))) ^ (1 - p)

theorem weights_pos {p a b : ℝ} (hp1 : p < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < cc₁ p a b ∧ 0 < cc₂ p a b := by
  have hden : 0 < a + b + 2 * ((1 - p) / 2) := by linarith
  have h1 : 0 < (a + (1 - p) / 2) / (a + b + 2 * ((1 - p) / 2)) :=
    div_pos (by linarith) hden
  have h2 : (a + (1 - p) / 2) / (a + b + 2 * ((1 - p) / 2)) < 1 := by
    rw [div_lt_one hden]
    linarith
  exact ⟨Real.rpow_pos_of_pos h1 _, Real.rpow_pos_of_pos (by linarith) _⟩

/-- The parameters needed for the drift to be nonpositive. -/
structure Params (D : ObsData nL nR) : Prop where
  hq : 0 < D.q
  hp : 0 < D.p
  hp1 : D.p < 1
  hη : 0 < D.η
  hη1 : D.η ≤ 1
  hθ : 0 < D.θ
  hk : D.k = D.q * D.p * ((1 - D.p) / 2) / 8
  hρ : 2 + ∑ i, D.ρ i ≤ 0
  hl : 2 + ∑ j, D.l j ≤ 0
  hJ : 0 < nL
  hI : 0 < nR
  hθl : ∀ j, 4 * |D.l j| * (nL : ℝ) ≤ D.θ * (D.q * ((1 - D.p) / 2))
  hθρ : ∀ i, 4 * |D.ρ i| * (nR : ℝ) ≤ D.θ * (D.q * ((1 - D.p) / 2))

/-- The first exponent ratio. -/
def aa : ℝ := -(2 * (2 + ∑ i, D.ρ i) / D.q)

/-- The second exponent ratio. -/
def bb : ℝ := -(2 * (2 + ∑ j, D.l j) / D.q)

variable {D}

theorem Params.aa_nonneg (h : Params D) : 0 ≤ aa D :=
  neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [h.hρ]) h.hq.le)

theorem Params.bb_nonneg (h : Params D) : 0 ≤ bb D :=
  neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [h.hl]) h.hq.le)

theorem Params.k_pos (h : Params D) : 0 < D.k := by
  rw [h.hk]
  have h1 : 0 < (1 - D.p) / 2 := by linarith [h.hp1]
  exact div_pos (mul_pos (mul_pos h.hq h.hp) h1) (by norm_num)

theorem itoGen_phi_le (h : Params D) {z : Co nL nR × ℝ} (hz : z ∈ reg D)
    (hηx : D.η ≤ oN D z / oG D z) (hηy : D.η ≤ (oW D z - oM D z) / oG D z)
    (hMW : oM D z < oW D z) (hWP : oW D z < oP D z)
    (hR : ∀ i, oW D z < z.1.2.2 i ∧ z.1.2.2 i ≤ oP D z)
    (hL : ∀ j, z.1.2.1 j < oW D z ∧ oM D z ≤ z.1.2.1 j) :
    itoGen (phi D (cc₁ D.p (aa D) (bb D)) (cc₂ D.p (aa D) (bb D))) z (N2_6.lam D z) ≤ 0 := by
  set c₁ := cc₁ D.p (aa D) (bb D) with hc₁def
  set c₂ := cc₂ D.p (aa D) (bb D) with hc₂def
  set s := (1 - D.p) / 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; linarith [h.hp1]
  obtain ⟨hc₁, hc₂⟩ := weights_pos (p := D.p) h.hp1 h.aa_nonneg h.bb_nonneg
  rw [← hc₁def] at hc₁
  rw [← hc₂def] at hc₂
  set N := oN D z with hNdef
  set M := oW D z - oM D z with hMdef
  set G := oG D z with hGdef
  have hN : 0 < N := hz.1.2.1
  have hG : 0 < G := hz.1.1
  have hM : 0 < M := sub_pos.2 hMW
  have hGNM : G = N + M := by
    rw [hGdef, hNdef, hMdef]
    unfold oG oN
    ring
  set x := N / G with hxdef
  have hx0 : 0 < x := div_pos hN hG
  have hx1 : x < 1 := by rw [hxdef, div_lt_one hG]; linarith
  have h1x : M / G = 1 - x := by
    rw [hxdef, eq_sub_iff_add_eq, ← add_div, add_comm, ← hGNM, div_self hG.ne']
  have hsplit : itoGen (phi D c₁ c₂) z (N2_6.lam D z) =
      c₁ * itoGen (obs D) z (N2_6.lam D z) +
        c₂ * itoGen (obs (swapD D)) (mir nL nR z) (N2_6.lam (swapD D) (mir nL nR z)) := by
    have e : phi D c₁ c₂ = fun x => c₁ * obs D x + c₂ * (obs (swapD D) ∘ mir nL nR) x := rfl
    rw [e, itoGen_lin (isOpen_reg D) (contDiffOn_one D h.hθ) (contDiffOn_two D h.hθ) c₁ c₂ hz,
      itoGen_comp_mir, lam_mir]
  have hB1 := itoGen_obs_le_main D (m := s) h.hq h.hp h.hp1.le h.hη h.hθ hs h.hJ h.hθl hz.1 hMW
    hηx hR hL
  have hB2 := itoGen_obs_le_main (swapD D) (m := s) h.hq h.hp h.hp1.le h.hη h.hθ hs h.hI h.hθρ
    (z := mir nL nR z) hz.2 (by rw [oM_swap, oW_swap]; linarith)
    (by rw [oN_swap, oG_swap]; exact hηy)
    (fun i => by
      rw [oW_swap, oP_swap]
      exact ⟨neg_lt_neg (hL i).1, neg_le_neg (hL i).2⟩)
    (fun j => by
      rw [oW_swap, oM_swap]
      exact ⟨neg_lt_neg (hR j).1, neg_le_neg (hR j).2⟩)
  have eWM : oW (swapD D) (mir nL nR z) - oM (swapD D) (mir nL nR z) = N := by
    rw [oW_swap, oM_swap, hNdef]
    unfold oN
    ring
  have hD2 : mainDrift (swapD D) (mir nL nR z) =
      D.p * (1 - x) ^ (D.p - 1) * (((2 + ∑ j, D.l j) / M - (2 + ∑ i, D.ρ i) / N) / G) +
        D.q / 2 * (D.p * (D.p - 1) * (1 - x) ^ (D.p - 2)) / G ^ 2 := by
    unfold mainDrift
    rw [eWM, oN_swap, oG_swap, ← hMdef, ← hGdef, h1x]
    rfl
  have hD1 : mainDrift D z =
      D.p * x ^ (D.p - 1) * (((2 + ∑ i, D.ρ i) / N - (2 + ∑ j, D.l j) / M) / G) +
        D.q / 2 * (D.p * (D.p - 1) * x ^ (D.p - 2)) / G ^ 2 := rfl
  rw [← hNdef, ← hGdef, ← hMdef, ← hxdef, hD1] at hB1
  rw [eWM, oN_swap, oG_swap, ← hMdef, ← hGdef, h1x, hD2] at hB2
  have eq1 : (swapD D).q = D.q := rfl
  have eq2 : (swapD D).p = D.p := rfl
  have eq3 : (swapD D).k = D.k := rfl
  rw [eq1, eq2, eq3, mul_comm M N] at hB2
  have ea : -(D.q * aa D / 2) = 2 + ∑ i, D.ρ i := by
    unfold aa
    have := h.hq.ne'
    field_simp
  have eb : -(D.q * bb D / 2) = 2 + ∑ j, D.l j := by
    unfold bb
    have := h.hq.ne'
    field_simp
  have htwo : c₁ * (D.p * x ^ (D.p - 1) * ((-(D.q * aa D / 2) / N - -(D.q * bb D / 2) / M) / G) +
          D.q / 2 * (D.p * (D.p - 1) * x ^ (D.p - 2)) / G ^ 2) +
        c₂ * (D.p * (1 - x) ^ (D.p - 1) *
            ((-(D.q * bb D / 2) / M - -(D.q * aa D / 2) / N) / G) +
          D.q / 2 * (D.p * (D.p - 1) * (1 - x) ^ (D.p - 2)) / G ^ 2) ≤
      -(D.q * D.p * s / (2 * (N * M))) * (c₁ * x ^ (D.p - 1) + c₂ * (1 - x) ^ (D.p - 1)) :=
    two_sided_sign h.hq h.hp h.hp1 h.aa_nonneg h.bb_nonneg hx0 hx1 hN hM hGNM hxdef
  rw [ea, eb] at htwo
  set X1 := x ^ (D.p - 1) with hX1
  set X2 := (1 - x) ^ (D.p - 1) with hX2
  have h1X1 : 1 ≤ X1 :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1.le (by linarith [h.hp1])
  have h1X2 : 1 ≤ X2 :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith [h.hp1])
  have hfin : -(D.q * D.p * s / (2 * (N * M))) * (c₁ * X1 + c₂ * X2) +
      c₁ * (D.q * D.p / 4 * X1 * s / (N * M) + D.k * (2 / (N * M))) +
      c₂ * (D.q * D.p / 4 * X2 * s / (N * M) + D.k * (2 / (N * M))) ≤ 0 := by
    have hNM : 0 < N * M := mul_pos hN hM
    have e : -(D.q * D.p * s / (2 * (N * M))) * (c₁ * X1 + c₂ * X2) +
        c₁ * (D.q * D.p / 4 * X1 * s / (N * M) + D.k * (2 / (N * M))) +
        c₂ * (D.q * D.p / 4 * X2 * s / (N * M) + D.k * (2 / (N * M))) =
        D.q * D.p * s / (4 * (N * M)) * ((c₁ + c₂) - (c₁ * X1 + c₂ * X2)) := by
      rw [h.hk, ← hsdef]
      have := hN.ne'
      have := hM.ne'
      field_simp
      ring
    rw [e]
    have h2 : (c₁ + c₂) - (c₁ * X1 + c₂ * X2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left h1X1 hc₁.le, mul_le_mul_of_nonneg_left h1X2 hc₂.le]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg (mul_nonneg h.hq.le h.hp.le) hs.le) (by positivity)) h2
  rw [hsplit]
  have h1 := mul_le_mul_of_nonneg_left hB1 hc₁.le
  have h2 := mul_le_mul_of_nonneg_left hB2 hc₂.le
  linarith

/-! ### The observable controls the logarithm of the gap -/

variable (D) in
/-- The additive constant of one side. -/
def sideC : ℝ := 1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ)

theorem clock_two (h : Params D) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {z₀ z : Co nL nR × ℝ} (hG0 : 0 < oG D z₀) (hW0 : oM D z₀ ≤ oW D z₀ ∧ oW D z₀ ≤ oP D z₀)
    (hR0 : ∀ i, oM D z₀ ≤ z₀.1.2.2 i ∧ z₀.1.2.2 i ≤ oP D z₀)
    (hL0 : ∀ j, oM D z₀ ≤ z₀.1.2.1 j ∧ z₀.1.2.1 j ≤ oP D z₀)
    (hz : z ∈ reg D) (hL : ∀ j, oM D z ≤ z.1.2.1 j) (hR : ∀ i, z.1.2.2 i ≤ oP D z) :
    (c₁ + c₂) * D.k * (Real.log (oG D z) - Real.log (oG D z₀)) ≤
      phi D c₁ c₂ z - phi D c₁ c₂ z₀ + (c₁ * sideC D + c₂ * sideC (swapD D)) := by
  have hG : oG D z₀ = oP D z₀ - oM D z₀ := rfl
  have hN : oN D z₀ = oP D z₀ - oW D z₀ := rfl
  have h1 := clock_le_obs D (z₀ := z₀) (z := z) h.hp h.hη.le h.hη1 h.hθ hG0
    (by linarith [hW0.2]) (by linarith [hW0.1])
    (fun i => ⟨by linarith [(hR0 i).2], by linarith [(hR0 i).1]⟩) (fun j => (hL0 j).2) hz.1 hL
  have h2 := clock_le_obs (swapD D) (z₀ := mir nL nR z₀) (z := mir nL nR z) h.hp h.hη.le h.hη1
    h.hθ (by rw [oG_swap]; exact hG0) (by rw [oN_swap]; linarith [hW0.1])
    (by rw [oN_swap, oG_swap]; linarith [hW0.2])
    (fun i => by
      rw [oP_swap, oG_swap]
      show 0 ≤ -oM D z₀ - -z₀.1.2.1 i ∧ -oM D z₀ - -z₀.1.2.1 i ≤ oG D z₀
      exact ⟨by linarith [(hL0 i).1], by linarith [(hL0 i).2]⟩)
    (fun j => by
      rw [oP_swap]
      exact neg_le_neg (hR0 j).1)
    hz.2 (fun j => by
      rw [oM_swap]
      exact neg_le_neg (hR j))
  rw [oG_swap, oG_swap] at h2
  have eq3 : (swapD D).k = D.k := rfl
  rw [eq3] at h2
  have a1 := mul_le_mul_of_nonneg_left h1 hc₁
  have a2 := mul_le_mul_of_nonneg_left h2 hc₂
  unfold phi sideC
  linarith

/-! ### The localizing time -/

section Stop

variable {Ω : Type*} (S : Proc Ω nL nR) (D) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (ε : ℝ) (n : ℕ)

/-- The localizing time. -/
def tau (ω : Ω) : ℝ≥0 :=
  min (InteractingSLE.Zhan.locStop G (S.Lam G (T n)) (S.Bg G) (reg D) (gg D) (-ε) n ω) (T n ω)

/-- The state at the localizing time. -/
def Zt (ω : Ω) : Co nL nR × ℝ :=
  (S.Lam G (T n) (tau D S G T ε n ω) ω, S.Bg G (tau D S G T ε n ω) ω)

/-- The starting state. -/
def z₀ : Co nL nR × ℝ := (((0 : ℝ), S.xL, S.xR), 0)

variable {D S G T ε n}

theorem tau_le_T (ω : Ω) : tau D S G T ε n ω ≤ T n ω := min_le_right _ _

theorem tau_le_n (ω : Ω) : tau D S G T ε n ω ≤ n :=
  (min_le_left _ _).trans (InteractingSLE.Zhan.locStop_le ω)

theorem tau_of_not {ω : Ω} (hω : ω ∉ G) : tau D S G T ε n ω = 0 := by
  simp only [tau, InteractingSLE.Zhan.locStop, hω, ↓reduceIte]
  exact min_eq_left zero_le

theorem isStoppingTime_tau {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t))
    (hT : IsStoppingTime 𝓖 fun ω => (T n ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (tau D S G T ε n ω : WithTop ℝ≥0) := by
  have hloc := InteractingSLE.Zhan.isStoppingTime_locStop (L := -ε) (n := n) hB
    (Proc.continuous_Bg hG) (continuousOn_gg D) hΛm (Proc.continuous_Lam hG n) hGm
  simp only [tau, WithTop.coe_min]
  exact hloc.min hT

theorem mem_keepSet_of_le_tau (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : z₀ S ∉ InteractingSLE.Zhan.exitSet (reg D) (gg D) (-ε) n)
    {ω : Ω} {t : ℝ≥0} (ht : t ≤ tau D S G T ε n ω) :
    (S.Lam G (T n) t ω, S.Bg G t ω) ∈ InteractingSLE.Zhan.keepSet (reg D) (gg D) (-ε) n :=
  InteractingSLE.Zhan.pathX_mem_keepSet (Proc.continuous_Bg hG) (continuousOn_gg D)
    (Proc.continuous_Lam hG n) (Proc.Lam_zero hq hG n) (Proc.Bg_zero hq hG) hX0
    (ht.trans (min_le_left _ _))

/-- The drift is nonpositive for almost every time up to `tau`. -/
theorem ae_drift_tau (hP : Params D) (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : z₀ S ∉ InteractingSLE.Zhan.exitSet (reg D) (gg D) (-ε) n)
    (hDq : D.q = S.q) (hDl : D.l = S.ρL) (hDρ : D.ρ = S.ρR) (hDη : D.η = ε)
    (hiP : ∀ i, i ≤ D.iP) (hjM : ∀ j, j ≤ D.jM) (ω : Ω) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (tau D S G T ε n ω))),
      itoGen (phi D (cc₁ D.p (aa D) (bb D)) (cc₂ D.p (aa D) (bb D)))
        (S.Lam G (T n) s.toNNReal ω, S.Bg G s.toNNReal ω) (S.lamG G s ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · rw [tau_of_not hω]
    have h0 : volume (Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ)) = 0 := by simp
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs h
    exact absurd h hs
  obtain ⟨hpath, -, hTm⟩ := hG ω hω
  obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -, -, -, -, -, hcolL, hcolR, -⟩ := hpath
  have hnull : ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
      (∀ j, S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω) ∧
        ∀ i, S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := by
    have hL : ∀ j, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω := fun j => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolL j)
      simp only [mem_setOf_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    have hR : ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := fun i => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolR i)
      simp only [mem_setOf_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with s h1 h2 h0 hζ
    exact ⟨fun j => h1 j h0 hζ, fun i => h2 i h0 hζ⟩
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hnull] with s hs hsI
  set t := s.toNNReal with htdef
  have hts : t ≤ tau D S G T ε n ω := Real.toNNReal_le_iff_le_coe.2 hsI.2
  have htT : t ≤ T n ω := hts.trans (tau_le_T ω)
  have htζ : (t : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 htT) (hTm n)
  have hs' := hs hsI.1 htζ
  have hkeep := mem_keepSet_of_le_tau (D := D) hq hG hX0 hts
  have hU : (S.Lam G (T n) t ω, S.Bg G t ω) ∈ reg D :=
    InteractingSLE.Zhan.mem_of_one_div_le_infDist hkeep.1
  have hWz : oW D (S.Lam G (T n) t ω, S.Bg G t ω) = S.W t ω := by
    rw [Proc.Lam_of_le hω htT]
    simp only [oW, Proc.cof, Proc.Bg, hω, ↓reduceIte, hDq, sub_add_cancel]
  have eR : ∀ i, (S.Lam G (T n) t ω).2.2 i = S.VR i t ω := fun i => by
    rw [Proc.Lam_of_le hω htT]; rfl
  have eL : ∀ j, (S.Lam G (T n) t ω).2.1 j = S.VL j t ω := fun j => by
    rw [Proc.Lam_of_le hω htT]; rfl
  have hlam : S.lamG G s ω = N2_6.lam D (S.Lam G (T n) t ω, S.Bg G t ω) := by
    simp only [Proc.lamG, hω, ↓reduceIte, N2_6.lam, Proc.lamc]
    simp only [← htdef, hWz, eR, eL, hDl, hDρ]
  have eM : oM D (S.Lam G (T n) t ω, S.Bg G t ω) = S.VL D.jM t ω := eL D.jM
  have eP : oP D (S.Lam G (T n) t ω, S.Bg G t ω) = S.VR D.iP t ω := eR D.iP
  have hMW : oM D (S.Lam G (T n) t ω, S.Bg G t ω) < oW D (S.Lam G (T n) t ω, S.Bg G t ω) := by
    rw [eM, hWz]
    exact lt_of_le_of_ne (hLw t htζ D.jM) (Ne.symm (hs'.1 D.jM))
  have hWP : oW D (S.Lam G (T n) t ω, S.Bg G t ω) < oP D (S.Lam G (T n) t ω, S.Bg G t ω) := by
    rw [eP, hWz]
    exact lt_of_le_of_ne (hwR t htζ D.iP) (hs'.2 D.iP)
  have hg := hkeep.2.2
  simp only [gg, max_le_iff] at hg
  have hg1 : -(oN D (S.Lam G (T n) t ω, S.Bg G t ω) /
      oG D (S.Lam G (T n) t ω, S.Bg G t ω)) ≤ -ε := hg.1
  have hg2 : -(oN (swapD D) (mir nL nR (S.Lam G (T n) t ω, S.Bg G t ω)) /
      oG (swapD D) (mir nL nR (S.Lam G (T n) t ω, S.Bg G t ω))) ≤ -ε := hg.2
  rw [oN_swap, oG_swap] at hg2
  have hηx : D.η ≤ oN D (S.Lam G (T n) t ω, S.Bg G t ω) /
      oG D (S.Lam G (T n) t ω, S.Bg G t ω) := by
    rw [hDη]
    linarith [hg1]
  have hηy : D.η ≤ (oW D (S.Lam G (T n) t ω, S.Bg G t ω) -
      oM D (S.Lam G (T n) t ω, S.Bg G t ω)) / oG D (S.Lam G (T n) t ω, S.Bg G t ω) := by
    rw [hDη]
    linarith [hg2]
  have hR : ∀ i, oW D (S.Lam G (T n) t ω, S.Bg G t ω) < (S.Lam G (T n) t ω, S.Bg G t ω).1.2.2 i ∧
      (S.Lam G (T n) t ω, S.Bg G t ω).1.2.2 i ≤ oP D (S.Lam G (T n) t ω, S.Bg G t ω) := by
    intro i
    show _ < (S.Lam G (T n) t ω).2.2 i ∧ (S.Lam G (T n) t ω).2.2 i ≤ _
    rw [eR, eP, hWz]
    exact ⟨lt_of_le_of_ne (hwR t htζ i) (hs'.2 i), hmono t htζ (hiP i)⟩
  have hL : ∀ j, (S.Lam G (T n) t ω, S.Bg G t ω).1.2.1 j < oW D (S.Lam G (T n) t ω, S.Bg G t ω) ∧
      oM D (S.Lam G (T n) t ω, S.Bg G t ω) ≤ (S.Lam G (T n) t ω, S.Bg G t ω).1.2.1 j := by
    intro j
    show (S.Lam G (T n) t ω).2.1 j < _ ∧ _ ≤ (S.Lam G (T n) t ω).2.1 j
    rw [eL, eM, hWz]
    exact ⟨lt_of_le_of_ne (hLw t htζ j) (Ne.symm (hs'.1 j)), hanti t htζ (hjM j)⟩
  rw [hlam]
  exact itoGen_phi_le hP hU hηx hηy hMW hWP hR hL

/-- **The first moment of the logarithm of the gap** at the localizing time. -/
theorem lintegral_two {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 mΩ} (hPD : Params D)
    (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0))
    (hX0 : z₀ S ∉ InteractingSLE.Zhan.exitSet (reg D) (gg D) (-ε) n)
    (hxR : ∀ i, 0 ≤ S.xR i ∧ S.xR i ≤ S.xR D.iP) (hxL : ∀ j, S.xL D.jM ≤ S.xL j ∧ S.xL j ≤ 0)
    (hDq : D.q = S.q) (hDl : D.l = S.ρL) (hDρ : D.ρ = S.ρR) (hDη : D.η = ε)
    (hiP : ∀ i, i ≤ D.iP) (hjM : ∀ j, j ≤ D.jM) :
    AEMeasurable (fun ω => Real.log (oG D (Zt D S G T ε n ω)) - Real.log (oG D (z₀ S))) P ∧
    ∫⁻ ω, ENNReal.ofReal (Real.log (oG D (Zt D S G T ε n ω)) - Real.log (oG D (z₀ S))) ∂P ≤
      ENNReal.ofReal ((cc₁ D.p (aa D) (bb D) * sideC D +
          cc₂ D.p (aa D) (bb D) * sideC (swapD D)) /
        ((cc₁ D.p (aa D) (bb D) + cc₂ D.p (aa D) (bb D)) * D.k)) := by
  set c₁ := cc₁ D.p (aa D) (bb D) with hc₁def
  set c₂ := cc₂ D.p (aa D) (bb D) with hc₂def
  obtain ⟨hc₁, hc₂⟩ := weights_pos (p := D.p) hPD.hp1 hPD.aa_nonneg hPD.bb_nonneg
  rw [← hc₁def] at hc₁
  rw [← hc₂def] at hc₂
  have hck : 0 < (c₁ + c₂) * D.k := mul_pos (add_pos hc₁ hc₂) hPD.k_pos
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    Proc.measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hBgm : ∀ t, Measurable[𝓖 t] (S.Bg G t) := fun t => hBg.2.1 t
  have hσ : IsStoppingTime 𝓖 fun ω => (tau D S G T ε n ω : WithTop ℝ≥0) :=
    isStoppingTime_tau hBg hG hGm hΛm (hT n)
  have hZm : Measurable (Zt D S G T ε n) := by
    have hK : ∀ s, Measurable[𝓖 s] fun ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ) :=
      fun s => (hΛm s).prodMk (hBgm s)
    have h := InteractingSLE.Ito.measurable_stopped_of_agree
      (X := fun s ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ)) hσ hK MeasurableSet.univ 0
      (fun _ _ _ _ => rfl)
      (fun ω _ => ((Proc.continuous_Lam hG n ω).prodMk
        (Proc.continuous_Bg hG ω)).continuousOn) n
    convert h.mono (𝓖.le n) le_rfl using 1
    funext ω
    simp only [Zt, mem_univ, ↓reduceIte, min_eq_right (tau_le_n (D := D) (S := S) (G := G)
      (T := T) (ε := ε) (n := n) ω)]
  have hphim : Measurable fun ω => phi D c₁ c₂ (Zt D S G T ε n ω) :=
    (measurable_phi D c₁ c₂).comp hZm
  have hOS := integral_stopped_le_of_drift (P := P) (𝓖 := 𝓖) (B := S.Bg G) (U := reg D)
    (Φ := phi D c₁ c₂) (Kc := InteractingSLE.Zhan.keepSet (reg D) (gg D) (-ε) n)
    (σ := fun ω => tau D S G T ε n ω) (N := (n : ℝ≥0)) (Λ := S.Lam G (T n)) (lam := S.lamG G)
    (z₀ := z₀ S)
    hBg (Proc.continuous_Bg hG) (isOpen_reg D) (contDiffOn_phi D hPD.hθ c₁ c₂)
    (InteractingSLE.Zhan.isCompact_keepSet (continuousOn_gg D))
    InteractingSLE.Zhan.keepSet_subset hσ (fun ω => tau_le_n ω)
    (Proc.measurable_Lam_stopped hG hσ n hΛm)
    (fun ω => Proc.intervalIntegrable_lamG hG n ω (tau_le_T ω))
    (fun ω t ht => Proc.Lam_eq hq hG n ω t (ht.trans (tau_le_T ω)))
    (fun ω => Proc.integral_norm_lamG_of_bound (n := n) hG ω _ (tau_le_T ω)
      (fun h => tau_of_not h) (mem_keepSet_of_le_tau (D := D) hq hG hX0 (ω := ω) le_rfl).2.1)
    (fun ω t ht => mem_keepSet_of_le_tau hq hG hX0 ht)
    (fun ω => Prod.ext (Proc.Lam_zero hq hG n ω) (Proc.Bg_zero hq hG ω))
    (ae_drift_tau hPD hq hG hX0 hDq hDl hDρ hDη hiP hjM)
    hphim
  have hOS' : ∫ ω, phi D c₁ c₂ (Zt D S G T ε n ω) ∂P ≤ phi D c₁ c₂ (z₀ S) := hOS
  obtain ⟨Cb, hCb⟩ := (InteractingSLE.Zhan.isCompact_keepSet (L := -ε) (n := n)
    (continuousOn_gg D)).exists_bound_of_continuousOn
    ((contDiffOn_phi D hPD.hθ c₁ c₂).continuousOn.mono InteractingSLE.Zhan.keepSet_subset)
  have hphiInt : Integrable (fun ω => phi D c₁ c₂ (Zt D S G T ε n ω)) P :=
    Integrable.of_bound hphim.aestronglyMeasurable Cb
      (Eventually.of_forall fun ω => hCb _ (mem_keepSet_of_le_tau hq hG hX0 (ω := ω) le_rfl))
  -- the start
  have hz0U : z₀ S ∈ reg D := by
    by_contra h
    have h0 : infDist (z₀ S) (reg D)ᶜ = 0 := infDist_zero_of_mem h
    have h1 : infDist (z₀ S) (reg D)ᶜ ≤ 1 / ((n : ℝ) + 1) := by rw [h0]; positivity
    exact hX0 (Or.inl h1)
  have eP : oP D (z₀ S) = S.xR D.iP := rfl
  have eM : oM D (z₀ S) = S.xL D.jM := rfl
  have eW : oW D (z₀ S) = 0 := by simp only [oW, z₀, mul_zero, add_zero]
  have hG0 : 0 < oG D (z₀ S) := hz0U.1.1
  have hP0 := (hxR D.iP).1
  have hM0 := (hxL D.jM).2
  have hW0 : oM D (z₀ S) ≤ oW D (z₀ S) ∧ oW D (z₀ S) ≤ oP D (z₀ S) := by
    rw [eM, eW, eP]
    exact ⟨hM0, hP0⟩
  have hR0 : ∀ i, oM D (z₀ S) ≤ (z₀ S).1.2.2 i ∧ (z₀ S).1.2.2 i ≤ oP D (z₀ S) := by
    intro i
    show oM D (z₀ S) ≤ S.xR i ∧ S.xR i ≤ _
    rw [eM, eP]
    exact ⟨hM0.trans (hxR i).1, (hxR i).2⟩
  have hL0 : ∀ j, oM D (z₀ S) ≤ (z₀ S).1.2.1 j ∧ (z₀ S).1.2.1 j ≤ oP D (z₀ S) := by
    intro j
    show oM D (z₀ S) ≤ S.xL j ∧ S.xL j ≤ _
    rw [eM, eP]
    exact ⟨(hxL j).1, (hxL j).2.trans hP0⟩
  -- the state at the localizing time
  have hpt : ∀ ω, 0 ≤ Real.log (oG D (Zt D S G T ε n ω)) - Real.log (oG D (z₀ S)) ∧
      (c₁ + c₂) * D.k * (Real.log (oG D (Zt D S G T ε n ω)) - Real.log (oG D (z₀ S))) ≤
        phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S) +
          (c₁ * sideC D + c₂ * sideC (swapD D)) := by
    intro ω
    have hZU : Zt D S G T ε n ω ∈ reg D := InteractingSLE.Zhan.keepSet_subset
      (mem_keepSet_of_le_tau hq hG hX0 (ω := ω) le_rfl)
    have hout : ω ∉ G → Zt D S G T ε n ω = z₀ S := fun hω => by
      simp only [Zt, z₀, Proc.Lam, Proc.Bg, hω, ↓reduceIte]
    have hZ : (∀ j, oM D (Zt D S G T ε n ω) ≤ (Zt D S G T ε n ω).1.2.1 j) ∧
        (∀ i, (Zt D S G T ε n ω).1.2.2 i ≤ oP D (Zt D S G T ε n ω)) ∧
        oG D (z₀ S) ≤ oG D (Zt D S G T ε n ω) := by
      by_cases hω : ω ∈ G
      swap
      · rw [hout hω]
        exact ⟨fun j => (hL0 j).1, fun i => (hR0 i).2, le_rfl⟩
      obtain ⟨hpath, -, hTm⟩ := hG ω hω
      have hσT : tau D S G T ε n ω ≤ T n ω := tau_le_T ω
      have hσζ : ((tau D S G T ε n ω : ℝ≥0) : ℝ≥0∞) < S.ζ ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) (hTm n)
      have e : Zt D S G T ε n ω =
          (S.cof (tau D S G T ε n ω) ω, S.B (tau D S G T ε n ω) ω) := by
        simp only [Zt, Proc.Lam_of_le hω hσT, Proc.Bg, hω, ↓reduceIte]
      have h1 := Proc.VR_mono hpath D.iP (zero_le : (0 : ℝ≥0) ≤ tau D S G T ε n ω) hσζ
      have h2 := Proc.VL_anti hpath D.jM (zero_le : (0 : ℝ≥0) ≤ tau D S G T ε n ω) hσζ
      obtain ⟨-, hvL0, hvR0, -, -, -, hanti, -, -, hmono, -⟩ := hpath
      refine ⟨fun j => ?_, fun i => ?_, ?_⟩
      · rw [e]
        exact hanti _ hσζ (hjM j)
      · rw [e]
        exact hmono _ hσζ (hiP i)
      · rw [e]
        have e1 : S.VR D.iP 0 ω = S.xR D.iP := hvR0 D.iP
        have e2 : S.VL D.jM 0 ω = S.xL D.jM := hvL0 D.jM
        show S.xR D.iP - S.xL D.jM ≤
          S.VR D.iP (tau D S G T ε n ω) ω - S.VL D.jM (tau D S G T ε n ω) ω
        linarith
    exact ⟨sub_nonneg.2 (Real.log_le_log hG0 hZ.2.2),
      clock_two hPD hc₁.le hc₂.le hG0 hW0 hR0 hL0 hZU hZ.1 hZ.2.1⟩
  have hmeas : Measurable fun ω =>
      Real.log (oG D (Zt D S G T ε n ω)) - Real.log (oG D (z₀ S)) :=
    (Real.measurable_log.comp
      ((contDiff_oG D (n := 0)).continuous.measurable.comp hZm)).sub_const _
  refine ⟨hmeas.aemeasurable, ?_⟩
  set C0 := c₁ * sideC D + c₂ * sideC (swapD D) with hC0
  have hint : Integrable (fun ω => (phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S) + C0) /
      ((c₁ + c₂) * D.k)) P :=
    ((hphiInt.sub (integrable_const _)).add (integrable_const _)).div_const _
  have hfg : ∀ ω, Real.log (oG D (Zt D S G T ε n ω)) - Real.log (oG D (z₀ S)) ≤
      (phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S) + C0) / ((c₁ + c₂) * D.k) := by
    intro ω
    rw [le_div_iff₀ hck, mul_comm]
    exact (hpt ω).2
  have hg0 : ∀ ω, 0 ≤ (phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S) + C0) /
      ((c₁ + c₂) * D.k) := fun ω => (hpt ω).1.trans (hfg ω)
  have hle : ∫ ω, (phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S) + C0) /
      ((c₁ + c₂) * D.k) ∂P ≤ C0 / ((c₁ + c₂) * D.k) := by
    have h1 : Integrable (fun ω => phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S)) P :=
      hphiInt.sub (integrable_const _)
    have h2 : Integrable (fun _ : Ω => phi D c₁ c₂ (z₀ S)) P := integrable_const _
    have h3 : Integrable (fun _ : Ω => C0) P := integrable_const _
    rw [integral_div, integral_add h1 h3, integral_sub hphiInt h2, integral_const,
      integral_const]
    simp only [probReal_univ, one_smul]
    exact div_le_div_of_nonneg_right (by linarith) hck.le
  calc ∫⁻ ω, ENNReal.ofReal (Real.log (oG D (Zt D S G T ε n ω)) - Real.log (oG D (z₀ S))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S) + C0) /
          ((c₁ + c₂) * D.k)) ∂P := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hfg ω)
    _ = ENNReal.ofReal (∫ ω, (phi D c₁ c₂ (Zt D S G T ε n ω) - phi D c₁ c₂ (z₀ S) + C0) /
          ((c₁ + c₂) * D.k) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg0)).symm
    _ ≤ ENNReal.ofReal (C0 / ((c₁ + c₂) * D.k)) := ENNReal.ofReal_le_ofReal hle

end Stop

end IGBlueprint.Lib.N9_4
