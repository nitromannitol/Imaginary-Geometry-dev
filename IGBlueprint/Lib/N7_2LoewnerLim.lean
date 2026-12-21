import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N6_1Energy
import IGBlueprint.Lib.N6_1Word
import IGBlueprint.Lib.N4_5ZK

/-!
# Node 7.2: deterministic `τ → ∞` Loewner limits and the explicit martingale ratio

For a generated simple stage `a` with `a.life = ⊤`, continuous `a.W` (`a.W 0 = 0`), whose path
`c = a.path` is a simple half-chord missing `s.physicalRay`, we prove using `N4_5X`–`N4_5ZK`
and `N6_1Energy`:

* `tendsto_side_loewner`: along `t → ∞`, with `lam t = lamF a (incident c s.sign) t > 0`:
  - `lam t * sGap s a.realDriver x t → s.sign * (incident c s.sign).realInv x`,
  - `lam t * sDflow s a.realDriver x t → deriv (incident c s.sign).realInv x`,
  - `lam t * (s.sign * (sImg s a.realDriver 0 t - a.W t)) → +∞`.
* `martVal p k u g t`: the single-wall raw Loewner functional (product over separated marks of
  `g'_t(x_i)^{h(b_i)}`, driver gaps `|W_t - V_i|^{b_i/k}`, same-shore & cross-shore pair gaps
  `|V_j - V_i|^{b_i b_j/(2k)}`, and opening gaps `|V_i - O_s|^{b_i ρ_{0s}/(2k)}`).
* `martRatio p k u₁ u₂ g t := martVal p k u₂ g t / martVal p k u₁ g t`: the normalized martingale
  ratio (`martRatio ... 0 = 1` up to `martRatio0`) whose `t → ∞` limit on `p.isMiddle a.path` is
  `constScale p k u₁ u₂ * (profileF p k u₂ a.path / profileF p k u₁ a.path)` (`tendsto_martRatio`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_2LoewnerLim

open IGBlueprint IGBlueprint.Lib.N7_2Algebra IGBlueprint.Lib.N7_2Pocket
open IGBlueprint.Lib.N6_1 InteractingSLE MartChar MartChar.RealFlow
open QuantumZipper (fwdMap fwdHull IsForwardSol)

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

/-! ### Symmetric side-flow helpers -/

/-- Geometric Loewner image on side `s` (`rightImg` on `.right`, `limg` on `.left`). -/
def sImg (s : Side) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  match s with
  | .right => rightImg g x t
  | .left => limg g x t

/-- Alive predicate on side `s` for a signed real coordinate `x` (so `s.sign * x > 0`). -/
def sAlive (s : Side) (g : ℝ → ℝ) (x t : ℝ) : Prop :=
  match s with
  | .right => Alive g x t
  | .left => Alive (fun r => -g r) (-x) t

/-- Spatial derivative `g'_t(x)` on side `s` (`dflow g x t` on `.right`, `dflow (-g) (-x) t` on `.left`). -/
def sDflow (s : Side) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  match s with
  | .right => dflow g x t
  | .left => dflow (fun r => -g r) (-x) t

/-- Positive gap from the opening image `O_s(t) = sImg s g 0 t` to `sImg s g x t`. -/
def sGap (s : Side) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  s.sign * (sImg s g x t - sImg s g 0 t)

theorem sDflow_pos (s : Side) (g : ℝ → ℝ) (x t : ℝ) : 0 < sDflow s g x t := by
  cases s <;> exact dflow_pos _ _

theorem sDflow_zero (s : Side) (g : ℝ → ℝ) (x : ℝ) : sDflow s g x 0 = 1 := by
  cases s <;> exact dflow_zero _

theorem sImg_zero_eq {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) (s : Side) {x : ℝ}
    (hx : 0 ≤ s.sign * x) : sImg s g x 0 = x := by
  cases s
  · simp only [Side.sign] at hx
    have hx' : 0 ≤ -x := by linarith
    unfold sImg limg
    change -rightImg (fun s => -g s) (-x) 0 = x
    rw [rightImg_zero (w := fun s => -g s) hg.neg (by simp [hg0]) hx', neg_neg]
  · simp only [Side.sign, one_mul] at hx
    unfold sImg
    exact rightImg_zero hg hg0 hx

/-- Symmetry of `fwdMap` under reflection `z ↦ -conj z` (`W ↦ -W`): for a real alive point
`x < 0`, `fwdMap g t x = - (cflow (-g) (-x) t : ℂ)` and `deriv (fwdMap g t) x = dflow (-g) (-x) t`. -/
theorem isForwardSol_neg_of_left {g : ℝ → ℝ} (hg : Continuous g) {x t : ℝ}
    (hal : Alive (fun r => -g r) (-x) t) :
    IsForwardSol g (x : ℂ) t (fun r => (-(cflow (fun u => -g u) (-x) r) : ℂ)) := by
  have hsol := isForwardSol_cflow hg.neg hal
  refine ⟨hsol.1.neg, fun r hr => ?_⟩
  obtain ⟨hne, heq⟩ := hsol.2 r hr
  dsimp only
  refine ⟨neg_ne_zero.2 hne, ?_⟩
  have hint : ∫ u in (0 : ℝ)..r, (2 : ℂ) / -(cflow (fun v => -g v) (-x) u : ℂ) =
      -(∫ u in (0 : ℝ)..r, (2 : ℂ) / (cflow (fun v => -g v) (-x) u : ℂ)) := by
    simp_rw [div_neg, intervalIntegral.integral_neg]
  rw [hint]
  have heq' : (cflow (fun v => -g v) (-x) r : ℂ) =
      ((-x : ℝ) : ℂ) - ((-g r : ℝ) : ℂ) + ∫ u in (0 : ℝ)..r, (2 : ℂ) / (cflow (fun v => -g v) (-x) u : ℂ) := by
    exact heq
  rw [heq']; push_cast; ring

theorem fwdMap_real_side {g : ℝ → ℝ} (hg : Continuous g) {s : Side} {x t : ℝ} (ht : 0 ≤ t)
    (hal : sAlive s g x t) :
    fwdMap g t (x : ℂ) = ((sImg s g x t - g t : ℝ) : ℂ) := by
  cases s
  · have hsol := isForwardSol_neg_of_left hg hal
    rw [fwdMap_eq_of_isForwardSol hg hsol ⟨ht, le_rfl⟩]
    unfold sImg limg
    rw [rightImg_eq_gImg (w := fun s => -g s) hg.neg ht hal]
    unfold gImg
    push_cast; ring
  · rw [fwdMap_real hg hal ht]
    unfold sImg
    rw [rightImg_eq_gImg hg ht hal]
    unfold gImg
    push_cast; ring

theorem deriv_fwdMap_real_side {g : ℝ → ℝ} (hg : Continuous g) {s : Side} {x t : ℝ} (ht : 0 ≤ t)
    (hal : sAlive s g x t) :
    deriv (fwdMap g t) (x : ℂ) = (sDflow s g x t : ℂ) := by
  cases s
  · have hu := isForwardSol_neg_of_left hg hal
    obtain ⟨δ, hδ, hlow, hmem⟩ := ZhanGT4.exists_aliveDisc_self hu ht
    rw [ZhanGT4.deriv_fwdMap_aliveDisc hg hu hδ hlow hmem ⟨ht, le_rfl⟩,
      QuantumZipper.logDerivFwd, sDflow, dflow]
    have e : ∫ r in (0 : ℝ)..t, (2 : ℂ) / fwdMap g r (x : ℂ) ^ 2 =
        ((∫ r in (0 : ℝ)..t, 2 / cflow (fun u => -g u) (-x) r ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht] at hr
      rw [fwdMap_eq_of_isForwardSol hg hu hr]
      push_cast; ring
    rw [e, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  · exact deriv_fwdMap_real hg hal ht

theorem hasDerivAt_fwdMap_real_side {g : ℝ → ℝ} (hg : Continuous g) {s : Side} {x t : ℝ}
    (ht : 0 ≤ t) (hal : sAlive s g x t) :
    HasDerivAt (fwdMap g t) (sDflow s g x t : ℂ) (x : ℂ) := by
  have hu : ∃ u, IsForwardSol g (x : ℂ) t u := by
    cases s
    · exact ⟨_, isForwardSol_neg_of_left hg hal⟩
    · exact ⟨_, isForwardSol_cflow hg hal⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨δ, hδ, hlow, hxx⟩ := ZhanGT4.exists_aliveDisc_self hu ht
  have hat : DifferentiableAt ℂ (fwdMap g t) (x : ℂ) :=
    (ZhanGT4.hasDerivAt_fwdMap_aliveDisc hg hu hδ hlow hxx ⟨ht, le_rfl⟩).differentiableAt
  rw [← deriv_fwdMap_real_side hg ht hal]
  exact hat.hasDerivAt

theorem sAlive_of_isForwardSol {g : ℝ → ℝ} (_hg : Continuous g) (hg0 : g 0 = 0) {s : Side}
    {x t : ℝ} (ht : 0 ≤ t) (hx : x ∈ s.ray) {u : ℝ → ℂ} (hu : IsForwardSol g (x : ℂ) t u) :
    sAlive s g x t := by
  cases s
  · have hxn : -x > 0 := by show 0 < -x; have : 0 < (-1 : ℝ) * x := hx; linarith
    have hu' : IsForwardSol (fun r => -g r) ((-x : ℝ) : ℂ) t (fun r => -u r) := by
      refine ⟨hu.1.neg, fun r hr => ?_⟩
      obtain ⟨hne, heq⟩ := hu.2 r hr
      dsimp only
      refine ⟨neg_ne_zero.2 hne, ?_⟩
      have hint : ∫ v in (0 : ℝ)..r, (2 : ℂ) / -u v = -(∫ v in (0 : ℝ)..r, (2 : ℂ) / u v) := by
        simp_rw [div_neg, intervalIntegral.integral_neg]
      rw [hint, heq]; push_cast; ring
    exact N2_6.alive_of_isForwardSol ht (by simp [hg0, hxn]) hu'
  · have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx
    exact N2_6.alive_of_isForwardSol ht (by rw [hg0]; exact hxp) hu

/-- Equivalence of `sImg s g 0 t - g t` with the `sInf` / `sSup` of real forward values. -/
theorem sImg_zero_sub_eq_right {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    rightImg g 0 t - g t =
      sInf {c : ℝ | ∃ y : ℝ, 0 < y ∧ (∃ u, IsForwardSol g (y : ℂ) t u) ∧
        c = (fwdMap g t (y : ℂ)).re} := by
  set S := {c : ℝ | ∃ y : ℝ, 0 < y ∧ (∃ u, IsForwardSol g (y : ℂ) t u) ∧
    c = (fwdMap g t (y : ℂ)).re}
  have hS_eq : imgSet g 0 t = (fun c => c + g t) '' S := by
    ext v
    constructor
    · rintro ⟨y, hy, hal, rfl⟩
      refine ⟨(fwdMap g t (y : ℂ)).re, ⟨y, hy, ⟨_, isForwardSol_cflow hg hal⟩, rfl⟩, ?_⟩
      rw [fwdMap_real hg hal ht, Complex.ofReal_re]
      unfold gImg; ring
    · rintro ⟨_, ⟨y, hy, ⟨u, hu⟩, rfl⟩, rfl⟩
      have hal : Alive g y t := N2_6.alive_of_isForwardSol ht (by rw [hg0]; exact hy) hu
      refine ⟨y, hy, hal, ?_⟩
      rw [fwdMap_real hg hal ht, Complex.ofReal_re]
      unfold gImg; ring
  have hne : (imgSet g 0 t).Nonempty := imgSet_nonempty hg 0 ht
  have hbd : BddBelow (imgSet g 0 t) := imgSet_bddBelow hg 0 ht
  rw [hS_eq] at hne hbd
  have hSne : S.Nonempty := hne.of_image
  have hSbd : BddBelow S := by
    obtain ⟨m, hm⟩ := hbd
    exact ⟨m - g t, fun c hc => by linarith [hm ⟨c, hc, rfl⟩]⟩
  unfold rightImg
  rw [hS_eq]
  have hshift : sInf ((fun c => c + g t) '' S) = sInf S + g t := by
    apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt (hSne.image _)
    · rintro _ ⟨c, hc, rfl⟩
      linarith [csInf_le hSbd hc]
    · intro w hw
      obtain ⟨c, hc, hcw⟩ := exists_lt_of_csInf_lt hSne (show sInf S < w - g t by linarith)
      exact ⟨c + g t, ⟨c, hc, rfl⟩, by linarith⟩
  linarith

theorem sImg_zero_sub_eq_left {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    limg g 0 t - g t =
      sSup {c : ℝ | ∃ y : ℝ, y < 0 ∧ (∃ u, IsForwardSol g (y : ℂ) t u) ∧
        c = (fwdMap g t (y : ℂ)).re} := by
  have hR := sImg_zero_sub_eq_right (g := fun r => -g r) hg.neg (by simp [hg0]) ht
  set S_R := {c : ℝ | ∃ y : ℝ, 0 < y ∧ (∃ u, IsForwardSol (fun r => -g r) (y : ℂ) t u) ∧
    c = (fwdMap (fun r => -g r) t (y : ℂ)).re}
  set S_L := {c : ℝ | ∃ y : ℝ, y < 0 ∧ (∃ u, IsForwardSol g (y : ℂ) t u) ∧
    c = (fwdMap g t (y : ℂ)).re}
  have hS_eq : S_L = Neg.neg '' S_R := by
    ext c
    constructor
    · rintro ⟨y, hy, ⟨u, hu⟩, rfl⟩
      have hal : sAlive .left g y t := sAlive_of_isForwardSol hg hg0 ht
        (show 0 < (-1 : ℝ) * y by linarith) hu
      refine ⟨(fwdMap (fun r => -g r) t ((-y : ℝ) : ℂ)).re,
        ⟨-y, neg_pos.2 hy, ⟨_, isForwardSol_cflow hg.neg hal⟩, rfl⟩, ?_⟩
      rw [fwdMap_real (w := fun r => -g r) hg.neg hal ht, fwdMap_real_side hg ht hal]
      simp [sImg, limg, rightImg_eq_gImg (w := fun r => -g r) hg.neg ht hal, gImg]
    · rintro ⟨_, ⟨y, hy, ⟨u, hu⟩, rfl⟩, rfl⟩
      have hal : Alive (fun r => -g r) y t :=
        N2_6.alive_of_isForwardSol ht (by simp [hg0, hy]) hu
      have halL : sAlive .left g (-y) t := by show Alive (fun r => -g r) (- -y) t; rwa [neg_neg]
      refine ⟨-y, neg_lt_zero.2 hy, ⟨_, isForwardSol_neg_of_left hg halL⟩, ?_⟩
      rw [fwdMap_real (w := fun r => -g r) hg.neg hal ht, fwdMap_real_side hg ht halL]
      simp [sImg, limg, rightImg_eq_gImg (w := fun r => -g r) hg.neg ht hal, gImg]
  have hSne : S_R.Nonempty := by
    obtain ⟨_, y, hy, hal, rfl⟩ := imgSet_nonempty hg.neg 0 ht
    exact ⟨_, y, hy, ⟨_, isForwardSol_cflow hg.neg hal⟩, rfl⟩
  have hSbd : BddBelow S_R := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, ⟨u, hu⟩, rfl⟩
    have hal : Alive (fun r => -g r) y t :=
      N2_6.alive_of_isForwardSol ht (by simp [hg0, hy]) hu
    rw [fwdMap_real (w := fun r => -g r) hg.neg hal ht, Complex.ofReal_re]
    exact (hal.cflow_pos hg.neg ⟨ht, le_rfl⟩).le
  have hsup : sSup S_L = -sInf S_R := by
    rw [hS_eq]
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt (hSne.image _)
    · rintro _ ⟨v, hv, rfl⟩; exact neg_le_neg (csInf_le hSbd hv)
    · intro w hw
      obtain ⟨v, hv, hvw⟩ := exists_lt_of_csInf_lt hSne (show sInf S_R < -w by linarith)
      exact ⟨-v, ⟨v, hv, rfl⟩, by linarith⟩
  unfold limg
  rw [neg_zero, hsup]
  linarith

/-! ### Main deterministic `t → ∞` Loewner convergence on one shore -/

/-- When `q.exit = pole`, `lc a q = atTop` (so `∀ᶠ s in lc a q` is `∀ᶠ s in atTop`). -/
theorem lc_eq_atTop_of_exit_pole {a : Stage} {q : Pocket} (hex : q.exit = pole) :
    IGBlueprint.Lib.N4_5ZH.lc a q = atTop := by
  unfold IGBlueprint.Lib.N4_5ZH.lc IGBlueprint.Lib.N4_5ZE.closeTime
  simp only [hex, ↓reduceIte]
  apply le_antisymm
  · intro S hS
    rw [mem_atTop_sets] at hS
    obtain ⟨M, hM⟩ := hS
    refine Filter.mem_comap.2 ⟨Ioi (M : ℝ≥0∞), ?_, fun s hs => ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ENNReal.coe_lt_top)
    · exact hM s (ENNReal.coe_lt_coe.1 hs).le
  · intro S hS
    obtain ⟨U, hU, hSU⟩ := Filter.mem_comap.1 hS
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVo, htop, hVU⟩ := hU
    have hVmem : V ∈ 𝓝 (⊤ : ℝ≥0∞) := hVo.mem_nhds htop
    have htend : Tendsto (fun s : ℝ≥0 => (s : ℝ≥0∞)) atTop (𝓝 (⊤ : ℝ≥0∞)) :=
      ENNReal.tendsto_coe_nhds_top.2 tendsto_id
    filter_upwards [htend hVmem] with s hs
    exact hSU (hVU ⟨hs, ENNReal.coe_lt_top⟩)

/-- **Main one-shore Loewner limit theorem (`IG.tex` lines 2786–2802).**
For a generated simple stage `a` with `a.life = ⊤`, continuous `a.W` (`a.W 0 = 0`), simple half-chord
`c = a.path` disjoint from `s.physicalRay`:
1. Every `x ∈ s.ray` is alive for all `t : ℝ≥0` with `sGap s a.realDriver x t > 0`;
2. With `lam t = lamF a (incident c s.sign) t > 0` eventually, as `t → ∞`:
   - `lam t * sGap s a.realDriver x t → s.sign * (incident c s.sign).realInv x`,
   - `lam t * sDflow s a.realDriver x t → deriv (incident c s.sign).realInv x`,
   - `lam t * (s.sign * (sImg s a.realDriver 0 t - a.W t)) → +∞`. -/
theorem tendsto_side_loewner {a : Stage} (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hlife : a.life = ⊤)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hc : halfChord a.path) (hsimp : a.path.Simple)
    {s : Side} (hdisj : Disjoint a.path.trace s.physicalRay) :
    (∀ t : ℝ≥0, ∀ x ∈ s.ray, sAlive s a.realDriver x t ∧ 0 < sGap s a.realDriver x t) ∧
    ∃ lam : ℝ≥0 → ℝ, (∀ᶠ t : ℝ≥0 in atTop, 0 < lam t) ∧
      (∀ x ∈ s.ray, Tendsto (fun t : ℝ≥0 => lam t * sGap s a.realDriver x t) atTop
        (𝓝 (s.sign * (incident a.path s.sign).realInv x))) ∧
      (∀ x ∈ s.ray, Tendsto (fun t : ℝ≥0 => lam t * sDflow s a.realDriver x t) atTop
        (𝓝 (deriv (incident a.path s.sign).realInv x))) ∧
      Tendsto (fun t : ℝ≥0 => lam t * (s.sign * (sImg s a.realDriver 0 t - a.W t))) atTop atTop := by
  have hWr : Continuous (fun r : ℝ => a.W r.toNNReal) := hW.comp continuous_real_toNNReal
  have hWr0 : a.realDriver 0 = 0 := realDriver_zero hW0
  obtain ⟨hq, hqside, hqbase⟩ := full_ray_pocket hsimp hc hdisj
  set q := incident a.path s.sign
  have hqof : q.ofChord a.path := hq.1
  have hgood : IGBlueprint.Lib.N4_5ZF.Good a q := Or.inl (Or.inl hlife)
  have hex : q.exit = pole := by
    by_contra hex_ne
    -- Since `q.exit ≠ pole`, `y ↦ value (q.chart (realPt (s.sign * y)))` tends to `value q.exit` as `y → ∞`
    -- and is continuous on `[0, Y]` (since `q.chart 0 = a.path.run q.first ≠ pole` and `q.chart (s.sign * y) ∈ s.physicalRay`),
    -- so `s.physicalRay = q.base` would be bounded — contradiction!
    have htx := IGBlueprint.Lib.N4_5ZE.tendsto_exit hqof
    rw [hqside] at htx
    have hval := (IGBlueprint.Lib.N4_5.continuousAt_value hex_ne).tendsto.comp htx
    obtain ⟨Y, hY0, hYbd⟩ : ∃ Y : ℝ, 0 < Y ∧ ∀ y : ℝ, Y ≤ y →
        ‖value (q.chart (realPt (s.sign * y)))‖ ≤ ‖value q.exit‖ + 1 := by
      have h1 := (Metric.tendsto_atTop.1 hval) 1 one_pos
      obtain ⟨Y₀, hY₀⟩ := h1
      refine ⟨max Y₀ 1, by positivity, fun y hy => ?_⟩
      have hd : dist (value (q.chart (realPt (s.sign * y)))) (value q.exit) < 1 :=
        hY₀ y ((le_max_left Y₀ 1).trans hy)
      rw [dist_eq_norm] at hd
      have := norm_sub_norm_le (value (q.chart (realPt (s.sign * y)))) (value q.exit)
      linarith
    -- On `[0, Y]`, `q.chart (realPt (s.sign * y)) ≠ pole` (at `y = 0` it is `a.path.run q.first`, which is `0` since `q.first = 0` < `q.last` and `a.path` is simple, or simply `q.first < 1` so `a.path.run q.first ≠ pole`!)
    have hne_pole : ∀ y ∈ Icc (0 : ℝ) Y, q.chart (realPt (s.sign * y)) ≠ pole := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hypos
      · simp only [mul_zero]
        have h0 : q.chart (realPt 0) = a.path.run q.first := hqof.2.2.2.2.1.1.2.1
        rw [h0]
        intro hp
        have hlt1 : q.first < 1 := by
          have h1 : q.first < q.last := hqof.2.1
          have h2 : q.last ≤ 1 := hqof.2.2.1
          linarith
        exact hlt1.ne (hsimp ⟨hqof.1, hlt1.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hc.2.1.symm))
      · have hray : s.sign * y ∈ s.ray := by
          show 0 < s.sign * (s.sign * y); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hypos
        have hb : q.chart (realPt (s.sign * y)) ∈ q.base :=
          ⟨realPt (s.sign * y), hqside ▸ ⟨s.sign * y, hqside.symm ▸ hray, by rw [hqside]⟩, rfl⟩
        rw [hqbase] at hb
        obtain ⟨x, _, hx⟩ := hb
        rw [← hx]; exact OnePoint.coe_ne_infty _
    have hcont_Icc : ContinuousOn (fun y : ℝ => ‖value (q.chart (realPt (s.sign * y)))‖) (Icc 0 Y) := by
      refine continuous_norm.comp_continuousOn fun y hy => ?_
      have h1 : ContinuousWithinAt (fun y : ℝ => q.chart (realPt (s.sign * y))) (Icc 0 Y) y := by
        refine (hqof.2.2.2.2.1.1.1.2 _ ?_).comp ?_ ?_
        · exact pt_mem_closure_half' (by simp)
        · exact (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id))).continuousWithinAt
        · intro z _; exact pt_mem_closure_half' (by simp)
      exact (IGBlueprint.Lib.N4_5.continuousAt_value (hne_pole y hy)).comp_continuousWithinAt
        (f := fun y : ℝ => q.chart (realPt (s.sign * y))) h1
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
    set B : ℝ := max (max M (‖value q.exit‖ + 1)) 0 + 1
    have hBpos : 0 < B := by positivity
    have hBmem : realPt (s.sign * B) ∈ q.base := by
      rw [hqbase]
      exact ⟨s.sign * B, by show 0 < s.sign * (s.sign * B); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hBpos, rfl⟩
    obtain ⟨_, ⟨u, huray, rfl⟩, huchart⟩ := hBmem
    rw [hqside] at huray
    set y : ℝ := s.sign * u
    have hypos : 0 < y := huray
    have hu_eq : u = s.sign * y := by simp only [y, ← mul_assoc, Side.sign_sq, one_mul]
    rw [hu_eq] at huchart
    have hnormB : ‖value (q.chart (realPt (s.sign * y)))‖ = B := by
      rw [huchart, realPt, value_pt, Complex.norm_real, Real.norm_eq_abs, abs_mul, Side.abs_sign,
        one_mul, abs_of_pos hBpos]
    rcases le_or_gt y Y with hle | hgt
    · have h1 := hM y ⟨hypos.le, hle⟩
      rw [Real.norm_of_nonneg (norm_nonneg _), hnormB] at h1
      have : M < B := by dsimp only [B]; linarith [le_max_left M (‖value q.exit‖ + 1), le_max_left (max M (‖value q.exit‖ + 1)) 0]
      linarith
    · have h1 := hYbd y hgt.le
      rw [hnormB] at h1
      have : ‖value q.exit‖ + 1 < B := by
        dsimp only [B]; linarith [le_max_right M (‖value q.exit‖ + 1), le_max_left (max M (‖value q.exit‖ + 1)) 0]
      linarith
  have hlc : IGBlueprint.Lib.N4_5ZH.lc a q = atTop := lc_eq_atTop_of_exit_pole hex
  -- Part 1: Every `x ∈ s.ray` is alive for all `t : ℝ≥0` with `sGap s a.realDriver x t > 0`
  have hpart1 : ∀ t : ℝ≥0, ∀ x ∈ s.ray,
      sAlive s a.realDriver x t ∧ 0 < sGap s a.realDriver x t := by
    intro t x hx
    -- Since `q.exit = pole`, `q.dom` contains a half-ball around `x`, and `q.dom` is off `fwdHull t`!
    obtain ⟨r, hr, hev⟩ := IGBlueprint.Lib.N4_5ZH.pre hqof hgen hs hgood hWr hW0
    rw [hlc] at hr hev
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
    let T : ℝ≥0 := max T₀ t
    have hTt : t ≤ T := le_max_right T₀ t
    have hT := hT₀ T (le_max_left T₀ t)
    -- At time `T ≥ t`, `localCoord q.chart z ∉ fwdHull T`, so `x` is alive at `T`, hence at `t`!
    have hxbase : realPt x ∈ q.base := by rw [hqbase]; exact ⟨x, hx, rfl⟩
    obtain ⟨w, hwray, hwchart⟩ := hxbase
    obtain ⟨y, hyray, rfl⟩ := hwray
    have hys : y ∈ q.side.ray := hyray
    obtain ⟨u, hu, -⟩ := IGBlueprint.Lib.N4_5ZI.bval_base_at hqof hWr hW0 hT.1 hys
    have hrx : IGBlueprint.Lib.N4_5ZE.hR q y = x := by
      unfold IGBlueprint.Lib.N4_5ZE.hR; rw [hwchart]; rfl
    rw [hrx] at hu
    have halT : sAlive s a.realDriver x T :=
      sAlive_of_isForwardSol hWr hWr0 T.coe_nonneg hx hu
    have halt : sAlive s a.realDriver x t := by
      cases s
      · exact halT.mono hTt
      · exact halT.mono hTt
    -- Strict positivity of `sGap`: pick `x' = x / 2 ∈ s.ray`, also alive at `t`!
    have hx2 : x / 2 ∈ s.ray := by
      show 0 < s.sign * (x / 2)
      rw [show s.sign * (x / 2) = (s.sign * x) / 2 by ring]
      exact half_pos hx
    have hal2 : sAlive s a.realDriver (x / 2) t := by
      have hx2base : realPt (x / 2) ∈ q.base := by rw [hqbase]; exact ⟨x / 2, hx2, rfl⟩
      obtain ⟨w2, ⟨y2, hy2ray, rfl⟩, hw2chart⟩ := hx2base
      obtain ⟨u2, hu2, -⟩ := IGBlueprint.Lib.N4_5ZI.bval_base_at hqof hWr hW0 hT.1 hy2ray
      have hrx2 : IGBlueprint.Lib.N4_5ZE.hR q y2 = x / 2 := by
        unfold IGBlueprint.Lib.N4_5ZE.hR; rw [hw2chart]; rfl
      rw [hrx2] at hu2
      have hal2T := sAlive_of_isForwardSol hWr hWr0 T.coe_nonneg hx2 hu2
      cases s <;> exact hal2T.mono hTt
    refine ⟨halt, ?_⟩
    cases s
    · -- `s = .left`: `x < x / 2 < 0`, `limg x < limg (x / 2) ≤ limg 0`
      have hxneg : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
      have hlt : - (x / 2) < -x := by linarith
      have h1 : cflow (fun r => -a.realDriver r) (-(x / 2)) t <
          cflow (fun r => -a.realDriver r) (-x) t :=
        (cflow_lt_and_sub_le (w := fun r => -a.realDriver r) hWr.neg hal2 hlt t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
      have h2 : rightImg (fun r => -a.realDriver r) 0 t ≤ gImg (fun r => -a.realDriver r) (-(x / 2)) t :=
        rightImg_le_gImg hWr.neg t.coe_nonneg (by linarith) hal2
      have h3 : rightImg (fun r => -a.realDriver r) (-x) t = gImg (fun r => -a.realDriver r) (-x) t :=
        rightImg_eq_gImg hWr.neg t.coe_nonneg halt
      unfold sGap sImg limg
      simp only [Side.sign, neg_zero, h3, gImg] at h1 h2 ⊢
      linarith
    · -- `s = .right`: `0 < x / 2 < x`, `rightImg 0 ≤ gImg (x/2) < gImg x = rightImg x`
      have hxpos : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have hlt : x / 2 < x := by linarith
      have h1 : cflow a.realDriver (x / 2) t < cflow a.realDriver x t :=
        (cflow_lt_and_sub_le (w := a.realDriver) hWr hal2 hlt t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
      have h2 : rightImg a.realDriver 0 t ≤ gImg a.realDriver (x / 2) t :=
        rightImg_le_gImg hWr t.coe_nonneg (by linarith) hal2
      have h3 : rightImg a.realDriver x t = gImg a.realDriver x t :=
        rightImg_eq_gImg hWr t.coe_nonneg halt
      unfold sGap sImg
      simp only [Side.sign, one_mul, h3, gImg] at h1 h2 ⊢
      linarith
  -- Part 2: Normalized limits with `lam := lamF a q`
  refine ⟨hpart1, IGBlueprint.Lib.N4_5W.lamF a q, ?_, ?_, ?_, ?_⟩
  · -- `lam t > 0` eventually
    have hlam := IGBlueprint.Lib.N4_5ZI.lam_pos hqof hgen hs hgood hWr hW0
    rwa [hlc] at hlam
  · -- `lam t * sGap s a.realDriver x t → s.sign * q.realInv x`
    intro x hx
    set y : ℝ := q.realInv x
    have hxbase : realPt x ∈ q.base := by rw [hqbase]; exact ⟨x, hx, rfl⟩
    obtain ⟨w, ⟨y₀, hy₀ray, rfl⟩, hwchart⟩ := hxbase
    have hy_eq : y = y₀ := N6_6.realInv_of_chart hqof hwchart
    have hyray : y ∈ q.side.ray := hy_eq ▸ hy₀ray
    have hRy : IGBlueprint.Lib.N4_5ZE.hR q y = x := by
      unfold IGBlueprint.Lib.N4_5ZE.hR; rw [hy_eq, hwchart]; rfl
    have hpsi := IGBlueprint.Lib.N4_5ZJ.psi_lim hqof hgen hs hgood hWr hW0 y
    rw [hlc] at hpsi
    -- Show `bval a q t y = sImg s a.realDriver x t - a.W t` and `bval a q t 0 = sImg s a.realDriver 0 t - a.W t` eventually!
    obtain ⟨r, hr, hev⟩ := IGBlueprint.Lib.N4_5ZH.pre hqof hgen hs hgood hWr hW0
    rw [hlc] at hr hev
    obtain ⟨t₀, ht₀, te, hte, hηe, hcont0⟩ :=
      IGBlueprint.Lib.N4_5ZK.entry_data hqof hgen hgood hs (by
        intro h0; have : 0 < q.side.sign * 0 := h0; simp at this)
    have htaft := IGBlueprint.Lib.N4_5ZK.after t₀ ht₀
    rw [hlc] at htaft
    have hEq : ∀ᶠ t : ℝ≥0 in atTop,
        IGBlueprint.Lib.N4_5W.lamF a q t * sGap s a.realDriver x t =
        s.sign * (IGBlueprint.Lib.N4_5W.lamF a q t * IGBlueprint.Lib.N4_5W.bval a q t y +
          IGBlueprint.Lib.N4_5W.muF a q t) := by
      filter_upwards [hr.eventually_gt_atTop 1, hev, htaft] with t h1 ⟨hout, hBL⟩ hts
      obtain ⟨u, hu, hby⟩ := IGBlueprint.Lib.N4_5ZK.base_fwd hqof hWr hW0 hout hyray
      rw [hRy] at hby
      have hby' : IGBlueprint.Lib.N4_5W.bval a q t y = sImg s a.realDriver x t - a.W t := by
        rw [hby, fwdMap_real_side hWr t.coe_nonneg (hpart1 t x hx).1, Complex.ofReal_re]
        exact congrArg (fun w => sImg s a.realDriver x t - w) (congrArg a.W Real.toNNReal_coe)
      have hb0' : IGBlueprint.Lib.N4_5W.bval a q t 0 = sImg s a.realDriver 0 t - a.W t := by
        have htl : (t : ℝ≥0∞) < a.life := by rw [hlife]; exact ENNReal.coe_lt_top
        have hbc0 := IGBlueprint.Lib.N4_5ZK.bval_cont0 hqof hWr h1 hout hBL
        cases hs_eq : s
        · have hqL : q.side = .left := hqside.trans hs_eq
          have hst : ∀ z ∈ q.side.ray, IGBlueprint.Lib.N4_5ZE.hR q z < 0 := fun z hz => by
            have := (IGBlueprint.Lib.N4_5ZE.base_pt hqof hz).2
            rw [hqL] at this
            simp only [Side.ray, Side.sign, Set.mem_ofPred_eq, neg_mul, one_mul] at this
            linarith
          have hsup := IGBlueprint.Lib.N4_5ZK.left_sup_eq hqof hgen hWr hW0 hqL
            (lt_of_le_of_lt hte hts) htl hηe hcont0 hbc0 hout le_rfl hst
          rw [← hsup, ← sImg_zero_sub_eq_left hWr hWr0 t.coe_nonneg]
          exact congrArg (fun w => sImg .left a.realDriver 0 t - w) (congrArg a.W Real.toNNReal_coe)
        · have hqR : q.side = .right := hqside.trans hs_eq
          have hst : ∀ z ∈ q.side.ray, 0 < IGBlueprint.Lib.N4_5ZE.hR q z := fun z hz => by
            have := (IGBlueprint.Lib.N4_5ZE.base_pt hqof hz).2
            simpa [hqR, Side.ray, Side.sign] using this
          have hinf := IGBlueprint.Lib.N4_5ZK.right_inf_eq hqof hgen hWr hW0 hqR
            (lt_of_le_of_lt hte hts) htl hηe hcont0 hbc0 hout le_rfl hst
          rw [← hinf, ← sImg_zero_sub_eq_right hWr hWr0 t.coe_nonneg]
          exact congrArg (fun w => sImg .right a.realDriver 0 t - w) (congrArg a.W Real.toNNReal_coe)
      have hnz := IGBlueprint.Lib.N4_5ZK.norm_zero a q t
      have hmu : IGBlueprint.Lib.N4_5W.muF a q t =
          -IGBlueprint.Lib.N4_5W.lamF a q t * IGBlueprint.Lib.N4_5W.bval a q t 0 := by linarith
      unfold sGap
      rw [show sImg s a.realDriver x t - sImg s a.realDriver 0 t =
        (sImg s a.realDriver x t - a.W t) - (sImg s a.realDriver 0 t - a.W t) by ring,
        ← hby', ← hb0', hmu]
      ring
    exact (hpsi.const_mul s.sign).congr' (hEq.mono fun _ h => h.symm)
  · -- `lam t * sDflow s a.realDriver x t → deriv q.realInv x`
    intro x hx
    set y : ℝ := q.realInv x
    have hxbase : realPt x ∈ q.base := by rw [hqbase]; exact ⟨x, hx, rfl⟩
    obtain ⟨w, ⟨y₀, hy₀ray, rfl⟩, hwchart⟩ := hxbase
    have hy_eq : y = y₀ := N6_6.realInv_of_chart hqof hwchart
    have hyray : y ∈ q.side.ray := hy_eq ▸ hy₀ray
    have hqchart : q.chart (realPt y) = realPt x := hy_eq ▸ hwchart
    obtain ⟨d, hdpos, hda, hdi⟩ := N6_6.realDerivatives hqof hyray hqchart
    obtain ⟨r, hr, hev⟩ := IGBlueprint.Lib.N4_5ZH.pre hqof hgen hs hgood hWr hW0
    rw [hlc] at hr hev
    -- Build the reflected univalent family `G t` via `N4_5X.exists_ext` on `closedBall 0 (|y| + 1)`
    have key : ∀ t : ℝ≥0, (1 < r t ∧ (∀ z ∈ QH, localCoord q.chart z ∉ fwdHull a.realDriver t) ∧
        ∀ u : ℝ, |u| < r t → ∃ v : ℝ, Tendsto (fun z => fwdMap a.realDriver t (localCoord q.chart z))
          (𝓝[QH] (u : ℂ)) (𝓝 (v : ℂ))) →
        ∃ ψ : ℂ → ℂ, 0 < IGBlueprint.Lib.N4_5W.lamF a q t ∧
          (∀ z ∈ QH, ψ z = (IGBlueprint.Lib.N4_5W.lamF a q t : ℂ) *
            fwdMap a.realDriver t (localCoord q.chart z) + IGBlueprint.Lib.N4_5W.muF a q t) ∧
          IGBlueprint.Lib.N4_5X.Univ ψ (r t) :=
      fun t ht => IGBlueprint.Lib.N4_5W.flow_univ a q hqof hWr t ht.1 ht.2.1 ht.2.2
    choose! ψ hψ using key
    have hcond : ∀ᶠ t : ℝ≥0 in atTop, 1 < r t ∧ |y| + 1 < r t ∧
        (∀ z ∈ QH, localCoord q.chart z ∉ fwdHull a.realDriver t) ∧
        (∀ u : ℝ, |u| < r t → ∃ v : ℝ, Tendsto (fun z => fwdMap a.realDriver t (localCoord q.chart z))
          (𝓝[QH] (u : ℂ)) (𝓝 (v : ℂ))) :=
      (hr.eventually_gt_atTop 1).and ((hr.eventually_gt_atTop (|y| + 1)).and hev)
    -- Normalize `ψ` outside `hcond` to `id` with radius `r' t := if ... then r t else 0`?
    -- Better: restrict to the tail filter `atTop` by defining `ψ' t := if hcond_t then ψ t else id`
    -- and `r' t := if hcond_t then r t else 2`!
    let P_t (t : ℝ≥0) : Prop := 1 < r t ∧
      (∀ z ∈ QH, localCoord q.chart z ∉ fwdHull a.realDriver t) ∧
      (∀ u : ℝ, |u| < r t → ∃ v : ℝ, Tendsto (fun z => fwdMap a.realDriver t (localCoord q.chart z))
        (𝓝[QH] (u : ℂ)) (𝓝 (v : ℂ)))
    let ψ' : ℝ≥0 → ℂ → ℂ := fun t => if P_t t then ψ t else id
    let r' : ℝ≥0 → ℝ := fun t => if P_t t then r t else 2
    have hr' : Tendsto r' atTop atTop :=
      hr.congr' (hcond.mono fun t ht => by
        have hPt : P_t t := ⟨ht.1, ht.2.2.1, ht.2.2.2⟩
        simp only [r', hPt, ↓reduceIte])
    have hU' : ∀ t, IGBlueprint.Lib.N4_5X.Univ (ψ' t) (r' t) := fun t => by
      by_cases h : P_t t
      · simp only [ψ', r', h, ↓reduceIte]; exact (hψ t h).2.2
      · simp only [ψ', r', h, ↓reduceIte]
        exact IGBlueprint.Lib.N4_5X.univ_id 2
    obtain ⟨G, hGd, hGE, -, hGdu⟩ := IGBlueprint.Lib.N4_5X.exists_ext hr'
      (fun t => (hU' t).1) (fun t => (hU' t).2.1) (fun t => (hU' t).2.2.1)
      (fun t => (hU' t).2.2.2.1) (fun t => (hU' t).2.2.2.2.1)
      (fun t => (hU' t).2.2.2.2.2.1) (fun t => (hU' t).2.2.2.2.2.2) (|y| + 1)
    have hderiv_lim : Tendsto (fun t : ℝ≥0 => (deriv (G t) (y : ℂ)).re) atTop (𝓝 1) := by
      have h1 := hGdu.tendsto_at (show (y : ℂ) ∈ closedBall 0 (|y| + 1) by
        rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)
      exact (Complex.continuous_re.tendsto (1 : ℂ)).comp h1
    -- Identify `(deriv (G t) (y : ℂ)).re = lamF a q t * sDflow s a.realDriver x t * d` eventually!
    have hderiv_eq : ∀ᶠ t : ℝ≥0 in atTop,
        (deriv (G t) (y : ℂ)).re = IGBlueprint.Lib.N4_5W.lamF a q t * sDflow s a.realDriver x t * d := by
      filter_upwards [hcond] with t ⟨h1, hy1, hout, hBL⟩
      have hPt : P_t t := ⟨h1, hout, hBL⟩
      have hrt : r' t = r t := by simp only [r', hPt, ↓reduceIte]
      have hψt : ψ' t = ψ t := by simp only [ψ', hPt, ↓reduceIte]
      obtain ⟨hlam_pos, hψeq, hUψ⟩ := hψ t hPt
      have hyB : (y : ℂ) ∈ ball (0 : ℂ) (r' t) := by
        rw [hrt, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
      -- Real derivative of `u ↦ (G t (u : ℂ)).re` at `y`:
      have hG_at : HasDerivAt (fun u : ℝ => (G t (u : ℂ)).re) (deriv (G t) (y : ℂ)).re y :=
        ((hGd t).differentiableAt (isOpen_ball.mem_nhds hyB)).hasDerivAt.real_of_complex
      -- On a real neighborhood of `y`, `(G t (u : ℂ)).re = lamF a q t * (fwdMap a.realDriver t (q.atReal u)).re + muF a q t`
      have hray_open : IsOpen q.side.ray := by
        show IsOpen {u : ℝ | 0 < q.side.sign * u}
        exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
      have hball_open : IsOpen {u : ℝ | |u| < r t} := isOpen_lt continuous_abs continuous_const
      have hnhds : q.side.ray ∩ {u : ℝ | |u| < r t} ∈ 𝓝 y :=
        (hray_open.inter hball_open).mem_nhds ⟨hyray, lt_trans (lt_add_one _) hy1⟩
      have hev_u : (fun u : ℝ => (G t (u : ℂ)).re) =ᶠ[𝓝 y]
          (fun u : ℝ => IGBlueprint.Lib.N4_5W.lamF a q t *
            (fwdMap a.realDriver t (q.atReal u : ℂ)).re + IGBlueprint.Lib.N4_5W.muF a q t) := by
        filter_upwards [hnhds] with u ⟨huray, hur⟩
        have huQ : (u : ℂ) ∈ QHb ∩ ball 0 (r' t) :=
          ⟨by simp [QuantumZipper.Hbar], by
            rw [hrt, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hur⟩
        rw [hGE t (by rw [hrt]; exact h1) huQ, hψt,
          ← IGBlueprint.Lib.N4_5ZJ.psi_re hBL hψeq hUψ hur]
        obtain ⟨_, _, hbu⟩ := IGBlueprint.Lib.N4_5ZK.base_fwd hqof hWr hW0 hout huray
        rw [hbu]; rfl
      have hfwd_re : HasDerivAt (fun z : ℝ => (fwdMap a.realDriver t (z : ℂ)).re)
          (sDflow s a.realDriver x t) x :=
        (hasDerivAt_fwdMap_real_side (g := a.realDriver) hWr t.coe_nonneg (hpart1 t x hx).1).real_of_complex
      have hqa_y : q.atReal y = x := by unfold Pocket.atReal; rw [hqchart]; rfl
      have hcomp2 : HasDerivAt (fun u : ℝ => IGBlueprint.Lib.N4_5W.lamF a q t *
          (fwdMap a.realDriver t (q.atReal u : ℂ)).re + IGBlueprint.Lib.N4_5W.muF a q t)
          (IGBlueprint.Lib.N4_5W.lamF a q t * (sDflow s a.realDriver x t * d)) y := by
        have hfwd_re' : HasDerivAt (fun z : ℝ => (fwdMap a.realDriver t (z : ℂ)).re)
            (sDflow s a.realDriver x t) (q.atReal y) := hqa_y.symm ▸ hfwd_re
        have h1 : HasDerivAt (fun u : ℝ => (fwdMap a.realDriver t (q.atReal u : ℂ)).re)
            (sDflow s a.realDriver x t * d) y := hfwd_re'.comp y hda
        exact (h1.const_mul _).add_const _
      have huniq := hG_at.unique (hcomp2.congr_of_eventuallyEq hev_u)
      linarith
    have hlim_mul : Tendsto (fun t : ℝ≥0 => IGBlueprint.Lib.N4_5W.lamF a q t * sDflow s a.realDriver x t * d)
        atTop (𝓝 1) := hderiv_lim.congr' hderiv_eq
    have hlim_div := hlim_mul.div_const d
    rw [one_div] at hlim_div
    rw [hdi.deriv]
    exact hlim_div.congr fun t => by field_simp [hdpos.ne']
  · -- `lam t * (s.sign * (sImg s a.realDriver 0 t - a.W t)) → +∞`
    -- Since `lam t * bval a q t 0 + muF a q t = 0`, `lam t * (s.sign * (sImg 0 - W)) = -s.sign * muF a q t`!
    obtain ⟨r, hr, hev⟩ := IGBlueprint.Lib.N4_5ZH.pre hqof hgen hs hgood hWr hW0
    rw [hlc] at hr hev
    obtain ⟨t₀, ht₀, te, hte, hηe, hcont0⟩ :=
      IGBlueprint.Lib.N4_5ZK.entry_data hqof hgen hgood hs (by
        intro h0; have : 0 < q.side.sign * 0 := h0; simp at this)
    have htaft := IGBlueprint.Lib.N4_5ZK.after t₀ ht₀
    rw [hlc] at htaft
    have hEq : ∀ᶠ t : ℝ≥0 in atTop,
        IGBlueprint.Lib.N4_5W.lamF a q t * (s.sign * (sImg s a.realDriver 0 t - a.W t)) =
        -s.sign * IGBlueprint.Lib.N4_5W.muF a q t := by
      filter_upwards [hr.eventually_gt_atTop 1, hev, htaft] with t h1 ⟨hout, hBL⟩ hts
      have htl : (t : ℝ≥0∞) < a.life := by rw [hlife]; exact ENNReal.coe_lt_top
      have hbc0 := IGBlueprint.Lib.N4_5ZK.bval_cont0 hqof hWr h1 hout hBL
      have hb0' : IGBlueprint.Lib.N4_5W.bval a q t 0 = sImg s a.realDriver 0 t - a.W t := by
        cases hs_eq : s
        · have hqL : q.side = .left := hqside.trans hs_eq
          have hst : ∀ z ∈ q.side.ray, IGBlueprint.Lib.N4_5ZE.hR q z < 0 := fun z hz => by
            have := (IGBlueprint.Lib.N4_5ZE.base_pt hqof hz).2
            rw [hqL] at this
            simp only [Side.ray, Side.sign, Set.mem_ofPred_eq, neg_mul, one_mul] at this
            linarith
          have hsup := IGBlueprint.Lib.N4_5ZK.left_sup_eq hqof hgen hWr hW0 hqL
            (lt_of_le_of_lt hte hts) htl hηe hcont0 hbc0 hout le_rfl hst
          rw [← hsup, ← sImg_zero_sub_eq_left hWr hWr0 t.coe_nonneg]
          exact congrArg (fun w => sImg .left a.realDriver 0 t - w) (congrArg a.W Real.toNNReal_coe)
        · have hqR : q.side = .right := hqside.trans hs_eq
          have hst : ∀ z ∈ q.side.ray, 0 < IGBlueprint.Lib.N4_5ZE.hR q z := fun z hz => by
            have := (IGBlueprint.Lib.N4_5ZE.base_pt hqof hz).2
            simpa [hqR, Side.ray, Side.sign] using this
          have hinf := IGBlueprint.Lib.N4_5ZK.right_inf_eq hqof hgen hWr hW0 hqR
            (lt_of_le_of_lt hte hts) htl hηe hcont0 hbc0 hout le_rfl hst
          rw [← hinf, ← sImg_zero_sub_eq_right hWr hWr0 t.coe_nonneg]
          exact congrArg (fun w => sImg .right a.realDriver 0 t - w) (congrArg a.W Real.toNNReal_coe)
      have hnz := IGBlueprint.Lib.N4_5ZK.norm_zero a q t
      rw [← hb0']
      have h1' : IGBlueprint.Lib.N4_5W.lamF a q t * IGBlueprint.Lib.N4_5W.bval a q t 0 =
          -IGBlueprint.Lib.N4_5W.muF a q t := by linarith
      calc IGBlueprint.Lib.N4_5W.lamF a q t * (s.sign * IGBlueprint.Lib.N4_5W.bval a q t 0)
          = s.sign * (IGBlueprint.Lib.N4_5W.lamF a q t * IGBlueprint.Lib.N4_5W.bval a q t 0) := by ring
        _ = s.sign * (-IGBlueprint.Lib.N4_5W.muF a q t) := by rw [h1']
        _ = -s.sign * IGBlueprint.Lib.N4_5W.muF a q t := by ring
    refine Filter.Tendsto.congr' (hEq.mono fun _ h => h.symm) ?_
    cases hs_eq : s
    · -- `s = .left`: `-s.sign * muF = muF → +∞` by `N4_5ZJ.lim_top`
      have hqL : q.side = .left := hqside.trans hs_eq
      have htop := IGBlueprint.Lib.N4_5ZJ.lim_top hqof hgen hs hgood hWr hW0 hqL (f := fun _ => 0)
        (fun _ => le_rfl)
      rw [hlc] at htop
      simp only [mul_zero, zero_add] at htop
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [(EReal.tendsto_nhds_top_iff_real.1 htop) M] with t ht
      have hM : M < IGBlueprint.Lib.N4_5W.muF a q t := EReal.coe_lt_coe_iff.1 ht
      simp only [Side.sign, neg_neg, one_mul]; exact hM.le
    · -- `s = .right`: `-s.sign * muF = -muF → +∞` by `N4_5ZJ.lim_bot`
      have hqR : q.side = .right := hqside.trans hs_eq
      have hbot := IGBlueprint.Lib.N4_5ZJ.lim_bot hqof hgen hs hgood hWr hW0 hqR (f := fun _ => 0)
        (fun _ => le_rfl)
      rw [hlc] at hbot
      simp only [mul_zero, zero_add] at hbot
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [(EReal.tendsto_nhds_bot_iff_real.1 hbot) (-M)] with t ht
      have hM : IGBlueprint.Lib.N4_5W.muF a q t < -M := EReal.coe_lt_coe_iff.1 ht
      simp only [Side.sign, neg_mul, one_mul]; linarith

/-! ### Explicit Loewner martingale expression and its `t → ∞` limit -/

/-- One-shore raw Loewner factor at capacity `t` for a wall `u` on side `s`:
  `∏ i, g'_t(s x_i)^{h(b_i)} * ∏_{i < j} |V_j - V_i|^{b_i b_j / (2k)}
    * ∏ i, |V_i - O_s|^{b_i u.bottom / (2k)} * ∏ i, |W_t - V_i|^{b_i / k}
    * ∏ i, |V_i - O_{s.opp}|^{b_i ρ_{0, s.opp} / (2k)}`. -/
def shoreMart (k : ℝ) (u : Wall) (s : Side) (ρ_opp : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  let x := fun i : u.Idx => s.sign * u.pos i
  let V := fun i : u.Idx => sImg s g (x i) t
  let Os := sImg s g 0 t
  let Oo := sImg s.opp g 0 t
  (∏ i : u.Idx, sDflow s g (x i) t ^ hExponent k (u.diff i)) *
  (∏ i : u.Idx, ∏ j : u.Idx, if i < j then |V j - V i| ^ (u.diff i * u.diff j / (2 * k)) else 1) *
  (∏ i : u.Idx, |V i - Os| ^ (u.diff i * u.bottom / (2 * k))) *
  (∏ i : u.Idx, |g t - V i| ^ (u.diff i / k)) *
  (∏ i : u.Idx, |V i - Oo| ^ (u.diff i * ρ_opp / (2 * k)))

/-- Cross-shore pair product `∏_{i ∈ L, j ∈ R} |V_R j - V_L i|^{b_L i * b_R j / (2k)}`. -/
def crossMart (k : ℝ) (uL uR : Wall) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∏ i : uL.Idx, ∏ j : uR.Idx,
    |sImg .right g (uR.pos j) t - sImg .left g (-uL.pos i) t| ^ (uL.diff i * uR.diff j / (2 * k))

/-- Opening weight of `wallWord p u` on side `s`. -/
def openWeight (p : Profile) (u : Side → Wall) (s : Side) : ℝ :=
  if p.required s then (u s).bottom else p.r

/-- Total separated increment sum of `wallWord p u` on side `s`. -/
def sepSum (p : Profile) (u : Side → Wall) (s : Side) : ℝ :=
  if p.required s then ∑ i : (u s).Idx, (u s).diff i else 0

/-- Full raw Loewner functional `Z(p, k, u; g, t)` over all required shores. -/
def martVal (p : Profile) (k : ℝ) (u : Side → Wall) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (if p.required .left then shoreMart k (u .left) .left (openWeight p u .right) g t else 1) *
  (if p.required .right then shoreMart k (u .right) .right (openWeight p u .left) g t else 1) *
  (if p.required .left ∧ p.required .right then crossMart k (u .left) (u .right) g t else 1)

/-- Normalized Girsanov martingale `M_t = (martVal u₂ t / martVal u₁ t) / (martVal u₂ 0 / martVal u₁ 0)`. -/
def martRatio (p : Profile) (k : ℝ) (u₁ u₂ : Side → Wall) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (martVal p k u₂ g t / martVal p k u₁ g t) / (martVal p k u₂ g 0 / martVal p k u₁ g 0)

/-- Deterministic constant `constVal p k u` = `martVal` at `t = 0` for `g 0 = 0` (independent of `g`)! -/
def martVal0 (p : Profile) (k : ℝ) (u : Side → Wall) : ℝ :=
  martVal p k u (fun _ => 0) 0

/-- Deterministic scale factor linking `lim_{t → ∞} martRatio` to `profileF u₂ / profileF u₁`. -/
def constScale (p : Profile) (k : ℝ) (u₁ u₂ : Side → Wall) : ℝ :=
  let cShore (s : Side) (u : Wall) : ℝ :=
    if p.required s then ∏ i : u.Idx, u.pos i ^ (-hExponent k (u.diff i)) else 1
  ((cShore .left (u₂ .left) * cShore .right (u₂ .right)) /
   (cShore .left (u₁ .left) * cShore .right (u₁ .right))) /
  (martVal0 p k u₂ / martVal0 p k u₁)

theorem martVal_zero_eq {p : Profile} {k : ℝ} {u : Side → Wall}
    (hu : ∀ s, p.required s → (u s).valid) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    martVal p k u g 0 = martVal0 p k u := by
  have hshore : ∀ s, p.required s →
      shoreMart k (u s) s (openWeight p u s.opp) g 0 =
      shoreMart k (u s) s (openWeight p u s.opp) (fun _ => 0) 0 := by
    intro s hs
    unfold shoreMart
    have hD : ∀ i : (u s).Idx, sDflow s g (s.sign * (u s).pos i) 0 =
        sDflow s (fun _ => 0) (s.sign * (u s).pos i) 0 := fun i => by
      rw [sDflow_zero, sDflow_zero]
    have hV : ∀ i : (u s).Idx, sImg s g (s.sign * (u s).pos i) 0 =
        sImg s (fun _ => 0) (s.sign * (u s).pos i) 0 := fun i => by
      have hpos : 0 ≤ s.sign * (s.sign * (u s).pos i) := by
        rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hu s hs).2 i |>.le
      rw [sImg_zero_eq hg hg0 s hpos, sImg_zero_eq continuous_const rfl s hpos]
    have hOs : sImg s g 0 0 = sImg s (fun _ => 0) 0 0 := by
      rw [sImg_zero_eq hg hg0 s (by simp), sImg_zero_eq continuous_const rfl s (by simp)]
    have hOo : sImg s.opp g 0 0 = sImg s.opp (fun _ => 0) 0 0 := by
      rw [sImg_zero_eq hg hg0 s.opp (by simp), sImg_zero_eq continuous_const rfl s.opp (by simp)]
    simp_rw [hD, hV, hOs, hOo, hg0]
  have hcross : p.required .left ∧ p.required .right →
      crossMart k (u .left) (u .right) g 0 = crossMart k (u .left) (u .right) (fun _ => 0) 0 := by
    rintro ⟨hL, hR⟩
    unfold crossMart
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    have hVL : sImg .left g (-(u .left).pos i) 0 = -(u .left).pos i :=
      sImg_zero_eq hg hg0 .left (by simp [Side.sign, (hu .left hL).2 i |>.le])
    have hVL0 : sImg .left (fun _ => 0) (-(u .left).pos i) 0 = -(u .left).pos i :=
      sImg_zero_eq continuous_const rfl .left (by simp [Side.sign, (hu .left hL).2 i |>.le])
    have hVR : sImg .right g ((u .right).pos j) 0 = (u .right).pos j :=
      sImg_zero_eq hg hg0 .right (by simp [Side.sign, (hu .right hR).2 j |>.le])
    have hVR0 : sImg .right (fun _ => 0) ((u .right).pos j) 0 = (u .right).pos j :=
      sImg_zero_eq continuous_const rfl .right (by simp [Side.sign, (hu .right hR).2 j |>.le])
    rw [hVL, hVL0, hVR, hVR0]
  unfold martVal0 martVal
  congr 1
  · congr 1
    · split_ifs with hL; exact hshore .left hL; rfl
    · split_ifs with hR; exact hshore .right hR; rfl
  · split_ifs with hLR; exact hcross hLR; rfl

theorem martVal0_pos {p : Profile} {k : ℝ} {u : Side → Wall}
    (hu : ∀ s, p.required s → (u s).valid) : 0 < martVal0 p k u := by
  unfold martVal0 martVal
  refine mul_pos (mul_pos ?_ ?_) ?_
  · split_ifs with hL
    · unfold shoreMart
      have hOs : sImg .left (fun _ => 0) 0 0 = 0 := sImg_zero_eq continuous_const rfl .left (by simp)
      have hOo : sImg .right (fun _ => 0) 0 0 = 0 := sImg_zero_eq continuous_const rfl .right (by simp)
      have hV : ∀ i : (u .left).Idx, sImg .left (fun _ => 0) (Side.left.sign * (u .left).pos i) 0 =
          -(u .left).pos i := fun i => by
        rw [sImg_zero_eq continuous_const rfl .left (by simp [Side.sign, (hu .left hL).2 i |>.le])]
        simp [Side.sign]
      simp only [sDflow_zero, hV, hOs, Side.opp, hOo, Real.one_rpow, Finset.prod_const_one, one_mul]
      refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
      · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
        split_ifs with hij
        · exact Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (by linarith [(hu .left hL).1 hij]))) _
        · exact one_pos
      · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
          (abs_pos.2 (by linarith [(hu .left hL).2 i])) _
      · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
          (abs_pos.2 (by linarith [(hu .left hL).2 i])) _
      · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
          (abs_pos.2 (by linarith [(hu .left hL).2 i])) _
    · exact one_pos
  · split_ifs with hR
    · unfold shoreMart
      have hOs : sImg .right (fun _ => 0) 0 0 = 0 := sImg_zero_eq continuous_const rfl .right (by simp)
      have hOo : sImg .left (fun _ => 0) 0 0 = 0 := sImg_zero_eq continuous_const rfl .left (by simp)
      have hV : ∀ i : (u .right).Idx, sImg .right (fun _ => 0) (Side.right.sign * (u .right).pos i) 0 =
          (u .right).pos i := fun i => by
        rw [sImg_zero_eq continuous_const rfl .right (by simp [Side.sign, (hu .right hR).2 i |>.le])]
        simp [Side.sign]
      simp only [sDflow_zero, hV, hOs, Side.opp, hOo, Real.one_rpow, Finset.prod_const_one, one_mul]
      refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
      · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
        split_ifs with hij
        · exact Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (by linarith [(hu .right hR).1 hij]))) _
        · exact one_pos
      · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
          (abs_pos.2 (by linarith [(hu .right hR).2 i])) _
      · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
          (abs_pos.2 (by linarith [(hu .right hR).2 i])) _
      · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
          (abs_pos.2 (by linarith [(hu .right hR).2 i])) _
    · exact one_pos
  · split_ifs with hLR
    · unfold crossMart
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      have hVL : sImg .left (fun _ => 0) (-(u .left).pos i) 0 = -(u .left).pos i :=
        sImg_zero_eq continuous_const rfl .left (by simp [Side.sign, (hu .left hLR.1).2 i |>.le])
      have hVR : sImg .right (fun _ => 0) ((u .right).pos j) 0 = (u .right).pos j :=
        sImg_zero_eq continuous_const rfl .right (by simp [Side.sign, (hu .right hLR.2).2 j |>.le])
      rw [hVL, hVR]
      exact Real.rpow_pos_of_pos (abs_pos.2 (by linarith [(hu .left hLR.1).2 i, (hu .right hLR.2).2 j])) _
    · exact one_pos

theorem constScale_pos {p : Profile} {k : ℝ} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid) :
    0 < constScale p k u₁ u₂ := by
  have hc : ∀ (u : Side → Wall), (∀ s, p.required s → (u s).valid) → ∀ s,
      0 < (if p.required s then ∏ i : (u s).Idx, (u s).pos i ^ (-hExponent k ((u s).diff i)) else 1) := by
    intro u hu s
    split_ifs with hs
    · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos ((hu s hs).2 i) _
    · exact one_pos
  unfold constScale
  exact div_pos
    (div_pos (mul_pos (hc u₂ hu₂ .left) (hc u₂ hu₂ .right))
             (mul_pos (hc u₁ hu₁ .left) (hc u₁ hu₁ .right)))
    (div_pos (martVal0_pos hu₂) (martVal0_pos hu₁))

/-- **Exact `t → ∞` limit of `martRatio p k u₁ u₂ a.realDriver t` on `p.isMiddle a.path`!** -/
theorem tendsto_martRatio {k : ℝ} {p : Profile} {u₁ u₂ : Side → Wall} (hk : 0 < k)
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top)
    {a : Stage} (hgen : a.generated) (hs : IGBlueprint.Lib.N2_8.SimpleStage a)
    (hlife : a.life = ⊤) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hmid : p.isMiddle a.path) :
    Tendsto (fun t : ℝ≥0 => martRatio p k u₁ u₂ a.realDriver t) atTop
      (𝓝 (constScale p k u₁ u₂ * (profileF p k u₂ a.path / profileF p k u₁ a.path))) := by
  have hWr : Continuous a.realDriver := continuous_realDriver hW
  have hWr0 : a.realDriver 0 = 0 := realDriver_zero hW0
  -- Equality of opening weights and separated sums on every side
  have hopen_eq : ∀ s, openWeight p u₁ s = openWeight p u₂ s := fun s => by
    unfold openWeight; split_ifs with h; exact hbot s h; rfl
  have hsep_eq : ∀ s, sepSum p u₁ s = sepSum p u₂ s := fun s => by
    unfold sepSum; split_ifs with h
    · have := htop s h; unfold Wall.top at this; linarith [hbot s h]
    · rfl
  -- Extract the one-shore limit data for every required side `s`
  have hside_lim : ∀ s, p.required s →
      let c := a.path
      let q := incident c s.sign
      ∃ lam : ℝ≥0 → ℝ, (∀ᶠ t : ℝ≥0 in atTop, 0 < lam t) ∧
        (∀ x ∈ s.ray, Tendsto (fun t : ℝ≥0 => lam t * sGap s a.realDriver x t) atTop
          (𝓝 (s.sign * q.realInv x))) ∧
        (∀ x ∈ s.ray, Tendsto (fun t : ℝ≥0 => lam t * sDflow s a.realDriver x t) atTop
          (𝓝 (deriv q.realInv x))) ∧
        Tendsto (fun t : ℝ≥0 => lam t * (s.sign * (sImg s a.realDriver 0 t - a.W t))) atTop atTop :=
    fun s hsreq =>
      (tendsto_side_loewner hgen hs hlife hW hW0 hmid.1 hmid.2.1 (hmid.2.2.2 s hsreq)).2
  -- Helper: on any required shore `s`, extract the scale-invariant ratio
  -- `shoreMart u₂ / shoreMart u₁ → (cShore u₂ / cShore u₁) * (profileShoreF u₂ / profileShoreF u₁)`!
  have hshore_ratio : ∀ s, p.required s →
      Tendsto (fun t : ℝ≥0 =>
          shoreMart k (u₂ s) s (openWeight p u₂ s.opp) a.realDriver t /
          shoreMart k (u₁ s) s (openWeight p u₁ s.opp) a.realDriver t) atTop
        (𝓝 (((∏ i : (u₂ s).Idx, (u₂ s).pos i ^ (-hExponent k ((u₂ s).diff i))) /
              (∏ i : (u₁ s).Idx, (u₁ s).pos i ^ (-hExponent k ((u₁ s).diff i)))) *
             (profileShoreF k (u₂ s) s a.path / profileShoreF k (u₁ s) s a.path))) := by
    intro s hsreq
    obtain ⟨hpart1, lam, hlam_pos, hgap_lim, hD_lim, hdrv_lim⟩ :=
      tendsto_side_loewner hgen hs hlife hW hW0 hmid.1 hmid.2.1 (hmid.2.2.2 s hsreq)
    set c := a.path
    set q := incident c s.sign
    have hdisj := hmid.2.2.2 s hsreq
    obtain ⟨hHpos, hHmono, -⟩ := full_ray_realInv_props hmid.2.1 hmid.1 hdisj
    -- Helper for any valid wall `u` on shore `s` with `u.bottom = b0` and `∑ u.diff = Δ`:
    -- Split `shoreMart k u s ρ_opp g t` into:
    --   `(lam t)^{-(h(top) - h(bot))} * (R_s t)^{Δ / k} * (G t)^{Δ * ρ_opp / (2k)}`
    --   times a bounded factor tending to `(∏ x_i^{-h(b_i)}) * profileShoreF k u s c`!
    set Rs : ℝ≥0 → ℝ := fun t => s.sign * (sImg s a.realDriver 0 t - a.W t)
    set Gs : ℝ≥0 → ℝ := fun t => rightImg a.realDriver 0 t - limg a.realDriver 0 t
    have hRs_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < Rs t := by
      filter_upwards [hlam_pos, hdrv_lim.eventually_gt_atTop 0] with t hl hld
      exact pos_of_mul_pos_right hld hl.le
    have hGs_ge_Rs : ∀ t : ℝ≥0, Rs t ≤ Gs t := fun t => by
      have hR0 : a.W t ≤ rightImg a.realDriver 0 t := by
        have := le_rightImg hWr 0 t.coe_nonneg
        rwa [realDriver_coe a.toDrive t] at this
      have hL0 : limg a.realDriver 0 t ≤ a.W t := by
        unfold limg
        have := le_rightImg (w := fun r => -a.realDriver r) hWr.neg 0 t.coe_nonneg
        change -a.realDriver ↑t ≤ rightImg (fun r => -a.realDriver r) 0 ↑t at this
        rw [realDriver_coe a.toDrive t] at this
        rw [neg_zero]
        linarith
      cases s <;> simp only [Rs, Gs, sImg, Side.sign] <;> linarith
    have hGs_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < Gs t :=
      hRs_pos.mono fun t ht => lt_of_lt_of_le ht (hGs_ge_Rs t)
    have hgap_div_Rs : ∀ x ∈ s.ray,
        Tendsto (fun t : ℝ≥0 => sGap s a.realDriver x t / Rs t) atTop (𝓝 0) := by
      intro x hx
      have h1 : Tendsto (fun t : ℝ≥0 => (lam t * sGap s a.realDriver x t) / (lam t * Rs t))
          atTop (𝓝 0) :=
        (hgap_lim x hx).div_atTop hdrv_lim
      refine h1.congr' ?_
      filter_upwards [hlam_pos] with t hl
      rw [mul_div_mul_left _ _ hl.ne']
    have hgap_div_Gs : ∀ x ∈ s.ray,
        Tendsto (fun t : ℝ≥0 => sGap s a.realDriver x t / Gs t) atTop (𝓝 0) := by
      intro x hx
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ (hgap_div_Rs x hx)
      · exact div_nonneg (hpart1 t x hx).2.le (le_trans (by
          cases s
          · simp only [Rs, sImg, limg, Side.sign]
            have := le_rightImg (w := fun r => -a.realDriver r) hWr.neg 0 t.coe_nonneg
            change -a.realDriver ↑t ≤ rightImg (fun r => -a.realDriver r) 0 ↑t at this
            rw [realDriver_coe a.toDrive t] at this
            rw [neg_zero]
            linarith
          · simp only [Rs, sImg, Side.sign]
            have := le_rightImg hWr 0 t.coe_nonneg
            rw [realDriver_coe a.toDrive t] at this
            linarith)
          (hGs_ge_Rs t))
      · filter_upwards [hRs_pos] with t ht
        exact div_le_div_of_nonneg_left (hpart1 t x hx).2.le ht (hGs_ge_Rs t)
    -- Factor each `shoreMart k (u s)` cleanly!
    have hfac_wall : ∀ (u : Wall) (hu : u.valid) (ρ_opp : ℝ),
        let Δ := ∑ i : u.Idx, u.diff i
        let scale (t : ℝ≥0) :=
          lam t ^ (-(hExponent k u.top - hExponent k u.bottom)) *
          Rs t ^ (Δ / k) * Gs t ^ (Δ * ρ_opp / (2 * k))
        Tendsto (fun t : ℝ≥0 => shoreMart k u s ρ_opp a.realDriver t / scale t) atTop
          (𝓝 ((∏ i : u.Idx, u.pos i ^ (-hExponent k (u.diff i))) * profileShoreF k u s c)) := by
      intro u hu ρ_opp Δ scale
      have hray : ∀ i : u.Idx, s.sign * u.pos i ∈ s.ray := fun i => by
        show 0 < s.sign * (s.sign * u.pos i); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 i
      -- Rewrite `shoreMart / scale` explicitly for `t` with `0 < lam t`, `0 < Rs t`, `0 < Gs t`:
      have hrew : ∀ᶠ t : ℝ≥0 in atTop,
          shoreMart k u s ρ_opp a.realDriver t / scale t =
          ((∏ i : u.Idx, u.pos i ^ (-hExponent k (u.diff i))) *
            Profile.shoreF k u.bottom u.diff
              (fun i => u.pos i * (lam t * sDflow s a.realDriver (s.sign * u.pos i) t) /
                (lam t * sGap s a.realDriver (s.sign * u.pos i) t))
              (fun i => lam t * sGap s a.realDriver (s.sign * u.pos i) t)) *
          (∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Rs t) ^ (u.diff i / k)) *
          (∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Gs t) ^ (u.diff i * ρ_opp / (2 * k))) := by
        filter_upwards [hlam_pos, hRs_pos, hGs_pos] with t hlt hRt hGt
        -- Check `|V j - V i| = H j - H i`, `|V i - Os| = H i`, `|W - V i| = Rs + H i`, `|V i - Oo| = Gs + H i`!
        have hHpos_t : ∀ i : u.Idx, 0 < sGap s a.realDriver (s.sign * u.pos i) t :=
          fun i => (hpart1 t _ (hray i)).2
        have hHmono_t : StrictMono (fun i : u.Idx => sGap s a.realDriver (s.sign * u.pos i) t) := by
          intro i j hij
          have hij_pos : u.pos i < u.pos j := hu.1 hij
          cases hs_eq : s
          · have hal_i := (hpart1 t _ (hray i)).1
            have hal_j := (hpart1 t _ (hray j)).1
            simp only [hs_eq, sAlive, Side.sign, neg_mul, one_mul, neg_neg] at hal_i hal_j
            have hlt' : cflow (fun r => -a.realDriver r) (u.pos i) t <
                cflow (fun r => -a.realDriver r) (u.pos j) t :=
              (cflow_lt_and_sub_le (w := fun r => -a.realDriver r) hWr.neg hal_i hij_pos t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
            simp only [sGap, sImg, limg, Side.sign, neg_mul, one_mul, neg_neg]
            rw [rightImg_eq_gImg (w := fun r => -a.realDriver r) hWr.neg t.coe_nonneg hal_i,
              rightImg_eq_gImg (w := fun r => -a.realDriver r) hWr.neg t.coe_nonneg hal_j]
            unfold gImg
            linarith
          · have hal_i := (hpart1 t _ (hray i)).1
            have hal_j := (hpart1 t _ (hray j)).1
            simp only [hs_eq, sAlive, Side.sign, one_mul] at hal_i hal_j
            have hlt' := (cflow_lt_and_sub_le hWr hal_i hij_pos t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
            simp only [sGap, sImg, Side.sign, one_mul,
              rightImg_eq_gImg hWr t.coe_nonneg hal_i, rightImg_eq_gImg hWr t.coe_nonneg hal_j, gImg]
            linarith
        have hpair_abs : ∀ i j : u.Idx, i < j →
            |sImg s a.realDriver (s.sign * u.pos j) t - sImg s a.realDriver (s.sign * u.pos i) t| =
            sGap s a.realDriver (s.sign * u.pos j) t - sGap s a.realDriver (s.sign * u.pos i) t := by
          intro i j hij
          have hsub : sGap s a.realDriver (s.sign * u.pos j) t - sGap s a.realDriver (s.sign * u.pos i) t =
              s.sign * (sImg s a.realDriver (s.sign * u.pos j) t - sImg s a.realDriver (s.sign * u.pos i) t) := by
            unfold sGap; ring
          have hpos : 0 < s.sign * (sImg s a.realDriver (s.sign * u.pos j) t - sImg s a.realDriver (s.sign * u.pos i) t) := by
            rw [← hsub]; exact sub_pos.2 (hHmono_t hij)
          rw [hsub, ← abs_of_pos hpos, abs_mul, Side.abs_sign, one_mul]
        have hOs_abs : ∀ i : u.Idx,
            |sImg s a.realDriver (s.sign * u.pos i) t - sImg s a.realDriver 0 t| =
            sGap s a.realDriver (s.sign * u.pos i) t := fun i => by
          have hpos := hHpos_t i
          rw [← abs_of_pos hpos]; unfold sGap; rw [abs_mul, Side.abs_sign, one_mul]
        have hW_abs : ∀ i : u.Idx,
            |a.realDriver t - sImg s a.realDriver (s.sign * u.pos i) t| =
            Rs t * (1 + sGap s a.realDriver (s.sign * u.pos i) t / Rs t) := fun i => by
          have hsum : Rs t + sGap s a.realDriver (s.sign * u.pos i) t =
              s.sign * (sImg s a.realDriver (s.sign * u.pos i) t - a.realDriver t) := by
            unfold Rs sGap; simp only [realDriver_coe]; ring
          have hpos : 0 < s.sign * (sImg s a.realDriver (s.sign * u.pos i) t - a.realDriver t) := by
            rw [← hsum]; exact add_pos hRt (hHpos_t i)
          have h1 : |a.realDriver t - sImg s a.realDriver (s.sign * u.pos i) t| =
              Rs t + sGap s a.realDriver (s.sign * u.pos i) t := by
            rw [hsum, ← abs_of_pos hpos, abs_mul, Side.abs_sign, one_mul, abs_sub_comm]
          rw [h1]; field_simp [hRt.ne']
        have hOo_abs : ∀ i : u.Idx,
            |sImg s a.realDriver (s.sign * u.pos i) t - sImg s.opp a.realDriver 0 t| =
            Gs t * (1 + sGap s a.realDriver (s.sign * u.pos i) t / Gs t) := fun i => by
          have hsum : Gs t + sGap s a.realDriver (s.sign * u.pos i) t =
              s.sign * (sImg s a.realDriver (s.sign * u.pos i) t - sImg s.opp a.realDriver 0 t) := by
            cases s <;> simp only [Gs, sGap, sImg, Side.opp, Side.sign] <;> ring
          have hpos : 0 < s.sign * (sImg s a.realDriver (s.sign * u.pos i) t - sImg s.opp a.realDriver 0 t) := by
            rw [← hsum]; exact add_pos hGt (hHpos_t i)
          have h1 : |sImg s a.realDriver (s.sign * u.pos i) t - sImg s.opp a.realDriver 0 t| =
              Gs t + sGap s a.realDriver (s.sign * u.pos i) t := by
            rw [hsum, ← abs_of_pos hpos, abs_mul, Side.abs_sign, one_mul]
          rw [h1]; field_simp [hGt.ne']
        -- Assemble via `raw_shore_prod_eq_shoreF` and `shoreF_scale_H`!
        have hraw := Profile.raw_shore_prod_eq_shoreF hk.ne' u.bottom u.diff u.pos
          (fun i => sDflow s a.realDriver (s.sign * u.pos i) t)
          (fun i => sGap s a.realDriver (s.sign * u.pos i) t)
          hu.2 (fun i => sDflow_pos _ _ _ _) hHpos_t hHmono_t
        have hsc := Profile.shoreF_scale_H k u.bottom u.diff
          (fun i => u.pos i * sDflow s a.realDriver (s.sign * u.pos i) t /
            sGap s a.realDriver (s.sign * u.pos i) t)
          (fun i => sGap s a.realDriver (s.sign * u.pos i) t) hlt hHpos_t
        have hD_sc : (fun i : u.Idx => u.pos i * sDflow s a.realDriver (s.sign * u.pos i) t /
            sGap s a.realDriver (s.sign * u.pos i) t) =
          fun i => u.pos i * (lam t * sDflow s a.realDriver (s.sign * u.pos i) t) /
            (lam t * sGap s a.realDriver (s.sign * u.pos i) t) := by
          funext i; field_simp [hlt.ne']
        have hP4 : (∏ i : u.Idx, |a.realDriver t - sImg s a.realDriver (s.sign * u.pos i) t| ^ (u.diff i / k)) =
            Rs t ^ (Δ / k) * ∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Rs t) ^ (u.diff i / k) := by
          have h1 : ∀ i : u.Idx,
              |a.realDriver t - sImg s a.realDriver (s.sign * u.pos i) t| ^ (u.diff i / k) =
              Rs t ^ (u.diff i / k) * (1 + sGap s a.realDriver (s.sign * u.pos i) t / Rs t) ^ (u.diff i / k) := fun i => by
            rw [hW_abs i, Real.mul_rpow hRt.le (add_nonneg zero_le_one (div_nonneg (hHpos_t i).le hRt.le))]
          simp_rw [h1, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hRt, ← Finset.sum_div]; rfl
        have hP5 : (∏ i : u.Idx, |sImg s a.realDriver (s.sign * u.pos i) t - sImg s.opp a.realDriver 0 t| ^
              (u.diff i * ρ_opp / (2 * k))) =
            Gs t ^ (Δ * ρ_opp / (2 * k)) *
            ∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Gs t) ^ (u.diff i * ρ_opp / (2 * k)) := by
          have h1 : ∀ i : u.Idx,
              |sImg s a.realDriver (s.sign * u.pos i) t - sImg s.opp a.realDriver 0 t| ^ (u.diff i * ρ_opp / (2 * k)) =
              Gs t ^ (u.diff i * ρ_opp / (2 * k)) *
              (1 + sGap s a.realDriver (s.sign * u.pos i) t / Gs t) ^ (u.diff i * ρ_opp / (2 * k)) := fun i => by
            rw [hOo_abs i, Real.mul_rpow hGt.le (add_nonneg zero_le_one (div_nonneg (hHpos_t i).le hGt.le))]
          simp_rw [h1, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hGt, ← Finset.sum_div, ← Finset.sum_mul]; rfl
        have hshore_eq : shoreMart k u s ρ_opp a.realDriver t =
            ((∏ i : u.Idx, u.pos i ^ (-hExponent k (u.diff i))) *
              Profile.shoreF k u.bottom u.diff
                (fun i => u.pos i * sDflow s a.realDriver (s.sign * u.pos i) t /
                  sGap s a.realDriver (s.sign * u.pos i) t)
                (fun i => sGap s a.realDriver (s.sign * u.pos i) t)) *
            (Rs t ^ (Δ / k) * ∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Rs t) ^ (u.diff i / k)) *
            (Gs t ^ (Δ * ρ_opp / (2 * k)) *
              ∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Gs t) ^ (u.diff i * ρ_opp / (2 * k))) := by
          unfold shoreMart
          dsimp only
          rw [← hP4, ← hP5]
          congr 2
          rw [← hraw]
          congr 1
          · congr 1
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            split_ifs with hij
            · rw [hpair_abs i j hij]
            · rfl
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [hOs_abs i]
        rw [hshore_eq]
        have hlam_inv : lam t ^ (hExponent k u.top - hExponent k u.bottom) *
            lam t ^ (-(hExponent k u.top - hExponent k u.bottom)) = 1 := by
          rw [← Real.rpow_add hlt, add_neg_cancel, Real.rpow_zero]
        have hsc' : Profile.shoreF k u.bottom u.diff
            (fun i => u.pos i * sDflow s a.realDriver (s.sign * u.pos i) t /
              sGap s a.realDriver (s.sign * u.pos i) t)
            (fun i => sGap s a.realDriver (s.sign * u.pos i) t) =
          lam t ^ (-(hExponent k u.top - hExponent k u.bottom)) *
          Profile.shoreF k u.bottom u.diff
            (fun i => u.pos i * (lam t * sDflow s a.realDriver (s.sign * u.pos i) t) /
              (lam t * sGap s a.realDriver (s.sign * u.pos i) t))
            (fun i => lam t * sGap s a.realDriver (s.sign * u.pos i) t) := by
          rw [← hD_sc, hsc]
          show _ = _ * (lam t ^ (hExponent k u.top - hExponent k u.bottom) * _)
          rw [← mul_assoc, mul_comm (lam t ^ _), hlam_inv, one_mul]
        rw [hsc']
        have hsc_pos : 0 < scale t := by
          dsimp only [scale]
          exact mul_pos (mul_pos (Real.rpow_pos_of_pos hlt _) (Real.rpow_pos_of_pos hRt _))
            (Real.rpow_pos_of_pos hGt _)
        dsimp only [scale] at hsc_pos ⊢
        field_simp [hlt.ne', hRt.ne', hGt.ne', (Real.rpow_pos_of_pos hlt _).ne',
          (Real.rpow_pos_of_pos hRt _).ne', (Real.rpow_pos_of_pos hGt _).ne']
        have hcomm : ∀ i : u.Idx, u.pos i * s.sign = s.sign * u.pos i := fun i => mul_comm _ _
        simp_rw [hcomm]
        ring
      refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      -- Now take `t → ∞` term by term!
      have hD_lim_u : ∀ i : u.Idx,
          Tendsto (fun t : ℝ≥0 => u.pos i * (lam t * sDflow s a.realDriver (s.sign * u.pos i) t) /
            (lam t * sGap s a.realDriver (s.sign * u.pos i) t)) atTop
            (𝓝 (sideD c (s.sign * u.pos i))) := by
        intro i
        have h1 := ((hD_lim _ (hray i)).const_mul (u.pos i)).div (hgap_lim _ (hray i))
          (hHpos (u.pos i) (hu.2 i)).ne'
        have hval_eq : u.pos i * deriv q.realInv (s.sign * u.pos i) /
            (s.sign * q.realInv (s.sign * u.pos i)) = sideD c (s.sign * u.pos i) := by
          rw [sideD_eq_single hmid.2.1 hmid.1 hdisj (hray i)]
          obtain ⟨hq, hqside, hqbase⟩ := full_ray_pocket hmid.2.1 hmid.1 hdisj
          have hxbase : realPt (s.sign * u.pos i) ∈ q.base := by rw [hqbase]; exact ⟨_, hray i, rfl⟩
          obtain ⟨_, ⟨y₀, hy₀ray, rfl⟩, hwchart⟩ := hxbase
          obtain ⟨d, hdpos, -, hdi⟩ := N6_6.realDerivatives hq.1 hy₀ray hwchart
          have hd_pos : 0 < deriv q.realInv (s.sign * u.pos i) := by rw [hdi.deriv]; exact inv_pos.2 hdpos
          have hpos_val : 0 < u.pos i * deriv q.realInv (s.sign * u.pos i) /
              (s.sign * q.realInv (s.sign * u.pos i)) :=
            div_pos (mul_pos (hu.2 i) hd_pos) (hHpos (u.pos i) (hu.2 i))
          rw [← abs_of_pos hpos_val]
          simp only [abs_div, abs_mul, Side.abs_sign, one_mul]
          rfl
        rwa [hval_eq] at h1
      have hF_lim : Tendsto (fun t : ℝ≥0 =>
          Profile.shoreF k u.bottom u.diff
            (fun i => u.pos i * (lam t * sDflow s a.realDriver (s.sign * u.pos i) t) /
              (lam t * sGap s a.realDriver (s.sign * u.pos i) t))
            (fun i => lam t * sGap s a.realDriver (s.sign * u.pos i) t)) atTop
          (𝓝 (profileShoreF k u s c)) := by
        unfold profileShoreF Profile.shoreF
        refine ((tendsto_finsetProd _ fun i _ => ?_).mul
          (tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ => ?_)).mul
          (tendsto_finsetProd _ fun i _ => ?_)
        · exact (hD_lim_u i).rpow_const (Or.inl (sideD_pos_of_avoid hmid.2.1 hmid.1 hdisj (hray i)).ne')
        · split_ifs with hij
          · have hsub_pos : 0 < 1 - (s.sign * q.realInv (s.sign * u.pos i)) /
                (s.sign * q.realInv (s.sign * u.pos j)) :=
              sub_pos.2 ((div_lt_one (hHpos (u.pos j) (hu.2 j))).2 (hHmono (hu.2 i) (hu.2 j) (hu.1 hij)))
            exact (tendsto_const_nhds.sub ((hgap_lim _ (hray i)).div (hgap_lim _ (hray j))
              (hHpos (u.pos j) (hu.2 j)).ne')).rpow_const (Or.inl hsub_pos.ne')
          · exact tendsto_const_nhds
        · exact (hgap_lim _ (hray i)).rpow_const (Or.inl (hHpos (u.pos i) (hu.2 i)).ne')
      have hP4_lim : Tendsto (fun t : ℝ≥0 =>
          ∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Rs t) ^ (u.diff i / k))
          atTop (𝓝 1) := by
        simpa only [Finset.prod_const_one] using
          tendsto_finsetProd (Finset.univ : Finset u.Idx)
            (f := fun i (t : ℝ≥0) => (1 + sGap s a.realDriver (s.sign * u.pos i) t / Rs t) ^ (u.diff i / k))
            (a := fun _ => (1 : ℝ)) fun i _ => by
              simpa only [add_zero, Real.one_rpow] using
                ((tendsto_const_nhds (x := (1 : ℝ))).add (hgap_div_Rs _ (hray i))).rpow_const
                  (p := u.diff i / k) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
      have hP5_lim : Tendsto (fun t : ℝ≥0 =>
          ∏ i : u.Idx, (1 + sGap s a.realDriver (s.sign * u.pos i) t / Gs t) ^ (u.diff i * ρ_opp / (2 * k)))
          atTop (𝓝 1) := by
        simpa only [Finset.prod_const_one] using
          tendsto_finsetProd (Finset.univ : Finset u.Idx)
            (f := fun i (t : ℝ≥0) => (1 + sGap s a.realDriver (s.sign * u.pos i) t / Gs t) ^ (u.diff i * ρ_opp / (2 * k)))
            (a := fun _ => (1 : ℝ)) fun i _ => by
              simpa only [add_zero, Real.one_rpow] using
                ((tendsto_const_nhds (x := (1 : ℝ))).add (hgap_div_Gs _ (hray i))).rpow_const
                  (p := u.diff i * ρ_opp / (2 * k)) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
      have htot := ((hF_lim.const_mul (∏ i : u.Idx, u.pos i ^ (-hExponent k (u.diff i)))).mul hP4_lim).mul hP5_lim
      simpa only [mul_one] using htot
    -- The scales of `u₁ s` and `u₂ s` are IDENTICAL because `u₁.bottom = u₂.bottom`, `u₁.top = u₂.top`, `openWeight u₁ = openWeight u₂`!
    have hL1 := hfac_wall (u₁ s) (hu₁ s hsreq) (openWeight p u₁ s.opp)
    have hL2 := hfac_wall (u₂ s) (hu₂ s hsreq) (openWeight p u₂ s.opp)
    have hΔ_eq : (∑ i : (u₁ s).Idx, (u₁ s).diff i) = ∑ i : (u₂ s).Idx, (u₂ s).diff i := by
      have := hsep_eq s; simp only [sepSum, hsreq, ↓reduceIte] at this; exact this
    have hpos_den : 0 < (∏ i : (u₁ s).Idx, (u₁ s).pos i ^ (-hExponent k ((u₁ s).diff i))) *
        profileShoreF k (u₁ s) s c :=
      mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos ((hu₁ s hsreq).2 i) _)
        (profileShoreF_pos (hu₁ s hsreq) hmid.2.1 hmid.1 hdisj)
    have hdiv := hL2.div hL1 hpos_den.ne'
    have hlim_div_eq :
        ((∏ i : (u₂ s).Idx, (u₂ s).pos i ^ (-hExponent k ((u₂ s).diff i))) * profileShoreF k (u₂ s) s c) /
        ((∏ i : (u₁ s).Idx, (u₁ s).pos i ^ (-hExponent k ((u₁ s).diff i))) * profileShoreF k (u₁ s) s c) =
        ((∏ i : (u₂ s).Idx, (u₂ s).pos i ^ (-hExponent k ((u₂ s).diff i))) /
         (∏ i : (u₁ s).Idx, (u₁ s).pos i ^ (-hExponent k ((u₁ s).diff i)))) *
        (profileShoreF k (u₂ s) s c / profileShoreF k (u₁ s) s c) :=
      mul_div_mul_comm _ _ _ _
    rw [hlim_div_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hlam_pos, hRs_pos, hGs_pos] with t hlt hRt hGt
    rw [hbot s hsreq, htop s hsreq, hΔ_eq, hopen_eq s.opp]
    have hsc_ne : (lam t ^ (-(hExponent k (u₂ s).top - hExponent k (u₂ s).bottom)) *
        Rs t ^ ((∑ i : (u₂ s).Idx, (u₂ s).diff i) / k) *
        Gs t ^ ((∑ i : (u₂ s).Idx, (u₂ s).diff i) * openWeight p u₂ s.opp / (2 * k))) ≠ 0 :=
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hlt _) (Real.rpow_pos_of_pos hRt _))
        (Real.rpow_pos_of_pos hGt _)).ne'
    exact div_div_div_cancel_right₀ hsc_ne _ _
  -- Cross-shore ratio tends to `1` when both shores are required!
  have hcross_ratio : p.required .left ∧ p.required .right →
      Tendsto (fun t : ℝ≥0 =>
          crossMart k (u₂ .left) (u₂ .right) a.realDriver t /
          crossMart k (u₁ .left) (u₁ .right) a.realDriver t) atTop (𝓝 1) := by
    rintro ⟨hLreq, hRreq⟩
    obtain ⟨hpartL, lamL, hlamL_pos, hgapL_lim, -, hdrvL_lim⟩ :=
      tendsto_side_loewner hgen hs hlife hW hW0 hmid.1 hmid.2.1 (hmid.2.2.2 .left hLreq)
    obtain ⟨hpartR, lamR, hlamR_pos, hgapR_lim, -, hdrvR_lim⟩ :=
      tendsto_side_loewner hgen hs hlife hW hW0 hmid.1 hmid.2.1 (hmid.2.2.2 .right hRreq)
    set Gs : ℝ≥0 → ℝ := fun t => rightImg a.realDriver 0 t - limg a.realDriver 0 t
    have hGs_ge_L : ∀ t : ℝ≥0, (a.W t - limg a.realDriver 0 t) ≤ Gs t := fun t => by
      have hR0 : a.W t ≤ rightImg a.realDriver 0 t := by
        have := le_rightImg hWr 0 t.coe_nonneg
        rwa [realDriver_coe a.toDrive t] at this
      dsimp only [Gs]; linarith
    have hGs_ge_R : ∀ t : ℝ≥0, (rightImg a.realDriver 0 t - a.W t) ≤ Gs t := fun t => by
      have hL0 : limg a.realDriver 0 t ≤ a.W t := by
        unfold limg
        have := le_rightImg (w := fun r => -a.realDriver r) hWr.neg 0 t.coe_nonneg
        change -a.realDriver ↑t ≤ rightImg (fun r => -a.realDriver r) 0 ↑t at this
        rw [realDriver_coe a.toDrive t] at this; rw [neg_zero]; linarith
      dsimp only [Gs]; linarith
    have hRsL_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < a.W t - limg a.realDriver 0 t := by
      filter_upwards [hlamL_pos, hdrvL_lim.eventually_gt_atTop 0] with t hl hld
      have : 0 < Side.left.sign * (sImg .left a.realDriver 0 t - a.W t) := pos_of_mul_pos_right hld hl.le
      simp only [Side.sign, sImg] at this; linarith
    have hRsR_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < rightImg a.realDriver 0 t - a.W t := by
      filter_upwards [hlamR_pos, hdrvR_lim.eventually_gt_atTop 0] with t hl hld
      have : 0 < Side.right.sign * (sImg .right a.realDriver 0 t - a.W t) := pos_of_mul_pos_right hld hl.le
      simp only [Side.sign, sImg, one_mul] at this; exact this
    have hGs_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < Gs t :=
      hRsR_pos.mono fun t ht => lt_of_lt_of_le ht (hGs_ge_R t)
    have hL_div_Gs : ∀ x : ℝ, 0 < x →
        Tendsto (fun t : ℝ≥0 => sGap .left a.realDriver (-x) t / Gs t) atTop (𝓝 0) := by
      intro x hx
      have hxray : -x ∈ Side.left.ray := by show 0 < (-1 : ℝ) * -x; linarith
      have h1 : Tendsto (fun t : ℝ≥0 => sGap .left a.realDriver (-x) t / (a.W t - limg a.realDriver 0 t))
          atTop (𝓝 0) := by
        have h' := (hgapL_lim (-x) hxray).div_atTop hdrvL_lim
        refine h'.congr' ?_
        filter_upwards [hlamL_pos] with t hl
        rw [mul_div_mul_left _ _ hl.ne']
        simp [Side.sign, sImg]
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · exact div_nonneg (hpartL t (-x) hxray).2.le (by
          have h1' : a.W t ≤ rightImg a.realDriver 0 t := by
            have := le_rightImg hWr 0 t.coe_nonneg
            rwa [realDriver_coe a.toDrive t] at this
          have h2' : limg a.realDriver 0 t ≤ a.W t := by
            unfold limg
            have := le_rightImg (w := fun r => -a.realDriver r) hWr.neg 0 t.coe_nonneg
            change -a.realDriver ↑t ≤ rightImg (fun r => -a.realDriver r) 0 ↑t at this
            rw [realDriver_coe a.toDrive t] at this; rw [neg_zero]; linarith
          dsimp only [Gs]; linarith)
      · filter_upwards [hRsL_pos] with t ht
        exact div_le_div_of_nonneg_left (hpartL t (-x) hxray).2.le ht (hGs_ge_L t)
    have hR_div_Gs : ∀ x : ℝ, 0 < x →
        Tendsto (fun t : ℝ≥0 => sGap .right a.realDriver x t / Gs t) atTop (𝓝 0) := by
      intro x hx
      have hxray : x ∈ Side.right.ray := by show 0 < (1 : ℝ) * x; linarith
      have h1 : Tendsto (fun t : ℝ≥0 => sGap .right a.realDriver x t / (rightImg a.realDriver 0 t - a.W t))
          atTop (𝓝 0) := by
        have h' := (hgapR_lim x hxray).div_atTop hdrvR_lim
        refine h'.congr' ?_
        filter_upwards [hlamR_pos] with t hl
        rw [mul_div_mul_left _ _ hl.ne']
        simp [Side.sign, sImg]
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · exact div_nonneg (hpartR t x hxray).2.le (by
          have h1' : a.W t ≤ rightImg a.realDriver 0 t := by
            have := le_rightImg hWr 0 t.coe_nonneg
            rwa [realDriver_coe a.toDrive t] at this
          have h2' : limg a.realDriver 0 t ≤ a.W t := by
            unfold limg
            have := le_rightImg (w := fun r => -a.realDriver r) hWr.neg 0 t.coe_nonneg
            change -a.realDriver ↑t ≤ rightImg (fun r => -a.realDriver r) 0 ↑t at this
            rw [realDriver_coe a.toDrive t] at this; rw [neg_zero]; linarith
          dsimp only [Gs]; linarith)
      · filter_upwards [hRsR_pos] with t ht
        exact div_le_div_of_nonneg_left (hpartR t x hxray).2.le ht (hGs_ge_R t)
    have hcross_fac : ∀ (uL uR : Wall) (huL : uL.valid) (huR : uR.valid),
        let ΔL := ∑ i : uL.Idx, uL.diff i
        let ΔR := ∑ j : uR.Idx, uR.diff j
        Tendsto (fun t : ℝ≥0 => crossMart k uL uR a.realDriver t / Gs t ^ (ΔL * ΔR / (2 * k)))
          atTop (𝓝 1) := by
      intro uL uR huL huR ΔL ΔR
      have hrew : ∀ᶠ t : ℝ≥0 in atTop,
          crossMart k uL uR a.realDriver t / Gs t ^ (ΔL * ΔR / (2 * k)) =
          ∏ i : uL.Idx, ∏ j : uR.Idx,
            (1 + sGap .left a.realDriver (-uL.pos i) t / Gs t +
                 sGap .right a.realDriver (uR.pos j) t / Gs t) ^ (uL.diff i * uR.diff j / (2 * k)) := by
        filter_upwards [hGs_pos] with t hGt
        have hterm : ∀ (i : uL.Idx) (j : uR.Idx),
            |sImg .right a.realDriver (uR.pos j) t - sImg .left a.realDriver (-uL.pos i) t| =
            Gs t * (1 + sGap .left a.realDriver (-uL.pos i) t / Gs t +
              sGap .right a.realDriver (uR.pos j) t / Gs t) := fun i j => by
          have hsum : Gs t + sGap .left a.realDriver (-uL.pos i) t + sGap .right a.realDriver (uR.pos j) t =
              sImg .right a.realDriver (uR.pos j) t - sImg .left a.realDriver (-uL.pos i) t := by
            simp only [Gs, sGap, sImg, Side.sign]; ring
          have hpos : 0 < sImg .right a.realDriver (uR.pos j) t - sImg .left a.realDriver (-uL.pos i) t := by
            rw [← hsum]
            exact add_pos (add_pos hGt (hpartL t _ (show 0 < (-1 : ℝ) * -uL.pos i by linarith [huL.2 i])).2)
              (hpartR t _ (show 0 < (1 : ℝ) * uR.pos j by linarith [huR.2 j])).2
          rw [abs_of_pos hpos, ← hsum]; field_simp [hGt.ne']
        have hsplit : crossMart k uL uR a.realDriver t =
            Gs t ^ (ΔL * ΔR / (2 * k)) *
            ∏ i : uL.Idx, ∏ j : uR.Idx,
              (1 + sGap .left a.realDriver (-uL.pos i) t / Gs t +
                   sGap .right a.realDriver (uR.pos j) t / Gs t) ^ (uL.diff i * uR.diff j / (2 * k)) := by
          unfold crossMart
          have h1 : ∀ (i : uL.Idx) (j : uR.Idx),
              |sImg .right a.realDriver (uR.pos j) t - sImg .left a.realDriver (-uL.pos i) t| ^
                (uL.diff i * uR.diff j / (2 * k)) =
              Gs t ^ (uL.diff i * uR.diff j / (2 * k)) *
              (1 + sGap .left a.realDriver (-uL.pos i) t / Gs t +
                   sGap .right a.realDriver (uR.pos j) t / Gs t) ^ (uL.diff i * uR.diff j / (2 * k)) := by
            intro i j
            have hL0 := (hpartL t _ (show 0 < (-1 : ℝ) * -uL.pos i by linarith [huL.2 i])).2.le
            have hR0 := (hpartR t _ (show 0 < (1 : ℝ) * uR.pos j by linarith [huR.2 j])).2.le
            rw [hterm i j, Real.mul_rpow hGt.le (by positivity)]
          simp_rw [h1, Finset.prod_mul_distrib]
          congr 1
          simp_rw [← Real.rpow_sum_of_pos hGt]
          congr 1
          simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
        rw [hsplit, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hGt _).ne']
      refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      simpa only [Finset.prod_const_one] using
        tendsto_finsetProd (Finset.univ : Finset uL.Idx)
          (f := fun i (t : ℝ≥0) => ∏ j : uR.Idx,
            (1 + sGap .left a.realDriver (-uL.pos i) t / Gs t +
                 sGap .right a.realDriver (uR.pos j) t / Gs t) ^ (uL.diff i * uR.diff j / (2 * k)))
          (a := fun _ => (1 : ℝ)) fun i _ => by
            simpa only [Finset.prod_const_one] using
              tendsto_finsetProd (Finset.univ : Finset uR.Idx)
                (f := fun j (t : ℝ≥0) =>
                  (1 + sGap .left a.realDriver (-uL.pos i) t / Gs t +
                       sGap .right a.realDriver (uR.pos j) t / Gs t) ^ (uL.diff i * uR.diff j / (2 * k)))
                (a := fun _ => (1 : ℝ)) fun j _ => by
                  simpa only [add_zero, Real.one_rpow] using
                    (((tendsto_const_nhds (x := (1 : ℝ))).add (hL_div_Gs _ (huL.2 i))).add
                      (hR_div_Gs _ (huR.2 j))).rpow_const
                        (p := uL.diff i * uR.diff j / (2 * k))
                        (Or.inl (by norm_num : (1 : ℝ) + 0 + 0 ≠ 0))
    have h1 := hcross_fac (u₁ .left) (u₁ .right) (hu₁ .left hLreq) (hu₁ .right hRreq)
    have h2 := hcross_fac (u₂ .left) (u₂ .right) (hu₂ .left hLreq) (hu₂ .right hRreq)
    have hΔL : (∑ i : (u₁ .left).Idx, (u₁ .left).diff i) = ∑ i : (u₂ .left).Idx, (u₂ .left).diff i := by
      have := hsep_eq .left; simp only [sepSum, hLreq, ↓reduceIte] at this; exact this
    have hΔR : (∑ j : (u₁ .right).Idx, (u₁ .right).diff j) = ∑ j : (u₂ .right).Idx, (u₂ .right).diff j := by
      have := hsep_eq .right; simp only [sepSum, hRreq, ↓reduceIte] at this; exact this
    have hdiv := h2.div h1 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hGs_pos] with t hGt
    rw [hΔL, hΔR]
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hGt _).ne' _ _
  -- Combine left shore, right shore, cross factor, and normalize by `t = 0`!
  have hL_tot : Tendsto (fun t : ℝ≥0 =>
      (if p.required .left then shoreMart k (u₂ .left) .left (openWeight p u₂ .right) a.realDriver t else 1) /
      (if p.required .left then shoreMart k (u₁ .left) .left (openWeight p u₁ .right) a.realDriver t else 1))
      atTop (𝓝 (
        ((if p.required .left then ∏ i : (u₂ .left).Idx, (u₂ .left).pos i ^ (-hExponent k ((u₂ .left).diff i)) else 1) /
         (if p.required .left then ∏ i : (u₁ .left).Idx, (u₁ .left).pos i ^ (-hExponent k ((u₁ .left).diff i)) else 1)) *
        ((if p.required .left then profileShoreF k (u₂ .left) .left a.path else 1) /
         (if p.required .left then profileShoreF k (u₁ .left) .left a.path else 1)))) := by
    by_cases hL : p.required .left
    · simp only [hL, ↓reduceIte]; exact hshore_ratio .left hL
    · simp [hL]
  have hR_tot : Tendsto (fun t : ℝ≥0 =>
      (if p.required .right then shoreMart k (u₂ .right) .right (openWeight p u₂ .left) a.realDriver t else 1) /
      (if p.required .right then shoreMart k (u₁ .right) .right (openWeight p u₁ .left) a.realDriver t else 1))
      atTop (𝓝 (
        ((if p.required .right then ∏ i : (u₂ .right).Idx, (u₂ .right).pos i ^ (-hExponent k ((u₂ .right).diff i)) else 1) /
         (if p.required .right then ∏ i : (u₁ .right).Idx, (u₁ .right).pos i ^ (-hExponent k ((u₁ .right).diff i)) else 1)) *
        ((if p.required .right then profileShoreF k (u₂ .right) .right a.path else 1) /
         (if p.required .right then profileShoreF k (u₁ .right) .right a.path else 1)))) := by
    by_cases hR : p.required .right
    · simp only [hR, ↓reduceIte]; exact hshore_ratio .right hR
    · simp [hR]
  have hC_tot : Tendsto (fun t : ℝ≥0 =>
      (if p.required .left ∧ p.required .right then crossMart k (u₂ .left) (u₂ .right) a.realDriver t else 1) /
      (if p.required .left ∧ p.required .right then crossMart k (u₁ .left) (u₁ .right) a.realDriver t else 1))
      atTop (𝓝 1) := by
    by_cases hLR : p.required .left ∧ p.required .right
    · simp only [hLR]; exact hcross_ratio hLR
    · simp [hLR]
  have hnum := ((hL_tot.mul hR_tot).mul hC_tot).div_const (martVal0 p k u₂ / martVal0 p k u₁)
  have hlim_eq :
      (((if p.required .left then ∏ i : (u₂ .left).Idx, (u₂ .left).pos i ^ (-hExponent k ((u₂ .left).diff i)) else 1) /
        (if p.required .left then ∏ i : (u₁ .left).Idx, (u₁ .left).pos i ^ (-hExponent k ((u₁ .left).diff i)) else 1)) *
       ((if p.required .left then profileShoreF k (u₂ .left) .left a.path else 1) /
        (if p.required .left then profileShoreF k (u₁ .left) .left a.path else 1)) *
       (((if p.required .right then ∏ i : (u₂ .right).Idx, (u₂ .right).pos i ^ (-hExponent k ((u₂ .right).diff i)) else 1) /
         (if p.required .right then ∏ i : (u₁ .right).Idx, (u₁ .right).pos i ^ (-hExponent k ((u₁ .right).diff i)) else 1)) *
        ((if p.required .right then profileShoreF k (u₂ .right) .right a.path else 1) /
         (if p.required .right then profileShoreF k (u₁ .right) .right a.path else 1))) *
       1 / (martVal0 p k u₂ / martVal0 p k u₁)) =
      constScale p k u₁ u₂ * (profileF p k u₂ a.path / profileF p k u₁ a.path) := by
    unfold constScale profileF
    ring
  rw [hlim_eq] at hnum
  refine hnum.congr fun t => ?_
  unfold martRatio
  rw [martVal_zero_eq hu₁ hWr hWr0, martVal_zero_eq hu₂ hWr hWr0]
  unfold martVal
  simp only [mul_div_mul_comm]

end IGBlueprint.Lib.N7_2LoewnerLim
