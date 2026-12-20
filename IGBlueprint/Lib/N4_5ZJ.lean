import IGBlueprint.Lib.N4_5ZI
import InteractingSLE.Spec.Dimension.TraceBridge
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 4.5, the jump limits (d): the driver and the opposite side

* `psi_re`: on `|y| < r_s` the renormalized boundary value `λ_s b_s(y) + μ_s` is `Re ψ_s(y)`.
* **`traced_ne_zero`**: at a real chart point already traced at a time `t < s`, the boundary
  value of the forward map is not `0`: otherwise the pocket would approach the tip `η s`.
* **`sign_bval`**: for every fixed `Y`, eventually `σ b_s(Y) > 0`, `σ` the sign of the side
  (the boundary values are continuous through `ψ_s`, do not vanish, and are of sign `σ` at `σ`).
* **`mu_bot` / `mu_top`**: `μ_s → ⊥` on a right pocket, `μ_s → ⊤` on a left pocket.
* `driver_lim`, `opp_left_lim`, `opp_right_lim`: the limits of the jumps of the driver and of the
  force points of the opposite side, as in `N4_5ZI.espec`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ZJ

open IGBlueprint IGBlueprint.Lib.N4_5W IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZH
  IGBlueprint.Lib.N4_5ZI
open QuantumZipper (fwdMap fwdHull IsForwardSol)

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

variable {a : Stage} {p : Pocket}

/-- **The renormalized boundary value is the real part of `ψ_s`.** -/
theorem psi_re {s : ℝ≥0} {R : ℝ}
    (hBL : ∀ x : ℝ, |x| < R → ∃ v : ℝ, Tendsto (fun z =>
      fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
        (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ)))
    {ψ : ℂ → ℂ} (heq : ∀ z ∈ QH, ψ z = (lamF a p s : ℂ) *
      fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z) + muF a p s)
    (hU : IGBlueprint.Lib.N4_5X.Univ ψ R) {y : ℝ} (hy : |y| < R) :
    lamF a p s * bval a p s y + muF a p s = (ψ y).re := by
  obtain ⟨v, hv⟩ := hBL y hy
  have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
  have hb : bval a p s y = v := by
    simp only [bval]; rw [hv.limUnder_eq]; simp
  have hmem : (y : ℂ) ∈ QHb ∩ ball 0 R :=
    ⟨by show 0 ≤ (y : ℂ).im; simp, by simpa using hy⟩
  have hc : Tendsto ψ (𝓝[QH] (y : ℂ)) (𝓝 (ψ y)) := by
    refine (hU.2.2.2.1 _ hmem).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
    exact inter_mem (mem_of_superset self_mem_nhdsWithin fun z (hz : 0 < z.im) =>
      (show 0 ≤ z.im from hz.le))
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hmem.2))
  have hc' : Tendsto ψ (𝓝[QH] (y : ℂ)) (𝓝 ((lamF a p s : ℂ) * v + muF a p s)) := by
    refine (((hv.const_mul _).add_const _)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (heq z hz).symm
  rw [tendsto_nhds_unique hc hc', hb]
  simp

theorem continuous_drv (hW : Continuous fun r : ℝ => a.W r.toNNReal) : Continuous a.W := by
  have e : a.W = (fun r : ℝ => a.W r.toNNReal) ∘ (fun s : ℝ≥0 => (s : ℝ)) := by
    funext s; simp
  rw [e]; exact hW.comp NNReal.continuous_coe

/-- **A traced chart point does not carry the boundary value `0`.** -/
theorem traced_ne_zero (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) {s t : ℝ≥0} (hts : t < s) (hsl : (s : ℝ≥0∞) < a.life) {Y : ℝ}
    (hpole : p.chart (pt (Y : ℂ)) ≠ pole)
    (hYt : value (p.chart (pt (Y : ℂ))) ∈ a.η '' Icc 0 t)
    (hout : ∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) :
    ¬ Tendsto (fun z => fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
      (𝓝[QH] (Y : ℂ)) (𝓝 0) := by
  intro hv
  set W : ℝ → ℝ := fun r : ℝ => a.W r.toNNReal
  obtain ⟨-, hφH, -, -, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  have hz : ∀ z ∈ QH, localCoord p.chart z ∈ QH \ fwdHull W (s : ℝ) := fun z hz =>
    ⟨hφH hz, hout z hz⟩
  have h1 : Tendsto (fun z => fwdMap W (s : ℝ) (localCoord p.chart z)) (𝓝[QH] (Y : ℂ))
      (𝓝[QH] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hv, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hzq
    exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW s.coe_nonneg (hz z hzq)
  have htip := InteractingSLE.IsGeneratingTrace.tendsto_fwdMapInv_tip hgen.1
    (continuous_drv hW).continuousOn hW0 (t := s) hsl
  have h2 : Tendsto (localCoord p.chart) (𝓝[QH] (Y : ℂ)) (𝓝 (a.η s)) := by
    refine (htip.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hzq
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW (by simp only [W, Real.toNNReal_zero, hW0])
      s.coe_nonneg (hz z hzq)
  have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot Y
  have he := tendsto_nhds_unique h2 (IGBlueprint.Lib.N4_5ZD.chart_tendsto hp hpole)
  obtain ⟨t', ht', ht'e⟩ := hYt
  have := hs.1 hsl (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (ht'.2.trans hts.le)) hsl)
    (he.trans ht'e.symm)
  rw [this] at hts
  exact absurd (lt_of_lt_of_le hts ht'.2) (lt_irrefl _)

/-- The sign of the forward map at a real start of sign `σ`. -/
theorem sign_fwd (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (q : Side)
    {x : ℝ} {s : ℝ≥0} {u : ℝ → ℂ} (hu : IsForwardSol (fun r : ℝ => a.W r.toNNReal) (x : ℂ) s u)
    (hx : 0 < q.sign * x) :
    0 < q.sign * (fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) x).re := by
  have hW0' : (fun r : ℝ => a.W r.toNNReal) 0 = 0 := by simp only [Real.toNNReal_zero, hW0]
  cases q
  · simp only [Side.sign] at hx ⊢
    have := re_neg_of_alive hW hW0' s.coe_nonneg hu (by linarith)
    linarith
  · simp only [Side.sign, one_mul] at hx ⊢
    exact re_pos_of_alive hW hW0' s.coe_nonneg hu hx

theorem sign_mem_ray (q : Side) : q.sign ∈ q.ray := by
  show 0 < q.sign * q.sign
  rw [sign_sq]; exact one_pos

theorem abs_sign (q : Side) : |q.sign| = 1 := by cases q <;> simp [Side.sign]

/-- **The sign of the boundary values**: for every fixed `Y`, eventually `σ b_s(Y) > 0`. -/
theorem sign_bval (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (Y : ℝ) :
    ∀ᶠ s : ℝ≥0 in lc a p, 0 < p.side.sign * bval a p s Y := by
  set σ := p.side.sign
  set R : ℝ := |Y| + 2
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨t₀, ht₀, htr⟩ := IGBlueprint.Lib.N4_5ZF.opp_time hp hgen hl hs hR0
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  have hlt : ∀ᶠ s : ℝ≥0 in lc a p, t₀ < s := by
    have : Ioi (t₀ : ℝ≥0∞) ∈ 𝓝[<] closeTime a p :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht₀)
    filter_upwards [Filter.preimage_mem_comap this] with s hs'
    exact ENNReal.coe_lt_coe.1 hs'
  have hcl : ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < closeTime a p :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  filter_upwards [hr.eventually_gt_atTop R, hev, hlt, hcl] with s hRs hsv hts hsc
  obtain ⟨hout, hBL⟩ := hsv
  have h1 : 1 < r s := by
    have : (1 : ℝ) < R := by simp only [R]; linarith [abs_nonneg Y]
    linarith
  obtain ⟨ψ, hlam, heq, hU⟩ := flow_univ a p hp hW s h1 hout hBL
  -- the renormalized boundary value on `[-R, R]`
  set g : ℝ → ℝ := fun y => p.side.sign * ((ψ y).re - muF a p s)
  have hg : ∀ y, |y| ≤ R → g y = lamF a p s * (σ * bval a p s y) := by
    intro y hy
    simp only [g]
    rw [← psi_re hBL heq hU (lt_of_le_of_lt hy hRs)]
    ring
  have hgc : ContinuousOn g (Icc (-R) R) := by
    refine continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const)
    refine Complex.continuous_re.comp_continuousOn (hU.2.2.2.1.comp
      Complex.continuous_ofReal.continuousOn fun y hy => ⟨?_, ?_⟩)
    · show 0 ≤ (y : ℂ).im; simp
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt (abs_le.2 hy) hRs
  -- the boundary values do not vanish on `[-R, R]`
  have hne : ∀ y, |y| ≤ R → bval a p s y ≠ 0 := by
    intro y hy h0
    by_cases hyr : y ∈ p.side.ray
    · obtain ⟨u, hu, hb⟩ := bval_base_at hp hW hW0 hout hyr
      rw [← QuantumZipper.ASep.fwdMap_eq_any hu ⟨s.coe_nonneg, le_rfl⟩] at hb
      have := sign_fwd hW hW0 p.side hu (base_pt hp hyr).2
      rw [← hb, h0, mul_zero] at this
      exact lt_irrefl _ this
    · obtain ⟨hpole, hyt⟩ := htr y hy hyr
      obtain ⟨v, hv⟩ := hBL y (lt_of_le_of_lt hy hRs)
      have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
      have hb : bval a p s y = v := by
        simp only [bval]; rw [hv.limUnder_eq]; simp
      rw [hb] at h0
      rw [h0, Complex.ofReal_zero] at hv
      exact traced_ne_zero hp hgen hs hW hW0 hts (IGBlueprint.Lib.N4_5ZE.lt_life hp hgen hsc)
        hpole hyt hout hv
  -- the value at `σ`
  have hσR : |σ| ≤ R := by rw [abs_sign]; simp only [R]; linarith [abs_nonneg Y]
  have hYR : |Y| ≤ R := by simp only [R]; linarith
  have hσ : 0 < σ * bval a p s σ := by
    obtain ⟨u, hu, hb⟩ := bval_base_at hp hW hW0 hout (sign_mem_ray p.side)
    rw [← QuantumZipper.ASep.fwdMap_eq_any hu ⟨s.coe_nonneg, le_rfl⟩] at hb
    have := sign_fwd hW hW0 p.side hu (base_pt hp (sign_mem_ray p.side)).2
    rw [← hb] at this
    exact this
  by_contra hY
  push Not at hY
  have hsub : uIcc σ Y ⊆ Icc (-R) R := uIcc_subset_Icc (abs_le.1 hσR) (abs_le.1 hYR)
  have hgσ : 0 < g σ := by rw [hg σ hσR]; exact mul_pos hlam hσ
  have hgY : g Y ≤ 0 := by rw [hg Y hYR]; exact mul_nonpos_of_nonneg_of_nonpos hlam.le hY
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_uIcc (hgc.mono hsub)
    (show (0 : ℝ) ∈ uIcc (g σ) (g Y) from mem_uIcc.2 (Or.inr ⟨hgY, hgσ.le⟩))
  have hcR : |c| ≤ R := abs_le.2 (hsub hc)
  rw [hg c hcR] at hgc0
  have hσ1 : σ ≠ 0 := by
    intro h; have := abs_sign p.side; rw [show p.side.sign = σ from rfl, h] at this; simp at this
  rcases mul_eq_zero.1 hgc0 with h | h
  · exact absurd h hlam.ne'
  · exact hne c hcR ((mul_eq_zero.1 h).elim (fun h' => absurd h' hσ1) id)

/-! ### The limits of the driver and of the opposite side -/

open IGBlueprint.Lib.N4_5ZG

/-- The renormalized boundary values converge to the identity. -/
theorem psi_lim (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (Y : ℝ) :
    Tendsto (fun s => lamF a p s * bval a p s Y + muF a p s) (lc a p) (𝓝 Y) :=
  EReal.tendsto_coe.1 (jump_of_bval hp hgen hs hl hW hW0 (J := fun s => bval a p s Y)
    (Eventually.of_forall fun _ => rfl))

/-- **On a right pocket, a jump below `μ_s` tends to `⊥`.** -/
theorem lim_bot (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (hsd : p.side = .right)
    {f : ℝ≥0 → ℝ} (hf : ∀ s, f s ≤ 0) :
    Tendsto (fun s => ((lamF a p s * f s + muF a p s : ℝ) : EReal)) (lc a p) (𝓝 ⊥) := by
  refine tendsto_bot_of_le (ψ := fun s Y => lamF a p s * bval a p s Y + muF a p s)
    (psi_lim hp hgen hs hl hW hW0) fun Y => ?_
  filter_upwards [sign_bval hp hgen hs hl hW hW0 Y, lam_pos hp hgen hs hl hW hW0] with s h1 h2
  rw [hsd, Side.sign, one_mul] at h1
  have := mul_nonpos_of_nonneg_of_nonpos h2.le (hf s)
  have := mul_pos h2 h1
  linarith

/-- **On a left pocket, a jump above `μ_s` tends to `⊤`.** -/
theorem lim_top (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (hsd : p.side = .left)
    {f : ℝ≥0 → ℝ} (hf : ∀ s, 0 ≤ f s) :
    Tendsto (fun s => ((lamF a p s * f s + muF a p s : ℝ) : EReal)) (lc a p) (𝓝 ⊤) := by
  refine tendsto_top_of_ge (ψ := fun s Y => lamF a p s * bval a p s Y + muF a p s)
    (psi_lim hp hgen hs hl hW hW0) fun Y => ?_
  filter_upwards [sign_bval hp hgen hs hl hW hW0 Y, lam_pos hp hgen hs hl hW hW0] with s h1 h2
  rw [hsd, Side.sign] at h1
  have := mul_nonneg h2.le (hf s)
  have := mul_pos h2 (show 0 < -bval a p s Y by linarith)
  linarith

/-- **The jump of the driver** tends to `⊥` on a right pocket and to `⊤` on a left pocket. -/
theorem driver_lim (w : Word) (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) :
    Tendsto (Jr w a p (Sum.inl ())) (lc a p) (𝓝 (espec w p (Sum.inl ()))) := by
  cases hsd : p.side
  · simp only [espec, hsd, Sum.elim_inl]
    exact lim_top hp hgen hs hl hW hW0 hsd fun s => le_of_eq (by simp [fjumps])
  · simp only [espec, hsd, Sum.elim_inl]
    exact lim_bot hp hgen hs hl hW hW0 hsd fun s => le_of_eq (by simp [fjumps])

/-- **The jump of a left force point on a right pocket** tends to `⊥`. -/
theorem oppL_lim (w : Word) (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (hsd : p.side = .right)
    (i : Fin w.left.length) :
    Tendsto (Jr w a p (Sum.inr (Sum.inl i))) (lc a p) (𝓝 (espec w p (Sum.inr (Sum.inl i)))) := by
  simp only [espec, hsd, Sum.elim_inr, Sum.elim_inl]
  exact lim_bot hp hgen hs hl hW hW0 hsd fun s => min_le_left _ _

/-- **The jump of a right force point on a left pocket** tends to `⊤`. -/
theorem oppR_lim (w : Word) (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (hsd : p.side = .left)
    (i : Fin w.right.length) :
    Tendsto (Jr w a p (Sum.inr (Sum.inr i))) (lc a p) (𝓝 (espec w p (Sum.inr (Sum.inr i)))) := by
  simp only [espec, hsd, Sum.elim_inr]
  exact lim_top hp hgen hs hl hW hW0 hsd fun s => le_max_left _ _

/-! ### Condition (d) from the same-side points off the base -/

/-- **Condition (d) from the limits of the same-side force points off the base**: those between
the start and the base tend to `0`, those beyond the base to `⊤` (right pocket) or `⊥` (left
pocket). -/
theorem flowData6_of_offbase (k : ℝ) (w : Word) (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0)
    (htr : a.toDrive.transports w)
    (hRst : p.side = .right → ∀ i : Fin w.right.length,
      (∀ x ∈ p.side.ray, p.side.sign * max 0 (w.xR i) < p.side.sign * hR p x) →
        Tendsto (Jr w a p (Sum.inr (Sum.inr i))) (lc a p) (𝓝 ((0 : ℝ) : EReal)))
    (hRfar : p.side = .right → ∀ i : Fin w.right.length,
      (∀ x ∈ p.side.ray, p.side.sign * hR p x < p.side.sign * max 0 (w.xR i)) →
        Tendsto (Jr w a p (Sum.inr (Sum.inr i))) (lc a p) (𝓝 ⊤))
    (hLst : p.side = .left → ∀ i : Fin w.left.length,
      (∀ x ∈ p.side.ray, p.side.sign * min 0 (w.xL i) < p.side.sign * hR p x) →
        Tendsto (Jr w a p (Sum.inr (Sum.inl i))) (lc a p) (𝓝 ((0 : ℝ) : EReal)))
    (hLfar : p.side = .left → ∀ i : Fin w.left.length,
      (∀ x ∈ p.side.ray, p.side.sign * hR p x < p.side.sign * min 0 (w.xL i)) →
        Tendsto (Jr w a p (Sum.inr (Sum.inl i))) (lc a p) (𝓝 ⊥)) :
    IGBlueprint.Lib.N4_5ZF.FlowData6 k w a p := by
  refine flowData6_of_limits k w hp hgen hs hl hW hW0 fun j => ?_
  rcases j with u | i | i
  · exact driver_lim w hp hgen hs hl hW hW0
  · cases hsd : p.side
    · simp only [espec, hsd, Sum.elim_inr, Sum.elim_inl]
      rcases cls_cases hp (min 0 (w.xL i)) ((0 : ℝ) : EReal) ⊥ with
        ⟨y, hy, hyr, he⟩ | ⟨he, hst⟩ | ⟨he, hfar⟩
      · rw [he]
        have hb := base_pt hp hy
        have hneg := ray_left hsd hb.2
        have hm : min 0 (w.xL i) = w.xL i := by
          rw [hyr] at hneg
          exact min_eq_right (by by_contra hc; rw [min_eq_left (by linarith)] at hneg; linarith)
        rw [hyr, hm] at hb
        exact base_left hp hgen hs hl hW hW0 htr i hy hb.1 (ray_left hsd hb.2)
      · rw [he]; exact hLst hsd i hst
      · rw [he]; exact hLfar hsd i hfar
    · exact oppL_lim w hp hgen hs hl hW hW0 hsd i
  · cases hsd : p.side
    · exact oppR_lim w hp hgen hs hl hW hW0 hsd i
    · simp only [espec, hsd, Sum.elim_inr]
      rcases cls_cases hp (max 0 (w.xR i)) ((0 : ℝ) : EReal) ⊤ with
        ⟨y, hy, hyr, he⟩ | ⟨he, hst⟩ | ⟨he, hfar⟩
      · rw [he]
        have hb := base_pt hp hy
        have hpos := ray_right hsd hb.2
        have hm : max 0 (w.xR i) = w.xR i := by
          rw [hyr] at hpos
          exact max_eq_right (by by_contra hc; rw [max_eq_left (by linarith)] at hpos; linarith)
        rw [hyr, hm] at hb
        exact base_right hp hgen hs hl hW hW0 htr i hy hb.1 (ray_right hsd hb.2)
      · rw [he]; exact hRst hsd i hst
      · rw [he]; exact hRfar hsd i hfar

end IGBlueprint.Lib.N4_5ZJ
