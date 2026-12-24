import IGBlueprint.Lib.N11_4RnfFlw
import IGBlueprint.Lib.N11_4RnfInv
import IGBlueprint.Lib.N11_1RepConvFrame

/-! # Node 11.4, `FlowStep`: all points of the chart but one are seen

What the path hides after a late time `u` is an interval which is seen under a small angle at all later times. So in the chart it shrinks to
one point (or it goes to infinity). Near each other point the inverse of the flow after `u` is a chart at all late times, and so is the limit. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive continuous_shiftDrive shiftDrive_zero)
open InteractingSLE

namespace IGBlueprint.Lib.N11_4Rnf

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_4Rno
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

theorem arg_strict {p : ℂ} (hp : 0 < p.im) : StrictMono fun x : ℝ => (p - (x : ℝ)).arg :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_arg_sub hp) fun x => by
    refine div_pos hp (Complex.normSq_pos.2 fun e => ?_)
    have := congrArg Complex.im e
    simp at this
    exact hp.ne' this

theorem arg_cont {ι : Type*} {F : Filter ι} {N : ι → ℂ} {p : ℂ} (hp : 0 < p.im) (h : Tendsto N F (𝓝 p)) (y : ℝ) :
    Tendsto (fun i => (N i - (y : ℝ)).arg) F (𝓝 (p - (y : ℝ)).arg) :=
  ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hp.ne')))).tendsto).comp (h.sub_const _)

/-- The angle in the normalised chart. -/
theorem arg_scale (p : ℂ) {v c : ℝ} (hc : 0 < c) (y : ℝ) : ((p - (v : ℝ)) / (c : ℝ) - (y : ℝ)).arg = (p - ((c * y + v : ℝ) : ℂ)).arg := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have e : (p - (v : ℝ)) / (c : ℝ) - (y : ℝ) = ((c⁻¹ : ℝ) : ℂ) * (p - ((c * y + v : ℝ) : ℂ)) := by
    push_cast; field_simp; ring
  rw [e, Complex.arg_real_mul _ (inv_pos.2 hc)]

variable {a : Stage} {O : Set ℂ} {Y : ℂ → ℂ} {τ : ℝ≥0∞} {v c : ℝ≥0 → ℝ}

namespace Comp

variable (h : Comp a O Y τ v c)
include h

/-- **Near a point which is not the limit of the tip nothing is hidden after a late time.** -/
theorem gap {η : ℝ → ℂ} {z : ℂ} (hz : z ∈ O) (hr : Run a.toDrive.realDriver η τ z) {φ : ℝ}
    (hφ : Tendsto (fun s : ℝ≥0 => (fwdMap a.toDrive.realDriver s z).arg) (tail τ) (𝓝 φ)) {x : ℝ} (hx : (Y z - (x : ℝ)).arg ≠ φ) :
    ∃ (u : ℝ≥0) (δ : ℝ), 0 < u ∧ (u : ℝ≥0∞) < τ ∧ 0 < δ ∧ ∀ᶠ s in tail τ, 0 < c s ∧ ∀ y : ℝ, |y - x| < δ →
      c s * y + v s < bm (Dr a u) (s - u) ∨ bp (Dr a u) (s - u) < c s * y + v s := by
  have := tail_neBot h.tpos
  have hω : 0 < (Y z).im := h.bij.mapsTo hz
  set ψ := (Y z - (x : ℝ)).arg with hψ
  set ε := |φ - ψ| / 4 with hε
  have hε0 : 0 < ε := div_pos (abs_pos.2 (sub_ne_zero.2 hx.symm)) (by norm_num)
  obtain ⟨u₀, hu₀, hu₀τ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.tpos
  obtain ⟨u, hu1, hu2, hu3⟩ := ((hr.hid_small hε0).and ((tail_ge hu₀τ).and (tail_lt τ))).exists
  have hu0 : 0 < u := (ENNReal.coe_pos.1 hu₀).trans_le hu2
  obtain ⟨δ, hδ, hδ1⟩ := Metric.continuousAt_iff.1 ((continuous_arg_sub hω).continuousAt (x := x)) ε hε0
  have hd : ∀ y : ℝ, |y - x| ≤ δ / 2 → |(Y z - (y : ℝ)).arg - ψ| < ε := fun y hy => by
    have := hδ1 (x := y) (by rw [Real.dist_eq]; linarith)
    rwa [Real.dist_eq] at this
  have hl := abs_lt.1 (hd (x - δ / 2) (by rw [abs_le]; constructor <;> linarith))
  have hh := abs_lt.1 (hd (x + δ / 2) (by rw [abs_le]; constructor <;> linarith))
  refine ⟨u, δ / 2, hu0, hu3, half_pos hδ, ?_⟩
  filter_upwards [h.pos, tail_ge hu3, tail_lt τ, hφ.eventually (Ioo_mem_nhds (show φ - ε < φ by linarith) (show φ < φ + ε by linarith)),
    (arg_cont hω (h.conv z hz) (x - δ / 2)).eventually (lt_mem_nhds (show ψ - ε < _ by linarith)),
    (arg_cont hω (h.conv z hz) (x + δ / 2)).eventually (gt_mem_nhds (show _ < ψ + ε by linarith))] with s h1 h2 h3 h4 h5 h6
  rw [arg_scale _ h1] at h5 h6
  have h7 := hu1 s h2 h3
  obtain ⟨-, -, h8, h9, -⟩ := hr.sides h2 h3
  have hp : 0 < (fwdMap a.toDrive.realDriver s z).im := QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont s.coe_nonneg (h.off s h3 z hz)
  unfold hid at h7
  refine ⟨h1, fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  rcases lt_or_gt_of_ne hx with h10 | h10
  · left
    have h11 : φ - ψ = 4 * ε := by rw [hε, abs_of_pos (by linarith)]; ring
    by_contra h12
    have h13 := arg_sub_mono hp ((not_lt.1 h12).trans (show c s * y + v s ≤ c s * (x + δ / 2) + v s by nlinarith))
    linarith [h4.1]
  · right
    have h11 : ψ - φ = 4 * ε := by rw [hε, abs_of_neg (by linarith)]; ring
    by_contra h12
    have h13 := arg_sub_mono hp ((show c s * (x - δ / 2) + v s ≤ c s * y + v s by nlinarith).trans (not_lt.1 h12))
    linarith [h4.2]

/-- **Such a point is seen.** -/
theorem seen_of {η : ℝ → ℂ} (hη : IsLoewnerTrace a.toDrive.realDriver η) {u : ℝ≥0} {δ x : ℝ} (hu : (u : ℝ≥0∞) < τ) (hδ : 0 < δ)
    (hg : ∀ᶠ s in tail τ, 0 < c s ∧ ∀ y : ℝ, |y - x| < δ →
      c s * y + v s < bm (Dr a u) (s - u) ∨ bp (Dr a u) (s - u) < c s * y + v s) : ∃ q, View a O Y u x q := by
  have := tail_neBot h.tpos
  have hV := continuous_shiftDrive h.cont u
  have hV0 := QuantumZipper.RS.shiftDrive_zero a.toDrive.realDriver u
  obtain ⟨hγ, -⟩ := hη.isLoewnerTrace_shift_and_extendFrom h.cont h.zero u.coe_nonneg
  set F : ℂ → ℂ := fwdMap a.toDrive.realDriver u with hF
  have hlate : ∀ᶠ s in tail τ, u ≤ s ∧ (s : ℝ≥0∞) < τ := (tail_ge hu).and (tail_lt τ)
  have hex : ∀ s : ℝ≥0, ∃ f : ℂ → ℂ, (u ≤ s ∧ 0 < c s ∧ ∀ y : ℝ, |y - x| < δ →
      c s * y + v s < bm (Dr a u) (s - u) ∨ bp (Dr a u) (s - u) < c s * y + v s) → Sym f x δ ∧
      ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → f z = fwdMapInv (Dr a u) (s - u) ((c s : ℝ) * z + (v s : ℝ)) := fun s => by
    by_cases h1 : u ≤ s ∧ 0 < c s ∧ ∀ y : ℝ, |y - x| < δ →
      c s * y + v s < bm (Dr a u) (s - u) ∨ bp (Dr a u) (s - u) < c s * y + v s
    · obtain ⟨h2, h3, h4⟩ := h1
      obtain ⟨g, h5, h6⟩ := inv_sym hγ hV hV0 (sub_nn h2) (p := c s * x + v s) (δ := c s * δ) (mul_pos h3 hδ) fun y hy => by
        have h7 := h4 ((y - v s) / c s) (by
          have e : (y - v s) / c s - x = (y - (c s * x + v s)) / c s := by field_simp; ring
          rw [e, abs_div, abs_of_pos h3, div_lt_iff₀ h3, mul_comm δ]; exact hy)
        rwa [mul_div_cancel₀ _ h3.ne', sub_add_cancel] at h7
      refine ⟨_, fun _ => ⟨h5.scale h3, fun z hz hzi => h6 _ ?_ ?_⟩⟩
      · rw [mem_ball, dist_eq_norm] at hz ⊢
        have e : (c s : ℂ) * z + (v s : ℝ) - ((c s * x + v s : ℝ) : ℂ) = (c s : ℂ) * (z - x) := by push_cast; ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3.le]
        exact mul_lt_mul_of_pos_left hz h3
      · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
        exact mul_pos h3 hzi
    · exact ⟨0, fun h2 => absurd h2 h1⟩
  choose f hf using hex
  have hfs : ∀ᶠ s in tail τ, u ≤ s ∧ (s : ℝ≥0∞) < τ ∧ 0 < c s ∧ Sym (f s) x δ ∧
      ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → f s z = fwdMapInv (Dr a u) (s - u) ((c s : ℝ) * z + (v s : ℝ)) := by
    filter_upwards [hlate, hg] with s h1 h2
    have h3 := hf s ⟨h1.1, h2⟩
    exact ⟨h1.1, h1.2, h2.1, h3.1, h3.2⟩
  set ρ := rad δ (1 / 2) with hρ
  have hρ0 : 0 < ρ := rad_pos hδ (by norm_num)
  have hρδ : ball (x : ℂ) ρ ⊆ ball (x : ℂ) δ := ball_subset_ball ((min_le_left _ _).trans (by linarith))
  have hYm : ∀ ζ : ℂ, 0 < ζ.im → invFunOn Y O ζ ∈ O ∧ Y (invFunOn Y O ζ) = ζ := fun ζ hζ => h.back_mem hζ
  -- the maps at the images of the points of `O`
  have hval : ∀ ζ ∈ ball (x : ℂ) ρ, 0 < ζ.im → ∃ p : ℝ≥0 → ℂ, Tendsto p (tail τ) (𝓝 ζ) ∧ ∀ᶠ s in tail τ, p s ∈ ball (x : ℂ) ρ ∧
      f s (p s) = F (invFunOn Y O ζ) := fun ζ hζ hζi => by
    obtain ⟨h1, h2⟩ := hYm ζ hζi
    have h3 := h.conv _ h1
    rw [h2] at h3
    refine ⟨_, h3, ?_⟩
    filter_upwards [hfs, h3.eventually (isOpen_ball.mem_nhds hζ)] with s h4 h5
    obtain ⟨h6, h7, h8, -, h10⟩ := h4
    obtain ⟨h11, h12⟩ := h.step h6 h7 h1
    refine ⟨h5, ?_⟩
    rw [h10 _ (hρδ h5) (im_norm (QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont s.coe_nonneg (h.off s h7 _ h1)) h8),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h8.ne'), sub_add_cancel, ← h12]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 (sub_nn h6) h11
  -- the slopes are bounded
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ᶠ s in tail τ, (deriv (f s) x).re ≤ M := by
    set z₁ : ℂ := x + (ρ / 2 : ℝ) * Complex.I with hz₁
    set z₂ : ℂ := x + (ρ / 4 : ℝ) * Complex.I with hz₂
    have i1 : z₁.im = ρ / 2 := by simp [hz₁]
    have i2 : z₂.im = ρ / 4 := by simp [hz₂]
    obtain ⟨p, hp1, hp2⟩ := hval z₁ (ball_up (by rw [abs_of_pos (by positivity)]; linarith)) (by rw [i1]; positivity)
    obtain ⟨p', hp1', hp2'⟩ := hval z₂ (ball_up (by rw [abs_of_pos (by positivity)]; linarith)) (by rw [i2]; positivity)
    have hd : 0 < ‖z₁ - z₂‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by rw [e, i2] at i1; linarith)
    set d := ‖z₁ - z₂‖
    set B := ‖F (invFunOn Y O z₁) - F (invFunOn Y O z₂)‖ with hB
    refine ⟨4 * B / d + 1, by positivity, ?_⟩
    filter_upwards [hfs, hp2, hp2', (hp1.sub hp1').norm.eventually (lt_mem_nhds (half_lt_self hd))] with s h1 h2 h3 h4
    have h5 := h1.2.2.2.1.lin
    have h6 := (lin_low h5 h2.1 h3.1).1
    rw [h2.2, h3.2, ← hB] at h6
    have h7 : (deriv (f s) x).re * d ≤ 4 * B := by nlinarith [h5.pos]
    have := (le_div_iff₀ hd).2 h7
    linarith
  have hconv : ∀ ζ ∈ ball (x : ℂ) ρ, 0 < ζ.im → Tendsto (fun s => f s ζ) (tail τ) (𝓝 (F (invFunOn Y O ζ))) := fun ζ hζ hζi => by
    obtain ⟨p, hp1, hp2⟩ := hval ζ hζ hζi
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
      (g := fun s => 2 * M * ‖ζ - p s‖) ?_ ?_)
    · filter_upwards [hfs, hp2, hM] with s h1 h2 h3
      rw [← h2.2]
      refine ((lin_low h1.2.2.2.1.lin hζ h2.1).2).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · have h1 := ((tendsto_const_nhds (x := ζ)).sub hp1).norm.const_mul (2 * M)
      rwa [sub_self, norm_zero, mul_zero] at h1
  have hFi : ∀ ζ : ℂ, 0 < ζ.im → Inv a u (F (invFunOn Y O ζ)) = invFunOn Y O ζ := fun ζ hζ => h.inv_map hu (hYm ζ hζ).1
  obtain ⟨Z, h1, h2, -⟩ := sym_lim (F := tail τ) (f := f) (A := fun s => (deriv (f s) x).re) (v := fun _ => 0) (c := fun _ => 1)
    (G := fun ζ => F (invFunOn Y O ζ)) hρ0 (hfs.mono fun s h1 => h1.2.2.2.1.lin) (Eventually.of_forall fun _ => one_pos)
    (fun ζ hζ hζi => by simpa using hconv ζ hζ hζi)
    (fun ζ hζ ζ' hζ' e => by
      have h3 := congrArg (fun z => Y (Inv a u z)) e
      simp only [hFi ζ hζ.2, hFi ζ' hζ'.2, (hYm ζ hζ.2).2, (hYm ζ' hζ'.2).2] at h3
      exact h3)
    (fun ζ _ hζi => QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont u.coe_nonneg (h.off u hu _ (hYm ζ hζi).1))
  have hxm : (x : ℂ) ∈ ball (x : ℂ) ρ := mem_ball_self hρ0
  have hev : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ ball (x : ℂ) ρ ∧ 0 < z.im := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxm)] with z hz hzb using ⟨hzb, hz⟩
  refine ⟨(Z x).re, ?_, ?_, ?_⟩
  · rw [← h1.ofReal hxm]
    refine ((h1.tends hxm).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev] with ζ hζ using h2 hζ
  · rw [← h1.ofReal hxm]
    refine h1.push hxm ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hev] with ζ hζ
    rw [h2 hζ]
    show ζ = Y (Inv a u (F (invFunOn Y O ζ)))
    rw [hFi ζ hζ.2, (hYm ζ hζ.2).2]
  · have h4 : Tendsto (Inv a u) (𝓝[H] (Z x)) (𝓟 O) := by
      refine h1.push hxm (tendsto_principal.2 ?_)
      filter_upwards [hev] with ζ hζ
      rw [h2 hζ]
      show Inv a u (F (invFunOn Y O ζ)) ∈ O
      rw [hFi ζ hζ.2]; exact (hYm ζ hζ.2).1
    rw [h1.ofReal hxm] at h4
    obtain ⟨r, hr, h5⟩ := Metric.mem_nhdsWithin_iff.1 (tendsto_principal.1 h4)
    exact ⟨r, hr, fun ζ hζ => h5 hζ⟩

theorem fin {η : ℝ → ℂ} {z : ℂ} (hz : z ∈ O) (hr : Run a.toDrive.realDriver η τ z) : ∃ E : Finset ℝ, ∀ x ∉ E, Good a O Y τ x := by
  obtain ⟨φ, hφ⟩ := hr.tip
  refine h.fin_of (P := {x : ℝ | (Y z - (x : ℝ)).arg = φ}) (fun x hx x' hx' => ?_) fun x hx => ?_
  · exact (arg_strict (h.bij.mapsTo hz)).injective ((show _ = φ from hx).trans (show _ = φ from hx').symm)
  · obtain ⟨u, δ, h1, h2, h3, h4⟩ := h.gap hz hr hφ hx
    obtain ⟨q, h5⟩ := h.seen_of hr.tr h2 h3 h4
    exact ⟨u, q, h1, h2, h5⟩

end Comp

/-- **The seen points of a component**: they keep side and order, and all but finitely many are seen. -/
theorem flowStep : FlowStep := by
  intro w a T τ O Y l v c ha hT hTl hO hL hF
  obtain ⟨z, hz, hO⟩ := hO
  have hOo : O ⊆ off (cutE a T) := hO ▸ connectedComponentIn_subset _ _
  have hzO : z ∈ O := hO ▸ mem_connectedComponentIn hz
  have h : Comp a O Y τ v c := ⟨driver_cont ha, driver_zero ha, fun y hy => (hOo hy).1, hL.pos,
    fun s hs y hy => ⟨(hOo hy).1, fun h1 => Set.disjoint_left.1 (hL.off s hs) hy h1⟩, hF.bij, hF.pos, fun y hy => hF.conv.tendsto_at hy⟩
  obtain ⟨η, h1, h2, h3⟩ := global_trace ha
  refine h.flow (h.fin hzO ⟨h.cont, h.zero, h1, hL.pos, fun s hs => h.off s hs z hzO, ?_⟩)
  rcases eq_or_ne τ ⊤ with h4 | h4
  · exact Or.inl ⟨h4, h3 (top_unique ((h4.symm.le.trans hL.le).trans hTl))⟩
  · obtain ⟨t, ht⟩ := (⟨_, ENNReal.coe_toNNReal h4⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = τ)
    have h5 : (t : ℝ≥0∞) ≤ T := ht.trans_le hL.le
    exact Or.inr ⟨t, ht.symm, by rw [h2 t (h5.trans hTl)]; exact ((mem_off ha hTl z).1 hz).2 t h5⟩

end IGBlueprint.Lib.N11_4Rnf
