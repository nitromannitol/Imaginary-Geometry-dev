import InteractingSLE.WangWu.ReverseContactBdry
import InteractingSLE.Spec.Sec7.FanTipFiber
import InteractingSLE.Spec.Sec7.Lemma76ExitChart
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Sec5.CrossRestartKernelSlitBase
import InteractingSLE.Spec.Supplement.Aux10FullLocal
import InteractingSLE.Spec.Supplement.RelTransHull
import InteractingSLE.Spec.Supplement.GB6Disjoint
import InteractingSLE.Spec.Supplement.CounterflowNoReturnBack

/-!
# Boundary correspondence of the inverse Loewner map at a landing (node 27.4)

A simple Loewner trace `η` meets the real line, after time `0`, only at new records on the side
`σ = ±1`, and lands at `x₀` at time `τ`. For the boundary extension `F` of the centred inverse map
at time `τ`:

* `F 0 = η τ`, and `0` is the only preimage of `η τ`;
* on the record side `F` is real, lies strictly beyond `x₀`, and is injective;
* on the other side `F` is `η ρ` with `0 < ρ < τ`, each value taken once, or a real point of the
  other side; the parameter of `η r` tends to `0` as `r ↑ τ`.

Everything rests on two estimates. The centred map over a short time interval is close to the
identity (`continuousOn_tail`), and the gap between two real flows on the same side does not grow
(`gap_le`). So two points of one bank with the same image `η ρ` flow back to `0` together at time
`ρ` and agree.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE

namespace IGBlueprint.N27_4LandingBank

variable {W : ℝ → ℝ} {η : ℝ → ℂ}


/-! ### Short time steps -/

theorem tail_mem (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {r v : ℝ}
    (hr : 0 ≤ r) (hrv : r ≤ v) {ξ : ℂ} (hξ : ξ ∈ Hbar) :
    extendFrom H (fwdMapInv (shiftDrive W r) (v - r)) ξ ∈ Hbar :=
  WangWu.extendFrom_mem_Hbar (hη.isLoewnerTrace_shift hW hW0 hr)
    (QuantumZipper.RS.continuous_shiftDrive hW r) (QuantumZipper.RS.shiftDrive_zero W r)
    (sub_nonneg.2 hrv) hξ

theorem tail_comp (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {r v : ℝ}
    (hr : 0 ≤ r) (hrv : r ≤ v) {ξ : ℂ} (hξ : ξ ∈ Hbar) :
    extendFrom H (fwdMapInv W v) ξ =
      extendFrom H (fwdMapInv W r) (extendFrom H (fwdMapInv (shiftDrive W r) (v - r)) ξ) := by
  have h := WangWu.extendFrom_fwdMapInv_add_shift hη hW hW0 hr (sub_nonneg.2 hrv) hξ
  rwa [add_sub_cancel] at h

theorem tail_self (hW : Continuous W) {v : ℝ} {ξ : ℂ} (hξ : ξ ∈ Hbar) :
    extendFrom H (fwdMapInv (shiftDrive W v) (v - v)) ξ = ξ := by
  rw [sub_self]
  exact WangWu.extendFrom_fwdMapInv_zero (QuantumZipper.RS.continuous_shiftDrive hW v)
    (QuantumZipper.RS.shiftDrive_zero W v) hξ

/-- Tails compose. -/
theorem tail_tail (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {r r₁ v : ℝ}
    (hr : 0 ≤ r) (h1 : r ≤ r₁) (h2 : r₁ ≤ v) {ξ : ℂ} (hξ : ξ ∈ Hbar) :
    extendFrom H (fwdMapInv (shiftDrive W r) (v - r)) ξ =
      extendFrom H (fwdMapInv (shiftDrive W r) (r₁ - r))
        (extendFrom H (fwdMapInv (shiftDrive W r₁) (v - r₁)) ξ) := by
  have h := tail_comp (hη.isLoewnerTrace_shift hW hW0 hr)
    (QuantumZipper.RS.continuous_shiftDrive hW r) (QuantumZipper.RS.shiftDrive_zero W r)
    (sub_nonneg.2 h1) (sub_le_sub_right h2 r) hξ
  have e1 : shiftDrive (shiftDrive W r) (r₁ - r) = shiftDrive W r₁ := by
    funext s
    change W (r + (r₁ - r + s)) - W r - (W (r + (r₁ - r)) - W r) = W (r₁ + s) - W r₁
    rw [show r + (r₁ - r + s) = r₁ + s by ring, show r + (r₁ - r) = r₁ by ring]
    ring
  rw [e1, show v - r - (r₁ - r) = v - r₁ by ring] at h
  exact h

/-- The tail over `[r, v]` depends continuously on `r`, up to the identity at `r = v`. -/
theorem continuousOn_tail (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {v : ℝ}
    {ξ : ℂ} (hξ : ξ ∈ Hbar) :
    ContinuousOn (fun r => extendFrom H (fwdMapInv (shiftDrive W r) (v - r)) ξ) (Icc 0 v) := by
  refine UniformContinuousOn.continuousOn (Metric.uniformContinuousOn_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hWδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hW.continuousOn (s := Icc 0 v)))
    (ε / 100) (by positivity)
  have key : ∀ r ∈ Icc 0 v, ∀ r₁ ∈ Icc 0 v, r ≤ r₁ → r₁ - r < min δ ((ε / 32) ^ 2) →
      dist (extendFrom H (fwdMapInv (shiftDrive W r) (v - r)) ξ)
        (extendFrom H (fwdMapInv (shiftDrive W r₁) (v - r₁)) ξ) < ε := by
    intro r hr r₁ hr₁ hle hd
    have hM : ∀ s ∈ Icc (0 : ℝ) (r₁ - r), |shiftDrive W r s| ≤ ε / 100 := by
      intro s hs
      have hd' := hWδ (r + s) ⟨by linarith [hr.1, hs.1], by linarith [hs.2, hr₁.2]⟩ r hr (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2, min_le_left δ ((ε / 32) ^ 2)])
      rw [Real.dist_eq] at hd'
      exact hd'.le
    have hb := WangWu.norm_extendFrom_sub_le (hη.isLoewnerTrace_shift hW hW0 hr.1)
      (QuantumZipper.RS.continuous_shiftDrive hW r) (QuantumZipper.RS.shiftDrive_zero W r)
      (sub_nonneg.2 hle) hM (tail_mem hη hW hW0 hr₁.1 hr₁.2 hξ)
    rw [← tail_tail hη hW hW0 hr.1 hle hr₁.2 hξ] at hb
    have hsq : Real.sqrt (r₁ - r) ≤ ε / 32 := by
      calc Real.sqrt (r₁ - r) ≤ Real.sqrt ((ε / 32) ^ 2) :=
            Real.sqrt_le_sqrt (hd.le.trans (min_le_right _ _))
        _ = ε / 32 := Real.sqrt_sq (by positivity)
    rw [dist_eq_norm]
    linarith
  refine ⟨min δ ((ε / 32) ^ 2), lt_min hδ (by positivity), fun r hr r₁ hr₁ hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd
  rcases le_total r r₁ with hle | hle
  · exact key r hr r₁ hr₁ hle (by linarith [hd.1])
  · rw [dist_comm]
    exact key r₁ hr₁ r hr hle (by linarith [hd.2])

theorem tendsto_tail (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {v : ℝ}
    (hv : 0 < v) {ξ : ℂ} (hξ : ξ ∈ Hbar) :
    Tendsto (fun r => extendFrom H (fwdMapInv (shiftDrive W r) (v - r)) ξ) (𝓝[<] v) (𝓝 ξ) := by
  have h := (continuousOn_tail hη hW hW0 hξ v (right_mem_Icc.2 hv.le)).tendsto
  rw [tail_self hW hξ] at h
  exact h.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hv) Ioo_subset_Icc_self))

/-! ### Real flows -/

theorem isForwardSol_mono {p : ℂ} {T s : ℝ} {u : ℝ → ℂ} (h : IsForwardSol W p T u) (hs : s ≤ T) :
    IsForwardSol W p s u :=
  ⟨h.1.mono (Icc_subset_Icc_right hs), fun t ht => h.2 t ⟨ht.1, ht.2.trans hs⟩⟩

/-- The gap between two positive real flows does not grow. -/
theorem gap_le (hW : Continuous W) (hW0 : W 0 = 0) {x y T : ℝ} (hT : 0 ≤ T) (hx : 0 < x)
    (hxy : x < y) {u v : ℝ → ℂ} (hu : IsForwardSol W (x : ℂ) T u) (hv : IsForwardSol W (y : ℂ) T v) :
    (v T).re - (u T).re ≤ y - x := by
  have e1 := Aux10.re_eq_of_isForwardSol hT hv
  have e2 := Aux10.re_eq_of_isForwardSol hT hu
  have hint : ∀ (p : ℝ) (w : ℝ → ℂ), IsForwardSol W (p : ℂ) T w →
      IntervalIntegrable (fun t => (2 / w t).re) MeasureTheory.volume 0 T := fun p w hw =>
    ContinuousOn.intervalIntegrable_of_Icc hT
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.div hw.1 fun t ht => (hw.2 t ht).1))
  have hre : ∀ (p : ℝ) (w : ℝ → ℂ), IsForwardSol W (p : ℂ) T w → ∀ t ∈ Icc 0 T,
      (2 / w t).re = 2 / (w t).re := by
    intro p w hw t ht
    have hz : w t = (((w t).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simpa using im_eq_zero_of_isForwardSol_real hW hw ht)
    rw [hz, Complex.ofReal_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  have hmono : ∫ t in (0 : ℝ)..T, (2 / v t).re ≤ ∫ t in (0 : ℝ)..T, (2 / u t).re := by
    refine intervalIntegral.integral_mono_on hT (hint _ _ hv) (hint _ _ hu) fun t ht => ?_
    rw [hre _ _ hv t ht, hre _ _ hu t ht]
    exact div_le_div_of_nonneg_left (by norm_num) (Aux10.re_pos_of_isForwardSol hW hW0 hx hu t ht)
      (re_lt_of_isForwardSol hW hW0 hx hxy hu hv t ht).le
  linarith

/-! ### Uniqueness of preimages -/

/-- A point of `H` off the trace up to time `r` has at most one preimage in the closed half plane. -/
theorem interior_unique (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {r : ℝ}
    (hr : 0 ≤ r) {p : ℂ} (hp : p ∈ H) (hpn : p ∉ η '' Icc 0 r) {ζ ζ' : ℂ} (hζ : ζ ∈ Hbar)
    (hζ' : ζ' ∈ Hbar) (h : extendFrom H (fwdMapInv W r) ζ = p)
    (h' : extendFrom H (fwdMapInv W r) ζ' = p) : ζ = ζ' := by
  have key : ∀ z ∈ Hbar, extendFrom H (fwdMapInv W r) z = p → z ∈ H ∧ fwdMapInv W r z = p := by
    intro z hz hF
    by_cases hH : z ∈ H
    · exact ⟨hH, by rw [← hF, WangWu.extendFrom_fwdMapInv_eq hW hW0 hr hH]⟩
    · have him : z.im = 0 := le_antisymm (not_lt.1 hH) hz
      rcases hη.extendFrom_ofReal_mem hW hW0 hr him with h1 | h1
      · rw [hF] at h1
        exact absurd h1 (ne_of_gt hp)
      · rw [hF] at h1
        exact absurd h1 hpn
  exact QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hr (key ζ hζ h).1 (key ζ' hζ' h').1
    ((key ζ hζ h).2.trans (key ζ' hζ' h').2.symm)

/-- If `η v` has a unique preimage at all times shortly before `v`, then `0` is its only preimage
at time `v`. -/
theorem tip_unique (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {r₀ v : ℝ}
    (hr₀ : 0 ≤ r₀) (hv : r₀ < v)
    (hu : ∀ r ∈ Ioo r₀ v, ∀ ζ ∈ Hbar, ∀ ζ' ∈ Hbar, extendFrom H (fwdMapInv W r) ζ = η v →
      extendFrom H (fwdMapInv W r) ζ' = η v → ζ = ζ') {ξ : ℂ} (hξ : ξ ∈ Hbar)
    (hF : extendFrom H (fwdMapInv W v) ξ = η v) : ξ = 0 := by
  have hv0 : 0 < v := hr₀.trans_lt hv
  have hF0 : extendFrom H (fwdMapInv W v) 0 = η v := WangWu.extendFrom_zero hη hW hW0 hv0.le
  refine tendsto_nhds_unique (tendsto_tail hη hW hW0 hv0 hξ) ?_
  refine (tendsto_tail hη hW hW0 hv0 zero_mem_Hbar).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hv] with r hr
  have hr0 : 0 ≤ r := hr₀.trans hr.1.le
  exact hu r hr _ (tail_mem hη hW hW0 hr0 hr.2.le zero_mem_Hbar) _
    (tail_mem hη hW hW0 hr0 hr.2.le hξ)
    (by rw [← tail_comp hη hW hW0 hr0 hr.2.le zero_mem_Hbar, hF0])
    (by rw [← tail_comp hη hW hW0 hr0 hr.2.le hξ, hF])

/-- The tip of a simple trace in the open half plane has the single preimage `0`. -/
theorem tip_unique_interior (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    (hinj : InjOn η (Ici 0)) {ρ : ℝ} (hρ : 0 < ρ) (hH : η ρ ∈ H) {ξ : ℂ} (hξ : ξ ∈ Hbar)
    (hF : extendFrom H (fwdMapInv W ρ) ξ = η ρ) : ξ = 0 := by
  refine tip_unique hη hW hW0 le_rfl hρ (fun r hr ζ hζ ζ' hζ' h h' => ?_) hξ hF
  refine interior_unique hη hW hW0 hr.1.le hH ?_ hζ hζ' h h'
  rintro ⟨s, hs, he⟩
  have := hinj hs.1 hρ.le he
  linarith [hs.2, hr.2]

/-- Two positive points with the same image `η ρ` agree. They follow the real flow back to `0` at
time `ρ`, and their gap does not shrink on the way. -/
theorem back_unique_pos (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    (hinj : InjOn η (Ici 0)) {ρ τ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ)
    (htip : ∀ ξ ∈ Hbar, extendFrom H (fwdMapInv W ρ) ξ = η ρ → ξ = 0) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h12 : c₁ < c₂) (h₁ : extendFrom H (fwdMapInv W τ) (c₁ : ℂ) = η ρ)
    (h₂ : extendFrom H (fwdMapInv W τ) (c₂ : ℂ) = η ρ) : False := by
  have hτ : 0 < τ := hρ.trans hρτ
  have hreal : ∀ c : ℝ, (c : ℂ) ∈ Hbar := fun c => mem_Hbar_of_im_eq_zero (by simp)
  -- the backward flow of one point
  have key : ∀ c : ℝ, 0 < c → extendFrom H (fwdMapInv W τ) (c : ℂ) = η ρ → ∃ x : ℝ → ℝ,
      Tendsto x (𝓝[>] ρ) (𝓝 0) ∧ ∀ r ∈ Ioo ρ τ, 0 < x r ∧
        ∃ v, IsForwardSol (shiftDrive W r) (x r : ℂ) (τ - r) v ∧ v (τ - r) = c := by
    intro c hc hF
    let ξ : ℝ → ℂ := fun r => extendFrom H (fwdMapInv (shiftDrive W r) (τ - r)) (c : ℂ)
    have hξc : ContinuousOn ξ (Icc 0 τ) := continuousOn_tail hη hW hW0 (hreal c)
    have hξm : ∀ r ∈ Icc 0 τ, ξ r ∈ Hbar := fun r hr => tail_mem hη hW hW0 hr.1 hr.2 (hreal c)
    have hξτ : ξ τ = c := tail_self hW (hreal c)
    have hξF : ∀ r ∈ Icc 0 τ, extendFrom H (fwdMapInv W r) (ξ r) = η ρ := fun r hr => by
      rw [← hF]
      exact (tail_comp hη hW hW0 hr.1 hr.2 (hreal c)).symm
    have hξρ : ξ ρ = 0 := htip _ (hξm ρ ⟨hρ.le, hρτ.le⟩) (hξF ρ ⟨hρ.le, hρτ.le⟩)
    have hξre : ∀ r ∈ Ioc ρ τ, ξ r = (((ξ r).re : ℝ) : ℂ) := by
      intro r hr
      have hr0 : 0 ≤ r := hρ.le.trans hr.1.le
      have him : (ξ r).im = 0 := by
        by_contra hne
        have hH : ξ r ∈ H := lt_of_le_of_ne (hξm r ⟨hr0, hr.2⟩) (Ne.symm hne)
        have hFr := hξF r ⟨hr0, hr.2⟩
        rw [WangWu.extendFrom_fwdMapInv_eq hW hW0 hr0 hH] at hFr
        have hoff := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hr0 hH
        rw [hFr, hη.2.2 r hr0] at hoff
        exact hoff.2 (mem_fillH_of_mem_closure hoff.1 (subset_closure ⟨ρ, ⟨hρ.le, hr.1.le⟩, rfl⟩))
      exact Complex.ext (by simp) (by simpa using him)
    have hξ0 : ∀ r ∈ Ioc ρ τ, ξ r ≠ 0 := by
      intro r hr h0
      have hr0 : 0 ≤ r := hρ.le.trans hr.1.le
      have hFr := hξF r ⟨hr0, hr.2⟩
      rw [h0, WangWu.extendFrom_zero hη hW hW0 hr0] at hFr
      exact hr.1.ne' (hinj hr0 hρ.le hFr)
    have hxc : ContinuousOn (fun r => (ξ r).re) (Icc 0 τ) :=
      Complex.continuous_re.comp_continuousOn hξc
    have hpos : ∀ r ∈ Ioc ρ τ, 0 < (ξ r).re := by
      intro r hr
      by_contra hle
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hr.2
        (hxc.mono (Icc_subset_Icc_left (hρ.le.trans hr.1.le)))
        (show (0 : ℝ) ∈ Icc (ξ r).re (ξ τ).re by
          rw [hξτ, Complex.ofReal_re]; exact ⟨not_lt.1 hle, hc.le⟩)
      have hsm : s ∈ Ioc ρ τ := ⟨hr.1.trans_le hs.1, hs.2⟩
      apply hξ0 s hsm
      rw [hξre s hsm]
      change (ξ s).re = 0 at hs0
      rw [hs0, Complex.ofReal_zero]
    refine ⟨fun r => (ξ r).re, ?_, fun r hr => ⟨hpos r ⟨hr.1, hr.2.le⟩, ?_⟩⟩
    · have h0 := (hxc ρ ⟨hρ.le, hρτ.le⟩).tendsto
      rw [hξρ, Complex.zero_re] at h0
      exact h0.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hρτ)
        fun s hs => ⟨hρ.le.trans hs.1.le, hs.2.le⟩))
    have hr0 : 0 ≤ r := hρ.le.trans hr.1.le
    have hV : Continuous (shiftDrive W r) := QuantumZipper.RS.continuous_shiftDrive hW r
    have hV0 : shiftDrive W r 0 = 0 := QuantumZipper.RS.shiftDrive_zero W r
    have hγ := hη.isLoewnerTrace_shift hW hW0 hr0
    have hT : 0 ≤ τ - r := sub_nonneg.2 hr.2.le
    -- while the flow lives, its value is the later backward position
    have hval : ∀ s ∈ Icc 0 (τ - r), ∀ v, IsForwardSol (shiftDrive W r) ((ξ r).re : ℂ) s v →
        v s = ξ (r + s) := by
      intro s hs v hv
      have hrs : r + s ∈ Icc 0 τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht := tail_tail hη hW hW0 hr0 (le_add_of_nonneg_right hs.1) hrs.2 (hreal c)
      rw [add_sub_cancel_left] at ht
      refine (WangWu.eq_of_extendFrom_eq_of_isForwardSol hV hV0 hs.1 hv hγ (hξm _ hrs) ?_).symm
      rw [← hξre r ⟨hr.1, hr.2.le⟩]
      exact ht.symm
    have halive : ∃ v, IsForwardSol (shiftDrive W r) ((ξ r).re : ℂ) (τ - r) v := by
      by_contra hdead
      obtain ⟨s₀, hs₀, hsw⟩ := exists_realSwallowAt hV hV0 (hpos r ⟨hr.1, hr.2.le⟩) hT hdead
      have hl := tendsto_fwdMap_of_realSwallowAt hV hV0 (hpos r ⟨hr.1, hr.2.le⟩) hsw
      have hm : r + s₀ ∈ Ioc ρ τ := ⟨by linarith [hr.1, hs₀.1], by linarith [hs₀.2]⟩
      have hl' : Tendsto (fun s => ξ (r + s)) (𝓝[<] s₀) (𝓝 (ξ (r + s₀))) := by
        have h0 := (hξc (r + s₀) ⟨hρ.le.trans hm.1.le, hm.2⟩).tendsto
        refine h0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT hs₀.1] with s hs
          exact ⟨by linarith [hs.1], by linarith [hs.2, hs₀.2]⟩
      refine hξ0 _ hm (tendsto_nhds_unique hl' (hl.congr' ?_))
      filter_upwards [Ioo_mem_nhdsLT hs₀.1] with s hs
      obtain ⟨v, hv⟩ := hsw.2.1 s ⟨hs.1.le, hs.2⟩
      rw [fwdMap_eq_of_isForwardSol hV hv (right_mem_Icc.2 hs.1.le)]
      exact hval s ⟨hs.1.le, hs.2.le.trans hs₀.2⟩ v hv
    obtain ⟨v, hv⟩ := halive
    refine ⟨v, hv, ?_⟩
    rw [hval _ ⟨hT, le_rfl⟩ v hv, add_sub_cancel]
    exact hξτ
  obtain ⟨x₁, hl₁, hx₁⟩ := key c₁ hc₁ h₁
  obtain ⟨x₂, hl₂, hx₂⟩ := key c₂ (hc₁.trans h12) h₂
  have hgap : ∀ᶠ r in 𝓝[>] ρ, c₂ - c₁ ≤ x₂ r - x₁ r := by
    filter_upwards [Ioo_mem_nhdsGT hρτ] with r hr
    obtain ⟨p₁, v₁, hv₁, e₁⟩ := hx₁ r hr
    obtain ⟨p₂, v₂, hv₂, e₂⟩ := hx₂ r hr
    have hV : Continuous (shiftDrive W r) := QuantumZipper.RS.continuous_shiftDrive hW r
    have hV0 : shiftDrive W r 0 = 0 := QuantumZipper.RS.shiftDrive_zero W r
    have hT : 0 ≤ τ - r := sub_nonneg.2 hr.2.le
    have hlt : x₁ r < x₂ r := by
      rcases lt_trichotomy (x₁ r) (x₂ r) with h | h | h
      · exact h
      · exfalso
        rw [h] at hv₁
        have := eqOn_of_isForwardSol hV hv₁ hv₂ (right_mem_Icc.2 hT)
        rw [e₁, e₂] at this
        exact h12.ne (by exact_mod_cast this)
      · exfalso
        have := re_lt_of_isForwardSol hV hV0 p₂ h hv₂ hv₁ _ (right_mem_Icc.2 hT)
        rw [e₁, e₂, Complex.ofReal_re, Complex.ofReal_re] at this
        linarith
    have := gap_le hV hV0 hT p₁ hlt hv₁ hv₂
    rwa [e₁, e₂, Complex.ofReal_re, Complex.ofReal_re] at this
  have h0 : Tendsto (fun r => x₂ r - x₁ r) (𝓝[>] ρ) (𝓝 0) := by simpa using hl₂.sub hl₁
  linarith [ge_of_tendsto h0 hgap]

/-! ### Reflection -/

theorem reflectC_inj {z w : ℂ} (h : LP.reflectC z = LP.reflectC w) : z = w := by
  simpa using congrArg LP.reflectC h

theorem bdry_neg (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {τ : ℝ}
    (hτ : 0 ≤ τ) (c : ℝ) : extendFrom H (fwdMapInv (-W) τ) ((-c : ℝ) : ℂ) =
      LP.reflectC (extendFrom H (fwdMapInv W τ) (c : ℂ)) := by
  rw [← CfNoReturn.extendFrom_fwdMapInv_neg hη hW hW0 hτ
    (mem_Hbar_of_im_eq_zero (by simp : ((c : ℂ)).im = 0))]
  congr 1
  simp [LP.reflectC]

/-- Two points on the same side of `0` with the same image `η ρ` agree. -/
theorem back_unique (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    (hinj : InjOn η (Ici 0)) {ρ τ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ)
    (htip : ∀ ξ ∈ Hbar, extendFrom H (fwdMapInv W ρ) ξ = η ρ → ξ = 0) {c₁ c₂ : ℝ}
    (hs : 0 < c₁ * c₂) (h₁ : extendFrom H (fwdMapInv W τ) (c₁ : ℂ) = η ρ)
    (h₂ : extendFrom H (fwdMapInv W τ) (c₂ : ℂ) = η ρ) : c₁ = c₂ := by
  have hτ : 0 ≤ τ := (hρ.trans hρτ).le
  rcases mul_pos_iff.1 hs with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩
  · rcases lt_trichotomy c₁ c₂ with h | h | h
    · exact (back_unique_pos hη hW hW0 hinj hρ hρτ htip p₁ h h₁ h₂).elim
    · exact h
    · exact (back_unique_pos hη hW hW0 hinj hρ hρτ htip p₂ h h₂ h₁).elim
  · have hη' : IsLoewnerTrace (-W) (fun t => LP.reflectC (η t)) :=
      Sec5.CrossRestart.isLoewnerTrace_reflect_of_isLoewnerTrace hη
    have hW0' : (-W) 0 = 0 := by simp [hW0]
    have hinj' : InjOn (fun t => LP.reflectC (η t)) (Ici 0) := fun s hs t ht he =>
      hinj hs ht (reflectC_inj he)
    have htip' : ∀ ξ ∈ Hbar, extendFrom H (fwdMapInv (-W) ρ) ξ = LP.reflectC (η ρ) → ξ = 0 := by
      intro ξ hξ he
      have hm : LP.reflectC ξ ∈ Hbar := by
        change 0 ≤ (LP.reflectC ξ).im
        rw [LP.im_reflectC]
        exact hξ
      have h := CfNoReturn.extendFrom_fwdMapInv_neg hη hW hW0 hρ.le hm
      rw [LP.reflectC_reflectC, he] at h
      have h0 := htip _ hm (reflectC_inj h).symm
      simpa [LP.reflectC] using h0
    have g₁ : extendFrom H (fwdMapInv (-W) τ) ((-c₁ : ℝ) : ℂ) = LP.reflectC (η ρ) := by
      rw [bdry_neg hη hW hW0 hτ, h₁]
    have g₂ : extendFrom H (fwdMapInv (-W) τ) ((-c₂ : ℝ) : ℂ) = LP.reflectC (η ρ) := by
      rw [bdry_neg hη hW hW0 hτ, h₂]
    rcases lt_trichotomy c₁ c₂ with h | h | h
    · exact (back_unique_pos hη' hW.neg hW0' hinj' hρ hρτ htip' (neg_pos.2 p₂) (neg_lt_neg h)
        g₂ g₁).elim
    · exact h
    · exact (back_unique_pos hη' hW.neg hW0' hinj' hρ hρτ htip' (neg_pos.2 p₁) (neg_lt_neg h)
        g₁ g₂).elim

/-! ### The landing data -/

/-- A simple trace meets the real line after time `0` only at new records on the side `σ = ±1`, and
lands at `x₀` at time `τ` at the end of an excursion. -/
structure Landing (W : ℝ → ℝ) (η : ℝ → ℂ) (σ τ x₀ : ℝ) : Prop where
  trace : IsLoewnerTrace W η
  cont : Continuous W
  zero : W 0 = 0
  inj : InjOn η (Ici 0)
  τ_pos : 0 < τ
  tip : η τ = (x₀ : ℂ)
  record : ∀ t ∈ Ioc 0 τ, (η t).im = 0 →
    0 < σ * (η t).re ∧ ∀ s ∈ Ico 0 t, (η s).im = 0 → σ * (η s).re < σ * (η t).re
  gap : ∃ u ∈ Ico 0 τ, ∀ s ∈ Ioo u τ, η s ∈ H

/-- The boundary correspondence at a landing. -/
structure Banks (W : ℝ → ℝ) (η : ℝ → ℂ) (σ τ x₀ : ℝ) : Prop where
  tip : extendFrom H (fwdMapInv W τ) 0 = η τ
  tip_unique : ∀ c : ℝ, extendFrom H (fwdMapInv W τ) (c : ℂ) = η τ → c = 0
  front : ∀ c : ℝ, 0 < σ * c → ∃ x : ℝ, σ * x₀ + σ * c ≤ σ * x ∧
    extendFrom H (fwdMapInv W τ) (c : ℂ) = x
  front_inj : ∀ c c' : ℝ, 0 < σ * c → 0 < σ * c' →
    extendFrom H (fwdMapInv W τ) (c : ℂ) = extendFrom H (fwdMapInv W τ) (c' : ℂ) → c = c'
  back : ∀ c : ℝ, σ * c < 0 → (∃ ρ ∈ Ioo 0 τ, extendFrom H (fwdMapInv W τ) (c : ℂ) = η ρ) ∨
    ∃ x : ℝ, σ * x ≤ 0 ∧ extendFrom H (fwdMapInv W τ) (c : ℂ) = x
  back_inj : ∀ c c' ρ : ℝ, σ * c < 0 → σ * c' < 0 → ρ ∈ Ioo 0 τ →
    extendFrom H (fwdMapInv W τ) (c : ℂ) = η ρ → extendFrom H (fwdMapInv W τ) (c' : ℂ) = η ρ → c = c'
  back_param : ∃ y : ℝ → ℝ, Tendsto y (𝓝[<] τ) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[<] τ, σ * y r < 0 ∧ extendFrom H (fwdMapInv W τ) (y r : ℂ) = η r
  free : ∀ x : ℝ, σ * x₀ < σ * x → (x : ℂ) ∉ closure (fwdHull W τ)

/-- A real point beyond all real values of the trace up to time `s` survives until `s`. -/
theorem alive_of_ray (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ}
    (hs : 0 ≤ s) {y : ℝ} (hy : 0 < y) (hr : ∀ r ∈ Icc 0 s, (η r).im = 0 → (η r).re < y) {x : ℝ}
    (hx : y ≤ x) : (x : ℂ) ∉ closure (fwdHull W s) ∧ ∃ v, IsForwardSol W (x : ℂ) s v := by
  have hcpt : IsCompact (η '' Icc 0 s) :=
    isCompact_Icc.image_of_continuousOn (hη.2.1.mono Icc_subset_Ici_self)
  have hn : (x : ℂ) ∉ closure (fwdHull W s) := by
    rw [hη.2.2 s hs]
    refine Sec7.Lemma76Exit.notMem_closure_fillH_of_ray hcpt (X := Complex.ofReal '' Ici y)
      (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn) ?_ ?_ ⟨x, hx, rfl⟩
    · intro hb
      obtain ⟨R, hR⟩ := hb.exists_norm_le
      have h0 := hR _ ⟨max y (|R| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
      rw [Complex.norm_real, Real.norm_eq_abs] at h0
      linarith [le_max_right y (|R| + 1), le_abs_self (max y (|R| + 1)), le_abs_self R]
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨by simp, ?_⟩
      rintro ⟨r, hr', he⟩
      have h1 := hr r hr' (by rw [he]; simp)
      rw [he, Complex.ofReal_re] at h1
      exact absurd ht (not_le.2 h1)
  exact ⟨hn, Aux10.exists_isForwardSol_of_notMem_closure hW hW0 hs (hy.trans_le hx).ne' hn⟩

namespace Landing

variable {τ x₀ : ℝ}

section Right

variable (h : Landing W η 1 τ x₀)
include h

theorem real_pos {t : ℝ} (ht : t ∈ Ioc 0 τ) (hi : (η t).im = 0) : 0 < (η t).re := by
  simpa using (h.record t ht hi).1

theorem real_lt {t : ℝ} (ht : t ∈ Ioc 0 τ) (hi : (η t).im = 0) {s : ℝ} (hs : s ∈ Ico 0 t)
    (his : (η s).im = 0) : (η s).re < (η t).re := by
  simpa using (h.record t ht hi).2 s hs his

theorem im_tip : (η τ).im = 0 := by rw [h.tip, Complex.ofReal_im]

theorem x_pos : 0 < x₀ := by
  simpa [h.tip] using h.real_pos ⟨h.τ_pos, le_rfl⟩ h.im_tip

theorem record' : ∀ s ∈ Ico 0 τ, (η s).im = 0 → (η s).re < x₀ := fun s hs hi => by
  simpa [h.tip] using h.real_lt ⟨h.τ_pos, le_rfl⟩ h.im_tip hs hi

/-- A real point of the trace is alive before it is reached. -/
theorem alive_until {t : ℝ} (ht : t ∈ Ioc 0 τ) (hi : (η t).im = 0) {s : ℝ} (hs : s ∈ Ico 0 t) :
    ∃ v, IsForwardSol W ((η t).re : ℂ) s v :=
  (alive_of_ray h.trace h.cont h.zero hs.1 (h.real_pos ht hi)
    (fun r hr hir => h.real_lt ht hi ⟨hr.1, hr.2.trans_lt hs.2⟩ hir) le_rfl).2

theorem alive_before {s : ℝ} (hs : s ∈ Ico 0 τ) : ∃ v, IsForwardSol W (x₀ : ℂ) s v := by
  simpa [h.tip] using h.alive_until ⟨h.τ_pos, le_rfl⟩ h.im_tip hs

/-- At every time up to the landing, the tip has the single preimage `0`. -/
theorem tip_unique_at {t : ℝ} (ht : t ∈ Ioc 0 τ) : ∀ ξ ∈ Hbar,
    extendFrom H (fwdMapInv W t) ξ = η t → ξ = 0 := by
  intro ξ hξ hF
  have hm : η t ∈ Hbar := by
    rw [← hF]
    exact WangWu.extendFrom_mem_Hbar h.trace h.cont h.zero ht.1.le hξ
  by_cases hi : (η t).im = 0
  · refine tip_unique h.trace h.cont h.zero le_rfl ht.1 (fun r hr ζ hζ ζ' hζ' e e' => ?_) hξ hF
    obtain ⟨v, hv⟩ := h.alive_until ht hi ⟨hr.1.le, hr.2⟩
    have hre : η t = (((η t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hi)
    rw [hre] at e e'
    rw [WangWu.eq_of_extendFrom_eq_of_isForwardSol h.cont h.zero hr.1.le hv h.trace hζ e,
      WangWu.eq_of_extendFrom_eq_of_isForwardSol h.cont h.zero hr.1.le hv h.trace hζ' e']
  · exact tip_unique_interior h.trace h.cont h.zero h.inj ht.1
      (lt_of_le_of_ne hm (Ne.symm hi)) hξ hF

theorem alive_beyond {x x' : ℝ} (hx : x₀ < x) (hx' : x ≤ x') :
    (x' : ℂ) ∉ closure (fwdHull W τ) ∧ ∃ v, IsForwardSol W (x' : ℂ) τ v := by
  refine alive_of_ray h.trace h.cont h.zero h.τ_pos.le (h.x_pos.trans hx) (fun r hr hi => ?_) hx'
  rcases hr.2.lt_or_eq with hlt | rfl
  · exact (h.record' r ⟨hr.1, hlt⟩ hi).trans hx
  · rw [h.tip, Complex.ofReal_re]
    exact hx

theorem swallowed : RealSwallowAt W x₀ τ := by
  refine ⟨h.τ_pos, fun s hs => h.alive_before hs, ?_⟩
  rintro ⟨v, hv⟩
  refine Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol h.cont h.τ_pos.le hv ?_
  rw [← h.tip]
  have ht : Tendsto η (𝓝[<] τ) (𝓝 (η τ)) :=
    (h.trace.2.1.continuousAt (Ici_mem_nhds h.τ_pos)).tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  obtain ⟨u, hu, hgap⟩ := h.gap
  filter_upwards [Ioo_mem_nhdsLT hu.2] with s hs
  rw [h.trace.2.2 τ h.τ_pos.le]
  exact mem_fillH_of_mem_closure (hgap s hs)
    (subset_closure ⟨s, ⟨hu.1.trans hs.1.le, hs.2.le⟩, rfl⟩)

/-- The gap between two real flows does not grow, and the flow from `x₀` reaches `0` at time `τ`. -/
theorem survivor_le {x : ℝ} (hx : x₀ < x) {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) τ v) :
    (v τ).re ≤ x - x₀ := by
  have hW := h.cont
  have hτ := h.τ_pos
  have hstep : ∀ s ∈ Ico 0 τ, (v s).re ≤ (fwdMap W s x₀).re + (x - x₀) := by
    intro s hs
    obtain ⟨v₀, hv₀⟩ := h.alive_before hs
    have hv' := isForwardSol_mono hv hs.2.le
    rw [fwdMap_eq_of_isForwardSol hW hv₀ (right_mem_Icc.2 hs.1)]
    linarith [gap_le hW h.zero hs.1 h.x_pos hx hv₀ hv']
  have hl : Tendsto (fun s => (v s).re) (𝓝[<] τ) (𝓝 (v τ).re) := by
    have hc : ContinuousWithinAt v (Icc 0 τ) τ := hv.1 τ (right_mem_Icc.2 hτ.le)
    exact (Complex.continuous_re.tendsto _).comp (hc.tendsto.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hτ) Ioo_subset_Icc_self)))
  have hrt : Tendsto (fun s => (fwdMap W s x₀).re + (x - x₀)) (𝓝[<] τ) (𝓝 (0 + (x - x₀))) := by
    refine Tendsto.add_const _ ?_
    have := (Complex.continuous_re.tendsto _).comp
      (tendsto_fwdMap_of_realSwallowAt hW h.zero h.x_pos h.swallowed)
    simpa only [Function.comp_def, Complex.zero_re] using this
  have := le_of_tendsto_of_tendsto hl hrt (by
    filter_upwards [Ioo_mem_nhdsLT hτ] with s hs using hstep s ⟨hs.1.le, hs.2⟩)
  linarith

/-- The record side of the landing coordinate runs along the real line beyond `x₀`. -/
theorem front_alive {c : ℝ} (hc : 0 < c) : ∃ x : ℝ, x₀ + c ≤ x ∧
    extendFrom H (fwdMapInv W τ) (c : ℂ) = x ∧ ∃ v, IsForwardSol W (x : ℂ) τ v ∧ v τ = c := by
  have hτ := h.τ_pos
  have hlt : x₀ < x₀ + c := by linarith
  obtain ⟨v, hv⟩ := (h.alive_beyond hlt le_rfl).2
  have hy : (fwdMap W τ ((x₀ + c : ℝ) : ℂ)).re ≤ c := by
    rw [fwdMap_eq_of_isForwardSol h.cont hv (right_mem_Icc.2 hτ.le)]
    linarith [h.survivor_le hlt hv]
  obtain ⟨x, hx, ⟨w, hw⟩, he⟩ := Aux10.exists_eq_of_ge h.cont h.zero hτ.le
    (h.x_pos.trans hlt) (fun x hx => (h.alive_beyond hlt hx).1) hy
  rw [fwdMap_eq_of_isForwardSol h.cont hw (right_mem_Icc.2 hτ.le)] at he
  refine ⟨x, hx, ?_, w, hw, he⟩
  rw [← he]
  exact Sec7.SideHeight.extendFrom_eq_of_isForwardSol' (h.trace.hasBdryLimits h.cont h.zero hτ.le)
    h.cont h.zero hτ.le (mem_Hbar_of_im_eq_zero (by simp)) hw

/-- On the other side of the tip, `F` takes no positive real value off the trace. -/
theorem back_not_real {c x : ℝ} (hc : c < 0) (hx : 0 < x) (hxn : (x : ℂ) ∉ η '' Icc 0 τ)
    (hF : extendFrom H (fwdMapInv W τ) (c : ℂ) = x) : False := by
  have hτ := h.τ_pos
  have hcb : (c : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
  by_cases ha : ∃ v, IsForwardSol W (x : ℂ) τ v
  · obtain ⟨v, hv⟩ := ha
    have e := WangWu.eq_of_extendFrom_eq_of_isForwardSol h.cont h.zero hτ.le hv h.trace hcb hF
    have hp := Aux10.re_pos_of_isForwardSol h.cont h.zero hx hv τ (right_mem_Icc.2 hτ.le)
    rw [← e, Complex.ofReal_re] at hp
    linarith
  · have hcl : (x : ℂ) ∈ closure (fwdHull W τ) := by
      by_contra hn
      exact ha (Aux10.exists_isForwardSol_of_notMem_closure h.cont h.zero hτ.le hx.ne' hn)
    rw [h.trace.2.2 τ hτ.le] at hcl
    have hK : IsClosed (η '' Icc 0 τ) :=
      (isCompact_Icc.image_of_continuousOn (h.trace.2.1.mono Icc_subset_Ici_self)).isClosed
    obtain ⟨ε, hε, hdis⟩ := Supp8.GB6.isTrappedAt_of_mem_closure_fillH hK hcl hxn
    have hlim : Tendsto (fwdMapInv W τ) (𝓝[H] (c : ℂ)) (𝓝 (x : ℂ)) := by
      have := (h.trace.hasBdryLimits h.cont h.zero hτ.le).tendsto hcb
      rwa [hF] at this
    haveI : (𝓝[H] (c : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (closure_H ▸ hcb)
    obtain ⟨w, hw1, hw2⟩ := ((hlim.eventually (ball_mem_nhds _ hε)).and
      (eventually_mem_nhdsWithin)).exists
    have hw3 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.cont h.zero hτ.le hw2
    rw [h.trace.2.2 τ hτ.le] at hw3
    exact Set.disjoint_left.1 hdis hw1 hw3

theorem continuous_bdry : Continuous fun c : ℝ => extendFrom H (fwdMapInv W τ) (c : ℂ) :=
  (h.trace.hasBdryLimits h.cont h.zero h.τ_pos.le).continuousOn.comp_continuous
    Complex.continuous_ofReal fun _ => mem_Hbar_of_im_eq_zero (by simp)

theorem bdry_zero : extendFrom H (fwdMapInv W τ) 0 = η τ :=
  WangWu.extendFrom_zero h.trace h.cont h.zero h.τ_pos.le

/-- The other side of the landing coordinate runs through the trace, or through the real points on
the other side of `0`. -/
theorem back_dichotomy {c : ℝ} (hc : c < 0) :
    (∃ ρ ∈ Ioo 0 τ, extendFrom H (fwdMapInv W τ) (c : ℂ) = η ρ) ∨
      ∃ x : ℝ, x ≤ 0 ∧ extendFrom H (fwdMapInv W τ) (c : ℂ) = x := by
  have hτ := h.τ_pos
  by_cases ht : extendFrom H (fwdMapInv W τ) (c : ℂ) ∈ η '' Icc 0 τ
  · obtain ⟨ρ, hρ, he⟩ := ht
    rcases hρ.1.eq_or_lt with rfl | h0
    · exact Or.inr ⟨0, le_rfl, by rw [← he, h.trace.1, Complex.ofReal_zero]⟩
    · refine Or.inl ⟨ρ, ⟨h0, lt_of_le_of_ne hρ.2 fun hρτ => ?_⟩, he.symm⟩
      rw [hρτ] at he
      have := h.tip_unique_at ⟨hτ, le_rfl⟩ _ (mem_Hbar_of_im_eq_zero (by simp)) he.symm
      exact hc.ne (by exact_mod_cast this)
  · have him := (h.trace.extendFrom_ofReal_mem h.cont h.zero hτ.le
      (show ((c : ℂ)).im = 0 by simp)).resolve_right ht
    have hre : extendFrom H (fwdMapInv W τ) (c : ℂ) =
        (((extendFrom H (fwdMapInv W τ) (c : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simpa using him)
    refine Or.inr ⟨_, not_lt.1 fun hpos => ?_, hre⟩
    exact h.back_not_real hc hpos (by rw [← hre]; exact ht) hre

theorem back_near : ∃ ε > 0, ∀ c : ℝ, -ε < c → c < 0 →
    ∃ ρ ∈ Ioo 0 τ, extendFrom H (fwdMapInv W τ) (c : ℂ) = η ρ := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : extendFrom H (fwdMapInv W τ) ((0 : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    change 0 < (extendFrom H (fwdMapInv W τ) ((0 : ℝ) : ℂ)).re
    rw [Complex.ofReal_zero, h.bdry_zero, h.tip, Complex.ofReal_re]
    exact h.x_pos
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
    (h.continuous_bdry.continuousAt.eventually (hU.mem_nhds hmem))
  refine ⟨ε, hε, fun c h1 h2 => ?_⟩
  have hc := hb (show dist c 0 < ε by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
  rcases h.back_dichotomy h2 with hd | ⟨x, hx, he⟩
  · exact hd
  · change 0 < (extendFrom H (fwdMapInv W τ) (c : ℂ)).re at hc
    rw [he, Complex.ofReal_re] at hc
    exact absurd hx (not_le.2 hc)

theorem back_parameter : ∃ y : ℝ → ℝ, Tendsto y (𝓝[<] τ) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[<] τ, y r < 0 ∧ extendFrom H (fwdMapInv W τ) (y r : ℂ) = η r := by
  classical
  have hτ := h.τ_pos
  obtain ⟨ε, hε, hback⟩ := h.back_near
  have hcl : ∀ a b : ℝ, 0 ≤ a → IsClosed (η '' Icc a b) := fun a b ha =>
    (isCompact_Icc.image_of_continuousOn (h.trace.2.1.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)))).isClosed
  have hz : extendFrom H (fwdMapInv W τ) ((0 : ℝ) : ℂ) = η τ := by
    rw [Complex.ofReal_zero, h.bdry_zero]
  -- the bank reaches every late time of the last excursion
  have hsurj : ∀ c : ℝ, -ε < c → c < 0 → ∀ᶠ r in 𝓝[<] τ,
      ∃ c' ∈ Ico c 0, extendFrom H (fwdMapInv W τ) (c' : ℂ) = η r := by
    intro c hc1 hc2
    obtain ⟨ρ, hρ, he⟩ := hback c hc1 hc2
    filter_upwards [Ioo_mem_nhdsLT hρ.2] with r hr
    have hr0 : 0 ≤ r := hρ.1.le.trans hr.1.le
    have hS : IsPreconnected ((fun c' : ℝ => extendFrom H (fwdMapInv W τ) (c' : ℂ)) '' Icc c 0) :=
      isPreconnected_Icc.image _ h.continuous_bdry.continuousOn
    obtain ⟨p, ⟨c', hc', rfl⟩, ⟨s, hs, e1⟩, ⟨t, ht, e2⟩⟩ :=
      isPreconnected_closed_iff.1 hS (η '' Icc 0 r) (η '' Icc r τ) (hcl _ _ le_rfl) (hcl _ _ hr0) (by
          rintro _ ⟨c', hc', rfl⟩
          rcases hc'.2.lt_or_eq with hlt | rfl
          · obtain ⟨s, hs, e⟩ := hback c' (hc1.trans_le hc'.1) hlt
            rcases le_total s r with hsr | hsr
            · exact Or.inl ⟨s, ⟨hs.1.le, hsr⟩, e.symm⟩
            · exact Or.inr ⟨s, ⟨hsr, hs.2.le⟩, e.symm⟩
          · exact Or.inr ⟨τ, ⟨hr.2.le, le_rfl⟩, hz.symm⟩)
        ⟨_, ⟨c, ⟨le_rfl, hc2.le⟩, rfl⟩, ⟨ρ, ⟨hρ.1.le, hr.1.le⟩, he.symm⟩⟩
        ⟨_, ⟨0, ⟨hc2.le, le_rfl⟩, rfl⟩, ⟨τ, ⟨hr.2.le, le_rfl⟩, hz.symm⟩⟩
    have hst : s = t := h.inj hs.1 (hr0.trans ht.1) (e1.trans e2.symm)
    have hsr : s = r := le_antisymm hs.2 (hst ▸ ht.1)
    rw [hsr] at e1
    refine ⟨c', ⟨hc'.1, lt_of_le_of_ne hc'.2 ?_⟩, e1.symm⟩
    rintro rfl
    exact hr.2.ne (h.inj hr0 hτ.le (e1.trans hz))
  let y : ℝ → ℝ := fun r =>
    if hy : ∃ c' ∈ Ico (-(ε / 2)) 0, extendFrom H (fwdMapInv W τ) (c' : ℂ) = η r then hy.choose else 0
  have hy : ∀ᶠ r in 𝓝[<] τ, y r ∈ Ico (-(ε / 2)) 0 ∧
      extendFrom H (fwdMapInv W τ) (y r : ℂ) = η r := by
    filter_upwards [hsurj (-(ε / 2)) (by linarith) (by linarith)] with r hr
    have : y r = hr.choose := dif_pos hr
    rw [this]
    exact hr.choose_spec
  refine ⟨y, ?_, hy.mono fun r hr => ⟨hr.1.2, hr.2⟩⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hm : 0 < min (ε / 2) (δ / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [hy, hsurj (-(min (ε / 2) (δ / 2))) (by linarith [min_le_left (ε / 2) (δ / 2)])
    (by linarith), Ioo_mem_nhdsLT hτ] with r hr ⟨c', hc', he⟩ hru
  have heq : y r = c' := back_unique h.trace h.cont h.zero h.inj hru.1 hru.2
    (h.tip_unique_at ⟨hru.1, hru.2.le⟩) (mul_pos_of_neg_of_neg hr.1.2 hc'.2) hr.2 he
  rw [heq, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hc'.1, hc'.2, min_le_right (ε / 2) (δ / 2)]

theorem banks_right : Banks W η 1 τ x₀ where
  tip := h.bdry_zero
  tip_unique c he := by
    have := h.tip_unique_at ⟨h.τ_pos, le_rfl⟩ _ (mem_Hbar_of_im_eq_zero (by simp)) he
    exact_mod_cast this
  front c hc := by
    obtain ⟨x, h1, h2, -⟩ := h.front_alive (by simpa using hc)
    exact ⟨x, by simpa using h1, h2⟩
  front_inj c c' hc hc' he := by
    obtain ⟨x, -, h2, v, hv, h3⟩ := h.front_alive (c := c) (by simpa using hc)
    have e := WangWu.eq_of_extendFrom_eq_of_isForwardSol h.cont h.zero h.τ_pos.le hv h.trace
      (mem_Hbar_of_im_eq_zero (by simp : ((c' : ℂ)).im = 0)) (he.symm.trans h2)
    rw [h3] at e
    exact_mod_cast e.symm
  back c hc := by simpa using h.back_dichotomy (by simpa using hc)
  back_inj c c' ρ hc hc' hρ e e' :=
    back_unique h.trace h.cont h.zero h.inj hρ.1 hρ.2 (h.tip_unique_at ⟨hρ.1, hρ.2.le⟩)
      (mul_pos_of_neg_of_neg (by simpa using hc) (by simpa using hc')) e e'
  back_param := by simpa using h.back_parameter
  free x hx := (h.alive_beyond (by simpa using hx) le_rfl).1

end Right

/-! ### The other orientation -/

theorem reflect (h : Landing W η (-1) τ x₀) :
    Landing (-W) (fun t => LP.reflectC (η t)) 1 τ (-x₀) where
  trace := Sec5.CrossRestart.isLoewnerTrace_reflect_of_isLoewnerTrace h.trace
  cont := h.cont.neg
  zero := by simp [h.zero]
  inj s hs t ht he := h.inj hs ht (reflectC_inj he)
  τ_pos := h.τ_pos
  tip := by simp [h.tip, LP.reflectC]
  record t ht hi := by
    obtain ⟨h1, h2⟩ := h.record t ht (by simpa using hi)
    simp only [LP.reflectC, Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im,
      neg_neg]
    exact ⟨by linarith, fun s hs his => by linarith [h2 s hs his]⟩
  gap := by
    obtain ⟨u, hu, hg⟩ := h.gap
    exact ⟨u, hu, fun s hs => LP.reflectC_mem_H_iff.2 (hg s hs)⟩

theorem banks {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Landing W η σ τ x₀) : Banks W η σ τ x₀ := by
  rcases hσ with rfl | rfl
  · exact h.banks_right
  have b := h.reflect.banks_right
  have key := bdry_neg h.trace h.cont h.zero h.τ_pos.le
  have hof : ∀ x : ℝ, LP.reflectC ((-x : ℝ) : ℂ) = x := fun x => by simp [LP.reflectC]
  refine ⟨WangWu.extendFrom_zero h.trace h.cont h.zero h.τ_pos.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have := b.tip_unique (-c) (by rw [key, hc])
    linarith
  · intro c hc
    obtain ⟨x, h1, h2⟩ := b.front (-c) (by linarith)
    refine ⟨-x, by linarith, reflectC_inj ?_⟩
    rw [← key, h2, ← hof (-x), neg_neg, LP.reflectC_reflectC]
  · intro c c' hc hc' he
    have := b.front_inj (-c) (-c') (by linarith) (by linarith) (by rw [key, key, he])
    linarith
  · intro c hc
    rcases b.back (-c) (by linarith) with ⟨ρ, hρ, he⟩ | ⟨x, hx, he⟩
    · exact Or.inl ⟨ρ, hρ, reflectC_inj (by rw [← key, he])⟩
    · refine Or.inr ⟨-x, by linarith, reflectC_inj ?_⟩
      rw [← key, he, ← hof (-x), neg_neg, LP.reflectC_reflectC]
  · intro c c' ρ hc hc' hρ e e'
    have := b.back_inj (-c) (-c') ρ (by linarith) (by linarith) hρ (by rw [key, e]) (by rw [key, e'])
    linarith
  · obtain ⟨y, hy, hev⟩ := b.back_param
    refine ⟨fun r => -y r, by simpa using hy.neg, hev.mono fun r hr => ⟨by linarith [hr.1], ?_⟩⟩
    refine reflectC_inj ?_
    rw [← key, neg_neg]
    exact hr.2
  · intro x hx hcl
    refine b.free (-x) (by linarith) ?_
    rw [← hof, neg_neg]
    refine map_mem_closure LP.continuous_reflectC hcl fun z hz => ?_
    change LP.reflectC z ∈ fwdHull (-W) τ
    rw [LP.fwdHull_neg]
    exact mem_image_of_mem _ hz

end Landing

end IGBlueprint.N27_4LandingBank
