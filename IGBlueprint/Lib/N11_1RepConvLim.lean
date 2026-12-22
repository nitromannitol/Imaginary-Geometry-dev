import IGBlueprint.Lib.N11_1RepConvDom
import IGBlueprint.Lib.N11_1RepConvAn
import IGBlueprint.Lib.N11_1RepConvKer
import IGBlueprint.Lib.N11_1RepConvLog

/-! # Node 11.1, `Conv`: the normalised maps of a run converge to a conformal map -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE

namespace IGBlueprint.Lib.N11_1Rep

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {τ T : ℝ≥0∞} {z : ℂ}

theorem exists_times (h : 0 < τ) : ∃ s : ℕ → ℝ≥0, Monotone s ∧ (∀ n, (s n : ℝ≥0∞) < τ) ∧ Tendsto s atTop (tail τ) := by
  obtain ⟨u, h1, h2, h3⟩ := exists_seq_strictMono_tendsto' h
  have hu : ∀ n, ((u n).toNNReal : ℝ≥0∞) = u n := fun n => ENNReal.coe_toNNReal (h2 n).2.ne_top
  refine ⟨fun n => (u n).toNNReal, fun m n hmn => ENNReal.toNNReal_mono (h2 n).2.ne_top (h1.monotone hmn),
    fun n => by rw [hu]; exact (h2 n).2, ?_⟩
  refine tendsto_comap_iff.2 ?_
  refine (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun n => (h2 n).2⟩).congr fun n => (hu n).symm

theorem im_norm {p : ℂ} {v c : ℝ} (hp : 0 < p.im) (hc : 0 < c) : 0 < ((p - v) / c).im := by
  rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact div_pos hp hc

theorem arg_norm (p : ℂ) {v c : ℝ} (hc : 0 < c) : ((p - v) / c).arg = (p - v).arg := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.2 hc)]

theorem conf_norm (hW : Continuous W) (h0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s) {v c : ℝ} (hc : 0 < c) :
    SupercriticalConformalCovariance.IsConformalBijection (fun z => (fwdMap W s z - v) / c)
      (QuantumZipper.H \ fwdHull W s) QuantumZipper.H := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine ⟨((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hs).sub_const _).div_const _, ?_, ?_, ?_⟩
  · exact fun z hz => im_norm (QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs hz) hc
  · intro x hx y hy e
    refine QuantumZipper.FwdHolo.injOn_fwdMap hW hs hx hy ?_
    have := (div_left_inj' hc').1 e
    exact sub_left_injective this
  · intro w hw
    have hw' : (c : ℂ) * w + v ∈ QuantumZipper.H := by
      show 0 < ((c : ℂ) * w + v).im
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_pos hc hw
    refine ⟨fwdMapInv W s (c * w + v), QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 hs hw', ?_⟩
    show (fwdMap W s (fwdMapInv W s (c * w + v)) - v) / c = w
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hW h0 hs hw', add_sub_cancel_right, mul_div_cancel_left₀ _ hc']

theorem Run.lim_map (h : Run W η τ z) (he : Ends W τ T z) (hz : z ∈ offT η T) (hO : IsOpen (offT η T)) :
    ∃ (Y : ℂ → ℂ) (v c : ℝ≥0 → ℝ), (∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < c s) ∧
      DifferentiableOn ℂ Y (connectedComponentIn (offT η T) z) ∧
      BijOn Y (connectedComponentIn (offT η T) z) QuantumZipper.H ∧
      TendstoLocallyUniformlyOn (fun (s : ℝ≥0) y => (fwdMap W s y - (v s : ℝ)) / (c s : ℝ)) Y (tail τ)
        (connectedComponentIn (offT η T) z) := by
  have := tail_neBot h.pos
  obtain ⟨u, v, huτ, ⟨δ, hδ, hang⟩, hlim⟩ := h.free
  set O := connectedComponentIn (offT η T) z with hOdef
  have hOo : IsOpen O := hO.connectedComponentIn
  have hzO : z ∈ O := mem_connectedComponentIn hz
  have hal : ∀ y ∈ O, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → y ∈ QuantumZipper.H \ fwdHull W s :=
    fun y hy s hs => comp_not_swallowed h he.le hz hy hs
  have him : ∀ y ∈ O, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < (fwdMap W s y).im :=
    fun y hy s hs => QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont s.coe_nonneg (hal y hy s hs)
  set c : ℝ≥0 → ℝ := fun s => ‖fwdMap W s z - (v s : ℝ)‖ with hcdef
  have hc : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < c s := fun s hs => norm_pos_iff.2 fun e => by
    have h1 := him z hzO s hs
    have h2 := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h2
    exact h1.ne' h2
  set N : ℝ≥0 → ℂ → ℂ := fun s y => (fwdMap W s y - (v s : ℝ)) / (c s : ℝ) with hN
  have hNim : ∀ y ∈ O, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < (N s y).im := fun y hy s hs => im_norm (him y hy s hs) (hc s hs)
  have hNd : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → DifferentiableOn ℂ (N s) O := fun s hs =>
    ((conf_norm h.cont h.zero s.coe_nonneg (hc s hs)).1).mono fun y hy => hal y hy s hs
  have hNb : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → SupercriticalConformalCovariance.IsConformalBijection (N s)
      (QuantumZipper.H \ fwdHull W s) QuantumZipper.H := fun s hs => conf_norm h.cont h.zero s.coe_nonneg (hc s hs)
  have hF : ImFam (tail τ) (fun s y => Complex.log (N s y)) O Real.pi := by
    refine ⟨hOo, ?_, ?_, fun y hy => ?_⟩
    · filter_upwards [tail_lt τ] with s hs
      exact (hNd s hs).clog fun y hy => Or.inr (hNim y hy s hs).ne'
    · filter_upwards with s y hy
      rw [Complex.log_im]
      exact Complex.abs_arg_le_pi _
    · obtain ⟨φ, hφ⟩ := hlim y (hal y hy)
      refine ⟨φ, hφ.congr' ?_⟩
      filter_upwards [tail_lt τ] with s hs
      rw [Complex.log_im, hN]
      exact (arg_norm _ (hc s hs)).symm
  obtain ⟨φ, hφ⟩ := hlim z (hal z hzO)
  have hz1 : Tendsto (fun s => Complex.log (N s z)) (tail τ) (𝓝 (φ * Complex.I)) := by
    refine ((Complex.continuous_ofReal.tendsto φ).comp hφ |>.mul_const Complex.I).congr' ?_
    filter_upwards [tail_lt τ] with s hs
    have e1 : ‖N s z‖ = 1 := by
      rw [hN]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (hc s hs)]
      exact div_self (hc s hs).ne'
    apply Complex.ext
    · simp [Complex.log_re, e1]
    · rw [Complex.log_im]
      simp only [Function.comp, Complex.mul_I_im, Complex.ofReal_re]
      exact (arg_norm _ (hc s hs)).symm
  clear_value N
  obtain ⟨Λ, hΛ⟩ := hF.lim isPreconnected_connectedComponentIn hzO hz1
  have hΛc : ContinuousOn Λ O := hΛ.continuousOn (by
    refine Eventually.frequently ?_
    filter_upwards [hF.diff] with s hs using hs.continuousOn)
  have hYc : ContinuousOn (fun y => Complex.exp (Λ y)) O := Complex.continuous_exp.comp_continuousOn hΛc
  have hY : TendstoLocallyUniformlyOn N (fun y => Complex.exp (Λ y)) (tail τ) O := by
    refine of_cc hYc fun x hx => ?_
    refine ((Complex.continuous_exp.tendsto _).comp (cc_of hΛ hΛc hx)).congr' ?_
    filter_upwards [prod_mem_prod (tail_lt τ) self_mem_nhdsWithin] with p hp
    refine Complex.exp_log fun e => ?_
    have := hNim p.2 hp.2 p.1 hp.1
    rw [e] at this
    exact lt_irrefl _ this
  suffices hs : DifferentiableOn ℂ (fun y => Complex.exp (Λ y)) O ∧ BijOn (fun y => Complex.exp (Λ y)) O QuantumZipper.H from
    ⟨fun y => Complex.exp (Λ y), v, c, hc, hs.1, hs.2, hN ▸ hY⟩
  refine ⟨hY.differentiableOn ?_ hOo, ?_⟩
  · filter_upwards [tail_lt τ] with s hs using hNd s hs
  · obtain ⟨s, hs1, hs2, hs3⟩ := exists_times h.pos
    obtain ⟨hk1, hk2⟩ := kernel_eq h he hz hO hs2 hs3
    have hΛz : Λ z = φ * Complex.I := tendsto_nhds_unique (hΛ.tendsto_at hzO) hz1
    have hφ1 : φ ∈ Icc δ (Real.pi - δ) := isClosed_Icc.mem_of_tendsto hφ (by
      filter_upwards [tail_ge huτ, tail_lt τ] with r h1 h2 using hang r h1 h2)
    have := bij_of_lim (D := fun n => QuantumZipper.H \ fwdHull W (s n)) (Y := fun n => N (s n))
      (Yl := fun y => Complex.exp (Λ y)) (z₀ := z)
      (fun m n hmn y hy => ⟨hy.1, fun h1 => hy.2 ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 (hs1 hmn)))⟩⟩)
      (fun n => QuantumZipper.FwdHolo.isOpen_compl_fwdHull h.cont (s n).coe_nonneg)
      (fun e => by
        have : (0 : ℂ) ∈ QuantumZipper.H \ fwdHull W (s 0) := by rw [e]; trivial
        exact lt_irrefl (0 : ℝ) this.1)
      hk1 (fun n => hNb _ (hs2 n))
    rw [hk2] at this
    refine this hYc ?_ ?_
    · refine of_cc hYc fun x hx => ?_
      have h1 : Tendsto (fun q : ℕ × ℂ => (s q.1, q.2)) (atTop ×ˢ 𝓝[O] x) (tail τ ×ˢ 𝓝[O] x) :=
        (hs3.comp tendsto_fst).prodMk tendsto_snd
      exact Tendsto.comp (g := fun y : ℝ≥0 × ℂ => N y.1 y.2) (cc_of hY hYc hx) h1
    · show 0 < (Complex.exp (Λ z)).im
      rw [hΛz, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (hδ.trans_le hφ1.1) (by linarith [hφ1.2])

end IGBlueprint.Lib.N11_1Rep
