import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N4_5
import Mathlib.Topology.Order.ExtendFrom

/-! A single continuous derivative argument can be normalized to zero
at both collars of the ordered corridor. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter

namespace IGBlueprint.Lib.N5_4

open N4_5

/-- The derivative argument on the upper half-plane agrees at two real
collars when their coordinate order is preserved. -/
theorem two_end_lift {f : ℂ → ℂ} {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hdb : 2*d ≤ b)
    (hc : ContinuousOn f QuantumZipper.Hbar) (hi : InjOn f QuantumZipper.Hbar)
    (hf : DifferentiableOn ℂ f H) (hm : MapsTo f H H)
    (h0 : ∀ t ∈ Ioo (-d) d, (f t).im = 0)
    (h1 : ∀ t ∈ Ioo (b-d) (b+d), (f t).im = 0)
    (hm0 : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (-d) d))
    (hm1 : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (b-d) (b+d)))
    (horder : (f 0).re < (f b).re) :
    ∃ a : ℂ → ℝ, Lift H f a ∧
      (∀ t ∈ Ioo (-d) d, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ t ∈ Ioo (b-d) (b+d), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) := by
  have hsub (I : Set ℝ) : H ∪ Complex.ofReal '' I ⊆ QuantumZipper.Hbar := by
    rintro z (hz | ⟨t,ht,rfl⟩)
    · exact (show 0 < z.im from hz).le
    · change 0 ≤ (t : ℂ).im
      simp
  obtain ⟨a,ha,ha0⟩ := exists_lift_calibrated hf hm isOpen_Ioo
    (convex_Ioo (-d) d).isPreconnected (hc.mono (hsub _)) (hi.mono (hsub _)) h0
  obtain ⟨a',ha',ha1⟩ := exists_lift_calibrated hf hm isOpen_Ioo
    (convex_Ioo (b-d) (b+d)).isPreconnected (hc.mono (hsub _)) (hi.mono (hsub _)) h1
  have hdiff : MapsTo (fun z => a' z - a z) H TT := by
    intro z hz
    have hA := (ha.2 z hz).2
    have hB := (ha'.2 z hz).2
    have hne : (‖deriv f z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 (ha.2 z hz).1)
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ hne (hB.symm.trans hA))
    have h : a' z - a z = (n : ℝ)*(2*Real.pi) := by
      have he := congrArg Complex.im hn
      simp [Complex.mul_im,Complex.add_im] at he
      linarith
    change a' z - a z ∈ TT
    rw [h]
    exact mem_TT n
  let C := a' Complex.I - a Complex.I
  have hI : Complex.I ∈ H := by change 0 < Complex.I.im; simp
  have hconst (z : ℂ) (hz : z ∈ H) : a' z - a z = C :=
    isPreconnected_QH.constant_of_mapsTo isDiscrete_TT (ha'.1.sub ha.1) hdiff hz hI
  have hlim0 : Tendsto a' (𝓝[H] (0 : ℂ)) (𝓝 C) := by
    have hl := (ha0 0 ⟨by linarith,hd⟩).add (tendsto_const_nhds (x := C))
    have hl' : Tendsto (fun z => a z + C) (𝓝[H] (0 : ℂ)) (𝓝 C) := by simpa using hl
    refine hl'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    linarith [hconst z hz]
  let γ (t : ℝ) : ℂ := (b*t : ℝ) + ((t*(1-t) : ℝ) : ℂ)*Complex.I
  have hγc : Continuous γ := by unfold γ; fun_prop
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ]
  have hγH (t : ℝ) (ht : t ∈ Ioo 0 1) : γ t ∈ H := by
    change 0 < (γ t).im
    simpa [γ,Complex.mul_im] using mul_pos ht.1 (sub_pos.2 ht.2)
  have hγi : InjOn γ (Icc 0 1) := fun u hu v hv he => by
    have hh := congrArg Complex.re he
    simp [γ,Complex.mul_re] at hh
    exact hh.resolve_right hb.ne'
  let A := a' ∘ γ
  have hAc : ContinuousOn A (Ioo 0 1) := ha'.1.comp hγc.continuousOn hγH
  have hγ0lim : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝[H] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only [hγ0] using (hγc.tendsto 0).mono_left nhdsWithin_le_nhds
    · rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      exact eventually_nhdsWithin_of_forall hγH
  have hγ1lim : Tendsto γ (𝓝[<] (1:ℝ)) (𝓝[H] (b:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only [hγ1] using (hγc.tendsto 1).mono_left nhdsWithin_le_nhds
    · rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
      exact eventually_nhdsWithin_of_forall hγH
  have hAl : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 C) := hlim0.comp hγ0lim
  have hAr : Tendsto A (𝓝[<] (1:ℝ)) (𝓝 0) :=
    (ha1 b ⟨by linarith,by linarith⟩).comp hγ1lim
  let B := extendFrom (Ioo (0:ℝ) 1) A
  have hBc : ContinuousOn B (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hAc hAl hAr
  have hB0 : B 0 = C := eq_lim_at_left_extendFrom_Ioo zero_lt_one hAl
  have hB1 : B 1 = 0 := eq_lim_at_right_extendFrom_Ioo zero_lt_one hAr
  have hBarg (t : ℝ) (ht : t ∈ Ioo 0 1) : ArgOf (B t) (deriv f (γ t)) := by
    rw [show B t = A t from extendFrom_eq (subset_closure ht) (hAc t ht).tendsto]
    exact ha'.2 _ (hγH t ht)
  have hturn := (N4_2.core f γ H 0 b d B
    isOpen_QH (fun z hz => hz) hf (hi.mono fun z hz => (show 0 < z.im from hz).le) hm
    hd (by simpa [abs_of_pos hb] using hdb)
    (fun z _ hz => hz) (fun z _ hz => hz)
    (hc.mono inter_subset_right) (hc.mono inter_subset_right)
    (by simpa using h0) h1 (by simpa using hm0) hm1 hγc.continuousOn
    (by simpa using hγ0) hγ1 hγH hγi hBc hB1 hBarg).1
  have hzero : C = 0 := hB0.symm.trans (hturn (by
    rw [sub_zero]; exact mul_pos hb (sub_pos.2 horder)))
  refine ⟨a',ha',?_,ha1⟩
  intro t ht
  refine (ha0 t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  linarith [hconst z hz]

end IGBlueprint.Lib.N5_4
