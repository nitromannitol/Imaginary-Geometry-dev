import IGBlueprint.Lib.N11_1FinArg

/-! # Node 11.1: two charts order the accessible boundary points in the same way -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function
open IGBlueprint.Lib.N11_1FinRail (IsArg isArg_arg isArg_exp int_const)

namespace IGBlueprint.Lib.N11_1FinCyc

/-! ### The secant quotient of two charts -/

/-- Two injective holomorphic maps to the upper half plane. -/
structure Duo (O : Set ℂ) (N N' : ℂ → ℂ) : Prop where
  op : IsOpen O
  d : DifferentiableOn ℂ N O
  d' : DifferentiableOn ℂ N' O
  i : InjOn N O
  i' : InjOn N' O
  u : ∀ z ∈ O, 0 < (N z).im
  u' : ∀ z ∈ O, 0 < (N' z).im

open Classical in
/-- The ratio of the secants. -/
def KO (N N' : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  if p.1 = p.2 then deriv N' p.1 / deriv N p.1 else (N' p.1 - N' p.2) / (N p.1 - N p.2)

variable {O : Set ℂ} {N N' : ℂ → ℂ}

theorem KO_symm (N N' : ℂ → ℂ) (z w : ℂ) : KO N N' (z, w) = KO N N' (w, z) := by
  by_cases h : z = w
  · rw [h]
  · rw [KO, KO, ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub (N' w), ← neg_sub (N w), neg_div_neg_eq]

theorem Duo.ne (h : Duo O N N') {z w : ℂ} (hz : z ∈ O) (hw : w ∈ O) (hzw : z ≠ w) : N z - N w ≠ 0 :=
  sub_ne_zero.2 fun e => hzw (h.i hz hw e)

theorem Duo.ne' (h : Duo O N N') {z w : ℂ} (hz : z ∈ O) (hw : w ∈ O) (hzw : z ≠ w) : N' z - N' w ≠ 0 :=
  sub_ne_zero.2 fun e => hzw (h.i' hz hw e)

theorem Duo.dne (h : Duo O N N') {z : ℂ} (hz : z ∈ O) : deriv N z ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn h.op h.d h.i hz

theorem Duo.dne' (h : Duo O N N') {z : ℂ} (hz : z ∈ O) : deriv N' z ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn h.op h.d' h.i' hz

theorem Duo.KO_ne (h : Duo O N N') {z w : ℂ} (hz : z ∈ O) (hw : w ∈ O) : KO N N' (z, w) ≠ 0 := by
  by_cases e : z = w
  · rw [KO, ite_eq_left e]
    exact div_ne_zero (h.dne' hz) (h.dne hz)
  · rw [KO, ite_eq_right e]
    exact div_ne_zero (h.ne' hz hw e) (h.ne hz hw e)

/-- The secant slope, with the derivative on the diagonal, is continuous. -/
theorem slope_cont {f : ℂ → ℂ} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {z : ℂ} (hz : z ∈ O) :
    Tendsto (fun p : ℂ × ℂ => if p.1 = p.2 then deriv f p.1 else (f p.1 - f p.2) / (p.1 - p.2))
      (𝓝 (z, z)) (𝓝 (deriv f z)) := by
  have hA : AnalyticAt ℂ f z := hf.analyticAt (hO.mem_nhds hz)
  have hs : HasStrictDerivAt f (deriv f z) z := hA.hasStrictDerivAt
  have h1 := hs.isLittleO
  have h2 : Tendsto (fun p : ℂ × ℂ => (f p.1 - f p.2 - (p.1 - p.2) * deriv f z) / (p.1 - p.2))
      (𝓝 (z, z)) (𝓝 0) := by
    have := h1.tendsto_div_nhds_zero
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using this
  have h3 : Tendsto (fun p : ℂ × ℂ => deriv f p.1) (𝓝 (z, z)) (𝓝 (deriv f z)) :=
    (hA.deriv.continuousAt.tendsto).comp (continuous_fst.tendsto (z, z))
  have h4 := h2.add_const (deriv f z)
  rw [zero_add] at h4
  rw [Metric.tendsto_nhds] at h3 h4 ⊢
  intro ε hε
  filter_upwards [h3 ε hε, h4 ε hε] with p hp1 hp2
  by_cases hp : p.1 = p.2
  · rwa [ite_eq_left hp]
  · rw [ite_eq_right hp]
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    have e : (f p.1 - f p.2) / (p.1 - p.2) =
        (f p.1 - f p.2 - (p.1 - p.2) * deriv f z) / (p.1 - p.2) + deriv f z := by
      field_simp
      ring
    rwa [e]

theorem Duo.KO_cont (h : Duo O N N') : ContinuousOn (KO N N') (O ×ˢ O) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases e : z = w
  · subst e
    have h1 := (slope_cont h.op h.d' hz).div (slope_cont h.op h.d hz) (h.dne hz)
    have h2 : KO N N' (z, z) = deriv N' z / deriv N z := by rw [KO, ite_eq_left rfl]
    rw [ContinuousAt, h2]
    refine h1.congr fun p => ?_
    simp only [Pi.div_apply]
    by_cases hp : p.1 = p.2
    · rw [KO, ite_eq_left hp, ite_eq_left hp, ite_eq_left hp]
    · rw [KO, ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]
      exact div_div_div_cancel_right₀ (sub_ne_zero.2 hp) _ _
  · have hN : ContinuousAt N z := (h.d.differentiableAt (h.op.mem_nhds hz)).continuousAt
    have hN' : ContinuousAt N' z := (h.d'.differentiableAt (h.op.mem_nhds hz)).continuousAt
    have hM : ContinuousAt N w := (h.d.differentiableAt (h.op.mem_nhds hw)).continuousAt
    have hM' : ContinuousAt N' w := (h.d'.differentiableAt (h.op.mem_nhds hw)).continuousAt
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (N' p.1 - N' p.2) / (N p.1 - N p.2)) (z, w) :=
      ((hN'.comp (x := (z, w)) (f := Prod.fst) continuousAt_fst).sub
        (hM'.comp (x := (z, w)) (f := Prod.snd) continuousAt_snd)).div
        ((hN.comp (x := (z, w)) (f := Prod.fst) continuousAt_fst).sub
        (hM.comp (x := (z, w)) (f := Prod.snd) continuousAt_snd)) (h.ne hz hw e)
    refine h1.congr ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
      (show (z, w) ∈ {p : ℂ × ℂ | p.1 ≠ p.2} from e)] with p hp
    rw [KO, ite_eq_right hp]

/-! ### Accessible boundary points -/

/-- A path from the base point to a boundary point, with limits in both charts. -/
structure Acc (O : Set ℂ) (N N' : ℂ → ℂ) (w : ℂ) (γ : ℝ → ℂ) (x y : ℝ) : Prop where
  cont : ContinuousOn γ (Ico 0 1)
  base : γ 0 = w
  mem : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ O
  lim : Tendsto (fun t => N (γ t)) (𝓝[<] 1) (𝓝 x)
  lim' : Tendsto (fun t => N' (γ t)) (𝓝[<] 1) (𝓝 y)

/-- The path read in a chart, with its limit. -/
def rd (N : ℂ → ℂ) (γ : ℝ → ℂ) (x : ℝ) (t : ℝ) : ℂ := if t < 1 then N (γ t) else x

theorem rd_cont {γ : ℝ → ℂ} {x : ℝ} (_hO : IsOpen O) (hN : DifferentiableOn ℂ N O)
    (hc : ContinuousOn γ (Ico 0 1)) (hm : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ O)
    (hl : Tendsto (fun t => N (γ t)) (𝓝[<] 1) (𝓝 x)) : ContinuousOn (rd N γ x) (Icc 0 1) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with h | h
  · have h1 : ContinuousWithinAt (fun s => N (γ s)) (Ico 0 1) t :=
      (hN.continuousOn.comp hc hm) t ⟨ht.1, h⟩
    have h2 : ContinuousWithinAt (rd N γ x) (Ico 0 1) t :=
      h1.congr (fun s hs => by rw [rd, ite_eq_left hs.2]) (by rw [rd, ite_eq_left h])
    refine h2.mono_of_mem_nhdsWithin ?_
    have h3 : Iio (1 : ℝ) ∈ 𝓝 t := Iio_mem_nhds h
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3] with s hs hs'
    exact ⟨hs.1, hs'⟩
  · subst h
    have h1 : rd N γ x 1 = x := by rw [rd, ite_eq_right (lt_irrefl _)]
    rw [ContinuousWithinAt, h1]
    have h2 : Tendsto (rd N γ x) (𝓝[<] 1) (𝓝 x) := by
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < 1 := hs
      rw [rd, ite_eq_left hs']
    refine Tendsto.mono_left ?_ (show 𝓝[Icc 0 1] (1 : ℝ) ≤ 𝓝[<] 1 ⊔ pure 1 from ?_)
    · refine h2.sup ?_
      rw [tendsto_pure_left]
      intro s hs
      rw [h1]
      exact mem_of_mem_nhds hs
    · rw [← nhdsWithin_singleton, ← nhdsWithin_union, Iio_union_right]
      exact nhdsWithin_mono _ Icc_subset_Iic_self

end IGBlueprint.Lib.N11_1FinCyc
