import IGBlueprint.Lib.N29_4FinClock
import IGBlueprint.Lib.N29_4FinIdent

/-! # Node 29.4: increments of the mean against the first coefficient -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

/-- A process with the mean value property against a monotone clock is measurable. -/
theorem meas_of_mvt {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    {I α κ : ℝ≥0 → Ω → ℝ} {c : ℝ} (hαc : ∀ ω, Continuous (α · ω)) (hκ : ∀ ω, Monotone (κ · ω))
    (hαm : ∀ t, Measurable[𝓖 t] (α t)) (hκm : ∀ t, Measurable[𝓖 t] (κ t))
    (hI : ∀ ω s t, s ≤ t → ∃ r ∈ Icc s t, I t ω - I s ω = c * (α r ω * (κ t ω - κ s ω)))
    (h0 : ∀ ω, I 0 ω = 0) (t : ℝ≥0) : Measurable[𝓖 t] (I t) := by
  set R : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (2 ^ n),
    c * (α (pt 0 t n i) ω * (κ (pt 0 t n (i + 1)) ω - κ (pt 0 t n i) ω)) with hR
  have hple : ∀ n i, i ≤ 2 ^ n → pt 0 t n i ≤ t := fun n i hi => (pt_mem zero_le hi).2
  have hRm : ∀ n, Measurable[𝓖 t] (R n) := fun n => by
    refine Finset.measurable_sum (m := 𝓖 t) _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    exact (((hαm _).mono (𝓖.mono (hple n i hi'.le)) le_rfl).mul
      (((hκm _).mono (𝓖.mono (hple n (i + 1) hi')) le_rfl).sub
        ((hκm _).mono (𝓖.mono (hple n i hi'.le)) le_rfl))).const_mul c
  refine @measurable_of_tendsto_metrizable Ω ℝ (𝓖 t) _ _ _ _ R (I t) hRm ?_
  rw [tendsto_pi_nhds]
  intro ω
  have htel : ∀ (g : ℝ≥0 → ℝ) n, ∑ i ∈ Finset.range (2 ^ n), (g (pt 0 t n (i + 1)) - g (pt 0 t n i)) =
      g t - g 0 := fun g n => by
    rw [Finset.sum_range_sub (fun i => g (pt 0 t n i)), pt_top zero_le, pt_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D := |c| * (κ t ω - κ 0 ω) + 1 with hD
  have hκ0 : 0 ≤ κ t ω - κ 0 ω := sub_nonneg.2 (hκ ω zero_le)
  have hD0 : 0 < D := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (osc_small (hαc ω) 0 t zero_le (ε := ε / (2 * D)) (by positivity))
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  have h2 : I t ω = ∑ i ∈ Finset.range (2 ^ n), (I (pt 0 t n (i + 1)) ω - I (pt 0 t n i) ω) := by
    rw [htel (fun s => I s ω), h0, sub_zero]
  rw [Real.dist_eq, h2, hR, ← Finset.sum_sub_distrib]
  have h3 : ∀ i ∈ Finset.range (2 ^ n),
      |c * (α (pt 0 t n i) ω * (κ (pt 0 t n (i + 1)) ω - κ (pt 0 t n i) ω)) -
        (I (pt 0 t n (i + 1)) ω - I (pt 0 t n i) ω)| ≤
      |c| * (ε / (2 * D)) * (κ (pt 0 t n (i + 1)) ω - κ (pt 0 t n i) ω) := by
    intro i hi
    have hst := pt_mono 0 t n (Nat.le_succ i)
    obtain ⟨r, hr, he⟩ := hI ω _ _ hst
    have h4 := h1 i (Finset.mem_range.1 hi) r hr _ (left_mem_Icc.2 hst)
    have h5 : 0 ≤ κ (pt 0 t n (i + 1)) ω - κ (pt 0 t n i) ω := sub_nonneg.2 (hκ ω hst)
    have e1 : c * (α (pt 0 t n i) ω * (κ (pt 0 t n (i + 1)) ω - κ (pt 0 t n i) ω)) -
        (I (pt 0 t n (i + 1)) ω - I (pt 0 t n i) ω) =
        c * (α (pt 0 t n i) ω - α r ω) * (κ (pt 0 t n (i + 1)) ω - κ (pt 0 t n i) ω) := by
      rw [show I (pt 0 t n (i + 1)) ω - I (pt 0 t n i) ω = _ from he]; ring
    rw [e1, abs_mul, abs_mul, abs_of_nonneg h5]
    gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum h3).trans_lt ?_)
  rw [← Finset.mul_sum, htel (fun s => κ s ω)]
  have h6 : |c| * (κ t ω - κ 0 ω) ≤ D := by rw [hD]; linarith
  calc |c| * (ε / (2 * D)) * (κ t ω - κ 0 ω) = |c| * (κ t ω - κ 0 ω) * (ε / (2 * D)) := by ring
    _ ≤ D * (ε / (2 * D)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

/-- The driver is a function of the capacity on the good set. -/
def FlatW (X : Ω → HalfPath) (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) : Prop :=
  ∀ ω ∈ G, ∀ s t, (X ω).cap s = (X ω).cap t → Wb ω s = Wb ω t

/-- The coefficient of the point value against the first coefficient. -/
def al (X : Ω → HalfPath) (q : ℝ) (Wb : Ω → ℝ≥0 → ℝ) (v : ℂ) (ω : Ω) (s : ℝ≥0) : ℝ :=
  cc q * (2 / (Gf (X ω) s v - Wb ω s)).im

/-- The clock that controls all the finite-variation increments. -/
def nu (X : Ω → HalfPath) (w : Word) (e : Ω → ℝ) (ω : Ω) (s : ℝ≥0) : ℝ :=
  Cp X ω s + ∑ i, |rr w i| * ((sd w i).sign * VV (X ω) w s i) +
    |e ω| * ((X ω).edge .right s - (X ω).edge .left s)

theorem width_mono {a : HalfPath} (ha : a.valid) :
    Monotone fun s => a.edge .right s - a.edge .left s := fun s t h => by
  have h1 := edge_mono ha .right h
  have h2 := edge_mono ha .left h
  simp only [Side.sign] at h1 h2
  show a.edge .right s - a.edge .left s ≤ a.edge .right t - a.edge .left t
  linarith

theorem VV_mono {a : HalfPath} (ha : a.valid) (hw : w.legal) (i : Ix w) :
    Monotone fun s => (sd w i).sign * VV a w s i := mark_mono ha (sign_xx hw i)

theorem abs_dV {a : HalfPath} (ha : a.valid) (hw : w.legal) (i : Ix w) {s t : ℝ≥0} (h : s ≤ t) :
    |VV a w t i - VV a w s i| = (sd w i).sign * VV a w t i - (sd w i).sign * VV a w s i := by
  have h1 := VV_mono ha hw i h
  rw [← mul_sub, ← abs_of_nonneg (a := (sd w i).sign * (VV a w t i - VV a w s i)), abs_mul, abs_sign,
    one_mul]
  rw [mul_sub]; exact sub_nonneg.2 h1

theorem nu_mono (h : Pre P F X w G Wb e) (hw : w.legal) (hω : ω ∈ G) : Monotone (nu X w e ω) := by
  have ha := h.val ω hω
  intro s t hst
  unfold nu Cp
  have h1 : ((X ω).cap s : ℝ) ≤ (X ω).cap t := by exact_mod_cast cap_mono ha hst
  have h2 : ∀ i, |rr w i| * ((sd w i).sign * VV (X ω) w s i) ≤
      |rr w i| * ((sd w i).sign * VV (X ω) w t i) := fun i =>
    mul_le_mul_of_nonneg_left (VV_mono ha hw i hst) (abs_nonneg _)
  exact add_le_add (add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i))
    (mul_le_mul_of_nonneg_left (width_mono ha hst) (abs_nonneg _))

/-- The clock dominates its parts. -/
theorem nu_sub (h : Pre P F X w G Wb e) (hw : w.legal) (hω : ω ∈ G) {s t : ℝ≥0} (hst : s ≤ t) :
    nu X w e ω t - nu X w e ω s = (Cp X ω t - Cp X ω s) +
      (∑ i, |rr w i| * |VV (X ω) w t i - VV (X ω) w s i| +
        |e ω| * (((X ω).edge .right t - (X ω).edge .left t) - ((X ω).edge .right s - (X ω).edge .left s))) := by
  have ha := h.val ω hω
  simp only [abs_dV ha hw _ hst]
  unfold nu
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

section
variable (hw : w.legal)
  (hM : A0 w ≤ M) {v : ℂ} (hv : 200 * M ≤ v.im)
include hw hM hv

theorem regAl (h : Pre P F X w G Wb e) (hq : 0 < q) : Reg P F G (Sg X w G Wb e M) (al X q Wb v) := by
  have hM1 := (A0_ge w).trans hM
  obtain ⟨h1, h2⟩ := h.regG hw hM (z := v) (by linarith)
  have h3 := h.regW hw hM
  have hd : ∀ ω ∈ G, ∀ s ≤ Sg X w G Wb e M ω, 49 ≤ ‖Gf (X ω) s v - Wb ω s‖ := fun ω hω s hs =>
    den_low (h.val ω hω) hM1 (h.bdM hw hM hω) (by linarith) hs _
  refine ⟨fun t => ?_, fun ω hω => ?_, cc q * 1, fun ω hω s hs => ?_⟩
  · have h4 : Measurable[nullAugmented F P t] fun ω => cc q * (2 /
        (((St G (Sg X w G Wb e M) (fun ω s => (Gf (X ω) s v).re) t ω : ℝ) : ℂ) +
          ((St G (Sg X w G Wb e M) (fun ω s => (Gf (X ω) s v).im) t ω : ℝ) : ℂ) * Complex.I -
          ((St G (Sg X w G Wb e M) Wb t ω : ℝ) : ℂ))).im :=
      (Complex.measurable_im.comp (measurable_const.div
        (((Complex.measurable_ofReal.comp (h2.meas t)).add
          ((Complex.measurable_ofReal.comp (h1.meas t)).mul_const _)).sub
          (Complex.measurable_ofReal.comp (h3.meas t))))).const_mul _
    convert h4 using 1
    funext ω
    unfold St al
    split_ifs
    · rw [Complex.re_add_im]
    · simp
  · refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (continuousOn_const.div
      ((Gf_cont (h.val ω hω) hM1 (h.bdM hw hM hω) (by linarith)).sub
        (Complex.continuous_ofReal.comp (h.Wc ω hω)).continuousOn) fun s hs h0 => ?_))
    have := hd ω hω s hs
    rw [h0, norm_zero] at this; linarith
  · unfold al
    rw [abs_mul, abs_of_pos (cc_pos hq)]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) (cc_pos hq).le
    have := hd ω hω s hs
    rw [norm_div, Complex.norm_ofNat, div_le_one (by linarith)]
    linarith

omit hv in
theorem nu_bdd (h : Pre P F X w G Wb e) (hω : ω ∈ G) {s : ℝ≥0} (hs : s ≤ Sg X w G Wb e M ω) :
    |nu X w e ω s| ≤ M ^ 2 + Sw w * UU w M + EE w M := by
  have ha := h.val ω hω
  have hM1 := (A0_ge w).trans hM
  have hη := fun r hr => h.bdM hw hM hω r (le_trans hr hs)
  have hUU := UU_nonneg w (by linarith : 0 ≤ M)
  unfold nu
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · have h1 := two_cap_le ha (by linarith : 0 < M) hη
    unfold Cp
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    linarith [NNReal.coe_nonneg ((X ω).cap s)]
  · unfold Sw; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_abs, abs_mul, abs_sign, one_mul]
    exact mul_le_mul_of_nonneg_left (VV_le ha hw hM1 hη i) (abs_nonneg _)
  · rw [abs_mul, abs_abs, abs_of_nonneg (sub_nonneg.2 (LR ha s))]
    exact e_le ha hw hM1 hη (h.Wi ω hω s) (h.bd hw hω hM hs).2

omit hv in
theorem inc_step (h : Pre P F X w G Wb e) (hq : 0 < q) (hv50 : 50 * M ≤ v.im) (hω : ω ∈ G) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ Sg X w G Wb e M ω) :
    |(Np X q w b Wb e v ω t - Np X q w b Wb e v ω s) -
        al X q Wb v ω s * (Al X w Wb e ω t - Al X w Wb e ω s)| ≤
      cc q * 4 * (Al X w Wb e ω t - Al X w Wb e ω s) ^ 2 +
      (cc q * (2 + Sw w + EE w M) + |chi q|) * (Cp X ω t - Cp X ω s) +
      cc q * (2 + (2 * (Sw w * UU w M) + EE w M)) *
        (∑ i, |rr w i| * |VV (X ω) w t i - VV (X ω) w s i| +
          |e ω| * (((X ω).edge .right t - (X ω).edge .left t) -
            ((X ω).edge .right s - (X ω).edge .left s))) := by
  have hM1 := (A0_ge w).trans hM
  have hcc := cc_pos hq
  have ha := h.val ω hω
  have hSw := Sw_nonneg w
  have hEE := EE_nonneg w (by linarith : 0 ≤ M)
  have hηt := fun r hr => h.bdM hw hM hω r (le_trans hr ht)
  have hηs := fun r hr => h.bdM hw hM hω r (le_trans hr (hst.trans ht))
  have hE := e_le ha hw hM1 hηt (h.Wi ω hω t) (h.bd hw hω hM ht).2
  have hVs := fun i => VV_le ha hw hM1 hηs i
  have hVt := fun i => VV_le ha hw hM1 hηt i
  have hwid := width_mono ha hst
  have hw0 := sub_nonneg.2 (LR ha s)
  have hBB : ∑ i, |rr w i| * |VV (X ω) w t i - VV (X ω) w s i| +
      |e ω| * (((X ω).edge .right t - (X ω).edge .left t) -
        ((X ω).edge .right s - (X ω).edge .left s)) ≤ 2 * (Sw w * UU w M) + EE w M := by
    have h1 : ∑ i, |rr w i| * |VV (X ω) w t i - VV (X ω) w s i| ≤ 2 * (Sw w * UU w M) := by
      have : 2 * (Sw w * UU w M) = ∑ i, |rr w i| * (UU w M + UU w M) := by
        rw [← Finset.sum_mul]; unfold Sw; ring
      rw [this]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hVt i) (hVs i))) (abs_nonneg _)
    have h2 : |e ω| * (((X ω).edge .right t - (X ω).edge .left t) -
        ((X ω).edge .right s - (X ω).edge .left s)) ≤ EE w M := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hE
      linarith
    exact add_le_add h1 h2
  have hL : (X ω).edge .left t ≤ (X ω).edge .left s := by
    have := edge_mono ha .left hst
    simp only [Side.sign] at this; linarith
  have hR : (X ω).edge .right s ≤ (X ω).edge .right t := by
    have := edge_mono ha .right hst
    simp only [Side.sign] at this; linarith
  have hinc := NN_inc (b := b) (χ := chi q) (r := rr w) (e := e ω) (W := Wb ω s) (W' := Wb ω t)
    (V := VV (X ω) w s) (V' := VV (X ω) w t) (D := (Lf (X ω) s v).im)
    (D' := (Lf (X ω) t v).im) (y := Gf (X ω) s v) (y' := Gf (X ω) t v) hcc.le
    (by linarith [im_far' ha hM1 hηs le_rfl hv50]) (by linarith [im_far' ha hM1 hηt le_rfl hv50])
    (LR ha t) hL hR hE hBB
  have hG := inc_map ha hM1 hηt hst hv50
  have hLi := (Complex.abs_im_le_norm _).trans (inc_log ha hM1 hηt hst hv50)
  rw [Complex.sub_im] at hLi
  have eα : al X q Wb v ω s = -(2 * cc q * Pk (Gf (X ω) s v) (Wb ω s)) := by
    unfold al Pk
    rw [div_eq_mul_inv]
    have : ((2 : ℂ) * (Gf (X ω) s v - (Wb ω s : ℂ))⁻¹).im =
        2 * ((Gf (X ω) s v - (Wb ω s : ℂ))⁻¹).im := by simp
    rw [this]; ring
  rw [eα]
  refine hinc.trans ?_
  set Q := ∑ i, |rr w i| * |VV (X ω) w t i - VV (X ω) w s i| +
      |e ω| * (((X ω).edge .right t - (X ω).edge .left t) -
        ((X ω).edge .right s - (X ω).edge .left s))
  set dA := Al X w Wb e ω t - Al X w Wb e ω s
  change cc q * (4 * dA ^ 2 + (2 + Sw w + EE w M) * ‖Gf (X ω) t v - Gf (X ω) s v‖ +
    (2 + (2 * (Sw w * UU w M) + EE w M)) * Q) + |chi q| * |(Lf (X ω) t v).im - (Lf (X ω) s v).im| ≤ _
  have h1 : (2 + Sw w + EE w M) * ‖Gf (X ω) t v - Gf (X ω) s v‖ ≤
      (2 + Sw w + EE w M) * (Cp X ω t - Cp X ω s) :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  have h2 : |chi q| * |(Lf (X ω) t v).im - (Lf (X ω) s v).im| ≤
      |chi q| * (Cp X ω t - Cp X ω s) := mul_le_mul_of_nonneg_left hLi (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h1 hcc.le
  calc _ = cc q * 4 * dA ^ 2 + cc q * ((2 + Sw w + EE w M) * ‖Gf (X ω) t v - Gf (X ω) s v‖) +
        cc q * (2 + (2 * (Sw w * UU w M) + EE w M)) * Q +
          |chi q| * |(Lf (X ω) t v).im - (Lf (X ω) s v).im| := by ring
    _ ≤ cc q * 4 * dA ^ 2 + cc q * ((2 + Sw w + EE w M) * (Cp X ω t - Cp X ω s)) +
        cc q * (2 + (2 * (Sw w * UU w M) + EE w M)) * Q + |chi q| * (Cp X ω t - Cp X ω s) :=
        add_le_add (add_le_add (add_le_add le_rfl h3) le_rfl) h2
    _ = _ := by ring

omit hv in
theorem nu_step (h : Pre P F X w G Wb e) (hω : ω ∈ G) {s t : ℝ≥0} (hst : s ≤ t) {K k1 k2 k3 : ℝ}
    (h1 : k1 ≤ K) (h2 : k2 ≤ K) (h3 : k3 ≤ K) (x : ℝ) :
    k1 * x ^ 2 + k2 * (Cp X ω t - Cp X ω s) + k3 *
        (∑ i, |rr w i| * |VV (X ω) w t i - VV (X ω) w s i| +
          |e ω| * (((X ω).edge .right t - (X ω).edge .left t) -
            ((X ω).edge .right s - (X ω).edge .left s))) ≤
      K * (x ^ 2 + (nu X w e ω t - nu X w e ω s)) := by
  have ha := h.val ω hω
  rw [nu_sub h hw hω hst]
  have hκ0 : 0 ≤ Cp X ω t - Cp X ω s := by
    unfold Cp; exact sub_nonneg.2 (by exact_mod_cast cap_mono ha hst)
  have hQ0 : 0 ≤ ∑ i, |rr w i| * |VV (X ω) w t i - VV (X ω) w s i| +
      |e ω| * (((X ω).edge .right t - (X ω).edge .left t) -
        ((X ω).edge .right s - (X ω).edge .left s)) :=
    add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
      (mul_nonneg (abs_nonneg _) (sub_nonneg.2 (width_mono ha hst)))
  calc _ ≤ K * x ^ 2 + K * (Cp X ω t - Cp X ω s) + K * _ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right h2 hκ0)) (mul_le_mul_of_nonneg_right h3 hQ0)
    _ = _ := by ring

end

end IGBlueprint.Lib.N29_4Fin
