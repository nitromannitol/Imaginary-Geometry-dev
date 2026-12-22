import IGBlueprint.Lib.N11_1RepConvTail

/-! # Node 11.1, `Conv`: the angles of the marks converge, and one marker moves freely -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive continuous_shiftDrive)
open InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

variable {W V : ℝ → ℝ} {η : ℝ → ℂ} {τ : ℝ≥0∞} {z ζ : ℂ} {r : ℝ}

/-! ### Reflection -/

theorem arg_neg_conj {w : ℂ} (hw : 0 < w.im) : (-conj w).arg = Real.pi - w.arg := by
  have h1 : 0 < (-conj w).im := by simpa using hw
  have h2 : (conj w).arg = -w.arg := by
    rw [Complex.arg_conj, ite_eq_right]
    exact fun h => by
      have := (Complex.arg_eq_pi_iff.1 h).2
      exact hw.ne' this
  have h3 : conj w = -(-conj w) := (neg_neg _).symm
  have h4 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1
  rw [← h3, h2] at h4
  linarith

theorem mirror_mem (_hV : Continuous V) (hr : 0 ≤ r) (hζ : ζ ∈ QuantumZipper.H \ fwdHull V r) :
    -conj ζ ∈ QuantumZipper.H \ fwdHull (fun s => -V s) r :=
  ⟨by simpa [QuantumZipper.H] using (show 0 < ζ.im from hζ.1),
    fun h => hζ.2 ((QuantumZipper.LoewnerAlgebra.mem_fwdHull_reflect_iff V hr ζ).1 h)⟩

theorem mirror_map (hV : Continuous V) (hr : 0 ≤ r) (hζ : ζ ∈ QuantumZipper.H \ fwdHull V r) :
    fwdMap (fun s => -V s) r (-conj ζ) = -conj (fwdMap V r ζ) :=
  QuantumZipper.LoewnerAlgebra.fwdMap_reflect V hV hr hζ.1

theorem mirror_arg (hV : Continuous V) (hr : 0 ≤ r) (hζ : ζ ∈ QuantumZipper.H \ fwdHull V r) (p : ℝ) :
    (fwdMap (fun s => -V s) r (-conj ζ) - (p : ℝ)).arg = Real.pi - (fwdMap V r ζ - ((-p : ℝ) : ℂ)).arg := by
  have h1 : 0 < (fwdMap V r ζ - ((-p : ℝ) : ℂ)).im := by
    simpa using im_flow_pos hV hζ ⟨hr, le_rfl⟩
  rw [← arg_neg_conj h1, mirror_map hV hr hζ]
  congr 1
  rw [map_sub, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-! ### The shifted chain -/

theorem Run.shift (h : Run W η τ z) {u s : ℝ≥0} (hus : u ≤ s) (hs : (s : ℝ≥0∞) < τ) :
    fwdMap W u z ∈ QuantumZipper.H \ fwdHull (shiftDrive W u) (s - u) ∧
      fwdMap (shiftDrive W u) (s - u) (fwdMap W u z) = fwdMap W s z := by
  have h1 : (0 : ℝ) ≤ s - u := sub_nonneg.2 (NNReal.coe_le_coe.2 hus)
  have h2 := InteractingSLE.fwdMap_add_shift h.cont h.zero (s := u) (r := s - u) u.coe_nonneg h1 (z := z)
  rw [add_sub_cancel] at h2
  exact h2 (h.off s hs)

/-- The hidden angle on the two sides of the tip. -/
theorem Run.sides (h : Run W η τ z) {u s : ℝ≥0} (hus : u ≤ s) (hs : (s : ℝ≥0∞) < τ) :
    let α := (fwdMap W u z).arg
    let p := (fwdMap W s z - (bp (shiftDrive W u) (s - u) : ℝ)).arg
    let q := (fwdMap W s z - (bm (shiftDrive W u) (s - u) : ℝ)).arg
    α ≤ p ∧ q ≤ α ∧ (fwdMap W s z).arg ≤ p ∧ q ≤ (fwdMap W s z).arg ∧
      mang (shiftDrive W u) (fwdMap W u z) 0 (s - u) = p ∧
      mang (fun x => -shiftDrive W u x) (-conj (fwdMap W u z)) 0 (s - u) = Real.pi - q := by
  intro α p q
  obtain ⟨h1, h2⟩ := h.shift hus hs
  have hr : (0 : ℝ) ≤ s - u := sub_nonneg.2 (NNReal.coe_le_coe.2 hus)
  have hV := continuous_shiftDrive h.cont (u : ℝ)
  have hV0 := QuantumZipper.RS.shiftDrive_zero W u
  have e1 : mang (shiftDrive W u) (fwdMap W u z) 0 (s - u) = p := by rw [mang, h2]; rfl
  have e2 : mang (fun x => -shiftDrive W u x) (-conj (fwdMap W u z)) 0 (s - u) = Real.pi - q := by
    rw [mang, mirror_arg hV hr h1, h2]
    show _ = Real.pi - (fwdMap W s z - (bm (shiftDrive W u) (s - u) : ℝ)).arg
    unfold bm
    congr 5
    ring
  have hpos : 0 < (fwdMap W s z).im := im_flow_pos h.cont (h.off s hs) ⟨s.coe_nonneg, le_rfl⟩
  have h3 := arg_le_mang hV hV0 hr h1 ⟨hr, le_rfl⟩
  have h4 := arg_le_mang (W := fun x => -shiftDrive W u x) hV.neg (by simp) hr (mirror_mem hV hr h1) ⟨hr, le_rfl⟩
  rw [e1] at h3
  rw [e2, arg_neg_conj h1.1] at h4
  have h5 := arg_sub_mono hpos (bp_nonneg hV hr)
  have h6 := arg_sub_mono hpos (bm_nonpos hV hr)
  rw [Complex.ofReal_zero, sub_zero] at h5 h6
  exact ⟨h3, by linarith, h5, h6, e1, e2⟩

/-- **The angle of the tip converges.** -/
theorem Run.tip (h : Run W η τ z) : ∃ φ : ℝ, Tendsto (fun s : ℝ≥0 => (fwdMap W s z).arg) (tail τ) (𝓝 φ) := by
  have := tail_neBot h.pos
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨u, hu, huτ⟩ := ((h.hid_small (ε := ε / 3) (by positivity)).and (tail_lt τ)).exists
  refine ⟨_, image_mem_map ((tail_ge huτ).and (tail_lt τ)), ?_⟩
  have key : ∀ s : ℝ≥0, u ≤ s → (s : ℝ≥0∞) < τ → |(fwdMap W s z).arg - (fwdMap W u z).arg| ≤ ε / 3 := fun s h1 h2 => by
    have h3 := hu s h1 h2
    obtain ⟨h4, h5, h6, h7, -⟩ := h.sides h1 h2
    unfold hid at h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩ _ ⟨t, ⟨h3, h4⟩, rfl⟩
  have h5 := abs_le.1 (key s h1 h2)
  have h6 := abs_le.1 (key t h3 h4)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-! ### Monotone limits -/

theorem tail_mono (_hτ : 0 < τ) {f : ℝ≥0 → ℝ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < τ) {a b : ℝ}
    (hf : ∀ s t : ℝ≥0, u ≤ s → s ≤ t → (t : ℝ≥0∞) < τ → f s ≤ f t)
    (hb : ∀ s : ℝ≥0, u ≤ s → (s : ℝ≥0∞) < τ → a ≤ f s ∧ f s ≤ b) : ∃ φ ∈ Icc a b, Tendsto f (tail τ) (𝓝 φ) := by
  set S := f '' {s : ℝ≥0 | u ≤ s ∧ (s : ℝ≥0∞) < τ} with hS
  have hne : S.Nonempty := ⟨_, u, ⟨le_rfl, hu⟩, rfl⟩
  have hbd : BddAbove S := ⟨b, by rintro _ ⟨s, hs, rfl⟩; exact (hb s hs.1 hs.2).2⟩
  have hle : ∀ s : ℝ≥0, u ≤ s → (s : ℝ≥0∞) < τ → f s ≤ sSup S := fun s h1 h2 => le_csSup hbd ⟨s, ⟨h1, h2⟩, rfl⟩
  refine ⟨sSup S, ⟨(hb u le_rfl hu).1.trans (hle u le_rfl hu), csSup_le hne ?_⟩, tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; exact (hb s hs.1 hs.2).2
  · obtain ⟨_, ⟨s, hs, rfl⟩, hcs⟩ := exists_lt_of_lt_csSup hne hc
    filter_upwards [tail_ge hs.2, tail_lt τ] with t h1 h2 using hcs.trans_le (hf s t hs.1 h1 h2)
  · filter_upwards [tail_ge hu, tail_lt τ] with t h1 h2 using (hle t h1 h2).trans_lt hc

theorem tail_anti (hτ : 0 < τ) {f : ℝ≥0 → ℝ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < τ) {a b : ℝ}
    (hf : ∀ s t : ℝ≥0, u ≤ s → s ≤ t → (t : ℝ≥0∞) < τ → f t ≤ f s)
    (hb : ∀ s : ℝ≥0, u ≤ s → (s : ℝ≥0∞) < τ → a ≤ f s ∧ f s ≤ b) : ∃ φ ∈ Icc a b, Tendsto f (tail τ) (𝓝 φ) := by
  obtain ⟨φ, h1, h2⟩ := tail_mono hτ hu (f := fun s => -f s) (a := -b) (b := -a)
    (fun s t h1 h2 h3 => neg_le_neg (hf s t h1 h2 h3)) fun s h1 h2 => ⟨neg_le_neg (hb s h1 h2).2, neg_le_neg (hb s h1 h2).1⟩
  exact ⟨-φ, ⟨by linarith [h1.2], by linarith [h1.1]⟩, by simpa using h2.neg⟩

theorem arg_mem {w : ℂ} (hw : 0 < w.im) (p : ℝ) : (w - (p : ℝ)).arg ∈ Icc 0 Real.pi :=
  ⟨Complex.arg_nonneg_iff.2 (by simpa using hw.le), Complex.arg_le_pi _⟩

/-- **The angle seen from a mark on the right converges.** -/
theorem Run.right (h : Run W η τ z) (x : ℝ) :
    ∃ φ : ℝ, Tendsto (fun s : ℝ≥0 => (fwdMap W s z - ((rightImg W x s - W s : ℝ) : ℂ)).arg) (tail τ) (𝓝 φ) := by
  suffices hm : ∀ s t : ℝ≥0, 0 ≤ s → s ≤ t → (t : ℝ≥0∞) < τ → mang W z x s ≤ mang W z x t by
    obtain ⟨φ, -, h1⟩ := tail_mono h.pos (u := 0) (by simpa using h.pos)
      (f := fun s : ℝ≥0 => mang W z x s) (a := 0) (b := Real.pi) hm
      fun s _ h2 => arg_mem (im_flow_pos h.cont (h.off s h2) ⟨s.coe_nonneg, le_rfl⟩) _
    exact ⟨φ, h1⟩
  intro s t _ h2 h3
  exact mang_mono h.cont (h.off t h3) x ⟨s.coe_nonneg, NNReal.coe_le_coe.2 h2⟩ ⟨t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.2 h2)

/-- **The angle seen from a mark on the left converges.** -/
theorem Run.left (h : Run W η τ z) (x : ℝ) :
    ∃ φ : ℝ, Tendsto (fun s : ℝ≥0 => (fwdMap W s z - ((-rightImg (fun s => -W s) x s - W s : ℝ) : ℂ)).arg)
      (tail τ) (𝓝 φ) := by
  have key : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → mang (fun s => -W s) (-conj z) x s =
      Real.pi - (fwdMap W s z - ((-rightImg (fun s => -W s) x s - W s : ℝ) : ℂ)).arg := fun s hs => by
    rw [mang, mirror_arg h.cont s.coe_nonneg (h.off s hs)]
    congr 4
    ring
  suffices hm : ∀ s t : ℝ≥0, 0 ≤ s → s ≤ t → (t : ℝ≥0∞) < τ →
      (fwdMap W t z - ((-rightImg (fun s => -W s) x t - W t : ℝ) : ℂ)).arg ≤
        (fwdMap W s z - ((-rightImg (fun s => -W s) x s - W s : ℝ) : ℂ)).arg by
    obtain ⟨φ, -, h1⟩ := tail_anti h.pos (u := 0) (by simpa using h.pos)
      (f := fun s : ℝ≥0 => (fwdMap W s z - ((-rightImg (fun s => -W s) x s - W s : ℝ) : ℂ)).arg)
      (a := 0) (b := Real.pi) hm
      fun s _ h2 => arg_mem (im_flow_pos h.cont (h.off s h2) ⟨s.coe_nonneg, le_rfl⟩) _
    exact ⟨φ, h1⟩
  intro s t _ h2 h3
  · have h4 := mang_mono (W := fun s => -W s) h.cont.neg (mirror_mem h.cont t.coe_nonneg (h.off t h3)) x
      ⟨s.coe_nonneg, NNReal.coe_le_coe.2 h2⟩ ⟨t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.2 h2)
    rw [key t h3, key s ((ENNReal.coe_le_coe.2 h2).trans_lt h3)] at h4
    linarith

/-! ### The free marker -/

theorem arg_diag {b : ℝ} (hb : 0 < b) : ((-b : ℝ) + (b : ℝ) * Complex.I : ℂ).arg = 3 * Real.pi / 4 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h1 : ((-b : ℝ) + (b : ℝ) * Complex.I : ℂ) =
      ((b * √2 : ℝ) : ℂ) * (Real.cos (3 * Real.pi / 4) + Real.sin (3 * Real.pi / 4) * Complex.I) := by
    have e : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    have h3 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h4 : b * √2 * (√2 / 2) = b := by linear_combination b / 2 * h3
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
      linear_combination h4
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
      linear_combination -h4
  rw [h1, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
  constructor <;> linarith [Real.pi_pos]

theorem free_right (hV : Continuous V) (h0 : V 0 = 0) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) (ha : ζ.arg ≤ Real.pi / 2)
    {J : Set ℝ} (hJ : ∀ r ∈ J, 0 ≤ r ∧ ζ ∈ QuantumZipper.H \ fwdHull V r ∧ mang V ζ 0 r ≤ ζ.arg + Real.pi / 8) :
    ∃ y : ℝ, ∀ r ∈ J, Alive V y r ∧ ang V ζ y r ∈ Icc (3 * Real.pi / 4) (7 * Real.pi / 8) := by
  have hp := Real.pi_pos
  have he : (ζ - ((ζ.re + ζ.im : ℝ) : ℂ)).arg = 3 * Real.pi / 4 := by
    rw [← arg_diag (show 0 < ζ.im from hζ)]
    congr 1
    apply Complex.ext <;> simp
  refine ⟨ζ.re + ζ.im, fun r hr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hJ r hr
  have h4 : Alive V (ζ.re + ζ.im) r := alive_of_lt hV h0 h1 h2 (by rw [he]; linarith)
  have h5 := ang_le_add hV h0 h1 h2 h4
  have h6 := ang_mono hV h2 h1 h4 ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
  rw [ang_zero hV h0 h1 h2 h4, he] at h6
  rw [he] at h5
  exact ⟨h4, h6, by linarith⟩

/-- **A marker which moves freely until the last time.** Its angle is monotone at all points which are not
swallowed, and it stays away from `0` and `π` at `z`. -/
theorem Run.free (h : Run W η τ z) : ∃ (u : ℝ≥0) (v : ℝ≥0 → ℝ), (u : ℝ≥0∞) < τ ∧
    (∃ δ > 0, ∀ s : ℝ≥0, u ≤ s → (s : ℝ≥0∞) < τ → (fwdMap W s z - (v s : ℝ)).arg ∈ Icc δ (Real.pi - δ)) ∧
    ∀ z' : ℂ, (∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → z' ∈ QuantumZipper.H \ fwdHull W s) →
      ∃ φ, Tendsto (fun s : ℝ≥0 => (fwdMap W s z' - (v s : ℝ)).arg) (tail τ) (𝓝 φ) := by
  have hp := Real.pi_pos
  have := tail_neBot h.pos
  obtain ⟨u, hu, huτ⟩ := ((h.hid_small (ε := Real.pi / 8) (by positivity)).and (tail_lt τ)).exists
  have hV := continuous_shiftDrive h.cont (u : ℝ)
  have hV0 := QuantumZipper.RS.shiftDrive_zero W u
  have hζ := (h.shift le_rfl huτ).1.1
  have hsh : ∀ z' : ℂ, (∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → z' ∈ QuantumZipper.H \ fwdHull W s) → ∀ s : ℝ≥0, u ≤ s →
      (s : ℝ≥0∞) < τ → fwdMap W u z' ∈ QuantumZipper.H \ fwdHull (shiftDrive W u) (s - u) ∧
      fwdMap (shiftDrive W u) (s - u) (fwdMap W u z') = fwdMap W s z' := by
    intro z' hz' s hus hs
    have h1 : (0 : ℝ) ≤ s - u := sub_nonneg.2 (NNReal.coe_le_coe.2 hus)
    have h2 := InteractingSLE.fwdMap_add_shift h.cont h.zero (s := u) (r := s - u) u.coe_nonneg h1 (z := z')
    rw [add_sub_cancel] at h2
    exact h2 (hz' s hs)
  have hr0 : ∀ s : ℝ≥0, u ≤ s → (0 : ℝ) ≤ s - u := fun s hs => sub_nonneg.2 (NNReal.coe_le_coe.2 hs)
  set J : Set ℝ := {r | ∃ s : ℝ≥0, u ≤ s ∧ (s : ℝ≥0∞) < τ ∧ r = s - u} with hJ
  rcases le_total (fwdMap W u z).arg (Real.pi / 2) with ha | ha
  · obtain ⟨y, hy⟩ := free_right hV hV0 hζ ha (J := J) (by
      rintro _ ⟨s, h1, h2, rfl⟩
      obtain ⟨h4, h5, h6, h7, h8, -⟩ := h.sides h1 h2
      have h9 := hu s h1 h2
      unfold hid at h9
      exact ⟨hr0 s h1, (h.shift h1 h2).1, by rw [h8]; linarith⟩)
    refine ⟨u, fun s => cflow (shiftDrive W u) y (s - u), huτ, ⟨Real.pi / 8, by positivity, fun s h1 h2 => ?_⟩,
      fun z' hz' => ?_⟩
    · have h3 := (hy _ ⟨s, h1, h2, rfl⟩).2
      rw [ang, (h.shift h1 h2).2] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · suffices hm : ∀ s t : ℝ≥0, u ≤ s → s ≤ t → (t : ℝ≥0∞) < τ →
          (fwdMap W s z' - (cflow (shiftDrive W u) y (s - u) : ℝ)).arg ≤
            (fwdMap W t z' - (cflow (shiftDrive W u) y (t - u) : ℝ)).arg by
        obtain ⟨φ, -, h1⟩ := tail_mono h.pos huτ (a := 0) (b := Real.pi)
          (f := fun s : ℝ≥0 => (fwdMap W s z' - (cflow (shiftDrive W u) y (s - u) : ℝ)).arg) hm
          fun s h1 h2 => arg_mem (im_flow_pos h.cont (hz' s h2) ⟨s.coe_nonneg, le_rfl⟩) _
        exact ⟨φ, h1⟩
      intro s t h1 h2 h3
      · have h4 := ang_mono hV (hsh z' hz' t (h1.trans h2) h3).1 (hr0 t (h1.trans h2))
          (hy _ ⟨t, h1.trans h2, h3, rfl⟩).1 ⟨hr0 s h1, sub_le_sub_right (NNReal.coe_le_coe.2 h2) _⟩
          ⟨hr0 t (h1.trans h2), le_rfl⟩ (sub_le_sub_right (NNReal.coe_le_coe.2 h2) _)
        rwa [ang, ang, (hsh z' hz' t (h1.trans h2) h3).2,
          (hsh z' hz' s h1 ((ENNReal.coe_le_coe.2 h2).trans_lt h3)).2] at h4
  · have hζ' : -conj (fwdMap W u z) ∈ QuantumZipper.H := by
      simpa [QuantumZipper.H] using (show 0 < (fwdMap W u z).im from hζ)
    have key : ∀ z' : ℂ, (∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → z' ∈ QuantumZipper.H \ fwdHull W s) → ∀ s : ℝ≥0, u ≤ s →
        (s : ℝ≥0∞) < τ → ∀ y, ang (fun x => -shiftDrive W u x) (-conj (fwdMap W u z')) y (s - u) =
          Real.pi - (fwdMap W s z' - ((-cflow (fun x => -shiftDrive W u x) y (s - u) : ℝ) : ℂ)).arg :=
      fun z' hz' s h1 h2 y => by
        rw [ang, mirror_arg hV (hr0 s h1) (hsh z' hz' s h1 h2).1, (hsh z' hz' s h1 h2).2]
    obtain ⟨y, hy⟩ := free_right (V := fun x => -shiftDrive W u x) hV.neg (by simp) hζ'
      (by rw [arg_neg_conj hζ]; linarith) (J := J) (by
      rintro _ ⟨s, h1, h2, rfl⟩
      obtain ⟨h4, h5, h6, h7, -, h8⟩ := h.sides h1 h2
      have h9 := hu s h1 h2
      unfold hid at h9
      exact ⟨hr0 s h1, mirror_mem hV (hr0 s h1) (h.shift h1 h2).1, by rw [h8, arg_neg_conj hζ]; linarith⟩)
    refine ⟨u, fun s => -cflow (fun x => -shiftDrive W u x) y (s - u), huτ,
      ⟨Real.pi / 8, by positivity, fun s h1 h2 => ?_⟩, fun z' hz' => ?_⟩
    · have h3 := (hy _ ⟨s, h1, h2, rfl⟩).2
      rw [key z h.off s h1 h2] at h3
      exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
    · suffices hm : ∀ s t : ℝ≥0, u ≤ s → s ≤ t → (t : ℝ≥0∞) < τ →
          (fwdMap W t z' - ((-cflow (fun x => -shiftDrive W u x) y (t - u) : ℝ) : ℂ)).arg ≤
            (fwdMap W s z' - ((-cflow (fun x => -shiftDrive W u x) y (s - u) : ℝ) : ℂ)).arg by
        obtain ⟨φ, -, h1⟩ := tail_anti h.pos huτ (a := 0) (b := Real.pi)
          (f := fun s : ℝ≥0 => (fwdMap W s z' - ((-cflow (fun x => -shiftDrive W u x) y (s - u) : ℝ) : ℂ)).arg) hm
          fun s h1 h2 => arg_mem (im_flow_pos h.cont (hz' s h2) ⟨s.coe_nonneg, le_rfl⟩) _
        exact ⟨φ, h1⟩
      intro s t h1 h2 h3
      · have h4 := ang_mono (W := fun x => -shiftDrive W u x) hV.neg
          (mirror_mem hV (hr0 t (h1.trans h2)) (hsh z' hz' t (h1.trans h2) h3).1) (hr0 t (h1.trans h2))
          (hy _ ⟨t, h1.trans h2, h3, rfl⟩).1 ⟨hr0 s h1, sub_le_sub_right (NNReal.coe_le_coe.2 h2) _⟩
          ⟨hr0 t (h1.trans h2), le_rfl⟩ (sub_le_sub_right (NNReal.coe_le_coe.2 h2) _)
        rw [key z' hz' t (h1.trans h2) h3, key z' hz' s h1 ((ENNReal.coe_le_coe.2 h2).trans_lt h3)] at h4
        linarith

end IGBlueprint.Lib.N11_1Rep
