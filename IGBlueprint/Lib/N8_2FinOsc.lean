import IGBlueprint.Lib.MathlibAll

/-!
# Node 8.2: truncated oscillation functionals of a path

`dS S x x'` is the truncated uniform distance on `[0,S]`, `oA T h x` the truncated size of `h x` on
`[0,T]` and `oB T h x` the truncated oscillation over times at most `h` apart. All are suprema over
countable families, hence measurable, and `oA`, `oB` are Lipschitz for `dS`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Fin

/-- Truncated absolute value. -/
def m1 (r : ℝ) : ℝ := min 1 |r|

theorem m1_nonneg (r : ℝ) : 0 ≤ m1 r := le_min zero_le_one (abs_nonneg r)
theorem m1_le_one (r : ℝ) : m1 r ≤ 1 := min_le_left _ _
theorem m1_zero : m1 0 = 0 := by simp [m1]
theorem m1_neg (r : ℝ) : m1 (-r) = m1 r := by simp [m1]
theorem m1_mono {r s : ℝ} (h : |r| ≤ |s|) : m1 r ≤ m1 s := min_le_min_left 1 h
theorem m1_le_abs (r : ℝ) : m1 r ≤ |r| := min_le_right _ _

theorem m1_add (r s : ℝ) : m1 (r + s) ≤ m1 r + m1 s := by
  unfold m1
  rcases le_total 1 |r| with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 |r + s|, m1_nonneg s, show m1 s = min 1 |s| from rfl]
  · rcases le_total 1 |s| with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left 1 |r + s|, m1_nonneg r, show m1 r = min 1 |r| from rfl]
    · rw [min_eq_right h, min_eq_right h']; exact (min_le_right _ _).trans (abs_add_le r s)

theorem abs_m1_sub (r s : ℝ) : |m1 r - m1 s| ≤ m1 (r - s) := by
  have h1 := m1_add (r - s) s
  have h2 := m1_add (s - r) r
  rw [sub_add_cancel] at h1 h2
  rw [← m1_neg (s - r), neg_sub] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous_m1 : Continuous m1 := continuous_const.min continuous_abs

theorem bdd_m1 {ι : Type*} (f : ι → ℝ) : BddAbove (range fun i => m1 (f i)) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact m1_le_one _⟩

theorem abs_ciSup_sub {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {c : ℝ}
    (h : ∀ i, m1 (f i - g i) ≤ c) : |(⨆ i, m1 (f i)) - ⨆ i, m1 (g i)| ≤ c := by
  have key : ∀ f g : ι → ℝ, (∀ i, m1 (f i - g i) ≤ c) → (⨆ i, m1 (f i)) ≤ (⨆ i, m1 (g i)) + c :=
    fun f g h => ciSup_le fun i => by
      have h1 := m1_add (f i - g i) (g i)
      rw [sub_add_cancel] at h1
      linarith [le_ciSup (bdd_m1 g) i, h i]
  have h1 := key f g h
  have h2 := key g f fun i => by rw [← m1_neg, neg_sub]; exact h i
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A countable dense family of times. -/
def dt : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

theorem denseRange_dt : DenseRange dt := TopologicalSpace.denseRange_denseSeq _

/-- The truncated uniform distance on `[0,S]`. -/
def dS (S : ℝ≥0) (x x' : ℝ≥0 → ℝ) : ℝ := ⨆ n, m1 (x (min (dt n) S) - x' (min (dt n) S))

/-- The truncated size of `h x` on `[0,T]`. -/
def oA (T : ℝ≥0) (h : ℝ) (x : ℝ≥0 → ℝ) : ℝ := ⨆ n, m1 (h * x (min (dt n) T))

/-- The truncated oscillation on `[0,T]` over times at most `h` apart. -/
def oB (T h : ℝ≥0) (x : ℝ≥0 → ℝ) : ℝ :=
  ⨆ p : ℕ × ℕ, m1 (x (min (dt p.1) T + min (dt p.2) h) - x (min (dt p.1) T))

variable {S T h : ℝ≥0} {x x' : ℝ≥0 → ℝ}

theorem dS_nonneg : 0 ≤ dS S x x' := Real.iSup_nonneg fun _ => m1_nonneg _
theorem oA_nonneg {h : ℝ} : 0 ≤ oA T h x := Real.iSup_nonneg fun _ => m1_nonneg _
theorem oB_nonneg : 0 ≤ oB T h x := Real.iSup_nonneg fun _ => m1_nonneg _
theorem dS_le_one : dS S x x' ≤ 1 := ciSup_le fun _ => m1_le_one _
theorem oA_le_one {h : ℝ} : oA T h x ≤ 1 := ciSup_le fun _ => m1_le_one _
theorem oB_le_one : oB T h x ≤ 1 := ciSup_le fun _ => m1_le_one _

theorem dS_le {c : ℝ} (H : ∀ u ≤ S, m1 (x u - x' u) ≤ c) : dS S x x' ≤ c :=
  ciSup_le fun _ => H _ (min_le_right _ _)

theorem oA_le {h c : ℝ} (H : ∀ u ≤ T, m1 (h * x u) ≤ c) : oA T h x ≤ c :=
  ciSup_le fun _ => H _ (min_le_right _ _)

theorem oB_le {c : ℝ} (H : ∀ u ≤ T, ∀ s ≤ h, m1 (x (u + s) - x u) ≤ c) : oB T h x ≤ c :=
  ciSup_le fun _ => H _ (min_le_right _ _) _ (min_le_right _ _)

theorem le_dS (hx : Continuous x) (hx' : Continuous x') {u : ℝ≥0} (hu : u ≤ S) :
    m1 (x u - x' u) ≤ dS S x x' := by
  have hm : Continuous fun u : ℝ≥0 => min u S := continuous_id.min continuous_const
  have hc : IsClosed {u : ℝ≥0 | m1 (x (min u S) - x' (min u S)) ≤ dS S x x'} :=
    isClosed_le (continuous_m1.comp ((hx.comp hm).sub (hx'.comp hm))) continuous_const
  have := closure_minimal (s := range dt) (by
    rintro _ ⟨n, rfl⟩
    exact le_ciSup (bdd_m1 fun n => x (min (dt n) S) - x' (min (dt n) S)) n) hc (denseRange_dt u)
  simpa only [mem_ofPred_eq, min_eq_left hu] using this

theorem le_oA {h : ℝ} (hx : Continuous x) {u : ℝ≥0} (hu : u ≤ T) : m1 (h * x u) ≤ oA T h x := by
  have hm : Continuous fun u : ℝ≥0 => min u T := continuous_id.min continuous_const
  have hc : IsClosed {u : ℝ≥0 | m1 (h * x (min u T)) ≤ oA T h x} :=
    isClosed_le (continuous_m1.comp (continuous_const.mul (hx.comp hm))) continuous_const
  have := closure_minimal (s := range dt) (by
    rintro _ ⟨n, rfl⟩
    exact le_ciSup (bdd_m1 fun n => h * x (min (dt n) T)) n) hc (denseRange_dt u)
  simpa only [mem_ofPred_eq, min_eq_left hu] using this

theorem le_oB (hx : Continuous x) {u s : ℝ≥0} (hu : u ≤ T) (hs : s ≤ h) :
    m1 (x (u + s) - x u) ≤ oB T h x := by
  have hm : Continuous fun p : ℝ≥0 × ℝ≥0 => min p.1 T := continuous_fst.min continuous_const
  have hm' : Continuous fun p : ℝ≥0 × ℝ≥0 => min p.2 h := continuous_snd.min continuous_const
  have hc : IsClosed {p : ℝ≥0 × ℝ≥0 |
      m1 (x (min p.1 T + min p.2 h) - x (min p.1 T)) ≤ oB T h x} :=
    isClosed_le (continuous_m1.comp ((hx.comp (hm.add hm')).sub (hx.comp hm))) continuous_const
  have hd : DenseRange (Prod.map dt dt) := denseRange_dt.prodMap denseRange_dt
  have := closure_minimal (s := range (Prod.map dt dt)) (by
    rintro _ ⟨n, rfl⟩
    exact le_ciSup (bdd_m1 fun p : ℕ × ℕ =>
      x (min (dt p.1) T + min (dt p.2) h) - x (min (dt p.1) T)) n) hc (hd (u, s))
  simpa only [mem_ofPred_eq, min_eq_left hu, min_eq_left hs] using this

theorem oB_mono {h' : ℝ≥0} (hx : Continuous x) (hh : h ≤ h') : oB T h x ≤ oB T h' x :=
  oB_le fun _ hu _ hs => le_oB hx hu (hs.trans hh)

theorem oA_mono {h h' : ℝ} (hx : Continuous x) (hh : |h| ≤ |h'|) : oA T h x ≤ oA T h' x :=
  oA_le fun u hu => (m1_mono (by rw [abs_mul, abs_mul]; gcongr)).trans (le_oA hx hu)

theorem measurable_oA {h : ℝ} : Measurable (oA T h) :=
  Measurable.iSup fun n => continuous_m1.measurable.comp ((measurable_pi_apply _).const_mul _)

theorem measurable_oB : Measurable (oB T h) :=
  Measurable.iSup fun p => continuous_m1.measurable.comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

/-- Bounded measurable functionals that are Lipschitz for the truncated uniform distance. -/
structure LipF (F : (ℝ≥0 → ℝ) → ℝ) (S : ℝ≥0) (C L : ℝ) : Prop where
  meas : Measurable F
  bdd : ∀ x, |F x| ≤ C
  nn : 0 ≤ L
  lip : ∀ x x', Continuous x → Continuous x' → |F x - F x'| ≤ L * dS S x x'

theorem lipF_oA {h : ℝ} (hh : |h| ≤ 1) : LipF (oA T h) T 1 1 := by
  refine ⟨measurable_oA, fun x => abs_le.2 ⟨by linarith [oA_nonneg (T := T) (h := h) (x := x)],
    oA_le_one⟩, zero_le_one, fun x x' hx hx' => ?_⟩
  rw [one_mul]
  refine abs_ciSup_sub fun n => ?_
  rw [← mul_sub]
  refine (m1_mono ?_).trans (le_dS hx hx' (min_le_right (dt n) T))
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hh

theorem lipF_oB : LipF (oB T h) (T + h) 1 2 := by
  refine ⟨measurable_oB, fun x => abs_le.2 ⟨by linarith [oB_nonneg (T := T) (h := h) (x := x)],
    oB_le_one⟩, zero_le_two, fun x x' hx hx' => ?_⟩
  refine abs_ciSup_sub fun p => ?_
  set u := min (dt p.1) T
  set s := min (dt p.2) h
  have hu : u ≤ T := min_le_right _ _
  have hs : s ≤ h := min_le_right _ _
  have e : x (u + s) - x u - (x' (u + s) - x' u) = (x (u + s) - x' (u + s)) + -(x u - x' u) := by
    ring
  rw [e]
  refine (m1_add _ _).trans ?_
  rw [m1_neg, two_mul]
  exact add_le_add (le_dS hx hx' (add_le_add hu hs))
    (le_dS hx hx' (hu.trans (le_add_of_nonneg_right zero_le)))

theorem LipF.add {F G : (ℝ≥0 → ℝ) → ℝ} {S S' : ℝ≥0} {C L C' L' : ℝ} (hF : LipF F S C L)
    (hG : LipF G S' C' L') : LipF (fun x => F x + G x) (max S S') (C + C') (L + L') := by
  refine ⟨hF.meas.add hG.meas, fun x => (abs_add_le _ _).trans (add_le_add (hF.bdd x) (hG.bdd x)),
    add_nonneg hF.nn hG.nn, fun x x' hx hx' => ?_⟩
  have h1 : dS S x x' ≤ dS (max S S') x x' :=
    dS_le fun u hu => le_dS hx hx' (hu.trans (le_max_left _ _))
  have h2 : dS S' x x' ≤ dS (max S S') x x' :=
    dS_le fun u hu => le_dS hx hx' (hu.trans (le_max_right _ _))
  calc |F x + G x - (F x' + G x')| = |(F x - F x') + (G x - G x')| := by ring_nf
    _ ≤ |F x - F x'| + |G x - G x'| := abs_add_le _ _
    _ ≤ L * dS (max S S') x x' + L' * dS (max S S') x x' :=
        add_le_add ((hF.lip x x' hx hx').trans (mul_le_mul_of_nonneg_left h1 hF.nn))
          ((hG.lip x x' hx hx').trans (mul_le_mul_of_nonneg_left h2 hG.nn))
    _ = _ := by ring

/-! ### Small parameters -/

theorem exists_bound (hx : Continuous x) (T : ℝ≥0) : ∃ M, 0 < M ∧ ∀ u ≤ T, |x u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hx.continuousOn
  exact ⟨max M 1, lt_max_of_lt_right one_pos, fun u hu =>
    (hM u ⟨zero_le, hu⟩).trans (le_max_left _ _)⟩

theorem oA_tendsto (hx : Continuous x) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => oA T (h n) x) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hx T
  have h1 : Tendsto (fun n => |h n| * M) atTop (𝓝 0) := by
    simpa using hh.abs.mul_const M
  refine squeeze_zero (fun n => oA_nonneg) (fun n => oA_le fun u hu => ?_) h1
  refine (m1_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM u hu) (abs_nonneg _)

theorem oB_tendsto (hx : Continuous x) {h : ℕ → ℝ≥0} (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => oB T (h n) x) atTop (𝓝 0) := by
  have hu : UniformContinuousOn x (Icc 0 (T + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hx.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff_le.1 hu (ε / 2) (half_pos hε)
  have hev : ∀ᶠ n in atTop, h n ≤ min 1 δ.toNNReal :=
    hh.eventually (eventually_le_nhds (lt_min one_pos (Real.toNNReal_pos.2 hδ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg oB_nonneg]
  refine lt_of_le_of_lt (oB_le fun u hu s hs => ?_) (half_lt_self hε)
  have hs1 : s ≤ 1 := hs.trans ((hN n hn).trans (min_le_left _ _))
  have hs2 : (s : ℝ) ≤ δ := by
    have := NNReal.coe_le_coe.2 (hs.trans ((hN n hn).trans (min_le_right _ _)))
    rwa [Real.coe_toNNReal _ hδ.le] at this
  refine (m1_le_abs _).trans ?_
  have := H (u + s) ⟨zero_le, add_le_add hu hs1⟩ u ⟨zero_le, hu.trans (by simp)⟩ (by
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg s.coe_nonneg]
    exact hs2)
  rwa [Real.dist_eq] at this

/-! ### Restart and dilation -/

/-- Restarting a path at a small time changes it little (oscillation of the path itself). -/
theorem dS_restart (hx : Continuous x) (hx0 : x 0 = 0) {τ : ℝ≥0} (hτ : τ ≤ h) :
    dS S (fun s => x (τ + s) - x τ) x ≤ 2 * oB S h x := by
  refine dS_le fun u hu => ?_
  have e : x (τ + u) - x τ - x u = (x (u + τ) - x u) + -(x (0 + τ) - x 0) := by
    rw [zero_add, hx0, add_comm u τ]; ring
  rw [e]
  refine (m1_add _ _).trans ?_
  rw [m1_neg, two_mul]
  exact add_le_add (le_oB hx hu hτ) (le_oB hx zero_le hτ)

/-- Restarting a path at a small time changes it little (oscillation of the restarted path). -/
theorem dS_restart' (hx : Continuous x) (hx0 : x 0 = 0) {τ : ℝ≥0} (hτ : τ ≤ h) :
    dS S (fun s => x (τ + s) - x τ) x ≤ oB S h (fun s => x (τ + s) - x τ) + oA τ 1 x := by
  set z : ℝ≥0 → ℝ := fun s => x (τ + s) - x τ with hz
  have hzc : Continuous z := (hx.comp (continuous_const.add continuous_id)).sub continuous_const
  refine dS_le fun u hu => ?_
  rcases le_total u τ with hut | hut
  · have e : z u - x u = (z (0 + u) - z 0) + -(1 * x u) := by simp [hz]; ring
    rw [e]
    refine (m1_add _ _).trans ?_
    rw [m1_neg]
    exact add_le_add (le_oB hzc zero_le (hut.trans hτ)) (le_oA hx hut)
  · have e : z u - x u = (z ((u - τ) + τ) - z (u - τ)) + -(1 * x τ) := by
      have : τ + (u - τ) = u := add_tsub_cancel_of_le hut
      rw [tsub_add_cancel_of_le hut]
      simp only [hz, this]; ring
    rw [e]
    refine (m1_add _ _).trans ?_
    rw [m1_neg]
    exact add_le_add (le_oB hzc (tsub_le_self.trans hu) hτ) (le_oA hx le_rfl)

/-- Dilating a path by a factor near one changes it little. -/
theorem dS_dilate (hx' : Continuous x') {d : ℝ≥0} (hd : 0 < d) {ε : ℝ} (hε : |(d : ℝ) - 1| ≤ ε)
    (hε2 : ε ≤ 1 / 2) (h1 : 2 * ε ≤ h) (h2 : 3 * ε * S ≤ h)
    (hxx : ∀ u, x' (d ^ 2 * u) = d * x u) :
    dS S x x' ≤ oA (3 * S) h x' + oB (3 * S) h x' := by
  have hd0 : (0 : ℝ) < d := hd
  obtain ⟨hl, hr⟩ := abs_le.1 hε
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  refine dS_le fun u hu => ?_
  have hu' : (u : ℝ) ≤ S := hu
  have hS0 : (0 : ℝ) ≤ S := S.coe_nonneg
  have e : x u - x' u = ((d : ℝ)⁻¹ - 1) * x' (d ^ 2 * u) + (x' (d ^ 2 * u) - x' u) := by
    rw [hxx]; field_simp; ring
  have hdu : d ^ 2 * u ≤ 3 * S := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have : (d : ℝ) ^ 2 ≤ 3 := by nlinarith
    exact mul_le_mul this hu' u.coe_nonneg (by norm_num)
  rw [e]
  refine (m1_add _ _).trans (add_le_add ?_ ?_)
  · refine le_trans (m1_mono ?_) (le_oA hx' hdu)
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg h.coe_nonneg]
    have h3 : (d : ℝ)⁻¹ - 1 = -((d : ℝ) - 1) * (d : ℝ)⁻¹ := by field_simp; ring
    rw [h3, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hd0)]
    have h4 : (d : ℝ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hd0 two_pos]; linarith
    calc |(d : ℝ) - 1| * (d : ℝ)⁻¹ ≤ ε * 2 := mul_le_mul hε h4 (inv_nonneg.2 hd0.le) hε0
      _ ≤ h := by linarith
  · rcases le_total (d ^ 2 * u) u with hle | hle
    · have hs : u - d ^ 2 * u ≤ h := by
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hle]
        push_cast
        have : (1 : ℝ) - d ^ 2 ≤ 3 * ε := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this u.coe_nonneg,
          mul_le_mul_of_nonneg_left hu' (by linarith : 0 ≤ 3 * ε)]
      have := le_oB hx' hdu hs
      rw [add_tsub_cancel_of_le hle] at this
      rwa [← m1_neg, neg_sub]
    · have hs : d ^ 2 * u - u ≤ h := by
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hle]
        push_cast
        have : (d : ℝ) ^ 2 - 1 ≤ 3 * ε := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this u.coe_nonneg,
          mul_le_mul_of_nonneg_left hu' (by linarith : 0 ≤ 3 * ε)]
      have hu3 : u ≤ 3 * S := hle.trans hdu
      have := le_oB hx' hu3 hs
      rwa [add_tsub_cancel_of_le hle] at this

end IGBlueprint.Lib.N8_2Fin
