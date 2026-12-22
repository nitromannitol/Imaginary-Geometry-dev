import IGBlueprint.Lib.N7_4ShieldGeom
import IGBlueprint.Lib.N3_2Join
import IGBlueprint.Lib.N3_2Extract

/-!
# Node 7.4, Module 5b (board draft): Universal `IsBetween` region uniqueness, `betweenLaw`
# identification, and `AEMeasurable (p.redraw k)` for all one-wall and two-wall profiles

Proves strictly (standard axioms only):
1. **`isBetween_unique`**: For ANY curves `L R : Curve` with `L.start = pt 0`, `L.finish = pole`,
   and `Disjoint L.openTrace R.openTrace`:
   if `IsBetween L R U₀ f₀` and `IsBetween L R U' g`, then `U' = U₀`!
   (Proof via conformal Cayley-disk winding number of the Möbius ratio `(w - c₁)/(w - c₀)`
   between `c₀ = f₀(i) ∈ U₀` and `c₁ = g(i) ∈ U'`: disjointness yields `+2π = -2π`.)
2. **`betweenLaw_eq_inChart`**: immediate corollary via `ChartChoice.betweenLaw_eq` for any
   dilation-invariant law `μ` carried by `closure half` (e.g. `adjLaw k l r`).
3. **`betweenLaw_left_eq_inChart`**, **`betweenLaw_right_eq_inChart`**, and
   **`betweenLaw_composite_eq_inChart`**: explicit `inChart` formulas for all three cases of
   `Profile.redraw k (S_L, S_R)`.
4. **`aemeasurable_redraw_oneWall_left`**, **`aemeasurable_redraw_oneWall_right`**, and
   **`aemeasurable_redraw_twoWalls`**: proves `AEMeasurable (p.redraw k) ν` on safe shields
   using `N3_2.measurable_joinRight`, `N7_4.measurable_joinLeft`, and `N3_2.exists_reader`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### Nonzero complex derivative of a strip chart on `H` -/

theorem deriv_localCoord_ne_zero {f : SphereMap} {U : Region} {x y : Sph}
    (hU : pole ∉ U) (hf : StripChart f U x y) {z : ℂ} (hz : z ∈ H) :
    deriv (localCoord f) z ≠ 0 := by
  have hF := N17_2Chart.conformal hU hf
  have hFinv := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hF
  have hUopen : IsOpen {w : ℂ | pt w ∈ U} :=
    OnePoint.continuous_coe.isOpen_preimage U hf.1.1.1.2.1.1
  have hfd : DifferentiableAt ℂ (localCoord f) z :=
    (hF.1 z hz).differentiableAt (N1_1.isOpen_H.mem_nhds hz)
  have hgid : DifferentiableAt ℂ (Function.invFunOn (localCoord f) H) (localCoord f z) :=
    (hFinv.1 _ (hF.2.mapsTo hz)).differentiableAt (hUopen.mem_nhds (hF.2.mapsTo hz))
  have hev : (Function.invFunOn (localCoord f) H ∘ localCoord f) =ᶠ[𝓝 z] id := by
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw
    exact hF.2.2.1 (Function.invFunOn_mem ⟨w, hw, rfl⟩) hw (Function.invFunOn_eq ⟨w, hw, rfl⟩)
  have h1 : deriv (Function.invFunOn (localCoord f) H ∘ localCoord f) z = 1 := by
    rw [hev.deriv_eq, deriv_id]
  rw [deriv_comp z hgid hfd] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-! ### Continuous argument lifts and disk winding number -/

/-- A continuous argument lift of a nowhere-zero curve `γ` on `Icc a b`. -/
def IsArgLift (γ : ℝ → ℂ) (a b : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc a b) ∧
  ∀ t ∈ Icc a b, γ t = ((‖γ t‖ : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)

theorem isArgLift_diff_const {γ : ℝ → ℂ} {a b : ℝ} {θ₁ θ₂ : ℝ → ℝ}
    (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, γ t ≠ 0)
    (h₁ : IsArgLift γ a b θ₁) (h₂ : IsArgLift γ a b θ₂) :
    θ₁ b - θ₁ a = θ₂ b - θ₂ a := by
  set d : ℝ → ℝ := fun t => θ₁ t - θ₂ t
  have hdc : ContinuousOn d (Icc a b) := h₁.1.sub h₂.1
  have hd_mul : ∀ t ∈ Icc a b, ∃ n : ℤ, d t = (n : ℝ) * (2 * π) := by
    intro t ht
    have hnorm : ((‖γ t‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t ht))
    have heq : Complex.exp ((θ₁ t : ℂ) * Complex.I) = Complex.exp ((θ₂ t : ℂ) * Complex.I) :=
      mul_left_cancel₀ hnorm ((h₁.2 t ht).symm.trans (h₂.2 t ht))
    have hsub : Complex.exp (((d t : ℝ) : ℂ) * Complex.I) = 1 := by
      have h1 : ((d t : ℝ) : ℂ) * Complex.I = (θ₁ t : ℂ) * Complex.I - (θ₂ t : ℂ) * Complex.I := by
        simp [d]; ring
      rw [h1, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hsub
    refine ⟨n, ?_⟩
    have hn' : ((d t : ℝ) : ℂ) * Complex.I = ((n : ℝ) * (2 * π) : ℂ) * Complex.I := by
      simpa [mul_assoc] using hn
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hn'
  have hpi : 0 < π := Real.pi_pos
  have hgap : ∀ y ∈ d '' Icc a b, y = d a ∨ π ≤ |y - d a| := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨n₁, hn₁⟩ := hd_mul t ht
    obtain ⟨n₀, hn₀⟩ := hd_mul a (left_mem_Icc.2 hab)
    by_cases hn : n₁ = n₀
    · left; rw [hn₁, hn₀, hn]
    · right
      rw [hn₁, hn₀, ← sub_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * π)]
      have hge1 : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₀ : ℝ)| := by
        have : (1 : ℤ) ≤ |n₁ - n₀| := Int.one_le_abs (sub_ne_zero.2 hn)
        exact_mod_cast this
      nlinarith
  have hpre : IsPreconnected (d '' Icc a b) := isPreconnected_Icc.image d hdc
  have hsub : d '' Icc a b ⊆ {y : ℝ | |y - d a| < π / 2} := by
    refine hpre.subset_left_of_subset_union
      (u := {y : ℝ | |y - d a| < π / 2}) (v := {y : ℝ | π / 2 < |y - d a|})
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const)
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
      (disjoint_left.2 fun y hu hv => by simp only [mem_ofPred_eq] at hu hv; linarith) ?_ ?_
    · intro y hy
      rcases hgap y hy with rfl | hge
      · left; simp [hpi]
      · right; show π / 2 < |y - d a|; linarith
    · exact ⟨d a, ⟨a, left_mem_Icc.2 hab, rfl⟩, by simp [hpi]⟩
  have hdb : d b ∈ d '' Icc a b := ⟨b, right_mem_Icc.2 hab, rfl⟩
  rcases hgap (d b) hdb with heq | hge
  · dsimp only [d] at heq; linarith
  · exfalso; have hlt : |d b - d a| < π / 2 := hsub hdb; linarith

theorem re_pos_of_norm_sub_lt {z w : ℂ} (hw : w ≠ 0) (hlt : ‖z - w‖ < ‖w‖) :
    0 < (z / w).re := by
  have h1 : ‖z / w - 1‖ < 1 := by
    rw [show z / w - 1 = (z - w) / w by field_simp [hw], norm_div]
    exact (div_lt_one (norm_pos_iff.2 hw)).2 hlt
  have h2 := Complex.abs_re_le_norm (z / w - 1)
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith [(abs_lt.1 (lt_of_le_of_lt h2 h1)).1]

/-- Every continuous nowhere-zero curve `γ` on `Icc a b` (`a ≤ b`) admits a continuous argument lift. -/
theorem exists_arg_lift {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγc : ContinuousOn γ (Icc a b)) (hne : ∀ t ∈ Icc a b, γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsArgLift γ a b θ := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => Complex.arg (γ a), continuousOn_const, fun t ht => ?_⟩
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta]
    exact (Complex.norm_mul_exp_arg_mul_I (γ a)).symm
  · obtain ⟨t_min, ht_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (continuous_norm.comp_continuousOn hγc)
    set δ : ℝ := ‖γ t_min‖
    have hδ : 0 < δ := norm_pos_iff.2 (hne t_min ht_min)
    have hδ_le : ∀ t ∈ Icc a b, δ ≤ ‖γ t‖ := fun t ht => hmin ht
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hγc
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hη_dist⟩ := huc δ hδ
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / η)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos (sub_pos.2 hlt) hη) hN_gt
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hstep_lt : (b - a) / (N : ℝ) < η :=
      (div_lt_iff₀ hN_pos).2 (by have := (div_lt_iff₀ hη).1 hN_gt; linarith)
    let knot : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (N : ℝ))
    have hknot_mem : ∀ k ≤ N, knot k ∈ Icc a b := fun k hk => by
      have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hk
      constructor
      · dsimp only [knot]
        have : 0 ≤ (k : ℝ) * ((b - a) / (N : ℝ)) := by positivity
        linarith
      · dsimp only [knot]
        have : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk' (by positivity)
        rw [mul_div_cancel₀ _ hN_ne] at this; linarith
    have hind : ∀ k ≤ N, ∃ θ : ℝ → ℝ, IsArgLift γ a (knot k) θ := by
      intro k
      induction k with
      | zero =>
        intro _
        have hk0 : knot 0 = a := by simp [knot]
        rw [hk0]
        refine ⟨fun _ => Complex.arg (γ a), continuousOn_const, fun t ht => ?_⟩
        have hta : t = a := le_antisymm ht.2 ht.1
        rw [hta]; exact (Complex.norm_mul_exp_arg_mul_I (γ a)).symm
      | succ k ih =>
        intro hk1
        obtain ⟨θk, hθkc, hθk⟩ := ih (Nat.le_of_succ_le hk1)
        set t₀ := knot k
        set t₁ := knot (k + 1)
        have ht₀_mem : t₀ ∈ Icc a b := hknot_mem k (Nat.le_of_succ_le hk1)
        have ht₁_mem : t₁ ∈ Icc a b := hknot_mem (k + 1) hk1
        have ht₀_le : t₀ ≤ t₁ := by
          dsimp only [t₀, t₁, knot]
          have hstep0 : 0 ≤ (b - a) / (N : ℝ) := by positivity
          push_cast; linarith
        have hsub0 : Icc a t₀ ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.trans ht₀_mem.2⟩
        have hsub1 : Icc t₀ t₁ ⊆ Icc a b := fun t ht => ⟨ht₀_mem.1.trans ht.1, ht.2.trans ht₁_mem.2⟩
        have hslit : ∀ t ∈ Icc t₀ t₁, γ t / γ t₀ ∈ Complex.slitPlane := fun t ht => by
          have hdist : dist t t₀ < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
            have hd : t₁ - t₀ = (b - a) / (N : ℝ) := by dsimp only [t₀, t₁, knot]; push_cast; ring
            linarith [ht.2]
          have hnd : ‖γ t - γ t₀‖ < ‖γ t₀‖ :=
            lt_of_lt_of_le (by simpa [dist_eq_norm] using hη_dist t (hsub1 ht) t₀ ht₀_mem hdist)
              (hδ_le t₀ ht₀_mem)
          exact Complex.mem_slitPlane_iff.2 (Or.inl (re_pos_of_norm_sub_lt (hne t₀ ht₀_mem) hnd))
        let θ : ℝ → ℝ := fun t => if t ≤ t₀ then θk t else θk t₀ + Complex.arg (γ t / γ t₀)
        have hθ_left : EqOn θ θk (Icc a t₀) := fun t ht => if_pos ht.2
        have hθ_right : EqOn θ (fun t => θk t₀ + Complex.arg (γ t / γ t₀)) (Icc t₀ t₁) := fun t ht => by
          rcases ht.1.eq_or_lt with rfl | hgt
          · simp [θ, div_self (hne t₀ ht₀_mem)]
          · exact if_neg (not_le.2 hgt)
        have hcont_left : ContinuousOn θ (Icc a t₀) := hθkc.congr hθ_left
        have hcont_right : ContinuousOn θ (Icc t₀ t₁) := by
          refine ContinuousOn.congr ?_ hθ_right
          refine continuousOn_const.add fun t ht => ?_
          have hq : ContinuousWithinAt (fun u => γ u / γ t₀) (Icc t₀ t₁) t :=
            (hγc.mono hsub1 t ht).div_const (γ t₀)
          exact (Complex.continuousAt_arg (hslit t ht)).tendsto.comp hq
        have hcont : ContinuousOn θ (Icc a t₁) := by
          intro t ht
          rcases lt_trichotomy t t₀ with hlt' | rfl | hgt'
          · exact ((hcont_left t ⟨ht.1, hlt'.le⟩).mono (by
              intro u hu; exact ⟨hu.1.1, le_of_lt hu.2⟩)).mono_of_mem_nhdsWithin
              (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt')))
          · have hunion : Icc a t₁ = Icc a t₀ ∪ Icc t₀ t₁ := (Icc_union_Icc_eq_Icc ht₀_mem.1 ht₀_le).symm
            rw [ContinuousWithinAt, hunion, nhdsWithin_union, tendsto_sup]
            exact ⟨hcont_left t₀ ⟨ht₀_mem.1, le_rfl⟩, hcont_right t₀ ⟨le_rfl, ht₀_le⟩⟩
          · exact ((hcont_right t ⟨hgt'.le, ht.2⟩).mono (by
              intro u hu; exact ⟨le_of_lt hu.2, hu.1.2⟩)).mono_of_mem_nhdsWithin
              (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt')))
        refine ⟨θ, hcont, fun t ht => ?_⟩
        by_cases hle : t ≤ t₀
        · rw [hθ_left ⟨ht.1, hle⟩]; exact hθk t ⟨ht.1, hle⟩
        · have ht1 : t ∈ Icc t₀ t₁ := ⟨le_of_not_ge hle, ht.2⟩
          rw [hθ_right ht1]
          have h0 := hθk t₀ ⟨ht₀_mem.1, le_rfl⟩
          have hq := Complex.norm_mul_exp_arg_mul_I (γ t / γ t₀)
          have hmul : γ t = γ t₀ * (γ t / γ t₀) := (mul_div_cancel₀ (γ t) (hne t₀ ht₀_mem)).symm
          calc γ t = γ t₀ * (γ t / γ t₀) := hmul
            _ = (((‖γ t₀‖ : ℝ) : ℂ) * Complex.exp ((θk t₀ : ℂ) * Complex.I)) *
                  (((‖γ t / γ t₀‖ : ℝ) : ℂ) * Complex.exp (((γ t / γ t₀).arg : ℂ) * Complex.I)) :=
                congrArg₂ (· * ·) h0 hq.symm
            _ = ((‖γ t₀‖ * ‖γ t / γ t₀‖ : ℝ) : ℂ) *
                  Complex.exp (((θk t₀ + (γ t / γ t₀).arg : ℝ) : ℂ) * Complex.I) := by
                rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
            _ = ((‖γ t‖ : ℝ) : ℂ) *
                  Complex.exp (((θk t₀ + (γ t / γ t₀).arg : ℝ) : ℂ) * Complex.I) := by
                rw [← norm_mul, ← hmul]
    obtain ⟨θ, hθ⟩ := hind N le_rfl
    have hknotN : knot N = b := by
      dsimp only [knot]; rw [mul_div_cancel₀ _ hN_ne]; ring
    exact ⟨θ, hknotN ▸ hθ⟩

/-- A continuous nowhere-zero map on the closed unit disk has net argument change `0` around `S¹`. -/
theorem disk_arg_change_zero {v : ℂ → ℂ}
    (hvc : ContinuousOn v (Metric.closedBall (0 : ℂ) 1))
    (hvne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, v w ≠ 0)
    {θ : ℝ → ℝ} (hθ : IsArgLift (fun α => v (Complex.exp ((α : ℂ) * Complex.I))) 0 (2 * π) θ) :
    θ (2 * π) - θ 0 = 0 := by
  have hpi : 0 < 2 * π := by positivity
  let loop : ℝ → ℝ → ℂ := fun r α => v ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α : ℝ,
      (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := fun r hr α => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hloop_c : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (loop r) (Icc 0 (2 * π)) := fun r hr =>
    hvc.comp (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn (fun α _ => hmem r hr α)
  have hloop_ne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc 0 (2 * π), loop r α ≠ 0 :=
    fun r hr α _ => hvne _ (hmem r hr α)
  -- Define `W r := θ_r (2π) - θ_r 0` for any lift `θ_r` of `loop r`.
  let liftOf : ∀ r ∈ Icc (0 : ℝ) 1, ℝ → ℝ := fun r hr =>
    (exists_arg_lift hpi.le (hloop_c r hr) (hloop_ne r hr)).choose
  have hliftOf : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), IsArgLift (loop r) 0 (2 * π) (liftOf r hr) :=
    fun r hr => (exists_arg_lift hpi.le (hloop_c r hr) (hloop_ne r hr)).choose_spec
  let W : ℝ → ℝ := fun r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then liftOf r hr (2 * π) - liftOf r hr 0 else 0
  -- `v` has a positive lower bound and is uniformly continuous on the compact closed unit disk
  obtain ⟨w_min, hw_min, hmin⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (continuous_norm.comp_continuousOn hvc)
  set δ : ℝ := ‖v w_min‖
  have hδ : 0 < δ := norm_pos_iff.2 (hvne w_min hw_min)
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hvc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_dist⟩ := huc δ hδ
  -- `W` is locally constant on `Icc 0 1`
  have hloc : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, |r' - r| < η → W r' = W r := by
    intro r hr r' hr' hrr'
    have hq_slit : ∀ α ∈ Icc 0 (2 * π), loop r' α / loop r α ∈ Complex.slitPlane := fun α _ => by
      have hd : dist ((r' : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
          ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) < η := by
        rw [dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrr'
      have hnd : ‖loop r' α - loop r α‖ < ‖loop r α‖ := by
        have hstep := hη_dist ((r' : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) (hmem r' hr' α)
          ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) (hmem r hr α) hd
        rw [dist_eq_norm] at hstep
        exact lt_of_lt_of_le hstep (hmin (hmem r hr α))
      exact Complex.mem_slitPlane_iff.2 (Or.inl (re_pos_of_norm_sub_lt (hvne _ (hmem r hr α)) hnd))
    let ψ : ℝ → ℝ := fun α => liftOf r hr α + Complex.arg (loop r' α / loop r α)
    have hψ : IsArgLift (loop r') 0 (2 * π) ψ := by
      refine ⟨(hliftOf r hr).1.add fun α hα =>
        (Complex.continuousAt_arg (hq_slit α hα)).tendsto.comp
          ((hloop_c r' hr' α hα).div (hloop_c r hr α hα) (hloop_ne r hr α hα)),
        fun α hα => ?_⟩
      have h0 := (hliftOf r hr).2 α hα
      have hq := Complex.norm_mul_exp_arg_mul_I (loop r' α / loop r α)
      have hmul : loop r' α = loop r α * (loop r' α / loop r α) :=
        (mul_div_cancel₀ _ (hloop_ne r hr α hα)).symm
      calc loop r' α = loop r α * (loop r' α / loop r α) := hmul
        _ = (((‖loop r α‖ : ℝ) : ℂ) * Complex.exp ((liftOf r hr α : ℂ) * Complex.I)) *
              (((‖loop r' α / loop r α‖ : ℝ) : ℂ) * Complex.exp (((loop r' α / loop r α).arg : ℂ) * Complex.I)) :=
            congrArg₂ (· * ·) h0 hq.symm
        _ = ((‖loop r α‖ * ‖loop r' α / loop r α‖ : ℝ) : ℂ) *
              Complex.exp (((ψ α : ℝ) : ℂ) * Complex.I) := by
            dsimp only [ψ]
            rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
        _ = ((‖loop r' α‖ : ℝ) : ℂ) * Complex.exp (((ψ α : ℝ) : ℂ) * Complex.I) := by
            rw [← norm_mul, ← hmul]
    have heq := isArgLift_diff_const hpi.le (hloop_ne r' hr') (hliftOf r' hr') hψ
    have h2pi_exp : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
      simp [Complex.exp_two_pi_mul_I]
    have hper : loop r' (2 * π) / loop r (2 * π) = loop r' 0 / loop r 0 := by
      simp only [loop, h2pi_exp]
    dsimp only [W]
    rw [dif_pos hr', dif_pos hr, heq]
    dsimp only [ψ]
    rw [hper]; ring
  -- `W 1 = W 0` by stepping along `k / M` with `1 / M < η`
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / η)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (one_div_pos.2 hη) hM_gt
  have hstep : 1 / (M : ℝ) < η := (div_lt_iff₀ hM_pos).2 (by
    have := (div_lt_iff₀ hη).1 hM_gt; linarith)
  have hW_step : ∀ k ≤ M, W ((k : ℝ) / (M : ℝ)) = W 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hk : k ≤ M := Nat.le_of_succ_le hk1
      have hm1 : ((k : ℝ) / (M : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).2 (Nat.cast_le.2 hk)⟩
      have hm2 : (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).2 (Nat.cast_le.2 hk1)⟩
      have hd : |((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)| < η := by
        have hsub : ((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          push_cast; field_simp [hM_pos.ne']; ring
        rw [hsub, abs_of_pos (one_div_pos.2 hM_pos)]
        exact hstep
      rw [hloc _ hm1 _ hm2 hd, ih hk]
  have hW10 : W 1 = W 0 := by
    have := hW_step M le_rfl
    rwa [div_self hM_pos.ne'] at this
  -- Compute `W 0 = 0` using the constant lift `fun _ => Complex.arg (v 0)`
  have hW0 : W 0 = 0 := by
    have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hconst : IsArgLift (loop 0) 0 (2 * π) (fun _ => Complex.arg (v 0)) := by
      refine ⟨continuousOn_const, fun α _ => ?_⟩
      simp only [loop, Complex.ofReal_zero, zero_mul]
      exact (Complex.norm_mul_exp_arg_mul_I (v 0)).symm
    have hdiff := isArgLift_diff_const hpi.le (hloop_ne 0 h0m) (hliftOf 0 h0m) hconst
    simp only [sub_self] at hdiff
    dsimp only [W]
    rw [dif_pos h0m, hdiff]
  -- Compare `θ` with `liftOf 1`
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hθ1 : IsArgLift (loop 1) 0 (2 * π) θ := by
    refine ⟨hθ.1, fun α hα => ?_⟩
    simpa [loop] using hθ.2 α hα
  have hdiff1 := isArgLift_diff_const hpi.le (hloop_ne 1 h1m) hθ1 (hliftOf 1 h1m)
  rw [hdiff1]
  have hW1_eq : W 1 = liftOf 1 h1m (2 * π) - liftOf 1 h1m 0 := dif_pos h1m
  rw [← hW1_eq, hW10, hW0]

/-! ### Cayley transform from the closed unit disk to `closure half` -/

/-- Complex Cayley map `w ↦ i (1 + w) / (1 - w)` sending `𝔻` to `H`, `0 ↦ i`, `-1 ↦ 0`, `1 ↦ ∞`. -/
def cayleyℂ (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- Sphere-valued Cayley map on `Metric.closedBall (0 : ℂ) 1`. -/
def cayley (w : ℂ) : Sph := if w = 1 then pole else pt (cayleyℂ w)

theorem cayleyℂ_zero : cayleyℂ 0 = Complex.I := by simp [cayleyℂ]

theorem cayleyℂ_neg_one : cayleyℂ (-1) = 0 := by simp [cayleyℂ]

theorem hasDerivAt_cayleyℂ_zero : HasDerivAt cayleyℂ (2 * Complex.I) 0 := by
  refine hasDerivAt_iff_tendsto_slope.2 ?_
  have hcont : Tendsto (fun w : ℂ => 2 * Complex.I / (1 - w)) (𝓝[≠] 0) (𝓝 (2 * Complex.I / (1 - 0))) :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [sub_zero, div_one] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (zero_ne_one' ℂ))] with w hw0 hw1
  have hne0 : w ≠ 0 := hw0
  have hne1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 hw1.symm
  rw [slope_def_field, cayleyℂ_zero, sub_zero]
  unfold cayleyℂ
  field_simp [hne0, hne1]; ring

theorem cayleyℂ_im {w : ℂ} (hw : w ≠ 1) :
    (cayleyℂ w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  unfold cayleyℂ
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hnum : (Complex.I * (1 + w) * starRingEnd ℂ (1 - w)).im = 1 - Complex.normSq w := by
    simp [Complex.normSq_apply]; ring
  rw [hnum, div_eq_mul_inv]

theorem cayley_mapsTo_half {w : ℂ} (hw : ‖w‖ < 1) : cayley w ∈ half := by
  have hne : w ≠ 1 := fun h => by rw [h, norm_one] at hw; exact lt_irrefl 1 hw
  rw [cayley, if_neg hne, N17_2Chart.mem_half, cayleyℂ_im hne]
  have hns_lt : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  exact div_pos (by linarith) (Complex.normSq_pos.2 (sub_ne_zero.2 hne.symm))

theorem cayley_mapsTo_closure {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    cayley w ∈ closure half := by
  by_cases h1 : w = 1
  · rw [cayley, if_pos h1]; exact N17_2Chart.pole_mem
  · rw [Metric.mem_closedBall, dist_zero_right] at hw
    rcases hw.lt_or_eq with hlt | heq
    · exact subset_closure (cayley_mapsTo_half hlt)
    · rw [cayley, if_neg h1]
      have him : (cayleyℂ w).im = 0 := by
        rw [cayleyℂ_im h1, Complex.normSq_eq_norm_sq, heq, one_pow, sub_self, zero_div]
      have hreal : cayleyℂ w = ((cayleyℂ w).re : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [hreal]
      exact N9_8.realPt_mem_closure_half _

theorem continuousOn_cayley : ContinuousOn cayley (Metric.closedBall (0 : ℂ) 1) := by
  intro w _
  by_cases h1 : w = 1
  · subst h1
    rw [ContinuousWithinAt, cayley, if_pos rfl]
    have hinf : Tendsto cayleyℂ (𝓝[≠] (1 : ℂ)) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have hnum : Tendsto (fun z : ℂ => ‖Complex.I * (1 + z)‖) (𝓝[≠] (1 : ℂ)) (𝓝 2) := by
        have h : ContinuousAt (fun z : ℂ => ‖Complex.I * (1 + z)‖) 1 := by fun_prop
        have hval : ‖Complex.I * (1 + (1 : ℂ))‖ = 2 := by
          rw [norm_mul, Complex.norm_I, one_mul, show (1 : ℂ) + 1 = (2 : ℝ) by norm_num,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pos]
        rw [← hval]
        exact h.tendsto.mono_left nhdsWithin_le_nhds
      have hden : Tendsto (fun z : ℂ => ‖(1 : ℂ) - z‖) (𝓝[≠] (1 : ℂ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : ContinuousAt (fun z : ℂ => ‖(1 : ℂ) - z‖) 1 := by fun_prop
          simpa using h.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
      have hinv := tendsto_inv_nhdsGT_zero.comp hden
      refine (hnum.pos_mul_atTop two_pos hinv).congr fun z => ?_
      simp [cayleyℂ, norm_div, div_eq_mul_inv]
    have hpt := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at hpt
    have h2 : Tendsto cayley (𝓝[≠] (1 : ℂ)) (𝓝 pole) := by
      refine (hpt.comp hinf).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      change pt (cayleyℂ z) = if z = 1 then pole else pt (cayleyℂ z)
      rw [if_neg (show z ≠ 1 from hz)]
    have hle : 𝓝[Metric.closedBall (0 : ℂ) 1] (1 : ℂ) ≤ 𝓝[≠] 1 ⊔ pure 1 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union]
      exact nhdsWithin_mono _ fun z _ => by by_cases hz : z = 1 <;> [exact Or.inr hz; exact Or.inl hz]
    refine (tendsto_sup.2 ⟨h2, ?_⟩).mono_left hle
    rw [tendsto_pure_left]
    intro V hV
    simpa [cayley] using mem_of_mem_nhds hV
  · have hev : cayley =ᶠ[𝓝 w] fun z => pt (cayleyℂ z) := by
      filter_upwards [isOpen_ne.mem_nhds h1] with z hz
      simp [cayley, if_neg hz]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    exact ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt).div
      (continuous_const.sub continuous_id).continuousAt (sub_ne_zero.2 (Ne.symm h1))

theorem cayley_exp_eq {α : ℝ} (h0 : 0 < α) (h2pi : α < 2 * π) :
    cayley (Complex.exp ((α : ℂ) * Complex.I)) = realPt (-(Real.cos (α / 2) / Real.sin (α / 2))) := by
  have hsin : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hne : Complex.exp ((α : ℂ) * Complex.I) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have hre : α = (n : ℝ) * (2 * π) := by
      have : ((α : ℝ) : ℂ) * Complex.I = ((n : ℝ) * (2 * π) : ℂ) * Complex.I := by
        simpa [mul_assoc] using hn
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this
    have h0n : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have h1n : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h0z : (0 : ℤ) < n := by exact_mod_cast h0n
    have h1z : n < (1 : ℤ) := by exact_mod_cast h1n
    omega
  rw [cayley, if_neg hne]
  congr 1
  unfold cayleyℂ
  have hsplit : Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hneg : Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  set E := Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I)
  set Em := Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I))
  have hEne : E ≠ 0 := Complex.exp_ne_zero _
  have h1p : 1 + Complex.exp ((α : ℂ) * Complex.I) = (Em + E) * E := by
    rw [hsplit, add_mul, hneg]
  have h1m : 1 - Complex.exp ((α : ℂ) * Complex.I) = (Em - E) * E := by
    rw [hsplit, sub_mul, hneg]
  have hsum : Em + E = 2 * (Real.cos (α / 2) : ℂ) := by
    dsimp only [Em, E]
    rw [show -(((α / 2 : ℝ) : ℂ) * Complex.I) = ((-(α / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hdiff : Em - E = -2 * Complex.I * (Real.sin (α / 2) : ℂ) := by
    dsimp only [Em, E]
    rw [show -(((α / 2 : ℝ) : ℂ) * Complex.I) = ((-(α / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1p, h1m, hsum, hdiff]
  have hsinC : (Real.sin (α / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  field_simp [hEne, hsinC, Complex.I_ne_zero]

theorem cayley_exp_injOn : InjOn (fun α : ℝ => cayley (Complex.exp ((α : ℂ) * Complex.I))) (Ioo 0 (2 * π)) := by
  intro a ha b hb hab
  dsimp only at hab
  rw [cayley_exp_eq ha.1 ha.2, cayley_exp_eq hb.1 hb.2] at hab
  have hcot := N4_5D.realPt_inj hab
  have hcot' : Real.cos (a / 2) / Real.sin (a / 2) = Real.cos (b / 2) / Real.sin (b / 2) := by linarith
  have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [ha.2])
  have hsb : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2])
  have hsub : Real.sin (b / 2 - a / 2) = 0 := by
    rw [Real.sin_sub]
    have := (div_eq_div_iff hsa.ne' hsb.ne').1 hcot'
    linarith
  have hbd1 : -(π : ℝ) < b / 2 - a / 2 := by linarith [ha.2, hb.1]
  have hbd2 : b / 2 - a / 2 < π := by linarith [ha.1, hb.2]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) hbd2).ne' hsub
  · have : 0 < Real.sin (a / 2 - b / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show a / 2 - b / 2 = -(b / 2 - a / 2) by ring, Real.sin_neg, hsub, neg_zero] at this
    exact lt_irrefl 0 this

theorem cayley_exp_image_left :
    (fun α : ℝ => cayley (Complex.exp ((α : ℂ) * Complex.I))) '' Ioo 0 π = Side.left.physicalRay := by
  ext z; constructor
  · rintro ⟨α, hα, rfl⟩
    dsimp only
    rw [cayley_exp_eq hα.1 (by linarith [hα.2, Real.pi_pos])]
    refine ⟨-(Real.cos (α / 2) / Real.sin (α / 2)), ?_, rfl⟩
    show 0 < -1 * -(Real.cos (α / 2) / Real.sin (α / 2))
    have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
    have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    have := div_pos hc hs; linarith
  · rintro ⟨x, hx, rfl⟩
    have hxneg : x < 0 := by
      have : 0 < -1 * x := hx; linarith
    set β : ℝ := Real.arctan (-1 / x)
    have hβ_pos : 0 < β := Real.arctan_pos.2 (div_pos_of_neg_of_neg (by norm_num) hxneg)
    have hβ_lt : β < π / 2 := Real.arctan_lt_pi_div_two _
    refine ⟨2 * β, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only
    rw [cayley_exp_eq (by linarith) (by linarith), show 2 * β / 2 = β by ring]
    congr 1
    have htan : Real.tan β = -1 / x := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos] at htan
    have hsin : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)).ne'
    have hcos : Real.cos β ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt⟩).ne'
    field_simp [hsin, hcos, hxneg.ne] at htan ⊢
    linarith

theorem cayley_exp_image_right :
    (fun α : ℝ => cayley (Complex.exp ((α : ℂ) * Complex.I))) '' Ioo π (2 * π) = Side.right.physicalRay := by
  ext z; constructor
  · rintro ⟨α, hα, rfl⟩
    dsimp only
    rw [cayley_exp_eq (by linarith [hα.1, Real.pi_pos]) hα.2]
    refine ⟨-(Real.cos (α / 2) / Real.sin (α / 2)), ?_, rfl⟩
    show 0 < 1 * -(Real.cos (α / 2) / Real.sin (α / 2))
    have hc : Real.cos (α / 2) < 0 := by
      have h1 : Real.cos (α / 2) = -Real.cos (π - α / 2) := by rw [Real.cos_pi_sub]; ring
      rw [h1]
      have : 0 < Real.cos (π - α / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.2, Real.pi_pos], by linarith [hα.1, Real.pi_pos]⟩
      linarith
    have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2])
    have : Real.cos (α / 2) / Real.sin (α / 2) < 0 := div_neg_of_neg_of_pos hc hs
    linarith
  · rintro ⟨x, hx, rfl⟩
    have hxpos : 0 < x := by
      have : 0 < 1 * x := hx; linarith
    set β : ℝ := Real.arctan (1 / x)
    have hβ_pos : 0 < β := Real.arctan_pos.2 (div_pos one_pos hxpos)
    have hβ_lt : β < π / 2 := Real.arctan_lt_pi_div_two _
    refine ⟨2 * (π - β), ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only
    rw [cayley_exp_eq (by linarith) (by linarith), show 2 * (π - β) / 2 = π - β by ring,
      Real.cos_pi_sub, Real.sin_pi_sub]
    congr 1
    have htan : Real.tan β = 1 / x := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos] at htan
    have hsin : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)).ne'
    have hcos : Real.cos β ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt⟩).ne'
    field_simp [hsin, hcos, hxpos.ne'] at htan ⊢
    linarith

/-! ### Universal uniqueness of the `IsBetween` region -/

theorem trace_eq_ends_union_openTrace (c : Curve) :
    c.trace = {c.start, c.finish} ∪ c.openTrace := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact Or.inl (Or.inl rfl)
    · rcases ht.2.eq_or_lt with rfl | ht1
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · rintro ((rfl | rfl) | ⟨t, ht, rfl⟩)
    · exact ⟨0, unitInterval.zero_mem, rfl⟩
    · exact ⟨1, unitInterval.one_mem, rfl⟩
    · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩

theorem frontier_isBetween_subset {L R : Curve} {U : Region} {f : SphereMap}
    (hf : IsBetween L R U f) : frontier U ⊆ L.trace ∪ R.trace := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := N17_2Far.frontier_subset_image hf.1 hq
  rcases N17_2Far.frontier_half_cases hr with rfl | ⟨t, rfl⟩
  · left; rw [hf.1.1.2.2]; exact ⟨1, unitInterval.one_mem, rfl⟩
  · by_cases ht0 : t = 0
    · subst ht0; left; rw [Complex.ofReal_zero, hf.1.1.2.1]; exact ⟨0, unitInterval.zero_mem, rfl⟩
    · rcases N4_5H.ray_cases .left ht0 with ht | ht
      · left
        have hmem : f (realPt t) ∈ L.openTrace := by rw [← hf.2.2.2.1]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        rw [trace_eq_ends_union_openTrace]; exact Or.inr hmem
      · right
        have hmem : f (realPt t) ∈ R.openTrace := by rw [← hf.2.2.2.2]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        rw [trace_eq_ends_union_openTrace]; exact Or.inr hmem

theorem disjoint_isBetween_traces {L R : Curve} {U : Region} {f : SphereMap}
    (hf : IsBetween L R U f) : Disjoint U (L.trace ∪ R.trace) := by
  refine disjoint_left.2 fun u hu htr => ?_
  rw [← hf.1.1.1.1.2.2.1.image_eq] at hu
  obtain ⟨p, hp, rfl⟩ := hu
  have hnot_half : ∀ q ∈ closure half, q ∉ half → f p ≠ f q := fun q hq hnh he =>
    hnh (hf.1.2 (subset_closure hp) hq he ▸ hp)
  have hp0 : f p ≠ L.start := hf.1.1.2.1 ▸ hnot_half (pt 0) N6_6.pt_zero_mem_closure_half
    (by intro h; have := N17_2Chart.mem_half.1 h; simp at this)
  have hp1 : f p ≠ L.finish := hf.1.1.2.2 ▸ hnot_half pole N17_2Chart.pole_mem
    N17_2Comp.pole_not_mem_half
  have hnot_ray : ∀ s : Side, f p ∉ bank f s := by
    rintro s ⟨_, ⟨t, _, rfl⟩, he⟩
    exact hnot_half (realPt t) (N9_8.realPt_mem_closure_half t)
      (by intro h; have := N17_2Chart.mem_half.1 h; simp at this) he.symm
  rw [trace_eq_ends_union_openTrace L, trace_eq_ends_union_openTrace R, hf.2.1, hf.2.2.1] at htr
  rcases htr with ((h | h) | h) | ((h | h) | h)
  · exact hp0 h
  · exact hp1 h
  · exact hnot_ray .left (hf.2.2.2.1.symm ▸ h)
  · exact hp0 h
  · exact hp1 h
  · exact hnot_ray .right (hf.2.2.2.2.symm ▸ h)

/-- **Universal uniqueness of the `IsBetween` region.**
For any two curves `L, R` running from `pt 0` to `pole` with disjoint open traces, there is at most
one open region `U` admitting a strip chart `f` with `IsBetween L R U f`. -/
theorem isBetween_unique {L R : Curve} (hL0 : L.start = pt 0) (hL1 : L.finish = pole)
    {U₀ U' : Region} {f₀ g : SphereMap}
    (hf₀ : IsBetween L R U₀ f₀) (hg : IsBetween L R U' g) : U' = U₀ := by
  by_cases hne : (U₀ ∩ U').Nonempty
  · have hsub1 : U₀ ⊆ U' := N14_1.subset_of_frontier hf₀.1.1.1.1.2.1.2.isPreconnected
      hg.1.1.1.1.2.1.1 (fun x hx hfr =>
        disjoint_left.1 (disjoint_isBetween_traces hf₀) hx (frontier_isBetween_subset hg hfr)) hne
    have hsub2 : U' ⊆ U₀ := N14_1.subset_of_frontier hg.1.1.1.1.2.1.2.isPreconnected
      hf₀.1.1.1.1.2.1.1 (fun x hx hfr =>
        disjoint_left.1 (disjoint_isBetween_traces hg) hx (frontier_isBetween_subset hf₀ hfr))
      (inter_comm U₀ U' ▸ hne)
    exact Subset.antisymm hsub2 hsub1
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint U₀ U' := Set.disjoint_iff_inter_eq_empty.2 hne
    have hpole₀ : pole ∉ U₀ := ChartChoice.pole_not_mem (hL1 ▸ hf₀.1)
    have hpole' : pole ∉ U' := ChartChoice.pole_not_mem (hL1 ▸ hg.1)
    have hI_half : pt Complex.I ∈ half := N17_2Chart.mem_half.2 (by simp)
    have hI_H : Complex.I ∈ H := by show 0 < Complex.I.im; simp
    set c₀ : ℂ := localCoord f₀ Complex.I
    set c₁ : ℂ := localCoord g Complex.I
    have hf₀I : f₀ (pt Complex.I) = pt c₀ := N17_2Chart.chart_pt hpole₀ hf₀.1 (by simp)
    have hgI : g (pt Complex.I) = pt c₁ := N17_2Chart.chart_pt hpole' hg.1 (by simp)
    have hc₀U₀ : pt c₀ ∈ U₀ := hf₀I ▸ hf₀.1.1.1.1.2.2.1.mapsTo hI_half
    have hc₁U' : pt c₁ ∈ U' := hgI ▸ hg.1.1.1.1.2.2.1.mapsTo hI_half
    have hc₀_ne_c₁ : c₀ ≠ c₁ := fun h =>
      disjoint_left.1 hdisj hc₀U₀ (h ▸ hc₁U')
    have hc₀_not_cl' : pt c₀ ∉ closure U' :=
      fun h => disjoint_left.1 (hdisj.closure_right hf₀.1.1.1.1.2.1.1) hc₀U₀ h
    have hc₁_not_cl₀ : pt c₁ ∉ closure U₀ :=
      fun h => disjoint_left.1 (hdisj.symm.closure_right hg.1.1.1.1.2.1.1) hc₁U' h
    -- Möbius ratio `T(w) = (w - c₁) / (w - c₀)`, with `T(pole) = 1`
    let T : Sph → ℂ := fun p => match p with
      | none => 1
      | some z => (z - c₁) / (z - c₀)
    have hT_cont : ∀ p : Sph, p ≠ pt c₀ → ContinuousAt T p := by
      intro p hp
      induction p using OnePoint.rec with
      | infty =>
        rw [ContinuousAt]
        have h1 : Tendsto (fun z : ℂ => (z - c₁) / (z - c₀)) (Bornology.cobounded ℂ) (𝓝 1) := by
          have hz_inv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
            tendsto_inv₀_cobounded
          have hnum : Tendsto (fun z : ℂ => 1 - c₁ * z⁻¹) (Bornology.cobounded ℂ) (𝓝 (1 - c₁ * 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.mul hz_inv)
          have hden : Tendsto (fun z : ℂ => 1 - c₀ * z⁻¹) (Bornology.cobounded ℂ) (𝓝 (1 - c₀ * 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.mul hz_inv)
          simp only [mul_zero, sub_zero] at hnum hden
          have hq := hnum.div hden one_ne_zero
          rw [div_one] at hq
          refine hq.congr' ?_
          have hne0 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
            rw [Metric.cobounded_eq_cocompact]
            exact isCompact_singleton.compl_mem_cocompact
          filter_upwards [hne0] with z hz
          dsimp only [Pi.div_apply]
          field_simp [hz]
        have hsub : Filter.map T (𝓝 OnePoint.infty) ≤ 𝓝 1 := by
          rw [OnePoint.nhds_infty_eq]
          intro V hV
          rw [Filter.mem_map]
          have hV1 : (1 : ℂ) ∈ V := mem_of_mem_nhds hV
          have hpre : (fun z : ℂ => (z - c₁) / (z - c₀)) ⁻¹' V ∈ Bornology.cobounded ℂ :=
            h1 hV
          rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact] at hpre
          exact Filter.mem_sup.2 ⟨Filter.mem_map.2 hpre, Filter.mem_pure.2 hV1⟩
        exact hsub
      | coe z =>
        have hne_z : z ≠ c₀ := fun h => hp (by rw [h]; rfl)
        have hcont_c : ContinuousAt (fun w : ℂ => (w - c₁) / (w - c₀)) z :=
          (continuous_id.sub continuous_const).continuousAt.div
            (continuous_id.sub continuous_const).continuousAt (sub_ne_zero.2 hne_z)
        have hev : (T ∘ OnePoint.some) = (fun w : ℂ => (w - c₁) / (w - c₀)) := rfl
        exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := T) (x := z)).1 (hev.symm ▸ hcont_c)
    -- Pull back `T ∘ f₀` and `T ∘ g` to the closed unit disk `D := Metric.closedBall 0 1`
    set D : Set ℂ := Metric.closedBall (0 : ℂ) 1
    let u₁ : ℂ → ℂ := fun w => T (f₀ (cayley w))
    let u₂ : ℂ → ℂ := fun w => T (g (cayley w))
    have hD_f₀_cl : ∀ w ∈ D, f₀ (cayley w) ∈ closure U₀ := fun w hw =>
      ChartChoice.chart_mem_closure hf₀.1 (cayley_mapsTo_closure hw)
    have hD_g_cl : ∀ w ∈ D, g (cayley w) ∈ closure U' := fun w hw =>
      ChartChoice.chart_mem_closure hg.1 (cayley_mapsTo_closure hw)
    have hf₀_ne_c₀ : ∀ w ∈ D, w ≠ 0 → f₀ (cayley w) ≠ pt c₀ := fun w hw hwn h => by
      have h1 : cayley w = pt Complex.I :=
        hf₀.1.2 (cayley_mapsTo_closure hw) (subset_closure hI_half) (h.trans hf₀I.symm)
      by_cases hw1 : w = 1
      · rw [cayley, if_pos hw1] at h1; exact OnePoint.coe_ne_infty _ h1.symm
      · rw [cayley, if_neg hw1] at h1
        have h2 : cayleyℂ w = Complex.I := OnePoint.coe_injective h1
        unfold cayleyℂ at h2
        have hne1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
        have h3 := (div_eq_iff hne1).1 h2
        have h4 : Complex.I * (2 * w) = 0 := by linear_combination h3
        rcases mul_eq_zero.1 h4 with hI0 | h2w
        · exact Complex.I_ne_zero hI0
        · exact hwn (by linear_combination h2w / 2)
    have hg_ne_c₁ : ∀ w ∈ D, w ≠ 0 → g (cayley w) ≠ pt c₁ := fun w hw hwn h => by
      have h1 : cayley w = pt Complex.I :=
        hg.1.2 (cayley_mapsTo_closure hw) (subset_closure hI_half) (h.trans hgI.symm)
      by_cases hw1 : w = 1
      · rw [cayley, if_pos hw1] at h1; exact OnePoint.coe_ne_infty _ h1.symm
      · rw [cayley, if_neg hw1] at h1
        have h2 : cayleyℂ w = Complex.I := OnePoint.coe_injective h1
        unfold cayleyℂ at h2
        have hne1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
        have h3 := (div_eq_iff hne1).1 h2
        have h4 : Complex.I * (2 * w) = 0 := by linear_combination h3
        rcases mul_eq_zero.1 h4 with hI0 | h2w
        · exact Complex.I_ne_zero hI0
        · exact hwn (by linear_combination h2w / 2)
    -- `v₂(w) = u₂(w) / w` is continuous and nowhere zero on `D`
    have hd_g_I : deriv (localCoord g) Complex.I ≠ 0 := deriv_localCoord_ne_zero hpole' hg.1 hI_H
    have hd_f₀_I : deriv (localCoord f₀) Complex.I ≠ 0 := deriv_localCoord_ne_zero hpole₀ hf₀.1 hI_H
    have hG_diff : HasDerivAt (fun w => localCoord g (cayleyℂ w))
        (deriv (localCoord g) Complex.I * (2 * Complex.I)) 0 := by
      have hdg : HasDerivAt (localCoord g) (deriv (localCoord g) Complex.I) (cayleyℂ 0) := by
        rw [cayleyℂ_zero]
        exact ((N17_2Chart.conformal hpole' hg.1).1 Complex.I hI_H |>.differentiableAt
          (N1_1.isOpen_H.mem_nhds hI_H)).hasDerivAt
      exact hdg.comp 0 hasDerivAt_cayleyℂ_zero
    have hF_diff : HasDerivAt (fun w => localCoord f₀ (cayleyℂ w))
        (deriv (localCoord f₀) Complex.I * (2 * Complex.I)) 0 := by
      have hdf : HasDerivAt (localCoord f₀) (deriv (localCoord f₀) Complex.I) (cayleyℂ 0) := by
        rw [cayleyℂ_zero]
        exact ((N17_2Chart.conformal hpole₀ hf₀.1).1 Complex.I hI_H |>.differentiableAt
          (N1_1.isOpen_H.mem_nhds hI_H)).hasDerivAt
      exact hdf.comp 0 hasDerivAt_cayleyℂ_zero
    set L₂ : ℂ := deriv (localCoord g) Complex.I * (2 * Complex.I) / (c₁ - c₀)
    have hL₂_ne : L₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero hd_g_I (mul_ne_zero two_ne_zero Complex.I_ne_zero))
        (sub_ne_zero.2 hc₀_ne_c₁.symm)
    let v₂ : ℂ → ℂ := fun w => if w = 0 then L₂ else u₂ w / w
    have hv₂_ne : ∀ w ∈ D, v₂ w ≠ 0 := fun w hw => by
      by_cases h0 : w = 0
      · simp [v₂, h0, hL₂_ne]
      · simp only [v₂, if_neg h0]
        refine div_ne_zero ?_ h0
        have hne_c₀ : g (cayley w) ≠ pt c₀ := fun h => hc₀_not_cl' (h ▸ hD_g_cl w hw)
        have hne_c₁ : g (cayley w) ≠ pt c₁ := hg_ne_c₁ w hw h0
        dsimp only [u₂]
        cases hgw : g (cayley w) with
        | none => simp [T]
        | some z =>
          simp only [T]
          refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 ?_)
          · intro hz; exact hne_c₁ (by rw [hgw, hz]; rfl)
          · intro hz; exact hne_c₀ (by rw [hgw, hz]; rfl)
    have hv₂_cont : ContinuousOn v₂ D := by
      intro w hw
      by_cases h0 : w = 0
      · subst h0
        rw [ContinuousWithinAt, show v₂ 0 = L₂ by simp [v₂]]
        have hslope_g := hasDerivAt_iff_tendsto_slope.1 hG_diff
        have hval0 : localCoord g (cayleyℂ 0) = c₁ := by rw [cayleyℂ_zero]
        have hden : Tendsto (fun z : ℂ => localCoord g (cayleyℂ z) - c₀) (𝓝[≠] 0) (𝓝 (c₁ - c₀)) := by
          have h1 := (hG_diff.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).sub (tendsto_const_nhds (x := c₀))
          simpa [hval0] using h1
        have hquot : Tendsto (fun z : ℂ => (localCoord g (cayleyℂ z) - c₁) / z /
            (localCoord g (cayleyℂ z) - c₀)) (𝓝[≠] 0) (𝓝 L₂) := by
          have h1 : Tendsto (fun z : ℂ => (localCoord g (cayleyℂ z) - c₁) / z) (𝓝[≠] 0)
              (𝓝 (deriv (localCoord g) Complex.I * (2 * Complex.I))) := by
            refine hslope_g.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with z hz
            simp [slope_def_field, hval0, div_eq_mul_inv]
          exact h1.div hden (sub_ne_zero.2 hc₀_ne_c₁.symm)
        have h2 : Tendsto v₂ (𝓝[≠] 0) (𝓝 L₂) := by
          refine hquot.congr' ?_
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos))] with z ⟨hz0, hz1⟩
          have hz0' : z ≠ 0 := hz0
          have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz1
          have hz_ne1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz_lt; exact lt_irrefl 1 hz_lt
          have him : 0 < (cayleyℂ z).im := by
            have := cayley_mapsTo_half hz_lt
            rw [cayley, if_neg hz_ne1, N17_2Chart.mem_half] at this
            exact this
          have hgz : g (cayley z) = pt (localCoord g (cayleyℂ z)) := by
            rw [cayley, if_neg hz_ne1]; exact N17_2Chart.chart_pt hpole' hg.1 him
          simp only [v₂, if_neg hz0', u₂, hgz, T, pt]
          have hden_ne : localCoord g (cayleyℂ z) - c₀ ≠ 0 := sub_ne_zero.2 fun h =>
            hc₀_not_cl' (by rw [← h, ← hgz]; exact hD_g_cl z (Metric.ball_subset_closedBall hz1))
          field_simp [hz0', hden_ne]
        have hle : 𝓝[D] (0 : ℂ) ≤ 𝓝[≠] 0 ⊔ pure 0 := by
          rw [← nhdsWithin_singleton, ← nhdsWithin_union]
          exact nhdsWithin_mono _ fun z _ => by by_cases hz : z = 0 <;> [exact Or.inr hz; exact Or.inl hz]
        refine (tendsto_sup.2 ⟨h2, ?_⟩).mono_left hle
        rw [tendsto_pure_left]; intro V hV; simpa [v₂] using mem_of_mem_nhds hV
      · have hev : v₂ =ᶠ[𝓝[D] w] fun z => u₂ z / z := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with z hz
          simp [v₂, if_neg hz]
        refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (by simp [v₂, if_neg h0])
        have hne_c₀ : g (cayley w) ≠ pt c₀ := fun h => hc₀_not_cl' (h ▸ hD_g_cl w hw)
        have hgc : ContinuousWithinAt (fun z => g (cayley z)) D w :=
          (hg.1.1.1.2 (cayley w) (cayley_mapsTo_closure hw)).comp (continuousOn_cayley w hw)
            (fun z hz => cayley_mapsTo_closure hz)
        have hu₂_c : ContinuousWithinAt u₂ D w := (hT_cont _ hne_c₀).tendsto.comp hgc
        exact hu₂_c.div continuousWithinAt_id h0
    -- `v₁(w) = w * u₁(w)` is continuous and nowhere zero on `D`
    set L₁ : ℂ := (c₀ - c₁) / (deriv (localCoord f₀) Complex.I * (2 * Complex.I))
    have hL₁_ne : L₁ ≠ 0 :=
      div_ne_zero (sub_ne_zero.2 hc₀_ne_c₁)
        (mul_ne_zero hd_f₀_I (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    let v₁ : ℂ → ℂ := fun w => if w = 0 then L₁ else w * u₁ w
    have hv₁_ne : ∀ w ∈ D, v₁ w ≠ 0 := fun w hw => by
      by_cases h0 : w = 0
      · simp [v₁, h0, hL₁_ne]
      · simp only [v₁, if_neg h0]
        refine mul_ne_zero h0 ?_
        have hne_c₀ : f₀ (cayley w) ≠ pt c₀ := hf₀_ne_c₀ w hw h0
        have hne_c₁ : f₀ (cayley w) ≠ pt c₁ := fun h => hc₁_not_cl₀ (h ▸ hD_f₀_cl w hw)
        dsimp only [u₁]
        cases hfw : f₀ (cayley w) with
        | none => simp [T]
        | some z =>
          simp only [T]
          refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 ?_)
          · intro hz; exact hne_c₁ (by rw [hfw, hz]; rfl)
          · intro hz; exact hne_c₀ (by rw [hfw, hz]; rfl)
    have hv₁_cont : ContinuousOn v₁ D := by
      intro w hw
      by_cases h0 : w = 0
      · subst h0
        rw [ContinuousWithinAt, show v₁ 0 = L₁ by simp [v₁]]
        have hslope_f := hasDerivAt_iff_tendsto_slope.1 hF_diff
        have hval0 : localCoord f₀ (cayleyℂ 0) = c₀ := by rw [cayleyℂ_zero]
        have hnum : Tendsto (fun z : ℂ => localCoord f₀ (cayleyℂ z) - c₁) (𝓝[≠] 0) (𝓝 (c₀ - c₁)) := by
          have h1 := (hF_diff.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).sub (tendsto_const_nhds (x := c₁))
          simpa [hval0] using h1
        have hden : Tendsto (fun z : ℂ => (localCoord f₀ (cayleyℂ z) - c₀) / z) (𝓝[≠] 0)
            (𝓝 (deriv (localCoord f₀) Complex.I * (2 * Complex.I))) := by
          refine hslope_f.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          simp [slope_def_field, hval0, div_eq_mul_inv]
        have hquot := hnum.div hden (mul_ne_zero hd_f₀_I (mul_ne_zero two_ne_zero Complex.I_ne_zero))
        have h2 : Tendsto v₁ (𝓝[≠] 0) (𝓝 L₁) := by
          refine hquot.congr' ?_
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos))] with z ⟨hz0, hz1⟩
          have hz0' : z ≠ 0 := hz0
          have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz1
          have hz_ne1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz_lt; exact lt_irrefl 1 hz_lt
          have him : 0 < (cayleyℂ z).im := by
            have := cayley_mapsTo_half hz_lt
            rw [cayley, if_neg hz_ne1, N17_2Chart.mem_half] at this
            exact this
          have hfz : f₀ (cayley z) = pt (localCoord f₀ (cayleyℂ z)) := by
            rw [cayley, if_neg hz_ne1]; exact N17_2Chart.chart_pt hpole₀ hf₀.1 him
          simp only [v₁, if_neg hz0', u₁, hfz, T, pt, Pi.div_apply]
          have hden_ne : localCoord f₀ (cayleyℂ z) - c₀ ≠ 0 := sub_ne_zero.2 fun h =>
            hf₀_ne_c₀ z (Metric.ball_subset_closedBall hz1) hz0' (by rw [hfz, h])
          field_simp [hz0', hden_ne]
        have hle : 𝓝[D] (0 : ℂ) ≤ 𝓝[≠] 0 ⊔ pure 0 := by
          rw [← nhdsWithin_singleton, ← nhdsWithin_union]
          exact nhdsWithin_mono _ fun z _ => by by_cases hz : z = 0 <;> [exact Or.inr hz; exact Or.inl hz]
        refine (tendsto_sup.2 ⟨h2, ?_⟩).mono_left hle
        rw [tendsto_pure_left]; intro V hV; simpa [v₁] using mem_of_mem_nhds hV
      · have hev : v₁ =ᶠ[𝓝[D] w] fun z => z * u₁ z := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with z hz
          simp [v₁, if_neg hz]
        refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (by simp [v₁, if_neg h0])
        have hne_c₀ : f₀ (cayley w) ≠ pt c₀ := hf₀_ne_c₀ w hw h0
        have hfc : ContinuousWithinAt (fun z => f₀ (cayley z)) D w :=
          (hf₀.1.1.1.2 (cayley w) (cayley_mapsTo_closure hw)).comp (continuousOn_cayley w hw)
            (fun z hz => cayley_mapsTo_closure hz)
        have hu₁_c : ContinuousWithinAt u₁ D w := (hT_cont _ hne_c₀).tendsto.comp hfc
        exact continuousWithinAt_id.mul hu₁_c
    -- Construct continuous reparametrization `ψ : [0, 2π] → [0, 2π]` with `ψ 0 = 0`, `ψ (2π) = 2π`,
    -- and `g (cayley (exp (i α))) = f₀ (cayley (exp (i (ψ α))))` for all `α ∈ [0, 2π]`.
    let e : ℝ → ℂ := fun α => Complex.exp ((α : ℂ) * Complex.I)
    have he_mem : ∀ α : ℝ, e α ∈ D := fun α => by
      simp [e, D, Metric.mem_closedBall, Complex.norm_exp_ofReal_mul_I]
    have he_cont : Continuous e :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    let F : ℝ → Sph := fun α => f₀ (cayley (e α))
    let G : ℝ → Sph := fun α => g (cayley (e α))
    have hFc : Continuous F := by
      have h1 : Continuous (fun α => cayley (e α)) :=
        continuousOn_cayley.comp_continuous he_cont he_mem
      exact hf₀.1.1.1.2.comp_continuous h1 fun α => cayley_mapsTo_closure (he_mem α)
    have hGc : Continuous G := by
      have h1 : Continuous (fun α => cayley (e α)) :=
        continuousOn_cayley.comp_continuous he_cont he_mem
      exact hg.1.1.1.2.comp_continuous h1 fun α => cayley_mapsTo_closure (he_mem α)
    have hF0 : F 0 = pole := by
      have : e 0 = 1 := by simp [e]
      simp [F, this, cayley, hf₀.1.1.2.2, hL1]
    have hFpi : F π = pt 0 := by
      have : e π = -1 := by simp [e, Complex.exp_pi_mul_I]
      have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp [F, this, cayley, if_neg hne, cayleyℂ_neg_one, hf₀.1.1.2.1, hL0]
    have hF2pi : F (2 * π) = pole := by
      have : e (2 * π) = 1 := by simp [e, Complex.exp_two_pi_mul_I]
      simp [F, this, cayley, hf₀.1.1.2.2, hL1]
    have hG0 : G 0 = pole := by
      have : e 0 = 1 := by simp [e]
      simp [G, this, cayley, hg.1.1.2.2, hL1]
    have hGpi : G π = pt 0 := by
      have : e π = -1 := by simp [e, Complex.exp_pi_mul_I]
      have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp [G, this, cayley, if_neg hne, cayleyℂ_neg_one, hg.1.1.2.1, hL0]
    have hG2pi : G (2 * π) = pole := by
      have : e (2 * π) = 1 := by simp [e, Complex.exp_two_pi_mul_I]
      simp [G, this, cayley, hg.1.1.2.2, hL1]
    have hF_injL : InjOn F (Icc 0 π) := by
      intro a ha b hb hab
      have hca : cayley (e a) = cayley (e b) :=
        hf₀.1.2 (cayley_mapsTo_closure (he_mem a)) (cayley_mapsTo_closure (he_mem b)) hab
      rcases ha.1.eq_or_lt with rfl | ha0
      · rcases hb.1.eq_or_lt with rfl | hb0
        · rfl
        · exfalso
          have h1 : cayley (e 0) = pole := by simp [e, cayley]
          rw [h1] at hca
          rcases hb.2.eq_or_lt with rfl | hbpi
          · have h2 : cayley (e π) = pt 0 := by
              have : e π = -1 := by simp [e, Complex.exp_pi_mul_I]
              simp [this, cayley, show (-1 : ℂ) ≠ 1 by norm_num, cayleyℂ_neg_one]
            rw [h2] at hca; exact OnePoint.coe_ne_infty _ hca.symm
          · rw [cayley_exp_eq hb0 (by linarith [Real.pi_pos])] at hca
            exact OnePoint.coe_ne_infty _ hca.symm
      · rcases hb.1.eq_or_lt with rfl | hb0
        · exfalso
          have h1 : cayley (e 0) = pole := by simp [e, cayley]
          rw [h1] at hca
          rcases ha.2.eq_or_lt with rfl | hapi
          · have h2 : cayley (e π) = pt 0 := by
              have : e π = -1 := by simp [e, Complex.exp_pi_mul_I]
              simp [this, cayley, show (-1 : ℂ) ≠ 1 by norm_num, cayleyℂ_neg_one]
            rw [h2] at hca; exact OnePoint.coe_ne_infty _ hca
          · rw [cayley_exp_eq ha0 (by linarith [Real.pi_pos])] at hca
            exact OnePoint.coe_ne_infty _ hca
        · exact cayley_exp_injOn ⟨ha0, by linarith [ha.2, Real.pi_pos]⟩
            ⟨hb0, by linarith [hb.2, Real.pi_pos]⟩ hca
    have hF_injR : InjOn F (Icc π (2 * π)) := by
      intro a ha b hb hab
      have hca : cayley (e a) = cayley (e b) :=
        hf₀.1.2 (cayley_mapsTo_closure (he_mem a)) (cayley_mapsTo_closure (he_mem b)) hab
      rcases ha.2.eq_or_lt with rfl | ha2
      · rcases hb.2.eq_or_lt with rfl | hb2
        · rfl
        · exfalso
          have h1 : cayley (e (2 * π)) = pole := by simp [e, Complex.exp_two_pi_mul_I, cayley]
          rw [h1] at hca
          rcases hb.1.eq_or_lt with rfl | hbpi
          · have h2 : cayley (e π) = pt 0 := by
              have : e π = -1 := by simp [e, Complex.exp_pi_mul_I]
              simp [this, cayley, show (-1 : ℂ) ≠ 1 by norm_num, cayleyℂ_neg_one]
            rw [h2] at hca; exact OnePoint.coe_ne_infty _ hca.symm
          · rw [cayley_exp_eq (by linarith [Real.pi_pos]) hb2] at hca
            exact OnePoint.coe_ne_infty _ hca.symm
      · rcases hb.2.eq_or_lt with rfl | hb2
        · exfalso
          have h1 : cayley (e (2 * π)) = pole := by simp [e, Complex.exp_two_pi_mul_I, cayley]
          rw [h1] at hca
          rcases ha.1.eq_or_lt with rfl | hapi
          · have h2 : cayley (e π) = pt 0 := by
              have : e π = -1 := by simp [e, Complex.exp_pi_mul_I]
              simp [this, cayley, show (-1 : ℂ) ≠ 1 by norm_num, cayleyℂ_neg_one]
            rw [h2] at hca; exact OnePoint.coe_ne_infty _ hca
          · rw [cayley_exp_eq (by linarith [Real.pi_pos]) ha2] at hca
            exact OnePoint.coe_ne_infty _ hca
        · exact cayley_exp_injOn ⟨by linarith [ha.1, Real.pi_pos], ha2⟩
            ⟨by linarith [hb.1, Real.pi_pos], hb2⟩ hca
    have hFL_img : F '' Icc 0 π = L.trace := by
      have h1 : Icc (0 : ℝ) π = {0, π} ∪ Ioo 0 π := by
        ext x; simp only [mem_Icc, mem_union, mem_insert_iff, mem_singleton_iff, mem_Ioo]
        constructor
        · rintro ⟨h0, hpi⟩
          rcases h0.eq_or_lt with rfl | h0'
          · exact Or.inl (Or.inl rfl)
          · rcases hpi.eq_or_lt with rfl | hpi'
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨h0', hpi'⟩
        · rintro ((rfl | rfl) | ⟨h0', hpi'⟩)
          · exact ⟨le_rfl, Real.pi_pos.le⟩
          · exact ⟨Real.pi_pos.le, le_rfl⟩
          · exact ⟨h0'.le, hpi'.le⟩
      rw [h1, image_union, image_pair, hF0, hFpi, trace_eq_ends_union_openTrace, hL0, hL1,
        show ({pole, pt 0} : Set Sph) = {pt 0, pole} from pair_comm _ _]
      congr 1
      change (f₀ ∘ fun α => cayley (e α)) '' Ioo 0 π = L.openTrace
      rw [image_comp, cayley_exp_image_left]
      exact hf₀.2.2.2.1
    have hGL_img : G '' Icc 0 π = L.trace := by
      have h1 : Icc (0 : ℝ) π = {0, π} ∪ Ioo 0 π := by
        ext x; simp only [mem_Icc, mem_union, mem_insert_iff, mem_singleton_iff, mem_Ioo]
        constructor
        · rintro ⟨h0, hpi⟩
          rcases h0.eq_or_lt with rfl | h0'
          · exact Or.inl (Or.inl rfl)
          · rcases hpi.eq_or_lt with rfl | hpi'
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨h0', hpi'⟩
        · rintro ((rfl | rfl) | ⟨h0', hpi'⟩)
          · exact ⟨le_rfl, Real.pi_pos.le⟩
          · exact ⟨Real.pi_pos.le, le_rfl⟩
          · exact ⟨h0'.le, hpi'.le⟩
      rw [h1, image_union, image_pair, hG0, hGpi, trace_eq_ends_union_openTrace, hL0, hL1,
        show ({pole, pt 0} : Set Sph) = {pt 0, pole} from pair_comm _ _]
      congr 1
      change (g ∘ fun α => cayley (e α)) '' Ioo 0 π = L.openTrace
      rw [image_comp, cayley_exp_image_left]
      exact hg.2.2.2.1
    have hFR_img : F '' Icc π (2 * π) = R.trace := by
      have h1 : Icc π (2 * π) = {π, 2 * π} ∪ Ioo π (2 * π) := by
        ext x; simp only [mem_Icc, mem_union, mem_insert_iff, mem_singleton_iff, mem_Ioo]
        constructor
        · rintro ⟨hpi, h2⟩
          rcases hpi.eq_or_lt with rfl | hpi'
          · exact Or.inl (Or.inl rfl)
          · rcases h2.eq_or_lt with rfl | h2'
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hpi', h2'⟩
        · rintro ((rfl | rfl) | ⟨hpi', h2'⟩)
          · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
          · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
          · exact ⟨hpi'.le, h2'.le⟩
      rw [h1, image_union, image_pair, hFpi, hF2pi, trace_eq_ends_union_openTrace,
        hf₀.2.1, hf₀.2.2.1, hL0, hL1]
      congr 1
      change (f₀ ∘ fun α => cayley (e α)) '' Ioo π (2 * π) = R.openTrace
      rw [image_comp, cayley_exp_image_right]
      exact hf₀.2.2.2.2
    have hGR_img : G '' Icc π (2 * π) = R.trace := by
      have h1 : Icc π (2 * π) = {π, 2 * π} ∪ Ioo π (2 * π) := by
        ext x; simp only [mem_Icc, mem_union, mem_insert_iff, mem_singleton_iff, mem_Ioo]
        constructor
        · rintro ⟨hpi, h2⟩
          rcases hpi.eq_or_lt with rfl | hpi'
          · exact Or.inl (Or.inl rfl)
          · rcases h2.eq_or_lt with rfl | h2'
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hpi', h2'⟩
        · rintro ((rfl | rfl) | ⟨hpi', h2'⟩)
          · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
          · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
          · exact ⟨hpi'.le, h2'.le⟩
      rw [h1, image_union, image_pair, hGpi, hG2pi, trace_eq_ends_union_openTrace,
        hg.2.1, hg.2.2.1, hL0, hL1]
      congr 1
      change (g ∘ fun α => cayley (e α)) '' Ioo π (2 * π) = R.openTrace
      rw [image_comp, cayley_exp_image_right]
      exact hg.2.2.2.2
    -- Define `ψL` on `[0, π]`, `ψR` on `[π, 2π]`, and glue at `π`
    have hinv_cont_of : ∀ {K : Set ℝ}, IsCompact K → InjOn F K →
        ContinuousOn (Function.invFunOn F K) (F '' K) := fun {K} hK hInj => by
      rw [continuousOn_iff_isClosed]
      intro s hs
      refine ⟨F '' (K ∩ s), ((hK.inter_right hs).image hFc).isClosed, ?_⟩
      ext p; constructor
      · rintro ⟨hpS, hpK⟩
        exact ⟨⟨Function.invFunOn F K p, ⟨Function.invFunOn_mem hpK, hpS⟩,
          Function.invFunOn_eq hpK⟩, hpK⟩
      · rintro ⟨⟨x, ⟨hxK, hxS⟩, rfl⟩, hpK⟩
        refine ⟨?_, hpK⟩
        have hinv_eq : Function.invFunOn F K (F x) = x :=
          hInj (Function.invFunOn_mem ⟨x, hxK, rfl⟩) hxK (Function.invFunOn_eq ⟨x, hxK, rfl⟩)
        change Function.invFunOn F K (F x) ∈ s
        rwa [hinv_eq]
    let invL : Sph → ℝ := Function.invFunOn F (Icc 0 π)
    let invR : Sph → ℝ := Function.invFunOn F (Icc π (2 * π))
    have hinvL_cont : ContinuousOn invL (F '' Icc 0 π) := hinv_cont_of isCompact_Icc hF_injL
    have hinvR_cont : ContinuousOn invR (F '' Icc π (2 * π)) := hinv_cont_of isCompact_Icc hF_injR
    let ψ : ℝ → ℝ := fun α => if α ≤ π then invL (G α) else invR (G α)
    have hψL_val : ∀ α ∈ Icc 0 π, ψ α ∈ Icc 0 π ∧ F (ψ α) = G α := fun α hα => by
      rw [show ψ α = invL (G α) from if_pos hα.2]
      have hGmem : G α ∈ F '' Icc 0 π := hFL_img.symm ▸ hGL_img ▸ mem_image_of_mem G hα
      exact ⟨Function.invFunOn_mem hGmem, Function.invFunOn_eq hGmem⟩
    have hψR_val : ∀ α ∈ Icc π (2 * π), invR (G α) ∈ Icc π (2 * π) ∧ F (invR (G α)) = G α := fun α hα => by
      have hGmem : G α ∈ F '' Icc π (2 * π) := hFR_img.symm ▸ hGR_img ▸ mem_image_of_mem G hα
      exact ⟨Function.invFunOn_mem hGmem, Function.invFunOn_eq hGmem⟩
    have hψ0 : ψ 0 = 0 := by
      have h := hψL_val 0 ⟨le_rfl, Real.pi_pos.le⟩
      exact hF_injL h.1 ⟨le_rfl, Real.pi_pos.le⟩ (h.2.trans (hG0.trans hF0.symm))
    have hψpiL : invL (G π) = π := by
      have h := hψL_val π ⟨Real.pi_pos.le, le_rfl⟩
      rw [show ψ π = invL (G π) from if_pos le_rfl] at h
      exact hF_injL h.1 ⟨Real.pi_pos.le, le_rfl⟩ (h.2.trans (hGpi.trans hFpi.symm))
    have hψpiR : invR (G π) = π := by
      have h := hψR_val π ⟨le_rfl, by linarith [Real.pi_pos]⟩
      exact hF_injR h.1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ (h.2.trans (hGpi.trans hFpi.symm))
    have hψ2pi : ψ (2 * π) = 2 * π := by
      have hgt : ¬ (2 * π ≤ π) := not_le.2 (by linarith [Real.pi_pos])
      rw [show ψ (2 * π) = invR (G (2 * π)) from if_neg hgt]
      have h := hψR_val (2 * π) ⟨by linarith [Real.pi_pos], le_rfl⟩
      exact hF_injR h.1 ⟨by linarith [Real.pi_pos], le_rfl⟩ (h.2.trans (hG2pi.trans hF2pi.symm))
    have hψ_mem : ∀ α ∈ Icc 0 (2 * π), ψ α ∈ Icc 0 (2 * π) := fun α hα => by
      by_cases hle : α ≤ π
      · have h := (hψL_val α ⟨hα.1, hle⟩).1
        exact ⟨h.1, h.2.trans (by linarith [Real.pi_pos])⟩
      · rw [show ψ α = invR (G α) from if_neg hle]
        have h := (hψR_val α ⟨le_of_not_ge hle, hα.2⟩).1
        exact ⟨Real.pi_pos.le.trans h.1, h.2⟩
    have hψ_eq : ∀ α ∈ Icc 0 (2 * π), F (ψ α) = G α := fun α hα => by
      by_cases hle : α ≤ π
      · exact (hψL_val α ⟨hα.1, hle⟩).2
      · rw [show ψ α = invR (G α) from if_neg hle]
        exact (hψR_val α ⟨le_of_not_ge hle, hα.2⟩).2
    have hψ_cont : ContinuousOn ψ (Icc 0 (2 * π)) := by
      have hL : ContinuousOn ψ (Icc 0 π) :=
        (hinvL_cont.comp hGc.continuousOn (fun α hα => hFL_img.symm ▸ hGL_img ▸ mem_image_of_mem G hα)).congr
          fun α hα => if_pos hα.2
      have hR : ContinuousOn ψ (Icc π (2 * π)) :=
        (hinvR_cont.comp hGc.continuousOn (fun α hα => hFR_img.symm ▸ hGR_img ▸ mem_image_of_mem G hα)).congr
          fun α hα => by
            rcases hα.1.eq_or_lt with rfl | hgt
            · simp [ψ, hψpiL, hψpiR]
            · exact if_neg (not_le.2 hgt)
      intro α hα
      rcases lt_trichotomy α π with hlt | rfl | hgt
      · exact ((hL α ⟨hα.1, hlt.le⟩).mono (fun u hu => ⟨hu.1.1, le_of_lt hu.2⟩)).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
      · have hunion : Icc (0 : ℝ) (2 * π) = Icc 0 π ∪ Icc π (2 * π) :=
          (Icc_union_Icc_eq_Icc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
        rw [ContinuousWithinAt, hunion, nhdsWithin_union, tendsto_sup]
        exact ⟨hL π ⟨Real.pi_pos.le, le_rfl⟩, hR π ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩
      · exact ((hR α ⟨hgt.le, hα.2⟩).mono (fun u hu => ⟨le_of_lt hu.2, hu.1.2⟩)).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)))
    -- Compare continuous argument lifts of `u₂ ∘ e` (`+2π`) and `u₁ ∘ e ∘ ψ` (`-2π`) on `[0, 2π]`
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    obtain ⟨θ₁, hθ₁⟩ := exists_arg_lift h2pi_pos.le
      (hv₁_cont.comp he_cont.continuousOn (fun α _ => he_mem α))
      (fun α _ => hv₁_ne (e α) (he_mem α))
    obtain ⟨θ₂, hθ₂⟩ := exists_arg_lift h2pi_pos.le
      (hv₂_cont.comp he_cont.continuousOn (fun α _ => he_mem α))
      (fun α _ => hv₂_ne (e α) (he_mem α))
    have hch₁ : θ₁ (2 * π) - θ₁ 0 = 0 := disk_arg_change_zero hv₁_cont hv₁_ne hθ₁
    have hch₂ : θ₂ (2 * π) - θ₂ 0 = 0 := disk_arg_change_zero hv₂_cont hv₂_ne hθ₂
    have he_ne0 : ∀ α : ℝ, e α ≠ 0 := fun α => Complex.exp_ne_zero _
    have hu₁_lift : IsArgLift (fun α => u₁ (e α)) 0 (2 * π) (fun α => θ₁ α - α) := by
      refine ⟨hθ₁.1.sub continuousOn_id, fun α hα => ?_⟩
      have hv := hθ₁.2 α hα
      dsimp only [Function.comp_apply] at hv
      have hv_eq : v₁ (e α) = e α * u₁ (e α) := if_neg (he_ne0 α)
      rw [hv_eq] at hv
      have hnorm : ‖e α * u₁ (e α)‖ = ‖u₁ (e α)‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hnorm] at hv
      have heinv : u₁ (e α) = Complex.exp (-((α : ℂ) * Complex.I)) * (e α * u₁ (e α)) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      dsimp only
      conv_lhs => rw [heinv, hv]
      have h1 : ((θ₁ α - α : ℝ) : ℂ) * Complex.I = -((α : ℂ) * Complex.I) + (θ₁ α : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_add]; ring
    have hu₂_lift : IsArgLift (fun α => u₂ (e α)) 0 (2 * π) (fun α => θ₂ α + α) := by
      refine ⟨hθ₂.1.add continuousOn_id, fun α hα => ?_⟩
      have hv := hθ₂.2 α hα
      dsimp only [Function.comp_apply] at hv
      have hv_eq : v₂ (e α) = u₂ (e α) / e α := if_neg (he_ne0 α)
      rw [hv_eq] at hv
      have hnorm : ‖u₂ (e α) / e α‖ = ‖u₂ (e α)‖ := by
        rw [norm_div, Complex.norm_exp_ofReal_mul_I, div_one]
      rw [hnorm] at hv
      have hemul : u₂ (e α) = e α * (u₂ (e α) / e α) := (mul_div_cancel₀ _ (he_ne0 α)).symm
      dsimp only
      conv_lhs => rw [hemul, hv]
      have h1 : ((θ₂ α + α : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I + (θ₂ α : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_add]; dsimp only [e]; ring
    have hu₂_lift_via_ψ : IsArgLift (fun α => u₂ (e α)) 0 (2 * π) (fun α => θ₁ (ψ α) - ψ α) := by
      refine ⟨hu₁_lift.1.comp hψ_cont hψ_mem, fun α hα => ?_⟩
      dsimp only
      have heq_u : u₂ (e α) = u₁ (e (ψ α)) := congrArg T (hψ_eq α hα).symm
      rw [heq_u]
      exact hu₁_lift.2 (ψ α) (hψ_mem α hα)
    have hu₂_ne : ∀ α ∈ Icc 0 (2 * π), u₂ (e α) ≠ 0 := fun α _ => by
      have hv := hv₂_ne (e α) (he_mem α)
      rw [show v₂ (e α) = u₂ (e α) / e α from if_neg (he_ne0 α)] at hv
      exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hv)
    have hcontra := isArgLift_diff_const h2pi_pos.le hu₂_ne hu₂_lift hu₂_lift_via_ψ
    rw [hψ0, hψ2pi] at hcontra
    linarith [Real.pi_pos]

/-! ### `betweenLaw` identification and `AEMeasurable (p.redraw k)` -/

/-- Any dilation-invariant law `μ` carried by `closure half` evaluated via `betweenLaw L R`
equals `inChart f μ` for ANY chart `f` with `IsBetween L R U f`. -/
theorem betweenLaw_eq_inChart {L R : Curve} {U : Region} {f : SphereMap}
    (hL0 : L.start = pt 0) (hL1 : L.finish = pole)
    (hf : IsBetween L R U f) {μ : Measure Curve}
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) μ = μ)
    (htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half) :
    betweenLaw L R μ = inChart f μ :=
  ChartChoice.betweenLaw_eq hf hL1 (fun _ _ hg => isBetween_unique hL0 hL1 hf hg) hdil htr

/-- Measurability of `x ↦ μ.map (fun c => F (x, c))` for any finite measure `μ` and measurable `F`. -/
theorem measurable_map_kernel {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure Y) [IsFiniteMeasure μ]
    {F : X × Y → Z} (hF : Measurable F) :
    Measurable fun x : X => μ.map (fun y : Y => F (x, y)) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h1 : (fun x : X => μ.map (fun y => F (x, y)) E) =
      fun x => μ (Prod.mk x ⁻¹' (F ⁻¹' E)) :=
    funext fun x => Measure.map_apply (hF.comp (measurable_const.prodMk measurable_id)) hE
  rw [h1]
  exact measurable_measure_prodMk_left (hF hE)

/-- Measurable reader of a curve inside the right pocket of a left shield `S_L`. -/
def readRight (w : Curve × Curve) : Curve :=
  N3_2.exists_reader.choose (wallChart .right w.1, w.2)

theorem measurable_readRight : Measurable readRight :=
  N3_2.exists_reader.choose_spec.1.comp
    (((measurable_wallChart .right).comp measurable_fst).prodMk measurable_snd)

theorem readRight_eq {S_L S_R y : Curve} {p : Pocket} (hp : N9_8.ispec S_L 1 p)
    (hRs : S_R.Simple) (h : N3_2.Inside S_R p.chart y) : readRight (S_L, S_R) = y := by
  have e := N3_2.wall_eq (s := .right) hp
  refine (N3_2.exists_reader.choose_spec.2 ((wallChart .right S_L, S_R), y) ⟨?_, hRs, ?_⟩).symm
  · intro z w he
    refine Subtype.ext (hp.1.2.2.2.2.1.2 z.2 w.2 ?_)
    rwa [← e, N3_2.fill_at _ z.2, N3_2.fill_at _ w.2]
  · change N3_2.Inside S_R (N3_2.fillChart (wallChart .right S_L)) y
    rwa [e]

/-- Measurable two-wall chart transport `((S_L, S_R), c) ↦ c.map (q₁.chart ∘ q₂.chart)` on safe shields. -/
def compositeTransport (x : Shields × Curve) : Curve :=
  N3_2.joinRight (x.1.1, joinLeft (readRight x.1, x.2))

theorem measurable_compositeTransport : Measurable compositeTransport :=
  N3_2.measurable_joinRight.comp
    (measurable_fst.fst.prodMk
      (measurable_joinLeft.comp ((measurable_readRight.comp measurable_fst).prodMk measurable_snd)))

theorem compositeTransport_eq {S_L S_R c : Curve}
    (hLs : S_L.Simple) (hLh : halfChord S_L) (hLfree : Disjoint S_L.realTrace Side.right.ray)
    (hRs : S_R.Simple) (hRh : halfChord S_R)
    (hRsub : S_R.trace ⊆ closure (onSphere (incident S_L 1).dom))
    (hdisj : Disjoint S_L.openTrace S_R.openTrace)
    (hc : halfChord c) :
    let q₁ := incident S_L 1
    let S_R' := S_R.map (InverseOn q₁.chart (closure half))
    let q₂ := incident S_R' (-1)
    compositeTransport ((S_L, S_R), c) = c.map (q₁.chart ∘ q₂.chart) := by
  intro q₁ S_R' q₂
  obtain ⟨hFL, hFR', hBet⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
  have hq₁_spec : N9_8.ispec S_L 1 q₁ := hFL.spec
  have hq₁ : q₁.ofChord S_L := hq₁_spec.1
  have hcl_dom1 : closure (onSphere q₁.dom) = q₁.chart '' closure half :=
    (N6_6Branch.closed_image hq₁).symm
  have hRsub' : S_R.trace ⊆ q₁.chart '' closure half := hcl_dom1 ▸ hRsub
  have hR'_inside : N3_2.Inside S_R q₁.chart S_R' := by
    refine ⟨hFR'.1, hFR'.2.1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    -- `z ∈ S_R'.trace` means `z = InverseOn q₁.chart (closure half) w` for `w ∈ S_R.trace`
    have hK1 : IsCompact (q₁.chart '' closure half) :=
      isClosed_closure.isCompact.image_of_continuousOn hq₁.2.2.2.2.1.1.1.2
    have hinv_cont : ContinuousOn (InverseOn q₁.chart (closure half)) (q₁.chart '' closure half) :=
      N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq₁.2.2.2.2.1.1.1.2 hq₁.2.2.2.2.1.2
    have hR'_eq := N17_2Chart.map_eq hK1 hRsub' hinv_cont
    dsimp only [S_R'] at hz
    rw [hR'_eq, N19_2.trace_ofRaw] at hz
    obtain ⟨u, rfl⟩ := hz
    have hmem : S_R.rep u ∈ q₁.chart '' closure half := hRsub' (N17_2Chart.rep_mem_trace S_R u)
    obtain ⟨y, hycl, hy⟩ := hmem
    change q₁.chart (InverseOn q₁.chart (closure half) (S_R.rep u)) ∈ S_R.trace
    rw [← hy, N6_6Branch.inverse_at hq₁ hycl, hy]
    exact N17_2Chart.rep_mem_trace S_R u
  have hread : readRight (S_L, S_R) = S_R' := readRight_eq hq₁_spec hRs hR'_inside
  have hq₂_spec : N9_8.ispec S_R' (-1) q₂ := hFR'.spec
  have hq₂ : q₂.ofChord S_R' := hq₂_spec.1
  have hq₂_c : halfChord (c.map q₂.chart) := by
    have hq₂_ends := hFR'.ends
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hq₂_pc : ContinuousOn q₂.chart (closure half) := hq₂.2.2.2.2.1.1.1.2
    have hmap_eq := N17_2Chart.map_eq hK hc.2.2 hq₂_pc
    refine ⟨?_, ?_, ?_⟩
    · rw [hmap_eq, N4_3Rep.start_ofRaw]
      change q₂.chart (c.rep 0) = pt 0
      rw [N7_1C.rep_zero, show c.run 0 = pt 0 from hc.1]; exact hq₂_ends.1
    · rw [hmap_eq, N4_3Rep.finish_ofRaw]
      change q₂.chart (c.rep 1) = pole
      rw [N7_1C.rep_one, show c.run 1 = pole from hc.2.1]; exact hq₂_ends.2
    · rw [hmap_eq, N19_2.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      have h1 : q₂.chart (c.rep u) ∈ closure (onSphere q₂.dom) :=
        ChartChoice.chart_mem_closure hq₂.2.2.2.2.1 (hc.2.2 (N17_2Chart.rep_mem_trace c u))
      have hsub : onSphere q₂.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
        hwe ▸ ⟨w, (N9_8.dom_subset hq₂ hw).1, rfl⟩
      exact closure_mono hsub h1
  unfold compositeTransport
  rw [hread, joinLeft_eq hq₂_spec hc.2.2, N3_2.joinRight_eq hq₁_spec hq₂_c]
  have hq₂_maps : MapsTo q₂.chart (closure half) (closure half) := fun z hz => by
    have hsub : onSphere q₂.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
      hwe ▸ ⟨w, (N9_8.dom_subset hq₂ hw).1, rfl⟩
    exact closure_mono hsub (ChartChoice.chart_mem_closure hq₂.2.2.2.2.1 hz)
  exact N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc.2.2
    hq₂.2.2.2.2.1.1.1.2 hq₂_maps hq₁.2.2.2.2.1.1.1.2

/-- Explicit `inChart` identity and `AEMeasurable` for `p.redraw k` on safe two-wall shields. -/
theorem aemeasurable_redraw_twoWalls {p : Profile} {k : ℝ} (hk : ordinary k)
    (hp : p.valid) {ν : Measure Shields}
    (hsafe : ∀ᵐ S ∂ν, S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
      S.2.Simple ∧ halfChord S.2 ∧
      S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) ∧
      Disjoint S.1.openTrace S.2.openTrace) :
    AEMeasurable (p.redraw k) ν := by
  let aL := p.redrawWeight k .left
  let aR := p.redrawWeight k .right
  have haL : -2 < aL := by
    dsimp only [aL, Profile.redrawWeight]
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 (fun hnone => h (Or.inl hnone))
  have haR : -2 < aR := by
    dsimp only [aR, Profile.redrawWeight]
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 (fun hnone => h (Or.inl hnone))
  let μ : Measure Curve := adjLaw k aL aR
  haveI : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj aL aR)
  have hm : Measurable (fun S : Shields => μ.map (fun c => compositeTransport (S, c))) :=
    measurable_map_kernel μ measurable_compositeTransport
  refine hm.aemeasurable.congr ?_
  filter_upwards [hsafe] with S hS
  obtain ⟨hLs, hLh, hLfree, hRs, hRh, hRsub, hdisj⟩ := hS
  obtain ⟨_, _, hBet⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
  have htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half := N3_2.ae_trace hk.1 (N3_2.ordered_adj aL aR)
  have hgood := N3_2.good_adjacent hk haL haR
  have hbet : p.redraw k S = inChart ((incident S.1 1).chart ∘
      (incident (S.2.map (InverseOn (incident S.1 1).chart (closure half))) (-1)).chart) μ :=
    betweenLaw_eq_inChart hLh.1 hLh.2.1 hBet (ChartChoice.adjLaw_dil hk.1 aL aR) htr
  rw [hbet]
  unfold inChart
  refine Measure.map_congr ?_
  filter_upwards [hgood] with c hc
  exact compositeTransport_eq hLs hLh hLfree hRs hRh hRsub hdisj hc.2

/-- Explicit `AEMeasurable` for `p.redraw k` on left-only shields `(S_L, alongRay .right)`. -/
theorem aemeasurable_redraw_oneWall_left {p : Profile} {k : ℝ} (hk : ordinary k)
    (hp : p.valid) {ν : Measure Shields}
    (hsafe : ∀ᵐ S ∂ν, S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
      S.2 = alongRay .right) :
    AEMeasurable (p.redraw k) ν := by
  let aL := p.redrawWeight k .left
  let aR := p.redrawWeight k .right
  have haL : -2 < aL := by
    dsimp only [aL, Profile.redrawWeight]
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 (fun hnone => h (Or.inl hnone))
  have haR : -2 < aR := by
    dsimp only [aR, Profile.redrawWeight]
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 (fun hnone => h (Or.inl hnone))
  let μ : Measure Curve := adjLaw k aL aR
  haveI : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj aL aR)
  have hm : Measurable (fun S : Shields => μ.map (fun c => N3_2.joinRight (S.1, c))) :=
    measurable_map_kernel μ (N3_2.measurable_joinRight.comp (measurable_fst.fst.prodMk measurable_snd))
  refine hm.aemeasurable.congr ?_
  filter_upwards [hsafe] with S ⟨hLs, hLh, hLfree, hS2⟩
  have hFL : Free S.1 := ⟨hLs, hLh, hLfree⟩
  have hq₁ := hFL.spec
  have hq₁_side : (incident S.1 1).side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hq₁) (by norm_num [Side.sign])
  have hBet : IsBetween S.1 (alongRay .right) (onSphere (incident S.1 1).dom) (incident S.1 1).chart := by
    have hfl := N14_1.first_last hLs hLh.1 hLh.2.1 hq₁.1 (hq₁_side ▸ hLfree)
    have hsc := hq₁.1.2.2.2.2.1
    rw [hfl.1, hfl.2] at hsc
    have hsc' : StripChart (incident S.1 1).chart (onSphere (incident S.1 1).dom) (pt 0) pole := by
      rwa [show S.1.run 0 = pt 0 from hLh.1, show S.1.run 1 = pole from hLh.2.1] at hsc
    refine ⟨by show StripChart _ _ S.1.start S.1.finish; rw [hLh.1, hLh.2.1]; exact hsc',
      (alongRay_start .right).trans hLh.1.symm, (alongRay_finish .right).trans hLh.2.1.symm, ?_, ?_⟩
    · have hb := hq₁.1.2.2.2.2.2.2.2.1
      rw [hq₁_side] at hb
      simpa [Side.opp, Pocket.arc, hfl.1, hfl.2, N1_1.part_zero_one] using hb
    · rw [alongRay_openTrace]
      have hb := N14_1.base_eq' hLs hLh.1 hLh.2.1 hLfree hq₁.1 hq₁_side
      unfold Pocket.base at hb; rwa [hq₁_side] at hb
  have htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half := N3_2.ae_trace hk.1 (N3_2.ordered_adj aL aR)
  have hgood := N3_2.good_adjacent hk haL haR
  have hbet : p.redraw k S = inChart (incident S.1 1).chart μ := by
    change betweenLaw S.1 S.2 μ = _
    rw [hS2]
    exact betweenLaw_eq_inChart hLh.1 hLh.2.1 hBet (ChartChoice.adjLaw_dil hk.1 aL aR) htr
  rw [hbet]
  unfold inChart
  refine Measure.map_congr ?_
  filter_upwards [hgood] with c hc
  exact N3_2.joinRight_eq hq₁ hc.2

/-- Explicit `AEMeasurable` for `p.redraw k` on right-only shields `(alongRay .left, S_R)`. -/
theorem aemeasurable_redraw_oneWall_right {p : Profile} {k : ℝ} (hk : ordinary k)
    (hp : p.valid) {ν : Measure Shields}
    (hsafe : ∀ᵐ S ∂ν, S.1 = alongRay .left ∧ S.2.Simple ∧ halfChord S.2 ∧
      Disjoint S.2.realTrace Side.left.ray) :
    AEMeasurable (p.redraw k) ν := by
  let aL := p.redrawWeight k .left
  let aR := p.redrawWeight k .right
  have haL : -2 < aL := by
    dsimp only [aL, Profile.redrawWeight]
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 (fun hnone => h (Or.inl hnone))
  have haR : -2 < aR := by
    dsimp only [aR, Profile.redrawWeight]
    split_ifs with h
    · unfold avoid; linarith [hk.1]
    · exact hp.2 (fun hnone => h (Or.inl hnone))
  let μ : Measure Curve := adjLaw k aL aR
  haveI : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj aL aR)
  have hm : Measurable (fun S : Shields => μ.map (fun c => joinLeft (S.2, c))) :=
    measurable_map_kernel μ (measurable_joinLeft.comp (measurable_fst.snd.prodMk measurable_snd))
  refine hm.aemeasurable.congr ?_
  filter_upwards [hsafe] with S ⟨hS1, hRs, hRh, hRfree⟩
  have hFR : FreeLeft S.2 := ⟨hRs, hRh, hRfree⟩
  have hq₂ := hFR.spec
  have hBet : IsBetween (alongRay .left) S.2 (onSphere (incident S.2 (-1)).dom) (incident S.2 (-1)).chart := by
    have hfl := hFR.first_last
    have hsc := hq₂.1.2.2.2.2.1
    rw [hfl.1, hfl.2] at hsc
    have hsc' : StripChart (incident S.2 (-1)).chart (onSphere (incident S.2 (-1)).dom) (pt 0) pole := by
      rwa [show S.2.run 0 = pt 0 from hRh.1, show S.2.run 1 = pole from hRh.2.1] at hsc
    refine ⟨by show StripChart _ _ (alongRay .left).start (alongRay .left).finish; rw [alongRay_start .left, alongRay_finish .left]; exact hsc',
      hRh.1.trans (alongRay_start .left).symm, hRh.2.1.trans (alongRay_finish .left).symm, ?_, ?_⟩
    · rw [alongRay_openTrace]
      have hb := hFR.incident_base.2
      unfold Pocket.base at hb; rwa [hFR.side_eq] at hb
    · exact hFR.bank_right
  have htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half := N3_2.ae_trace hk.1 (N3_2.ordered_adj aL aR)
  have hgood := N3_2.good_adjacent hk haL haR
  have hbet : p.redraw k S = inChart (incident S.2 (-1)).chart μ := by
    change betweenLaw S.1 S.2 μ = _
    rw [hS1]
    exact betweenLaw_eq_inChart (alongRay_start .left) (alongRay_finish .left)
      hBet (ChartChoice.adjLaw_dil hk.1 aL aR) htr
  rw [hbet]
  unfold inChart
  refine Measure.map_congr ?_
  filter_upwards [hgood] with c hc
  exact joinLeft_eq hq₂ hc.2.2.2

end IGBlueprint.Lib.N7_4

