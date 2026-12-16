import IGBlueprint.Lib.N20_2ColB

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate InnerProductSpace

/-! # Lemma force: the collar

IG.tex 8722-8727 (deterministic half). If the clock bound `c ≤ s_r e^{E A_r}` holds on the
window, `0 < E < 1`, then every trajectory started within `(1 - E)/4 · c` of the force point
stays within `(1 - E)/4 · s_r` of it (`ColHyp.collar`): `‖η‖² e^{2 E A}` is antitone while the
trajectory is in the collar (`N20_2Col.contraction`), and a first exit is impossible. A start
in the disk stays in the disk (`ColHyp.norm_lt_one`): `(1 - ‖y‖²)` solves a linear equation.
The result is a disk solution (`ColHyp.exists_diskSol`). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

theorem re_radQ (ξ : ℂ) : (radQ ξ).re = (1 - ‖ξ‖ ^ 2) / ‖1 - ξ‖ ^ 2 := by
  unfold radQ
  rw [Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.sub_re,
    Complex.add_im, Complex.one_im, Complex.sub_im]
  ring

/-- A function with zero derivative on the interior is constant. -/
theorem eq_of_deriv_zero {ψ : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn ψ (Icc 0 T))
    (hd : ∀ r ∈ Ioo 0 T, HasDerivWithinAt ψ 0 (Ioo 0 T) r) {r : ℝ} (hr : r ∈ Icc 0 T) :
    ψ r = ψ 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hr.1.trans hr.2⟩
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc
    (by rw [interior_Icc]; exact hd) (fun _ _ => le_rfl)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hc
    (by rw [interior_Icc]; exact hd) (fun _ _ => le_rfl)
  exact le_antisymm (ha h0 hr hr.1) (hm h0 hr hr.1)

namespace ColHyp

variable {W : Angle} {v : ℝ → ℝ} {T : ℝ} (hC : ColHyp W v T)
include hC

theorem hasDerivWithinAt_cis {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => cis (v u)) (radF (W r.toNNReal) (cis (v r))) (Icc 0 T) r :=
  cis_flow_hasDerivWithinAt (hC.hv r hr) (ne_of_gt (hC.hs r hr))

theorem continuousOn_cis : ContinuousOn (fun u => cis (v u)) (Icc 0 T) :=
  fun r hr => (hC.hasDerivWithinAt_cis hr).continuousWithinAt

/-- **The collar.** -/
theorem collar {E c : ℝ} (hE0 : 0 < E) (hE1 : E < 1) {A : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ r ∈ Icc 0 T, HasDerivWithinAt A (1 / (2 * sg W v r ^ 2)) (Icc 0 T) r)
    (hc : ∀ r ∈ Icc 0 T, c ≤ sg W v r * Real.exp (E * A r))
    {α : ℝ → ℂ} (hα : ∀ r ∈ Icc 0 T, HasDerivWithinAt α (fc W v r (α r)) (Icc 0 T) r)
    (h0 : ‖α 0 - cis (v 0)‖ < (1 - E) / 4 * c) :
    ∀ r ∈ Icc 0 T, ‖α r - cis (v r)‖ < (1 - E) / 4 * sg W v r := by
  have hk : 0 < (1 - E) / 4 := by linarith
  have hη : ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun u => α u - cis (v u))
      (fc W v r (α r) - radF (W r.toNNReal) (cis (v r))) (Icc 0 T) r :=
    fun r hr => (hα r hr).sub (hC.hasDerivWithinAt_cis hr)
  have hηc : ContinuousOn (fun u => α u - cis (v u)) (Icc 0 T) :=
    fun r hr => (hη r hr).continuousWithinAt
  have hAc : ContinuousOn A (Icc 0 T) := fun r hr => (hA r hr).continuousWithinAt
  have hg : ContinuousOn (fun u => ‖α u - cis (v u)‖ - (1 - E) / 4 * sg W v u) (Icc 0 T) :=
    hηc.norm.sub (hC.continuousOn_sg.const_smul ((1 - E) / 4))
  by_contra hne
  push Not at hne
  obtain ⟨r₀, hr₀, hr₀'⟩ := hne
  set S := Icc 0 T ∩ (fun u => ‖α u - cis (v u)‖ - (1 - E) / 4 * sg W v u) ⁻¹' Ici 0 with hS
  have hSc : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSb : BddBelow S := ⟨0, fun r hr => hr.1.1⟩
  have hr₀S : r₀ ∈ S := ⟨hr₀, by simp only [mem_preimage, mem_Ici]; linarith⟩
  have hmem := hSc.csInf_mem ⟨r₀, hr₀S⟩ hSb
  set t := sInf S with ht
  have htT : t ∈ Icc 0 T := hmem.1
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT.2
  have hlow : ∀ r ∈ Ico 0 t, ‖α r - cis (v r)‖ < (1 - E) / 4 * sg W v r := by
    intro r hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.le.trans htT.2⟩
    by_contra hc'
    push Not at hc'
    exact absurd (csInf_le hSb ⟨hrT, by simp only [mem_preimage, mem_Ici]; linarith⟩)
      (not_le.2 hr.2)
  -- the antitone quantity
  set φ := fun u => ‖α u - cis (v u)‖ ^ 2 * Real.exp (2 * E * A u) with hφ
  have hanti : AntitoneOn φ (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      ((hηc.norm.pow 2).mul ((hAc.const_smul (2 * E)).rexp) |>.mono hsub)
    · intro r hr
      rw [interior_Icc] at hr ⊢
      have hrT : r ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hr)
      exact (((hη r hrT).norm_sq).mul (((hA r hrT).const_mul (2 * E)).exp)).mono
        (Ioo_subset_Icc_self.trans hsub)
    · intro r hr
      rw [interior_Icc] at hr
      have hrT : r ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hr)
      have hlr := hlow r ⟨hr.1.le, hr.2⟩
      have hs := hC.hs r hrT
      have hsg : sg W v r = Real.sin ((v r - W r.toNNReal) / 2) := rfl
      have hcl : clampP W v r (α r) = α r := clampP_eq (by
        have : (1 - E) / 4 * sg W v r ≤ sg W v r / 4 := by nlinarith
        linarith)
      have hfc : fc W v r (α r) = radF (W r.toNNReal) (α r) := by
        unfold fc; rw [hcl]; rfl
      rw [hfc]
      have hcon := contraction (w := W r.toNNReal) (v := v r) (h := (1 - E) / 2)
        (by linarith) (by linarith) hs (ζ := α r) (by
          rw [← hsg]; nlinarith)
      rw [← hsg] at hcon
      rw [Complex.inner]
      have hs2 : 0 < sg W v r ^ 2 := by rw [hsg]; positivity
      have hex := Real.exp_pos (2 * E * A r)
      have hn := sq_nonneg ‖α r - cis (v r)‖
      have key : 2 * ((radF (↑(W r.toNNReal)) (α r) - radF (↑(W r.toNNReal)) (cis (v r))) *
          conj (α r - cis (v r))).re + ‖α r - cis (v r)‖ ^ 2 * (2 * E * (1 / (2 * sg W v r ^ 2)))
          ≤ 0 := by
        have e : ‖α r - cis (v r)‖ ^ 2 * (2 * E * (1 / (2 * sg W v r ^ 2))) =
            E * ‖α r - cis (v r)‖ ^ 2 / sg W v r ^ 2 := by field_simp
        rw [e]
        have : -(1 - (1 - E) / 2) * ‖α r - cis (v r)‖ ^ 2 / sg W v r ^ 2 +
            E * ‖α r - cis (v r)‖ ^ 2 / sg W v r ^ 2 =
            -((1 - E) / 2 * ‖α r - cis (v r)‖ ^ 2 / sg W v r ^ 2) := by ring
        have h3 : 0 ≤ (1 - E) / 2 * ‖α r - cis (v r)‖ ^ 2 / sg W v r ^ 2 := by positivity
        linarith
      have := mul_nonpos_of_nonpos_of_nonneg key hex.le
      nlinarith [this]
  have hφt := hanti ⟨le_rfl, htT.1⟩ ⟨htT.1, le_rfl⟩ htT.1
  simp only [hφ, hA0, mul_zero, Real.exp_zero, mul_one] at hφt
  have htS := hmem.2
  simp only [mem_preimage, mem_Ici] at htS
  have hct := hc t htT
  have hex := Real.exp_pos (E * A t)
  have h1 : ‖α 0 - cis (v 0)‖ < ‖α t - cis (v t)‖ * Real.exp (E * A t) := by
    calc ‖α 0 - cis (v 0)‖ < (1 - E) / 4 * c := h0
      _ ≤ (1 - E) / 4 * (sg W v t * Real.exp (E * A t)) := by gcongr
      _ ≤ ‖α t - cis (v t)‖ * Real.exp (E * A t) := by
          rw [← mul_assoc]; gcongr; linarith
  have h2 : Real.exp (2 * E * A t) = Real.exp (E * A t) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2] at hφt
  have := mul_self_lt_mul_self (norm_nonneg _) h1
  nlinarith

/-- **The disk is kept.** -/
theorem norm_lt_one {E c : ℝ} (hE0 : 0 < E) (hE1 : E < 1) {A : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ r ∈ Icc 0 T, HasDerivWithinAt A (1 / (2 * sg W v r ^ 2)) (Icc 0 T) r)
    (hc : ∀ r ∈ Icc 0 T, c ≤ sg W v r * Real.exp (E * A r))
    {α : ℝ → ℂ} (hα : ∀ r ∈ Icc 0 T, HasDerivWithinAt α (fc W v r (α r)) (Icc 0 T) r)
    (h0 : ‖α 0 - cis (v 0)‖ < (1 - E) / 4 * c) (h1 : ‖α 0‖ < 1) :
    ∀ r ∈ Icc 0 T, ‖α r‖ < 1 ∧
      HasDerivWithinAt α (radF (W r.toNNReal) (α r)) (Icc 0 T) r := by
  have hcol := hC.collar hE0 hE1 hA0 hA hc hα h0
  obtain ⟨m, hm0, hm⟩ := hC.exists_min
  have hcl : ∀ r ∈ Icc 0 T, clampP W v r (α r) = α r := fun r hr => clampP_eq (by
    have := hcol r hr
    have hs := (hC.hs r hr).le
    have : (1 - E) / 4 * sg W v r ≤ sg W v r / 4 := by unfold sg at *; nlinarith
    linarith)
  have hder : ∀ r ∈ Icc 0 T, HasDerivWithinAt α (radF (W r.toNNReal) (α r)) (Icc 0 T) r := by
    intro r hr
    have := hα r hr
    unfold fc at this
    rwa [hcl r hr] at this
  have hfar : ∀ r ∈ Icc 0 T, 3 / 2 * m ≤ ‖1 - α r * cis (-W r.toNNReal)‖ := by
    intro r hr
    have := hC.far hm hr (α r)
    rwa [hcl r hr] at this
  have hαc : ContinuousOn α (Icc 0 T) := fun r hr => (hα r hr).continuousWithinAt
  have hcw : ContinuousOn (fun r : ℝ => cis (-W r.toNNReal)) (Icc 0 T) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hC.hW.neg).mul continuousOn_const)
  set k : ℝ → ℝ := fun r => 2 * ‖α r‖ ^ 2 / ‖1 - α r * cis (-W r.toNNReal)‖ ^ 2 with hkdef
  have hkc : ContinuousOn k (Icc 0 T) := by
    refine ((hαc.norm.pow 2).const_smul (2 : ℝ)).div
      ((continuousOn_const.sub (hαc.mul hcw)).norm.pow 2) fun r hr => ?_
    have := hfar r hr
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by positivity) this))
  set pr : ℝ → ℝ := fun r => (projIcc 0 T hC.hT r : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hke : Continuous (k ∘ pr) :=
    hkc.comp_continuous hprc (fun r => (projIcc 0 T hC.hT r).2)
  set B : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, (k ∘ pr) u with hB
  have hBd : ∀ r ∈ Icc 0 T, HasDerivAt B (k r) r := by
    intro r hr
    have := intervalIntegral.integral_hasDerivAt_right (hke.intervalIntegrable 0 r)
      (hke.stronglyMeasurableAtFilter _ _) hke.continuousAt
    simp only [Function.comp, hpr, projIcc_of_mem hC.hT hr] at this
    exact this
  have hBc : ContinuousOn B (Icc 0 T) := fun r hr => (hBd r hr).continuousAt.continuousWithinAt
  set ψ : ℝ → ℝ := fun r => (1 - ‖α r‖ ^ 2) * Real.exp (B r) with hψ
  have hψd : ∀ r ∈ Ioo 0 T, HasDerivWithinAt ψ 0 (Ioo 0 T) r := by
    intro r hr
    have hrT := Ioo_subset_Icc_self hr
    have h := ((((hder r hrT).norm_sq).const_sub 1).mul
      ((hBd r hrT).hasDerivWithinAt.exp)).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := T))
    refine h.congr_deriv ?_
    rw [Complex.inner]
    unfold radF
    rw [mul_right_comm, Complex.mul_conj, Complex.re_ofReal_mul, re_radQ, norm_mul, norm_cis,
      mul_one, Complex.normSq_eq_norm_sq]
    have := hfar r hrT
    have hd : 0 < ‖1 - α r * cis (-W r.toNNReal)‖ ^ 2 :=
      pow_pos (lt_of_lt_of_le (by positivity) this) 2
    simp only [hkdef]
    field_simp
    ring
  have hψc : ContinuousOn ψ (Icc 0 T) := (continuousOn_const.sub (hαc.norm.pow 2)).mul hBc.rexp
  intro r hr
  refine ⟨?_, hder r hr⟩
  have he := eq_of_deriv_zero hψc hψd hr
  have hψ0 : 0 < ψ 0 := by
    simp only [hψ]
    have : ‖α 0‖ ^ 2 < 1 := by nlinarith [norm_nonneg (α 0)]
    exact mul_pos (by linarith) (Real.exp_pos _)
  rw [← he] at hψ0
  simp only [hψ] at hψ0
  have hpos : 0 < 1 - ‖α r‖ ^ 2 := pos_of_mul_pos_left hψ0 (Real.exp_pos _).le
  nlinarith [norm_nonneg (α r)]

/-- **The collar flow is a disk solution.** -/
theorem exists_diskSol {t : ℝ≥0} (hC' : T = t) {E c : ℝ} (hE0 : 0 < E) (hE1 : E < 1)
    {A : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ r ∈ Icc 0 T, HasDerivWithinAt A (1 / (2 * sg W v r ^ 2)) (Icc 0 T) r)
    (hc : ∀ r ∈ Icc 0 T, c ≤ sg W v r * Real.exp (E * A r))
    {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z - cis (v 0)‖ < (1 - E) / 4 * c) :
    ∃ y, DiskSol W t z y ∧ ∀ r ∈ Icc 0 T, ‖y r - cis (v r)‖ < (1 - E) / 4 * sg W v r := by
  obtain ⟨α, hα0, hα⟩ := hC.exists_sol z
  have hz0 : ‖α 0 - cis (v 0)‖ < (1 - E) / 4 * c := by rw [hα0]; exact hz'
  have hn := hC.norm_lt_one hE0 hE1 hA0 hA hc hα hz0 (by rw [hα0]; exact hz)
  subst hC'
  refine ⟨α, ⟨hα0, fun r hr => mem_ball_zero_iff.2 (hn r hr).1, fun r hr => (hn r hr).2⟩,
    hC.collar hE0 hE1 hA0 hA hc hα hz0⟩

end ColHyp

end IGBlueprint.Lib.N20_2
