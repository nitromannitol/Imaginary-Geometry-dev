import IGBlueprint.Lib.N25_1FinLim

/-!
# Node 25.1: the residual field of the germ, concretely

`res F A φ n` is the pairing carried by the complement of the `n`-th grid neighbourhood of the
wall. `exists_residual`: these converge to a linear family `N φ` which is conditionally centred
Gaussian given the germ, with the Green variance of the unseen set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric N22_1Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {b : Background} {h : Ω → Fld b.U} {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E}
  {A : Ω → Window}

/-- The part of the pairing read off the `n`-th neighbourhood of the wall. -/
def res (F : Fd b P h r) (A : Ω → Window) (φ : TestC) (n : ℕ) (x : Ω) : ℝ :=
  F.iso.L (rv (out b.U (A x) n) φ) x

/-- Regular unseen sets. -/
structure Reg (b : Background) (P : Measure Ω) (A : Ω → Window) : Prop where
  le : ∀ᵐ x ∂P, A x ≤ b.U
  adm : ∀ᵐ x ∂P, ZBAdmissible (A x)

theorem adm_out {V : Window} (hV : ZBAdmissible V) (n : ℕ) : ZBAdmissible (out b.U V n) :=
  InteractingSLE.GFF.zbAdmissible_mono (out_le b.U V n) hV

variable [IsProbabilityMeasure P]

theorem cg_res (F : Fd b P h r) (sv : Srv b P h Z A) (φ : TestC) (n : ℕ) :
    CG P (germ b P h Z A) (res F A φ n) fun x => ‖rv (out b.U (A x) n) φ‖ ^ 2 :=
  cg_count F sv (κ := fun x => pk (b.wall (A x)) n) (known_pk_germ sv.red n)
    (fun D => rv (offc b.U n D.1) φ) n (ae_of_all _ fun x => rv_mem (out b.U (A x) n) φ)

theorem cg_res_sub (F : Fd b P h r) (sv : Srv b P h Z A) (hr : Reg b P A) (φ : TestC) {n m : ℕ}
    (hnm : n ≤ m) : CG P (germ b P h Z A) (fun x => res F A φ m x - res F A φ n x) fun x =>
      ‖rv (out b.U (A x) m) φ‖ ^ 2 - ‖rv (out b.U (A x) n) φ‖ ^ 2 := by
  have h1 := cg_count F sv (κ := fun x => (pk (b.wall (A x)) n, pk (b.wall (A x)) m))
    (fun i => by
      refine known_congr (ae_of_all _ fun x => ?_)
        (known_inter (known_pk_germ sv.red n i.1) (known_pk_germ sv.red m i.2))
      exact Prod.ext_iff)
    (fun i => rv (offc b.U m i.2.1) φ - rv (offc b.U n i.1.1) φ) m
    (ae_of_all _ fun x => sub_mem (rv_mem (out b.U (A x) m) φ)
      (rg_mono (out_mono b.U (A x) hnm) (rv_mem (out b.U (A x) n) φ)))
  refine h1.congr ?_ ?_
  · have h2 : ∀ᵐ x ∂P, ∀ i : Fam × Fam,
        F.iso.L (rv (offc b.U m i.2.1) φ - rv (offc b.U n i.1.1) φ) x =
          F.iso.L (rv (offc b.U m i.2.1) φ) x - F.iso.L (rv (offc b.U n i.1.1) φ) x :=
      ae_all_iff.2 fun i => by rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [h2] with x hx
    exact hx (pk (b.wall (A x)) n, pk (b.wall (A x)) m)
  · filter_upwards [hr.adm] with x hx
    exact norm_rv_sub_sq (out_mono b.U (A x) hnm) (adm_out hx m) φ

omit [IsProbabilityMeasure P] in
theorem tendsto_var (hr : Reg b P A) (φ : TestC) : ∀ᵐ x ∂P,
    Tendsto (fun n => ‖rv (out b.U (A x) n) φ‖ ^ 2) atTop (𝓝 (greenCov (points (A x)) φ φ)) := by
  filter_upwards [hr.le, hr.adm] with x h1 h2
  have h3 := (tendsto_rv (out_mono b.U (A x)) (out_le b.U (A x)) (out_sup h1) h2 φ).norm.pow 2
  rwa [norm_rv_sq h2] at h3

omit [IsProbabilityMeasure P] in
theorem mono_var (hr : Reg b P A) (φ : TestC) : ∀ᵐ x ∂P,
    Monotone fun n => ‖rv (out b.U (A x) n) φ‖ ^ 2 := by
  filter_upwards [hr.adm] with x h2 n m hnm
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_rv_le (out_mono b.U (A x) hnm) (adm_out h2 m) φ) 2

omit [IsProbabilityMeasure P] in
theorem res_lin (F : Fd b P h r) (hr : Reg b P A) (c : ℝ) (φ ψ : TestC) (n : ℕ) :
    ∀ᵐ x ∂P, res F A (c • φ + ψ) n x = c * res F A φ n x + res F A ψ n x := by
  have h1 : ∀ᵐ x ∂P, ∀ D : Fam, F.iso.L (c • rv (offc b.U n D.1) φ + rv (offc b.U n D.1) ψ) x =
      c * F.iso.L (rv (offc b.U n D.1) φ) x + F.iso.L (rv (offc b.U n D.1) ψ) x := by
    refine ae_all_iff.2 fun D => ?_
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c • F.iso.L (rv (offc b.U n D.1) φ))
      (F.iso.L (rv (offc b.U n D.1) ψ)), Lp.coeFn_smul c (F.iso.L (rv (offc b.U n D.1) φ))]
      with x h2 h3
    rw [h2, Pi.add_apply, h3]; rfl
  filter_upwards [h1, hr.adm] with x h2 h3
  have h4 := h2 (pk (b.wall (A x)) n)
  show F.iso.L (rv (out b.U (A x) n) (c • φ + ψ)) x = _
  rw [rv_add (adm_out h3 n), rv_smul (adm_out h3 n)]
  exact h4

/-- What the residual field satisfies. -/
structure Resid (F : Fd b P h r) (Z : Ω → E) (A : Ω → Window) (N : TestC → Ω → ℝ) : Prop where
  cg : ∀ φ, CG P (germ b P h Z A) (N φ) fun x => greenCov (points (A x)) φ φ
  diff : ∀ φ n, CG P (germ b P h Z A) (fun x => N φ x - res F A φ n x) fun x =>
    greenCov (points (A x)) φ φ - ‖rv (out b.U (A x) n) φ‖ ^ 2
  lin : ∀ (c : ℝ) φ ψ, ∀ᵐ x ∂P, N (c • φ + ψ) x = c * N φ x + N ψ x

/-- **The residual field.** -/
theorem exists_residual (F : Fd b P h r) (sv : Srv b P h Z A) (hr : Reg b P A) :
    ∃ N : TestC → Ω → ℝ, Resid F Z A N := by
  have hG : germ b P h Z A ≤ mΩ := germ_le
  choose N hN hNd using fun φ => CG.exists_limit hG (cg_res F sv φ)
    (fun n m hnm => cg_res_sub F sv hr φ hnm) (tendsto_var hr φ) (mono_var hr φ)
  refine ⟨N, hN, hNd, fun c φ ψ => ?_⟩
  have ht : ∀ φ : TestC, ∀ᵐ x ∂P, Tendsto (fun n => greenCov (points (A x)) φ φ -
      ‖rv (out b.U (A x) n) φ‖ ^ 2) atTop (𝓝 0) := fun φ => by
    filter_upwards [tendsto_var hr φ] with x hx
    simpa using (tendsto_const_nhds (x := greenCov (points (A x)) φ φ)).sub hx
  obtain ⟨k, -, hk⟩ := CG.common hG (ι := Fin 3)
    (R := fun i n x => N (![φ, ψ, c • φ + ψ] i) x - res F A (![φ, ψ, c • φ + ψ] i) n x)
    (fun i n => hNd _ n) fun i => ht _
  filter_upwards [hk, ae_all_iff.2 fun n => res_lin F hr c φ ψ n] with x h1 h2
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  have h6 : Tendsto (fun j => c * (N φ x - res F A φ (k j) x) + (N ψ x - res F A ψ (k j) x) -
      (N (c • φ + ψ) x - res F A (c • φ + ψ) (k j) x)) atTop (𝓝 (c * 0 + 0 - 0)) :=
    ((h3.const_mul c).add h4).sub h5
  have h7 : ∀ j, c * (N φ x - res F A φ (k j) x) + (N ψ x - res F A ψ (k j) x) -
      (N (c • φ + ψ) x - res F A (c • φ + ψ) (k j) x) = c * N φ x + N ψ x - N (c • φ + ψ) x :=
    fun j => by rw [h2]; ring
  simp only [h7] at h6
  have h8 := tendsto_nhds_unique tendsto_const_nhds h6
  linarith

omit [IsProbabilityMeasure P] in
theorem Resid.add {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N) (φ ψ : TestC) :
    ∀ᵐ x ∂P, N (φ + ψ) x = N φ x + N ψ x := by
  have h1 := hN.lin 1 φ ψ
  rw [one_smul] at h1
  exact h1.mono fun x hx => by rw [hx, one_mul]

theorem Resid.smul {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N) (c : ℝ) (φ : TestC) :
    ∀ᵐ x ∂P, N (c • φ) x = c * N φ x := by
  have h0 := hN.add 0 0
  have h1 := hN.lin c φ 0
  rw [add_zero] at h0 h1
  filter_upwards [h0, h1] with x h2 h3
  rw [h3]; linarith

/-- The remainders tend to zero along a subsequence. -/
theorem Resid.tendsto {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N) (hr : Reg b P A)
    (φ : TestC) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂P, Tendsto (fun j => res F A φ (k j) x) atTop (𝓝 (N φ x)) := by
  obtain ⟨k, hk, h1⟩ := CG.subseq_zero germ_le (hN.diff φ) (by
    filter_upwards [tendsto_var hr φ] with x hx
    simpa using (tendsto_const_nhds (x := greenCov (points (A x)) φ φ)).sub hx)
  refine ⟨k, hk, h1.mono fun x hx => ?_⟩
  simpa using (tendsto_const_nhds (x := N φ x)).sub hx

end IGBlueprint.Lib.N25_1Fin
