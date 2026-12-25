import MoT.S03F1B
import MoT.S03A5A

/-!
# A12, part A: the rooted formula from the shift by one test (abstract)

No approximants. `law_ext_exp`: a finite law on fields with finite exponential moments is given by them. `core`: `M h` is a random measure
on `X` with mean `ρ`. If the density `exp (h, φ)` shifts `h` by `s φ` (Cameron and Martin), and this shift multiplies `M` by
`exp (lam (k x, φ))` (Weyl), then under `μ(dh) M_h(dx)` the field, given `x`, is `h + lam k x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A12

open MoT.S03F1 MoT.S03A5

variable {U : Window}

theorem ex_pos_fld (φ : Test U) : Measurable fun g : Fld U => ex (g φ) := measurable_ex.comp (measurable_eval φ)

/-- Exponential moments of all pairings, if finite, determine a finite measure on fields. -/
theorem law_ext_exp {α β : Measure (Fld U)} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : ∀ φ : Test U, ∫⁻ g, ex (g φ) ∂α = ∫⁻ g, ex (g φ) ∂β) (hf : ∀ φ : Test U, ∫⁻ g, ex (g φ) ∂α < ⊤) : α = β := by
  refine fld_law_ext fun φ => ?_
  let X : Fld U → ℝ := fun g => g φ
  have hX : Measurable X := measurable_eval φ
  have e : ∀ (ν : Measure (Fld U)) (t : ℝ), ∫⁻ g, ENNReal.ofReal (Real.exp (t * X g)) ∂ν = ∫⁻ g, ex (g (t • φ)) ∂ν := fun ν t => by
    refine lintegral_congr fun g => ?_
    simp only [ex, X, map_smul, smul_eq_mul]
  have hi : ∀ t, Integrable (fun g => Real.exp (t * X g)) α := fun t => by
    refine ⟨(Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le), e]
    exact hf _
  have hm : mgf X α = mgf X β := by
    funext t
    unfold mgf
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable, e, e, h]
  have h0 : α = 0 ↔ β = 0 := by
    have := h 0
    simp only [map_zero, ex_zero, lintegral_const, one_mul] at this
    rw [← Measure.measure_univ_eq_zero, this, Measure.measure_univ_eq_zero]
  have hs : integrableExpSet X α = univ := eq_univ_of_forall hi
  have h1 := eqOn_complexMGF_of_mgf' hm h0 (x := Complex.I) (by rw [hs]; simp)
  unfold complexMGF at h1
  have e2 : ∀ g : Fld U, Complex.exp (Complex.I * (X g : ℂ)) = cis (g φ) := fun g => by rw [cis_eq, mul_comm]
  simpa only [e2] using h1

variable {X : Type} [MeasurableSpace X]

/-- A measurable random measure which is finite on the pieces `D n` of a partition of `T` agrees with an s-finite kernel. -/
theorem exists_kernel {μ : Measure (Fld U)} {M : Fld U → Measure X} (hM : Measurable M) {T : Set X} {D : ℕ → Set X}
    (hD : ∀ n, MeasurableSet (D n)) (hd : Pairwise (Function.onFun Disjoint D)) (hT : ⋃ n, D n = T)
    (h0 : ∀ᵐ h ∂μ, M h Tᶜ = 0) (hf : ∀ n, ∀ᵐ h ∂μ, M h (D n) < ⊤) :
    ∃ κ : Kernel (Fld U) X, IsSFiniteKernel κ ∧ ∀ᵐ h ∂μ, κ h = M h := by
  let κ₀ : Kernel (Fld U) X := ⟨M, hM⟩
  let A : ℕ × ℕ → Set (Fld U) := fun p => {h | M h (D p.1) ∈ Ico (p.2 : ℝ≥0∞) (p.2 + 1)}
  have hA : ∀ p, MeasurableSet (A p) := fun p => (Measure.measurable_coe (hD p.1)).comp hM measurableSet_Ico
  let κ₁ : ℕ × ℕ → Kernel (Fld U) X := fun p => Kernel.piecewise (hA p) (κ₀.restrict (hD p.1)) 0
  have hκ : ∀ p, IsFiniteKernel (κ₁ p) := fun p => by
    refine ⟨⟨p.2 + 1, by finiteness, fun h => ?_⟩⟩
    simp only [κ₁, Kernel.piecewise_apply]
    split_ifs with hh
    · rw [Kernel.restrict_apply, Measure.restrict_apply_univ]; exact hh.2.le
    · simp
  refine ⟨Kernel.sum κ₁, Kernel.isSFiniteKernel_sum, ?_⟩
  filter_upwards [h0, ae_all_iff.2 hf] with h h0 hf
  ext s hs
  have hTm : MeasurableSet T := hT ▸ MeasurableSet.iUnion hD
  rw [Kernel.sum_apply' _ _ hs, ENNReal.tsum_prod']
  have e1 : ∀ n, ∑' j, κ₁ (n, j) h s = M h (s ∩ D n) := fun n => by
    set c := M h (D n) with hc
    have hcf : c ≠ ⊤ := (hf n).ne
    have key : ∀ j : ℕ, h ∈ A (n, j) ↔ j = ⌊c.toNNReal⌋₊ := fun j => by
      show c ∈ Ico (j : ℝ≥0∞) (j + 1) ↔ _
      rw [eq_comm, Nat.floor_eq_iff (zero_le)]
      conv_lhs => rw [← ENNReal.coe_toNNReal hcf]
      rw [mem_Ico]
      norm_cast
    rw [tsum_eq_single ⌊c.toNNReal⌋₊]
    · simp only [κ₁, Kernel.piecewise_apply, ite_eq_left ((key _).2 rfl)]
      rw [Kernel.restrict_apply, Measure.restrict_apply hs]; rfl
    · intro j hj
      simp only [κ₁, Kernel.piecewise_apply, ite_eq_right (fun hh => hj ((key j).1 hh))]
      simp
  simp only [e1]
  rw [← measure_iUnion (fun a b hab => (hd hab).mono inter_subset_right inter_subset_right) fun n => hs.inter (hD n),
    ← inter_iUnion, hT]
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc M h s ≤ M h (s ∩ T ∪ Tᶜ) := measure_mono fun x hx => by
        by_cases h : x ∈ T
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
    _ ≤ M h (s ∩ T) + M h Tᶜ := measure_union_le _ _
    _ = M h (s ∩ T) := by rw [h0, add_zero]

/-- What the rooted formula needs of the random measure `M` with mean `ρ dv` on `T`, the shifts `s φ` and the insertions `k x`. -/
structure Rooted (μ : Measure (Fld U)) (v : Measure X) (M : Fld U → Measure X) (T : Set X) (ρ : X → ℝ≥0∞) (lam : ℝ)
    (k : X → Fld U) (s : Test U → Fld U) : Prop where
  meas : Measurable M
  measT : MeasurableSet T
  measρ : Measurable ρ
  meask : Measurable k
  off : ∀ᵐ h ∂μ, M h Tᶜ = 0
  mean : ∀ B ⊆ T, MeasurableSet B → ∫⁻ h, M h B ∂μ = ∫⁻ x in B, ρ x ∂v
  cover : ∃ B : ℕ → Set X, (∀ n, MeasurableSet (B n)) ∧ ⋃ n, B n = T ∧ (∀ n, ∫⁻ x in B n, ρ x ∂v < ⊤) ∧
    ∀ n (φ : Test U), ∃ C, ∀ x ∈ B n, |k x φ| ≤ C
  tilt : ∀ φ : Test U, ∃ c : ℝ, ∀ G : Fld U → ℝ≥0∞, Measurable G →
    ∫⁻ h, ex (h φ) * G h ∂μ = ex c * ∫⁻ h, G (h + s φ) ∂μ
  weyl : ∀ φ : Test U, ∀ᵐ h ∂μ, M (h + s φ) = (M h).withDensity fun x => ex (lam * k x φ)

namespace Rooted

variable {μ : Measure (Fld U)} [IsProbabilityMeasure μ] {v : Measure X} [SFinite v] {M : Fld U → Measure X} {T : Set X}
  {ρ : X → ℝ≥0∞} {lam : ℝ} {k : X → Fld U} {s : Test U → Fld U}

theorem measurable_shift (H : Rooted μ v M T ρ lam k s) : Measurable fun p : Fld U × X => p.1 + lam • k p.2 :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    ((measurable_eval φ).comp measurable_fst).add
      ((((measurable_eval φ).comp H.meask).comp measurable_snd).const_mul lam)

theorem measurable_ev (H : Rooted μ v M T ρ lam k s) (φ : Test U) : Measurable fun x => k x φ := (measurable_eval φ).comp H.meask

/-- The mean for functions. -/
theorem mean_fun (H : Rooted μ v M T ρ lam k s) {B : Set X} (hB : MeasurableSet B) (hBT : B ⊆ T) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, ∫⁻ x in B, f x ∂M h ∂μ = ∫⁻ x in B, ρ x * f x ∂v := by
  have hr : Measurable fun h => (M h).restrict B := by
    refine Measure.measurable_of_measurable_coe _ fun C hC => ?_
    simp only [Measure.restrict_apply hC]
    exact (Measure.measurable_coe (hC.inter hB)).comp H.meas
  rw [← Measure.lintegral_bind hr.aemeasurable hf.aemeasurable]
  have : μ.bind (fun h => (M h).restrict B) = (v.restrict B).withDensity ρ := by
    ext C hC
    rw [Measure.bind_apply hC hr.aemeasurable, withDensity_apply _ hC, Measure.restrict_restrict hC]
    simp only [Measure.restrict_apply hC]
    exact H.mean _ (inter_subset_right.trans hBT) (hC.inter hB)
  rw [this, lintegral_withDensity_eq_lintegral_mul _ H.measρ hf]
  rfl

/-- The two sides on `A × B`, `B` in a bounded piece. -/
theorem slice (H : Rooted μ v M T ρ lam k s) {B : Set X} (hB : MeasurableSet B) (hBT : B ⊆ T) (hfin : ∫⁻ x in B, ρ x ∂v < ⊤)
    (hb : ∀ φ : Test U, ∃ C, ∀ x ∈ B, |k x φ| ≤ C) :
    μ.withDensity (fun h => M h B) =
      (μ.prod ((v.restrict B).withDensity ρ)).map fun p : Fld U × X => p.1 + lam • k p.2 := by
  have hMB : Measurable fun h => M h B := (Measure.measurable_coe hB).comp H.meas
  have f1 : IsFiniteMeasure (μ.withDensity fun h => M h B) :=
    isFiniteMeasure_withDensity (by rw [H.mean B hBT hB]; exact hfin.ne)
  have f2 : IsFiniteMeasure ((v.restrict B).withDensity ρ) := isFiniteMeasure_withDensity hfin.ne
  have hms := H.measurable_shift
  have key : ∀ φ : Test U, ∃ c : ℝ,
      ∫⁻ g, ex (g φ) ∂(μ.withDensity fun h => M h B) = ex c * ∫⁻ x in B, ρ x * ex (lam * k x φ) ∂v ∧
      ∫⁻ g, ex (g φ) ∂((μ.prod ((v.restrict B).withDensity ρ)).map fun p : Fld U × X => p.1 + lam • k p.2) =
        ex c * ∫⁻ x in B, ρ x * ex (lam * k x φ) ∂v := by
    intro φ
    obtain ⟨c, hc⟩ := H.tilt φ
    have hkm : Measurable fun x => ex (lam * k x φ) := measurable_ex.comp ((H.measurable_ev φ).const_mul lam)
    refine ⟨c, ?_, ?_⟩
    · rw [lintegral_withDensity_eq_lintegral_mul _ hMB (ex_pos_fld φ)]
      simp only [Pi.mul_apply, mul_comm (M _ B)]
      rw [hc _ hMB, ← H.mean_fun hB hBT hkm]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [H.weyl φ] with h hh
      rw [hh, withDensity_apply _ hB]
    · have hc2 : Measurable fun p : Fld U × X => ex ((p.1 + lam • k p.2) φ) := (ex_pos_fld φ).comp hms
      rw [lintegral_map (ex_pos_fld φ) hms, lintegral_prod_symm _ hc2.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀ H.measρ.aemeasurable hc2.lintegral_prod_left'.aemeasurable]
      have hone := hc (fun _ => 1) measurable_const
      simp only [mul_one, lintegral_const, measure_univ] at hone
      rw [← lintegral_const_mul (μ := v.restrict B) (f := fun x => ρ x * ex (lam * k x φ)) (ex c) (H.measρ.mul hkm)]
      refine lintegral_congr fun x => ?_
      have : ∀ h : Fld U, ex ((h + lam • k x) φ) = ex (h φ) * ex (lam * k x φ) := fun h => ex_add _ _
      simp only [Pi.mul_apply, this]
      rw [lintegral_mul_const _ (ex_pos_fld φ), hone]
      ring
  refine law_ext_exp (fun φ => ?_) fun φ => ?_
  · obtain ⟨c, h1, h2⟩ := key φ
    rw [h1, h2]
  · obtain ⟨c, h1, -⟩ := key φ
    obtain ⟨C, hC⟩ := hb φ
    rw [h1]
    refine ENNReal.mul_lt_top (ex_ne_top c).lt_top ?_
    calc ∫⁻ x in B, ρ x * ex (lam * k x φ) ∂v ≤ ∫⁻ x in B, ρ x * ex (|lam| * C) ∂v := by
          refine setLIntegral_mono' hB fun x hx => ?_
          gcongr
          refine ex_mono ((le_abs_self _).trans ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg _)
      _ = (∫⁻ x in B, ρ x ∂v) * ex (|lam| * C) := lintegral_mul_const _ H.measρ
      _ < ⊤ := ENNReal.mul_lt_top hfin (ex_ne_top _).lt_top

/-- **The rooted formula**, abstract form. -/
theorem formula (H : Rooted μ v M T ρ lam k s) {F : Fld U × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, ∫⁻ x, F (h, x) ∂M h ∂μ = ∫⁻ x in T, ρ x * ∫⁻ h, F (h + lam • k x, x) ∂μ ∂v := by
  obtain ⟨B, hB, hBT, hfin, hb⟩ := H.cover
  have hBs : ∀ n, B n ⊆ T := fun n => hBT ▸ subset_iUnion B n
  have hfB : ∀ n, ∀ᵐ h ∂μ, M h (B n) < ⊤ := fun n =>
    ae_lt_top ((Measure.measurable_coe (hB n)).comp H.meas) (by rw [H.mean _ (hBs n) (hB n)]; exact (hfin n).ne)
  obtain ⟨κ, hκ, hκM⟩ := exists_kernel (μ := μ) H.meas (T := T) (D := disjointed B) (fun n => MeasurableSet.disjointed hB n)
    (disjoint_disjointed B) (by rw [iUnion_disjointed, hBT]) H.off
    fun n => (hfB n).mono fun h hh => (measure_mono (disjointed_subset B n)).trans_lt hh
  have hj : Measurable fun p : Fld U × X => (p.1 + lam • k p.2, p.2) := H.measurable_shift.prodMk measurable_snd
  have key : μ ⊗ₘ κ = (μ.prod ((v.restrict T).withDensity ρ)).map fun p : Fld U × X => (p.1 + lam • k p.2, p.2) := by
    refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun n => (univ : Set (Fld U)) ×ˢ (B n ∪ Tᶜ)) ?_).2 fun n => ?_
    · rw [← prod_iUnion, ← iUnion_union, hBT, union_compl_self, univ_prod_univ]
    have hE : MeasurableSet (B n ∪ Tᶜ) := (hB n).union H.measT.compl
    have r1 : ∀ {S : Set (Fld U)} {t : Set X}, MeasurableSet S → MeasurableSet t →
        (μ ⊗ₘ κ).restrict (univ ×ˢ (B n ∪ Tᶜ)) (S ×ˢ t) = μ.withDensity (fun h => M h (t ∩ B n)) S := fun {S t} hS ht => by
      rw [Measure.restrict_apply (hS.prod ht), prod_inter_prod, inter_univ, Measure.compProd_apply_prod hS (ht.inter hE),
        withDensity_apply _ hS]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hκM, H.off] with h h1 h2
      rw [h1]
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ subset_union_left))
      refine (measure_mono (inter_union_distrib_left _ _ _).subset).trans ((measure_union_le _ _).trans ?_)
      rw [measure_mono_null inter_subset_right h2, add_zero]
    have r2 : ∀ {S : Set (Fld U)} {t : Set X}, MeasurableSet S → MeasurableSet t →
        ((μ.prod ((v.restrict T).withDensity ρ)).map fun p : Fld U × X => (p.1 + lam • k p.2, p.2)).restrict
          (univ ×ˢ (B n ∪ Tᶜ)) (S ×ˢ t) =
        ((μ.prod ((v.restrict (t ∩ B n)).withDensity ρ)).map fun p : Fld U × X => p.1 + lam • k p.2) S := fun {S t} hS ht => by
      rw [Measure.restrict_apply (hS.prod ht), prod_inter_prod, inter_univ, Measure.map_apply hj (hS.prod (ht.inter hE)),
        Measure.map_apply H.measurable_shift hS]
      have e : (v.restrict (t ∩ B n)).withDensity ρ = ((v.restrict T).withDensity ρ).restrict (t ∩ (B n ∪ Tᶜ)) := by
        rw [restrict_withDensity (ht.inter hE), Measure.restrict_restrict (ht.inter hE)]
        congr 2
        ext x
        have := @hBs n x
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
      have e' : μ.prod (((v.restrict T).withDensity ρ).restrict (t ∩ (B n ∪ Tᶜ))) =
          (μ.prod ((v.restrict T).withDensity ρ)).restrict (univ ×ˢ (t ∩ (B n ∪ Tᶜ))) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [e, e', Measure.restrict_apply (H.measurable_shift hS)]
      congr 1
      ext p
      simp [and_comm]
    have fin : IsFiniteMeasure ((μ ⊗ₘ κ).restrict (univ ×ˢ (B n ∪ Tᶜ))) := by
      refine ⟨?_⟩
      rw [← univ_prod_univ, r1 MeasurableSet.univ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ, univ_inter,
        setLIntegral_univ, H.mean _ (hBs n) (hB n)]
      exact hfin n
    refine Measure.ext_prod fun {S t} hS ht => ?_
    rw [r1 hS ht, r2 hS ht, H.slice (ht.inter (hB n)) (inter_subset_right.trans (hBs n))
      ((lintegral_mono_set inter_subset_right).trans_lt (hfin n))
      fun φ => (hb n φ).imp fun C hC x hx => hC x hx.2]
  have hFj : Measurable fun p : Fld U × X => F (p.1 + lam • k p.2, p.2) := hF.comp hj
  calc ∫⁻ h, ∫⁻ x, F (h, x) ∂M h ∂μ = ∫⁻ h, ∫⁻ x, F (h, x) ∂κ h ∂μ :=
        lintegral_congr_ae (hκM.mono fun h hh => by simp only [hh])
    _ = ∫⁻ p, F p ∂(μ ⊗ₘ κ) := (Measure.lintegral_compProd hF).symm
    _ = _ := by
      rw [key, lintegral_map hF hj, lintegral_prod_symm _ hFj.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀ H.measρ.aemeasurable hFj.lintegral_prod_left'.aemeasurable]
      rfl

end Rooted

end MoT.S03A12
