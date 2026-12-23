import IGBlueprint.Lib.N4_1ImageFam
import IGBlueprint.Lib.N4_1ImageMeas
import IGBlueprint.Lib.N6_1Theta
import IGBlueprint.Lib.N6_1Gir

/-!
# Node 4.1, the law of the image: the change of drift as a process

* `Smp.thD_cont`: along one sample, the change of drift is continuous at almost every time;
* `Fam.prog_th`: the change of drift read up to the end is progressive;
* `thP`: the bounded cut drift, with the three hypotheses of Girsanov's theorem.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Girsanov InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-! ### Along one sample -/

section Path

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ}

variable (H : Smp q N A B l r K a b S s f β)
include H

/-- What holds at almost every time of the image clock holds at almost every time. -/
theorem Smp.ae_pull {Pr : ℝ → Prop} (h : ∀ᵐ v : ℝ, v ∈ Icc (0 : ℝ) (s S) → Pr v) :
    ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) S → Pr (clockAt s S t) := by
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  set φ : ℝ → ℝ := M.indicator fun _ => 1
  have hφ0 : φ =ᵐ[volume] fun _ => 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hM0] with v hv
    exact indicator_of_notMem hv _
  have hφi : IntervalIntegrable φ volume 0 (s S) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae (ae_restrict_of_ae hφ0.symm)
  have hi := H.pull_int hφi
  have he := H.pull_eq φ (coe_mem (le_refl S))
  have hz : ∫ u in (0 : ℝ)..clockAt s S S, φ u = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (hφ0.mono fun _ h _ => h)]
    simp
  rw [hz] at he
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) S)] fun u => Dt a f u ^ 2 * φ (clockAt s S u) :=
    Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have h0 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae S.coe_nonneg hn hi).1 he
  have h1 := (ae_restrict_iff' measurableSet_Ioc).1 h0
  filter_upwards [h1, Measure.ae_ne volume (0 : ℝ)] with t ht ht0 htI
  have h2 := ht ⟨lt_of_le_of_ne htI.1 ht0.symm, htI.2⟩
  have hD : Dt a f t ^ 2 ≠ 0 :=
    pow_ne_zero 2 ((inv_pos.2 H.K_pos).trans_le (H.Dt_bd htI).1).ne'
  have h3 : φ (clockAt s S t) = 0 := (mul_eq_zero.1 h2).resolve_left hD
  have h4 : clockAt s S t ∉ M := fun hm => by
    rw [show φ (clockAt s S t) = 1 from indicator_of_mem hm _] at h3; exact one_ne_zero h3
  by_contra hc
  exact h4 (hM fun hall => hc (hall (H.clock_mem htI)))

theorem Smp.noCollA : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) S →
    t.toNNReal ∈ noColl A.word a.toDrive.realDriver := by
  have hord := H.two.hA.1.1
  have h1 : ∀ᵐ t : ℝ, ∀ i : Fin A.word.right.length, t ∈ Icc (0 : ℝ) S →
      a.toDrive.realDriver t ≠ rightImg a.toDrive.realDriver (A.word.xR i) t :=
    ae_all_iff.2 fun i => (H.solR (hord.2.2.2 i)).ne
  have h2 : ∀ᵐ t : ℝ, ∀ i : Fin A.word.left.length, t ∈ Icc (0 : ℝ) S →
      a.toDrive.realDriver t ≠ limg a.toDrive.realDriver (A.word.xL i) t :=
    ae_all_iff.2 fun i => (H.solL (hord.2.1 i)).ne
  filter_upwards [h1, h2] with t h1 h2 ht
  refine ⟨mem_iInter.2 fun i => ?_, mem_iInter.2 fun i => ?_⟩ <;>
    simp only [mem_ofPred_eq, (toNN ht).2]
  · exact h2 i ht
  · exact h1 i ht

theorem Smp.noCollB : ∀ᵐ v : ℝ, v ∈ Icc (0 : ℝ) (s S) →
    v.toNNReal ∈ noColl B.word b.toDrive.realDriver := by
  have hord := H.two.hB.1.1
  have h1 : ∀ᵐ t : ℝ, ∀ i : Fin B.word.right.length, t ∈ Icc (0 : ℝ) (s S) →
      b.toDrive.realDriver t ≠ rightImg b.toDrive.realDriver (B.word.xR i) t :=
    ae_all_iff.2 fun i => (H.solBR (hord.2.2.2 i)).ne
  have h2 : ∀ᵐ t : ℝ, ∀ i : Fin B.word.left.length, t ∈ Icc (0 : ℝ) (s S) →
      b.toDrive.realDriver t ≠ limg b.toDrive.realDriver (B.word.xL i) t :=
    ae_all_iff.2 fun i => (H.solBL (hord.2.1 i)).ne
  filter_upwards [h1, h2] with t h1 h2 ht
  refine ⟨mem_iInter.2 fun i => ?_, mem_iInter.2 fun i => ?_⟩ <;>
    simp only [mem_ofPred_eq, (toNN ht).2]
  · exact h2 i ht
  · exact h1 i ht

omit H in
theorem wdrift_real {g : ℝ → ℝ} (hg : Continuous g) {u : Word} {v : ℝ} (hv : 0 ≤ v)
    (h : v.toNNReal ∈ noColl u g) : ContinuousWithinAt (wdrift u g) (Ici 0) v := by
  have h1 : ContinuousAt (fun t : ℝ => wdrift u g (t.toNNReal : ℝ)) v :=
    (continuousAt_wdrift hg h).comp (f := Real.toNNReal) continuous_real_toNNReal.continuousAt
  refine h1.continuousWithinAt.congr (fun t ht => ?_) ?_
  · rw [Real.coe_toNNReal _ ht]
  · rw [Real.coe_toNNReal _ hv]

/-- **The change of drift is continuous at almost every time.** -/
theorem Smp.thD_cont : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) S →
    ContinuousWithinAt (thD q A B a b S s f) (Icc (0 : ℝ) S) t := by
  filter_upwards [H.noCollA, H.ae_pull H.noCollB] with t h1 h2 ht
  have hD := H.Dt_cont t ht
  have hD0 : Dt a f t ≠ 0 := ((inv_pos.2 H.K_pos).trans_le (H.Dt_bd ht).1).ne'
  have hA := (wdrift_real H.two.wa ht.1 (h1 ht)).mono (fun u hu => hu.1 : Icc (0 : ℝ) S ⊆ Ici 0)
  have hB : ContinuousWithinAt (fun u => wdrift B.word b.toDrive.realDriver (clockAt s S u))
      (Icc (0 : ℝ) S) t :=
    ContinuousWithinAt.comp (g := wdrift B.word b.toDrive.realDriver) (t := Ici 0)
      (wdrift_real H.two.wb (NNReal.coe_nonneg _) (h2 ht))
      H.real.cs.continuousWithinAt fun u _ => NNReal.coe_nonneg _
  exact (hA.div_const _).sub (((hD.mul hB).add
    (continuousWithinAt_const.mul ((H.Ht_cont t ht).div hD hD0))).div_const _)

/-- The change of drift stopped at the end is continuous at almost every time. -/
theorem Smp.thD_stop : ∀ᵐ u : ℝ, ContinuousWithinAt
    (fun t : ℝ≥0 => thD q A B a b S s f (pS S t)) (Iic u.toNNReal) u.toNNReal := by
  filter_upwards [H.thD_cont, Measure.ae_ne volume (S : ℝ)] with u hu hne
  rcases le_or_gt u 0 with h0 | h0
  · rw [Real.toNNReal_of_nonpos h0]
    have : (Iic (0 : ℝ≥0)) = {0} := by ext x; simp
    rw [this]
    exact continuousWithinAt_singleton
  · have hu' : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ h0.le
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : pS S u.toNNReal = u := by
        rw [pS_of_le (Real.toNNReal_le_iff_le_coe.2 hlt.le), hu']
      have h2 := hu ⟨h0.le, hlt.le⟩
      rw [← h1] at h2
      have h3 := ContinuousWithinAt.comp (f := pS S) (s := univ) (x := u.toNNReal)
        h2 (pS_continuous S).continuousWithinAt fun t _ => pS_mem S t
      exact continuousWithinAt_univ _ _ |>.1 h3
    · refine (continuousAt_const (y := thD q A B a b S s f S)).congr ?_
      have hlt : S < u.toNNReal := by rw [← NNReal.coe_lt_coe, hu']; exact hgt
      filter_upwards [lt_mem_nhds hlt] with t ht
      rw [pS, min_eq_right ht.le]

end Path

/-! ### Progressive processes -/

section Prog

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}

theorem prog_inv {θ : ℝ≥0 → Ω → ℝ} (h : IsStronglyProgressive 𝓗 θ) :
    IsStronglyProgressive 𝓗 fun t ω => (θ t ω)⁻¹ := fun t => (h t).measurable.inv.stronglyMeasurable

theorem prog_mul {θ θ' : ℝ≥0 → Ω → ℝ} (h : IsStronglyProgressive 𝓗 θ)
    (h' : IsStronglyProgressive 𝓗 θ') : IsStronglyProgressive 𝓗 fun t ω => θ t ω * θ' t ω :=
  fun t => (h t).mul (h' t)

theorem prog_add {θ θ' : ℝ≥0 → Ω → ℝ} (h : IsStronglyProgressive 𝓗 θ)
    (h' : IsStronglyProgressive 𝓗 θ') : IsStronglyProgressive 𝓗 fun t ω => θ t ω + θ' t ω :=
  fun t => (h t).add (h' t)

theorem prog_sub {θ θ' : ℝ≥0 → Ω → ℝ} (h : IsStronglyProgressive 𝓗 θ)
    (h' : IsStronglyProgressive 𝓗 θ') : IsStronglyProgressive 𝓗 fun t ω => θ t ω - θ' t ω :=
  fun t => (h t).sub (h' t)

theorem prog_const (c : ℝ) : IsStronglyProgressive 𝓗 fun (_ : ℝ≥0) (_ : Ω) => c :=
  fun _ => stronglyMeasurable_const

theorem prog_of {θ : ℝ≥0 → Ω → ℝ} (h : ∀ t, Measurable[𝓗 t] (θ t)) (hc : ∀ ω, Continuous (θ · ω)) :
    IsStronglyProgressive 𝓗 θ :=
  StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (h t).stronglyMeasurable) hc

theorem prog_msum (m : Marks) {θ : ℝ → ℝ≥0 → Ω → ℝ} (h : ∀ p, IsStronglyProgressive 𝓗 (θ p)) :
    IsStronglyProgressive 𝓗 fun t ω => msum m fun p => θ p t ω := by
  intro t
  unfold msum
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ => (prog_mul (prog_const _) (h _)) t

theorem prog_wdrift (u : Word) {g : Ω → ℝ → ℝ} {τ : ℝ≥0 → Ω → ℝ}
    (h0 : IsStronglyProgressive 𝓗 fun t ω => g ω (τ t ω))
    (hR : ∀ p, IsStronglyProgressive 𝓗 fun t ω => rightImg (g ω) p (τ t ω))
    (hL : ∀ p, IsStronglyProgressive 𝓗 fun t ω => limg (g ω) p (τ t ω)) :
    IsStronglyProgressive 𝓗 fun t ω => wdrift u (g ω) (τ t ω) :=
  prog_add (prog_msum _ fun p => prog_inv (prog_sub h0 (hL p)))
    (prog_msum _ fun p => prog_inv (prog_sub h0 (hR p)))

end Prog

end IGBlueprint.Lib.N4_1Image
