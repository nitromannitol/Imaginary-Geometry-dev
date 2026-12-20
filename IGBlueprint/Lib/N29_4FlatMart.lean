import IGBlueprint.Lib.N29_4WeightedQV
import InteractingSLE.Foundations.Brownian.Exit
import InteractingSLE.Stochastic.Martingale.OptionalSampling

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open InteractingSLE MathFin MathFin.LevyQuadraticSums

/-- A bounded continuous martingale with a continuous increasing bracket
is constant on the bracket's flat intervals, simultaneously almost surely. -/
theorem martingale_flat_of_bracket {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) (hM2 : Martingale (fun t x => M t x^2-A t x) F P)
    (hMc : ∀ x, Continuous (M · x)) (hAc : ∀ x, Continuous (A · x))
    (hAm : ∀ x, Monotone (A · x)) {K L : ℝ}
    (hK : ∀ t x, |M t x| ≤ K) (hL : ∀ t x, |A t x| ≤ L) :
    ∀ᵐ x ∂P, ∀ s t, s ≤ t → A s x = A t x → M s x = M t x := by
  have hAa := stronglyAdapted_of_martingale_sq_sub hM hM2
  have hfixed {s t : ℝ≥0} (hst : s ≤ t) : ∀ᵐ x ∂P, A s x = A t x → M s x = M t x := by
    let D := {x | A s x = A t x}
    have hDm : MeasurableSet D := measurableSet_eq_fun (((hAa s).mono (F.le s)).measurable)
      (((hAa t).mono (F.le t)).measurable)
    let f := D.indicator (fun x => (M t x-M s x)^2)
    have hfi : Integrable f P := ((memLp_of_abs_le
      ((((hM.1 t).mono (F.le t)).sub ((hM.1 s).mono (F.le s))).aestronglyMeasurable)
      (fun x => abs_sub_le_two_mul hK _ _ x) 2).integrable_sq).indicator hDm
    have hf0 : ∀ x, 0 ≤ f x := fun x => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
    have hε (ε : ℝ) (hε : 0 < ε) : ∫ x, f x ∂P ≤ ε := by
      let B := fun v x => A v x-A (min v s) x
      have hBc (x : Ω) : Continuous (B · x) := (hAc x).sub ((hAc x).comp (continuous_id.min continuous_const))
      have hBa (v : ℝ≥0) : Measurable[F v] (B v) :=
        ((hAa v).sub ((hAa (min v s)).mono (F.mono (min_le_left _ _)))).measurable
      let Bc := fun v x => (B v x : ℂ)
      let G := {z : ℂ | z.re < ε}
      have hG : IsOpen G := isOpen_lt Complex.continuous_re continuous_const
      have hBc' (x : Ω) : Continuous (Bc · x) := Complex.continuous_ofReal.comp (hBc x)
      have hBa' (v : ℝ≥0) : Measurable[F v] (Bc v) := Complex.continuous_ofReal.measurable.comp (hBa v)
      let σ := fun x => min ((exitTime G (Bc · x) : ℝ≥0∞) : WithTop ℝ≥0) t
      have hσ : IsStoppingTime F σ := (isStoppingTime_exitTime hBa' hBc' hG).min_const _
      have hσT (x : Ω) : σ x ≤ t := min_le_right _ _
      have hσs (x : Ω) : (s : WithTop ℝ≥0) ≤ σ x := by
        have hh : (s : ℝ≥0∞) ≤ exitTime G (Bc · x) := by
          apply le_iInf₂
          intro v hv
          by_contra! hlt
          have hv' : v ≤ s := by exact_mod_cast hlt.le
          exact hv (by simp [G,Bc,B,min_eq_left hv',hε])
        exact le_min (by exact_mod_cast hh) (WithTop.coe_le_coe.2 hst)
      have hσD (x : Ω) (hx : x ∈ D) : σ x = t := by
        have hh : (t : ℝ≥0∞) ≤ exitTime G (Bc · x) := by
          apply le_iInf₂
          intro v hv
          by_contra! hlt
          have hv' : v ≤ t := by exact_mod_cast hlt.le
          apply hv
          by_cases hs' : v ≤ s
          · simp [G,Bc,B,min_eq_left hs',hε]
          · have he : A v x = A s x := le_antisymm (hx.symm ▸ hAm x hv') (hAm x (le_of_not_ge hs'))
            simp [G,Bc,B,min_eq_right (le_of_not_ge hs'),he,hε]
        exact min_eq_right (by exact_mod_cast hh)
      have hc (M' : ℝ≥0 → Ω → ℝ) (h : ∀ x : Ω, Continuous (M' · x)) :
          ∀ x t, ContinuousWithinAt (M' · x) (Ici t) t := fun x v => (h x).continuousAt.continuousWithinAt
      have hMs := Martingale.stoppedProcess_of_rightContinuous hM (hc M hMc) hσ
      have hMs2 := Martingale.stoppedProcess_of_rightContinuous hM2
        (hc _ (fun x => ((hMc x).pow 2).sub (hAc x))) hσ
      let u := fun (v : ℝ≥0) (x : Ω) => (min (v : WithTop ℝ≥0) (σ x)).untopA
      have hu (v : ℝ≥0) (x : Ω) : (u v x : WithTop ℝ≥0) = min (v : WithTop ℝ≥0) (σ x) := by
        have hn : min (v : WithTop ℝ≥0) (σ x) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
        have he {z : WithTop ℝ≥0} (hz : z ≠ ⊤) : ((z.untopA : ℝ≥0) : WithTop ℝ≥0) = z := by
          obtain ⟨a,rfl⟩ := WithTop.ne_top_iff_exists.1 hz; rfl
        exact he hn
      have hus (x : Ω) : u s x = s := by
        apply WithTop.coe_injective
        rw [hu,min_eq_left (hσs x)]
      have hut (x : Ω) : (u t x : WithTop ℝ≥0) = σ x := by
        exact (hu t x).trans (min_eq_right (hσT x))
      have hstep (x : Ω) : A (u t x) x-A s x ≤ ε := by
        have hu' : s ≤ u t x := WithTop.coe_le_coe.1 (by rw [hut]; exact hσs x)
        have hle : (u t x : ℝ≥0∞) ≤ exitTime G (Bc · x) := by
          have hh : (u t x : WithTop ℝ≥0) ≤ (exitTime G (Bc · x) : WithTop ℝ≥0) :=
            (hut x).le.trans (min_le_left _ _)
          exact_mod_cast hh
        have hB0 : Bc 0 x ∈ G := by simp [G,Bc,B,hε]
        have hBε : B (u t x) x ≤ ε := by
          rcases hle.lt_or_eq with hlt | heq
          · have h := mem_of_lt_exitTime hlt
            change (Bc (u t x) x).re < ε at h
            exact (by simpa [Bc] using h.le)
          · have h := exitPoint_mem_closure hG (hBc' x) hB0 (by rw [←heq]; exact ENNReal.coe_ne_top)
            rw [exitPoint,←heq,ENNReal.toNNReal_coe] at h
            have hc : closure G ⊆ {z : ℂ | z.re ≤ ε} := closure_minimal (fun z hz => show z.re ≤ ε from (show z.re < ε from hz).le) (isClosed_le Complex.continuous_re continuous_const)
            exact (by simpa [Bc] using hc h)
        simpa [B,min_eq_right hu'] using hBε
      have hM2' : Martingale (fun v x => stoppedProcess M σ v x^2-A (u v x) x) F P := hMs2
      have he := integral_mul_sq_increment_sub hMs hM2' (fun v x => hK (u v x) x) hst
        (V := fun _ => (1 : ℝ)) stronglyMeasurable_const (C := 1) (by simp)
      simp only [one_mul,stoppedProcess] at he
      change (∫ x, (M (u t x) x-M (u s x) x)^2-(A (u t x) x-A (u s x) x) ∂P) = 0 at he
      simp only [hus] at he
      have hsq : Integrable (fun x => (M (u t x) x-M s x)^2) P :=
        (memLp_of_abs_le (((hMs.1 t).mono (F.le t)).sub ((hM.1 s).mono (F.le s))).aestronglyMeasurable
          (fun x => abs_sub_le_two_mul hK _ _ x) 2).integrable_sq
      have hAi : Integrable (fun x => A (u t x) x-A s x) P :=
        (((hM2'.integrable t).neg.add ((memLp_of_abs_le ((hMs.1 t).mono (F.le t)).aestronglyMeasurable
          (fun x => hK (u t x) x) 2).integrable_sq)).congr (ae_of_all _ fun x => by simp [stoppedProcess,u] <;> ring)).sub
          (Integrable.of_bound ((hAa s).mono (F.le s)).aestronglyMeasurable L (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hL s x))
      rw [integral_sub hsq hAi,sub_eq_zero] at he
      calc
        ∫ x, f x ∂P ≤ ∫ x, (M (u t x) x-M s x)^2 ∂P := by
          apply integral_mono hfi hsq
          intro x
          by_cases hx : x ∈ D
          · have ht' : u t x = t := WithTop.coe_injective ((hut x).trans (hσD x hx))
            simp [f,hx,ht']
          · simp [f,hx,sq_nonneg]
        _ = ∫ x, A (u t x) x-A s x ∂P := he
        _ ≤ ∫ _ : Ω, ε ∂P := integral_mono hAi (integrable_const _) hstep
        _ = ε := by simp
    have hzero : ∫ x, f x ∂P = 0 := le_antisymm
      (le_of_forall_pos_le_add fun ε hε' => by simpa using hε ε hε') (integral_nonneg hf0)
    have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hf0) hfi).1 hzero
    filter_upwards [h] with x hx he
    have hx' : x ∈ D := he
    have h0 : (M t x-M s x)^2 = 0 := by simpa [f,hx'] using hx
    nlinarith
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  haveI : Countable D := hDc.to_subtype
  have hall : ∀ᵐ x ∂P, ∀ q r : D, (q : ℝ≥0) ≤ r → A q x = A r x → M q x = M r x := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro r
    by_cases hqr : (q : ℝ≥0) ≤ r
    · filter_upwards [hfixed hqr] with x hx _ he using hx he
    · exact ae_of_all _ fun _ h' => absurd h' hqr
  filter_upwards [hall] with x hx s t hst hA
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  have hconst : ∀ v ∈ Icc s t, A v x = A s x := fun v hv =>
    le_antisymm (hA ▸ hAm x hv.2) (hAm x hv.1)
  obtain ⟨q₀,hq₀I,hq₀D⟩ := hDd.inter_open_nonempty (Ioo s t) isOpen_Ioo (nonempty_Ioo.2 hlt)
  have hd : Ioo s t ∩ D ⊆ {v | M v x = M q₀ x} := by
    rintro v ⟨hvI,hvD⟩
    have he : A v x = A q₀ x := by rw [hconst v (Ioo_subset_Icc_self hvI),hconst q₀ (Ioo_subset_Icc_self hq₀I)]
    rcases le_total v q₀ with hvq | hqv
    · exact hx ⟨v,hvD⟩ ⟨q₀,hq₀D⟩ hvq he
    · exact (hx ⟨q₀,hq₀D⟩ ⟨v,hvD⟩ hqv he.symm).symm
  have hcl : IsClosed {v | M v x = M q₀ x} := isClosed_eq (hMc x) continuous_const
  have h1 : Ioo s t ⊆ {v | M v x = M q₀ x} :=
    (hDd.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal hd hcl)
  have h2 : Icc s t ⊆ {v | M v x = M q₀ x} := by rw [←closure_Ioo hlt.ne]; exact closure_minimal h1 hcl
  exact (h2 ⟨le_rfl,hst⟩).trans (h2 ⟨hst,le_rfl⟩).symm

end IGBlueprint.Lib.N29_4
