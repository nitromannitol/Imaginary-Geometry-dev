import IGBlueprint.Lib.N47_4FinLcl

/-!
# Node 47.4: the characters of the field at a candidate

`exists_val`: on every local event, the character of the outward field at a test with support in the cells can be replaced by the character of the
harmonic mean of the banks and the Green function of the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (gc)

/-- A measurable version of the characters of a conditional law. -/
theorem char_version {X : Type} [MeasurableSpace X] {μ : Measure X} {κ : X → Measure HField} (hκ : AEMeasurable κ μ)
    (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x)) {f : HField → ℂ} (hf : Measurable f) :
    ∃ c : X → ℂ, Measurable c ∧ ∀ᵐ x ∂μ, c x = ∫ g, f g ∂κ x := by
  classical
  have hS : MeasurableSet {x | hκ.mk κ x univ = 1} := ((Measure.measurable_coe MeasurableSet.univ).comp hκ.measurable_mk) (measurableSet_singleton 1)
  let η : Kernel X HField := ⟨fun x => if hκ.mk κ x univ = 1 then hκ.mk κ x else Measure.dirac 0, Measurable.ite hS hκ.measurable_mk measurable_const⟩
  have hη : IsMarkovKernel η := ⟨fun x => by
    show IsProbabilityMeasure (if hκ.mk κ x univ = 1 then hκ.mk κ x else Measure.dirac 0)
    by_cases h : hκ.mk κ x univ = 1
    · rw [ite_eq_left h]; exact ⟨h⟩
    · rw [ite_eq_right h]; infer_instance⟩
  refine ⟨fun x => ∫ g, f g ∂η x, ?_, ?_⟩
  · exact (StronglyMeasurable.integral_kernel_prod_right' (κ := η) (f := fun z : X × HField => f z.2)
      (hf.comp measurable_snd).stronglyMeasurable).measurable
  · filter_upwards [hp, hκ.ae_eq_mk] with x h1 h2
    have h3 : hκ.mk κ x univ = 1 := by rw [← h2]; exact h1.measure_univ
    show ∫ g, f g ∂(if hκ.mk κ x univ = 1 then hκ.mk κ x else Measure.dirac 0) = _
    rw [ite_eq_left h3, ← h2]

theorem polar (c : ℂ) (h : c ≠ 0) : cis (Complex.arg c) * (Real.exp (-(-2 * Real.log ‖c‖) / 2) : ℂ) = c := by
  have h1 : -(-2 * Real.log ‖c‖) / 2 = Real.log ‖c‖ := by ring
  rw [h1, Real.exp_log (norm_pos_iff.2 h), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I c

theorem charG_ne (a b : ℝ) : charGaussian a b ≠ 0 := Complex.exp_ne_zero _

theorem charG_norm (a b : ℝ) : ‖charGaussian a b‖ = Real.exp (-b / 2) := by
  unfold charGaussian
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re]
  have : ((b : ℂ) / 2).re = b / 2 := by
    rw [show ((b : ℂ) / 2) = ((b / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  linarith

variable {K : ℝ} {w : Word} {u : ℂ} {d : Candidate}

/-- The outward field is a free field. -/
theorem fr_out (K : ℝ) (w : Word) : Fr (w.field K) (centeredOut (dual K)) (w.outerSteps K).mean :=
  ⟨N56_9Fin.meas_out _, (N47_2Fin.Pie.out_law K w).2, (mean_harm (N47_2Fin.outerSteps_valid K w)).1, (mean_harm (N47_2Fin.outerSteps_valid K w)).2⟩

/-- `c` gives the characters at `φ` for the candidate `d`. -/
structure Val (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (φ : HTest) (c : Inf × BankPair → ℂ) : Prop where
  meas : Measurable c
  val : ∀ᵐ g ∂w.field K, d.available K w g → tsupport (φ : ℂ → ℝ) ⊆ Ot u (d.banks K w u g) → ∀ mf, MeanOf K w u (d.banks K w u g) mf →
    c (rho d K w u g) = charGaussian (∫ z, mf z * φ z) (gc (Ot u (d.banks K w u g)) φ φ)
  int : ∀ E : Set HField, Loc (w.field K) (centeredOut (dual K)) (w.outerSteps K).mean (Av d K w) (rho d K w u) (Oc u) E →
    NullMeasurableSet E (w.field K) →
    ∫ g in Saf (Av d K w) (rho d K w u) (Oc u) φ ∩ E, cis (centeredOut (dual K) g φ) ∂w.field K =
      ∫ g in Saf (Av d K w) (rho d K w u) (Oc u) φ ∩ E, c (rho d K w u g) ∂w.field K

theorem exists_val (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) (hc : ∀ᵐ g ∂w.field K, d.available K w g → Cnd K w u d g)
    (hdis : disintegrates d K w u) (φ : HTest) : ∃ c, Val d K w u φ c := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK0 : 0 < K := by linarith
  obtain ⟨C, m1, m2, m3, X, Φ, γ, W, p, hdat, -⟩ := exists_dat (d := d) hK hw hd
  have hL := fun {D} (hD : MeasurableSet D) => loc_cand hK hw hu hd hc hdis hD
  obtain ⟨κ, hκ, hgr⟩ := hdis
  have hA := hdat.mt
  have hf : Measurable fun g : HField => cis (centeredOut (dual K) g φ) :=
    measurable_cis.comp ((LQGMetric.measurable_distOn_apply φ).comp (N56_9Fin.meas_out (dual K)))
  obtain ⟨c, hcm, hce⟩ := char_version hκ.2.2.1 hκ.2.2.2.1 hf
  have hchar : ∀ᵐ g ∂w.field K, d.available K w g → tsupport (φ : ℂ → ℝ) ⊆ Ot u (d.banks K w u g) →
      c (rho d K w u g) = ∫ g', cis (centeredOut (dual K) g' φ) ∂κ (rho d K w u g) ∧ ∀ mf, MeanOf K w u (d.banks K w u g) mf →
        c (rho d K w u g) = charGaussian (∫ z, mf z * φ z) (gc (Ot u (d.banks K w u g)) φ φ) := by
    have h1 := (ae_restrict_iff'₀ hA).1 (ae_of_ae_map hκ.1 hce)
    have h2 := (ae_restrict_iff'₀ hA).1 (ae_of_ae_map hκ.1 hgr)
    have h3 := (ae_restrict_iff'₀ hA).1 (ae_of_ae_map hκ.1 hκ.2.2.2.1)
    filter_upwards [h1, h2, h3, hc] with g a1 a2 a3 a4 ha hs
    have hcn := a4 ha
    have : IsProbabilityMeasure (κ (rho d K w u g)) := a3 ha
    exact ⟨a1 ha, fun mf hm => (a1 ha).trans (gau_of_graphs hcn.rnd hK0 hm (a2 ha) φ hs)⟩
  have G : GauAt (w.field K) (centeredOut (dual K)) (Av d K w) (rho d K w u) (Oc u) κ (fun x => Complex.arg (c x)) (fun x => -2 * Real.log ‖c x‖) φ := by
    refine ⟨hκ, hA, Complex.measurable_arg.comp hcm, (Real.measurable_log.comp hcm.norm).const_mul _, ?_, fun v => ⟨_, safe_sub hu v, ?_⟩, ?_⟩
    · filter_upwards [hc] with g h ha using ⟨Ot_open (h ha).rnd, Ot_H (h ha).rnd⟩
    · filter_upwards [hc] with g h ha using ((h ha).rnd.sub_iff v.hasCompactSupport.isCompact).symm
    · filter_upwards [hchar, hc] with g h1 h2 ha hs
      obtain ⟨e1, e2⟩ := h1 ha hs
      obtain ⟨mf, hm⟩ := exists_mean (h2 ha).rnd (h2 ha).good
      have e3 := e2 mf hm
      constructor
      · rw [e3, charG_norm, Real.log_exp]; ring
      · rw [← e1]
        exact (polar _ (by rw [e3]; exact charG_ne _ _)).symm
  refine ⟨c, hcm, hchar.mono fun g h ha hs => (h ha hs).2, fun E hE hEn => ?_⟩
  rw [star (fr_out K w) G (fun D hD => hL hD) hE hEn]
  have hSn : NullMeasurableSet (Saf (Av d K w) (rho d K w u) (Oc u) φ) (w.field K) := by
    refine (null_pre hA hκ.1 (safe_sub hu φ)).congr ?_
    filter_upwards [hc] with g h1
    exact propext ⟨fun h => ⟨h.1, ((h1 h.1).rnd.sub_iff φ.hasCompactSupport.isCompact).1 h.2⟩,
      fun h => ⟨h.1, ((h1 h.1).rnd.sub_iff φ.hasCompactSupport.isCompact).2 h.2⟩⟩
  refine integral_congr_ae ((ae_restrict_iff'₀ (hSn.inter hEn)).2 ?_)
  filter_upwards [hchar, hc] with g h1 h2 hg
  obtain ⟨-, e2⟩ := h1 hg.1.1 hg.1.2
  obtain ⟨mf, hm⟩ := exists_mean (h2 hg.1.1).rnd (h2 hg.1.1).good
  exact polar _ (by rw [e2 mf hm]; exact charG_ne _ _)

end IGBlueprint.Lib.N47_4Fin
