import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinTail
import IGBlueprint.Lib.N81_3FinKer
import IGBlueprint.Lib.N14_1Given

/-! # Node 81.3: the conditional law of the recent circle given a tail

`master`: the disintegration of the sample along (outer paths, phase, displacement). `given_recent`: `kn` is a version of the conditional law of the recent
circle given the tail at level `n > S`. `cond_mid`: the conditional law of the displacement over `[-S,S]`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

/-- The three normal pieces of the displacement over `[-n,n]`. -/
def cut {v : ℝ} (m₀ m₁ : ℝ) (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S) {n : ℕ} (hn : (S : ℝ) < n) : Cut (Path × Path) where
  L := inLaw S
  m := innerDisp v m₀ m₁ S
  ma := m₀*(n-S)
  mc := m₁*(n-S)
  mI := (m₀+m₁)*S
  V := (v*(n-S)).toNNReal
  vI := (v*(2*S)).toNNReal
  prob := inferInstance
  hm := innerDisp_measurable S
  hV := (Real.toNNReal_pos.2 (mul_pos hv (sub_pos.2 hn))).ne'
  hvI := (Real.toNNReal_pos.2 (mul_pos hv (mul_pos two_pos (NNReal.coe_pos.2 hS)))).ne'
  law := innerDisp_law hv hS

section
variable {v m₀ m₁ : ℝ} (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S) {n : ℕ} (hn : (S : ℝ) < n)
include hv hS hn

/-- **Disintegration of the sample** along the outer paths, the first phase and the displacement. -/
theorem master {Θ : ((Path × Path) × (ℂ × ℝ)) × ((Path × Path) × ℝ) → ℝ≥0∞} (hΘ : Measurable Θ) :
    ∫⁻ x, Θ ((outer n x.1, (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)))),
        (inner S x.1, lft v m₀ S n (gapInc S n x.1).1)) ∂Q0 =
      ∫⁻ o, ∫⁻ ζ, ∫⁻ δ, ∫⁻ w, Θ ((o, (ζ, δ)), w) ∂(cut m₀ m₁ hv hS hn).κ δ ∂(cut m₀ m₁ hv hS hn).sum ∂uniformPhase ∂outLaw n := by
  have hSn : S ≤ n := by exact_mod_cast hn.le
  have hl : Measurable (lft v m₀ S n) := by unfold lft; fun_prop
  have hr : Measurable (rgt v m₁ S n) := by unfold rgt; fun_prop
  have hm : Measurable (innerDisp v m₀ m₁ S) := innerDisp_measurable S
  let Θ' : (Path × Path) × (ℂ × ((Path × Path) × (ℝ × ℝ))) → ℝ≥0∞ := fun y =>
    Θ ((y.1, (y.2.1, lft v m₀ S n y.2.2.2.1 + innerDisp v m₀ m₁ S y.2.2.1 + rgt v m₁ S n y.2.2.2.2)), (y.2.2.1, lft v m₀ S n y.2.2.2.1))
  have hΘ' : Measurable Θ' := hΘ.comp (by fun_prop)
  have h1 : ∀ x, Θ ((outer n x.1, (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)))),
      (inner S x.1, lft v m₀ S n (gapInc S n x.1).1)) = Θ' (pieces v m₀ m₁ S n x) := fun x => by
    show _ = Θ _
    rw [disp_pr (S := S)]; rfl
  simp only [h1]
  rw [← lintegral_map hΘ' (pieces_measurable S n), frame hSn, lintegral_prod _ hΘ'.aemeasurable]
  refine lintegral_congr fun o => ?_
  have h2 : Measurable fun y => Θ' (o, y) := hΘ'.comp measurable_prodMk_left
  rw [lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun ζ => ?_
  have h3 : Measurable fun y => Θ' (o, (ζ, y)) := h2.comp measurable_prodMk_left
  rw [lintegral_prod _ h3.aemeasurable]
  have h5 : Measurable fun y : ℝ × ((Path × Path) × ℝ) => Θ ((o, (ζ, y.1)), y.2) := hΘ.comp (by fun_prop)
  rw [← (cut m₀ m₁ hv hS hn).disint h5]
  refine lintegral_congr fun I => ?_
  have h4 : Measurable fun y => Θ' (o, (ζ, (I, y))) := h3.comp measurable_prodMk_left
  rw [lintegral_prod _ h4.aemeasurable]
  have h6 : Measurable fun y : ℝ × ℝ => Θ ((o, (ζ, y.1 + innerDisp v m₀ m₁ S I + y.2)), (I, y.1)) := hΘ.comp (by fun_prop)
  have h7 : Measurable fun a => ∫⁻ c, Θ ((o, (ζ, a + innerDisp v m₀ m₁ S I + c)), (I, a)) ∂gaussianReal (m₁*(n-S)) (v*(n-S)).toNNReal :=
    h6.lintegral_prod_right'
  show _ = ∫⁻ a, ∫⁻ c, Θ ((o, (ζ, a + innerDisp v m₀ m₁ S I + c)), (I, a)) ∂gaussianReal (m₁*(n-S)) (v*(n-S)).toNNReal
    ∂gaussianReal (m₀*(n-S)) (v*(n-S)).toNNReal
  rw [← lft_law (m₀ := m₀) hv hn.le, lintegral_map h7 hl]
  refine lintegral_congr fun g => ?_
  have h8 : Measurable fun c => Θ ((o, (ζ, lft v m₀ S n g + innerDisp v m₀ m₁ S I + c)), (I, lft v m₀ S n g)) := h6.comp measurable_prodMk_left
  rw [← rgt_law (m₁ := m₁) hv hn.le, lintegral_map h8 hr]

/-- The law of the outer paths, the phase and the displacement. -/
theorem outer_law : Q0.map (fun x => (outer n x.1, (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ))))) =
    (outLaw n).prod (uniformPhase.prod (cut m₀ m₁ hv hS hn).sum) := by
  have hp := fun t => (measurable_pi_apply t).comp (pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁))
  have hm : Measurable fun x : EntranceSample => (outer n x.1, (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)))) :=
    ((outer_measurable n).comp measurable_fst).prodMk ((N73_1Fin.measurable_cis.comp (hp _)).prodMk ((hp _).sub (hp _)))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, master hv hS hn (Θ := fun y => f y.1) (by fun_prop), lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun o => ?_
  have h2 : Measurable fun y => f (o, y) := hf.comp measurable_prodMk_left
  rw [lintegral_prod _ h2.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

/-- The conditional law of the recent circle. -/
def kn (m₀ m₁ : ℝ) (z : Tl) : Measure ((ℝ → ℂ) × ℝ) :=
  ((cut m₀ m₁ hv hS hn).κ z.2.2).map fun y => rc v m₀ m₁ S (z.1 (-(n : ℝ)) * cis y.2, y.1)

omit hv hS hn in
theorem push_measurable (z : ℂ) : Measurable fun y : (Path × Path) × ℝ => rc v m₀ m₁ S (z * cis y.2, y.1) := by
  have hc := N73_1Fin.measurable_cis
  exact (rc_measurable S).comp (by fun_prop)

theorem kn_measurable : Measurable (kn hv hS hn m₀ m₁) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let C := cut m₀ m₁ hv hS hn
  have hc := N73_1Fin.measurable_cis
  have hB' : Measurable (B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  have h : ∀ z, kn hv hS hn m₀ m₁ z B = ∫⁻ y, ENNReal.ofReal (C.dens z.2.2 y) *
      B.indicator 1 (rc v m₀ m₁ S (z.1 (-(n : ℝ)) * cis y.2, y.1)) ∂C.L.prod volume := fun z => by
    have hb : Measurable fun y : (Path × Path) × ℝ => B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞) (rc v m₀ m₁ S (z.1 (-(n : ℝ)) * cis y.2, y.1)) :=
      hB'.comp (push_measurable _)
    rw [← lintegral_indicator_one hB, kn, lintegral_map hB' (push_measurable _), ← C.lint_dens z.2.2 hb]
  simp only [h]
  have h1 : Measurable fun x : Tl × ((Path × Path) × ℝ) => ENNReal.ofReal (C.dens x.1.2.2 x.2) :=
    (C.dens_meas.comp (by fun_prop : Measurable fun x : Tl × ((Path × Path) × ℝ) => (x.1.2.2, x.2))).ennreal_ofReal
  have h2 : Measurable fun x : Tl × ((Path × Path) × ℝ) => B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞) (rc v m₀ m₁ S (x.1.1 (-(n : ℝ)) * cis x.2.2, x.2.1)) :=
    hB'.comp ((rc_measurable S).comp (by fun_prop))
  exact (h1.mul h2).lintegral_prod_right'

theorem kn_prob (z : Tl) : IsProbabilityMeasure (kn hv hS hn m₀ m₁ z) := prob_map' (push_measurable _)

omit hv hS hn in
theorem tails_measurable (n : ℕ) : Measurable (circleTails n) := by
  have hc := N73_1Fin.measurable_cis
  unfold circleTails
  exact (measurable_pi_iff.2 fun t => hc.comp (measurable_pi_apply _)).prodMk
    ((measurable_pi_iff.2 fun t => hc.comp (measurable_pi_apply _).neg).prodMk ((measurable_pi_apply _).sub (measurable_pi_apply _)))

omit hv hS hn in
theorem recent_measurable (S : ℝ) : Measurable (recentCircle S) := by
  have hc := N73_1Fin.measurable_cis
  unfold recentCircle midDisplacement
  exact (measurable_pi_iff.2 fun t => hc.comp (measurable_pi_apply _)).prodMk ((measurable_pi_apply _).sub (measurable_pi_apply _))

omit hv hS hn in
/-- The tail, from the outer paths, the phase and the displacement. -/
theorem gl_measurable : Measurable fun y : (Path × Path) × (ℂ × ℝ) => glue v m₀ m₁ n (neg2 y.1, y.2) :=
  (glue_measurable n).comp ((neg2_measurable.comp measurable_fst).prodMk measurable_snd)

/-- The kernel as a function of phase and displacement. -/
def kd (m₀ m₁ : ℝ) (B : Set ((ℝ → ℂ) × ℝ)) (y : ℂ × ℝ) : ℝ≥0∞ :=
  ((cut m₀ m₁ hv hS hn).κ y.2).map (fun w => rc v m₀ m₁ S (y.1 * cis w.2, w.1)) B

theorem kd_measurable {B : Set ((ℝ → ℂ) × ℝ)} (hB : MeasurableSet B) : Measurable (kd hv hS hn m₀ m₁ B) := by
  have hKB : Measurable fun z => kn hv hS hn m₀ m₁ z B := (Measure.measurable_coe hB).comp (kn_measurable hv hS hn)
  exact hKB.comp (by fun_prop : Measurable fun y : ℂ × ℝ => ((fun _ => y.1, fun _ => 0, y.2) : Tl))

theorem kn_eq (B : Set ((ℝ → ℂ) × ℝ)) (x : EntranceSample) : kn hv hS hn m₀ m₁ (circleTails n (pr v m₀ m₁ x)) B =
    kd hv hS hn m₀ m₁ B (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ))) := by
  have : (circleTails n (pr v m₀ m₁ x)).1 (-(n : ℝ)) = cis (pr v m₀ m₁ x (-(n : ℝ))) := by simp [circleTails]
  unfold kn
  rw [this]; rfl

theorem lhs {A : Set Tl} {B : Set ((ℝ → ℂ) × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x, A.indicator 1 (circleTails n (pr v m₀ m₁ x)) * B.indicator 1 (recentCircle S (pr v m₀ m₁ x)) ∂Q0 =
      ∫⁻ o, ∫⁻ ζ, ∫⁻ δ, A.indicator 1 (glue v m₀ m₁ n (neg2 o, (ζ, δ))) * kd hv hS hn m₀ m₁ B (ζ, δ)
        ∂(cut m₀ m₁ hv hS hn).sum ∂uniformPhase ∂outLaw n := by
  have hc := N73_1Fin.measurable_cis
  have hA' : Measurable (A.indicator (1 : Tl → ℝ≥0∞)) := measurable_one.indicator hA
  have hB' : Measurable (B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  have hΘ : Measurable fun y : ((Path × Path) × (ℂ × ℝ)) × ((Path × Path) × ℝ) =>
      A.indicator (1 : Tl → ℝ≥0∞) (glue v m₀ m₁ n (neg2 y.1.1, y.1.2)) *
        B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞) (rc v m₀ m₁ S (y.1.2.1 * cis y.2.2, y.2.1)) :=
    (hA'.comp (gl_measurable.comp measurable_fst)).mul (hB'.comp ((rc_measurable S).comp (by fun_prop)))
  have h := master (m₀ := m₀) (m₁ := m₁) hv hS hn hΘ
  simp only [← tails_pr, ← phase_pr, ← recent_pr] at h
  rw [h]
  refine lintegral_congr fun o => lintegral_congr fun ζ => lintegral_congr fun δ => ?_
  have hb : Measurable fun y : (Path × Path) × ℝ => B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞) (rc v m₀ m₁ S (ζ * cis y.2, y.1)) :=
    hB'.comp (push_measurable ζ)
  rw [lintegral_const_mul _ hb]
  congr 1
  unfold kd
  rw [← lintegral_indicator_one hB, lintegral_map hB' (push_measurable ζ)]

theorem rhs {A : Set Tl} {B : Set ((ℝ → ℂ) × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x, A.indicator 1 (circleTails n (pr v m₀ m₁ x)) * kn hv hS hn m₀ m₁ (circleTails n (pr v m₀ m₁ x)) B ∂Q0 =
      ∫⁻ o, ∫⁻ ζ, ∫⁻ δ, A.indicator 1 (glue v m₀ m₁ n (neg2 o, (ζ, δ))) * kd hv hS hn m₀ m₁ B (ζ, δ)
        ∂(cut m₀ m₁ hv hS hn).sum ∂uniformPhase ∂outLaw n := by
  have hA' : Measurable (A.indicator (1 : Tl → ℝ≥0∞)) := measurable_one.indicator hA
  have hΘ : Measurable fun y : ((Path × Path) × (ℂ × ℝ)) × ((Path × Path) × ℝ) =>
      A.indicator (1 : Tl → ℝ≥0∞) (glue v m₀ m₁ n (neg2 y.1.1, y.1.2)) * kd hv hS hn m₀ m₁ B y.1.2 :=
    (hA'.comp (gl_measurable.comp measurable_fst)).mul ((kd_measurable hv hS hn hB).comp (by fun_prop))
  have h := master (m₀ := m₀) (m₁ := m₁) hv hS hn hΘ
  simp only [← tails_pr, ← kn_eq hv hS hn, lintegral_const, measure_univ, mul_one] at h
  exact h

/-- **`kn` is the conditional law of the recent circle given the tail.** -/
theorem given_recent : Given (Q0.map (pr v m₀ m₁)) (circleTails n) (recentCircle S) (kn hv hS hn m₀ m₁) := by
  have hT := tails_measurable n
  have hR := recent_measurable (S : ℝ)
  have hp := pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁)
  refine N14_1.given_map hp hT hR ⟨(hT.comp hp).aemeasurable, (hR.comp hp).aemeasurable, (kn_measurable hv hS hn).aemeasurable,
    ae_of_all _ (kn_prob hv hS hn), fun A B hA hB => ?_⟩
  have hAm : MeasurableSet ((circleTails n ∘ pr v m₀ m₁) ⁻¹' A) := (hT.comp hp) hA
  have hBm : MeasurableSet ((recentCircle S ∘ pr v m₀ m₁) ⁻¹' B) := (hR.comp hp) hB
  refine Eq.trans ?_ ((lhs (m₀ := m₀) (m₁ := m₁) hv hS hn hA hB).trans ((rhs (m₀ := m₀) (m₁ := m₁) hv hS hn hA hB).symm.trans ?_))
  · show Q0 ((circleTails n ∘ pr v m₀ m₁) ⁻¹' A ∩ (recentCircle S ∘ pr v m₀ m₁) ⁻¹' B) = _
    rw [← lintegral_indicator_one (hAm.inter hBm), inter_indicator_one]
    rfl
  · rw [← lintegral_indicator hAm]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ (circleTails n ∘ pr v m₀ m₁) ⁻¹' A
    · rw [indicator_of_mem h, indicator_of_mem (show circleTails n (pr v m₀ m₁ x) ∈ A from h), Pi.one_apply, one_mul]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show circleTails n (pr v m₀ m₁ x) ∉ A from h), zero_mul]

end
end IGBlueprint.Lib.N81_3Fin
