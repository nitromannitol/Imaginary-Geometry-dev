import IGBlueprint.Lib.N29_8FibHarm
import IGBlueprint.Lib.N30_2SplitConditional
import IGBlueprint.S26Reflection

/-!
# Node 29.8, one fibre: the residual field in the chart

`reg l e t` is the part of the half plane whose projection is off the past. `res_green`: the residual field in the
chart has the Green form of `reg`. `cond_field`: the pulled mean is the conditional mean of the field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Geo
  IGBlueprint.Lib.N21_2Fin

variable {p : Seed} {θ φ : ℝ} {l : Lens} {a e : PlaneRay} {t : ℝ}

/-- The part of the half plane which projects off the past. -/
def reg (l : Lens) (e : PlaneRay) (t : ℝ) : Set ℂ := H \ l.project ⁻¹' e.trace t

theorem reg_open (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hf : Fine e) (t : ℝ) : IsOpen (reg l e t) := by
  obtain ⟨hd, -, -, -⟩ := ha.chart hb
  exact hd.continuousOn.isOpen_inter_preimage isOpen_H' (trace_closed hf t).isOpen_compl

theorem reg_eq (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e) :
    reg l e t = H \ (hp l e).track (cks l e t) := by
  ext z
  exact ⟨fun h => ⟨h.1, fun h1 => h.2 ((region hR ht h.1).2 h1)⟩, fun h => ⟨h.1, fun h1 => h.2 ((region hR ht h.1).1 h1)⟩⟩

theorem reg_energy (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hf : Fine e) {ψ : HTest} {χ : LQGMetric.TestC}
    (hP : IsPush l.project hWin ψ χ) (hχ : tsupport (χ : ℂ → ℝ) ⊆ l.physical) :
    greenCov (off a e t) χ χ = greenCov (reg l e t) ψ ψ := by
  obtain ⟨hd, hbj, hsub, ho⟩ := ha.chart hb
  have hcl := trace_closed hf t
  have hSo : IsOpen (slit a) := (slit_compl_closed ha.nice ha.fine).isOpen_compl
  let U : Window := ⟨l.physical, ho⟩
  obtain ⟨χ', hχ', -⟩ := exists_push (U := U) (V := hWin) hd hbj.injOn hbj.mapsTo ψ
  have h1 : (χ : ℂ → ℝ) = χ' := hP.unique hd hbj.injOn hχ'
  have h2 := N24_3Fin.green_push (U := U) (V := hWin) (g := l.project) hd hbj hcl
    (reg_open (p := p) ha hb hf t).isClosed_compl
    (fun z hz => ⟨fun h h' => h'.2 h, fun h => by by_contra h'; exact h ⟨hz, h'⟩⟩) hχ' hχ'
  rw [← h1] at h2
  have hreg : points hWin \ (reg l e t)ᶜ = reg l e t := by
    rw [sdiff_compl]; exact inter_eq_right.2 fun z hz => hz.1
  rw [hreg] at h2
  refine Eq.trans ?_ h2
  have h3 : off a e t \ (l.physical \ e.trace t) = (slit a \ l.physical) \ e.trace t := by
    ext z
    show (z ∈ slit a ∧ z ∉ e.trace t) ∧ ¬ (z ∈ l.physical ∧ z ∉ e.trace t) ↔ (z ∈ slit a ∧ z ∉ l.physical) ∧ z ∉ e.trace t
    tauto
  have hsub' : l.physical \ e.trace t ⊆ off a e t := sdiff_subset_sdiff_left hsub
  have hop : IsOpen (off a e t \ (l.physical \ e.trace t)) := by
    rw [h3]; exact (N4_5J.isOpen_diff_comp hSo (ha.comp hb)).sdiff hcl
  have h0 : ∀ x ∈ off a e t \ (l.physical \ e.trace t), χ x = 0 := fun x hx => by
    rw [h3] at hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx.1.2 (hχ h)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hsub').symm (ho.sdiff hcl) hop
    disjoint_sdiff_right h0 h0

variable {Ω : Type}

/-- **The residual field in the chart.** -/
theorem res_green {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω}
    {b : Ω → PlaneRay} {g D : Ω → PlaneField} (ha : Clean a)
    (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (hf : ∀ x, Fine (b x))
    (hgr : GreenGiven κ G D (fun _ => 0) fun x => off a (b x) t) :
    GreenGiven κ G (fun x => l.field p φ (g x) - l.field p φ (g x - D x)) (fun _ => 0) fun x => reg l (b x) t := by
  obtain ⟨P, h1, h2, h3, -⟩ := ha.rule hb φ
  refine ⟨aemeasurable_const, fun B hB => ⟨(fun _ => 0) ⁻¹' B, measurable_const hB, ae_of_all _ fun x => Iff.rfl⟩, fun ψ => ?_⟩
  have e1 : (fun x => cis ((l.field p φ (g x) - l.field p φ (g x - D x)) ψ)) = fun x => cis (D x (P ψ)) := by
    funext x
    congr 1
    show l.field p φ (g x) ψ - l.field p φ (g x - D x) ψ = _
    rw [h3, h3]
    show g x (P ψ) + _ - (g x (P ψ) - D x (P ψ) + _) = _
    ring
  rw [e1]
  filter_upwards [hgr.2.2 (P ψ)] with x h5
  refine h5.trans ?_
  rw [reg_energy ha hb (hf x) (h1 ψ) (h2 ψ)]
  rfl

section
variable [mΩ : MeasurableSpace Ω] {κ : Measure Ω} {b : Ω → PlaneRay} {g D : Ω → PlaneField}

/-- The pulled mean is recorded. -/
theorem mean_recorded {X : Type} [MeasurableSpace X] {c : Ω → X} (ha : Clean a)
    (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (hg : AEMeasurable g κ)
    (hD : AEMeasurable D κ) :
    Recorded κ (readSigma κ fun x => (c x, g x - D x)) (fun x => l.field p φ (g x - D x)) := by
  set F : Ω → X × PlaneField := fun x => (c x, hg.mk g x - hD.mk D x) with hF
  have h1 : Measurable fun x => hg.mk g x - hD.mk D x := N25_2.measurable_fld_iff.2 fun ψ =>
    ((LQGMetric.measurable_distOn_apply ψ).comp hg.measurable_mk).sub
      ((LQGMetric.measurable_distOn_apply ψ).comp hD.measurable_mk)
  have h2 : readSigma κ (fun x => (c x, g x - D x)) = readSigma κ F := N42_1Fin.readSigma_congr (by
    filter_upwards [hg.ae_eq_mk, hD.ae_eq_mk] with x a1 a2
    simp only [hF, a1, a2])
  rw [h2]
  have hm := measurable_field (p := p) ha hb φ
  have h3 : Measurable[readSigma κ F] fun x => l.field p φ (hg.mk g x - hD.mk D x) :=
    N42_1Fin.measurable_readSigma_of (hm.comp measurable_snd) (hm.comp h1) (ae_of_all _ fun x => rfl)
  have h4 : ∀ᵐ x ∂κ, l.field p φ (g x - D x) = l.field p φ (hg.mk g x - hD.mk D x) := by
    filter_upwards [hg.ae_eq_mk, hD.ae_eq_mk] with x a1 a2
    rw [a1, a2]
  refine ⟨⟨_, hm.comp h1, h4⟩, fun B hB => ⟨_, h3 hB, ?_⟩⟩
  filter_upwards [h4] with x hx
  rw [mem_preimage, mem_preimage, hx]

end

/-- **The pulled mean is the conditional mean.** -/
theorem cond_field {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {b : Ω → PlaneRay} {g D : Ω → PlaneField} (hG : G ≤ mΩ) (ha : Clean a)
    (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (hf : ∀ x, Fine (b x))
    (hU : LQGMetric.ZBAdmissible hWin) {m : ℂ → ℝ} (hgf : GFF κ (fun x => l.field p φ (g x)) m)
    (hrec : Recorded κ G fun x => l.field p φ (g x - D x))
    (hm : ∀ χ : LQGMetric.TestC, AEStronglyMeasurable[G] (fun x => (g x - D x) χ) κ)
    (hgr : GreenGiven κ G D (fun _ => 0) fun x => off a (b x) t) :
    IGBlueprint.ConditionalField G κ (fun x => l.field p φ (g x)) fun x => l.field p φ (g x - D x) := by
  obtain ⟨P, h1, h2, h3, -⟩ := ha.rule hb φ
  refine ⟨hG, hrec, fun ψ => ?_⟩
  have hR := res_green (p := p) (φ := φ) (g := g) ha hb hf hgr
  have hMm : AEStronglyMeasurable[G] (fun x => l.field p φ (g x - D x) ψ) κ := by
    refine ((hm (P ψ)).add (aestronglyMeasurable_const (b := ∫ z, corr p l φ z * ψ z))).congr (ae_of_all _ fun x => ?_)
    exact (h3 _ ψ).symm
  have hfm : Measurable fun x => l.field p φ (g x) ψ := (LQGMetric.measurable_distOn_apply ψ).comp hgf.2.1
  have hfi : Integrable (fun x => l.field p φ (g x) ψ) κ := by
    have hX0 := (hgf.2.2.gaussian.hasGaussianLaw_eval ψ).memLp_two.integrable one_le_two
    refine (hX0.add (integrable_const (∫ z, m z * ψ z))).congr (Eventually.of_forall fun x => ?_)
    show l.field p φ (g x) ψ - (∫ z, m z * ψ z) + (∫ z, m z * ψ z) = _
    exact sub_add_cancel _ _
  obtain ⟨hi, h0⟩ := N30_2SplitConditional.residual_condExp_zero hU hG
    (A := fun x => (⟨reg l (b x) t, reg_open (p := p) ha hb (hf x) t⟩ : Window))
    (ae_of_all _ fun x z hz => hz.1) hR ψ (hfm.aemeasurable.sub (hMm.mono hG).aemeasurable)
  have hMi : Integrable (fun x => l.field p φ (g x - D x) ψ) κ := (hfi.sub hi).congr (ae_of_all _ fun x => by
    show l.field p φ (g x) ψ - (l.field p φ (g x) ψ - l.field p φ (g x - D x) ψ) = _
    ring)
  have h5 := condExp_add (m := G) hMi hi
  have e1 : (fun x => l.field p φ (g x) ψ) = (fun x => l.field p φ (g x - D x) ψ) +
      fun x => (l.field p φ (g x) - l.field p φ (g x - D x)) ψ := by
    funext x
    show _ = _ + (l.field p φ (g x) ψ - l.field p φ (g x - D x) ψ)
    ring
  rw [e1]
  filter_upwards [h5, h0, condExp_of_aestronglyMeasurable' hG hMm hMi] with x c1 c2 c3
  rw [c1, Pi.add_apply, c2, c3, Pi.zero_apply, add_zero]

end IGBlueprint.Lib.N29_8Fib
