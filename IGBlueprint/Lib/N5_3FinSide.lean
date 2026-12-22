import IGBlueprint.Lib.N5_3FinCond
import IGBlueprint.Lib.N5_3FinReads
import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N37_3GreenPot

/-! One sampling order: the law of the triple (first curve, second curve, field). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR

variable {σ : Side} {c y : Curve} {k e b : ℝ} {w₁ w₂ : Word}

/-- The shift carries the field of the first word to the field of the second. -/
theorem field_shift (hoff : Off k e w₁ w₂) :
    (w₁.field k).map (fun u => shift u e) = w₂.field k := by
  have hm₁ := N37_3.mean_spec k w₁
  have hm₂ := N37_3.mean_spec k w₂
  have hc : LocallyIntegrableOn (fun _ : ℂ => e) (points hWin) :=
    continuousOn_const.locallyIntegrableOn hWin.isOpen.measurableSet
  have h1 := N37_3Kr.gffLaw_map_add (N37_3.locInt_mean k w₁) hc
  have hs : InteractingSLE.IsBoundedHarmonicExtension (fun x => w₁.heights k x + e) w₁.marks
      (w₁.mean k + fun _ => e) := by
    obtain ⟨a1, ⟨C, hC⟩, a3⟩ := hm₁
    exact ⟨fun z hz => (a1 z hz).add (InnerProductSpace.harmonicAt_const _),
      ⟨C + |e|, fun z hz => (abs_add_le _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => (a3 x hx).add_const e⟩
  have he := ext_unique (N5_3.marks_finite w₁) (N5_3.marks_finite w₂) hs hm₂
    ((N5_3.marks_finite w₁).union (N5_3.marks_finite w₂)) fun x hx => (hoff x hx).symm
  refine Eq.trans h1 (N37_3Gr.gffLaw_congr_int fun φ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · have h3 := he (φ.tsupport_subset hz)
    change w₁.mean k z + e = w₂.mean k z at h3
    show (w₁.mean k z + e) * φ z = w₂.mean k z * φ z
    rw [h3]
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem measurable_shiftPair (e : ℝ) :
    Measurable fun x : Curve × HField => (x.1, shift x.2 e) := by
  have h : Measurable fun u : HField => shift u e := N25_2.measurable_add_fld _
  exact measurable_fst.prodMk (h.comp measurable_snd)

/-- One order of sampling. -/
structure Order (k : ℝ) (w₁ w₂ : Word) (b e : ℝ) (σ : Side) (κ : Kernel Curve Curve)
    (N : Kernel (Curve × Curve) HField) (g : (Curve × Curve) × ℂ → ℝ) (d : ℝ) (S : Set HField) :
    Prop where
  hk : ordinary k
  legal₁ : w₁.legal
  legal₂ : w₂.legal
  hb : -2 < b
  off : Off k e w₁ w₂
  eq : e = -(σ.sign * lam k * (2 + b))
  markov : IsMarkovKernel κ
  holder : ∀ᵐ c ∂chordal k w₁, HolderLaw k w₂ σ b c (κ c)
  markovN : IsMarkovKernel N
  kernelizes : Kernelizes N g d S
  measG : Measurable g
  measS : MeasurableSet S
  fieldS : ∀ᵐ x ∂paired k w₁, x.2 ∈ S
  pairs : ∀ᵐ x ∂(chordal k w₁ ⊗ₘ κ), x ∈ ThinPair d ∧ Duo x.1 x.2 σ ∧
    Joint k w₁ w₂ e x.1 x.2 σ fun z => g (x, z)

namespace Order

variable {κ : Kernel Curve Curve} {N : Kernel (Curve × Curve) HField}
  {g : (Curve × Curve) × ℂ → ℝ} {d : ℝ} {S : Set HField}

/-- **The fibres of one order of sampling.** -/
theorem fibre (h : Order k w₁ w₂ b e σ κ N g d S) [IsFiniteMeasure (paired k w₁)] :
    ∀ᵐ c ∂chordal k w₁, ((κ ⊗ₖ N) c).map Prod.snd = (paired k w₁).condKernel c ∧
      ReadsSecond k σ w₂ b c (((κ ⊗ₖ N) c).map fun x => (x.1, shift x.2 e)) := by
  have := h.markov
  have := h.markovN
  have : IsProbabilityMeasure (chordal k w₁) :=
    StageLaw.isProbabilityMeasure_chordal h.hk.1 h.legal₁.1
  obtain ⟨M, -, hM⟩ := single_char h.hk h.legal₁
  have hS : ∀ᵐ c ∂chordal k w₁, ∀ᵐ u ∂(paired k w₁).condKernel c, u ∈ S := by
    have h1 := h.fieldS
    rw [← (paired k w₁).disintegrate (paired k w₁).condKernel] at h1
    rw [← N4_5ZT.paired_fst h.hk.1 h.legal₁.1]
    exact Measure.ae_ae_of_ae_compProd h1
  filter_upwards [hM, hS, h.holder, ae_ready h.hk h.legal₁ σ, Measure.ae_ae_of_ae_compProd h.pairs]
    with c hMc hSc hHc hrc hpc
  obtain ⟨-, hMp, hF, hχ⟩ := hMc
  have F : Fiber k w₁ w₂ b e σ c ((paired k w₁).condKernel c) :=
    ⟨h.hk, inferInstance, h.legal₁, h.legal₂, h.hb, h.off, h.eq, hrc.1, hrc.2, hF⟩
  have hκ : κ c = ((paired k w₁).condKernel c).map (draw k w₂ b e σ F.good) := by
    rw [F.map_draw]
    exact holder_unique h.hk F.good h.legal₂ h.hb hHc
  rw [hκ] at hpc
  have hpd := ae_of_ae_map F.measurable_draw.aemeasurable hpc
  have hloc := hpc.mono fun y hy => (joint_continuous hy.2.2 hy.2.1 h.legal₂ h.hb h.eq).locallyIntegrableOn
    (μ := volume) (off2 (c, y)).isOpen.measurableSet
  have hdis := F.disintegrate hMp hχ h.measG h.kernelizes h.measS hSc hloc (hpd.mono fun u hu => hu.1)
    (hpd.mono fun u hu => hu.2)
  have hK : (κ ⊗ₖ N) c = ((paired k w₁).condKernel c).map fun u => (draw k w₂ b e σ F.good u, u) := by
    rw [Kernel.compProd_apply_eq_compProd_sectR, hdis, ← hκ]
    rfl
  have hT : Measurable fun u => (draw k w₂ b e σ F.good u, u) := F.measurable_draw.prodMk measurable_id
  constructor
  · rw [hK, Measure.map_map measurable_snd hT]
    exact Measure.map_id
  · rw [hK, Measure.map_map (measurable_shiftPair e) hT]
    exact F.readsSecond

/-- The first curve and the field have the paired law. -/
theorem paired_first (h : Order k w₁ w₂ b e σ κ N g d S) :
    ((chordal k w₁ ⊗ₘ κ) ⊗ₘ N).map (fun x => (x.1.1, x.2)) = paired k w₁ := by
  have := h.markov
  have := h.markovN
  have : IsProbabilityMeasure (paired k w₁) := isProb_paired h.hk (N5_2.ready_of_legal h.legal₁)
  have : IsProbabilityMeasure (chordal k w₁) :=
    StageLaw.isProbabilityMeasure_chordal h.hk.1 h.legal₁.1
  have e1 : ((chordal k w₁ ⊗ₘ κ) ⊗ₘ N).map (fun x => (x.1.1, x.2)) =
      (chordal k w₁ ⊗ₘ (κ ⊗ₖ N)).map (Prod.map id Prod.snd) := by
    rw [← Measure.compProd_assoc', Measure.map_map (measurable_id.prodMap measurable_snd)
      MeasurableEquiv.prodAssoc.measurable]
    rfl
  rw [e1, ← Measure.compProd_map measurable_snd]
  have e2 : chordal k w₁ ⊗ₘ ((κ ⊗ₖ N).map Prod.snd) = chordal k w₁ ⊗ₘ (paired k w₁).condKernel := by
    refine Measure.compProd_congr ?_
    filter_upwards [h.fibre] with c hc
    rw [Kernel.map_apply _ measurable_snd]
    exact hc.1
  rw [e2]
  conv_rhs => rw [← (paired k w₁).disintegrate (paired k w₁).condKernel]
  rw [Measure.fst, N4_5ZT.paired_fst h.hk.1 h.legal₁.1]

end Order
end IGBlueprint.Lib.N5_3Fin
