import IGBlueprint.Lib.N40_2RepTurnA

/-!
# Node 40.2, repaired form: full turns of a word with many places

`dlaw_turn`: the coupled law of the word `tw (2πm) a` is the image of the coupled law of `a` under the full turn of the path
and the shift of the field. `turn_read`: the path which is read from the shifted field is the turned path.
The proofs are those of `N21_2FinShift` with the general word in the place of the reciprocal one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric
open IGBlueprint.Lib.N21_2Fin (KernelData recordStop_const pastChar)

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {a : CircleWord}

theorem exists_kernelData' (hL : DiskKernels q b C L) (ha : a.ordered)
    (hl : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, r.life = ⊤) : ∃ M, KernelData q b C L a M := by
  have hp := hL.1.2 _ ha
  obtain ⟨⟨h1, h2⟩, -, M, hM, hτ⟩ := hL.2 _ ha
  have hlife : ∀ᵐ x ∂L a, x.1.life = ⊤ := by
    rw [← h1] at hl
    exact ae_of_ae_map measurable_fst.aemeasurable hl
  have hr : ∀ τ : Radial → ℝ≥0, (L a).restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life} = L a := fun τ =>
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hlife] with x h
      show _ < _
      rw [h]; exact ENNReal.coe_lt_top)
  refine ⟨M, hp, h1, h2, hM, fun τ h => ?_, fun τ h => ?_, fun τ h => ?_⟩
  · have := (hτ τ h).1; simp only [hr] at this; exact this
  · have := (hτ τ h).2.1; simp only [hr] at this; exact this
  · have := (hτ τ h).2.2; simp only [hr] at this; exact this

/-- The amount of the shift. -/
def per (q : ℝ) (a : CircleWord) : ℝ := (a.total + 2) * π / Real.sqrt q

theorem against_tw (hq : 0 < q) (m : ℤ) (φ : DiskTest) :
    against ((tw (2 * π * m) a).harmonic q C) φ = against (a.harmonic q C) φ - m * per q a * mass φ := by
  have hi : Integrable fun z => a.harmonic q C z * φ z :=
    N21_2Fin.integrable_mul_test (contOn_harmonic a q C) φ
  unfold against
  simp only [harmonic_tw m hq, sub_mul]
  rw [integral_sub hi ((N21_2Fin.integrable_test φ).const_mul _), integral_const_mul]
  rfl

variable {M M' : Radial → ℝ≥0 → DiskField}

theorem mean_tw (hq : 0 < q) (ha : a.ordered) (m : ℤ) (h : KernelData q b C L a M)
    (h' : KernelData q b C L (tw (2 * π * m) a) M') (φ : DiskTest) (t : ℝ≥0) :
    ∀ᵐ r ∂radial q (b / Real.sqrt q) a,
      M' (turnA a.data.length (2 * π * m) r) t φ = M r t φ - m * per q a * mass φ := by
  have := h.prob
  have := h'.prob
  let S : CircleWord → ℕ → Radial → ℝ := fun a => predictableSum
    (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t) (fun _ => (t : ℝ≥0∞))
  have h1 : TendstoInMeasure (radial q (b / Real.sqrt q) a) (S a) atTop
      (fun r => against (a.harmonic q C) φ - M r t φ) := by
    rw [← h.fst]
    exact N21_2Fin.tendstoInMeasure_fst ((h.mart _ (recordStop_const t)).1 φ)
  have h2 : TendstoInMeasure (radial q (b / Real.sqrt q) (tw (2 * π * m) a)) (S (tw (2 * π * m) a)) atTop
      (fun r => against ((tw (2 * π * m) a).harmonic q C) φ - M' r t φ) := by
    rw [← h'.fst]
    exact N21_2Fin.tendstoInMeasure_fst ((h'.mart _ (recordStop_const t)).1 φ)
  have h3 : TendstoInMeasure (radial q (b / Real.sqrt q) a) (S a) atTop
      (fun r => against ((tw (2 * π * m) a).harmonic q C) φ - M' (turnA a.data.length (2 * π * m) r) t φ) := by
    intro ε hε
    refine (h2 ε hε).congr fun n => ?_
    have hme : MeasurableEmbedding (turnA a.data.length (2 * π * m)) := by
      let E : Radial ≃ᵐ Radial :=
        { toFun := turnA a.data.length (2 * π * m), invFun := turnA a.data.length (-(2 * π * m))
          left_inv := fun r => by rw [turnA_turnA, add_neg_cancel, turnA_zero]
          right_inv := fun r => by rw [turnA_turnA, neg_add_cancel, turnA_zero]
          measurable_toFun := measurable_turnA _ _, measurable_invFun := measurable_turnA _ _ }
      exact E.measurableEmbedding
    rw [radial_tw hq ha]
    refine (hme.map_apply _ _).trans (congrArg _ ?_)
    ext r
    show _ ≤ edist (S _ n (turnA a.data.length (2 * π * m) r)) _ ↔ _ ≤ edist (S _ n r) _
    have e : S (tw (2 * π * m) a) n (turnA a.data.length (2 * π * m) r) = S a n r := by
      have e1 : ∀ s, (turnA a.data.length (2 * π * m) r).innovation (tw (2 * π * m) a) q b s =
          r.innovation a q b s := fun s => innovation_turnA r q b s
      simp only [S, predictableSum, poisson_turnA, e1]
    rw [e]
  filter_upwards [tendstoInMeasure_ae_unique h1 h3] with r hr
  rw [against_tw hq] at hr
  linarith

/-- **The disk kernels under full turns.** -/
theorem kernel_tw (hL : DiskKernels q b C L) (hq : 0 < q) (ha : a.ordered)
    (hg : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, r.life = ⊤ ∧ r ∈ N21_3.Cset) (m : ℤ) :
    L (tw (2 * π * m) a) = (L a).map fun x =>
      (turnA a.data.length (2 * π * m) x.1, shift x.2 (-(m * per q a))) := by
  have hg' : ∀ᵐ r ∂radial q (b / Real.sqrt q) (tw (2 * π * m) a), r.life = ⊤ ∧ r ∈ N21_3.Cset := by
    rw [radial_tw hq ha]
    refine (ae_map_iff (measurable_turnA _ _).aemeasurable
      ((OneUnique.measurable_life (measurableSet_singleton _)).inter N21_3.measurableSet_Cset)).2 ?_
    filter_upwards [hg] with r hr
    exact ⟨hr.1, continuous_turnA_iff.2 hr.2⟩
  obtain ⟨M, h⟩ := exists_kernelData' hL ha (hg.mono fun r h => h.1)
  obtain ⟨M', h'⟩ := exists_kernelData' hL (ordered_tw.2 ha) (hg'.mono fun r h => h.1)
  have := h.prob
  have := h'.prob
  set d : ℝ := m * per q a with hd
  let Φ : DiskPair → DiskPair := fun x => (turnA a.data.length (2 * π * m) x.1, shift x.2 (-d))
  have hΦ : Measurable Φ := ((measurable_turnA _ _).comp measurable_fst).prodMk
    ((N25_2.measurable_add_fld _).comp measurable_snd)
  have : IsProbabilityMeasure ((L a).map Φ) := (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  refine N21_2Fin.diskPair_ext (Q := (L a).map Φ) ?_ ?_ fun φ t B hB => ?_
  · rw [← h'.fst] at hg'
    exact ae_of_ae_map measurable_fst.aemeasurable hg'
  · have hS : MeasurableSet {x : DiskPair | x.1.life = ⊤ ∧ x.1 ∈ N21_3.Cset} :=
      measurable_fst ((OneUnique.measurable_life (measurableSet_singleton _)).inter N21_3.measurableSet_Cset)
    refine (ae_map_iff hΦ.aemeasurable hS).2 ?_
    rw [← h.fst] at hg
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hg] with x hx
    exact ⟨hx.1, continuous_turnA_iff.2 hx.2⟩
  have hm : Measurable fun r : Radial => r.past t := N20_1Z.measurable_past t
  have hset : Φ ⁻¹' (Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B)) =
      Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' (turnQ a.data.length (2 * π * m) ⁻¹' B)) := rfl
  rw [h'.char_past φ t hB, setIntegral_map (f := fun x : DiskPair => cis (x.2 φ))
    (measurable_fst (hm hB))
    ((N21_2Fin.measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable hΦ.aemeasurable, hset]
  have e1 : ∀ x : DiskPair, cis ((Φ x).2 φ) = cis (x.2 φ) * cis (-d * mass φ) := by
    intro x
    show cis (shift x.2 (-d) φ) = _
    rw [N21_2Fin.shift_apply, N21_2.cis_add]
  simp only [e1]
  rw [integral_mul_const, h.char_past φ t (measurable_turnQ _ _ hB), ← integral_mul_const,
    radial_tw hq ha, setIntegral_map (hm hB) (by
      rw [← radial_tw hq ha]; exact h'.pastChar_meas φ t) (measurable_turnA _ _).aemeasurable]
  refine setIntegral_congr_ae (hm (measurable_turnQ _ _ hB)) ?_
  filter_upwards [mean_tw hq ha m h h' φ t] with r hr _
  unfold pastChar charGaussian
  rw [hr, residual_turnA, ← hd]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The reading of the path -/

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

theorem per_stage (hs : Stage p S j θ) (hS : shape a = S) : per p.q a = p.r := by
  unfold per Seed.r lam InteractingSLE.sleLambda
  rw [hs.shp.total hS]; ring

theorem shape_tw (c : ℝ) (a : CircleWord) : shape (tw c a) = shape a := by
  unfold shape tw; simp [Function.comp_def]

theorem fieldLaw_tw (hq : 0 < p.q) (hs : Stage p S j θ) (hS : shape a = S) (m : ℤ) :
    fieldLaw p (tw (2 * π * m) a) = (fieldLaw p a).map fun g => shift g (-(m * p.r)) := by
  unfold fieldLaw
  rw [N29_8Prop.gffLaw_shift greenian_dWin (contOn_harmonic _ _ _)]
  congr 1
  funext z
  rw [harmonic_tw m hq]
  show _ - m * per p.q a = _
  rw [per_stage hs hS]; ring

/-- **The path of the shifted field is the turned path.** -/
theorem turn_read {F : CircleWord → DiskField → Radial} (hF : Choice p F) (hp : p.sector K) (hs : Stage p S j θ)
    (hS : shape a = S) (ho : a.ordered) (m : ℤ) :
    ∀ᵐ b ∂fieldLaw p a, F (tw (2 * π * m) a) (shift b (-(m * p.r))) = turnA S.length (2 * π * m) (F a b) := by
  have hq : 0 < p.q := hp.2.2.1.1
  have ho' : (tw (2 * π * m) a).ordered := ordered_tw.2 ho
  have hl := (hs.strict hp hS ho).legal
  have hl' := (hs.strict hp ((shape_tw _ _).trans hS) ho').legal
  have hg : ∀ᵐ r ∂radial p.q (p.b / Real.sqrt p.q) a, r.life = ⊤ ∧ r ∈ N21_3.Cset := by
    filter_upwards [hs.ae_from hp hS ho] with d hd
    exact ⟨hd.reg.life, hd.reg.cont⟩
  have h1 := kernel_tw (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq) hq ho hg m
  rw [per_stage hs hS, ← shape_length hS] at h1
  have hΦ : Measurable fun x : DiskPair => (turnA S.length (2 * π * m) x.1, shift x.2 (-(m * p.r))) :=
    ((measurable_turnA _ _).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)
  have h2 := (hF.ver _ hl').2
  rw [show diskK p.q p.b p.C (tw (2 * π * m) a) = _ from h1] at h2
  have h3 := ae_read hF hq ho hl (ae_of_ae_map hΦ.aemeasurable h2)
  filter_upwards [h3] with b hb
  exact hb.symm.symm

end IGBlueprint.Lib.N40_2Rep
