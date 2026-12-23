import IGBlueprint.Lib.N72_7FinAbsDefs
import IGBlueprint.Lib.N64_2FinTyp
import IGBlueprint.Lib.N65_4FinJ2
import IGBlueprint.Lib.N66_1FinLaw
import IGBlueprint.Lib.N69_2FinRdm
import IGBlueprint.Lib.N63_1FinMeb

/-!
# Node 72.7, `AbvSide`: the first half of `AbsLoc`

`tri_ae`: for each legal word and each `K > 4` the walks from the target are almost surely the two sides of the chord `crd`. `wide_walk`: these walks are measurable for a random
legal word. `wide_tri`: so the fields for which the walks are the two sides are a `Wide` set. In `AbsLoc` this is the part which does not speak of `wlk`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N47_2Fin.Wal (Tri UM wk)
open IGBlueprint.Lib.N40_1Fin (fk)
open IGBlueprint.Lib.N72_3Fin (Fit T)

variable {K : ℝ} {w : Word}

/-- The walk from the target of the chord, in the outward coordinate. -/
def twk (K : ℝ) (s : Side) (q : (Word × ℝ) × HField) : Curve := wk (dual K) (q.1.1.outerSteps K) s (centeredOut (dual K) q.2)

/-- **The walks from the target are the sides of the chord.** -/
theorem tri_ae (hK : 4 < K) (hw : w.legal) (τ : ℝ) : ∀ᵐ g ∂w.field K, Tri (twk K .left ((w, τ), g)) (twk K .right ((w, τ), g)) (crd K w g) := by
  have h1 := Wal.tri_fixed hK (tipSteps_valid _ _) (N64_2Fin.base_permits hK hw)
  rw [N64_2Fin.base_law hK, N64_2Fin.base_inner hK] at h1
  have h2 := N65_4Fin.out_ae w h1
  have h3 := N64_2Fin.same_ae hK hw (P := w.field K) (A := fun g => g) ⟨aemeasurable_id, Measure.map_id⟩
  filter_upwards [h2, h3] with g g1 g2
  have e := congrFun (N64_2Fin.base_wks (v := w) hK) (centeredOut (dual K) g)
  have e1 : wk (dual K) _ .left (centeredOut (dual K) g) = wk (dual K) (w.outerSteps K) .left _ := congrArg Prod.fst e
  have e2 : wk (dual K) _ .right (centeredOut (dual K) g) = wk (dual K) (w.outerSteps K) .right _ := congrArg Prod.snd e
  rw [N66_1Fin.in_out, g2] at g1
  show Tri (wk _ _ _ _) (wk _ _ _ _) _
  rw [← e1, ← e2]
  exact g1

theorem meas_crd (K : ℝ) : Measurable fun q : (Word × ℝ) × HField => crd K q.1.1 q.2 :=
  Wal.jointGraph_spec.1.comp ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_snd)

/-! ### A random word -/

theorem uncountable_field : Uncountable HField := by
  obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one (V := hWin) ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp⟩
  have h : Function.Injective fun c : ℝ => IGBlueprint.shift (0 : HField) c := fun a b e => by
    have h1 := congrArg (fun g : HField => g φ) e
    have h2 : (IGBlueprint.shift (0 : HField) a) φ = (IGBlueprint.shift (0 : HField) b) φ := h1
    rwa [N25_2Pin.shift_apply, N25_2Pin.shift_apply, hφ, mul_one, mul_one, add_right_inj] at h2
  exact h.uncountable

theorem outer_permits' (hK : 4 < K) (hw : w.legal) : (w.outerSteps K).permits (dual K) tipPlan := by
  have := outer_permits hK hw (x₀ := 0) (Or.inl rfl) (u := tipPlan) fun i hi => by
    obtain ⟨s, rfl⟩ := mem_tipPlan hi; exact abs_θ s
  rwa [N47_2FinTip.moved_zero] at this

/-- The word and the field coded as one field. -/
theorem exists_code : Nonempty (((Word × ℝ) × HField) ≃ᵐ HField) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hu := uncountable_field
  have hn : Nonempty (Word × ℝ) := ⟨(⟨[], []⟩, 0)⟩
  have h2 : Uncountable ((Word × ℝ) × HField) := (Prod.mk_right_injective hn.some).uncountable
  exact ⟨PolishSpace.measurableEquivOfNotCountable (not_countable_iff.2 h2) (not_countable_iff.2 hu)⟩

/-- **The walks are measurable for a random legal word.** -/
theorem wide_walk (hK : 4 < K) (s : Side) {μ : Measure (Word × ℝ)} [IsFiniteMeasure μ] (hμ : ∀ᵐ a ∂μ, a.1.legal) :
    AEMeasurable (twk K s) (μ ⊗ₘ fk K Prod.fst measurable_fst) := by
  obtain ⟨e⟩ := exists_code
  set η : Kernel (Word × ℝ) HField := fk K Prod.fst measurable_fst with hη
  set M := μ ⊗ₘ η with hM
  let κ : Kernel (Word × ℝ) HField := (Kernel.id ×ₖ η).map e
  have hκ : ∀ a, κ a = (η a).map fun h => e (a, h) := fun a => by
    show ((Kernel.id ×ₖ η).map e) a = _
    rw [Kernel.map_apply _ e.measurable, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map e.measurable measurable_prodMk_left]
    rfl
  have hma : ∀ a, Measurable fun h : HField => e (a, h) := fun a => e.measurable.comp measurable_prodMk_left
  have hold : Measurable fun g => (e.symm g).1 := measurable_fst.comp e.symm.measurable
  have hfst : (M.map e).map (fun g => (e.symm g).1) = μ := by
    rw [Measure.map_map hold e.measurable]
    have : (fun g => (e.symm g).1) ∘ e = Prod.fst := funext fun q => by simp
    rw [this]; exact Measure.fst_compProd μ η
  have hae : ∀ {p : Word × ℝ → Prop}, (∀ᵐ a ∂μ, p a) → ∀ᵐ g ∂M.map e, p (e.symm g).1 := fun h => by
    rw [← hfst] at h; exact ae_of_ae_map hold.aemeasurable h
  have hR : N69_2Fin.Rdm (M.map e) (dual K) (fun g => (e.symm g).1) (fun a => κ a) (fun g => (e.symm g).1.1.outerSteps K)
      (fun g => centeredOut (dual K) (e.symm g).2) := by
    refine ⟨⟨hold.aemeasurable, aemeasurable_id, κ.measurable.aemeasurable, ae_of_all _ fun a => ?_, fun A C hA hC => ?_⟩,
      ae_of_all _ fun g => outerSteps_valid K _, ?_, ((N56_9Fin.meas_out (dual K)).comp (measurable_snd.comp e.symm.measurable)).aemeasurable,
      ae_of_all _ fun g => ?_, ae_of_all _ fun g => ?_⟩
    · show IsProbabilityMeasure (κ a)
      rw [hκ]; exact (Measure.isProbabilityMeasure_map_iff (hma a).aemeasurable).2 inferInstance
    · have hS : MeasurableSet {q : (Word × ℝ) × HField | q.1 ∈ A ∧ e q ∈ C} := (measurable_fst hA).inter (e.measurable hC)
      have e1 : (M.map e) {g | (e.symm g).1 ∈ A ∧ id g ∈ C} = ∫⁻ a, η a (Prod.mk a ⁻¹' {q | q.1 ∈ A ∧ e q ∈ C}) ∂μ := by
        have h0 : MeasurableSet {g : HField | (e.symm g).1 ∈ A ∧ id g ∈ C} := (hold hA).inter hC
        rw [Measure.map_apply e.measurable h0, ← Measure.compProd_apply hS]
        congr 1; ext q; simp
      have e2 : ∫⁻ g in (fun g => (e.symm g).1) ⁻¹' A, κ (e.symm g).1 C ∂M.map e = ∫⁻ a in A, κ a C ∂μ := by
        conv_rhs => rw [← hfst]
        exact (setLIntegral_map hA (κ.measurable_coe hC) hold).symm
      rw [e1, e2, ← lintegral_indicator hA]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ A
      · rw [indicator_of_mem ha, hκ, Measure.map_apply (hma a) hC]
        congr 1; ext h; simp [ha]
      · rw [indicator_of_notMem ha]
        have : Prod.mk a ⁻¹' {q : (Word × ℝ) × HField | q.1 ∈ A ∧ e q ∈ C} = ∅ := by ext h; simp [ha]
        rw [this, measure_empty]
    · refine ((N63_1Fin.meas_words' (dual_flowing hK).1 (fun a : Word × ℝ => outerSteps_valid K a.1) fun x => ?_).comp hold).aemeasurable
      show Measurable fun a : Word × ℝ => -(a.1.heights K (-x⁻¹)) + (if x < 0 then -(-π * chi (dual K)) else -π * chi (dual K))
      exact (N42_1Fin.measurable_heights measurable_fst _ measurable_const).neg.add_const _
    · show ∀ᵐ g' ∂κ (e.symm g).1, _
      rw [hκ]
      have h1 : ∀ᵐ g' ∂(η (e.symm g).1).map (fun h => e ((e.symm g).1, h)), (e.symm g').1 = (e.symm g).1 :=
        (ae_map_iff (hma _).aemeasurable (hold (measurableSet_singleton _))).2 (ae_of_all _ fun h => by simp)
      exact h1.mono fun g' h => by rw [h]
    · have hc : Measurable fun g' => centeredOut (dual K) (e.symm g').2 := (N56_9Fin.meas_out (dual K)).comp (measurable_snd.comp e.symm.measurable)
      refine ⟨hc.aemeasurable, ?_⟩
      show (κ (e.symm g).1).map _ = _
      rw [hκ, Measure.map_map hc (hma _), ← N56_9Fin.out_law]
      have : ((fun g' => centeredOut (dual K) (e.symm g').2) ∘ fun h => e ((e.symm g).1, h)) = centeredOut (dual K) := funext fun h => by simp
      rw [this]; rfl
  have h1 := hR.walk (dual_flowing hK) (side_valid s) (hae (hμ.mono fun a ha => permits_mono (outer_permits' hK ha) (side_sub s)))
  have h2 := h1.comp_measurable e.measurable
  exact h2.congr (ae_of_all _ fun q => by simp [twk, wk])

/-- **For a random legal word the walks are the sides, up to a null set which is measurable.** -/
theorem wide_tri (hK : 4 < K) : Wide K {q | Tri (twk K .left q) (twk K .right q) (crd K q.1.1 q.2)} := by
  intro μ _ hμ
  exact Wal.um_tri.pre (f := fun q => (twk K .left q, twk K .right q, crd K q.1.1 q.2))
    ((wide_walk hK .left hμ).prodMk ((wide_walk hK .right hμ).prodMk (meas_crd K).aemeasurable))

/-! ### The open half of `AbsLoc` -/

/-- **The walk near its start is read from the field there** (one word, no cone). `A` is full for the constant data. For almost every field of the word, the walk from the target
is near `0` the walk `wlk` in each field of `A` with the same restriction. -/
def AbsNear : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ ρ : ℚ, 0 < ρ → ρ < 1 → ∃ A : Set HField, (∀ᵐ G ∂(flat p).law, G ∈ A) ∧
  ∃ Q : Set ((Word × ℝ) × HField), Wide p.K Q ∧
    (∀ (w : Word) (τ : ℝ), w.legal → Clean p w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) ∧
    ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → Clean p w ρ τ → ((w, τ), g) ∈ Q →
      Tri (twk p.K .left ((w, τ), g)) (twk p.K .right ((w, τ), g)) (crd p.K w g) →
        ∀ G ∈ A, Reads (dual p.K) ρ τ (restrictField cap G) g → (wlk p G).Simple ∧ halfChord (wlk p G) ∧
          ∀ c ∈ Ioc (0 : ℝ) 1, ((twk p.K .left ((w, τ), g)).part 0 c).trace ⊆ kh ρ τ '' (pt '' Metric.ball 0 (1 / 8) ∩ closure half) →
            ∃ σ ∈ Ioc (0 : ℝ) 1, ((wlk p G).part 0 σ).trace ⊆ pt '' Metric.ball 0 (1 / 4) ∧
              ((wlk p G).part 0 σ).map (kh ρ τ) = (twk p.K .left ((w, τ), g)).part 0 c

theorem absLoc_of (h : AbsNear) : AbsLoc := by
  intro p hp hc ρ h0 h1
  obtain ⟨A, hA, Q, q1, q2, q3⟩ := h p hp hc ρ h0 h1
  have hK : 4 < p.K := hp.1.1
  refine ⟨A, hA, Q ∩ {q | Tri (twk p.K .left q) (twk p.K .right q) (crd p.K q.1.1 q.2)}, fun μ m1 m2 => (q1 μ m1 m2).inter (wide_tri hK μ m1 m2),
    fun w τ hw hC => ?_, fun w τ g hw hC hg => ⟨_, ⟨_, hg.2⟩, q3 w τ g hw hC hg.1 hg.2⟩⟩
  filter_upwards [q2 w τ hw hC, tri_ae hK hw τ] with g g1 g2 using ⟨g1, g2⟩

end IGBlueprint.Lib.N72_7Fin
