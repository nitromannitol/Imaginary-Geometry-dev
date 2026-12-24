import IGBlueprint.Lib.N78_MyvMea

/-!
# Node 78.1, `WorldStepC joinedH`: the experiment with two landings of gap zero, as a kernel

`N78_MyvMea` with one more condition: `expBoth` asks the landing with gap zero of BOTH auxiliaries. `both_aem`, `both_measure`: it is a.e. measurable in the pair, and a measure in
the event. **`both_kernel`**: so it is one kernel.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mzi
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mof
open IGBlueprint.Lib.N78_Mxv (Four Same sj measurable_sj good_sj aem_fibre kernel_of_sets)
open IGBlueprint.Lib.N78_Myv (Lnd lnd_meas lands_joint)

attribute [-instance] IGBlueprint.curveTopology

/-- `rays_aem` with one more condition on each ray. -/
theorem rays_aem_two {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {κ₁ κ₂ : Kernel X Ray} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {I₁ I₂ : X × Ray → Curve} {T₁ T₂ : X → Curve} {U U₂ : X → ℂ} (h₁ : AEMeasurable I₁ (μ ⊗ₘ κ₁)) (h₂ : AEMeasurable I₂ (μ ⊗ₘ κ₂))
    (t₁ : AEMeasurable T₁ μ) (t₂ : AEMeasurable T₂ μ) (hU : AEMeasurable U μ) (hU₂ : AEMeasurable U₂ μ)
    {L : Set (ℂ × Ray)} (hL : MeasurableSet L) {B : Set Four} (hB : MeasurableSet B) :
    AEMeasurable (fun x => ((κ₁ x).prod (κ₂ x)) {γ | (U x, γ.1) ∈ L ∧ (U₂ x, γ.2) ∈ L ∧ (T₁ x, I₁ (x, γ.1), I₂ (x, γ.2), T₂ x) ∈ B}) μ := by
  have hD : MeasurableSet {q : X × (Ray × Ray) | (hU.mk U q.1, q.2.1) ∈ L ∧ (hU₂.mk U₂ q.1, q.2.2) ∈ L ∧
      (t₁.mk T₁ q.1, h₁.mk I₁ (q.1, q.2.1), h₂.mk I₂ (q.1, q.2.2), t₂.mk T₂ q.1) ∈ B} :=
    N78_Bon.meas_and (((hU.measurable_mk.comp measurable_fst).prodMk measurable_snd.fst) hL) (N78_Bon.meas_and (((hU₂.measurable_mk.comp measurable_fst).prodMk measurable_snd.snd) hL)
      (((t₁.measurable_mk.comp measurable_fst).prodMk ((h₁.measurable_mk.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        ((h₂.measurable_mk.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk (t₂.measurable_mk.comp measurable_fst)))) hB))
  refine ⟨_, Kernel.measurable_kernel_prodMk_left (κ := κ₁ ×ₖ κ₂) hD, ?_⟩
  filter_upwards [t₁.ae_eq_mk, t₂.ae_eq_mk, hU.ae_eq_mk, hU₂.ae_eq_mk, Measure.ae_ae_of_ae_compProd h₁.ae_eq_mk, Measure.ae_ae_of_ae_compProd h₂.ae_eq_mk] with x a b u u₂ c d
  rw [Kernel.prod_apply]
  refine measure_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae c, Measure.quasiMeasurePreserving_snd.ae d] with γ c d
  refine propext ?_
  show (U x, γ.1) ∈ L ∧ (U₂ x, γ.2) ∈ L ∧ (T₁ x, I₁ (x, γ.1), I₂ (x, γ.2), T₂ x) ∈ B ↔
    (hU.mk U x, γ.1) ∈ L ∧ (hU₂.mk U₂ x, γ.2) ∈ L ∧ (t₁.mk T₁ x, h₁.mk I₁ (x, γ.1), h₂.mk I₂ (x, γ.2), t₂.mk T₂ x) ∈ B
  rw [a, b, c, d, u, u₂]

/-- `expBoth` on the event that both auxiliaries land with gap zero. -/
def expBoth (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set Four) (x : DirectedPair) : ℝ≥0∞ :=
  let a := heldLift (pr x j)
  let b := relativeLift a (pr x (!j))
  let Lm := sidePair a b n
  let Lh := sidePair a b (!n)
  let um := sideSeed Lm.1 Lm.2 sm
  let uh := sideSeed Lh.1 Lh.2 sh
  if (∃ l, sideLensProp Lm.1 Lm.2 sm l) ∧ (∃ l, sideLensProp Lh.1 Lh.2 sh l) then
    ((sideRayLaw p (flag j n) (!j) um).prod (sideRayLaw p (flag j (!n)) j uh))
      {γ | LandsGapZero um (!n) γ.1 ∧ LandsGapZero uh (!n) γ.2 ∧ ((gapLens a sm).traversal b.packedLine,
        (Ray.limitPath hWin um γ.1).map (atInfinity (sideLens Lm.1 Lm.2 sm).project),
        (Ray.limitPath hWin uh γ.2).map (atInfinity (sideLens Lh.1 Lh.2 sh).project),
        (gapLens a sh).traversal b.packedLine) ∈ B}
  else 0

/-- `expBoth` with the held curve in the first place. -/
def expoB (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set Four) (x : DirectedPair) : ℝ≥0∞ :=
  if (∃ l, Sid.lensProp n x sm l) ∧ (∃ l, Sid.lensProp (!n) x sh l) then
    ((sideRayLaw p (flag j n) (!j) (Sid.chartSeed n x sm)).prod (sideRayLaw p (flag j (!n)) j (Sid.chartSeed (!n) x sh)))
      {γ | LandsGapZero (Sid.chartSeed n x sm) (!n) γ.1 ∧ LandsGapZero (Sid.chartSeed (!n) x sh) (!n) γ.2 ∧
        ((gapLens (liftA x) sm).traversal (liftB x).packedLine, Sid.img n sm (x, γ.1),
          Sid.img (!n) sh (x, γ.2), (gapLens (liftA x) sh).traversal (liftB x).packedLine) ∈ B}
  else 0

theorem expoB_eq (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set Four) (x : DirectedPair) :
    expBoth p j n sm sh B x = expoB p j n sm sh B (sj j x) := rfl

/-- **The experiment is a.e. measurable where both lenses of the gap exist.** -/
theorem expoB_aem {p : PairParameters} (hp : p.good) {Q : Measure DirectedPair} [IsProbabilityMeasure Q] (hQ : ∀ᵐ x ∂Q, SeedM.Good x)
    (j n : Bool) (sm sh : ℂ) {B : Set Four} (hB : MeasurableSet B) :
    AEMeasurable (expoB p j n sm sh B) (Q.restrict {x | x.1 ∈ Hel sm ∧ x.1 ∈ Hel sh}) := by
  set S : Set DirectedPair := {x | x.1 ∈ Hel sm ∧ x.1 ∈ Hel sh} with hS
  obtain ⟨κ₁, i₁, l₁, m₁⟩ := Sid.side_kernel hp hQ n sm (flag j n) (!j)
  obtain ⟨κ₂, i₂, l₂, m₂⟩ := Sid.side_kernel hp hQ (!n) sh (flag j (!n)) j
  obtain ⟨e₁, s₁⟩ := Sid.seedMeasurable Q hQ n sm
  obtain ⟨e₂, s₂⟩ := Sid.seedMeasurable Q hQ (!n) sh
  have t₁ := Gp.gap_aem sm Q hQ
  have t₂ := Gp.gap_aem sh Q hQ
  set E₁ : Set DirectedPair := {x | ∃ l, Sid.lensProp n x sm l} with hE₁
  set E₂ : Set DirectedPair := {x | ∃ l, Sid.lensProp (!n) x sh l} with hE₂
  have hE : NullMeasurableSet (E₁ ∩ E₂) (Q.restrict S) := (e₁.inter e₂).mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hr : (Q.restrict S).restrict (E₁ ∩ E₂) = Q.restrict ((E₁ ∩ E₂) ∩ S) := Measure.restrict_restrict₀ hE
  set μ := (Q.restrict S).restrict (E₁ ∩ E₂) with hμ
  have a₁ : μ ≤ Q.restrict E₁ := hr ▸ Measure.restrict_mono (fun x hx => hx.1.1) le_rfl
  have a₂ : μ ≤ Q.restrict E₂ := hr ▸ Measure.restrict_mono (fun x hx => hx.1.2) le_rfl
  have b₁ : μ ≤ Q.restrict {x | ∃ l, gapLensProp (liftA x) sm l} := hr ▸ Measure.restrict_mono (fun x hx => hx.2.1) le_rfl
  have b₂ : μ ≤ Q.restrict {x | ∃ l, gapLensProp (liftA x) sh l} := hr ▸ Measure.restrict_mono (fun x hx => hx.2.2) le_rfl
  have key := rays_aem_two (μ := μ) (κ₁ := κ₁) (κ₂ := κ₂) (m₁.mono_ac (a₁.absolutelyContinuous.compProd_left _))
    (m₂.mono_ac (a₂.absolutelyContinuous.compProd_left _)) (t₁.mono_measure b₁) (t₂.mono_measure b₂) (s₁.mono_measure a₁) (s₂.mono_measure a₂) (lnd_meas (!n)) hB
  have h : AEMeasurable (expoB p j n sm sh B) μ := by
    refine key.congr ?_
    filter_upwards [ae_restrict_mem₀ hE, ae_mono a₁ l₁, ae_mono a₂ l₂] with x hx c₁ c₂
    unfold expoB
    rw [ite_eq_left (show (∃ l, Sid.lensProp n x sm l) ∧ (∃ l, Sid.lensProp (!n) x sh l) from hx), ← c₁, ← c₂]
    refine measure_congr ?_
    have h1 := lands_joint hp (flag j n) (!j) (!n) (Sid.seed_height (show ∃ l, Sid.lensProp n x sm l from hx.1))
    have h2 := lands_joint hp (flag j (!n)) j (!n) (Sid.seed_height (show ∃ l, Sid.lensProp (!n) x sh l from hx.2))
    rw [← c₁] at h1
    rw [← c₂] at h2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with γ h3 h4
    exact propext (and_congr h3.symm (and_congr_left fun _ => h4.symm))
  refine ((aemeasurable_indicator_iff₀ hE).2 h).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ E₁ ∩ E₂
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    exact (ite_eq_right (show ¬((∃ l, Sid.lensProp n x sm l) ∧ (∃ l, Sid.lensProp (!n) x sh l)) from hx)).symm

/-- `expBoth` is a.e. measurable in the pair. -/
theorem both_aem {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) {B : Set Four}
    (hB : MeasurableSet B) : AEMeasurable (expBoth p j n sm sh B) (P.restrict {x | Same (pr x j) sm sh}) := by
  have := hP.1
  have hm := measurable_sj j
  have : IsProbabilityMeasure (P.map (sj j)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have he : MeasurableEmbedding (sj j) := by
    cases j
    · exact MeasurableEmbedding.id
    · exact (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).measurableEmbedding
  have h := expoB_aem hp (good_sj hP j) j n sm sh hB
  rw [he.restrict_map] at h
  refine (h.comp_measurable hm).mono_measure (Measure.restrict_mono ?_ le_rfl)
  rintro x ⟨l, a, b⟩
  exact ⟨⟨l, a⟩, ⟨l, b⟩⟩

/-- **`expBoth` is a measure for almost every pair.** -/
theorem both_measure {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) :
    ∀ᵐ x ∂P, ∃ L : Measure Four, L univ ≤ 1 ∧ ∀ B, MeasurableSet B → expBoth p j n sm sh B x = L B := by
  have := hP.1
  have hQ : IsProbabilityMeasure (P.map (sj j)) := (Measure.isProbabilityMeasure_map_iff (measurable_sj j).aemeasurable).2 inferInstance
  have hG := good_sj hP j
  obtain ⟨κ₁, i₁, l₁, m₁⟩ := Sid.side_kernel hp hG n sm (flag j n) (!j)
  obtain ⟨κ₂, i₂, l₂, m₂⟩ := Sid.side_kernel hp hG (!n) sh (flag j (!n)) j
  have e₁ := (Sid.seedMeasurable _ hG n sm).1
  have e₂ := (Sid.seedMeasurable _ hG (!n) sh).1
  have h1 := (ae_restrict_iff'₀ e₁).1 (l₁.and (aem_fibre m₁))
  have h2 := (ae_restrict_iff'₀ e₂).1 (l₂.and (aem_fibre m₂))
  have h3 : ∀ᵐ y ∂P.map (sj j), ∃ L : Measure Four, L univ ≤ 1 ∧ ∀ B, MeasurableSet B → expoB p j n sm sh B y = L B := by
    filter_upwards [h1, h2] with y a₁ a₂
    by_cases hE : (∃ l, Sid.lensProp n y sm l) ∧ (∃ l, Sid.lensProp (!n) y sh l)
    · obtain ⟨b₁, c₁⟩ := a₁ hE.1
      obtain ⟨b₂, c₂⟩ := a₂ hE.2
      let T : Ray × Ray → Four := fun γ => ((gapLens (liftA y) sm).traversal (liftB y).packedLine, Sid.img n sm (y, γ.1), Sid.img (!n) sh (y, γ.2),
        (gapLens (liftA y) sh).traversal (liftB y).packedLine)
      have hT : AEMeasurable T ((κ₁ y).prod (κ₂ y)) := aemeasurable_const.prodMk (c₁.comp_fst.prodMk (c₂.comp_snd.prodMk aemeasurable_const))
      have hZ : NullMeasurableSet {γ : Ray × Ray | LandsGapZero (Sid.chartSeed n y sm) (!n) γ.1 ∧ LandsGapZero (Sid.chartSeed (!n) y sh) (!n) γ.2} ((κ₁ y).prod (κ₂ y)) := by
        have h4 := N78_Msm.lands_null hp (flag j n) (!j) (!n) (Sid.seed_height hE.1)
        have h5 := N78_Msm.lands_null hp (flag j (!n)) j (!n) (Sid.seed_height hE.2)
        rw [← b₁] at h4
        rw [← b₂] at h5
        exact (h4.preimage Measure.quasiMeasurePreserving_fst).inter (h5.preimage Measure.quasiMeasurePreserving_snd)
      refine ⟨(((κ₁ y).prod (κ₂ y)).restrict {γ | LandsGapZero (Sid.chartSeed n y sm) (!n) γ.1 ∧ LandsGapZero (Sid.chartSeed (!n) y sh) (!n) γ.2}).map T, ?_, fun B hB => ?_⟩
      · rw [Measure.map_apply_of_aemeasurable (hT.mono_measure Measure.restrict_le_self) MeasurableSet.univ]
        exact (Measure.restrict_le_self _).trans prob_le_one
      · rw [Measure.map_apply_of_aemeasurable (hT.mono_measure Measure.restrict_le_self) hB, Measure.restrict_apply₀' hZ]
        unfold expoB
        rw [ite_eq_left hE, ← b₁, ← b₂]
        exact congrArg _ (Set.ext fun γ => ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩)
    · exact ⟨0, by simp, fun B _ => by unfold expoB; rw [ite_eq_right hE]; rfl⟩
  exact ae_of_ae_map (measurable_sj j).aemeasurable h3

/-- **`expBoth` is a kernel.** -/
theorem both_kernel {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) :
    ∃ Λ : Kernel DirectedPair Four, IsFiniteKernel Λ ∧
      ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ B, MeasurableSet B → expBoth p j n sm sh B x = Λ x B := by
  have := N56_3Fin.borel_curve
  exact kernel_of_sets (fun B hB => both_aem hp hP j n sm sh hB) (ae_restrict_of_ae (both_measure hp hP j n sm sh))

end IGBlueprint.Lib.N78_Mzi
