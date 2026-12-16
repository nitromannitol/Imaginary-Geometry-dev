import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_2Axis
import InteractingSLE.Spec.Supplement.LPProbReflect
import InteractingSLE.Spec.Sec2.T2426Cert

/-!
# Node 1.1: reflection of a stage

"Reflection gives the left-mark statement" (IG.tex 127). The reflected stage negates the
driver, exchanges the two sides of the mark processes with a sign, and mirrors the trace by
`z ↦ -z̄` (`reflStage`). It is a measurable involution of `Stage`. A stage law for one right mark
at `x` maps to a stage law for one left mark at `-x` (`isStageLaw_refl`), using Leo's
reflection of the integrated evolution (`IsIntegratedSLEEvolution.reflect`) and of generating
traces (`LP.isGeneratingTrace_reflect`). The path of the reflected stage is the mirrored path
(`path_refl`), quadratic variation is unchanged (`qv_refl`), and right force images become left
ones (`transports_refl`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

/-! ### Involutions and almost sure statements -/

section Invol

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {r : X → X} {ν : Measure X}

theorem ae_map_invol (hr : Measurable r) (hrr : ∀ a, r (r a) = a) {P : X → Prop}
    (h : ∀ᵐ a ∂ν, P (r a)) : ∀ᵐ b ∂ν.map r, P b := by
  rw [ae_iff] at h ⊢
  set N := toMeasurable ν {a | ¬P (r a)}
  have hN : ν N = 0 := by rw [measure_toMeasurable]; exact h
  refine measure_mono_null (t := r ⁻¹' N) (fun b hb => ?_) ?_
  · exact subset_toMeasurable ν _ (show ¬P (r (r b)) by rw [hrr]; exact hb)
  · rw [Measure.map_apply hr ((measurableSet_toMeasurable _ _).preimage hr), ← preimage_comp]
    have : r ∘ r = id := funext hrr
    rw [this, preimage_id]
    exact hN

theorem aemeasurable_map_invol (hr : Measurable r) (hrr : ∀ a, r (r a) = a) {g : X → Y}
    (hg : AEMeasurable g ν) : AEMeasurable (g ∘ r) (ν.map r) := by
  refine ⟨hg.mk g ∘ r, hg.measurable_mk.comp hr, ?_⟩
  exact ae_map_invol hr hrr (P := fun b => (g ∘ r) b = (hg.mk g ∘ r) b)
    (by filter_upwards [hg.ae_eq_mk] with a ha; simp only [Function.comp_apply, hrr]; exact ha)

end Invol

/-! ### The reflected stage -/

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

def reflDrive (a : Drive) : Drive where
  W t := -a.W t
  V s i t := -a.V s.opp i t
  life := a.life

def reflStage (a : Stage) : Stage where
  toDrive := reflDrive a.toDrive
  η t := InteractingSLE.LP.reflectC (a.η t)

theorem reflStage_reflStage (a : Stage) : reflStage (reflStage a) = a := by
  refine N1_2.stage_ext ?_ ?_ rfl ?_
  · funext t; simp [reflStage, reflDrive]
  · funext s i t; simp [reflStage, reflDrive, opp_opp]
  · funext t; simp [reflStage]

theorem cont_neg_iff {f : ℝ≥0 → ℝ} : Continuous (fun t => -f t) ↔ Continuous f :=
  ⟨fun h => h.neg.congr fun t => neg_neg _, fun h => h.neg⟩

theorem cont_reflectC_iff {f : ℝ≥0 → ℂ} :
    Continuous (fun t => InteractingSLE.LP.reflectC (f t)) ↔ Continuous f :=
  ⟨fun h => (InteractingSLE.LP.continuous_reflectC.comp h).congr fun t =>
    InteractingSLE.LP.reflectC_reflectC _,
    fun h => InteractingSLE.LP.continuous_reflectC.comp h⟩

theorem cont_drive_refl (a : Drive) :
    (Continuous (reflDrive a).W ∧ ∀ s i, Continuous ((reflDrive a).V s i)) ↔
      (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) := by
  refine and_congr cont_neg_iff ⟨fun h s i => ?_, fun h s i => cont_neg_iff.2 (h s.opp i)⟩
  have := cont_neg_iff.1 (h s.opp i)
  rwa [opp_opp] at this

theorem measurable_reflStage : Measurable reflStage := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have mD : Measurable (fun a : Stage => a.toDrive) := measurable_fst.comp hS
  have hD := hDr.comp mD
  have mW : Measurable fun a : Stage => a.W := measurable_fst.comp hD
  have mV : Measurable fun a : Stage => a.V := measurable_fst.comp (measurable_snd.comp hD)
  have ml : Measurable fun a : Stage => a.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hD))
  have md : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hD))
  have mη : Measurable fun a : Stage => a.η := measurable_fst.comp (measurable_snd.comp hS)
  have mdη : Measurable fun a : Stage => decide (Continuous a.η) :=
    measurable_snd.comp (measurable_snd.comp hS)
  have eW : Measurable fun a : Stage => (reflStage a).W :=
    measurable_pi_iff.2 fun t => ((measurable_pi_apply t).comp mW).neg
  have eV : Measurable fun a : Stage => (reflStage a).V :=
    measurable_pi_iff.2 fun (s : Side) => measurable_pi_iff.2 fun (i : ℕ) => measurable_pi_iff.2
      fun (t : ℝ≥0) => ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply s.opp).comp mV))).neg
  have ed : (fun a : Stage => decide (Continuous (reflStage a).W ∧
      ∀ s i, Continuous ((reflStage a).V s i))) =
      fun a => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    funext fun a => decide_eq_decide.2 (cont_drive_refl a.toDrive)
  have eD : Measurable fun a : Stage => (reflStage a).toDrive := by
    refine StageLaw.measurable_of_comap ?_
    exact eW.prodMk (eV.prodMk (ml.prodMk (ed ▸ md)))
  have eη : Measurable fun a : Stage => (reflStage a).η :=
    measurable_pi_iff.2 fun t =>
      InteractingSLE.LP.continuous_reflectC.measurable.comp ((measurable_pi_apply t).comp mη)
  have edη : (fun a : Stage => decide (Continuous (reflStage a).η)) =
      fun a => decide (Continuous a.η) :=
    funext fun a => decide_eq_decide.2 cont_reflectC_iff
  refine StageLaw.measurable_of_comap ?_
  exact eD.prodMk (eη.prodMk (edη ▸ mdη))

/-! ### Paths -/

theorem pt_reflectC (z : ℂ) : pt (InteractingSLE.LP.reflectC z) = mirror (pt z) := by
  rw [mirror_pt]
  rfl

theorem fromTime_refl (a : Stage) : (reflStage a).fromTime = mirror ∘ a.fromTime := by
  funext u
  by_cases hu : u < 1
  · simp only [Stage.fromTime, if_pos hu, Function.comp_apply]
    exact pt_reflectC _
  · simp only [Stage.fromTime, if_neg hu, Function.comp_apply, Stage.endPoint]
    by_cases hl : a.life = ⊤
    · have hl' : (reflStage a).life = ⊤ := hl
      rw [if_pos hl', if_pos hl]
      rfl
    · have hl' : (reflStage a).life ≠ ⊤ := hl
      rw [if_neg hl', if_neg hl]
      exact pt_reflectC _

theorem path_refl {a : Stage} (ha : a ∈ PathMeasurable.good) :
    (reflStage a).path = cmap iso_mirror a.path := by
  unfold Stage.path
  rw [fromTime_refl, ofFun_comp iso_mirror (PathMeasurable.fromTime_continuousOn_good ha)]

/-! ### Words with one mark -/

theorem xR_one_right (x ρ : ℝ) (i : Fin (Word.one .right x ρ).right.length) :
    (Word.one .right x ρ).xR i = x := by
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

theorem xL_one_left (x ρ : ℝ) (i : Fin (Word.one .left x ρ).left.length) :
    (Word.one .left x ρ).xL i = x := by
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .left x ρ).left.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

theorem length_atSide (x ρ : ℝ) (s : Side) :
    ((Word.one .left (-x) ρ).atSide s).length = ((Word.one .right x ρ).atSide s.opp).length := by
  cases s <;> rfl

theorem evo_congr {a : ℝ} {nL nR : ℕ} {xL xL' : Fin nL → ℝ} {xR xR' : Fin nR → ℝ}
    {ρL ρL' : Fin nL → ℝ} {ρR ρR' : Fin nR → ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h1 : xL = xL') (h2 : xR = xR') (h3 : ρL = ρL') (h4 : ρR = ρR')
    (h : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution a xL' xR' ρL' ρR' P 𝓕 W VL VR B ζ := by
  subst h1 h2 h3 h4
  exact h

theorem evolves_refl {q x ρ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ}
    (h : Evolves q (Word.one .right x ρ) P 𝓕 X B) :
    Evolves q (Word.one .left (-x) ρ) P 𝓕 (reflDrive ∘ X) (-B) := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2.reflect
  refine evo_congr (xL := -(Word.one .right x ρ).xR) (xR := -(Word.one .right x ρ).xL)
    (ρL := (Word.one .right x ρ).ρR) (ρR := (Word.one .right x ρ).ρL) ?_ ?_ ?_ ?_ h2
  · funext i
    rcases i with ⟨k, hk⟩
    have h1 : (Word.one .right x ρ).right.length = 1 := rfl
    obtain rfl : k = 0 := by omega
    rfl
  · funext i
    exact i.elim0
  · funext i
    rcases i with ⟨k, hk⟩
    have h1 : (Word.one .right x ρ).right.length = 1 := rfl
    obtain rfl : k = 0 := by omega
    rfl
  · funext i
    exact i.elim0

theorem frozen_refl {x ρ : ℝ} {a : Drive} (h : a.frozen (Word.one .right x ρ)) :
    (reflDrive a).frozen (Word.one .left (-x) ρ) := by
  obtain ⟨hW, hV, hpad, hfr⟩ := h
  refine ⟨hW.neg, fun s i => (hV s.opp i).neg, fun s i hi => ?_, fun t ht => ?_⟩
  · rw [length_atSide] at hi
    funext t
    show -a.V s.opp i t = 0
    rw [hpad s.opp i hi]
    simp
  · obtain ⟨h1, h2⟩ := hfr t ht
    exact ⟨by simp [reflDrive, h1], fun s i => by simp [reflDrive, h2]⟩

theorem generated_refl {a : Stage} (h : a.generated) : (reflStage a).generated := by
  obtain ⟨hg, him, hfr, hend⟩ := h
  refine ⟨InteractingSLE.LP.isGeneratingTrace_reflect hg, fun t ht => ?_, fun t ht => ?_,
    fun hl => ?_⟩
  · show 0 ≤ (InteractingSLE.LP.reflectC (a.η t)).im
    simpa [InteractingSLE.LP.reflectC] using him t ht
  · show InteractingSLE.LP.reflectC (a.η t) = InteractingSLE.LP.reflectC (a.η a.life.toNNReal)
    rw [hfr t ht]
  · have e : pt ∘ (reflStage a).η = mirror ∘ (pt ∘ a.η) :=
      funext fun t => pt_reflectC (a.η t)
    rw [e]
    exact (iso_mirror.continuous.tendsto pole).comp (hend hl)

/-- **Reflection of a stage law**: one right mark at `x` becomes one left mark at `-x`. -/
theorem isStageLaw_refl {q x ρ : ℝ} {ν : Measure Stage}
    (h : IsStageLaw q (Word.one .right x ρ) ν) :
    IsStageLaw q (Word.one .left (-x) ρ) (ν.map reflStage) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hae⟩, hlaw⟩ := h
  refine ⟨e, reflStage ∘ X, ⟨measurable_reflStage.comp hXm, ⟨F, -B, evolves_refl hE⟩, ?_⟩, ?_⟩
  · filter_upwards [hae] with ω hω
    exact ⟨frozen_refl hω.1, generated_refl hω.2⟩
  · refine ⟨(measurable_reflStage.comp hXm).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_reflStage hXm, hlaw.2]

/-! ### Force images -/

theorem leftImage_of_right {w : ℝ≥0 → ℝ} {x : ℝ} {v : ℝ≥0 → ℝ}
    (h : InteractingSLE.IsRightForceImage w x v) :
    InteractingSLE.IsLeftForceImage (fun t => -w t) (-x) (fun t => -v t) := by
  obtain ⟨hw, hw0, hx, hv⟩ := InteractingSLE.Certify2426.isRightForceImage_iff.1 h
  refine InteractingSLE.Certify2426.isLeftForceImage_iff.2
    ⟨hw.neg, by simp [hw0], by linarith, fun t => ?_⟩
  simp only [neg_neg]
  rw [hv t]

theorem transports_refl {x ρ : ℝ} {a : Drive} (h : a.transports (Word.one .right x ρ)) :
    (reflDrive a).transports (Word.one .left (-x) ρ) := by
  intro t ht
  obtain ⟨-, hR⟩ := h t ht
  refine ⟨fun i => ?_, fun i => i.elim0⟩
  obtain ⟨v, hv, heq⟩ := hR i
  refine ⟨fun u => -v u, ?_, fun u hu => ?_⟩
  · have e1 : (Word.one .left (-x) ρ).xL i = -x := xL_one_left (-x) ρ i
    have e2 : (Word.one .right x ρ).xR i = x := xR_one_right x ρ i
    rw [e1]
    rw [e2] at hv
    exact leftImage_of_right hv
  · show -a.V Side.right i.val u = -v u
    rw [← heq hu]
    rfl

/-! ### Quadratic variation -/

theorem qv_refl {ν : Measure Stage} {q : ℝ} (h : N1_2.QVBody ν q) :
    N1_2.QVBody (ν.map reflStage) q := by
  intro T m u hu hmesh ε hε
  have hW : ∀ t, Measurable fun a : Stage => a.W t := fun t => by
    have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
      comap_measurable _
    have hDr : Measurable (fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
      comap_measurable _
    exact (measurable_pi_apply t).comp (measurable_fst.comp (hDr.comp (measurable_fst.comp hS)))
  refine (h T m u hu hmesh ε hε).congr' (Eventually.of_forall fun n => ?_)
  have hm : MeasurableSet {a : Stage | ε ≤ edist
      (∑ i ∈ Finset.range (m n), (a.W (u n (i+1)) - a.W (u n i))^2) (q * T)} :=
    measurableSet_le measurable_const
      ((Finset.measurable_sum _ fun i _ => ((hW _).sub (hW _)).pow_const 2).edist measurable_const)
  show ν _ = (ν.map reflStage) _
  rw [Measure.map_apply measurable_reflStage hm]
  congr 1
  ext a
  simp only [mem_setOf_eq, mem_preimage]
  have : ∀ i, ((reflStage a).W (u n (i+1)) - (reflStage a).W (u n i))^2 =
      (a.W (u n (i+1)) - a.W (u n i))^2 := fun i => by
    show (-a.W _ - -a.W _)^2 = _
    ring
  simp only [this]

end IGBlueprint.Lib.N1_1
