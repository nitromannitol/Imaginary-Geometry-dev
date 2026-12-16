import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N1_1Access

/-!
# Node 5.2, step (T): transience of the flow lines of ordered words

IG.tex 1991-1993 ("using transience for a last record"). A flow line of `b` from `x` at angle `θ`
carries an integrated evolution of the word `b.word k x θ` (`evolves_flow`). The killed drive of
such an evolution has the same law for every evolution of the word (`N2_1.law_eq`). Under the stage
law, the trace of a generated stage tends to the pole when the lifetime is infinite, and it is read
off the killed drive by the Borel map `ctrace` (`N61_1.ctrace_killed`). Escape along rational times
is a Borel event of the drive (`measurableSet_escapes`), so it transfers to the flow line, whose
trace is again `ctrace` of its killed drive (`ctrace_flow`). Result: `ae_transient`, for any root
whose word is ordered (in particular legal), and the two-root form of the merge dichotomy
`ae_noMeeting_or_merge'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint IGBlueprint.Lib.StageLaw

/-! ### The flow-line word as an evolution -/

/-- Reindexing an integrated evolution along equal lengths. -/
theorem evolution_cast {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {nL nR mL mR : ℕ}
    (hL : mL = nL) (hR : mR = nR) {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {P : Measure Ω}
    {F : MeasureTheory.Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEEvolution q xL xR ρL ρR P F W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution q (fun i => xL (Fin.cast hL i))
      (fun i => xR (Fin.cast hR i)) (fun i => ρL (Fin.cast hL i)) (fun i => ρR (Fin.cast hR i))
      P F W (fun i => VL (Fin.cast hL i)) (fun i => VR (Fin.cast hR i)) B ζ := by
  subst hL hR
  exact h

/-- The drive of an evolution, with the force points padded by zeros. -/
def flowDrive {Ω : Type} {nL nR : ℕ} (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : Drive where
  W t := W t ω
  V s i t := match s with
    | .left => if h : i < nL then VL ⟨i, h⟩ t ω else 0
    | .right => if h : i < nR then VR ⟨i, h⟩ t ω else 0
  life := ζ ω

theorem word_left_length (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).left.length = InteractingSLE.flowLineNL b.value b.changes x := by
  simp [Steps.word]

theorem word_right_length (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).right.length = InteractingSLE.flowLineNR b.value b.changes x := by
  simp [Steps.word]

theorem get_ofFn' {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin (List.ofFn f).length) :
    (List.ofFn f).get i = f (Fin.cast (by simp) i) := by
  first
    | exact List.getElem_ofFn i.2
    | exact (List.get_eq_getElem _ _).trans (List.getElem_ofFn i.2)
    | (simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl)
    | simp [List.get_ofFn]

theorem word_xL (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).xL = fun i => InteractingSLE.flowLineXL b.value b.changes x
      (Fin.cast (word_left_length b k x θ) i) := by
  funext i
  exact congrArg Prod.fst (get_ofFn' (fun j => (InteractingSLE.flowLineXL b.value b.changes x j,
    InteractingSLE.flowLineRhoL k b.value b.changes x θ j)) i)

theorem word_xR (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).xR = fun i => InteractingSLE.flowLineXR b.value b.changes x
      (Fin.cast (word_right_length b k x θ) i) := by
  funext i
  exact congrArg Prod.fst (get_ofFn' (fun j => (InteractingSLE.flowLineXR b.value b.changes x j,
    InteractingSLE.flowLineRhoR k b.value b.changes x θ j)) i)

theorem word_ρL (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).ρL = fun i => InteractingSLE.flowLineRhoL k b.value b.changes x θ
      (Fin.cast (word_left_length b k x θ) i) := by
  funext i
  exact congrArg Prod.snd (get_ofFn' (fun j => (InteractingSLE.flowLineXL b.value b.changes x j,
    InteractingSLE.flowLineRhoL k b.value b.changes x θ j)) i)

theorem word_ρR (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).ρR = fun i => InteractingSLE.flowLineRhoR k b.value b.changes x θ
      (Fin.cast (word_right_length b k x θ) i) := by
  funext i
  exact congrArg Prod.snd (get_ofFn' (fun j => (InteractingSLE.flowLineXR b.value b.changes x j,
    InteractingSLE.flowLineRhoR k b.value b.changes x θ j)) i)

/-- **The evolution of a flow line evolves its word.** -/
theorem evolves_flow {Ω : Type} [mΩ : MeasurableSpace Ω] {k x θ : ℝ} {b : Steps}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : MeasureTheory.Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEEvolution k
      (InteractingSLE.flowLineXL b.value b.changes x)
      (InteractingSLE.flowLineXR b.value b.changes x)
      (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ) P F W VL VR B ζ) :
    Evolves k (b.word k x θ) P F (flowDrive W VL VR ζ) B := by
  have eL : (fun i t ω => (flowDrive W VL VR ζ ω).left (b.word k x θ) i t) =
      fun i => VL (Fin.cast (word_left_length b k x θ) i) := by
    funext i t ω
    have hi : (i : ℕ) < InteractingSLE.flowLineNL b.value b.changes x :=
      lt_of_lt_of_eq i.2 (word_left_length b k x θ)
    show (if h : (i : ℕ) < InteractingSLE.flowLineNL b.value b.changes x then
      VL ⟨i, h⟩ t ω else 0) = VL (Fin.cast (word_left_length b k x θ) i) t ω
    exact (dif_pos hi).trans rfl
  have eR : (fun i t ω => (flowDrive W VL VR ζ ω).right (b.word k x θ) i t) =
      fun i => VR (Fin.cast (word_right_length b k x θ) i) := by
    funext i t ω
    have hi : (i : ℕ) < InteractingSLE.flowLineNR b.value b.changes x :=
      lt_of_lt_of_eq i.2 (word_right_length b k x θ)
    show (if h : (i : ℕ) < InteractingSLE.flowLineNR b.value b.changes x then
      VR ⟨i, h⟩ t ω else 0) = VR (Fin.cast (word_right_length b k x θ) i) t ω
    exact (dif_pos hi).trans rfl
  have h' := evolution_cast (word_left_length b k x θ) (word_right_length b k x θ) h
  refine ⟨inferInstance, ?_⟩
  convert h' using 1
  all_goals first
    | exact word_xL b k x θ
    | exact word_xR b k x θ
    | exact word_ρL b k x θ
    | exact word_ρR b k x θ
    | exact eL
    | exact eR
    | rfl

/-! ### Escape as a Borel event of the drive -/

/-- Escape to infinity along rational times. -/
def Escapes (g : ℝ≥0 → ℂ) : Prop :=
  ∀ R : ℕ, ∃ T : ℕ, ∀ q : ℚ, (q : ℝ) < T ∨ (R : ℝ) ≤ ‖g (q : ℝ).toNNReal‖

open scoped Classical in
theorem measurableSet_escapes :
    MeasurableSet {d : Drive | d.life = ⊤ → Escapes (ctrace d)} := by
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  have hl : Measurable fun d : Drive => d.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hD))
  have he : ∀ t : ℝ≥0, Measurable fun d : Drive => ‖ctrace d t‖ := fun t =>
    ((measurable_pi_apply t).comp N61_1.measurable_ctrace).norm
  have hE : MeasurableSet {d : Drive | Escapes (ctrace d)} := by
    simp only [Escapes, Set.setOf_forall, Set.setOf_exists, Set.setOf_or]
    refine MeasurableSet.iInter fun R => MeasurableSet.iUnion fun T =>
      MeasurableSet.iInter fun q => ?_
    exact (MeasurableSet.const _).union (measurableSet_le measurable_const (he _))
  have hT : MeasurableSet {d : Drive | d.life = ⊤} := hl (measurableSet_singleton ⊤)
  have e : {d : Drive | d.life = ⊤ → Escapes (ctrace d)} =
      {d : Drive | d.life = ⊤}ᶜ ∪ {d : Drive | Escapes (ctrace d)} := by
    ext d
    simp only [mem_setOf_eq, mem_union, mem_compl_iff]
    tauto
  rw [e]
  exact hT.compl.union hE

theorem escapes_of_tendsto {g : ℝ≥0 → ℂ} (h : Tendsto (pt ∘ g) atTop (𝓝 pole)) : Escapes g := by
  intro R
  have hn := N2_8Transfer.tendsto_norm_of_pole h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hn.eventually_ge_atTop (R : ℝ))
  refine ⟨⌈(T : ℝ)⌉₊, fun q => ?_⟩
  by_cases hq : (q : ℝ) < (⌈(T : ℝ)⌉₊ : ℝ)
  · exact Or.inl hq
  · right
    refine hT _ ?_
    have h1 : (T : ℝ) ≤ q := (Nat.le_ceil _).trans (not_lt.1 hq)
    exact NNReal.le_toNNReal_of_coe_le h1

theorem tendsto_of_escapes {g : ℝ≥0 → ℂ} (hc : Continuous g) (h : Escapes g) :
    Tendsto (fun t => ‖g t‖) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  obtain ⟨T, hT⟩ := h ⌈c⌉₊
  refine eventually_atTop.2 ⟨(T : ℝ≥0) + 1, fun t ht => (Nat.le_ceil c).trans ?_⟩
  have htT : (T : ℝ) < t := by
    have h2 : (T : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  by_contra hlt
  push_neg at hlt
  have hcont : ContinuousAt (fun s : ℝ => ‖g s.toNNReal‖) t :=
    (hc.comp continuous_real_toNNReal).norm.continuousAt
  have hlt' : ‖g (t : ℝ).toNNReal‖ < (⌈c⌉₊ : ℝ) := by
    rw [Real.toNNReal_coe]
    exact hlt
  have hev : ∀ᶠ s in 𝓝 (t : ℝ), ‖g s.toNNReal‖ < (⌈c⌉₊ : ℝ) :=
    hcont.eventually (gt_mem_nhds hlt')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt htT (sub_lt_self (t : ℝ) hε))
  have hm1 := le_max_left (T : ℝ) ((t : ℝ) - ε)
  have hm2 := le_max_right (T : ℝ) ((t : ℝ) - ε)
  rcases hT q with h1 | h1
  · exact absurd h1 (not_lt.2 (hm1.trans hq1.le))
  · have hd : dist (q : ℝ) t < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact absurd h1 (not_le.2 (hball hd))

/-- The trace read off the killed drive of an evolution with a generating trace. -/
theorem ctrace_flow (w : Word) {d : Drive} {g : ℝ≥0 → ℂ}
    (hg : InteractingSLE.IsGeneratingTrace d.W d.life g)
    (hW : ContinuousOn d.W {s | (s : ℝ≥0∞) < d.life}) (hW0 : d.W 0 = 0) (hl : d.life = ⊤) :
    ctrace (d.killed w) = g := by
  unfold ctrace
  have hdt := InteractingSLE.LP.drivingTrace_eq hg hW hW0
    (w' := (d.killed w).W) fun s hs => if_pos hs
  rw [show (d.killed w).life = d.life from rfl, hdt]
  have hc : Continuous g := by
    have := hg.2.1
    rw [hl] at this
    simpa using this
  have e : (fun t : ℝ≥0 => g (min (t : ℝ≥0∞) d.life).toNNReal) = g := funext fun t => by
    rw [hl, min_eq_left le_top, ENNReal.toNNReal_coe]
  rw [e]
  exact creg_eq hc

/-! ### Transience -/

/-- **(T) Transience of a flow line whose word is ordered** (in particular legal). -/
theorem ae_transient {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} (hw : (b.word k x θ).ordered) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ζ ω = ⊤ → Tendsto (pt ∘ η ω) atTop (𝓝 pole) := by
  obtain ⟨h', F, W, VL, VR, B, -, hC, hgen⟩ := hF
  have hEv : Evolves k (b.word k x θ) P F (flowDrive W VL VR ζ) B := evolves_flow hC.1
  obtain ⟨μ, e, X, ⟨-, ⟨F', B', hEv'⟩, hae⟩, -⟩ := exists_isStageLaw hk hw
  have hlaw := N2_1.law_eq hk hw hEv hEv'
  have hS : ∀ᵐ ω ∂e.law, (((Stage.toDrive ∘ X) ω).killed (b.word k x θ)).life = ⊤ →
      Escapes (ctrace (((Stage.toDrive ∘ X) ω).killed (b.word k x θ))) := by
    filter_upwards [hae, hEv'.2.2.2.2.2] with ω hω h3 hl
    have ec := N61_1.ctrace_killed (b.word k x θ) hω.2 hω.1.1 h3.1
    show Escapes (ctrace ((X ω).toDrive.killed (b.word k x θ)))
    rw [ec]
    exact escapes_of_tendsto (hω.2.2.2.2 hl)
  have hP : ∀ᵐ ω ∂P, ((flowDrive W VL VR ζ ω).killed (b.word k x θ)).life = ⊤ →
      Escapes (ctrace ((flowDrive W VL VR ζ ω).killed (b.word k x θ))) := by
    have h1 := (ae_map_iff (p := fun d : Drive => d.life = ⊤ → Escapes (ctrace d))
      (N2_1.aemeasurable_killed hk hEv') measurableSet_escapes).2 hS
    rw [← hlaw] at h1
    exact (ae_map_iff (p := fun d : Drive => d.life = ⊤ → Escapes (ctrace d))
      (N2_1.aemeasurable_killed hk hEv) measurableSet_escapes).1 h1
  filter_upwards [hP, hgen, hC.1.2.2.2.2] with ω hE hg h3 hζ
  have hl : (flowDrive W VL VR ζ ω).life = ⊤ := hζ
  have hct := ctrace_flow (b.word k x θ) (d := flowDrive W VL VR ζ ω)
    (g := fun t => η ω t - x) hg h3.2.2.2.1 h3.1 hl
  have hesc : Escapes (fun t => η ω t - x) := by
    have := hE hl
    rwa [hct] at this
  have hc : Continuous fun t => η ω t - x := by
    have := hg.2.1
    rw [hζ] at this
    simpa using this
  have hn := tendsto_of_escapes hc hesc
  have hn' : Tendsto (fun t => ‖η ω t‖) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖(x : ℂ)‖) hn)
    have := norm_sub_le (η ω t) (x : ℂ)
    linarith
  exact N1_1.tendsto_pole_of_norm hn'

/-- **Two boundary lines at one angle miss or merge**, with transience proved at the two roots
(`ae_transient`) instead of assumed. -/
theorem ae_noMeeting_or_merge' {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k u v θ : ℝ}
    (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hu : (b.word k u θ).ordered) (hv : (b.word k v θ).ordered)
    {A B : Ω → Curve} (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ∃ (η₁ η₂ : Ω → ℝ≥0 → ℂ) (ζ₁ ζ₂ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁ ∧
      InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂ ∧
      ∀ᵐ ω ∂P, A ω = completedTrace (η₁ ω) (ζ₁ ω) ∧ B ω = completedTrace (η₂ ω) (ζ₂ ω) ∧
        Regular (η₁ ω) (ζ₁ ω) ∧ Regular (η₂ ω) (ζ₂ ω) ∧
        (NoMeeting (A ω) (B ω) ∨ ∃ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω ∧ (t : ℝ≥0∞) ≤ ζ₂ ω ∧
          η₁ ω s = η₂ ω t ∧
          InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t) := by
  obtain ⟨-, η₁, ζ₁, h₁, hA'⟩ := hA
  obtain ⟨-, η₂, ζ₂, h₂, hB'⟩ := hB
  refine ⟨η₁, η₂, ζ₁, ζ₂, h₁, h₂, ?_⟩
  filter_upwards [hA', hB', ae_continuousOn h₁, ae_continuousOn h₂, ae_transient hk.1 hu h₁,
    ae_transient hk.1 hv h₂, ae_agree hk hb hh h₁ h₂] with ω e1 e2 c1 c2 t1 t2 hag
  refine ⟨e1, e2, ⟨c1, t1⟩, ⟨c2, t2⟩, ?_⟩
  by_cases hm : NoMeeting (A ω) (B ω)
  · exact Or.inl hm
  · rw [e1, e2] at hm
    obtain ⟨s, t, hs, ht, hst⟩ := contact_of_meet ⟨c1, t1⟩ ⟨c2, t2⟩ hm
    exact Or.inr ⟨s, t, hs, ht, hst, hag s t hs ht hst⟩


end IGBlueprint.Lib.N5_2
