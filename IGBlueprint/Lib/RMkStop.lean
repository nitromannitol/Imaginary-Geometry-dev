import IGBlueprint.Lib.RMkFlow
import IGBlueprint.RadialMarkov

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Stopping the one-force radial process at a record time

* `hullFilt`: a filtration completed by the null sets of `P` (inside the ambient σ-algebra);
  independence of the future increments passes to it (`indep_hull`).
* `isStoppingTime_comp`: a record stop of the radial law, read on the driving space through the
  radial process, is a stopping time of the completed natural filtration of the driver.
* `measurable_record_comp`: the record of the radial process at that time is measurable for the
  σ-algebra of the stopping time.
* `measurable_one`, `headV`, `oneSet`, `eq_one_of_mem`: words with one force point. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
  InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest IGBlueprint.Lib.GapEst
  IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou IGBlueprint.Lib.GapProps
open QuantumZipper.StrongMarkov (smShift smPath)

/-! ### Words with one force point -/

theorem measurable_some' {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) : Measurable fun x => (some (g x) : Option β) := by
  refine measurable_generateFrom fun S hS => ?_
  rcases hS with rfl | ⟨A, hA, rfl⟩
  · convert MeasurableSet.empty
    ext x; simp
  · have : (fun x => (some (g x) : Option β)) ⁻¹' (some '' A) = g ⁻¹' A := by
      ext x; simp
    rw [this]; exact hg hA

theorem measurable_one (ρ : ℝ) : Measurable fun x : ℝ × ℝ => CircleWord.one x.1 x.2 ρ := by
  have hl : Measurable fun x : ℝ × ℝ => ([(x.2, ρ, (0 : ℤ))] : List (ℝ × ℝ × ℤ)) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
    rcases i with _ | i
    · exact measurable_some' (measurable_snd.prodMk measurable_const)
    · simp only [Function.comp_apply, List.getElem?_cons_succ, List.getElem?_nil]
      exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (measurable_fst.prodMk hl)

theorem measurable_word : Measurable fun a : CircleWord => (a.w, a.data) :=
  Measurable.of_comap_le le_rfl

theorem measurable_cw : Measurable fun a : CircleWord => a.w :=
  measurable_fst.comp measurable_word

theorem measurable_getElem (i : ℕ) : Measurable fun a : CircleWord => a.data[i]? :=
  (measurable_pi_apply i).comp ((Measurable.of_comap_le le_rfl).comp
    (measurable_snd.comp measurable_word))

theorem measurable_elim {α : Type} [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) (c : ℝ) :
    Measurable fun o : Option α => o.elim c g := by
  classical
  intro S hS
  have e : (fun o : Option α => o.elim c g) ⁻¹' S =
      (if c ∈ S then {none} else ∅) ∪ some '' (g ⁻¹' S) := by
    ext o
    cases o with
    | none => by_cases h : c ∈ S <;> simp [h]
    | some a => by_cases h : c ∈ S <;> simp [h]
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom
    (mem_insert_of_mem _ ⟨_, hg hS, rfl⟩))
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · exact MeasurableSet.empty

/-- The first force point of a word. -/
def headV (a : CircleWord) : ℝ := (a.data[0]?).elim 0 Prod.fst

theorem measurable_headV : Measurable headV :=
  (measurable_elim measurable_fst 0).comp (measurable_getElem 0)

/-- Words with exactly one force point, of weight `ρ` and no turns. -/
def oneSet (ρ : ℝ) : Set CircleWord :=
  {a | a.data[1]? = none ∧ a.data[0]? ∈ (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ, 0)})}

theorem measurableSet_oneSet (ρ : ℝ) : MeasurableSet (oneSet ρ) := by
  show MeasurableSet ((fun a : CircleWord => a.data[1]?) ⁻¹' {none} ∩
    (fun a : CircleWord => a.data[0]?) ⁻¹' (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ, 0)}))
  refine ((measurable_getElem 1) ?_).inter ((measurable_getElem 0) ?_)
  · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, ?_, rfl⟩)
    exact measurable_snd (measurableSet_singleton _)

theorem eq_one_of_mem {ρ : ℝ} {a : CircleWord} (h : a ∈ oneSet ρ) :
    a = CircleWord.one a.w (headV a) ρ := by
  obtain ⟨h1, ⟨p, hp, h0⟩⟩ := h
  rcases a with ⟨w, l⟩
  rcases l with _ | ⟨p', _ | ⟨p'', l⟩⟩
  · simp at h0
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    obtain ⟨v, ρ', k⟩ := p
    have hp' : (ρ', k) = (ρ, 0) := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
    rfl
  · simp at h1

theorem one_mem (w v ρ : ℝ) : CircleWord.one w v ρ ∈ oneSet ρ :=
  ⟨rfl, ⟨(v, ρ, 0), rfl, rfl⟩⟩

theorem headV_one (w v ρ : ℝ) : headV (CircleWord.one w v ρ) = v := rfl

/-! ### Completed filtrations -/

section Hull

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

theorem aeHull_mono {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) (P : @Measure Ω mΩ) :
    aeHull m₁ P ≤ aeHull m₂ P := fun _ ⟨A, hA, hS⟩ => ⟨A, h _ hA, hS⟩

theorem indep_hull {P : @Measure Ω mΩ} {m₁ m₂ : MeasurableSpace Ω}
    (h : Indep m₁ m₂ (_mΩ := mΩ) P) : Indep (mΩ ⊓ aeHull m₁ P) m₂ (_mΩ := mΩ) P := by
  rw [Indep_iff] at h ⊢
  intro t₁ t₂ h₁ h₂
  obtain ⟨A, hA, hAe⟩ := (MeasurableSpace.measurableSet_inf.1 h₁).2
  rw [measure_congr (hAe.inter EventuallyEqSet.rfl), measure_congr hAe]
  exact h A t₂ hA h₂

/-- The filtration `F` completed by the null sets of `P`. -/
def hullFilt (F : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) : Filtration ℝ≥0 mΩ where
  seq t := mΩ ⊓ aeHull (F t) P
  mono' _ _ hst := inf_le_inf_left _ (aeHull_mono (F.mono hst) P)
  le' _ := inf_le_left

theorem le_hullFilt (F : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (t : ℝ≥0) :
    F t ≤ hullFilt F P t :=
  le_inf (F.le t) fun s hs => ⟨s, hs, Filter.EventuallyEq.refl (ae P) s⟩

theorem augFilt_le_hull (F : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) {N : Set Ω}
    (hN : MeasurableSet N) (hN0 : P N = 0) (t : ℝ≥0) :
    augFilt F N hN t ≤ hullFilt F P t := by
  refine sup_le (le_hullFilt F P t) (MeasurableSpace.generateFrom_le ?_)
  rintro _ rfl
  exact MeasurableSpace.measurableSet_inf.2 ⟨hN, ⟨∅, @MeasurableSet.empty _ (F t), ae_eq_empty.2 hN0⟩⟩

end Hull

/-! ### The stopping time on the driving space -/

section Stop

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

theorem hind_natFilt (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (t : ℝ≥0) :
    Indep (hullFilt (natFilt hBm) P t)
      (MeasurableSpace.comap (smPath B (fun _ => t)) MeasurableSpace.pi) P :=
  indep_hull (QuantumZipper.StrongMarkov.indep_shift_of_le_past hB.toIsPreBrownianReal
    (fun s => QuantumZipper.bmFiltration_le_comap_restrict s) t)

theorem radFilt_le_hull (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (t : ℝ≥0) :
    radFilt q ρ μ x hBm hBc hρ t ≤ hullFilt (natFilt hBm) P t :=
  augFilt_le_hull _ P _ (measure_not_fin hB hBm hBc hρ hx) t

theorem measurable_past_hull (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (t : ℝ≥0) :
    Measurable[hullFilt (natFilt hBm) P t] fun ω => (radProc q ρ μ w x B ω).past t :=
  (measurable_past _ (adapted_radFilt hBm hBc hρ) hBc hρ
    (fun s => measurableSet_radFilt hBm hBc hρ s) t).mono
    (radFilt_le_hull hB hBm hBc hρ hx t) le_rfl

/-- **A record stop read on the driving space is a stopping time.** -/
theorem isStoppingTime_comp (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    {τ : Radial → ℝ≥0} (hτm : Measurable τ)
    (hτ : ∀ t, Known (P.map (radProc q ρ μ w x B)) (observed fun r : Radial => r.past t)
      {r | τ r ≤ t}) :
    IsStoppingTime (hullFilt (natFilt hBm) P)
      (fun ω => ((τ (radProc q ρ μ w x B ω) : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  have hR := measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ
  obtain ⟨S, hS, hSe⟩ := hτ t
  obtain ⟨S', hS', rfl⟩ := hS
  have hset : {ω | ((τ (radProc q ρ μ w x B ω) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      {ω | τ (radProc q ρ μ w x B ω) ≤ t} := by
    ext ω; exact WithTop.coe_le_coe
  rw [hset]
  refine MeasurableSpace.measurableSet_inf.2 ⟨measurableSet_le (hτm.comp hR) measurable_const, ?_⟩
  have hp := measurable_past_hull (q := q) (μ := μ) (w := w) hB hBm hBc hρ hx t hS'
  obtain ⟨A, hA, hAe⟩ := (show MeasurableSet[mΩ] _ ∧
    MeasurableSet[aeHull (natFilt hBm t) P] _ from hp).2
  refine ⟨A, hA, ?_⟩
  have h1 := ae_of_ae_map hR.aemeasurable hSe
  have h2 : {ω | τ (radProc q ρ μ w x B ω) ≤ t} =ᵐ[P]
      (fun ω => (radProc q ρ μ w x B ω).past t) ⁻¹' S' := h1.mono fun ω h => propext h
  exact h2.trans hAe

theorem measurable_of_le_sets {Ω' : Type} {m : MeasurableSpace Ω'} {T : Ω' → ℝ≥0}
    (h : ∀ u, MeasurableSet[m] {ω | T ω ≤ u}) : Measurable[m] T :=
  measurable_of_Iic h

theorem measurable_rec_of {Ω' : Type} {m : MeasurableSpace Ω'} {T : Ω' → ℝ≥0}
    {W : Ω' → ℝ≥0 → ℝ} {V : Ω' → ℕ → ℝ≥0 → ℝ} {a b : Ω' → ℝ} (ρ : ℝ)
    (hT : Measurable[m] T) (hW : ∀ u, Measurable[m] fun ω => W ω u)
    (hV : ∀ i u, Measurable[m] fun ω => V ω i u) (ha : Measurable[m] a)
    (hb : Measurable[m] b) :
    Measurable[m] fun ω => (T ω, (W ω, V ω, (⊤ : ℝ≥0∞)), CircleWord.one (a ω) (b ω) ρ) :=
  hT.prodMk ((Measurable.of_eval hW).prodMk ((Measurable.of_eval fun i =>
    Measurable.of_eval (hV i)).prodMk measurable_const)
    |>.prodMk ((measurable_one ρ).comp (ha.prodMk hb)))

/-- The driver and the force points of the radial process, as processes. -/
def Wp (q ρ μ w x : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := (radProc q ρ μ w x B ω).W s

def Vp (q ρ μ w x : ℝ) (B : ℝ≥0 → Ω → ℝ) (i : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (radProc q ρ μ w x B ω).V i s

theorem prog_Wp (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    IsStronglyProgressive (hullFilt (natFilt hBm) P) (Wp q ρ μ w x B) := by
  refine StronglyAdapted.isStronglyProgressive_of_continuous (fun s => ?_)
    (fun ω => (continuous_radProc hBc hρ ω).1)
  have h := (measurable_pi_apply s).comp (measurable_fst.comp
    (measurable_past_hull (q := q) (μ := μ) (w := w) hB hBm hBc hρ hx s))
  have e : (fun ω => (radProc q ρ μ w x B ω).past s) = fun ω =>
      ((fun u => Wp q ρ μ w x B (min s u) ω), fun i u => Vp q ρ μ w x B i (min s u) ω,
        if (radProc q ρ μ w x B ω).life ≤ (s : ℝ≥0∞) then (radProc q ρ μ w x B ω).life else ⊤) :=
    rfl
  rw [e] at h
  simp only [Function.comp_def, min_self] at h
  exact h.stronglyMeasurable

theorem prog_Vp (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (i : ℕ) :
    IsStronglyProgressive (hullFilt (natFilt hBm) P) (Vp q ρ μ w x B i) := by
  refine StronglyAdapted.isStronglyProgressive_of_continuous (fun s => ?_)
    (fun ω => (continuous_radProc hBc hρ ω).2 i)
  have h := (measurable_pi_apply s).comp ((measurable_pi_apply i).comp (measurable_fst.comp
    (measurable_snd.comp (measurable_past_hull (q := q) (μ := μ) (w := w) hB hBm hBc hρ hx s))))
  have e : (fun ω => (radProc q ρ μ w x B ω).past s) = fun ω =>
      ((fun u => Wp q ρ μ w x B (min s u) ω), fun i u => Vp q ρ μ w x B i (min s u) ω,
        if (radProc q ρ μ w x B ω).life ≤ (s : ℝ≥0∞) then (radProc q ρ μ w x B ω).life else ⊤) :=
    rfl
  rw [e] at h
  simp only [Function.comp_def, min_self] at h
  exact h.stronglyMeasurable

theorem measurable_stopped {X : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ}
    (hX : IsStronglyProgressive F X) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) (s : ℝ≥0) :
    Measurable[hT.measurableSpace] fun ω => X (min (T ω) s) ω := by
  have hTs := hT.min_const s
  have h := measurable_stoppedValue hX hTs
  have h' := h.mono (hTs.measurableSpace_mono hT fun ω => min_le_left _ _) le_rfl
  convert h' using 1
  funext ω
  simp only [stoppedValue]
  congr 1

theorem measurable_stopped' {X : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ}
    (hX : IsStronglyProgressive F X) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) :
    Measurable[hT.measurableSpace] fun ω => X (T ω) ω := by
  have h := measurable_stoppedValue hX hT
  convert h using 1
  funext ω
  rfl

theorem measurable_T {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) :
    Measurable[hT.measurableSpace] T := by
  refine measurable_of_le_sets (m := hT.measurableSpace) fun (u : ℝ≥0) => ?_
  have h := hT.measurableSet_le' (u : ℝ≥0)
  convert h using 1
  ext ω
  show T ω ≤ u ↔ ((T ω : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0))
  exact WithTop.coe_le_coe.symm

/-- **The record at the stopping time is known at the stopping time.** -/
theorem measurable_record_comp (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (hullFilt (natFilt hBm) P) (fun ω => (T ω : WithTop ℝ≥0))) :
    Measurable[hT.measurableSpace] fun ω =>
      (radProc q ρ μ w x B ω).record (CircleWord.one w (w + x) ρ) (T ω) := by
  have hW := prog_Wp (q := q) (μ := μ) (w := w) hB hBm hBc hρ hx
  have hV := prog_Vp (q := q) (μ := μ) (w := w) hB hBm hBc hρ hx
  have e : (fun ω => (radProc q ρ μ w x B ω).record (CircleWord.one w (w + x) ρ) (T ω)) =
      fun ω => (T ω, ((fun u => Wp q ρ μ w x B (min (T ω) u) ω),
        (fun i u => Vp q ρ μ w x B i (min (T ω) u) ω), (⊤ : ℝ≥0∞)),
        CircleWord.one (Wp q ρ μ w x B (T ω) ω) (Vp q ρ μ w x B 0 (T ω) ω) ρ) := by
    funext ω
    simp only [Radial.record, Radial.past, radProc_life, top_le_iff, ENNReal.coe_ne_top,
      ite_false, Wp, Vp]
    rw [atCut_one]
  rw [e]
  exact measurable_rec_of ρ (measurable_T hT) (fun u => measurable_stopped hW hT u)
    (fun i u => measurable_stopped (hV i) hT u) (measurable_stopped' hW hT)
    (measurable_stopped' (hV 0) hT)

end Stop

end IGBlueprint.Lib.RMk
