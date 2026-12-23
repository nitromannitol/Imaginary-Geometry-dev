import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4PassCode
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N11_4Frames

/-!
# Node 11.4: the stopping stages of a walk

A walk is drawn in stages (`Pass.cursor`).  A comparison of 11.1 or 11.3 acts on one stage: the
first at which the path meets a gate, or a stage before it.  `FirstReach` names that stage.
`stage_stroke` is the Markov property there: on an event read from the history of the first `n`
stages, on which the walk is not done and its word is ready, the path of the next stroke has, given
the history, the chordal law of the current word.  Both facts are about any pass with fresh fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N7_4

/-! ### The first stage which meets a gate -/

/-- The path drawn after `n + 1` stages is the first to meet `G` (in the coordinates of the pass). -/
def FirstReach (p : Pass) (G : Set Sph) (n : ℕ) : Prop :=
  (∀ m ≤ n, Disjoint (p.cursor m).past.trace G) ∧ ¬Disjoint (p.cursor (n + 1)).past.trace G

theorem firstReach_unique {p : Pass} {G : Set Sph} {n m : ℕ} (hn : FirstReach p G n)
    (hm : FirstReach p G m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact (hn.2 (hm.1 _ h)).elim
  · exact h
  · exact (hm.2 (hn.1 _ h)).elim

theorem exists_firstReach {p : Pass} {G : Set Sph} (h0 : Disjoint (p.cursor 0).past.trace G)
    (h : ∃ n, ¬Disjoint (p.cursor n).past.trace G) : ∃ n, FirstReach p G n := by
  set n := Nat.find h with hn
  have h1 : ¬Disjoint (p.cursor n).past.trace G := Nat.find_spec h
  have h2 : n ≠ 0 := fun e => h1 (e ▸ h0)
  refine ⟨n - 1, fun m hm => ?_, ?_⟩
  · exact not_not.1 (Nat.find_min h (show m < Nat.find h by omega))
  · rwa [show n - 1 + 1 = n by omega]

/-- What `Pass.history` records. -/
abbrev History := ℕ → Curve × Word × Bool × (Sph → Sph)

/-- The histories whose paths of the first `n` stages miss `G`. -/
def unreached (G : Set Sph) (n : ℕ) : Set History := {h | ∀ m ≤ n, Disjoint (h m).1.trace G}

theorem measurableSet_unreached {G : Set Sph} (hG : IsCompact G) (n : ℕ) :
    MeasurableSet (unreached G n) := by
  have e : unreached G n = ⋂ m, ⋂ _ : m ≤ n, {h : History | Disjoint (h m).1.trace G} := by
    ext h
    simp [unreached]
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply m).fst) (N4_1.measurableSet_disjoint_trace hG)

theorem history_mem_unreached (p : Pass) (G : Set Sph) (n : ℕ) :
    p.history n ∈ unreached G n ↔ ∀ m ≤ n, Disjoint (p.cursor m).past.trace G := by
  refine forall₂_congr fun m hm => ?_
  show Disjoint (p.cursor (min m n)).past.trace G ↔ _
  rw [min_eq_left hm]

/-! ### Two facts on conditional laws -/

/-- Restriction to an event of the condition, for conditions measurable almost everywhere. -/
theorem given_restrict_ae {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Y] {Q : Measure Ω} {Z : Ω → A} {V : Ω → Y} {K : A → Measure Y}
    (h : Given Q Z V K) {E : Set A} (hE : MeasurableSet E) : Given (Q.restrict (Z ⁻¹' E)) Z V K := by
  obtain ⟨hZ, hV, hK, hp, hrect⟩ := h
  have hmap : (Q.restrict (Z ⁻¹' E)).map Z = (Q.map Z).restrict E :=
    (Measure.restrict_map_of_aemeasurable hZ hE).symm
  refine ⟨hZ.restrict, hV.restrict, ?_, ?_, fun S B hS hB => ?_⟩
  · rw [hmap]; exact hK.restrict
  · rw [hmap]; exact ae_restrict_of_ae hp
  have hZS : NullMeasurableSet (Z ⁻¹' S) Q := hZ.nullMeasurable hS
  have hVB : NullMeasurableSet (V ⁻¹' B) Q := hV.nullMeasurable hB
  have hZE : NullMeasurableSet (Z ⁻¹' E) Q := hZ.nullMeasurable hE
  show Q.restrict (Z ⁻¹' E) (Z ⁻¹' S ∩ V ⁻¹' B) = _
  rw [Measure.restrict_apply₀ ((hZS.inter hVB).mono_ac Measure.restrict_le_self.absolutelyContinuous),
    Measure.restrict_restrict₀ (hZS.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
  refine Eq.trans (congrArg Q ?_) (hrect (S ∩ E) B (hS.inter hE) hB)
  ext ω
  simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

/-- A conditional law may be changed on null sets. -/
theorem given_ae_eq {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {Q : Measure Ω} {Z : Ω → A} {V V' : Ω → Y} {K K' : A → Measure Y} (h : Given Q Z V K)
    (hV : V =ᵐ[Q] V') (hK : K =ᵐ[Q.map Z] K') : Given Q Z V' K' := by
  obtain ⟨hZ, hVm, hKm, hp, hrect⟩ := h
  refine ⟨hZ, hVm.congr hV, hKm.congr hK, ?_, fun S B hS hB => ?_⟩
  · filter_upwards [hp, hK] with a ha e
    exact e ▸ ha
  have h1 : Q {ω | Z ω ∈ S ∧ V' ω ∈ B} = Q {ω | Z ω ∈ S ∧ V ω ∈ B} := by
    refine measure_congr (eventuallyEq_set.2 ?_)
    filter_upwards [hV] with ω e
    simp only [mem_setOf_eq, e]
  rw [h1, hrect S B hS hB]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_of_ae_map hZ hK] with ω e
  rw [e]

/-! ### The stroke of a stage -/

/-- The path which the stroke of a stage draws, in the chart of the stage. -/
def stageStroke (k : ℝ) (w : Word) (h : HField) : Curve := (sampleStage (k, w, h)).path

/-- The chord law of a stroke state is the chordal law of its word, carried by both charts. -/
theorem strokeData_law (φ : SphereMap) (c : Cursor) (k : ℝ) :
    (strokeData φ c).law k = (chordal k c.w).map (fun a => a.map (φ ∘ c.chart)) := rfl

/-- Markov property at a stage: given the history of the first `n` stages, on an event of the history
on which the walk goes on and its word is ready, the next stroke is the chord of that word. -/
theorem stage_stroke {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {k : ℝ} {s : Side}
    (hk : ordinary k) (hsamp : Sampler sampleStage)
    {prior : Ω → X} {F : Ω → Pass}
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data.valid)
    (hFfresh : ∀ n, Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hFhist : AEMeasurable (fun ω => (F ω).endHistory) P)
    (n : ℕ) {E : Set (X × History × Word)} (hE : MeasurableSet E)
    (hready : ∀ z ∈ E, z.2.2.ready) (hdone : ∀ z ∈ E, (z.2.1 n).2.2.1 = false) :
    Given (P.restrict {ω | (prior ω, (F ω).history n, ((F ω).cursor n).w) ∈ E})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => stageStroke k ((F ω).cursor n).w ((F ω).cursor n).h)
      (fun z => chordal k z.2.2) := by
  set Z : Ω → X × History × Word :=
    fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w) with hZdef
  set D : Set Ω := {ω | ((F ω).cursor n).done = false}
  have hfresh := hFfresh n
  have hord : ∀ᵐ ω ∂P, ((F ω).cursor n).w.ordered :=
    (upArcCode_eq_of_step_fresh hk hsamp hFk hFs hFdata hFfresh hFhist).mono fun ω h => (h.2 n).1
  let Ψ : (X × History × Word) × HField → Curve :=
    fun q => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, q.1.2.2, q.2)))
  have hΨ : Measurable Ψ :=
    (measurable_samplePath (k := k) hsamp).comp
      (measurable_fst.snd.snd.prodMk measurable_snd)
  let L : Kernel (X × History × Word) Curve :=
    ⟨fun z => chordalCode k hk.1 z.2.2, (measurable_chordalCode hk.1 hsamp).comp measurable_snd.snd⟩
  have : IsMarkovKernel L := ⟨fun z => isProbabilityMeasure_chordalCode hk.1 hsamp z.2.2⟩
  have code : Given (P.restrict D) Z (fun ω => Ψ (Z ω, ((F ω).cursor n).h)) L := by
    refine given_push hfresh hΨ measurable_id L ?_
    filter_upwards [ae_restrict_of_ae hord] with ω hω
    have hL : (N5_3.exists_word_field_kernel k hk.1).choose (Z ω).2.2 = (Z ω).2.2.field k :=
      (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ hω
    have hprob : IsProbabilityMeasure ((Z ω).2.2.field k) := N7_1F.isProb_word k _
    show _ = chordalCode k hk.1 (Z ω).2.2
    unfold chordalCode
    simp only [hL, hprob, ↓reduceIte]
    rfl
  have hDeq : ∀ ω, D ω ↔ (((F ω).history n) n).2.2.1 = false := fun ω => by
    show ((F ω).cursor n).done = false ↔ ((F ω).cursor (min n n)).done = false
    rw [min_self]
  have hsub : Z ⁻¹' E ∩ D = Z ⁻¹' E :=
    inter_eq_left.2 fun ω h => (hDeq ω).2 (hdone _ h)
  have hZE : NullMeasurableSet (Z ⁻¹' E) (P.restrict D) := code.1.nullMeasurable hE
  have hQ : (P.restrict D).restrict (Z ⁻¹' E) = P.restrict (Z ⁻¹' E) := by
    rw [Measure.restrict_restrict₀ hZE, hsub]
  have res := given_restrict_ae code hE
  rw [hQ] at res
  show Given (P.restrict (Z ⁻¹' E)) Z _ _
  -- the sampled stage is a generated one
  have hgood : ∀ᵐ ω ∂P.restrict D, (Z ω).2.2.ready →
      stageStroke k (Z ω).2.2 ((F ω).cursor n).h = Ψ (Z ω, ((F ω).cursor n).h) := by
    obtain ⟨hGm, hGae⟩ := goodSteps_facts hk hsamp
    have h1 : ∀ᵐ ω ∂P.restrict D, ((Z ω).2.2, ((F ω).cursor n).h) ∈ goodSteps k :=
      N1_1.ae_of_given hfresh
        (E := {q : (X × History × Word) × HField | (q.1.2.2, q.2) ∈ goodSteps k})
        ((measurable_fst.snd.snd.prodMk measurable_snd) hGm)
        (Eventually.of_forall fun z => hGae z.2.2)
    filter_upwards [h1] with ω hω hr
    exact PathMeasurable.path_eq_raw (hω hr).1.1.2.2
  have hrestr : ∀ᵐ ω ∂P.restrict (Z ⁻¹' E), Z ω ∈ E := by
    rw [← hQ]
    exact ae_restrict_mem₀ hZE
  refine given_ae_eq res ?_ ?_
  · have h2 : ∀ᵐ ω ∂P.restrict (Z ⁻¹' E), (Z ω).2.2.ready →
        stageStroke k (Z ω).2.2 ((F ω).cursor n).h = Ψ (Z ω, ((F ω).cursor n).h) := by
      rw [← hQ]
      exact ae_restrict_of_ae hgood
    filter_upwards [h2, hrestr] with ω h hm
    exact (h (hready _ hm)).symm
  · have hmap : (P.restrict (Z ⁻¹' E)).map Z = ((P.restrict D).map Z).restrict E := by
      rw [← hQ]
      exact (Measure.restrict_map_of_aemeasurable code.1 hE).symm
    rw [hmap]
    filter_upwards [ae_restrict_mem hE] with z hz
    exact chordalCode_eq hk hsamp (hready z hz)

/-! ### The pass drawn from the field of one side -/

/-- The history events of a stage at which the walk goes on, has not met `G`, and has a ready word. -/
def liveBefore (G : Set Sph) (n : ℕ) : Set (Unit × History × Word) :=
  {z | z.2.1 ∈ unreached G n ∧ (z.2.1 n).2.2.1 = false ∧ z.2.2.ready}

theorem measurableSet_liveBefore {G : Set Sph} (hG : IsCompact G) (n : ℕ) :
    MeasurableSet (liveBefore G n) := by
  refine ((measurableSet_unreached hG n).preimage measurable_snd.fst).inter (MeasurableSet.inter ?_ ?_)
  · have hm : Measurable fun z : Unit × History × Word => (z.2.1 n).2.2.1 :=
      ((measurable_pi_apply n).comp measurable_snd.fst).snd.snd.fst
    exact hm (measurableSet_singleton false)
  · exact measurable_snd.snd N62_4.measurableSet_ready_word

/-- The stroke at a stage of the pass read from the field of its side, before the gate is met. -/
theorem walk_stage {k : ℝ} (s : Side) {u : Wall} (hk : ordinary k) (hu : u.valid)
    {G : Set Sph} (hG : IsCompact G) (n : ℕ) {E : Set (Unit × History × Word)}
    (hE : MeasurableSet E) :
    let F := upPass k s u
    let Z := fun h => ((), (F h).history n, ((F h).cursor n).w)
    Given (((passWord k s u).field k).restrict (Z ⁻¹' (liveBefore G n ∩ E))) Z
      (fun h => stageStroke k ((F h).cursor n).w ((F h).cursor n).h)
      (fun z => chordal k z.2.2) := by
  intro F Z
  obtain ⟨hsamp, hP, -, hfresh, -⟩ := N7_3.n7_3_strict k s u hk hu
  have := hP
  have hhist : AEMeasurable (fun h => (F h).endHistory) ((passWord k s u).field k) :=
    (measurable_snd.fst).comp_aemeasurable hfresh.2.1
  exact stage_stroke (F := F) (prior := fun _ => ()) hk hsamp (fun _ => rfl) (fun _ => rfl)
    (Eventually.of_forall fun _ => hu) hfresh.1 hhist n
    ((measurableSet_liveBefore hG n).inter hE) (fun z hz => hz.1.2.2) (fun z hz => hz.1.2.1)

end IGBlueprint.Lib.N11_4
