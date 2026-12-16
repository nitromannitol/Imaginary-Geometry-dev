import IGBlueprint.S02Path
import IGBlueprint.Lib.N1_1
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N6_3Iso

/-!
# Node 3.2: uniqueness of the chordal law, mirror symmetry of adjacent chords

* **Uniqueness of the path law** (`chordal_eq`): every stage law of a word has the path law
  `chordal q w`. A generated stage is read off its killed drive: the trace is Leo's Borel
  reconstruction `LP.drivingTrace` of the killed driver (`ctrace_killed`), so the path is a fixed
  measurable function `pathOf` of the killed drive, whose law is unique by 2.1.
* **Reflection of adjacent stage laws** (`isStageLaw_refl_adj`): negating the driver exchanges the
  two adjacent weights.
* **Mirror symmetry** (`adj_mirror`): `inChart mirror (adjLaw k b a) = adjLaw k a b`.
* **Reversal commutes with charts** (`rev_map`, `rev_inChart`), chords stay in the closed
  half-plane (`ae_trace`), and `exchange` is an involution of the closed half-plane.
* **Reduction of `AdjacentReversal`** to the invariance under reversal and `antiExchange`
  (`adjacentReversal_of_invariance`), and to its first clause (`adjacentReversal_of`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N3_2

open IGBlueprint IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N1_1

/-! ### The path read off a drive -/

/-- The stage whose trace is read off its drive. -/
def stageOf (d : Drive) : Stage := { toDrive := d, η := ctrace d }

/-- The path read off a drive. -/
def pathOf (d : Drive) : Curve := Curve.ofRaw (raw (stageOf d))

theorem measurable_stageOf : Measurable stageOf := by
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have mW : Measurable fun d : Drive => d.W := measurable_fst.comp hDr
  have ml : Measurable fun d : Drive => d.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hDr))
  have hdt : Measurable fun d : Drive => (InteractingSLE.LP.drivingTrace (d.life, d.W)).2 :=
    measurable_snd.comp (InteractingSLE.LP.measurable_drivingTrace.comp (ml.prodMk mW))
  have hη : Measurable fun d : Drive => ctrace d :=
    measurable_creg fun s => (measurable_pi_apply s).comp hdt
  refine measurable_of_comap ?_
  simp only [Function.comp_def]
  refine measurable_id.prodMk (hη.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext d
  exact decide_eq_true (continuous_creg _)

theorem measurable_pathOf : Measurable pathOf := measurable_path'.comp measurable_stageOf

theorem raw_congr {a b : Stage} (hη : a.η = b.η) (hl : a.life = b.life) : raw a = raw b := by
  rcases a with ⟨⟨W, V, l⟩, η⟩
  rcases b with ⟨⟨W', V', l'⟩, η'⟩
  obtain rfl : η = η' := hη
  obtain rfl : l = l' := hl
  rfl

theorem path_congr {a b : Stage} (hη : a.η = b.η) (hl : a.life = b.life) : a.path = b.path := by
  rcases a with ⟨⟨W, V, l⟩, η⟩
  rcases b with ⟨⟨W', V', l'⟩, η'⟩
  obtain rfl : η = η' := hη
  obtain rfl : l = l' := hl
  rfl

/-- **The trace of a generated stage is read off its killed drive.** -/
theorem ctrace_killed {a : Stage} {w : Word} (hfr : a.toDrive.frozen w) (hg : a.generated)
    (hw0 : a.W 0 = 0) : ctrace (a.toDrive.killed w) = a.η := by
  have hc : Continuous a.η := (good_of_generated hg).1
  have hdt := congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq
    (w' := (a.toDrive.killed w).W) hg.1 hfr.1.continuousOn hw0
    (fun s hs => by simp [Drive.killed, hs]))
  have e : (fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal) = a.η := funext fun t => by
    rcases le_total (t : ℝ≥0∞) a.life with h | h
    · rw [min_eq_left h, ENNReal.toNNReal_coe]
    · rw [min_eq_right h]; exact (hg.2.2.1 t h).symm
  unfold ctrace
  rw [show (a.toDrive.killed w).life = a.life from rfl, hdt, e]
  exact creg_eq hc

theorem path_eq_pathOf {a : Stage} {w : Word} (hfr : a.toDrive.frozen w) (hg : a.generated)
    (hw0 : a.W 0 = 0) : Curve.ofRaw (raw a) = pathOf (a.toDrive.killed w) := by
  unfold pathOf
  congr 1
  exact raw_congr (ctrace_killed hfr hg hw0).symm rfl

/-- **The path law of a stage law is the image of its driving law.** -/
theorem map_path_of_isStageLaw {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {ν : Measure Stage}
    (h : IsStageLaw q w ν) : ∃ D, IsDrivingLaw q w D ∧ ν.map Stage.path = D.map pathOf := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hae⟩, hXa, hlaw⟩ := h
  have hK := ((n2_1 q w hq hw).2 e (Stage.toDrive ∘ X) F B hE).1
  refine ⟨e.law.map fun ω => ((Stage.toDrive ∘ X) ω).killed w,
    ⟨e, Stage.toDrive ∘ X, F, B, hE, hK, rfl⟩, ?_⟩
  have hgood : ∀ᵐ a ∂ν, a ∈ good := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ good) hXa measurableSet_good]
    filter_upwards [hae] with ω h
    exact good_of_generated h.2
  calc ν.map Stage.path = ν.map (fun a => Curve.ofRaw (raw a)) :=
        Measure.map_congr (hgood.mono fun a ha => path_eq_raw ha)
    _ = e.law.map ((fun a => Curve.ofRaw (raw a)) ∘ X) := by
        rw [← hlaw, Measure.map_map measurable_path' hXm]
    _ = e.law.map (pathOf ∘ fun ω => ((Stage.toDrive ∘ X) ω).killed w) := by
        refine Measure.map_congr ?_
        filter_upwards [hae, hE.2.2.2.2.2] with ω h1 h3
        exact path_eq_pathOf h1.1 h1.2 h3.1
    _ = _ := (AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable hK).symm

/-- **All stage laws of a word have the same path law.** -/
theorem map_path_unique {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {ν₁ ν₂ : Measure Stage}
    (h₁ : IsStageLaw q w ν₁) (h₂ : IsStageLaw q w ν₂) : ν₁.map Stage.path = ν₂.map Stage.path := by
  obtain ⟨D₁, hD₁, e₁⟩ := map_path_of_isStageLaw hq hw h₁
  obtain ⟨D₂, hD₂, e₂⟩ := map_path_of_isStageLaw hq hw h₂
  rw [e₁, e₂, (n2_1 q w hq hw).1.unique hD₁ hD₂]

/-- **The chordal law is the path law of any stage law.** -/
theorem chordal_eq {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {ν : Measure Stage}
    (h : IsStageLaw q w ν) : chordal q w = ν.map Stage.path :=
  map_path_unique hq hw (Classical.epsilon_spec (exists_isStageLaw hq hw)) h

theorem ae_good {q : ℝ} {w : Word} {ν : Measure Stage} (h : IsStageLaw q w ν) :
    ∀ᵐ a ∂ν, a ∈ good := by
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := h
  rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ good) hXa measurableSet_good]
  filter_upwards [hae] with ω h
  exact good_of_generated h.2

/-! ### Adjacent words under reflection -/

theorem ordered_adj (a b : ℝ) : (Word.adjacent a b).ordered := by
  have hL : ∀ i, (Word.adjacent a b).xL i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  have hR : ∀ i, (Word.adjacent a b).xR i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · rw [hL, hL]
  · rw [hL]
  · rw [hR, hR]
  · rw [hR]

theorem length_atSide_adj (a b : ℝ) (s : Side) :
    ((Word.adjacent a b).atSide s).length = ((Word.adjacent b a).atSide s.opp).length := by
  cases s <;> rfl

theorem evolves_refl_adj {q a b : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ}
    (h : Evolves q (Word.adjacent b a) P 𝓕 X B) :
    Evolves q (Word.adjacent a b) P 𝓕 (reflDrive ∘ X) (-B) := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2.reflect
  have h1 : (Word.adjacent b a).right.length = 1 := rfl
  have h1' : (Word.adjacent b a).left.length = 1 := rfl
  refine evo_congr (xL := -(Word.adjacent b a).xR) (xR := -(Word.adjacent b a).xL)
    (ρL := (Word.adjacent b a).ρR) (ρR := (Word.adjacent b a).ρL) ?_ ?_ ?_ ?_ h2
  · funext i
    rcases i with ⟨k, hk⟩
    obtain rfl : k = 0 := by omega
    show -(0 : ℝ) = 0
    simp
  · funext i
    rcases i with ⟨k, hk⟩
    obtain rfl : k = 0 := by omega
    show -(0 : ℝ) = 0
    simp
  · funext i
    rcases i with ⟨k, hk⟩
    obtain rfl : k = 0 := by omega
    rfl
  · funext i
    rcases i with ⟨k, hk⟩
    obtain rfl : k = 0 := by omega
    rfl

theorem frozen_refl_adj {a b : ℝ} {d : Drive} (h : d.frozen (Word.adjacent b a)) :
    (reflDrive d).frozen (Word.adjacent a b) := by
  obtain ⟨hW, hV, hpad, hfr⟩ := h
  refine ⟨hW.neg, fun s i => (hV s.opp i).neg, fun s i hi => ?_, fun t ht => ?_⟩
  · rw [length_atSide_adj] at hi
    funext t
    show -d.V s.opp i t = 0
    rw [hpad s.opp i hi]
    simp
  · obtain ⟨h1, h2⟩ := hfr t ht
    exact ⟨by simp [reflDrive, h1], fun s i => by simp [reflDrive, h2]⟩

/-- **Reflection of an adjacent stage law** exchanges the two weights. -/
theorem isStageLaw_refl_adj {q a b : ℝ} {ν : Measure Stage}
    (h : IsStageLaw q (Word.adjacent b a) ν) :
    IsStageLaw q (Word.adjacent a b) (ν.map reflStage) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hae⟩, hlaw⟩ := h
  refine ⟨e, reflStage ∘ X, ⟨measurable_reflStage.comp hXm, ⟨F, -B, evolves_refl_adj hE⟩, ?_⟩, ?_⟩
  · filter_upwards [hae] with ω hω
    exact ⟨frozen_refl_adj hω.1, generated_refl hω.2⟩
  · refine ⟨(measurable_reflStage.comp hXm).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_reflStage hXm, hlaw.2]

/-! ### Mirror symmetry -/

/-- **Mirror symmetry of adjacent chords** (the third clause of `AdjacentReversal` rests on it). -/
theorem adj_mirror (k a b : ℝ) (hk : 0 < k) :
    inChart mirror (adjLaw k b a) = adjLaw k a b := by
  set ν := stageLaw k (Word.adjacent b a) with hνdef
  have hν : IsStageLaw k (Word.adjacent b a) ν :=
    Classical.epsilon_spec (exists_isStageLaw hk (ordered_adj b a))
  have hν' := isStageLaw_refl_adj hν
  have hrg : ∀ᵐ x ∂ν, reflStage x ∈ good :=
    (ae_map_iff measurable_reflStage.aemeasurable measurableSet_good).1 (ae_good hν')
  symm
  calc adjLaw k a b = (ν.map reflStage).map Stage.path := chordal_eq hk (ordered_adj a b) hν'
    _ = (ν.map reflStage).map (fun x => Curve.ofRaw (raw x)) :=
        Measure.map_congr ((ae_good hν').mono fun x hx => path_eq_raw hx)
    _ = ν.map ((fun x => Curve.ofRaw (raw x)) ∘ reflStage) :=
        Measure.map_map measurable_path' measurable_reflStage
    _ = ν.map (cmap iso_mirror ∘ Stage.path) := by
        refine Measure.map_congr ?_
        filter_upwards [ae_good hν, hrg] with x h1 h2
        show Curve.ofRaw (raw (reflStage x)) = cmap iso_mirror x.path
        rw [← path_eq_raw h2, path_refl h1]
    _ = (ν.map Stage.path).map (cmap iso_mirror) :=
        (AEMeasurable.map_map_of_aemeasurable (measurable_cmap iso_mirror).aemeasurable
          (aemeasurable_path hk (ordered_adj b a))).symm
    _ = inChart mirror (adjLaw k b a) := by
        unfold inChart
        rw [map_eq_cmap' iso_mirror]
        rfl

/-! ### Chords stay in the closed half-plane -/

theorem im_nonneg {a : Stage} (h : a.generated) (t : ℝ≥0) : 0 ≤ (a.η t).im := by
  by_cases ht : (t : ℝ≥0∞) ≤ a.life
  · exact h.2.1 t ht
  · push_neg at ht
    rw [h.2.2.1 t ht.le]
    exact h.2.1 _ ENNReal.coe_toNNReal_le_self

theorem trace_raw {a : Stage} (h : a.generated) : (Curve.ofRaw (raw a)).trace ⊆ closure half := by
  refine N17_2Comp.trace_ofRaw_subset isClosed_closure fun u => ?_
  rw [raw_apply, if_pos (good_of_generated h)]
  unfold Stage.fromTime
  split_ifs with hu
  · exact N1_1.pt_mem_cl (im_nonneg h _)
  · unfold Stage.endPoint
    split_ifs with hl
    · exact N17_2Chart.pole_mem
    · exact N1_1.pt_mem_cl (im_nonneg h _)

/-- **Chords stay in the closed half-plane.** -/
theorem ae_trace {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) :
    ∀ᵐ c ∂chordal q w, c.trace ⊆ closure half := by
  have hS : IsStageLaw q w (stageLaw q w) := Classical.epsilon_spec (exists_isStageLaw hq hw)
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hS
  have hT := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  show ∀ᵐ c ∂(stageLaw q w).map Stage.path, c.trace ⊆ closure half
  refine (ae_map_iff (p := fun c : Curve => c.trace ⊆ closure half)
    (aemeasurable_path hq hw) hT).2 ?_
  have hgt : ∀ᵐ a ∂stageLaw q w, a ∈ good ∧ (Curve.ofRaw (raw a)).trace ⊆ closure half := by
    rw [← hlaw]
    refine (ae_map_iff (p := fun a : Stage => a ∈ good ∧ (Curve.ofRaw (raw a)).trace ⊆ closure half)
      hXa (measurableSet_good.inter (measurable_path' hT))).2 ?_
    filter_upwards [hae] with ω hω
    exact ⟨good_of_generated hω.2, trace_raw hω.2⟩
  filter_upwards [hgt] with a ha
  rw [path_eq_raw ha.1]
  exact ha.2

/-! ### The exchange and the mirror on the closed half-plane -/

theorem exchange_exchange (x : Sph) : exchange (exchange x) = x := by
  induction x using OnePoint.rec with
  | infty =>
    show exchange (exchange pole) = pole
    rw [N6_3.exchange_pole, N6_3.exchange_zero]
  | coe z =>
    show exchange (exchange (pt z)) = pt z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [N6_3.exchange_zero, N6_3.exchange_pole]
    · have hz' : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz)
      rw [N6_3.exchange_pt hz, N6_3.exchange_pt hz']
      simp

theorem mapsTo_exchange : MapsTo exchange (closure half) (closure half) := by
  intro x hx
  rcases N1_1.mem_cl_cases hx with rfl | ⟨z, hz, rfl⟩
  · rw [N6_3.exchange_pole]
    exact N1_1.pt_mem_cl (by simp)
  · rcases eq_or_ne z 0 with rfl | hz0
    · rw [N6_3.exchange_zero]
      exact N17_2Chart.pole_mem
    · rw [N6_3.exchange_pt hz0]
      refine N1_1.pt_mem_cl ?_
      simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_nonneg hz (Complex.normSq_nonneg z)

theorem continuous_mirror : Continuous mirror := by
  refine OnePoint.continuous_map (continuous_star.neg) ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simpa using tendsto_norm_cobounded_atTop (E := ℂ)

/-! ### Reversal commutes with reading in a chart -/

theorem trace_rev_subset {c : Curve} {K : Set Sph} (hK : IsClosed K) (hc : c.trace ⊆ K) :
    c.rev.trace ⊆ K := by
  rw [N17_2Rev.rev_eq]
  exact N17_2Comp.trace_ofRaw_subset hK fun u => hc (N17_2Chart.rep_mem_trace c _)

theorem rev_map {c : Curve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K) (hc : c.trace ⊆ K)
    (hg : ContinuousOn g K) : (c.map g).rev = c.rev.map g := by
  have hp : ∀ u, c.rep u ∈ K := fun u => hc (N17_2Chart.rep_mem_trace c u)
  rw [N17_2Chart.map_eq hK hc hg, N17_2Rev.rev_ofRaw, N17_2Rev.rev_eq,
    N17_2Chart.map_ofRaw (p := N17_2Rev.revRaw c.rep) hK (fun u => hp _) hg]
  rfl

/-- **Reversal commutes with reading in a chart continuous on the traces.** -/
theorem rev_inChart {P : Measure Curve} {f : SphereMap} {K : Set Sph} (hK : IsClosed K)
    (htr : ∀ᵐ c ∂P, c.trace ⊆ K) (hf : ContinuousOn f K) :
    (inChart f P).map Curve.rev = inChart f (P.map Curve.rev) := by
  have hKc : IsCompact K := hK.isCompact
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hT := (N17_2Chart.isClosed_traceIn hK).measurableSet
  have htr' : ∀ᵐ c ∂P.map Curve.rev, c.trace ⊆ K := by
    refine (ae_map_iff hrev.aemeasurable hT).2 ?_
    filter_upwards [htr] with c hc
    exact trace_rev_subset hK hc
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable hrev.aemeasurable
      (N17_2Chart.aemeasurable_map hKc hf htr),
    AEMeasurable.map_map_of_aemeasurable (N17_2Chart.aemeasurable_map hKc hf htr')
      hrev.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [htr] with c hc
  exact rev_map hKc hc hf

/-! ### The second and third clauses from the first -/

/-- **Second clause of `AdjacentReversal` from the first.** -/
theorem clause2_of {k a b : ℝ} (hk : 0 < k)
    (h1 : (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a))
    {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    (inChart f (adjLaw k a b)).map Curve.rev = inChart (f ∘ exchange) (adjLaw k b a) := by
  rw [rev_inChart (P := adjLaw k a b) isClosed_closure (ae_trace hk (ordered_adj a b)) hf, h1,
    N17_2Comp.inChart_inChart (P := adjLaw k b a) (ae_trace hk (ordered_adj b a)) hf
      N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange]

/-- **Third clause of `AdjacentReversal` from the first**, by mirror symmetry. -/
theorem clause3_of {k a b : ℝ} (hk : 0 < k)
    (h1 : (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a)) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b := by
  rw [h1, show antiExchange = mirror ∘ exchange from rfl,
    N17_2Comp.inChart_inChart (P := adjLaw k b a) (ae_trace hk (ordered_adj b a))
      (continuous_mirror.comp N17_2Rev.continuous_exchange).continuousOn
      N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange]
  have e : (mirror ∘ exchange) ∘ exchange = mirror :=
    funext fun x => congrArg mirror (exchange_exchange x)
  rw [e]
  exact adj_mirror k a b hk

/-- **`AdjacentReversal` from its first clause**: the conjunction of the three clauses, with
`backwards μ = μ.map Curve.rev`. -/
theorem adjacentReversal_of {k a b : ℝ} (hk : 0 < k)
    (h1 : (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a)) :
    (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a) ∧
      (∀ U x y f, ChordChart f U x y →
        (inChart f (adjLaw k a b)).map Curve.rev = inChart (f ∘ exchange) (adjLaw k b a)) ∧
      inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b :=
  ⟨h1, fun _ _ _ _ hC => clause2_of hk h1 hC.1.2, clause3_of hk h1⟩

/-! ### The first clause from the invariance -/

theorem mapsTo_mirror : MapsTo mirror (closure half) (closure half) := by
  intro x hx
  rcases N1_1.mem_cl_cases hx with rfl | ⟨z, hz, rfl⟩
  · exact N17_2Chart.pole_mem
  · rw [mirror_pt]
    refine N1_1.pt_mem_cl ?_
    simpa using hz

theorem mapsTo_antiExchange : MapsTo antiExchange (closure half) (closure half) :=
  mapsTo_mirror.comp mapsTo_exchange

theorem continuous_antiExchange : Continuous antiExchange :=
  continuous_mirror.comp N17_2Rev.continuous_exchange

/-- **The first clause from the invariance under reversal and `antiExchange`** (the printed
proof's main step), by mirror symmetry. -/
theorem clause1_of {k a b : ℝ} (hk : 0 < k)
    (h3 : inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b) :
    (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a) := by
  have htr : ∀ᵐ c ∂(adjLaw k a b).map Curve.rev, c.trace ⊆ closure half := by
    refine (ae_map_iff N17_2Rev.continuous_rev.measurable.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [ae_trace hk (ordered_adj a b)] with c hc
    exact trace_rev_subset isClosed_closure hc
  have e : exchange ∘ mirror ∘ antiExchange = id := funext fun x => by
    show exchange (mirror (mirror (exchange x))) = x
    rw [mirror_mirror, exchange_exchange]
  calc (adjLaw k a b).map Curve.rev = inChart id ((adjLaw k a b).map Curve.rev) :=
        (inChart_id _).symm
    _ = inChart (exchange ∘ mirror ∘ antiExchange) ((adjLaw k a b).map Curve.rev) := by rw [e]
    _ = inChart exchange (inChart mirror (inChart antiExchange ((adjLaw k a b).map Curve.rev))) := by
        rw [N17_2Comp.inChart_inChart (P := (adjLaw k a b).map Curve.rev) htr
            continuous_mirror.continuousOn continuous_antiExchange.continuousOn
            mapsTo_antiExchange,
          N17_2Comp.inChart_inChart (P := (adjLaw k a b).map Curve.rev) htr
            N17_2Rev.continuous_exchange.continuousOn
            (continuous_mirror.comp continuous_antiExchange).continuousOn
            (mapsTo_mirror.comp mapsTo_antiExchange)]
    _ = inChart exchange (adjLaw k b a) := by rw [h3, adj_mirror k b a hk]

/-- **`AdjacentReversal` from the invariance**: the three clauses, with
`backwards μ = μ.map Curve.rev`. -/
theorem adjacentReversal_of_invariance {k a b : ℝ} (hk : 0 < k)
    (h3 : inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b) :
    (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a) ∧
      (∀ U x y f, ChordChart f U x y →
        (inChart f (adjLaw k a b)).map Curve.rev = inChart (f ∘ exchange) (adjLaw k b a)) ∧
      inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b :=
  adjacentReversal_of hk (clause1_of hk h3)

end IGBlueprint.Lib.N3_2
