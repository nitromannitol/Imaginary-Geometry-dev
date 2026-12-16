import IGBlueprint.Lib.N6_3Zero
import IGBlueprint.Lib.N3_2
import InteractingSLE.Spec.Supplement.CounterflowSeedGermLocal
import InteractingSLE.Spec.Supplement.GW0
import InteractingSLE.Spec.Sec4.ZeroMarks
import InteractingSLE.Spec.Sec7.ContinuityProb2Restart

/-!
# Node 6.3, bridge G2: the initial germ of a legal word is the adjacent germ

* **The driver event of a germ set** (`germA`): the construction of `adj_germ_zeroOne`, as a
  set of driving paths in the past of every positive time (`germA_past`). On a generated stage
  with infinite lifetime the chord is in the germ set exactly when its driver is in `germA`
  (`mem_germA_iff`), so the probability of a germ set is that of a driver event
  (`stage_germ`).
* **Every two-seed evolution gives the adjacent value** (`twoSeed_prob`): its drive is an
  evolution of the adjacent word (`evolves_seedDrive`), whose killed law is unique by 2.1, and
  the adjacent value is read off any driving law (`adj_drive`).
* **Infinite lifetime of legal words** (`ae_life_top`) through Leo's GW0 group-end criterion.
* **The transfer** (`init_germ_of`): Leo's localization to the two-seed word
  (`CfNoReturn.Germ.ae_of_twoSeed`) moves the almost sure driver event of the adjacent word to
  the word itself, given the seed extension `SeedExt` (a mark at `0` on each side with the same
  seed weights). The extension holds with the word itself when it has a mark at `0` on each side
  (`seedExt_of_marks`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StageLaw

/-! ### The driver event of a germ set -/

/-- The stub set of a germ set at the `M`-th radius. -/
def germS (T : Set Curve) (hT : Germ stubSeq T) (M : ℕ) : Set Curve :=
  (MeasurableSpace.measurableSet_comap.1 (hT M)).choose

theorem germS_spec (T : Set Curve) (hT : Germ stubSeq T) (M : ℕ) :
    MeasurableSet (germS T hT M) ∧ stubSeq M ⁻¹' germS T hT M = T :=
  (MeasurableSpace.measurableSet_comap.1 (hT M)).choose_spec

/-- **The driver event of a germ set.** -/
def germA (T : Set Curve) (hT : Germ stubSeq T) : Set (ℝ≥0 → ℝ) :=
  ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : N ≤ M), G (rad M) ⁻¹' germS T hT M

theorem germA_past {T : Set Curve} (hT : Germ stubSeq T) (t : ℝ≥0) (ht : 0 < t) :
    MeasurableSet[InteractingSLE.LP.ZeroOne.pathPast t] (germA T hT) := by
  obtain ⟨M₀, hM₀⟩ := exists_rad_sq_le ht
  have e : germA T hT = ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : max N M₀ ≤ M), G (rad M) ⁻¹' germS T hT M := by
    ext x
    simp only [germA, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · intro h N
      exact h (max N M₀)
    · intro h N
      obtain ⟨M, hM, hx⟩ := h N
      exact ⟨M, (le_max_left _ _).trans hM, hx⟩
  rw [e]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun M =>
    MeasurableSet.iUnion fun hM => ?_
  exact InteractingSLE.LP.ZeroOne.pathPast_mono (hM₀ M ((le_max_right _ _).trans hM)) _
    (measurable_G_past (rad M) (germS_spec T hT M).1)

theorem measurableSet_germA {T : Set Curve} (hT : Germ stubSeq T) : MeasurableSet (germA T hT) :=
  InteractingSLE.LP.ZeroOne.pathPast_le 1 _ (germA_past hT 1 one_pos)

theorem measurableSet_of_germ {T : Set Curve} (hT : Germ stubSeq T) : MeasurableSet T := by
  rw [← (germS_spec T hT 0).2]
  exact measurable_stub _ (germS_spec T hT 0).1

/-- **On a generated stage the chord is in a germ set exactly when its driver is in `germA`.** -/
theorem mem_germA_iff {T : Set Curve} (hT : Germ stubSeq T) {a : Stage} (hg : a.generated)
    (hl : a.life = ⊤) (hW : Continuous a.W) (hw0 : a.W 0 = 0) :
    a.W ∈ germA T hT ↔ Curve.ofRaw (raw a) ∈ T := by
  have hM : ∀ M, (a.W ∈ G (rad M) ⁻¹' germS T hT M ↔ Curve.ofRaw (raw a) ∈ T) := fun M => by
    rw [mem_preimage, G_eq hg hl hW hw0 (rad_pos M) (rad_le_one M)]
    exact Set.ext_iff.1 (germS_spec T hT M).2 _
  simp only [germA, mem_iInter, mem_iUnion, exists_prop, hM]
  exact ⟨fun h => (h 0).choose_spec.2, fun h N => ⟨N, le_rfl, h⟩⟩

theorem measurable_driveW : Measurable fun d : Drive => d.W := by
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  exact measurable_fst.comp hDr

theorem measurable_stageW : Measurable fun a : Stage => a.W := by
  have h : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  exact measurable_driveW.comp (measurable_fst.comp h)

/-- **The probability of a germ set is that of a driver event.** -/
theorem stage_germ {q : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hX : Runs q w e.law X)
    (hgood : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0)
    {T : Set Curve} (hT : Germ stubSeq T) :
    (e.law.map X).map Stage.path T = e.law {ω | (X ω).W ∈ germA T hT} := by
  obtain ⟨hXm, -, hae⟩ := hX
  have hTm := measurableSet_of_germ hT
  have hgd : ∀ᵐ x ∂(e.law.map X), x ∈ good := by
    rw [ae_map_iff (p := fun x : Stage => x ∈ good) hXm.aemeasurable measurableSet_good]
    filter_upwards [hae] with ω h
    exact good_of_generated h.2
  rw [Measure.map_congr (hgd.mono fun x hx => path_eq_raw hx), Measure.map_map measurable_path' hXm,
    Measure.map_apply (measurable_path'.comp hXm) hTm]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [hae, hgood] with ω h1 h2
  exact (mem_germA_iff hT h1.2 h2.1 h2.2.1 h2.2.2).symm

/-! ### The adjacent value is read off every driving law of the adjacent word -/

theorem adj_drive {k a b : ℝ} (hk : 0 < k) (ha : -2 < a) (hb : -2 < b) {T : Set Curve}
    (hT : Germ stubSeq T) {D : Measure Drive} (hD : IsDrivingLaw k (Word.adjacent a b) D) :
    D {d | d.W ∈ germA T hT} = adjLaw k a b T := by
  have hS : IsStageLaw k (Word.adjacent a b) (stageLaw k (Word.adjacent a b)) :=
    Classical.epsilon_spec (exists_isStageLaw hk (ordered_adjacent a b))
  obtain ⟨e, X, hR, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  have hK := ((n2_1 k _ hk (ordered_adjacent a b)).2 e (Stage.toDrive ∘ X) F B hE).1
  have hD0 : IsDrivingLaw k (Word.adjacent a b)
      (e.law.map fun ω => ((Stage.toDrive ∘ X) ω).killed (Word.adjacent a b)) :=
    ⟨e, Stage.toDrive ∘ X, F, B, hE, hK, rfl⟩
  rw [(n2_1 k _ hk (ordered_adjacent a b)).1.unique hD hD0]
  haveI := hE.1
  have h2 := hE.2
  rw [xL_adjacent, xR_adjacent, ρL_adjacent, ρR_adjacent] at h2
  have hgood : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 := by
    filter_upwards [InteractingSLE.LP.ae_good hk ha hb h2] with ω h
    exact h
  have hs : MeasurableSet {d : Drive | d.W ∈ germA T hT} :=
    measurable_driveW (measurableSet_germA hT)
  rw [Measure.map_apply_of_aemeasurable hK hs]
  unfold adjLaw chordal
  rw [← hlaw.2, stage_germ ⟨hXm, ⟨F, B, hE⟩, hae⟩ hgood hT]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [hgood] with ω h
  have e1 : (((Stage.toDrive ∘ X) ω).killed (Word.adjacent a b)).W = (X ω).W := by
    funext t
    simp [Drive.killed, h.1]
  simp only [mem_preimage, mem_setOf_eq, e1]

/-! ### Two-seed evolutions -/

/-- The drive of a two-seed evolution. -/
def seedDrive {Ω : Type} (Gw : ℝ≥0 → Ω → ℝ) (Gl Gr : Fin 1 → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (ω : Ω) : Drive where
  W t := Gw t ω
  V s i t := if i = 0 then s.select (Gl 0 t ω) (Gr 0 t ω) else 0
  life := ζ ω

theorem evo_congrV {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL VL' : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR VR' : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h1 : VL = VL') (h2 : VR = VR')
    (h : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL' VR' B ζ := by
  subst h1 h2
  exact h

/-- **A two-seed evolution is an evolution of the adjacent word.** -/
theorem evolves_seedDrive {k a b : ℝ} {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Gw : ℝ≥0 → Ω → ℝ}
    {Gl Gr : Fin 1 → ℝ≥0 → Ω → ℝ} {Bh : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEEvolution k InteractingSLE.LP.twoSeedXL
      InteractingSLE.LP.twoSeedXR (fun _ => a) (fun _ => b) Q 𝓖 Gw Gl Gr Bh ζ) :
    Evolves k (Word.adjacent a b) Q 𝓖 (seedDrive Gw Gl Gr ζ) Bh := by
  refine ⟨inferInstance, ?_⟩
  have h' := N1_1.evo_congr (xL_adjacent a b).symm (xR_adjacent a b).symm (ρL_adjacent a b).symm
    (ρR_adjacent a b).symm h
  refine evo_congrV ?_ ?_ h'
  · funext i t ω
    obtain ⟨n, hn⟩ := i
    obtain rfl : n = 0 := by simpa [Word.adjacent] using hn
    simp [Drive.left, seedDrive, Side.select]
  · funext i t ω
    obtain ⟨n, hn⟩ := i
    obtain rfl : n = 0 := by simpa [Word.adjacent] using hn
    simp [Drive.right, seedDrive, Side.select]

/-- **Every two-seed evolution gives the adjacent value of a germ driver event.** -/
theorem twoSeed_prob {k a b : ℝ} (hk : 0 < k) (ha : -2 < a) (hb : -2 < b) {Ω : Type}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Gw : ℝ≥0 → Ω → ℝ}
    {Gl Gr : Fin 1 → ℝ≥0 → Ω → ℝ} {Bh : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEEvolution k InteractingSLE.LP.twoSeedXL
      InteractingSLE.LP.twoSeedXR (fun _ => a) (fun _ => b) Q 𝓖 Gw Gl Gr Bh ζ)
    {T : Set Curve} (hT : Germ stubSeq T) :
    Q (InteractingSLE.LP.ZeroOne.killedPath Gw ζ ⁻¹' germA T hT) = adjLaw k a b T := by
  have hE := evolves_seedDrive (k := k) h
  have hK := ((n2_1 k _ hk (ordered_adjacent a b)).2 ⟨Ω, ‹_›, Q⟩ _ 𝓖 Bh hE).1
  have hD : IsDrivingLaw k (Word.adjacent a b)
      (Q.map fun ω => (seedDrive Gw Gl Gr ζ ω).killed (Word.adjacent a b)) :=
    ⟨⟨Ω, ‹_›, Q⟩, _, 𝓖, Bh, hE, hK, rfl⟩
  have hs : MeasurableSet {d : Drive | d.W ∈ germA T hT} :=
    measurable_driveW (measurableSet_germA hT)
  rw [← adj_drive hk ha hb hT hD, Measure.map_apply_of_aemeasurable hK hs]
  rfl

/-- **Almost sure form**: the driver of a two-seed evolution is in the germ driver event
exactly when the adjacent value is `1`. -/
theorem twoSeed_ae {k a b : ℝ} (hk : 0 < k) (ha : -2 < a) (hb : -2 < b) {Ω : Type}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Gw : ℝ≥0 → Ω → ℝ}
    {Gl Gr : Fin 1 → ℝ≥0 → Ω → ℝ} {Bh : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEEvolution k InteractingSLE.LP.twoSeedXL
      InteractingSLE.LP.twoSeedXR (fun _ => a) (fun _ => b) Q 𝓖 Gw Gl Gr Bh ζ)
    {T : Set Curve} (hT : Germ stubSeq T) :
    ∀ᵐ ω ∂Q, ((fun t => Gw t ω) ∈ germA T hT ↔ adjLaw k a b T = 1) := by
  have hq := twoSeed_prob hk ha hb h hT
  have hm : MeasurableSet (InteractingSLE.LP.ZeroOne.killedPath Gw ζ ⁻¹' germA T hT) :=
    InteractingSLE.LP.ZeroOne.measurable_killedPath h.2.1 (measurableSet_germA hT)
  have hK : ∀ᵐ ω ∂Q, InteractingSLE.LP.ZeroOne.killedPath Gw ζ ω = fun t => Gw t ω := by
    filter_upwards [InteractingSLE.LP.ae_good hk ha hb h] with ω hω
    funext t
    simp [InteractingSLE.LP.ZeroOne.killedPath, InteractingSLE.Sec7.killedProc, hω.1]
  rcases adj_germ_zeroOne k a b hk ha hb T hT with h0 | h1
  · rw [h0] at hq
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hq, hK] with ω hω e
    have hω' : InteractingSLE.LP.ZeroOne.killedPath Gw ζ ω ∉ germA T hT := hω
    rw [e] at hω'
    simp [hω', h0]
  · rw [h1] at hq
    have hc := (prob_compl_eq_zero_iff hm).2 hq
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc, hK] with ω hω e
    have hω' : InteractingSLE.LP.ZeroOne.killedPath Gw ζ ω ∈ germA T hT := by
      by_contra hn
      exact hω hn
    rw [e] at hω'
    simp [hω', h1]

/-! ### Infinite lifetime of legal words -/

theorem atSide_left' (w : Word) : w.atSide .left = w.left := by
  simp [Word.atSide, Side.select]

theorem atSide_right' (w : Word) : w.atSide .right = w.right := by
  simp [Word.atSide, Side.select]

theorem leftAdm {w : Word} (hw : w.legal) :
    InteractingSLE.Theorem14.GW0.LeftGroupEndsAdmissible w.xL w.ρL := by
  intro j hj
  have hc := hw.2 .left |w.xL j| (abs_nonneg _)
  have hneg : ∀ i, w.xL i ≤ 0 := hw.1.2.1
  convert hc using 1
  rw [Finset.sum_filter]
  unfold Word.cum
  simp only
  rw [atSide_left']
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if i ≤ j then w.ρL i else 0) = if |w.xL i| ≤ |w.xL j| then w.ρL i else 0
  have hiff : i ≤ j ↔ |w.xL i| ≤ |w.xL j| := by
    rw [abs_of_nonpos (hneg i), abs_of_nonpos (hneg j)]
    constructor
    · intro hij
      have := hw.1.1 hij
      linarith
    · intro hle
      by_contra hn
      have := hj i (lt_of_not_ge hn)
      linarith
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem rightAdm {w : Word} (hw : w.legal) :
    InteractingSLE.Theorem14.GW0.RightGroupEndsAdmissible w.xR w.ρR := by
  intro j hj
  have hc := hw.2 .right |w.xR j| (abs_nonneg _)
  have hpos : ∀ i, 0 ≤ w.xR i := hw.1.2.2.2
  convert hc using 1
  rw [Finset.sum_filter]
  unfold Word.cum
  simp only
  rw [atSide_right']
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if i ≤ j then w.ρR i else 0) = if |w.xR i| ≤ |w.xR j| then w.ρR i else 0
  have hiff : i ≤ j ↔ |w.xR i| ≤ |w.xR j| := by
    rw [abs_of_nonneg (hpos i), abs_of_nonneg (hpos j)]
    constructor
    · intro hij
      exact hw.1.2.2.1 hij
    · intro hle
      by_contra hn
      have := hj i (lt_of_not_ge hn)
      linarith
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

/-! ### The seed weights -/

theorem seedSum_left (w : Word) : InteractingSLE.Sec2.seedSum w.xL w.ρL = w.cum .left 0 := by
  unfold InteractingSLE.Sec2.seedSum Word.cum
  rw [Finset.sum_filter]
  simp only
  rw [atSide_left']
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if w.xL i = 0 then w.ρL i else 0) = if |w.xL i| ≤ 0 then w.ρL i else 0
  simp only [abs_nonpos_iff]

theorem seedSum_right (w : Word) : InteractingSLE.Sec2.seedSum w.xR w.ρR = w.cum .right 0 := by
  unfold InteractingSLE.Sec2.seedSum Word.cum
  rw [Finset.sum_filter]
  simp only
  rw [atSide_right']
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if w.xR i = 0 then w.ρR i else 0) = if |w.xR i| ≤ 0 then w.ρR i else 0
  simp only [abs_nonpos_iff]

/-! ### The transfer -/

/-- **The seed extension.** Every evolution of `w` extends, with the same driver, Brownian
motion and lifetime, to an evolution of an ordered word with a mark at `0` on each side and
the seed weights of `w`. -/
def SeedExt (k : ℝ) (w : Word) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → ℝ) (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ)
    (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
    InteractingSLE.IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ →
    ∃ (nL nR : ℕ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
      (VL' : Fin nL → ℝ≥0 → Ω → ℝ) (VR' : Fin nR → ℝ≥0 → Ω → ℝ) (pL : Fin nL) (pR : Fin nR),
      InteractingSLE.IsOrderedForceWord xL xR ∧ xL pL = 0 ∧ xR pR = 0 ∧
      InteractingSLE.Sec2.seedSum xL ρL = w.cum .left 0 ∧
      InteractingSLE.Sec2.seedSum xR ρR = w.cum .right 0 ∧
      InteractingSLE.IsIntegratedSLEEvolution k xL xR ρL ρR P 𝓕 W VL' VR' B ζ

/-- **A word with a mark at `0` on each side is its own seed extension.** -/
theorem seedExt_of_marks {k : ℝ} {w : Word} (hw : w.ordered) {pL : Fin w.left.length}
    {pR : Fin w.right.length} (hpL : w.xL pL = 0) (hpR : w.xR pR = 0) : SeedExt k w :=
  fun _ _ _ VL VR _ _ h => ⟨_, _, w.xL, w.xR, w.ρL, w.ρR, VL, VR, pL, pR, hw, hpL, hpR,
    seedSum_left w, seedSum_right w, h⟩

/-- **G2: the initial germ of a legal word is the adjacent germ**, given the seed extension. -/
theorem init_germ_of (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (hseed : SeedExt k w)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hS : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, hR, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  haveI := hE.1
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (leftAdm hw)
      (rightAdm hw) hE.2
  have hgood : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 := by
    filter_upwards [hζ, hE.2.2.2.2.2] with ω h1 hp
    rw [h1] at hp
    exact ⟨h1, continuousOn_univ.1 (by simpa using hp.2.2.2.1), hp.1⟩
  have ha : -2 < w.cum .left 0 := hw.2 .left 0 le_rfl
  have hb : -2 < w.cum .right 0 := hw.2 .right 0 le_rfl
  obtain ⟨nL, nR, xL, xR, ρL, ρR, VL', VR', pL, pR, hord, hpL, hpR, hsL, hsR, hE'⟩ :=
    hseed e.law F _ _ _ B _ hE.2
  have hΦ : ∀ᵐ ω ∂e.law, ((fun t => (X ω).W t) ∈ germA T hT ↔
      adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1) := by
    refine InteractingSLE.CfNoReturn.Germ.ae_of_twoSeed hk.1 hord hpL hpR hE' hζ
      (Φ := fun x => (x ∈ germA T hT ↔ adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1)) ?_ ?_
    · intro x x' _ _ _ _ hxx' hx
      rwa [← germ_local (germA_past hT) hxx']
    · intro Q _ 𝓖 Gw Gl Gr Bh ζG hG
      rw [hsL, hsR] at hG
      exact twoSeed_ae hk.1 ha hb hG hT
  have hm : MeasurableSet {ω | (X ω).W ∈ germA T hT} :=
    (measurable_stageW.comp hXm) (measurableSet_germA hT)
  have hval : e.law {ω | (X ω).W ∈ germA T hT} = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
    rcases adj_germ_zeroOne k _ _ hk.1 ha hb T hT with h0 | h1
    · rw [h0, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      rw [h0] at h
      exact zero_ne_one (h.1 hmem)
    · rw [h1, ← prob_compl_eq_zero_iff hm, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      exact hmem (h.2 h1)
  calc chordal k w T = (e.law.map X).map Stage.path T := by
        unfold chordal
        rw [← hlaw.2]
    _ = e.law {ω | (X ω).W ∈ germA T hT} := stage_germ ⟨hXm, ⟨F, B, hE⟩, hae⟩ hgood hT
    _ = _ := hval

/-! ### Zero-weight seed marks do not change the chord -/

/-- The word with a zero-weight mark at `0` put first on each side. -/
def seeded (w : Word) : Word := ⟨(0, 0) :: w.left, (0, 0) :: w.right⟩

theorem cum_eq' (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun p => if |p.1| ≤ r then p.2 else 0)

theorem atSide_more (w : Word) (s : Side) : (seeded w).atSide s = (0, 0) :: w.atSide s := by
  cases s <;> simp [Word.atSide, Side.select, seeded]

theorem cum_more (w : Word) (s : Side) (r : ℝ) : (seeded w).cum s r = w.cum s r := by
  rw [cum_eq', cum_eq', atSide_more, List.map_cons, List.sum_cons]
  simp

theorem ordered_more {w : Word} (hw : w.ordered) : (seeded w).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a ≤ b := hab
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ b => exact h2 ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        exact h1 (show (⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin w.left.length) ≤
          ⟨b, Nat.lt_of_succ_lt_succ hb⟩ from Nat.le_of_succ_le_succ hab')
  · rintro ⟨a, ha⟩
    cases a with
    | zero => exact le_rfl
    | succ a => exact h2 ⟨a, Nat.lt_of_succ_lt_succ ha⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a ≤ b := hab
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ b => exact h4 ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        exact h3 (show (⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin w.right.length) ≤
          ⟨b, Nat.lt_of_succ_lt_succ hb⟩ from Nat.le_of_succ_le_succ hab')
  · rintro ⟨a, ha⟩
    cases a with
    | zero => exact le_rfl
    | succ a => exact h4 ⟨a, Nat.lt_of_succ_lt_succ ha⟩

theorem legal_more {w : Word} (hw : w.legal) : (seeded w).legal :=
  ⟨ordered_more hw.1, fun s r hr => by rw [cum_more]; exact hw.2 s r hr⟩

/-- The chordal law is the image of any running experiment. -/
theorem chordal_eq_raw {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {e : Experiment}
    {X : e.space → Stage} (hR : Runs q w e.law X) :
    chordal q w = e.law.map fun ω => Curve.ofRaw (raw (X ω)) := by
  have hIs : IsStageLaw q w (e.law.map X) := ⟨e, X, hR, hR.1.aemeasurable, rfl⟩
  rw [N3_2.chordal_eq hq hw hIs]
  have hgd : ∀ᵐ x ∂(e.law.map X), x ∈ good := by
    rw [ae_map_iff (p := fun x : Stage => x ∈ good) hR.1.aemeasurable measurableSet_good]
    filter_upwards [hR.2.2] with ω h
    exact good_of_generated h.2
  rw [Measure.map_congr (hgd.mono fun x hx => path_eq_raw hx), Measure.map_map measurable_path' hR.1]
  rfl

/-- **The chord of an evolution of `w` given by stages**: a measurable family of generated
stages whose drivers and lifetimes evolve under `w` (with arbitrary force coordinates) has the
chordal law of `w`. -/
theorem chordal_drop {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : Ω → Stage} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hE : InteractingSLE.IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕
      (fun t ω => (X ω).W t) VL VR B (fun ω => (X ω).life))
    (hXm : Measurable X) (hgen : ∀ᵐ ω ∂P, (X ω).generated) :
    chordal k w = P.map fun ω => Curve.ofRaw (raw (X ω)) := by
  let Y : Ω → Stage := fun ω =>
    { toDrive := StageLaw.driveOf w (fun t ω => (X ω).W t) VL VR (fun ω => (X ω).life) ω,
      η := (X ω).η }
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have mη : Measurable fun ω => (X ω).η := (measurable_fst.comp (measurable_snd.comp hS)).comp hXm
  have mdη : Measurable fun ω => decide (Continuous (X ω).η) :=
    (measurable_snd.comp (measurable_snd.comp hS)).comp hXm
  have hYm : Measurable Y := by
    refine StageLaw.measurable_of_comap ?_
    exact (StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1).prodMk (mη.prodMk mdη)
  obtain ⟨hEv, hfr⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t => B t ω) (X ω).life (fun t => (X ω).W t)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  have hR : Runs k w P Y := by
    refine ⟨hYm, ⟨_, B, hEv⟩, ?_⟩
    filter_upwards [hfr, hgen, hgood] with ω h1 h2 h3
    obtain ⟨g1, g2, g3, g4⟩ := h2
    exact ⟨h1, InteractingSLE.Sec7.IsGeneratingTrace.congr_lt g1 fun t ht => (h3.2.2 t ht).1,
      g2, g3, g4⟩
  rw [chordal_eq_raw (e := ⟨Ω, mΩ, P⟩) hk hw hR]
  show P.map (fun ω => Curve.ofRaw (raw (Y ω))) = _
  congr 1

/-- **Zero-weight seed marks do not change the chord.** -/
theorem chordal_more {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    chordal k (seeded w) = chordal k w := by
  have hw'' := ordered_more hw
  have hS : IsStageLaw k (seeded w) (stageLaw k (seeded w)) :=
    Classical.epsilon_spec (exists_isStageLaw hk hw'')
  obtain ⟨e, X, hR, -⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  haveI := hE.1
  have hL : ∀ i, i ∉ Set.range (Fin.succOrderEmb w.left.length) → (seeded w).ρL i = 0 := by
    rintro ⟨n, hn⟩ hi
    cases n with
    | zero => rfl
    | succ m => exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hn⟩, rfl⟩ hi
  have hR' : ∀ i, i ∉ Set.range (Fin.succOrderEmb w.right.length) → (seeded w).ρR i = 0 := by
    rintro ⟨n, hn⟩ hi
    cases n with
    | zero => rfl
    | succ m => exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hn⟩, rfl⟩ hi
  have hd := N1_1.evo_congr (xL' := w.xL) (xR' := w.xR) (ρL' := w.ρL) (ρR' := w.ρR) rfl rfl rfl rfl
    (hE.2.compEmb (Fin.succOrderEmb w.left.length) (Fin.succOrderEmb w.right.length) hL hR')
  rw [chordal_eq_raw hk hw'' ⟨hXm, ⟨F, B, hE⟩, hae⟩,
    chordal_drop hk hw hd hXm (hae.mono fun ω h => h.2)]

/-- **G2: the initial germ of a legal word is the adjacent germ.** -/
theorem init_germ (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hpL : (seeded w).xL ⟨0, by simp [seeded]⟩ = 0 := rfl
  have hpR : (seeded w).xR ⟨0, by simp [seeded]⟩ = 0 := rfl
  rw [← chordal_more hk.1 hw.1, init_germ_of k (seeded w) hk (legal_more hw)
    (seedExt_of_marks (ordered_more hw.1) hpL hpR) T hT, cum_more, cum_more]

/-- **Node 6.3 from the terminal bridge.** -/
theorem n6_3_of_term (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hterm : ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_init_term k w hk hw (fun T hT => init_germ k w hk hw T hT) hterm

/-- **Node 6.3 from the seed extension and the terminal bridge.** -/
theorem n6_3_of_seed_term (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hseed : SeedExt k w)
    (hterm : ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_init_term k w hk hw (fun T hT => init_germ_of k w hk hw hseed T hT) hterm

end IGBlueprint.Lib.N6_3
