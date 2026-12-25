import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5B7Line
import IGBlueprint.Lib.PrintedP5StopsLib
import IGBlueprint.Lib.PrintedP5Stops
import IGBlueprint.Lib.PrintedP5SizeCut
import IGBlueprint.Lib.PrintedP5Record
import IGBlueprint.Lib.PrintedP5HeightRead
import IGBlueprint.Lib.PrintedP5Means
import IGBlueprint.Lib.PrintedP5A3Closed
import IGBlueprint.Lib.PrintedP5P8dCommon
import IGBlueprint.Lib.N37_4FinTipStp
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N34_4JointMeas
import IGBlueprint.Lib.N25_2FieldMeas
import IGBlueprint.Lib.N25_1FinSrv
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.PrintedP5HeightLine
import IGBlueprint.Lib.PrintedP5B9bCond
import IGBlueprint.Lib.N79_1FspShf
import IGBlueprint.Lib.PrintedP5WholeSeen

/-!
# IG IV, Theorem 1.7, part B: the event on which line 1 has not moved

On the event `T = 0` the stopped line 1 is a single point, so it adds nothing to the set and its values hold trivially.
There the record of the two lines is a function of the record of line 2 alone, and the event is known from that
record. So the law of every test given the record is the law given line 2 and its height, which comes from the mean
of the field off the whole line 2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-! ### A line which has not moved -/

/-- The curve which stays at the point `u` in logarithmic coordinates. -/
private def stillCurve (u : ℂ) : Curve := Curve.const (pt u)

private theorem offHit_still (u : ℂ) : offHit (stillCurve u) = ∅ :=
  ite_eq_right (N37_4Fin.const_not_nontrivial _)

private theorem offTime_zero {a : OffRay} (ha : Continuous a.u) : offTime a 0 = 0 := by
  have h := offTime_least ha ⟨0, le_rfl, size_start ha⟩
  exact le_antisymm (h.2 ⟨le_rfl, size_start ha⟩) h.1.1

private theorem offStopped_zero {a : OffRay} {U : Window} {u : ℂ} (ha : a.maximal U u) :
    offStopped a 0 = stillCurve u := by
  unfold offStopped stillCurve Curve.const
  rw [offTime_zero ha.1]
  unfold OffRay.liftedPart
  simp only [zero_mul, ha.2.1 0 le_rfl]

private theorem offPast_zero {a : OffRay} {U : Window} {u : ℂ} (ha : a.maximal U u) :
    offPast a 0 = fun q : ℚ => if q = 0 then some (stillCurve u) else none := by
  funext q
  unfold offPast
  by_cases hq : q = 0
  · subst hq
    have h0 : Stops.Hit a ((0 : ℚ) : ℝ) := ⟨0, le_rfl, by rw [Rat.cast_zero]; exact size_start ha.1⟩
    rw [ite_eq_left (show ((0 : ℚ) : ℝ) ≤ 0 by norm_num), ite_eq_left rfl, Stops.sample_some h0, Rat.cast_zero,
      offStopped_zero ha]
  · rw [ite_eq_right hq]
    by_cases h : (q : ℝ) ≤ 0
    · rw [ite_eq_left h]
      exact Stops.sample_none fun hh => hq (by exact_mod_cast le_antisymm h (Stops.hit_nonneg hh))
    · rw [ite_eq_right h]

/-- The values on a line over a single time hold trivially, since there is no arc. -/
private theorem offLine_point {U : Window} (p : Seed) (a : OffRay) (v c : ℝ) (K : Set ℂ) (M : Fld U) :
    offLine p a (Icc 0 0) v c K M := by
  intro s r hs hJ _
  have h1 := hJ ⟨le_rfl, hs.le⟩
  have h2 := hJ ⟨hs.le, le_rfl⟩
  exact (lt_irrefl s (hs.trans_le (h2.2.trans h1.1))).elim

/-! ### The record on the event -/

private theorem zeroLine_record (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ)
    (N₁ N₂ : ℝ → Fld b.U → ℤ) (f : Fld b.U) :
    (((stoppedRecord b F₁ F₂ T (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2)) f).1.1,
      (stoppedRecord b F₁ F₂ T (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2)) f).2.2) :
        (ℚ → Option Curve) × ℤ) = lineRecord b F₂ N₂ f := by
  unfold stoppedRecord stoppedLines stoppedHeights seenHeights lineRecord
  split_ifs <;> rfl

private theorem zeroLine_offBoth {b : Background} {F₁ F₂ : Fld b.U → OffRay} {T : Fld b.U → ℝ} {u : ℂ}
    {f : Fld b.U} (hf : (F₁ f).maximal b.U u) (hT : T f = 0) :
    offBoth (stoppedLines b F₁ F₂ T f) = offWhole (F₂ f).sample := by
  rw [offBoth, stoppedLines, hT, offStopped_zero hf, offHit_still, union_empty]

/-- **The event is known from line 2.** Line 1 up to size `0` is almost surely one fixed record, so the event
`T ≤ 0` given by the stopping time is known from line 2 alone. -/
private theorem zeroLine_known {b : Background} {F₁ F₂ : Fld b.U → OffRay} {u₁ : ℂ}
    (hmax : ∀ᵐ f ∂b.law, (F₁ f).maximal b.U u₁) (N₂ : ℝ → Fld b.U → ℤ) {T : Fld b.U → ℝ}
    (hTm : Measurable T) (hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hT0 : ∀ᵐ f ∂b.law, 0 ≤ T f) :
    MeasurableSet[readSigma b.law (lineRecord b F₂ N₂)] {f | T f = 0} := by
  obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hT.2 0
  refine N22_1Fin.mem_readSigma.2 ⟨hTm (measurableSet_singleton 0),
    (fun x : (ℚ → Option Curve) × ℤ => (x.1, fun q : ℚ => if q = 0 then some (stillCurve u₁) else none)) ⁻¹' C,
    (measurable_fst.prodMk measurable_const) hC, ?_⟩
  filter_upwards [hB, hmax, hT0] with f hf hfm hf0
  simp only [mem_preimage] at hf ⊢
  rw [offPast_zero hfm] at hf
  exact (⟨le_of_eq, fun h => le_antisymm h hf0⟩ : T f = 0 ↔ T f ≤ 0).trans hf

/-- **Conditional expectations are local.** On an event known from `X`, on which `Y` is a function of `X` and `X`
is everywhere a function of `Y`, the conditional expectations given `X` and given `Y` agree. -/
private theorem condExp_eq_on {Ω α β : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {ψ : α → β} {χ : β → α}
    (hψ : Measurable ψ) (hχ : Measurable χ) (hXY : ∀ ω, X ω = χ (Y ω)) {E : Set Ω}
    (hE : MeasurableSet[readSigma P X] E) (hYX : ∀ᵐ ω ∂P, ω ∈ E → Y ω = ψ (X ω)) (g : Ω → ℂ) :
    ∀ᵐ ω ∂P, ω ∈ E → condExp (readSigma P Y) P g ω = condExp (readSigma P X) P g ω := by
  have hXm : readSigma P X ≤ mΩ := N42_1Fin.readSigma_le X
  have hYm : readSigma P Y ≤ mΩ := N42_1Fin.readSigma_le Y
  have hle : readSigma P X ≤ readSigma P Y :=
    N42_1Fin.readSigma_mono_of hχ (Eventually.of_forall hXY)
  obtain ⟨hEm, CE, hCE, hEC⟩ := N22_1Fin.mem_readSigma.1 hE
  have hs : ∀ t, MeasurableSet[readSigma P Y] (E ∩ t) ↔ MeasurableSet[readSigma P X] (E ∩ t) := by
    intro t
    refine ⟨fun h => ?_, fun h => hle _ h⟩
    obtain ⟨htm, C, hC, htC⟩ := N22_1Fin.mem_readSigma.1 h
    refine N22_1Fin.mem_readSigma.2 ⟨htm, CE ∩ ψ ⁻¹' C, hCE.inter (hψ hC), ?_⟩
    filter_upwards [hEC, htC, hYX] with ω h1 h2 h3
    constructor
    · intro hω
      have hY := h3 hω.1
      exact ⟨h1.1 hω.1, (by rw [← hY]; exact h2.1 hω : ψ (X ω) ∈ C)⟩
    · rintro ⟨hω1, hω2⟩
      have hωE := h1.2 hω1
      exact h2.2 (by rw [h3 hωE]; exact hω2)
  have key := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := g) hYm hXm (hle _ hE) hs
  exact (ae_restrict_iff' hEm).1 key

/-! ### The whole line 2 -/

/-- The part of the closure of the whole line which lies in the domain. -/
private def wholeSet (U : Window) (R : ℚ → Option Curve) : Set ℂ := points U ∩ offWhole R

private theorem sdiff_wholeSet (U : Window) (R : ℚ → Option Curve) :
    points U \ wholeSet U R = points U \ offWhole R := by
  ext z
  exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩

private theorem points_wholeWin (U : Window) (R : ℚ → Option Curve) :
    points (win (points U \ wholeSet U R)) = points U \ offWhole R := by
  rw [sdiff_wholeSet]
  exact (U.isOpen.sdiff isClosed_closure).interior_eq

/-- The record together with the germ of the field at the set, as in the field `germ` of a local record. -/
private abbrev germSig (b : Background) {X : Type} [MeasurableSpace X] (R : Fld b.U → X) (A : Fld b.U → Window) :
    MeasurableSpace (Fld b.U) :=
  ⨅ m : ℕ, readSigma b.law fun h => (R h, (⟨N25_1.gridWin b.U (b.wall (A h)) m,
    b.gauge.localize (N25_1.gridWin b.U (b.wall (A h)) m) h⟩ : Patch))

/-- The whole line 2 is a record which is seen in a window, with the part of its closure in the domain. -/
private theorem zeroLine_seen {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {T : ℕ → Fld b.U → ℝ} (hT : ∀ n, LineStop b F (T n))
    (he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f) :
    ∃ G : Set (Fld b.U), SeenRecord b (fun f => (F f).sample) (wholeSet b.U) G :=
  seenRecord_whole hb hp hk hu hF hT he

/-- The germ of the field at the whole line, with the record of the line. -/
private abbrev zeroLine_germ (b : Background) (F : Fld b.U → OffRay) : MeasurableSpace (Fld b.U) :=
  germSig b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample))

/-- A line stopped at a size which it reaches lies in the closure of its whole record. -/
private theorem zeroLine_offSet_whole {a : OffRay} (ha : Continuous a.u) {S : ℝ} (hS : Stops.Hit a S)
    (h0 : 0 < S) : offSet (offStopped a S) ⊆ offWhole a.sample := by
  have hc : Continuous fun s => Complex.exp (a.u s) := Complex.continuous_exp.comp ha
  have hτ : 0 < offTime a S := by
    have hl := offTime_least ha hS
    refine lt_of_le_of_ne hl.1.1 fun h => ?_
    have h1 := hl.1.2
    rw [← h, size_start ha] at h1
    exact h0.ne h1
  rw [offSet_stopped ha]
  change (fun s => Complex.exp (a.u s)) '' Icc 0 (offTime a S) ⊆ offWhole a.sample
  rw [← closure_Ico hτ.ne]
  refine (image_closure_subset_closure_image hc).trans (closure_mono ?_)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hs.1) (size_cont ha s)
  have hM : a.size x < S := by
    by_contra hcon
    obtain ⟨y, hy, hyS⟩ := intermediate_value_Icc hx.1 (size_cont ha x)
      (show S ∈ Icc (a.size 0) (a.size x) from ⟨(size_start ha).trans_le h0.le, le_of_not_gt hcon⟩)
    have := (offTime_least ha hS).2 ⟨hy.1, hyS⟩
    linarith [hy.2, hx.2, hs.2]
  have hx0 : 0 ≤ a.size x := by
    have := hmax (left_mem_Icc.2 hs.1)
    simpa [size_start ha] using this
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hM
  have hq : Stops.Hit a q := Stops.hit_below ha hS ⟨hx0.trans hq1.le, hq2.le⟩
  have hsq : s ≤ offTime a q := by
    by_contra hcon
    have hl := offTime_least ha hq
    have := hmax (show offTime a q ∈ Icc 0 s from ⟨hl.1.1, (lt_of_not_ge hcon).le⟩)
    simp only [mem_ofPred_eq, hl.1.2] at this
    linarith
  have hsample : a.sample q = some (offStopped a q) := by
    unfold OffRay.sample offStopped offTime
    exact ite_eq_left hq
  refine mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨offStopped a q, hsample, ?_⟩⟩
  rw [offSet_stopped ha]
  exact ⟨s, ⟨hs.1, hsq⟩, rfl⟩

/-- If a variable is known up to null sets from the germ, then what is read from it lies in the germ. -/
private theorem zeroLine_sigma_le {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {Z : Ω → X} {W : ℕ → Ω → Y}
    (hZ : Measurable[Lib.N25_1Fin.Com (⨅ n, readSigma P (W n)) P] Z) :
    readSigma P Z ≤ ⨅ n, readSigma P (W n) := by
  intro S hS
  obtain ⟨hSm, D, hD, hSD⟩ := N22_1Fin.mem_readSigma.1 hS
  obtain ⟨B, hB, hZB⟩ := hZ hD
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  have hBn : MeasurableSet[readSigma P (W n)] B := iInf_le (fun n => readSigma P (W n)) n _ hB
  obtain ⟨-, E, hE, hBE⟩ := N22_1Fin.mem_readSigma.1 hBn
  refine N22_1Fin.mem_readSigma.2 ⟨hSm, E, hE, ?_⟩
  filter_upwards [hSD, hZB, hBE] with x h1 h2 h3
  exact h1.trans (h2.trans h3)

/-- The stopped line is a measurable function of the record of the whole line. -/
private theorem zeroLine_read {b : Background} [IsProbabilityMeasure b.law] {F : Fld b.U → OffRay}
    {T : Fld b.U → ℝ} {u : ℂ} (hmax : ∀ᵐ f ∂b.law, (F f).maximal b.U u) (hT : LineStop b F T) :
    ∃ ψ : (ℚ → Option Curve) → Curve, Measurable ψ ∧
      ∀ᵐ f ∂b.law, offStopped (F f) (T f) = ψ (F f).sample := by
  obtain ⟨C, hCm, hC⟩ := exists_tells hT
  refine ⟨fun R => Stops.lineOf C 1 (Stops.keep 1 R),
    (Stops.measurable_lineOf hCm 1).comp (Stops.measurable_keep 1), ?_⟩
  have hpos : ∀ᵐ f ∂b.law, 0 < T f ∧ Stops.Hit (F f) (T f) := hT.2
  filter_upwards [hC, hpos, hmax] with f h1 h2 h3
  have e : offPast (F f) 1 = Stops.keep 1 (F f).sample := by
    funext r
    unfold offPast Stops.keep
    split_ifs <;> rfl
  rw [← e]
  exact (Stops.lineOf_past h3.1 h2.2 h2.1 h1 (Stops.hit_le_one h2.2)).symm

/-- The window off a stopped line contains the window off the whole line. -/
private theorem zeroLine_win_le {U : Window} {a : OffRay} (ha : Continuous a.u) {S : ℝ} (hS : Stops.Hit a S)
    (h0 : 0 < S) : win (points U \ wholeSet U a.sample) ≤ win (points U \ offSet (offStopped a S)) := by
  change interior _ ⊆ interior _
  exact interior_mono fun z hz => ⟨hz.1, fun h => hz.2 ⟨hz.1, zeroLine_offSet_whole ha hS h0 h⟩⟩

/-- **The germ at a stopped line lies in the germ at the whole line.** -/
private theorem zeroLine_germ_mono {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : flowing p.q)
    {F : Fld b.U → OffRay} {R : Fld b.U → Curve} {A : Fld b.U → Window} (hR : Recovers b.law R A)
    {ψ : (ℚ → Option Curve) → Curve} (hψ : Measurable ψ) (hRZ : ∀ᵐ f ∂b.law, R f = ψ (F f).sample)
    (hle : ∀ᵐ f ∂b.law, win (points b.U \ wholeSet b.U (F f).sample) ≤ A f) :
    germSigma b R A ≤ zeroLine_germ b F := by
  obtain ⟨-, g, hg, hgA⟩ := hR
  refine le_iInf fun n => ?_
  refine (iInf_le _ n).trans ?_
  have h1 : readSigma b.law (fun f => (R f, germPatch b (A f) n f)) =
      readSigma b.law (fun f => (ψ (F f).sample, germPatch b (g (ψ (F f).sample)) n f)) := by
    refine Lib.N25_1Fin.readSigma_congr ?_
    filter_upwards [hRZ, hgA] with f h1 h2
    show (R f, germPatch b (A f) n f) = (ψ (F f).sample, germPatch b (g (ψ (F f).sample)) n f)
    rw [← h2, h1]
  have h2 := germ_le (b := b) (valid_of_core hb hk) (plane_of_core hb hk) (Z := fun f => (F f).sample)
    (prj := ψ) hψ (A := fun f => win (points b.U \ wholeSet b.U (F f).sample) ⊓ g (ψ (F f).sample))
    (A' := fun f => g (ψ (F f).sample)) (f := g) hg (ae_of_all _ fun _ => rfl)
    (fun f => subset_union_right.trans_eq (wall_inf b _ _).symm) n
  have h3 : readSigma b.law (fun f => ((F f).sample,
        germPatch b (win (points b.U \ wholeSet b.U (F f).sample) ⊓ g (ψ (F f).sample)) n f)) =
      readSigma b.law (fun f => ((F f).sample,
        germPatch b (win (points b.U \ wholeSet b.U (F f).sample)) n f)) := by
    refine Lib.N25_1Fin.readSigma_congr ?_
    filter_upwards [hle, hgA, hRZ] with f h1 h2 h3
    show ((F f).sample, germPatch b (win (points b.U \ wholeSet b.U (F f).sample) ⊓ g (ψ (F f).sample)) n f) =
      ((F f).sample, germPatch b (win (points b.U \ wholeSet b.U (F f).sample)) n f)
    rw [← h3, h2, inf_eq_left.2 h1]
  exact h1.le.trans (h2.trans h3.le)

/-- A line has recorded a size of the form `1/(j+1)` exactly if it reaches it. -/
private theorem zeroLine_sample_ne (a : OffRay) (j : ℕ) :
    a.sample (1 / ((j : ℚ) + 1)) ≠ none ↔ Stops.Hit a (1 / ((j : ℝ) + 1)) := by
  have c : (((1 / ((j : ℚ) + 1) : ℚ)) : ℝ) = 1 / ((j : ℝ) + 1) := by push_cast; ring
  rw [← c]
  constructor
  · intro h
    by_contra hh
    exact h (Stops.sample_none hh)
  · intro h
    rw [Stops.sample_some h]
    exact Option.some_ne_none _

/-- The first `j` with a recorded size `1/(j+1)`, read from the record, and `0` if there is none. -/
private theorem zeroLine_find (R : ℚ → Option Curve) :
    ∃ j : ℕ, R (1 / ((j : ℚ) + 1)) ≠ none ∨ ∀ i : ℕ, R (1 / ((i : ℚ) + 1)) = none := by
  by_cases h : ∀ i : ℕ, R (1 / ((i : ℚ) + 1)) = none
  · exact ⟨0, Or.inr h⟩
  · obtain ⟨j, hj⟩ := not_forall.1 h
    exact ⟨j, Or.inl hj⟩

private theorem zeroLine_find_meas : Measurable fun R : ℚ → Option Curve => Nat.find (zeroLine_find R) := by
  have hn : ∀ q : ℚ, MeasurableSet {R : ℚ → Option Curve | R q = none} := fun q =>
    measurable_pi_apply (X := fun _ : ℚ => Option Curve) q Lib.N2_3.measurableSet_none_opt
  refine measurable_find zeroLine_find fun k => ?_
  refine MeasurableSet.union (hn _).compl ?_
  have e : {R : ℚ → Option Curve | ∀ i : ℕ, R (1 / ((i : ℚ) + 1)) = none} =
      ⋂ i : ℕ, {R : ℚ → Option Curve | R (1 / ((i : ℚ) + 1)) = none} := by
    ext R
    simp only [mem_ofPred_eq, mem_iInter]
  show MeasurableSet {R : ℚ → Option Curve | ∀ i : ℕ, R (1 / ((i : ℚ) + 1)) = none}
  rw [e]
  exact MeasurableSet.iInter fun i => hn _

/-- The reference size of a line which reaches a positive size is read from its record. -/
private theorem zeroLine_refSize {a : OffRay} (ha : Continuous a.u) {S : ℝ} (hS : Stops.Hit a S) (h0 : 0 < S) :
    Stops.Hit a (1 / ((Nat.find (zeroLine_find a.sample) : ℝ) + 1)) ∧
      refSize a 1 = 1 / ((Nat.find (zeroLine_find a.sample) : ℝ) + 1) := by
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt h0
  have hi' : Stops.Hit a (1 / ((i : ℝ) + 1)) := Stops.hit_below ha hS ⟨by positivity, hi.le⟩
  have hJ : Stops.Hit a (1 / ((Nat.find (zeroLine_find a.sample) : ℝ) + 1)) := by
    refine (zeroLine_sample_ne a _).1 ?_
    rcases Nat.find_spec (zeroLine_find a.sample) with h | h
    · exact h
    · exact absurd (h i) ((zeroLine_sample_ne a i).2 hi')
  have hle : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  refine ⟨hJ, ?_⟩
  have e : sInf {j : ℕ | 1 / ((j : ℝ) + 1) ≤ 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((j : ℝ) + 1)} =
      Nat.find (zeroLine_find a.sample) := by
    refine le_antisymm (Nat.sInf_le ⟨hle _, hJ⟩) (Nat.find_le (Or.inl ((zeroLine_sample_ne a _).2 ?_)))
    exact (Nat.sInf_mem (s := {j : ℕ | 1 / ((j : ℝ) + 1) ≤ 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((j : ℝ) + 1)})
      ⟨_, hle _, hJ⟩).2
  unfold refSize
  rw [e]

/-- **The record of line 2 is known from the germ at the whole line.** -/
private theorem zeroLine_le_germ {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U)
    {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {W : ArcRule} {N : ℝ → Fld b.U → ℤ} (hN : IsHeight b p v F W N)
    {T : ℕ → Fld b.U → ℝ} (hT : ∀ n, LineStop b F (T n))
    (he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f) :
    readSigma b.law (lineRecord b F N) ≤
      germSig b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)) := by
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  have hmax : ∀ᵐ f ∂b.law, (F f).maximal b.U u := hF.2.mono fun f hf => hf.1.1
  obtain ⟨Gs, hGs⟩ := zeroLine_seen hb hp hk hu hF hT he
  have hR : Recovers b.law (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)) :=
    ⟨hGs.meas, _, hGs.window, ae_of_all _ fun _ => rfl⟩
  have hZ : Measurable[Lib.N25_1Fin.Com (zeroLine_germ b F) b.law] fun f => (F f).sample :=
    Lib.N25_1Fin.measurable_com_record (h := id) hR
  refine zeroLine_sigma_le ?_
  show Measurable[Lib.N25_1Fin.Com (zeroLine_germ b F) b.law] (lineRecord b F N)
  by_cases hU : b.U = ⊤
  · have e : lineRecord b F N = fun f => ((F f).sample, (0 : ℤ)) := by
      funext f
      unfold lineRecord
      rw [ite_eq_left hU]
    rw [e]
    exact hZ.prodMk measurable_const
  have hM : ∀ n, ∃ M : Fld b.U → Fld b.U, LineMean b F (T n) M := fun n =>
    exists_lineMean hb hp hk h0 hu hF (hT n)
  choose M hM using hM
  have hpos : ∀ n, ∀ᵐ f ∂b.law, 0 < T n f ∧ Stops.Hit (F f) (T n f) := fun n => (hT n).2
  have hrd : ∀ n, ∃ ψ : (ℚ → Option Curve) → Curve, Measurable ψ ∧
      ∀ᵐ f ∂b.law, offStopped (F f) (T n f) = ψ (F f).sample := fun n => zeroLine_read hmax (hT n)
  choose ψ hψ hrz using hrd
  have hRcom : ∀ n, Measurable[Lib.N25_1Fin.Com (zeroLine_germ b F) b.law] fun f => offStopped (F f) (T n f) :=
    fun n => Lib.N25_1Fin.measurable_com_congr (hrz n) ((hψ n).comp hZ)
  have hgn : ∀ n, germSigma b (fun f => offStopped (F f) (T n f))
      (fun f => win (points b.U \ offSet (offStopped (F f) (T n f)))) ≤ zeroLine_germ b F := fun n => by
    refine zeroLine_germ_mono hb hq (hM n).reads (hψ n) (hrz n) ?_
    filter_upwards [hpos n, hmax] with f h1 h2
    exact zeroLine_win_le h2.1 h1.2 h1.1
  have hpin : ∀ n, Measurable[Lib.N25_1Fin.Com (zeroLine_germ b F) b.law] fun f => b.gauge.pin (M n f) :=
    fun n B hB => Lib.N25_1Fin.com_le_com ((hgn n).trans Lib.N25_1Fin.le_com) _ ((hM n).germ.2.2.1.2 B hB)
  have hg : ∀ n j : ℕ, ∃ g : Curve × Fld b.U → ℤ, Measurable g ∧ ∀ᵐ f ∂b.law, 1 / ((j : ℝ) + 1) ≤ T n f →
      N (1 / ((j : ℝ) + 1)) f = g (offStopped (F f) (T n f), b.gauge.pin (M n f)) := fun n j =>
    read_height_of_mean hb hp hk hF hN (hT n) (hM n) (by positivity) hU
  choose g hgm hg using hg
  have hH : ∀ j : ℕ, Measurable[Lib.N25_1Fin.Com (zeroLine_germ b F) b.law] fun f =>
      liminf (fun n => g n j (offStopped (F f) (T n f), b.gauge.pin (M n f))) atTop := fun j =>
    Measurable.liminf fun n => (hgm n j).comp ((hRcom n).prodMk (hpin n))
  have hHN : ∀ᵐ f ∂b.law, ∀ j : ℕ, Stops.Hit (F f) (1 / ((j : ℝ) + 1)) →
      liminf (fun n => g n j (offStopped (F f) (T n f), b.gauge.pin (M n f))) atTop = N (1 / ((j : ℝ) + 1)) f := by
    filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun j => hg n j, he] with f h1 h2 j hj
    obtain ⟨t, ht, hts⟩ := hj
    have hev : ∀ᶠ n in atTop,
        g n j (offStopped (F f) (T n f), b.gauge.pin (M n f)) = N (1 / ((j : ℝ) + 1)) f :=
      (h2 t ht).mono fun n hn => (h1 n j (hts ▸ hn)).symm
    rw [liminf_congr hev, liminf_const]
  have hHJ := (measurable_from_prod_countable_left
    (f := fun z : Fld b.U × ℕ => liminf (fun n => g n z.2 (offStopped (F z.1) (T n z.1),
      b.gauge.pin (M n z.1))) atTop) hH).comp (measurable_id.prodMk (zeroLine_find_meas.comp hZ))
  refine Lib.N25_1Fin.measurable_com_congr ?_ (hZ.prodMk hHJ)
  filter_upwards [hHN, hpos 0, hmax] with f h1 h2 h3
  have hr := zeroLine_refSize h3.1 h2.2 h2.1
  unfold lineRecord
  rw [ite_eq_right hU, hr.2]
  exact Prod.ext rfl (h1 _ hr.1).symm

/-! ### Phases -/

private theorem zeroLine_cis_cont : Continuous cis := by
  unfold cis
  fun_prop

private theorem zeroLine_cis_le (x : ℝ) : ‖cis x‖ ≤ 1 :=
  (Complex.norm_exp_ofReal_mul_I x).le

private theorem zeroLine_cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem zeroLine_cis_zero : cis 0 = 1 := by
  unfold cis
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]

private theorem zeroLine_cis_period (x : ℝ) (n : ℤ) : cis (x + n * (2 * π)) = cis x := by
  unfold cis
  have e : ((x + n * (2 * π) : ℝ) : ℂ) * Complex.I =
      (x : ℂ) * Complex.I + (n : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem zeroLine_cis_turns (x : ℝ) (j n : ℤ) {r m : ℝ} (h : r * m = 2 * π * n) :
    cis (x + j * r * m) = cis x := by
  have e : x + j * r * m = x + ((j * n : ℤ) : ℝ) * (2 * π) := by
    rw [mul_assoc (j : ℝ) r m, h]
    push_cast
    ring
  rw [e, zeroLine_cis_period]

private theorem zeroLine_cg_eq (m v : ℝ) : charGaussian m v = cis m * charGaussian 0 v := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem zeroLine_cg_zero (v : ℝ) : charGaussian 0 v = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The real part of the difference of the two phases, turned back by the mean `c`. -/
private theorem zeroLine_re_key (c m v : ℝ) :
    RCLike.re (cis (-c) * charGaussian c v - cis (-c) * charGaussian m v) =
      Real.exp (-v / 2) * (1 - Real.cos (m - c)) := by
  have e : cis (-c) * charGaussian c v - cis (-c) * charGaussian m v = (1 - cis (m - c)) * charGaussian 0 v := by
    calc cis (-c) * charGaussian c v - cis (-c) * charGaussian m v
        = (cis (-c) * cis c) * charGaussian 0 v - (cis m * cis (-c)) * charGaussian 0 v := by
          rw [zeroLine_cg_eq c v, zeroLine_cg_eq m v]
          ring
      _ = (1 - cis (m - c)) * charGaussian 0 v := by
          rw [← zeroLine_cis_add, ← zeroLine_cis_add, neg_add_cancel, ← sub_eq_add_neg, zeroLine_cis_zero]
          ring
  rw [e]
  show ((1 - cis (m - c)) * charGaussian 0 v).re = _
  rw [zeroLine_cg_zero, mul_comm (1 - cis (m - c)), Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
  unfold cis
  rw [Complex.exp_ofReal_mul_I_re]

/-- A product with a factor of modulus at most one is integrable. -/
private theorem zeroLine_mul_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ}
    (hf : AEStronglyMeasurable f P) (hfb : ∀ ω, ‖f ω‖ ≤ 1) (hg : Integrable g P) :
    Integrable (fun ω => f ω * g ω) P :=
  hg.norm.mono' (hf.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun ω => (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (hfb ω)))

/-- A complex factor which is known can be taken out of a conditional expectation. -/
private theorem zeroLine_condExp_mul {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℂ} (hf : AEStronglyMeasurable[m] f P) (hfg : Integrable (fun ω => f ω * g ω) P)
    (hg : Integrable g P) :
    condExp m P (fun ω => f ω * g ω) =ᵐ[P] fun ω => f ω * condExp m P g ω := by
  have h := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (f := f) (g := g) hf
    (by simpa only [ContinuousLinearMap.mul_apply'] using hfg) hg
  simpa only [ContinuousLinearMap.mul_apply'] using h

/-- **The law given the germ.** If the mean up to the gauge has the same phase on the test as the mean itself, the
test given the germ is normal with the mean. -/
private theorem zeroLine_germCond {b : Background} {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {h : Ω → Fld b.U} (hh : AEMeasurable h P)
    {A : Ω → Window} {M : Ω → Fld b.U} (hM : SplitMean b P G h A M) (φ : Test b.U)
    (hφ : ∀ g : Fld b.U, cis (b.gauge.pin g φ) = cis (g φ)) :
    condExp G P (fun ω => cis (h ω φ)) =ᵐ[P] fun ω => charGaussian (M ω φ) (greenCov (points (A ω)) φ φ) := by
  obtain ⟨-, hMm, hRM, -, -, -, hGG⟩ := hM
  have hcom : Measurable[N25_1Fin.Com G P] (b.gauge.pin ∘ M) := fun B hB => hRM.2 B hB
  have hpm : AEStronglyMeasurable[G] (fun ω => b.gauge.pin (M ω) φ) P :=
    N25_1Fin.aesm_of_com hG ((N25_2.measurable_eval φ).comp hcom)
  have hcm : AEStronglyMeasurable[G] (fun ω => cis (M ω φ)) P :=
    (zeroLine_cis_cont.comp_aestronglyMeasurable hpm).congr (ae_of_all _ fun ω => hφ (M ω))
  have hsplit : ∀ ω, cis (h ω φ) = cis (M ω φ) * cis ((h ω - M ω) φ) := fun ω => by
    have e : h ω φ = M ω φ + (h ω - M ω) φ := by
      show h ω φ = M ω φ + (h ω φ - M ω φ)
      ring
    rw [← zeroLine_cis_add, ← e]
  have hrm : AEMeasurable (fun ω => (h ω - M ω) φ) P :=
    ((N25_2.measurable_eval φ).comp_aemeasurable hh).sub ((N25_2.measurable_eval φ).comp_aemeasurable hMm)
  have hri : Integrable (fun ω => cis ((h ω - M ω) φ)) P :=
    Integrable.of_bound (zeroLine_cis_cont.measurable.comp_aemeasurable hrm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => zeroLine_cis_le _)
  have hprod : Integrable (fun ω => cis (M ω φ) * cis ((h ω - M ω) φ)) P :=
    zeroLine_mul_int (AEStronglyMeasurable.mono hG hcm) (fun ω => zeroLine_cis_le _) hri
  have e1 : condExp G P (fun ω => cis (h ω φ)) =ᵐ[P]
      fun ω => cis (M ω φ) * condExp G P (fun ω => cis ((h ω - M ω) φ)) ω := by
    have e0 : (fun ω => cis (h ω φ)) = fun ω => cis (M ω φ) * cis ((h ω - M ω) φ) := funext hsplit
    rw [e0]
    exact zeroLine_condExp_mul hcm hprod hri
  have e2 : condExp G P (fun ω => cis ((h ω - M ω) φ)) =ᵐ[P]
      fun ω => charGaussian 0 (greenCov (points (A ω)) φ φ) := hGG φ
  filter_upwards [e1, e2] with ω h1 h2
  rw [h1, h2, zeroLine_cg_eq (M ω φ)]

/-- **Normal given the smaller record.** If a variable is normal given `G` with mean `m`, and normal given a smaller
`L` with the same variance, then the mean given `L` has the phase of `m`. -/
private theorem zeroLine_cis {Ω : Type} {L G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hLG : L ≤ G) (hG : G ≤ mΩ) {Y m V : Ω → ℝ} (hY : AEMeasurable Y P)
    (hcond : condExp G P (fun ω => cis (Y ω)) =ᵐ[P] fun ω => charGaussian (m ω) (V ω))
    (hN : NorZ P L univ Y V) :
    ∃ c : Ω → ℝ, Measurable[L] c ∧ (∀ᵐ ω ∂P, cis (m ω) = cis (c ω)) ∧
      condExp L P (fun ω => cis (Y ω)) =ᵐ[P] fun ω => charGaussian (c ω) (V ω) := by
  obtain ⟨c, hcm, hc⟩ := hN
  have hcL : condExp L P (fun ω => cis (Y ω)) =ᵐ[P] fun ω => charGaussian (c ω) (V ω) := by
    filter_upwards [hc 1] with ω h
    simp only [Int.cast_one, one_mul, one_pow] at h
    exact h (mem_univ ω)
  refine ⟨c, hcm, ?_, hcL⟩
  have hL : L ≤ mΩ := hLG.trans hG
  -- Turning back by the mean given `L` and comparing the two conditional expectations in mean.
  have hwL : AEStronglyMeasurable[L] (fun ω => cis (-c ω)) P :=
    ((zeroLine_cis_cont.comp continuous_neg).comp_stronglyMeasurable hcm.stronglyMeasurable).aestronglyMeasurable
  have hX : Integrable (fun ω => cis (Y ω)) P :=
    Integrable.of_bound (zeroLine_cis_cont.measurable.comp_aemeasurable hY).aestronglyMeasurable 1
      (ae_of_all _ fun ω => zeroLine_cis_le _)
  have hwX : Integrable (fun ω => cis (-c ω) * cis (Y ω)) P :=
    zeroLine_mul_int (AEStronglyMeasurable.mono hL hwL) (fun ω => zeroLine_cis_le _) hX
  have iG : ∫ ω, cis (-c ω) * condExp G P (fun ω => cis (Y ω)) ω ∂P = ∫ ω, cis (-c ω) * cis (Y ω) ∂P :=
    (integral_congr_ae (zeroLine_condExp_mul (AEStronglyMeasurable.mono hLG hwL) hwX hX)).symm.trans
      (integral_condExp hG)
  have iL : ∫ ω, cis (-c ω) * condExp L P (fun ω => cis (Y ω)) ω ∂P = ∫ ω, cis (-c ω) * cis (Y ω) ∂P :=
    (integral_congr_ae (zeroLine_condExp_mul hwL hwX hX)).symm.trans (integral_condExp hL)
  have hIG : Integrable (fun ω => cis (-c ω) * condExp G P (fun ω => cis (Y ω)) ω) P :=
    zeroLine_mul_int (AEStronglyMeasurable.mono hL hwL) (fun ω => zeroLine_cis_le _) integrable_condExp
  have hIL : Integrable (fun ω => cis (-c ω) * condExp L P (fun ω => cis (Y ω)) ω) P :=
    zeroLine_mul_int (AEStronglyMeasurable.mono hL hwL) (fun ω => zeroLine_cis_le _) integrable_condExp
  have hD : Integrable (fun ω => cis (-c ω) * condExp L P (fun ω => cis (Y ω)) ω -
      cis (-c ω) * condExp G P (fun ω => cis (Y ω)) ω) P := hIL.sub hIG
  have h0 : ∫ ω, (cis (-c ω) * condExp L P (fun ω => cis (Y ω)) ω -
      cis (-c ω) * condExp G P (fun ω => cis (Y ω)) ω) ∂P = 0 := by
    rw [integral_sub hIL hIG, iL, iG, sub_self]
  have hre0 : ∫ ω, RCLike.re (cis (-c ω) * condExp L P (fun ω => cis (Y ω)) ω -
      cis (-c ω) * condExp G P (fun ω => cis (Y ω)) ω) ∂P = 0 := by
    have h1 := integral_re hD
    rw [h0] at h1
    exact h1.trans (map_zero _)
  have hpt : ∀ᵐ ω ∂P, RCLike.re (cis (-c ω) * condExp L P (fun ω => cis (Y ω)) ω -
      cis (-c ω) * condExp G P (fun ω => cis (Y ω)) ω) = Real.exp (-V ω / 2) * (1 - Real.cos (m ω - c ω)) := by
    filter_upwards [hcL, hcond] with ω h1 h2
    rw [h1, h2]
    exact zeroLine_re_key (c ω) (m ω) (V ω)
  have hint : Integrable (fun ω => Real.exp (-V ω / 2) * (1 - Real.cos (m ω - c ω))) P :=
    (integrable_congr hpt).1 hD.re
  have hnn : 0 ≤ᵐ[P] fun ω => Real.exp (-V ω / 2) * (1 - Real.cos (m ω - c ω)) :=
    ae_of_all _ fun ω => mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.cos_le_one _))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 ((integral_congr_ae hpt).symm.trans hre0)
  filter_upwards [hz] with ω hω
  have h1 : Real.exp (-V ω / 2) * (1 - Real.cos (m ω - c ω)) = 0 := hω
  have h2 : Real.cos (m ω - c ω) = 1 := by
    have := (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
    linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h2
  rw [show m ω = c ω + n * (2 * π) by linarith, zeroLine_cis_period]

/-- The mean up to the gauge has the phase of the mean on every allowed test. -/
private theorem zeroLine_pin_cis {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {φ : Test b.U} (hφ : b.U = ⊤ → resonant (period p.q) φ) (g : Fld b.U) :
    cis (b.gauge.pin g φ) = cis (g φ) := by
  rcases hb with hb | rfl
  · rcases hb.1.1 with ⟨-, -, -, hg⟩ | ⟨hU, -⟩
    · rw [show b.gauge.pin g = g by rw [hg]; rfl]
    · exact absurd hU hb.2
  · obtain ⟨n, hn⟩ := hφ rfl
    have hV : (points (Background.plane (period p.q)).U).Nonempty := ⟨0, trivial⟩
    have hr := Lib.N26_1.period_pos ⟨hp.1, hk⟩
    have e : (Background.plane (period p.q)).gauge.pin g = N25_2Pin.canon (period p.q) g :=
      N25_2Pin.pin_turns hV hr g
    rw [e]
    unfold N25_2Pin.canon
    rw [N25_2Pin.shift_apply]
    exact zeroLine_cis_turns _ _ n hn

/-- In the plane the mean up to the gauge has its value on the unit test in one period. -/
private theorem zeroLine_pin_range {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (hU : b.U = ⊤) (g : Fld b.U) : b.gauge.pin g (unitTest b.U) ∈ Ico 0 (period p.q) := by
  rcases hb with hb | rfl
  · exact absurd hU hb.2
  · have hV : (points (Background.plane (period p.q)).U).Nonempty := ⟨0, trivial⟩
    have hr := Lib.N26_1.period_pos ⟨hp.1, hk⟩
    have e : (Background.plane (period p.q)).gauge.pin g = N25_2Pin.canon (period p.q) g :=
      N25_2Pin.pin_turns hV hr g
    rw [e]
    exact N25_2Pin.canon_mem hV hr g

/-- In a proper domain the gauge fixes every field. -/
private theorem zeroLine_pin_id {b : Background} {p : Seed} (hb : offCoreFits b p) (hU : b.U ≠ ⊤)
    (g : Fld b.U) : b.gauge.pin g = g := by
  rcases hb with ⟨hb, -⟩ | rfl
  · rcases hb.1 with ⟨-, -, -, hg⟩ | ⟨hg, -⟩
    · rw [hg]
      rfl
    · exact absurd hg hU
  · exact absurd rfl hU

/-- In the plane the gauge shifts a field by a multiple of the period. -/
private theorem zeroLine_pin_eq {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (hU : b.U = ⊤) (g : Fld b.U) : ∃ n : ℤ, b.gauge.pin g = shift g ((n : ℝ) * period p.q) := by
  rcases hb with hb | rfl
  · exact absurd hU hb.2
  · have hV : (points (Background.plane (period p.q)).U).Nonempty := ⟨0, trivial⟩
    have hr := Lib.N26_1.period_pos ⟨hp.1, hk⟩
    have e : (Background.plane (period p.q)).gauge.pin g = N25_2Pin.canon (period p.q) g :=
      N25_2Pin.pin_turns hV hr g
    exact ⟨_, e⟩

/-- A real function which is measurable for what is read from `X` is a function of `X` almost surely. -/
private theorem zeroLine_factor_real {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    {X : Ω → Y} {c : Ω → ℝ} (hc : Measurable[readSigma P X] c) :
    ∃ k : Y → ℝ, Measurable k ∧ ∀ᵐ ω ∂P, c ω = k (X ω) := by
  refine N22_1Fin.known_factor fun B hB => ?_
  obtain ⟨-, C, hC, h⟩ := N22_1Fin.mem_readSigma.1 (hc hB)
  exact ⟨C, hC, h⟩

private theorem zeroLine_arg_cis {x : ℝ} (hx : x ∈ Ioc (-π) π) : Complex.arg (cis x) = x := by
  unfold cis
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨hx.1, by linarith [hx.2]⟩

/-- A real number in one turn is read from its phase. -/
private theorem zeroLine_arg_ico {x : ℝ} (hx : x ∈ Ico 0 (2 * π)) :
    (if 0 ≤ Complex.arg (cis x) then Complex.arg (cis x) else Complex.arg (cis x) + 2 * π) = x := by
  rcases le_or_gt x π with h | h
  · rw [zeroLine_arg_cis (x := x) ⟨by linarith [hx.1, Real.pi_pos], h⟩, ite_eq_left hx.1]
  · have e : cis x = cis (x - 2 * π) := by
      have := zeroLine_cis_period (x - 2 * π) 1
      rw [Int.cast_one, one_mul, sub_add_cancel] at this
      exact this
    have hn : ¬ (0 ≤ x - 2 * π) := not_le.2 (by linarith [hx.2])
    rw [e, zeroLine_arg_cis (x := x - 2 * π) ⟨by linarith, by linarith [hx.2, Real.pi_pos]⟩, ite_eq_right hn]
    ring

/-- A real variable is a function of `X` if its phases at all small scales are. -/
private theorem zeroLine_recover {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    (X : Ω → Y) (t : Ω → ℝ) (k : ℕ → Y → ℝ) (hk : ∀ n, Measurable (k n))
    (h : ∀ n : ℕ, ∀ᵐ ω ∂P, cis (((n : ℝ) + 1)⁻¹ * t ω) = cis (k n (X ω))) :
    ∃ g : Y → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, t ω = g (X ω) := by
  refine ⟨fun y => limsup (fun n : ℕ => ((n : ℝ) + 1) * Complex.arg (cis (k n y))) atTop,
    Measurable.limsup fun n => (Complex.measurable_arg.comp (zeroLine_cis_cont.measurable.comp (hk n))).const_mul _,
    ?_⟩
  filter_upwards [ae_all_iff.2 h] with ω hω
  have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * Complex.arg (cis (k n (X ω))) = t ω := by
    obtain ⟨N, hN⟩ := exists_nat_gt (|t ω| / π)
    filter_upwards [eventually_ge_atTop N] with n hn
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : |t ω| < π * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ Real.pi_pos).1 hN
      linarith [mul_le_mul_of_nonneg_right hn' Real.pi_pos.le, Real.pi_pos]
    have hmem : ((n : ℝ) + 1)⁻¹ * t ω ∈ Ioc (-π) π := by
      rw [inv_mul_eq_div]
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ ha]
        linarith [neg_abs_le (t ω)]
      · rw [div_le_iff₀ ha]
        linarith [le_abs_self (t ω)]
    rw [← hω n, zeroLine_arg_cis hmem, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  show t ω = limsup (fun n : ℕ => ((n : ℝ) + 1) * Complex.arg (cis (k n (X ω)))) atTop
  rw [limsup_congr hev, limsup_const]

/-- **A field is read from its phases.** If the phase of a field on every allowed test is a function of `X`, and in
the plane its value on the unit test lies in one period, then the field is a function of `X`. -/
private theorem zeroLine_factor {U : Window} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {r : ℝ} (hr : 0 < r) (X : Ω → Y) (Q : Ω → Fld U)
    (hc : ∀ φ : Test U, (U = ⊤ → resonant r φ) →
      ∃ k : Y → ℝ, Measurable k ∧ ∀ᵐ ω ∂P, cis (Q ω φ) = cis (k (X ω)))
    (hQ : U = ⊤ → ∀ ω, Q ω (unitTest U) ∈ Ico 0 r) :
    ∃ g : Y → Fld U, Measurable g ∧ ∀ᵐ ω ∂P, Q ω = g (X ω) := by
  have hgen : ∀ ψ : Test U, (U = ⊤ → mass ψ = 0) →
      ∃ k : Y → ℝ, Measurable k ∧ ∀ᵐ ω ∂P, Q ω ψ = k (X ω) := by
    intro ψ hψ
    have hres : ∀ n : ℕ, U = ⊤ → resonant r ((((n : ℝ) + 1)⁻¹) • ψ) := fun n hU =>
      ⟨0, by rw [N25_1Fin.mass_smul', hψ hU]; simp⟩
    choose k hk hkQ using fun n : ℕ => hc _ (hres n)
    refine zeroLine_recover X (fun ω => Q ω ψ) k hk fun n => (hkQ n).mono fun ω h => ?_
    rw [map_smul, smul_eq_mul] at h
    exact h
  have hfac : ∀ φ : Test U, ∃ k : Y → ℝ, Measurable k ∧ ∀ᵐ ω ∂P, Q ω φ = k (X ω) := by
    by_cases hU : U = ⊤
    · have hV : (points U).Nonempty := by
        rw [hU]
        exact ⟨0, trivial⟩
      have hm1 := N25_2Pin.mass_unitTest hV
      have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have hs : 0 < 2 * π * r⁻¹ := mul_pos Real.two_pi_pos (inv_pos.2 hr)
      -- The value on the unit test is read from one phase, since it lies in one period.
      obtain ⟨k0, hk0, hk0Q⟩ : ∃ k : Y → ℝ, Measurable k ∧ ∀ᵐ ω ∂P, Q ω (unitTest U) = k (X ω) := by
        have hres : U = ⊤ → resonant r ((2 * π * r⁻¹) • unitTest U) := fun _ =>
          ⟨1, by
            rw [N25_1Fin.mass_smul', hm1, Int.cast_one]
            linear_combination (2 * π) * hr'⟩
        obtain ⟨k, hk, hkQ⟩ := hc _ hres
        have ha : Measurable fun y => Complex.arg (cis (k y)) :=
          Complex.measurable_arg.comp (zeroLine_cis_cont.measurable.comp hk)
        refine ⟨fun y => (2 * π * r⁻¹)⁻¹ * (if 0 ≤ Complex.arg (cis (k y)) then Complex.arg (cis (k y))
          else Complex.arg (cis (k y)) + 2 * π), ?_, ?_⟩
        · refine Measurable.const_mul ?_ _
          exact Measurable.ite (measurableSet_le measurable_const ha) ha (ha.add_const _)
        · filter_upwards [hkQ] with ω h
          rw [map_smul, smul_eq_mul] at h
          have hq := hQ hU ω
          have hx : 2 * π * r⁻¹ * Q ω (unitTest U) ∈ Ico 0 (2 * π) := by
            refine ⟨mul_nonneg hs.le hq.1, ?_⟩
            calc 2 * π * r⁻¹ * Q ω (unitTest U) < 2 * π * r⁻¹ * r := mul_lt_mul_of_pos_left hq.2 hs
              _ = 2 * π := by linear_combination (2 * π) * hr'
          show Q ω (unitTest U) = (2 * π * r⁻¹)⁻¹ * (if 0 ≤ Complex.arg (cis (k (X ω)))
            then Complex.arg (cis (k (X ω))) else Complex.arg (cis (k (X ω))) + 2 * π)
          rw [← h, zeroLine_arg_ico hx, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      intro φ
      have hφ0 : U = ⊤ → mass (φ - mass φ • unitTest U) = 0 := fun _ => by
        rw [N25_1Fin.mass_sub', N25_1Fin.mass_smul', hm1, mul_one, sub_self]
      obtain ⟨k1, hk1, hk1Q⟩ := hgen _ hφ0
      refine ⟨fun y => k1 y + mass φ * k0 y, hk1.add (hk0.const_mul _), ?_⟩
      filter_upwards [hk0Q, hk1Q] with ω h0 h1
      rw [map_sub, map_smul, smul_eq_mul, h0] at h1
      show Q ω φ = k1 (X ω) + mass φ * k0 (X ω)
      linarith
    · exact fun φ => hgen φ fun h => absurd h hU
  obtain ⟨g, hg, hgQ⟩ := N34_4.exists_field_factor P X Q hfac
  exact ⟨g, hg, hgQ.mono fun ω h => h.symm⟩

/-- **The outer data of the mean off the whole line.** -/
private theorem zeroLine_outer {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {F : Fld b.U → OffRay} {M : Fld b.U → Fld b.U}
    (hM : LocalRecord b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)) M) :
    ∀ᵐ f ∂b.law, offOuter b.U b.m (offWhole (F f).sample) (b.gauge.pin (M f)) := by
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  have hsplit := hM.mean
  rw [← ProbabilityTheory.cond_univ (μ := b.law)] at hsplit
  have h := offOuter_of_splitStopped hb (E := univ) MeasurableSet.univ
    (S := fun f => ((F f).sample, b.gauge.pin (M f))) (K := fun f => offWhole (F f).sample)
    (A := fun f => win (points b.U \ wholeSet b.U (F f).sample)) (M := M)
    (by simpa only [ProbabilityTheory.cond_univ] using hsplit)
    (ae_of_all _ fun f _ => points_wholeWin _ _)
  filter_upwards [h] with f hf
  have hf := hf (mem_univ f)
  by_cases hU : b.U = ⊤
  · obtain ⟨n, hn⟩ := zeroLine_pin_eq hb hp hk hU (M f)
    rw [hn]
    exact ⟨(Lib.N79_1Fsp.hvalue_shift (b.U.isOpen.sdiff isClosed_closure) sdiff_subset hf.1 _).1,
      fun h' => absurd hU h'⟩
  · rw [zeroLine_pin_id hb hU]
    exact hf

/-- A multiple of the period in the constant of the values on a line can be taken into the integer. -/
private theorem zeroLine_offLine_period {U : Window} {p : Seed} {a : OffRay} {J : Set ℝ} {v : ℝ} {K : Set ℂ}
    {M : Fld U} (k : ℤ) (h : offLine p a J v ((k : ℝ) * period p.q) K M) : offLine p a J v 0 K M := by
  intro s r hs hJ hi
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := h s r hs hJ hi
  refine ⟨E, T, k + n, h1, h2, h3, ?_⟩
  have e : (0 : ℝ) + ((k + n : ℤ) : ℝ) * period p.q - v = k * period p.q + n * period p.q - v := by
    push_cast
    ring
  rw [e]
  exact h4

/-- The values on a line with constant zero are kept under a shift by a multiple of the period. -/
private theorem zeroLine_offLine_shift {U : Window} {p : Seed} {a : OffRay} {J : Set ℝ} {v : ℝ} {K : Set ℂ}
    {M : Fld U} (h : offLine p a J v 0 K M) (hM : HarmonicDist M (points U \ K)) (hK : IsClosed K) (k : ℤ) :
    offLine p a J v 0 K (shift M ((k : ℝ) * period p.q)) := by
  intro s r hs hJ hi
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := h s r hs hJ hi
  refine ⟨E, T, n + k, h1, h2, h3, ?_⟩
  intro f G R hR hfc hfi hfd hfm hGc hexp hreal ρ hρ
  obtain ⟨w, hw1, hw2, hw3⟩ := h4 f G R hR hfc hfi hfd hfm hGc hexp hreal ρ hρ
  refine ⟨w, hw1, fun z hz => ?_, hw3⟩
  have hzR : z ∈ halfDisk R := ⟨hz.1, Metric.ball_subset_ball hρ.2.le hz.2⟩
  have hv := (Lib.N79_1Fsp.hvalue_shift (U.isOpen.sdiff hK) sdiff_subset hM ((k : ℝ) * period p.q)).2 _
    (hfm hzR)
  rw [hw2 hz]
  simp only [hv]
  push_cast
  ring

/-- **The values of the mean off the whole line on a stopped part of the line.** They are those of the mean off
the stopped line, and they pass to the larger set. -/
private theorem zeroLine_offLine_stop {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good)
    (hk : p.q < 4) (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U)
    {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {W : ArcRule} {N : ℝ → Fld b.U → ℤ} (hN : IsHeight b p v F W N)
    {T : Fld b.U → ℝ} (hT : LineStop b F T) {M : Fld b.U → Fld b.U}
    (hM : LocalRecord b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)) M) :
    ∀ᵐ f ∂b.law, offLine p (F f) (Icc 0 (offTime (F f) (T f))) v 0 (offWhole (F f).sample) (M f) := by
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  have hmax : ∀ᵐ f ∂b.law, (F f).maximal b.U u := hF.2.mono fun f hf => hf.1.1
  have hpos : ∀ᵐ f ∂b.law, 0 < T f ∧ Stops.Hit (F f) (T f) := hT.2
  obtain ⟨M₁, hM₁⟩ := exists_lineMean hb hp hk h0 hu hF hT
  -- The values on the stopped line with its own mean.
  have hline : ∀ᵐ f ∂b.law, offLine p (F f) (Icc 0 (offTime (F f) (T f))) v 0
      (offSet (offStopped (F f) (T f))) (M₁ f) := by
    obtain ⟨m, -, -, hm⟩ := hN.line T hT M₁ hM₁
    have hall : ∀ᵐ f ∂b.law, ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ T f →
        offRead p W (1 / ((j : ℝ) + 1)) (F f) (Icc 0 (offTime (F f) (T f))) v
          ((N (1 / ((j : ℝ) + 1)) f + m f : ℤ) * period p.q) (offSet (offStopped (F f) (T f))) (M₁ f) :=
      ae_all_iff.2 fun j => hm _ (by positivity)
    filter_upwards [hall, hpos] with f h1 h2
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt h2.1
    exact zeroLine_offLine_period _ (h1 j hj.le).offLine
  -- A measurable version of the stopped line, and a set of full measure on which it is the stopped line.
  obtain ⟨ψ, hψ, hrz⟩ := zeroLine_read hmax hT
  have hZm : AEMeasurable (fun f => (F f).sample) b.law := hM.reads.1
  obtain ⟨R', hR'⟩ : ∃ R' : Fld b.U → Curve, R' = fun f => ψ (hZm.mk _ f) := ⟨_, rfl⟩
  have hR'm : Measurable R' := by
    rw [hR']
    exact hψ.comp hZm.measurable_mk
  have hP : ∀ᵐ f ∂b.law, R' f = offStopped (F f) (T f) ∧
      b.wall (win (points b.U \ offSet (offStopped (F f) (T f)))) = offSet (offStopped (F f) (T f)) ∧
      IsCompact (offSet (offStopped (F f) (T f))) ∧ IsPreconnected (offSet (offStopped (F f) (T f))) := by
    filter_upwards [hZm.ae_eq_mk, hrz, line_wall hb hp hq h0 hu hF hT] with f h1 h2 h3
    refine ⟨?_, h3.1, h3.1 ▸ h3.2.2.1, h3.1 ▸ h3.2.2.2.isPreconnected⟩
    rw [hR']
    show ψ (hZm.mk _ f) = offStopped (F f) (T f)
    rw [← h1, ← h2]
  obtain ⟨E, hEm, hEP, hEae⟩ : ∃ E : Set (Fld b.U), MeasurableSet E ∧
      (∀ f ∈ E, R' f = offStopped (F f) (T f) ∧
        b.wall (win (points b.U \ offSet (offStopped (F f) (T f)))) = offSet (offStopped (F f) (T f)) ∧
        IsCompact (offSet (offStopped (F f) (T f))) ∧ IsPreconnected (offSet (offStopped (F f) (T f)))) ∧
      ∀ᵐ f ∂b.law, f ∈ E := by
    have h := ae_iff.1 hP
    obtain ⟨Z, hsub, hZmeas, hZ0⟩ := exists_measurable_superset_of_null h
    refine ⟨Zᶜ, hZmeas.compl, fun f hf => ?_, compl_mem_ae_iff.2 hZ0⟩
    by_contra hn
    exact hf (hsub hn)
  obtain ⟨K, hK⟩ : ∃ K : Fld b.U → Set ℂ, K = fun f => if f ∈ E then offSet (R' f) else {0} := ⟨_, rfl⟩
  have hKE : ∀ f ∈ E, K f = offSet (offStopped (F f) (T f)) := fun f hf => by
    rw [hK, ← (hEP f hf).1]
    exact ite_eq_left hf
  have hKn : ∀ f ∉ E, K f = {0} := fun f hf => by
    rw [hK]
    exact ite_eq_right hf
  have hKcl : ∀ f, IsClosed (K f) := fun f => by
    by_cases hf : f ∈ E
    · rw [hKE f hf]
      exact (hEP f hf).2.2.1.isClosed
    · rw [hKn f hf]
      exact isClosed_singleton
  have hKc : ∀ f, IsPreconnected (K f) := fun f => by
    by_cases hf : f ∈ E
    · rw [hKE f hf]
      exact (hEP f hf).2.2.2
    · rw [hKn f hf]
      exact isPreconnected_singleton
  have hKm : ∀ (z : ℂ) (t : ℝ), MeasurableSet[germSigma b (fun f => offStopped (F f) (T f))
      (fun f => win (points b.U \ offSet (offStopped (F f) (T f))))]
      {f | Disjoint (Metric.closedBall z t) (K f)} := by
    intro z t
    have hD : MeasurableSet {c : Curve | Disjoint (offSet c) (Metric.closedBall z t)} :=
      measurableSet_disjoint_offSet Metric.isClosed_closedBall
    have hamb : MeasurableSet {f | Disjoint (Metric.closedBall z t) (K f)} := by
      have e : {f | Disjoint (Metric.closedBall z t) (K f)} =
          (E ∩ R' ⁻¹' {c : Curve | Disjoint (offSet c) (Metric.closedBall z t)}) ∪
            (Eᶜ ∩ {_f : Fld b.U | Disjoint (Metric.closedBall z t) {(0 : ℂ)}}) := by
        ext f
        by_cases hf : f ∈ E
        · have e1 : K f = offSet (R' f) := by rw [hKE f hf, (hEP f hf).1]
          simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff, hf, e1,
            true_and, not_true_eq_false, false_and, or_false]
          exact disjoint_comm
        · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, hf, hKn f hf,
            false_and, not_false_eq_true, true_and, false_or]
      rw [e]
      exact (hEm.inter (hR'm hD)).union (hEm.compl.inter (MeasurableSet.const _))
    refine MeasurableSpace.measurableSet_iInf.2 fun n => N22_1Fin.mem_readSigma.2
      ⟨hamb, Prod.fst ⁻¹' {c : Curve | Disjoint (offSet c) (Metric.closedBall z t)}, measurable_fst hD, ?_⟩
    filter_upwards [hEae] with f hf
    show Disjoint (Metric.closedBall z t) (K f) ↔
      Disjoint (offSet (offStopped (F f) (T f))) (Metric.closedBall z t)
    rw [hKE f hf]
    exact disjoint_comm
  have hKA : ∀ᵐ f ∂b.law, b.wall (win (points b.U \ offSet (offStopped (F f) (T f)))) = K f := by
    filter_upwards [hEae] with f hf
    rw [hKE f hf]
    exact (hEP f hf).2.1
  have hle : ∀ᵐ f ∂b.law, win (points b.U \ wholeSet b.U (F f).sample) ≤
      win (points b.U \ offSet (offStopped (F f) (T f))) := by
    filter_upwards [hpos, hmax] with f h1 h2
    exact zeroLine_win_le h2.1 h1.2 h1.1
  have key := IGBlueprint.PrintedIV.offLine_larger p
    (germSigma b (fun f => offStopped (F f) (T f)) (fun f => win (points b.U \ offSet (offStopped (F f) (T f)))))
    (zeroLine_germ b F) b.law (zeroLine_germ_mono hb hq hM₁.reads hψ hrz hle)
    ((iInf_le _ 0).trans (N42_1Fin.readSigma_le _)) (b := b) (h := id) (M₁ := M₁) (M := M)
    (A := fun f => win (points b.U \ offSet (offStopped (F f) (T f))))
    (B := fun f => win (points b.U \ wholeSet b.U (F f).sample)) aemeasurable_id
    (hle.mono fun f hf => ⟨hf, fun z hz => (interior_subset hz).1⟩) hM₁.germ hM.germ hKcl hKc hKm hKA
  filter_upwards [key, hline, hEae, hpos, hmax] with f h1 h2 hf h3 h4
  have e := hKE f hf
  refine h1 (F f) _ v 0 (offWhole (F f).sample) ?_ ?_ (points_wholeWin _ _) ?_
  · rw [e, offSet_stopped h4.1]
    exact fun t ht => mem_image_of_mem _ ht
  · rw [e]
    exact zeroLine_offSet_whole h4.1 h3.2 h3.1
  · rw [e]
    exact h2

/-- **The values of the mean off the whole line on the line.** -/
private theorem zeroLine_offLine {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U)
    {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {W : ArcRule} {N : ℝ → Fld b.U → ℤ} (hN : IsHeight b p v F W N)
    {T : ℕ → Fld b.U → ℝ} (hT : ∀ n, LineStop b F (T n))
    (_hm : ∀ᵐ f ∂b.law, Monotone fun n => T n f)
    (he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f) {M : Fld b.U → Fld b.U}
    (hM : LocalRecord b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)) M) :
    ∀ᵐ f ∂b.law, offLine p (F f) (Ici 0) v 0 (offWhole (F f).sample) (b.gauge.pin (M f)) := by
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  have hmax : ∀ᵐ f ∂b.law, (F f).maximal b.U u := hF.2.mono fun f hf => hf.1.1
  have hpos : ∀ n, ∀ᵐ f ∂b.law, 0 < T n f ∧ Stops.Hit (F f) (T n f) := fun n => (hT n).2
  have larger : ∀ n, ∀ᵐ f ∂b.law,
      offLine p (F f) (Icc 0 (offTime (F f) (T n f))) v 0 (offWhole (F f).sample) (M f) := fun n =>
    zeroLine_offLine_stop hb hp hk h0 hu hF hN (hT n) hM
  have hharm : ∀ᵐ f ∂b.law, HarmonicDist (M f) (points b.U \ offWhole (F f).sample) := by
    filter_upwards [hM.mean.2.2.2.1] with f hf
    rwa [points_wholeWin] at hf
  filter_upwards [ae_all_iff.2 larger, ae_all_iff.2 hpos, hharm, he, hmax] with f h1 h2 h3 h4 h5
  have h6 : offLine p (F f) (Ici 0) v 0 (offWhole (F f).sample) (M f) := by
    intro s r hs hJ hi
    have hs0 : 0 ≤ s := hJ ⟨le_rfl, hs.le⟩
    have hr0 : 0 ≤ r := hs0.trans hs.le
    obtain ⟨n, hn⟩ := (h4 (r + 1) (by linarith)).exists
    have hA : Lib.N46_2Fin.Arcy (F f) := arcy_of_maximal h5
    have hτ := offTime_least h5.1 (h2 n).2
    have hrτ : r ≤ offTime (F f) (T n f) := by
      by_contra hcon
      have c1 := Lib.N46_2Fin.size_lt hA hτ.1.1 (lt_of_not_ge hcon)
      have c2 := Lib.N46_2Fin.size_lt hA hr0 (lt_add_one r)
      rw [hτ.1.2] at c1
      linarith
    exact h1 n s r hs (fun x hx => ⟨hs0.trans hx.1, hx.2.trans hrτ⟩) hi
  by_cases hU : b.U = ⊤
  · obtain ⟨k, hk'⟩ := zeroLine_pin_eq hb hp hk hU (M f)
    rw [hk']
    exact zeroLine_offLine_shift h6 h3 isClosed_closure k
  · rw [zeroLine_pin_id hb hU]
    exact h6

private theorem charGaussian_congr {m m' : ℝ} (v : ℝ) (h : cis m = cis m') :
    charGaussian m v = charGaussian m' v := by
  unfold charGaussian
  have e : ∀ x : ℝ, Complex.I * (x : ℂ) - (v : ℂ) / 2 = (x : ℂ) * Complex.I + (-(v : ℂ) / 2) := fun x => by ring
  rw [e, e, Complex.exp_add, Complex.exp_add]
  unfold cis at h
  rw [h]

/-- **The whole line 2.** One measurable function of the record of line 2 and its height is the mean off the whole
line: it has the outer data and the values on the line, and every test given the record is normal with this mean. -/
private theorem zeroLine_whole {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U)
    {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {W : ArcRule} {N : ℝ → Fld b.U → ℤ} (hN : IsHeight b p v F W N)
    {T : ℕ → Fld b.U → ℝ} (hT : ∀ n, LineStop b F (T n))
    (hm : ∀ᵐ f ∂b.law, Monotone fun n => T n f)
    (he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f)
    (hline : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
      AEStronglyMeasurable[readSigma b.law (lineRecord b F N)]
          (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ) b.law ∧
        NorZ b.law (readSigma b.law (lineRecord b F N)) univ (fun f => f φ)
          (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ)) :
    ∃ M : (ℚ → Option Curve) × ℤ → Fld b.U, Measurable M ∧
      (∀ᵐ f ∂b.law, offOuter b.U b.m (offWhole (F f).sample) (M (lineRecord b F N f)) ∧
        offLine p (F f) (Ici 0) v 0 (offWhole (F f).sample) (M (lineRecord b F N f))) ∧
      ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
        condExp (readSigma b.law (lineRecord b F N)) b.law (fun g => cis (g φ)) =ᵐ[b.law]
          fun f => charGaussian (M (lineRecord b F N f) φ) (greenCov (points b.U \ offWhole (F f).sample) φ φ) := by
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  obtain ⟨G, hG⟩ := zeroLine_seen hb hp hk hu hF hT he
  obtain ⟨M, hM⟩ := hG.exists_mean (valid_of_core hb hq) (plane_of_core hb hq)
  have hLG : readSigma b.law (lineRecord b F N) ≤
      germSig b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)) :=
    zeroLine_le_germ hb hp hk h0 hu hF hN hT he
  have hGm : germSig b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)) ≤
      (inferInstance : MeasurableSpace (Fld b.U)) :=
    (iInf_le _ 0).trans (N42_1Fin.readSigma_le _)
  have hcis : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) → ∃ c : Fld b.U → ℝ,
      Measurable[readSigma b.law (lineRecord b F N)] c ∧ (∀ᵐ f ∂b.law, cis (M f φ) = cis (c f)) ∧
      condExp (readSigma b.law (lineRecord b F N)) b.law (fun g => cis (g φ)) =ᵐ[b.law]
        fun f => charGaussian (c f) (greenCov (points b.U \ offWhole (F f).sample) φ φ) := by
    intro φ hφ
    have h1 := zeroLine_germCond (P := b.law) hGm aemeasurable_id hM.germ φ (zeroLine_pin_cis hb hp hk hφ)
    have h2 : condExp (germSig b (fun f => (F f).sample) (fun f => win (points b.U \ wholeSet b.U (F f).sample)))
        b.law (fun g => cis (g φ)) =ᵐ[b.law]
          fun f => charGaussian (M f φ) (greenCov (points b.U \ offWhole (F f).sample) φ φ) := by
      filter_upwards [h1] with f hf
      refine hf.trans ?_
      show charGaussian (M f φ) (greenCov (points (win (points b.U \ wholeSet b.U (F f).sample))) φ φ) = _
      rw [points_wholeWin]
    exact zeroLine_cis hLG hGm (Y := fun g => g φ) (m := fun f => M f φ)
      (V := fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ) (N25_2.measurable_eval φ).aemeasurable
      h2 (hline φ hφ).2
  have hfac : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) → ∃ k : (ℚ → Option Curve) × ℤ → ℝ,
      Measurable k ∧ ∀ᵐ f ∂b.law, cis (b.gauge.pin (M f) φ) = cis (k (lineRecord b F N f)) := by
    intro φ hφ
    obtain ⟨c, hc, hcM, -⟩ := hcis φ hφ
    obtain ⟨k, hkm, hck⟩ := zeroLine_factor_real hc
    refine ⟨k, hkm, ?_⟩
    filter_upwards [hcM, hck] with f h1 h2
    rw [zeroLine_pin_cis hb hp hk hφ, h1, h2]
  obtain ⟨g, hg, hgL⟩ := zeroLine_factor (Lib.N26_1.period_pos hq) (lineRecord b F N)
    (fun f => b.gauge.pin (M f)) hfac (fun hU f => zeroLine_pin_range hb hp hk hU (M f))
  refine ⟨g, hg, ?_, fun φ hφ => ?_⟩
  · filter_upwards [hgL, zeroLine_outer hb hp hk hM, zeroLine_offLine hb hp hk h0 hu hF hN hT hm he hM]
      with f h1 h2 h3
    have h1' : b.gauge.pin (M f) = g (lineRecord b F N f) := h1
    rw [← h1']
    exact ⟨h2, h3⟩
  · obtain ⟨c, -, hcM, hc⟩ := hcis φ hφ
    filter_upwards [hc, hcM, hgL] with f h1 h2 h3
    have h3' : b.gauge.pin (M f) = g (lineRecord b F N f) := h3
    rw [h1]
    refine charGaussian_congr _ ?_
    rw [← h3', zeroLine_pin_cis hb hp hk hφ, h2]

/-! ### The theorem -/

/-- **Line 1 has not moved.** On the event `T = 0` the record of the two lines with the height of line 2 reads the
mean off line 2, with the outer data, the values on both lines and the law of every test. -/
theorem read_zero_of_line {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    (hline : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
      AEStronglyMeasurable[readSigma b.law (lineRecord b F₂ N₂)]
          (fun f => greenCov (points b.U \ offWhole (F₂ f).sample) φ φ) b.law ∧
        NorZ b.law (readSigma b.law (lineRecord b F₂ N₂)) univ (fun f => f φ)
          (fun f => greenCov (points b.U \ offWhole (F₂ f).sample) φ φ)) :
    ReadOn b p v₁ v₂ F₁ F₂ T {f | T f = 0} (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2)) := by
  -- Line 1 enters only through the event, so its own stopping times are not needed.
  have _ := hu₁
  have _ := hT₁
  have _ := hm₁
  have _ := he₁
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  obtain ⟨M, hMm, hMpath, hMlaw⟩ := zeroLine_whole hb hp hk h0 hu₂ hF₂ hN.snd hT₂ hm₂ he₂ hline
  have hmax : ∀ᵐ f ∂b.law, (F₁ f).maximal b.U u₁ := hF₁.2.mono fun f hf => hf.1.1
  have hT0 : ∀ᵐ f ∂b.law, 0 ≤ T f := hTr.mono fun f hf => Stops.hit_nonneg hf
  have hE := zeroLine_known hmax N₂ hTm hT hT0
  refine ⟨fun D => M (D.1.1, D.2.2), hMm.comp (measurable_fst.fst.prodMk measurable_snd.snd), ?_, ?_⟩
  · filter_upwards [hmax, hMpath] with f hf hM hfE
    simp only [zeroLine_record, zeroLine_offBoth hf hfE]
    refine ⟨hM.1, ?_, hM.2⟩
    rw [hfE, offTime_zero hf.1]
    exact offLine_point p (F₁ f) v₁ 0 _ _
  · intro φ hφ
    have hψ : Measurable fun z : (ℚ → Option Curve) × ℤ => ((z.1, stillCurve u₁), ((0 : ℤ), z.2)) :=
      (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
    have hχ : Measurable fun D : ((ℚ → Option Curve) × Curve) × ℤ × ℤ => (D.1.1, D.2.2) :=
      measurable_fst.fst.prodMk measurable_snd.snd
    have hYX : ∀ᵐ f ∂b.law, f ∈ {f | T f = 0} →
        stoppedRecord b F₁ F₂ T (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2)) f =
          (fun z : (ℚ → Option Curve) × ℤ => ((z.1, stillCurve u₁), ((0 : ℤ), z.2))) (lineRecord b F₂ N₂ f) := by
      filter_upwards [hmax] with f hf hfE
      rw [← zeroLine_record b F₁ F₂ T N₁ N₂ f]
      simp only [stoppedRecord, stoppedLines]
      rw [hfE, offStopped_zero hf]
    have hloc := condExp_eq_on (P := b.law) (X := lineRecord b F₂ N₂)
      (Y := stoppedRecord b F₁ F₂ T (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2))) hψ hχ
      (fun f => (zeroLine_record b F₁ F₂ T N₁ N₂ f).symm) hE hYX (fun g => cis (g φ))
    filter_upwards [hloc, hMlaw φ hφ, hmax] with f h1 h2 hf hfE
    rw [h1 hfE, h2]
    simp only [zeroLine_record, zeroLine_offBoth hf hfE]

end IGBlueprint.PrintedP5
