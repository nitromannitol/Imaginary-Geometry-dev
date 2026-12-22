import IGBlueprint.Lib.N8_4Merge
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N42_1WordReads

/-! 8.4: a force word with repeated marks and the word with the same total weight at every
position have the same stage law, up to forgetting the repeated force coordinates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib

/-- `w''` carries the marks of `w`, possibly split, with the same total weight everywhere. -/
structure Merged (w'' w : Word) : Prop where
  fine : w''.ordered
  coarse : w.ordered
  repL : ∀ j : Fin w.left.length, ∃ i : Fin w''.left.length, w''.xL i = w.xL j
  repR : ∀ j : Fin w.right.length, ∃ i : Fin w''.right.length, w''.xR i = w.xR j
  momL : ∀ F : ℝ → ℝ, ∑ i, w''.ρL i * F (w''.xL i) = ∑ j, w.ρL j * F (w.xL j)
  momR : ∀ F : ℝ → ℝ, ∑ i, w''.ρR i * F (w''.xR i) = ∑ j, w.ρR j * F (w.xR j)

theorem sum_filter_moment {n : ℕ} (ρ x : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    ∑ i ∈ Finset.univ.filter (fun i => p (x i)), ρ i =
      ∑ i, ρ i * (if p (x i) then 1 else 0) := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_ite, mul_one, mul_zero]

theorem Merged.heights_eq {w'' w : Word} (h : Merged w'' w) (k : ℝ) :
    w''.heights k = w.heights k := by
  funext x
  have hL : ∑ i ∈ Finset.univ.filter (fun i => x < w''.xL i), w''.ρL i =
      ∑ i ∈ Finset.univ.filter (fun i => x < w.xL i), w.ρL i := by
    rw [sum_filter_moment w''.ρL w''.xL (fun z => x < z),
      sum_filter_moment w.ρL w.xL (fun z => x < z)]
    exact h.momL fun z => if x < z then 1 else 0
  have hR : ∑ i ∈ Finset.univ.filter (fun i => w''.xR i ≤ x), w''.ρR i =
      ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i := by
    rw [sum_filter_moment w''.ρR w''.xR (fun z => z ≤ x),
      sum_filter_moment w.ρR w.xR (fun z => z ≤ x)]
    exact h.momR fun z => if z ≤ x then 1 else 0
  unfold Word.heights forceBoundaryData
  rw [hL, hR]

theorem Merged.ready_iff {w'' w : Word} (h : Merged w'' w) : w''.ready ↔ w.ready := by
  have hL : ∑ i ∈ Finset.univ.filter (fun i => w''.xL i = 0), w''.ρL i =
      ∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i := by
    rw [sum_filter_moment w''.ρL w''.xL (fun z => z = 0),
      sum_filter_moment w.ρL w.xL (fun z => z = 0)]
    exact h.momL fun z => if z = 0 then 1 else 0
  have hR : ∑ i ∈ Finset.univ.filter (fun i => w''.xR i = 0), w''.ρR i =
      ∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i := by
    rw [sum_filter_moment w''.ρR w''.xR (fun z => z = 0),
      sum_filter_moment w.ρR w.xR (fun z => z = 0)]
    exact h.momR fun z => if z = 0 then 1 else 0
  unfold Word.ready ForceWord.ThresholdCondition
  rw [hL, hR]
  exact and_congr_left' ⟨fun _ => h.coarse, fun _ => h.fine⟩

theorem cum_left (w : Word) (r : ℝ) :
    w.cum Side.left r = ∑ i, w.ρL i * (if |w.xL i| ≤ r then 1 else 0) := by
  change (∑ i : Fin w.left.length, if |w.xL i| ≤ r then w.ρL i else 0) = _
  exact Finset.sum_congr rfl fun i _ => by rw [mul_ite, mul_one, mul_zero]

theorem cum_right (w : Word) (r : ℝ) :
    w.cum Side.right r = ∑ i, w.ρR i * (if |w.xR i| ≤ r then 1 else 0) := by
  change (∑ i : Fin w.right.length, if |w.xR i| ≤ r then w.ρR i else 0) = _
  exact Finset.sum_congr rfl fun i _ => by rw [mul_ite, mul_one, mul_zero]

theorem Merged.cum_eq {w'' w : Word} (h : Merged w'' w) (s : Side) (r : ℝ) :
    w''.cum s r = w.cum s r := by
  cases s
  · rw [cum_left, cum_left]
    exact h.momL fun z => if |z| ≤ r then 1 else 0
  · rw [cum_right, cum_right]
    exact h.momR fun z => if |z| ≤ r then 1 else 0

theorem Merged.passWordOK {w'' w : Word} (h : Merged w'' w) {k : ℝ} {s : Side}
    (hw : N7_3Base.PassWordOK k s w'') : N7_3Base.PassWordOK k s w :=
  ⟨h.coarse, fun r hr => by rw [← h.cum_eq]; exact hw.2 r hr⟩

theorem jumpSet_of_subset {H : ℝ → ℝ} {J J' : Finset ℝ} (hv : IsPiecewiseConstantBoundaryData H J)
    (hs : J ⊆ J') :
    PiecewiseConstantBoundaryData.jumpSet H J' = PiecewiseConstantBoundaryData.jumpSet H J := by
  ext y
  simp only [PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter]
  constructor
  · rintro ⟨-, h2⟩
    refine ⟨?_, h2⟩
    by_contra hy
    apply h2
    have ht : ∀ l : Filter ℝ, l ≤ 𝓝 y → Tendsto H l (𝓝 (H y)) := fun l hl =>
      tendsto_const_nhds.congr' (((hv y hy).filter_mono hl).mono fun z hz => hz.symm)
    rw [PiecewiseConstantBoundaryData.leftLim, PiecewiseConstantBoundaryData.rightLim,
      (ht _ nhdsWithin_le_nhds).limUnder_eq, (ht _ nhdsWithin_le_nhds).limUnder_eq]
  · exact fun ⟨h1, h2⟩ => ⟨hs h1, h2⟩

/-- The flow line word written in terms of the set of actual jumps. -/
def wordAux (k : ℝ) (H : ℝ → ℝ) (x θ : ℝ) (S : Finset ℝ) : Word :=
  ⟨List.ofFn fun i : Fin ((S.filter (· < x)).card + 1) =>
    ((Fin.cons 0 fun i => (S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i) - x :
        Fin ((S.filter (· < x)).card + 1) → ℝ) i,
     (Fin.cons
        (-(PiecewiseConstantBoundaryData.leftLim H x + θ * QuantumZipper.chiC k) /
          sleLambda k - 1)
        (fun i => (PiecewiseConstantBoundaryData.rightLim H
              ((S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i)) -
            PiecewiseConstantBoundaryData.leftLim H
              ((S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i))) / sleLambda k) :
        Fin ((S.filter (· < x)).card + 1) → ℝ) i),
   List.ofFn fun i : Fin ((S.filter (x < ·)).card + 1) =>
    ((Fin.cons 0 fun i => (S.filter (x < ·)).orderEmbOfFin rfl i - x :
        Fin ((S.filter (x < ·)).card + 1) → ℝ) i,
     (Fin.cons
        ((PiecewiseConstantBoundaryData.rightLim H x + θ * QuantumZipper.chiC k) /
          sleLambda k - 1)
        (fun i => (PiecewiseConstantBoundaryData.rightLim H
              ((S.filter (x < ·)).orderEmbOfFin rfl i) -
            PiecewiseConstantBoundaryData.leftLim H
              ((S.filter (x < ·)).orderEmbOfFin rfl i)) / sleLambda k) :
        Fin ((S.filter (x < ·)).card + 1) → ℝ) i)⟩

theorem word_eq_wordAux (k : ℝ) (H : ℝ → ℝ) (J : Finset ℝ) (x θ : ℝ) :
    Steps.word ⟨H, J⟩ k x θ =
      wordAux k H x θ (PiecewiseConstantBoundaryData.jumpSet H J) := rfl

theorem word_of_jumpSet {H : ℝ → ℝ} {J J' : Finset ℝ} (k x θ : ℝ)
    (hj : PiecewiseConstantBoundaryData.jumpSet H J' =
      PiecewiseConstantBoundaryData.jumpSet H J) :
    Steps.word ⟨H, J'⟩ k x θ = Steps.word ⟨H, J⟩ k x θ := by
  rw [word_eq_wordAux, word_eq_wordAux, hj]

theorem Merged.marks_subset {w'' w : Word} (h : Merged w'' w) :
    N7_1H.marksF w ⊆ N7_1H.marksF w'' := by
  intro y hy
  unfold N7_1H.marksF at hy ⊢
  simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map] at hy ⊢
  rcases hy with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hp
    obtain ⟨i, hi⟩ := h.repL j
    refine Or.inr (Or.inl ⟨_, List.get_mem w''.left i, ?_⟩)
    rw [← hj]
    exact hi
  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hp
    obtain ⟨i, hi⟩ := h.repR j
    refine Or.inr (Or.inr ⟨_, List.get_mem w''.right i, ?_⟩)
    rw [← hj]
    exact hi

theorem Merged.root_eq {w'' w : Word} (h : Merged w'' w) (k x : ℝ) :
    N42_1RootCode.root k w'' x = N42_1RootCode.root k w x := by
  rw [N42_1RootCode.root_eq_steps h.fine, N42_1RootCode.root_eq_steps h.coarse]
  unfold N7_1H.stepsOf
  rw [h.heights_eq]
  exact word_of_jumpSet k x 0
    (jumpSet_of_subset (N7_1H.stepsOf_valid k w) h.marks_subset)

/-! ### Forgetting repeated force coordinates -/

def mergeV (n m : ℕ) (repL : Fin n → ℕ) (repR : Fin m → ℕ) (V : Side → ℕ → ℝ≥0 → ℝ) :
    Side → ℕ → ℝ≥0 → ℝ
  | .left, i => if h : i < n then V .left (repL ⟨i, h⟩) else fun _ => 0
  | .right, i => if h : i < m then V .right (repR ⟨i, h⟩) else fun _ => 0

/-- The stage of the coarse word read off a stage of the fine word. -/
def mergeStage {w'' w : Word} (repL : Fin w.left.length → Fin w''.left.length)
    (repR : Fin w.right.length → Fin w''.right.length) (a : Stage) : Stage :=
  { a with
    V := mergeV w.left.length w.right.length (fun i => (repL i).val) (fun j => (repR j).val) a.V }

theorem mergeStage_V {w'' w : Word} (repL : Fin w.left.length → Fin w''.left.length)
    (repR : Fin w.right.length → Fin w''.right.length) (a : Stage) :
    (mergeStage repL repR a).V = mergeV w.left.length w.right.length
      (fun i => (repL i).val) (fun j => (repR j).val) a.V := rfl

section
variable {w'' w : Word} {repL : Fin w.left.length → Fin w''.left.length}
  {repR : Fin w.right.length → Fin w''.right.length}

theorem merge_left (a : Stage) (i : Fin w.left.length) :
    (mergeStage repL repR a).toDrive.left w i = a.toDrive.left w'' (repL i) := by
  unfold Drive.left
  rw [mergeStage_V]
  simp only [mergeV, dif_pos i.2]

theorem merge_right (a : Stage) (j : Fin w.right.length) :
    (mergeStage repL repR a).toDrive.right w j = a.toDrive.right w'' (repR j) := by
  unfold Drive.right
  rw [mergeStage_V]
  simp only [mergeV, dif_pos j.2]

theorem merge_frozen {a : Stage} (ha : a.toDrive.frozen w'') :
    (mergeStage repL repR a).toDrive.frozen w := by
  obtain ⟨hW, hV, -, hc⟩ := ha
  refine ⟨hW, ?_, ?_, ?_⟩
  · intro s i
    rw [mergeStage_V]
    cases s <;> simp only [mergeV] <;> split <;> first | exact hV _ _ | exact continuous_const
  · intro s i hi
    rw [mergeStage_V]
    cases s
    · exact dif_neg (not_lt.2 hi)
    · exact dif_neg (not_lt.2 hi)
  · intro t ht
    refine ⟨(hc t ht).1, fun s i => ?_⟩
    change (mergeStage repL repR a).V s i t = (mergeStage repL repR a).V s i a.life.toNNReal
    rw [mergeStage_V]
    cases s <;> simp only [mergeV] <;> split <;> first | exact (hc t ht).2 _ _ | rfl

end

/-- **The stage law of the coarse word** is the image of that of the fine word. -/
theorem merge_stageLaw {k : ℝ} (hk : 0 < k) {w'' w : Word} (h : Merged w'' w)
    (repL : Fin w.left.length → Fin w''.left.length)
    (repR : Fin w.right.length → Fin w''.right.length)
    (hxL : ∀ j, w''.xL (repL j) = w.xL j) (hxR : ∀ j, w''.xR (repR j) = w.xR j) :
    ∃ (e : Experiment) (X : e.space → Stage), Measurable X ∧ stageLaw k w'' = e.law.map X ∧
      AEMeasurable (fun ω => mergeStage repL repR (X ω)) e.law ∧
      stageLaw k w = e.law.map (fun ω => mergeStage repL repR (X ω)) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩, -, hlaw⟩ :
      IsStageLaw k w'' (stageLaw k w'') :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk h.fine)
  set Y : e.space → Stage := fun ω => mergeStage repL repR (X ω) with hYdef
  have hYL : ∀ ω i, (Y ω).toDrive.left w i = (X ω).toDrive.left w'' (repL i) :=
    fun ω i => merge_left _ i
  have hYR : ∀ ω j, (Y ω).toDrive.right w j = (X ω).toDrive.right w'' (repR j) :=
    fun ω j => merge_right _ j
  have hEY : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR e.law F
      (fun t ω => (Y ω).W t) (fun i t ω => (Y ω).toDrive.left w i t)
      (fun j t ω => (Y ω).toDrive.right w j t) B (fun ω => (Y ω).life) := by
    simp only [hYL, hYR]
    refine ⟨hE.1, hE.2.1, fun i => hE.2.2.1 (repL i), fun j => hE.2.2.2.1 (repR j),
      hE.2.2.2.2.mono fun ω hp => ?_⟩
    exact path_merge repL repR hxL hxR h.momL h.momR h.fine h.coarse hp
  have hD : Measurable fun ω => (X ω).toDrive := N2_3.measurable_toDrive.comp hXm
  have hkd : IsMeasurableKilledDriving (fun t ω => (Y ω).W t)
      (fun i t ω => (Y ω).toDrive.left w i t) (fun j t ω => (Y ω).toDrive.right w j t)
      (fun ω => (Y ω).life) := by
    simp only [hYL, hYR]
    intro r A hA
    have h1 : MeasurableSet {ω | (r : ℝ≥0∞) < (X ω).life} :=
      measurableSet_lt measurable_const (N2_3.measurable_drive_life.comp hD)
    have h2 : Measurable fun ω => ((X ω).W r,
        (fun i => (X ω).toDrive.left w'' (repL i) r),
        fun j => (X ω).toDrive.right w'' (repR j) r) :=
      ((N2_3.measurable_drive_W_at r).comp hD).prodMk
        ((measurable_pi_iff.2 fun i => (N2_3.measurable_drive_V_at _ _ r).comp hD).prodMk
          (measurable_pi_iff.2 fun j => (N2_3.measurable_drive_V_at _ _ r).comp hD))
    exact h1.inter (h2 hA)
  have hH : Measurable fun ω => N2_3.stageHist w (Y ω) :=
    LawUnique.measurable_killedHistory hkd
  have hreg : ∀ᵐ ω ∂e.law, N2_3.stageOfHist w (N2_3.stageHist w (Y ω)) = Y ω := by
    filter_upwards [hae, hE.2.2.2.2] with ω hω hp
    refine N2_3.stageOfHist_stageHist ⟨merge_frozen hω.1, hω.2, hp.1, fun i => ?_, fun j => ?_⟩
    · rw [hYL]; exact (hp.2.1 _).trans (hxL i)
    · rw [hYR]; exact (hp.2.2.1 _).trans (hxR j)
  have hYm : AEMeasurable Y e.law :=
    (N2_3.measurable_stageOfHist.comp hH).aemeasurable.congr hreg
  refine ⟨e, X, hXm, hlaw.symm, hYm, ?_⟩
  obtain ⟨e₂, X₂, F₂, B₂, hP₂, hX₂, hE₂, hlaw₂⟩ := N2_3.isStageLaw_eq_map (k := k) (w := w)
    (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk h.coarse) :
      IsStageLaw k w (stageLaw k w))
  have heq : e.law.map (fun ω => N2_3.stageHist w (Y ω)) =
      e₂.law.map (fun ω => N2_3.stageHist w (X₂ ω)) :=
    LawUnique.map_killedHistory_eq
      (Sec4.killedStateLawUnique_of_isOrderedForceWord hk w.ρL w.ρR h.coarse) hEY hkd hE₂
      (N2_3.isMeasurableKilledDriving_of (N2_3.measurable_toDrive.comp hX₂))
  refine hlaw₂.trans ?_
  rw [← heq, Measure.map_map N2_3.measurable_stageOfHist hH]
  exact Measure.map_congr hreg

/-! ### The words after one fire -/

theorem sum_word_ofFn {n : ℕ} (g : Fin n → ℝ × ℝ) (F : ℝ → ℝ) :
    ∑ i : Fin (List.ofFn g).length, ((List.ofFn g).get i).2 * F ((List.ofFn g).get i).1 =
      ∑ i, (g i).2 * F (g i).1 := by
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem (List.ofFn g) (fun p => p.2 * F p.1), List.map_ofFn,
    List.sum_ofFn]
  rfl

theorem length_reword_left (a : Stage) (w : Word) (t : ℝ≥0) :
    (a.reword w t).left.length = w.left.length := by simp [Stage.reword]

theorem length_reword_right (a : Stage) (w : Word) (t : ℝ≥0) :
    (a.reword w t).right.length = w.right.length := by simp [Stage.reword]

theorem xL_reword (a : Stage) (w : Word) (t : ℝ≥0) (m : Fin (a.reword w t).left.length) :
    (a.reword w t).xL m =
      a.toDrive.left w (m.cast (length_reword_left a w t)) t - a.W t := by
  exact congrArg Prod.fst (List.get_ofFn _ m)

theorem xR_reword (a : Stage) (w : Word) (t : ℝ≥0) (m : Fin (a.reword w t).right.length) :
    (a.reword w t).xR m =
      a.toDrive.right w (m.cast (length_reword_right a w t)) t - a.W t := by
  exact congrArg Prod.fst (List.get_ofFn _ m)

theorem merged_reword {w'' w : Word} (h : Merged w'' w)
    (repL : Fin w.left.length → Fin w''.left.length)
    (repR : Fin w.right.length → Fin w''.right.length)
    (hxL : ∀ j, w''.xL (repL j) = w.xL j) (hxR : ∀ j, w''.xR (repR j) = w.xR j)
    (a : Stage) (t : ℝ≥0)
    (hpL : ∀ i j, w''.xL i = w''.xL j → a.toDrive.left w'' i t = a.toDrive.left w'' j t)
    (hpR : ∀ i j, w''.xR i = w''.xR j → a.toDrive.right w'' i t = a.toDrive.right w'' j t)
    (hfine : (a.reword w'' t).ordered) :
    Merged (a.reword w'' t) ((mergeStage repL repR a).reword w t) := by
  set b := mergeStage repL repR a with hb
  have hbW : b.W = a.W := rfl
  have hfL : ∀ i : Fin w''.left.length, ∃ m : Fin (a.reword w'' t).left.length,
      m.val = i.val ∧ (a.reword w'' t).xL m = a.toDrive.left w'' i t - a.W t :=
    fun i => ⟨i.cast (length_reword_left a w'' t).symm, rfl, by rw [xL_reword]; rfl⟩
  have hfR : ∀ i : Fin w''.right.length, ∃ m : Fin (a.reword w'' t).right.length,
      m.val = i.val ∧ (a.reword w'' t).xR m = a.toDrive.right w'' i t - a.W t :=
    fun i => ⟨i.cast (length_reword_right a w'' t).symm, rfl, by rw [xR_reword]; rfl⟩
  have hcL : ∀ m : Fin (b.reword w t).left.length, (b.reword w t).xL m =
      a.toDrive.left w'' (repL (m.cast (length_reword_left b w t))) t - a.W t := by
    intro m
    rw [xL_reword]
    exact congrArg (· - a.W t) (congrFun (merge_left (repL := repL) (repR := repR) a _) t)
  have hcR : ∀ m : Fin (b.reword w t).right.length, (b.reword w t).xR m =
      a.toDrive.right w'' (repR (m.cast (length_reword_right b w t))) t - a.W t := by
    intro m
    rw [xR_reword]
    exact congrArg (· - a.W t) (congrFun (merge_right (repL := repL) (repR := repR) a _) t)
  have hcoarse : (b.reword w t).ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m m' hmm
      rw [hcL, hcL]
      set j := m.cast (length_reword_left b w t) with hj
      set j' := m'.cast (length_reword_left b w t) with hj'
      have hjj : j ≤ j' := hmm
      rcases (h.coarse.1 hjj).eq_or_lt with he | hlt
      · rw [hpL (repL j') (repL j) (by rw [hxL, hxL]; exact he)]
      · have hr : repL j ≤ repL j' := by
          by_contra hc
          have := h.fine.1 (le_of_lt (not_le.1 hc))
          rw [hxL, hxL] at this
          exact absurd this (not_le.2 hlt)
        obtain ⟨p, hp, hpx⟩ := hfL (repL j)
        obtain ⟨q, hq, hqx⟩ := hfL (repL j')
        rw [← hpx, ← hqx]
        exact hfine.1 (show p ≤ q by rw [Fin.le_def, hp, hq]; exact hr)
    · intro m
      rw [hcL]
      obtain ⟨p, -, hpx⟩ := hfL (repL (m.cast (length_reword_left b w t)))
      rw [← hpx]
      exact hfine.2.1 p
    · intro m m' hmm
      rw [hcR, hcR]
      set j := m.cast (length_reword_right b w t) with hj
      set j' := m'.cast (length_reword_right b w t) with hj'
      have hjj : j ≤ j' := hmm
      rcases (h.coarse.2.2.1 hjj).eq_or_lt with he | hlt
      · rw [hpR (repR j) (repR j') (by rw [hxR, hxR]; exact he)]
      · have hr : repR j ≤ repR j' := by
          by_contra hc
          have := h.fine.2.2.1 (le_of_lt (not_le.1 hc))
          rw [hxR, hxR] at this
          exact absurd this (not_le.2 hlt)
        obtain ⟨p, hp, hpx⟩ := hfR (repR j)
        obtain ⟨q, hq, hqx⟩ := hfR (repR j')
        rw [← hpx, ← hqx]
        exact hfine.2.2.1 (show p ≤ q by rw [Fin.le_def, hp, hq]; exact hr)
    · intro m
      rw [hcR]
      obtain ⟨p, -, hpx⟩ := hfR (repR (m.cast (length_reword_right b w t)))
      rw [← hpx]
      exact hfine.2.2.2 p
  refine ⟨hfine, hcoarse, fun m => ?_, fun m => ?_, fun F => ?_, fun F => ?_⟩
  · obtain ⟨p, -, hpx⟩ := hfL (repL (m.cast (length_reword_left b w t)))
    exact ⟨p, by rw [hpx, hcL]⟩
  · obtain ⟨p, -, hpx⟩ := hfR (repR (m.cast (length_reword_right b w t)))
    exact ⟨p, by rw [hpx, hcR]⟩
  · have h1 : ∑ i, (a.reword w'' t).ρL i * F ((a.reword w'' t).xL i) =
        ∑ i, w''.ρL i * F (a.toDrive.left w'' i t - a.W t) :=
      (sum_word_ofFn (fun i => (a.toDrive.left w'' i t - a.W t, w''.ρL i)) F)
    have h2 : ∑ i, (b.reword w t).ρL i * F ((b.reword w t).xL i) =
        ∑ i, w.ρL i * F (b.toDrive.left w i t - b.W t) :=
      (sum_word_ofFn (fun i => (b.toDrive.left w i t - b.W t, w.ρL i)) F)
    rw [h1, h2]
    have h3 := regroup (x := w''.xL) (y := w.xL) (ρ := w''.ρL) (σ := w.ρL) repL hxL h.momL
      (fun i => a.toDrive.left w'' i t) hpL (fun z => F (z - a.W t))
    rw [h3]
    exact Finset.sum_congr rfl fun i _ => by rw [hb, merge_left]; rfl
  · have h1 : ∑ i, (a.reword w'' t).ρR i * F ((a.reword w'' t).xR i) =
        ∑ i, w''.ρR i * F (a.toDrive.right w'' i t - a.W t) :=
      (sum_word_ofFn (fun i => (a.toDrive.right w'' i t - a.W t, w''.ρR i)) F)
    have h2 : ∑ i, (b.reword w t).ρR i * F ((b.reword w t).xR i) =
        ∑ i, w.ρR i * F (b.toDrive.right w i t - b.W t) :=
      (sum_word_ofFn (fun i => (b.toDrive.right w i t - b.W t, w.ρR i)) F)
    rw [h1, h2]
    have h3 := regroup (x := w''.xR) (y := w.xR) (ρ := w''.ρR) (σ := w.ρR) repR hxR h.momR
      (fun i => a.toDrive.right w'' i t) hpR (fun z => F (z - a.W t))
    rw [h3]
    exact Finset.sum_congr rfl fun i _ => by rw [hb, merge_right]; rfl

end IGBlueprint.Lib.N8_4
