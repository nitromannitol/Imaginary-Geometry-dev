import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.N8_2DropZero
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N7_1Heights
import InteractingSLE.Spec.Supplement.GW1Base

/-! # A mark of weight zero does not change the arc of a pass

The arc of the pass of a word and the arc of the pass of the word with one head mark of weight zero
removed on each side agree for almost every field of the word, provided that on the side of the pass
the removed mark sits at `0`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode connectX)
open IGBlueprint.Lib.N7_3Base (PassWordOK sepSiteCount)
open IGBlueprint.Lib.N8_2PassPrem (codedArc)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

/-- The word with the first `δ s` marks of each side removed. -/
def dropW (δ : Side → ℕ) (w : Word) : Word := ⟨w.left.drop (δ .left), w.right.drop (δ .right)⟩

theorem atSide_dropW (δ : Side → ℕ) (w : Word) (s : Side) :
    (dropW δ w).atSide s = (w.atSide s).drop (δ s) := by cases s <;> rfl

private theorem measurable_list_drop {α : Type} [MeasurableSpace α] (d : ℕ) :
    Measurable fun l : List α => l.drop d := by
  have hobs : Measurable fun l : List α => fun i : ℕ => l[i]? := comap_measurable _
  refine measurable_comap_iff.2 ?_
  change Measurable fun l : List α => fun i : ℕ => (l.drop d)[i]?
  refine Measurable.of_eval fun i => ?_
  have e : (fun l : List α => (l.drop d)[i]?) = fun l : List α => l[d + i]? :=
    funext fun l => List.getElem?_drop
  rw [e]
  exact (measurable_pi_apply (d + i)).comp hobs

theorem measurable_dropW (δ : Side → ℕ) : Measurable (dropW δ) := by
  have hobs : Measurable fun w : Word => (w.left, w.right) := comap_measurable _
  refine measurable_comap_iff.2 ?_
  change Measurable fun w : Word => (w.left.drop (δ .left), w.right.drop (δ .right))
  exact ((measurable_list_drop _).comp hobs.fst).prodMk ((measurable_list_drop _).comp hobs.snd)

/-- On each side the first `δ s` marks exist and have weight zero. -/
def ZeroHead (δ : Side → ℕ) (w : Word) : Prop :=
  ∀ s, δ s ≤ (w.atSide s).length ∧ ∀ p ∈ (w.atSide s).take (δ s), p.2 = 0

theorem headDrop_dropW {δ : Side → ℕ} (hδ : ∀ s, δ s ≤ 1) {w : Word} (h : ZeroHead δ w) :
    HeadDrop δ w (dropW δ w) := by
  refine ⟨hδ, atSide_dropW δ w, fun s => ?_, fun s => (h s).2⟩
  rw [atSide_dropW, List.length_drop]
  have := (h s).1
  omega

theorem ordered_dropW (δ : Side → ℕ) {w : Word} (hw : w.ordered) : (dropW δ w).ordered := by
  have hL : ∀ i : Fin (dropW δ w).left.length, ∃ j : Fin w.left.length,
      j.val = δ .left + i.val ∧ (dropW δ w).xL i = w.xL j := by
    intro i
    have hi : i.val < (w.left.drop (δ .left)).length := i.isLt
    have hlt : δ .left + i.val < w.left.length := by
      rw [List.length_drop] at hi; omega
    refine ⟨⟨_, hlt⟩, rfl, ?_⟩
    change ((w.left.drop (δ .left))[i.val]'hi).1 = (w.left[δ .left + i.val]'hlt).1
    rw [List.getElem_drop]
  have hR : ∀ i : Fin (dropW δ w).right.length, ∃ j : Fin w.right.length,
      j.val = δ .right + i.val ∧ (dropW δ w).xR i = w.xR j := by
    intro i
    have hi : i.val < (w.right.drop (δ .right)).length := i.isLt
    have hlt : δ .right + i.val < w.right.length := by
      rw [List.length_drop] at hi; omega
    refine ⟨⟨_, hlt⟩, rfl, ?_⟩
    change ((w.right.drop (δ .right))[i.val]'hi).1 = (w.right[δ .right + i.val]'hlt).1
    rw [List.getElem_drop]
  obtain ⟨hLa, hL0, hRm, hR0⟩ := hw
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨i', hi', ei⟩ := hL i
    obtain ⟨j', hj', ej⟩ := hL j
    rw [ei, ej]
    have h : i.val ≤ j.val := hij
    exact hLa (show i'.val ≤ j'.val by omega)
  · obtain ⟨i', -, ei⟩ := hL i
    rw [ei]; exact hL0 i'
  · obtain ⟨i', hi', ei⟩ := hR i
    obtain ⟨j', hj', ej⟩ := hR j
    rw [ei, ej]
    have h : i.val ≤ j.val := hij
    exact hRm (show i'.val ≤ j'.val by omega)
  · obtain ⟨i', -, ei⟩ := hR i
    rw [ei]; exact hR0 i'

theorem passWordOK_dropW {k : ℝ} {s : Side} {δ : Side → ℕ} (hδ : ∀ s, δ s ≤ 1) {w : Word}
    (h : ZeroHead δ w) (hw : PassWordOK k s w) : PassWordOK k s (dropW δ w) :=
  ⟨ordered_dropW δ hw.1, fun r hr => by
    rw [← (headDrop_dropW hδ h).cum s.opp r]; exact hw.2 r hr⟩

private theorem filter_sum_eq_cum (w : Word) (s : Side) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (w.atSide s).length => ((w.atSide s).get i).1 = 0),
      ((w.atSide s).get i).2) = w.cum s 0 := by
  rw [Finset.sum_filter]
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => by simp only [abs_nonpos_iff]

theorem threshold_iff_cum (w : Word) :
    InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR ↔
      w.cum .left 0 ≤ -2 ∨ w.cum .right 0 ≤ -2 := by
  rw [← filter_sum_eq_cum w .left, ← filter_sum_eq_cum w .right]
  exact Iff.rfl

theorem ready_dropW_iff {δ : Side → ℕ} (hδ : ∀ s, δ s ≤ 1) {w : Word} (h : ZeroHead δ w)
    (hw : w.ordered) : (dropW δ w).ready ↔ w.ready := by
  unfold Word.ready
  rw [threshold_iff_cum, threshold_iff_cum, ← (headDrop_dropW hδ h).cum .left 0,
    ← (headDrop_dropW hδ h).cum .right 0]
  exact and_congr_left' (iff_of_true (ordered_dropW δ hw) hw)

/-- At the end of an active step the removed mark on the side of the pass sits at `0`. -/
theorem head_zero_of_not_ready {k : ℝ} (hk : ordinary k) {s : Side} {δ : Side → ℕ}
    (hδ : ∀ s, δ s ≤ 1) {v : Word} (hv : PassWordOK k s v) (hr : ¬ v.ready) :
    ∀ p ∈ (v.atSide s).take (δ s), p.1 = 0 := by
  intro p hp
  have hthr : InteractingSLE.ForceWord.ThresholdCondition v.ρL v.ρR 0 v.xL v.xR := by
    by_contra h
    exact hr ⟨hv.1, h⟩
  have hopp : -2 < v.cum s.opp 0 := by
    have h1 := hv.2 0 le_rfl
    have h2 : (-2 : ℝ) < avoid k := by
      unfold avoid; linarith [hk.1]
    exact h2.trans_le h1
  have hs : v.cum s 0 ≤ -2 := by
    rcases (threshold_iff_cum v).1 hthr with h | h <;> cases s <;> simp only [Side.opp] at hopp <;>
      first
        | exact h
        | exact absurd h (not_le.2 hopp)
  have hex : ∃ i : Fin (v.atSide s).length, ((v.atSide s).get i).1 = 0 := by
    by_contra h
    push Not at h
    have h0 : v.cum s 0 = 0 := by
      rw [← filter_sum_eq_cum, Finset.sum_filter]
      exact Finset.sum_eq_zero fun i _ => if_neg (h i)
    linarith
  obtain ⟨i, hi⟩ := hex
  have h0 : 0 < (v.atSide s).length := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hp0 : p = (v.atSide s)[0] := by
    have h1 : p ∈ (v.atSide s).take 1 := by
      have e : (v.atSide s).take (δ s) = ((v.atSide s).take 1).take (δ s) := by
        rw [List.take_take, min_eq_left (hδ s)]
      rw [e] at hp
      exact List.mem_of_mem_take hp
    rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at h1
    simpa using h1
  obtain ⟨hLa, hL0, hRm, hR0⟩ := hv.1
  rw [hp0]
  cases s with
  | left =>
    have h1 : v.xL i ≤ v.xL ⟨0, h0⟩ := hLa (show (0 : ℕ) ≤ i.val from Nat.zero_le _)
    have h2 := hL0 ⟨0, h0⟩
    have h3 : v.xL i = 0 := hi
    change v.xL ⟨0, h0⟩ = 0
    linarith
  | right =>
    have h1 : v.xR ⟨0, h0⟩ ≤ v.xR i := hRm (show (0 : ℕ) ≤ i.val from Nat.zero_le _)
    have h2 := hR0 ⟨0, h0⟩
    have h3 : v.xR i = 0 := hi
    change v.xR ⟨0, h0⟩ = 0
    linarith

private theorem sites_dropW {δ : Side → ℕ} {s : Side} {w : Word}
    (h0 : ∀ p ∈ (w.atSide s).take (δ s), p.1 = 0) :
    (dropW δ w).sites s ∩ s.ray = w.sites s ∩ s.ray := by
  ext x
  constructor
  · rintro ⟨⟨b, hb⟩, hx⟩
    rw [atSide_dropW] at hb
    exact ⟨⟨b, List.mem_of_mem_drop hb⟩, hx⟩
  · rintro ⟨⟨b, hb⟩, hx⟩
    refine ⟨⟨b, ?_⟩, hx⟩
    rw [← List.take_append_drop (δ s) (w.atSide s), List.mem_append] at hb
    rcases hb with hb | hb
    · have h1 : x = 0 := h0 _ hb
      have h2 : 0 < s.sign * x := hx
      rw [h1, mul_zero] at h2
      exact absurd h2 (lt_irrefl _)
    · rwa [atSide_dropW]

private theorem marksF_dropW_subset (δ : Side → ℕ) (w : Word) :
    N7_1H.marksF (dropW δ w) ⊆ N7_1H.marksF w := by
  unfold N7_1H.marksF
  refine Finset.insert_subset_insert _ (Finset.union_subset_union ?_ ?_) <;>
  · intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx ⊢
    obtain ⟨p, hp, e⟩ := hx
    exact ⟨p, List.mem_of_mem_drop hp, e⟩

open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData in
/-- The flow line word written with the jump set as a free finite set. -/
private def wordOfJumps (b : ℝ → ℝ) (S : Finset ℝ) (k x θ : ℝ) : Word :=
  ⟨List.ofFn fun i : Fin ((S.filter (· < x)).card + 1) =>
    ((Fin.cons 0 fun i => (S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i) - x :
        Fin ((S.filter (· < x)).card + 1) → ℝ) i,
     (Fin.cons (-(leftLim b x + θ * QuantumZipper.chiC k) / sleLambda k - 1) fun i =>
        let y := (S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i)
        (rightLim b y - leftLim b y) / sleLambda k : Fin ((S.filter (· < x)).card + 1) → ℝ) i),
   List.ofFn fun i : Fin ((S.filter (x < ·)).card + 1) =>
    ((Fin.cons 0 fun i => (S.filter (x < ·)).orderEmbOfFin rfl i - x :
        Fin ((S.filter (x < ·)).card + 1) → ℝ) i,
     (Fin.cons ((rightLim b x + θ * QuantumZipper.chiC k) / sleLambda k - 1) fun i =>
        let y := (S.filter (x < ·)).orderEmbOfFin rfl i
        (rightLim b y - leftLim b y) / sleLambda k : Fin ((S.filter (x < ·)).card + 1) → ℝ) i)⟩

/-- The flow line word depends on the marks only through the jump set. -/
private theorem word_jumpSet_congr (b : ℝ → ℝ) {J J' : Finset ℝ}
    (h : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b J =
      InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b J') (k x θ : ℝ) :
    Steps.word ⟨b, J⟩ k x θ = Steps.word ⟨b, J'⟩ k x θ := by
  have key : ∀ I : Finset ℝ, Steps.word ⟨b, I⟩ k x θ =
      wordOfJumps b (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b I) k x θ :=
    fun _ => rfl
  rw [key J, key J', h]

private theorem root_dropW {δ : Side → ℕ} (hδ : ∀ s, δ s ≤ 1) {w : Word} (h : ZeroHead δ w)
    (hw : w.ordered) (k x : ℝ) :
    N42_1RootCode.root k (dropW δ w) x = N42_1RootCode.root k w x := by
  have hw' := ordered_dropW δ hw
  have hH : (dropW δ w).heights k = w.heights k :=
    (N14_1.heights_eq_of_cum hw hw' fun s r _ => (headDrop_dropW hδ h).cum s r).symm
  have hvalid : InteractingSLE.IsPiecewiseConstantBoundaryData (w.heights k)
      (N7_1H.marksF (dropW δ w)) := by
    rw [← hH]; exact N7_1H.stepsOf_valid k (dropW δ w)
  have hJ : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k)
        (N7_1H.marksF (dropW δ w)) =
      InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w) := by
    unfold InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
    ext y
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun hy => ⟨marksF_dropW_subset δ w hy.1, hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
    by_contra hn
    exact hy.2 (InteractingSLE.Theorem14.GW1.leftLim_eq_rightLim_of_notMem hvalid hn)
  rw [N42_1RootCode.root_eq_steps hw', N42_1RootCode.root_eq_steps hw]
  unfold N7_1H.stepsOf
  rw [hH]
  exact word_jumpSet_congr (w.heights k) hJ k x 0

private theorem rewordC_dropStage {δ : Side → ℕ} (hδ : ∀ s, δ s ≤ 1) {w : Word}
    (h : ZeroHead δ w) (a : Stage) (t : ℝ≥0) :
    N42_1WordReads.rewordC (dropStage δ (fun s => ((dropW δ w).atSide s).length) a) (dropW δ w) t =
      dropW δ (N42_1WordReads.rewordC a w t) := by
  generalize hc : (fun s => ((dropW δ w).atSide s).length) = c
  unfold N42_1WordReads.rewordC dropW
  congr 1
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < (w.left.drop (δ .left)).length := by simpa using h1
    have hV : (dropStage δ c a).V .left i = a.V .left (i + δ .left) :=
      if_pos (Or.inl (by subst hc; exact hi))
    rw [List.getElem_drop]
    simp only [List.getElem_ofFn]
    refine Prod.ext ?_ ?_
    · change _ - _ = _ - _
      try dsimp only
      rw [hV, add_comm (δ .left) i]
      rfl
    · change ((w.left.drop (δ .left))[i]'hi).2 = (w.left[δ .left + i]'_).2
      rw [List.getElem_drop]
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < (w.right.drop (δ .right)).length := by simpa using h1
    have hV : (dropStage δ c a).V .right i = a.V .right (i + δ .right) :=
      if_pos (Or.inl (by subst hc; exact hi))
    rw [List.getElem_drop]
    simp only [List.getElem_ofFn]
    refine Prod.ext ?_ ?_
    · change _ - _ = _ - _
      try dsimp only
      rw [hV, add_comm (δ .right) i]
      rfl
    · change ((w.right.drop (δ .right))[i]'hi).2 = (w.right[δ .right + i]'_).2
      rw [List.getElem_drop]

private theorem zeroHead_rewordC {δ : Side → ℕ} {w : Word} (h : ZeroHead δ w) (a : Stage)
    (t : ℝ≥0) : ZeroHead δ (N42_1WordReads.rewordC a w t) := by
  intro s
  have e : ((N42_1WordReads.rewordC a w t).atSide s).map Prod.snd =
      (w.atSide s).map Prod.snd := by
    cases s <;>
    · refine List.ext_getElem (by simp [N42_1WordReads.rewordC, Word.atSide, Side.select])
        fun i _ _ => ?_
      simp [N42_1WordReads.rewordC, Word.atSide, Side.select, Word.ρL, Word.ρR]
  have hlen : ((N42_1WordReads.rewordC a w t).atSide s).length = (w.atSide s).length := by
    simpa only [List.length_map] using congrArg List.length e
  refine ⟨hlen ▸ (h s).1, fun p hp => ?_⟩
  have h1 : p.2 ∈ ((w.atSide s).map Prod.snd).take (δ s) := by
    rw [← e, ← List.map_take]
    exact List.mem_map_of_mem hp
  rw [← List.map_take, List.mem_map] at h1
  obtain ⟨q, hq, hqp⟩ := h1
  rw [← hqp]
  exact (h s).2 q hq

/-- Words whose removed marks exist, have weight zero, and on the side `s` sit at `0`. -/
def headSet (δ : Side → ℕ) (s : Side) : Set Word :=
  {w | (∀ t, ∀ i < δ t, ∃ p, (w.atSide t)[i]? = some p ∧ p.2 = 0) ∧
    ∀ i < δ s, ∃ p, (w.atSide s)[i]? = some p ∧ p.1 = 0}

private theorem forall_take_iff {l : Marks} {d : ℕ} (hd : d ≤ 1) (P : ℝ × ℝ → Prop) :
    (d ≤ l.length ∧ ∀ p ∈ l.take d, P p) ↔ ∀ i < d, ∃ p, l[i]? = some p ∧ P p := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with rfl | rfl
  · simp
  · cases l with
    | nil => simp
    | cons a l =>
      refine ⟨fun h i hi => ?_, fun h => ?_⟩
      · have : i = 0 := by omega
        subst this
        exact ⟨a, rfl, h.2 a (by simp)⟩
      · obtain ⟨p, hp, hP⟩ := h 0 Nat.zero_lt_one
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        refine ⟨Nat.succ_le_succ (Nat.zero_le _), fun q hq => ?_⟩
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
        rw [hq, hp]; exact hP

private theorem mem_headSet {δ : Side → ℕ} (hδ : ∀ s, δ s ≤ 1) {s : Side} {w : Word} :
    w ∈ headSet δ s ↔ ZeroHead δ w ∧ ∀ p ∈ (w.atSide s).take (δ s), p.1 = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun t => (forall_take_iff (hδ t) _).2 (h1 t), ((forall_take_iff (hδ s) _).2 h2).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t => (forall_take_iff (hδ t) _).1 (h1 t),
      (forall_take_iff (hδ s) _).1 ⟨(h1 s).1, h2⟩⟩

private theorem measurableSet_headSet (δ : Side → ℕ) (s : Side) :
    MeasurableSet (headSet δ s) := by
  have hlist : ∀ t : Side, Measurable fun w : Word => w.atSide t := by
    intro t
    cases t
    · exact measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right)))
    · exact measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  have hget : ∀ (t : Side) (i : ℕ), Measurable fun w : Word => (w.atSide t)[i]? := by
    intro t i
    have hobs : Measurable fun l : Marks => fun i : ℕ => l[i]? := comap_measurable _
    exact (measurable_pi_apply i).comp (hobs.comp (hlist t))
  have key : ∀ (t : Side) (i : ℕ) (A : Set (ℝ × ℝ)), MeasurableSet A →
      MeasurableSet {w : Word | ∃ p, (w.atSide t)[i]? = some p ∧ p ∈ A} := by
    intro t i A hA
    have h1 : MeasurableSet (some '' A : Set (Option (ℝ × ℝ))) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)
    have e : {w : Word | ∃ p, (w.atSide t)[i]? = some p ∧ p ∈ A} =
        (fun w : Word => (w.atSide t)[i]?) ⁻¹' (some '' A) := by
      ext w
      exact ⟨fun ⟨p, hp, hA⟩ => ⟨p, hA, hp.symm⟩, fun ⟨p, hA, hp⟩ => ⟨p, hp.symm, hA⟩⟩
    rw [e]
    exact hget t i h1
  have e : headSet δ s =
      (⋂ t : Side, ⋂ i : ℕ, ⋂ _ : i < δ t,
        {w : Word | ∃ p, (w.atSide t)[i]? = some p ∧ p ∈ {q : ℝ × ℝ | q.2 = 0}}) ∩
      ⋂ i : ℕ, ⋂ _ : i < δ s,
        {w : Word | ∃ p, (w.atSide s)[i]? = some p ∧ p ∈ {q : ℝ × ℝ | q.1 = 0}} := by
    ext w
    simp only [headSet, mem_inter_iff, mem_iInter, mem_setOf_eq]
  rw [e]
  have hside : Countable Side :=
    ⟨⟨fun t => match t with | .left => 0 | .right => 1,
      fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      key t i _ (measurableSet_eq_fun measurable_snd measurable_const)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      key s i _ (measurableSet_eq_fun measurable_fst measurable_const)

/-- What holds almost surely for the coupled sample holds for the stage sampled from the field. -/
private theorem ae_pair {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) (hr : w.ready)
    {P : Stage × HField → Prop} (hP : ∀ᵐ p ∂coupled k w, P p) :
    ∀ᵐ h ∂w.field k, P (sampleStage (k, w, h), h) := by
  have hm : Measurable fun h : HField => (sampleStage (k, w, h), h) :=
    (N7_3Base.sampler_sampleStage.1.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have hs := N42_1Sampler.sampler_sampleStage.2 k hk w hr
  have hc : coupled k w = (w.field k).map fun h => (sampleStage (k, w, h), h) := by
    rw [← N37_3.coupled_snd hk.1 hw, Measure.map_map hm measurable_snd]
    conv_lhs => rw [← Measure.map_id (μ := coupled k w)]
    refine Measure.map_congr ?_
    filter_upwards [hs] with p hp
    exact Prod.ext hp.symm rfl
  rw [hc] at hP
  exact ae_of_ae_map hm.aemeasurable hP

private theorem iterate_done' (k : ℝ) (s : Side) (m : ℕ) (st : CodedCursor × HField)
    (h : st.1.2.2.1 = true) : (stepCode k s)^[m] st = st := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : stepCode k s st = st := by
      unfold stepCode
      simp only [h, if_true]
    rw [Function.iterate_succ_apply, h1, ih]

set_option maxHeartbeats 600000 in
private theorem arc_dropW {k : ℝ} (hk : ordinary k) {s : Side} {δ : Side → ℕ} (hδ : ∀ s, δ s ≤ 1)
    (N : ℕ) : ∀ w : Word, ZeroHead δ w → (∀ p ∈ (w.atSide s).take (δ s), p.1 = 0) →
      PassWordOK k s w → ∀ (F : C(K,Sph)) (q : Curve), ∀ᵐ h ∂w.field k,
        ((stepCode k s)^[N] ((F, w, false, q), h)).1.2.2.2 =
          ((stepCode k s)^[N] ((F, dropW δ w, false, q), h)).1.2.2.2 := by
  induction N with
  | zero => exact fun _ _ _ _ _ _ => Eventually.of_forall fun _ => rfl
  | succ N ih =>
    intro w hz h0 hw F q
    have hw' := passWordOK_dropW hδ hz hw
    have hrdy := ready_dropW_iff hδ hz hw.1
    by_cases hr : w.ready
    swap
    · refine Eventually.of_forall fun h => ?_
      have hr' : ¬ (dropW δ w).ready := fun hc => hr (hrdy.1 hc)
      have hsites := sites_dropW h0
      by_cases he : w.sites s ∩ s.ray = ∅
      · have e : ∀ v : Word, ¬ v.ready → v.sites s ∩ s.ray = ∅ →
            stepCode k s ((F, v, false, q), h) =
              ((F, v, true, q.join (mapCurve F (alongRay s))), h) := by
          intro v hv hs
          unfold stepCode
          simp only [hv, hs, Bool.false_eq_true, if_false, if_true]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e w hr he,
          e _ hr' (hsites.trans he), iterate_done' k s N _ rfl, iterate_done' k s N _ rfl]
      · have hc : connectX s (dropW δ w) = connectX s w := by
          unfold connectX
          rw [hsites]
        have he' : ¬ (dropW δ w).sites s ∩ s.ray = ∅ := by rwa [hsites]
        have e : stepCode k s ((F, dropW δ w, false, q), h) =
            stepCode k s ((F, w, false, q), h) := by
          unfold stepCode
          simp only [hr, hr', he, he', Bool.false_eq_true, if_false]
          rw [hc, root_dropW hδ hz hw.1]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
    · have hr' : (dropW δ w).ready := hrdy.2 hr
      set Φ : Stage → C(K,Sph) × Curve := fun a =>
        (compCode (F, N42_1StageChartCode.chartCode a a.life.toNNReal),
          q.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a)))) with hΦ
      have hΦm : Measurable Φ := by
        have ht : Measurable fun a : Stage => a.life.toNNReal :=
          ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
        refine Measurable.prodMk ?_ ?_
        · exact N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk
            (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)))
        · exact CurveMeas.measurable_join.comp (measurable_const.prodMk
            (N42_1RecordOperations.measurable_mapCurve.comp
              (measurable_const.prodMk PathMeasurable.measurable_path')))
      set S : Set (CodedCursor × HField) :=
        {x | x.1.2.1 ∈ headSet δ s →
          ((stepCode k s)^[N] x).1.2.2.2 =
            ((stepCode k s)^[N] ((x.1.1, dropW δ x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)).1.2.2.2} with hS
      have hSm : MeasurableSet S := by
        have hw1 : Measurable fun x : CodedCursor × HField => x.1.2.1 :=
          measurable_fst.comp (measurable_snd.comp measurable_fst)
        have hit := (N7_3Geometry.measurable_stepCode k s).iterate N
        have hpast : Measurable fun x : CodedCursor × HField => x.1.2.2.2 :=
          measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
        have h2 : Measurable fun x : CodedCursor × HField =>
            (((x.1.1, dropW δ x.1.2.1, x.1.2.2.1, x.1.2.2.2) : CodedCursor), x.2) :=
          ((measurable_fst.comp measurable_fst).prodMk (((measurable_dropW δ).comp hw1).prodMk
            ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
              hpast))).prodMk measurable_snd
        have heq : MeasurableSet {x : CodedCursor × HField |
            ((stepCode k s)^[N] x).1.2.2.2 =
              ((stepCode k s)^[N] ((x.1.1, dropW δ x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)).1.2.2.2} :=
          measurableSet_eq_fun (hpast.comp hit) (hpast.comp (hit.comp h2))
        have e : S = (Prod.fst ∘ fun x : CodedCursor × HField => (x.1.2.1, x)) ⁻¹' (headSet δ s)ᶜ ∪
            {x | ((stepCode k s)^[N] x).1.2.2.2 =
              ((stepCode k s)^[N] ((x.1.1, dropW δ x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)).1.2.2.2} := by
          ext x
          exact imp_iff_not_or
        rw [e]
        exact (hw1 (measurableSet_headSet δ s).compl).union heq
      have hA := ae_active hk hw hr (Φ := Φ) hΦm hSm (by
        intro h _ _ _ _ hok _ _ _
        by_cases hc : (sampleStage (k, w, h)).reword w
              (sampleStage (k, w, h)).life.toNNReal ∈ headSet δ s
        · obtain ⟨hz1, h01⟩ := (mem_headSet hδ).1 hc
          filter_upwards [ih _ hz1 h01 hok (Φ (sampleStage (k, w, h))).1
            (Φ (sampleStage (k, w, h))).2] with y hy
          exact fun _ => hy
        · exact Eventually.of_forall fun y h1 => absurd h1 hc)
      have hreg := ae_pair hk hw.1 hr (N7_3ActiveStep.ae_stage_regular_of_passWordOK hk hw hr)
      have hsd := ae_pair hk hw.1 hr
        ((sample_drop hk hr hr' (headDrop_dropW hδ hz)).mono fun p hp =>
          show sampleStage (k, dropW δ w, p.2) =
              dropStage δ (fun s => ((dropW δ w).atSide s).length) (sampleStage (k, w, p.2)) from by
            rw [hp.2, hp.1])
      filter_upwards [hA, hreg, hsd] with h hA hreg hsd
      obtain ⟨-, hW, -, hA⟩ := hA
      set a := sampleStage (k, w, h) with ha
      set t := a.life.toNNReal with ht
      set a' := dropStage δ (fun s => ((dropW δ w).atSide s).length) a with ha'
      by_cases htop : a.life = ⊤
      · have e : ∀ (v : Word), v.ready → (sampleStage (k, v, h)).life = ⊤ →
            stepCode k s ((F, v, false, q), h) = ((F, v, true,
              q.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, v, h)))))), h) := by
          intro v hv hvt
          unfold stepCode
          simp only [hv, hvt, Bool.false_eq_true, if_false, if_true]
        have htop' : (sampleStage (k, dropW δ w, h)).life = ⊤ := by rw [hsd]; exact htop
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e w hr htop,
          e _ hr' htop', iterate_done' k s N _ rfl, iterate_done' k s N _ rfl, hsd]
        rfl
      · have hlt : a.life < ⊤ := lt_top_iff_ne_top.2 htop
        have e : ∀ (v : Word), v.ready → (sampleStage (k, v, h)).life ≠ ⊤ →
            stepCode k s ((F, v, false, q), h) =
              ((compCode (F, N42_1StageChartCode.chartCode (sampleStage (k, v, h))
                    (sampleStage (k, v, h)).life.toNNReal),
                  N42_1WordReads.rewordC (sampleStage (k, v, h)) v
                    (sampleStage (k, v, h)).life.toNNReal, false,
                  q.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, v, h)))))),
                N62_4.activeCode k (sampleStage (k, v, h)) h
                  (sampleStage (k, v, h)).life.toNNReal) := by
          intro v hv hvt
          unfold stepCode
          simp only [hv, hvt, Bool.false_eq_true, if_false, if_true]
        have htop' : (sampleStage (k, dropW δ w, h)).life ≠ ⊤ := by rw [hsd]; exact htop
        have e' : stepCode k s ((F, dropW δ w, false, q), h) =
            (((Φ a).1, dropW δ (N42_1WordReads.rewordC a w t), false, (Φ a).2),
              N62_4.activeCode k a h t) := by
          rw [e _ hr' htop', hsd, ← rewordC_dropStage hδ hz a t]
          rfl
        have e0 : stepCode k s ((F, w, false, q), h) =
            (((Φ a).1, N42_1WordReads.rewordC a w t, false, (Φ a).2),
              N62_4.activeCode k a h t) := e w hr htop
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e0, e']
        have h9 := hreg.2.2.2.2.2.2.2.2.1 hlt
        have hrw : N42_1WordReads.rewordC a w t = a.reword w t :=
          N42_1WordReads.rewordC_eq hreg.2.1 t
        refine hA hlt ((mem_headSet hδ).2 ⟨zeroHead_rewordC hz a t, ?_⟩)
        change ∀ p ∈ ((N42_1WordReads.rewordC a w t).atSide s).take (δ s), p.1 = 0
        rw [hrw]
        exact head_zero_of_not_ready hk hδ h9.1 h9.2.2

/-- **A mark of weight zero can be dropped from the word of a pass** without changing its arc,
almost surely. -/
theorem codedArc_dropZero {k : ℝ} (hk : ordinary k) {s : Side} {w w' : Word} (h : DropZero s w w')
    (hw : PassWordOK k s w) (N : ℕ) :
    ∀ᵐ x ∂w.field k, codedArc k s w N x = codedArc k s w' N x := by
  obtain ⟨δ, hd⟩ := h.headDrop
  have e : w' = dropW δ w := by
    have hL := hd.drop .left
    have hR := hd.drop .right
    cases w'
    simp only [dropW, Word.mk.injEq]
    exact ⟨hL, hR⟩
  have hz : ZeroHead δ w := fun t => ⟨by have := hd.len t; omega, hd.zero t⟩
  have h0 : ∀ p ∈ (w.atSide s).take (δ s), p.1 = 0 := by
    intro p hp
    rcases h.1 with h1 | h1
    · have h2 := hd.len s
      rw [h1] at h2
      have h3 : δ s = 0 := by omega
      rw [h3, List.take_zero] at hp
      exact absurd hp (List.not_mem_nil)
    · have h2 := hd.len s
      rw [h1, List.length_cons] at h2
      have h3 : δ s = 1 := by omega
      rw [h3, h1] at hp
      simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hp
      rw [hp]
  have key := arc_dropW hk hd.le_one N w hz h0 hw idCode (Curve.const (pt 0))
  filter_upwards [key] with x hx
  rw [e]
  exact hx

end IGBlueprint.Lib.N8_2Arc
