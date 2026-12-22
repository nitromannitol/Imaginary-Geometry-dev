import IGBlueprint.Lib.N10_7Jumps
import IGBlueprint.Lib.N14_1OpeningMatch

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! The cumulative weights along the first walk of node 10.7 take finitely many values. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass IGBlueprint.Lib.N7_3PieceCount

local notation "QH" => QuantumZipper.H

/-- A word has finitely many cumulative values. -/
theorem finite_range_cum (w : Word) (s : Side) : (range (w.cum s)).Finite := by
  refine ((Finset.univ : Finset (Fin (w.atSide s).length)).powerset.image
    fun S => ∑ i ∈ S, ((w.atSide s).get i).2).finite_toSet.subset ?_
  rintro _ ⟨r, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨Finset.univ.filter fun i =>
    |((w.atSide s).get i).1| ≤ r, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩)
  unfold Word.cum
  exact Finset.sum_filter _ _

/-- The cumulative is right continuous. -/
theorem eventually_cum_right (w : Word) (s : Side) (r : ℝ) :
    ∀ᶠ t in 𝓝[>] r, w.cum s t = w.cum s r := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ t in 𝓝[>] r,
      (|((w.atSide s).get i).1| ≤ t ↔ |((w.atSide s).get i).1| ≤ r) := by
    intro i
    by_cases hi : |((w.atSide s).get i).1| ≤ r
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨fun _ => hi, fun _ => hi.trans (le_of_lt ht)⟩
    · have h1 : ∀ᶠ t in 𝓝[>] r, t < |((w.atSide s).get i).1| :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (not_le.1 hi))
      filter_upwards [h1] with t ht
      exact ⟨fun h => absurd h (not_le.2 ht), fun h => absurd h hi⟩
  filter_upwards [eventually_all.2 h] with t ht
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : |((w.atSide s).get i).1| ≤ r
  · rw [if_pos hi, if_pos ((ht i).2 hi)]
  · rw [if_neg hi, if_neg fun h => hi ((ht i).1 h)]

/-- A cumulative value of a word read from a later root is read off the old word,
possibly from the other side with the label reversed. -/
theorem atNewRoot_cum {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) (y : ℝ)
    (d : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∃ t > r, ∃ x : ℝ, x = d.sign * t + y ∧
      ((∃ r' ≥ 0, x = d.sign * r' ∧ (w.atNewRoot k y).cum d r = w.cum d r') ∨
       (∃ r' ≥ 0, x = -(d.sign * r') ∧ (w.atNewRoot k y).cum d r = -2 - w.cum d.opp r')) := by
  have hNew : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _
  have hsg : d.sign ≠ 0 := by cases d <;> simp [Side.sign]
  have hfin : ((w.atNewRoot k y).marks ∪ ((fun z => z - y) '' (w.breaks : Set ℝ) ∪
      (fun z => z - y) '' w.marks)).Finite :=
    (N4_1.marks_finite _).union
      ((w.breaks.finite_toSet.image _).union ((N4_1.marks_finite _).image _))
  have hav : ∀ᶠ t in 𝓝[>] r, d.sign * t ∉ ((w.atNewRoot k y).marks ∪
      ((fun z => z - y) '' (w.breaks : Set ℝ) ∪ (fun z => z - y) '' w.marks)) ∧
      d.sign * t + y ≠ 0 := by
    have hpre : ((fun t => d.sign * t) ⁻¹' ((w.atNewRoot k y).marks ∪
        ((fun z => z - y) '' (w.breaks : Set ℝ) ∪ (fun z => z - y) '' w.marks) ∪ {-y})).Finite :=
      (hfin.union (finite_singleton _)).preimage (mul_right_injective₀ hsg).injOn
    have hcl : IsClosed ((fun t => d.sign * t) ⁻¹' ((w.atNewRoot k y).marks ∪
        ((fun z => z - y) '' (w.breaks : Set ℝ) ∪ (fun z => z - y) '' w.marks) ∪ {-y}) \ {r}) :=
      (hpre.subset diff_subset).isClosed
    have hmem : ∀ᶠ t in 𝓝 r, t ∉ ((fun t => d.sign * t) ⁻¹' ((w.atNewRoot k y).marks ∪
        ((fun z => z - y) '' (w.breaks : Set ℝ) ∪ (fun z => z - y) '' w.marks) ∪ {-y}) \ {r}) :=
      hcl.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hmem, self_mem_nhdsWithin]
      with t ht htr
    have htr' : t ≠ r := ne_of_gt htr
    refine ⟨fun h => ht ⟨Or.inl h, htr'⟩, fun h => ht ⟨Or.inr ?_, htr'⟩⟩
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨t, htr, ⟨hgood, hne⟩, hcum⟩ : ∃ t, r < t ∧ (d.sign * t ∉ ((w.atNewRoot k y).marks ∪
      ((fun z => z - y) '' (w.breaks : Set ℝ) ∪ (fun z => z - y) '' w.marks)) ∧
      d.sign * t + y ≠ 0) ∧ (w.atNewRoot k y).cum d t = (w.atNewRoot k y).cum d r := by
    have h := (hav.and (eventually_cum_right (w.atNewRoot k y) d r)).and self_mem_nhdsWithin
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := h.exists
    exact ⟨t, h3, h1, h2⟩
  have ht0 : 0 < t := lt_of_le_of_lt hr htr
  have hz0 : d.sign * t ≠ 0 := mul_ne_zero hsg ht0.ne'
  have hzm : d.sign * t ∉ (w.atNewRoot k y).marks := fun h => hgood (Or.inl h)
  have hzB : d.sign * t + y ∉ (w.breaks : Set ℝ) := fun h =>
    hgood (Or.inr (Or.inl ⟨_, h, by ring⟩))
  have hxm : d.sign * t + y ∉ w.marks := fun h => hgood (Or.inr (Or.inr ⟨_, h, by ring⟩))
  have hh := N7_3Geometry.heights_atNewRoot_eq hk w y (d.sign * t) hz0 hzB
  have hsgn : ∀ (v : Word), v.ordered → ∀ (e : Side) (q : ℝ), 0 < q → e.sign * q ∉ v.marks →
      v.heights k (e.sign * q) = e.sign * lam k * (1 + v.cum e q) := by
    intro v hv e q hq hm
    rw [N14_1.heights_of_unmarked_cum hv k hm]
    cases e with
    | left =>
      have h1 : Side.left.sign * q < 0 := by simp [Side.sign, hq]
      have h2 : |Side.left.sign * q| = q := by simp [Side.sign, abs_of_pos hq]
      rw [if_pos h1, h2]; simp [Side.sign]
    | right =>
      have h1 : ¬ Side.right.sign * q < 0 := by simp [Side.sign, hq.le]
      have h2 : |Side.right.sign * q| = q := by simp [Side.sign, abs_of_pos hq]
      rw [if_neg h1, h2]; simp [Side.sign]
  have hlam : lam k ≠ 0 := by
    unfold lam
    exact div_ne_zero Real.pi_ne_zero (Real.sqrt_ne_zero'.2 hk.1)
  rw [hsgn _ hNew d t ht0 hzm] at hh
  refine ⟨t, htr, _, rfl, ?_⟩
  have hx : d.sign * |d.sign * t + y| = d.sign * t + y ∨
      -(d.sign * |d.sign * t + y|) = d.sign * t + y := by
    rcases abs_choice (d.sign * t + y) with h | h <;> rw [h] <;> cases d <;> simp [Side.sign]
  have hq : 0 < |d.sign * t + y| := abs_pos.2 hne
  rcases hx with hx | hx
  · left
    refine ⟨_, hq.le, hx.symm, ?_⟩
    rw [← hx] at hh hxm
    rw [hsgn w hw d _ hq hxm] at hh
    have h := mul_left_cancel₀ (mul_ne_zero hsg hlam) hh
    rw [← hcum]; linarith
  · right
    refine ⟨_, hq.le, hx.symm, ?_⟩
    have hop : d.opp.sign * |d.sign * t + y| = -(d.sign * |d.sign * t + y|) := by
      cases d <;> simp [Side.opp, Side.sign]
    rw [← hx, ← hop] at hh hxm
    rw [hsgn w hw d.opp _ hq hxm] at hh
    have hop' : d.opp.sign = -d.sign := by cases d <;> simp [Side.opp, Side.sign]
    rw [hop'] at hh
    have h : d.sign * lam k * (1 + (w.atNewRoot k y).cum d t) =
        d.sign * lam k * (-(1 + w.cum d.opp |d.sign * t + y|)) := by
      rw [hh]; ring
    have h' := mul_left_cancel₀ (mul_ne_zero hsg hlam) h
    rw [← hcum]; linarith

/-- A monotone change of the positions only regroups the weights. -/
theorem regroup_cum {n : ℕ} (x f ρ : Fin n → ℝ)
    (hmono : ∀ i j, |x i| ≤ |x j| → |f i| ≤ |f j|) (r : ℝ) :
    (∑ i, if |f i| ≤ r then ρ i else 0) = 0 ∨
      ∃ r' ≥ 0, (∑ i, if |f i| ≤ r then ρ i else 0) = ∑ i, if |x i| ≤ r' then ρ i else 0 := by
  rcases (Finset.univ.filter fun i => |f i| ≤ r).eq_empty_or_nonempty with h | h
  · left
    refine Finset.sum_eq_zero fun i _ => if_neg fun hi => ?_
    have : i ∈ Finset.univ.filter fun i => |f i| ≤ r := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  · right
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun i => |x i|) h
    have hjr : |f j| ≤ r := (Finset.mem_filter.1 hj).2
    refine ⟨|x j|, abs_nonneg _, Finset.sum_congr rfl fun i _ => ?_⟩
    have hiff : |f i| ≤ r ↔ |x i| ≤ |x j| :=
      ⟨fun hi => hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
        fun hi => (hmono i j hi).trans hjr⟩
    by_cases hi : |f i| ≤ r
    · rw [if_pos hi, if_pos (hiff.1 hi)]
    · rw [if_neg hi, if_neg fun h' => hi (hiff.2 h')]

/-- The cumulative of a word given by functions of the index. -/
theorem cum_ofFn {n : ℕ} (w : Word) (s : Side) (f ρ : Fin n → ℝ)
    (h : w.atSide s = List.ofFn fun i => (f i, ρ i)) (r : ℝ) :
    w.cum s r = ∑ i, if |f i| ≤ r then ρ i else 0 := by
  rw [N14_1.cum_list', h, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The word at the end of an active stage only regroups the old weights. -/
theorem reword_cum {w : Word} (hw : w.ordered) {a : Stage} {t : ℝ≥0}
    (hv : (a.reword w t).ordered) (hW : Continuous a.W)
    (hL : ∀ i : Fin w.left.length, a.toDrive.left w i t =
      -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) t)
    (hR : ∀ j : Fin w.right.length, a.toDrive.right w j t =
      MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) t)
    (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (a.reword w t).cum s r = 0 ∨ ∃ r' ≥ 0, (a.reword w t).cum s r = w.cum s r' := by
  have hD : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  cases s with
  | right =>
    have hnew : (a.reword w t).atSide .right =
        List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i) := rfl
    have hold : w.atSide .right = List.ofFn fun i => (w.xR i, w.ρR i) := by
      change w.right = List.ofFn fun i : Fin w.right.length => w.right.get i
      exact (List.ofFn_get _).symm
    have hpos : ∀ i : Fin w.right.length, 0 ≤ a.toDrive.right w i t - a.W t := fun i => by
      have h := hv.2.2.2 ⟨i.1, by simp [Stage.reword]⟩
      simpa [Word.xR, Stage.reword] using h
    have hx : ∀ i : Fin w.right.length, 0 ≤ w.xR i := fun i => hw.2.2.2 i
    have hmono : ∀ i j : Fin w.right.length, |w.xR i| ≤ |w.xR j| →
        |a.toDrive.right w i t - a.W t| ≤ |a.toDrive.right w j t - a.W t| := by
      intro i j hij
      rw [abs_of_nonneg (hx i), abs_of_nonneg (hx j)] at hij
      rw [abs_of_nonneg (hpos i), abs_of_nonneg (hpos j), hR i, hR j]
      exact sub_le_sub_right (MartChar.RealFlow.rightImg_mono_index hD t.coe_nonneg hij) _
    rw [cum_ofFn _ _ _ _ hnew]
    refine (regroup_cum w.xR _ w.ρR hmono r).imp id ?_
    rintro ⟨r', hr', h⟩
    exact ⟨r', hr', by rw [h, cum_ofFn _ _ _ _ hold]⟩
  | left =>
    have hnew : (a.reword w t).atSide .left =
        List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i) := rfl
    have hold : w.atSide .left = List.ofFn fun i => (w.xL i, w.ρL i) := by
      change w.left = List.ofFn fun i : Fin w.left.length => w.left.get i
      exact (List.ofFn_get _).symm
    have hpos : ∀ i : Fin w.left.length, a.toDrive.left w i t - a.W t ≤ 0 := fun i => by
      have h := hv.2.1 ⟨i.1, by simp [Stage.reword]⟩
      simpa [Word.xL, Stage.reword] using h
    have hx : ∀ i : Fin w.left.length, w.xL i ≤ 0 := fun i => hw.2.1 i
    have hmono : ∀ i j : Fin w.left.length, |w.xL i| ≤ |w.xL j| →
        |a.toDrive.left w i t - a.W t| ≤ |a.toDrive.left w j t - a.W t| := by
      intro i j hij
      rw [abs_of_nonpos (hx i), abs_of_nonpos (hx j)] at hij
      rw [abs_of_nonpos (hpos i), abs_of_nonpos (hpos j), hL i, hL j]
      exact neg_le_neg (sub_le_sub_right (neg_le_neg (MartChar.RealFlow.rightImg_mono_index
        hD.neg t.coe_nonneg hij)) _)
    rw [cum_ofFn _ _ _ _ hnew]
    refine (regroup_cum w.xL _ w.ρL hmono r).imp id ?_
    rintro ⟨r', hr', h⟩
    exact ⟨r', hr', by rw [h, cum_ofFn _ _ _ _ hold]⟩

/-- The possible labels on the traced side of the first walk. -/
def tracedLabels (k : ℝ) (s : Side) (u : Wall) : Set ℝ :=
  insert 0 (range ((passWord k s u).cum s))

/-- The possible labels on the other side of the first walk. -/
def otherLabels (k : ℝ) (s : Side) (u : Wall) : Set ℝ :=
  insert 0 (insert (avoid k) ((fun v => -2 - v) '' tracedLabels k s u))

theorem finite_tracedLabels (k : ℝ) (s : Side) (u : Wall) : (tracedLabels k s u).Finite :=
  (finite_range_cum _ _).insert _

theorem finite_otherLabels (k : ℝ) (s : Side) (u : Wall) : (otherLabels k s u).Finite :=
  (((finite_tracedLabels k s u).image _).insert _).insert _

/-- All labels of a word belong to the two finite lists. -/
def Labelled (k : ℝ) (s : Side) (u : Wall) (w : Word) : Prop :=
  ∀ r : ℝ, 0 ≤ r → w.cum s r ∈ tracedLabels k s u ∧ w.cum s.opp r ∈ otherLabels k s u

theorem labelled_passWord (k : ℝ) (s : Side) (u : Wall) : Labelled k s u (passWord k s u) := by
  intro r hr
  refine ⟨Or.inr ⟨r, rfl⟩, Or.inr (Or.inl ?_)⟩
  have h : (passWord k s u).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
  rw [N14_1.cum_list', h]
  simp [hr]

theorem labelled_atNewRoot {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {w : Word}
    (hw : w.ordered) (hl : Labelled k s u w) {y : ℝ} (hy : y ∈ s.ray) :
    Labelled k s u (w.atNewRoot k y) := by
  intro r hr
  constructor
  · obtain ⟨t, htr, x, hx, h⟩ := atNewRoot_cum hk hw y s hr
    rcases h with ⟨r', hr', _, h⟩ | ⟨r', hr', hx', _⟩
    · rw [h]; exact (hl r' hr').1
    · exfalso
      have ht : 0 < t := lt_of_le_of_lt hr htr
      cases s with
      | left =>
        have hy' : y < 0 := by simpa [Side.ray, Side.sign] using hy
        simp only [Side.sign] at hx hx'
        linarith
      | right =>
        have hy' : 0 < y := by simpa [Side.ray, Side.sign] using hy
        simp only [Side.sign] at hx hx'
        linarith
  · have hop : s.opp.opp = s := by cases s <;> rfl
    obtain ⟨_, _, _, _, h⟩ := atNewRoot_cum hk hw y s.opp hr
    rcases h with ⟨r', hr', _, h⟩ | ⟨r', hr', _, h⟩
    · rw [h]; exact (hl r' hr').2
    · rw [h, hop]
      exact Or.inr (Or.inr ⟨_, (hl r' hr').1, rfl⟩)

theorem labelled_reword {k : ℝ} {s : Side} {u : Wall} {w : Word} (hw : w.ordered)
    (hl : Labelled k s u w) {a : Stage} {t : ℝ≥0} (hv : (a.reword w t).ordered)
    (hW : Continuous a.W)
    (hL : ∀ i : Fin w.left.length, a.toDrive.left w i t =
      -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) t)
    (hR : ∀ j : Fin w.right.length, a.toDrive.right w j t =
      MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) t) :
    Labelled k s u (a.reword w t) := by
  intro r hr
  constructor
  · rcases reword_cum hw hv hW hL hR s hr with h | ⟨r', hr', h⟩
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact (hl r' hr').1
  · rcases reword_cum hw hv hW hL hR s.opp hr with h | ⟨r', hr', h⟩
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact (hl r' hr').2

set_option maxHeartbeats 3200000 in
/-- Along a fresh walk from the standard word every word is labelled. -/
theorem walk_labelled {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hfresh : Pass.fresh P k prior F) (hvalid : ∀ᵐ ω ∂P, (F ω).data.valid) :
    ∀ᵐ ω ∂P, ∀ n, Labelled k s (F ω).data ((F ω).cursor n).w := by
  have hend : AEMeasurable (fun ω => (F ω).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1
  have hdone : ∀ n, AEMeasurable (fun ω => ((F ω).cursor n).done) P := fun n => by
    have hm : Measurable fun e : ℕ → Curve × Word × Bool × (Sph → Sph) => (e n).2.2.1 := by
      fun_prop
    exact hm.comp_aemeasurable hend
  obtain ⟨GoodReg, hGood_m, hGood_sub, hGood_full⟩ :=
    N7_3ActiveStep.exists_measurable_regular_set hk s
  have hmain : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n) ∧
        Labelled k s (F ω).data ((F ω).cursor n).w) ∧
      (((F ω).cursor n).done = false →
        sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hvalid] with ω hv
      have h0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
        simp [Pass.cursor, hFk ω, hFs ω]
      refine ⟨?_, fun _ => ?_⟩
      · rw [h0]
        exact ⟨cursorGeom_beginPass hk s hv (F ω).field, labelled_passWord k s _⟩
      · rw [Nat.add_zero, h0]
        exact sepSiteCount_passWord_le k s (F ω).data
    | succ n ih =>
      have hstep := ae_step_geom_and_count (P := P) (X := X) (prior := prior) hk s F hFk hFs n
        (hfresh.1 n) (ih.mono fun _ hh => hh.1.1) (ih.mono fun _ hh => hh.2) (hdone n)
      have hGn := hfresh.1 n
      have hreg : ∀ᵐ ω ∂P, ((F ω).cursor n).done = false →
          (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ GoodReg := by
        have hm : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
            (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞) (p.1.2.2, p.2) :=
          (measurable_const.indicator hGood_m.compl).comp
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
        have hzero : ∫⁻ ω, (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞)
            (((F ω).cursor n).w, ((F ω).cursor n).h)
            ∂P.restrict {ω | ((F ω).cursor n).done = false} = 0 := by
          rw [lintegral_comp_of_given hGn hm]
          refine (lintegral_congr_ae (ae_restrict_of_ae
            (ih.mono fun ω hg => ?_))).trans lintegral_zero
          have hnull : ((((F ω).cursor n).w).field k)
              {y | (((F ω).cursor n).w, y) ∉ GoodReg} = 0 :=
            ae_iff.1 (hGood_full hg.1.1.word_ok)
          have hind : (fun y : HField => (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞)
              (((F ω).cursor n).w, y)) =
              ({y | (((F ω).cursor n).w, y) ∉ GoodReg}).indicator 1 := by
            ext y; by_cases h : (((F ω).cursor n).w, y) ∈ GoodReg <;> simp [h]
          have hm' : MeasurableSet {y : HField | (((F ω).cursor n).w, y) ∉ GoodReg} :=
            (measurable_const.prodMk measurable_id) hGood_m.compl
          rw [hind]; exact (lintegral_indicator_one hm').trans hnull
        have hpair : AEMeasurable (fun ω => (((F ω).cursor n).w, ((F ω).cursor n).h))
            (P.restrict {ω | ((F ω).cursor n).done = false}) :=
          ((measurable_snd.comp measurable_snd).comp_aemeasurable hGn.1).prodMk hGn.2.1
        have hae : ∀ᵐ ω ∂P.restrict {ω | ((F ω).cursor n).done = false},
            (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ GoodReg := by
          rw [ae_iff]
          change (P.restrict {ω | ((F ω).cursor n).done = false})
            ((fun ω => (((F ω).cursor n).w, ((F ω).cursor n).h)) ⁻¹' GoodRegᶜ) = 0
          rw [← lintegral_indicator_one_of_nullMeasurableSet
            (hpair.nullMeasurable hGood_m.compl)]
          exact hzero
        rwa [ae_restrict_iff'₀ (nullMeasurableSet_done_false (hdone n))] at hae
      filter_upwards [ih, hstep, hreg] with ω hh hs hrg
      obtain ⟨⟨hg, hl⟩, _⟩ := hh
      refine ⟨⟨hs.1, ?_⟩, hs.2.1⟩
      have hcur : (F ω).cursor (n + 1) = ((F ω).cursor n).step k s := by
        simp only [Pass.cursor, Function.iterate_succ_apply', hFk ω, hFs ω]
      rw [hcur]
      unfold Cursor.step
      split_ifs with hd hr
      · exact hl
      · have hd' : ((F ω).cursor n).done = false := by simpa using hd
        have q := hGood_sub (hrg hd') hr
        dsimp only at q
        obtain ⟨_, hWc, _, _, _, _, hlife, _, _⟩ := q
        unfold Cursor.activeStep
        dsimp only
        split_ifs with htop
        · exact hl
        · obtain ⟨hok, _, _, hL, hR⟩ := hlife _ (ENNReal.coe_toNNReal htop)
          exact labelled_reword hg.word_ok.1 hl hok.1 hWc hL hR
      · unfold Cursor.connect
        dsimp only
        split_ifs with hE
        · exact hl
        · refine labelled_atNewRoot hk hg.word_ok.1 hl ?_
          obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hE
          have hne : (abs '' (((F ω).cursor n).w.sites s ∩ s.ray)).Nonempty := ⟨_, y, hy, rfl⟩
          have hfin : (abs '' (((F ω).cursor n).w.sites s ∩ s.ray)).Finite :=
            ((finite_sites s _).subset inter_subset_left).image _
          obtain ⟨z, ⟨_, hz⟩, hz'⟩ := hne.csInf_mem hfin
          have hz0 : z ≠ 0 := fun h => by
            rw [h] at hz; simp [Side.ray] at hz
          rw [← hz']
          have : s.sign * |z| = z := by
            cases s with
            | left =>
              have : z < 0 := by simpa [Side.ray, Side.sign] using hz
              rw [abs_of_neg this]; simp [Side.sign]
            | right =>
              have : 0 < z := by simpa [Side.ray, Side.sign] using hz
              rw [abs_of_pos this]; simp [Side.sign]
          rw [this]; exact hz
  filter_upwards [ae_all_iff.2 hmain] with ω h n
  exact (h n).1.2

/-- All words of the first walk carry labels from two finite lists. -/
theorem upPass_labelled {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ h ∂(passWord k s v).field k, ∀ n,
      Labelled k s v ((upPass k s v h).cursor n).w := by
  obtain ⟨_, hP, _, hfresh, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict k s v hk hv
  have := hP
  exact walk_labelled hk s (upPass k s v) (fun _ => rfl) (fun _ => rfl) hfresh
    (Eventually.of_forall fun _ => hv)

end IGBlueprint.Lib.N10_7
