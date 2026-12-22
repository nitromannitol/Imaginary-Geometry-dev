import IGBlueprint.Lib.N40_2CorNice
import IGBlueprint.Lib.N35_2FinTip
import IGBlueprint.Lib.N20_1P
import IGBlueprint.Lib.N21_2FinRec

/-!
# Node 40.2, repaired form: the regular radial paths form a Borel event

`wd S w v`: the circle word with driver `w`, marks `v i` and the list `S` of weights and turns. `Reg S j d`: all the
properties of a radial path `d` that the switches use; they do not contain the start word, only its list `S` and the
place `j` of the source. `exists_regEvent`: one Borel set of regular paths, of full mass for every strict start word
with list `S`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin

/-- The list of weights and turns of a word. -/
def shape (a : CircleWord) : List (ℝ × ℤ) := a.data.map Prod.snd

def wd (S : List (ℝ × ℤ)) (w : ℝ) (v : ℕ → ℝ) : CircleWord :=
  ⟨w, List.ofFn fun i : Fin S.length => (v i, S.get i)⟩

variable {S : List (ℝ × ℤ)} {q μ : ℝ} {j : ℕ} {a : CircleWord} {d : Radial}

theorem shape_length (h : shape a = S) : S.length = a.data.length := by rw [← h]; simp [shape]

theorem atCut_eq_wd (h : shape a = S) (t : ℝ≥0) : d.atCut a t = wd S (d.W t) fun i => d.V i t := by
  subst h
  unfold Radial.atCut wd
  congr 1
  refine List.ext_getElem (by simp [shape]) fun i h1 h2 => ?_
  simp [shape, CircleWord.ρ, CircleWord.turns]

theorem shape_wd (w : ℝ) (v : ℕ → ℝ) : shape (wd S w v) = S := by
  unfold shape wd
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem shape_atCut (h : shape a = S) (t : ℝ≥0) : shape (d.atCut a t) = S := by
  rw [atCut_eq_wd h, shape_wd]

/-- The places of `wd S w v`. -/
theorem len_wd (w : ℝ) (v : ℕ → ℝ) : (wd S w v).data.length = S.length := by simp [wd]

theorem gap_wd (w : ℝ) (v : ℕ → ℝ) (i : (wd S w v).Idx) :
    (wd S w v).gap i = v i + 2 * π * ((S.get (i.cast (len_wd w v))).2 : ℝ) - w := by
  unfold CircleWord.gap CircleWord.v CircleWord.offset CircleWord.turns
  have : (wd S w v).data.get i = (v i, S.get (i.cast (len_wd w v))) :=
    (List.get_ofFn (fun i : Fin S.length => (v i, S.get i)) i).trans rfl
  rw [this]
  rfl

theorem ordered_wd_iff (w : ℝ) (v : ℕ → ℝ) : (wd S w v).ordered ↔
    (∀ x : Fin S.length × Fin S.length, x.1 ≤ x.2 →
      v x.1 + 2 * π * ((S.get x.1).2 : ℝ) - w ≤ v x.2 + 2 * π * ((S.get x.2).2 : ℝ) - w) ∧
    ∀ i : Fin S.length, v i + 2 * π * ((S.get i).2 : ℝ) - w ∈ Icc 0 (2 * π) := by
  constructor
  · intro h
    refine ⟨fun ⟨i, k⟩ hik => ?_, fun i => ?_⟩
    · have hm : Monotone (wd S w v).gap := h.1
      have := hm (a := i.cast (len_wd w v).symm) (b := k.cast (len_wd w v).symm) hik
      rwa [gap_wd, gap_wd] at this
    · have := h.2 (i.cast (len_wd w v).symm)
      rwa [gap_wd] at this
  · intro h
    refine ⟨fun i k hik => ?_, fun i => ?_⟩
    · rw [gap_wd, gap_wd]; exact h.1 (Fin.cast (len_wd w v) i, Fin.cast (len_wd w v) k) hik
    · rw [gap_wd]; exact h.2 (Fin.cast (len_wd w v) i)

/-- The gap of the source. -/
def src (j : ℕ) (d : Radial) : Angle := fun t => d.V j t + 2 * π - d.W t

/-- What is used about a radial path after a switch. -/
structure Reg (S : List (ℝ × ℤ)) (j : ℕ) (d : Radial) : Prop where
  life : d.life = ⊤
  cont : d ∈ N21_3.Cset
  nice : Nice d.W (src j d)
  tip : Tendsto d.tip atTop (𝓝 0)
  ord : ∀ t, (wd S (d.W t) fun i => d.V i t).ordered

theorem Reg.valid (h : Reg S j d) : d.valid :=
  ⟨h.nice.gen.tip0.continuousOn, fun t _ => h.nice.gen.gen0 t⟩

theorem noCollision_mono {X : Angle} {s t : ℝ≥0} (hst : s ≤ t) (h : noCollisionTime X t) :
    noCollisionTime X s := by
  have hst' : (s : ℝ) ≤ t := hst
  have hs : Set.uIcc (0 : ℝ) s ⊆ Set.uIcc 0 t := by
    rw [uIcc_of_le s.coe_nonneg, uIcc_of_le t.coe_nonneg]
    exact Icc_subset_Icc_right hst'
  exact ⟨ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hst') h.1,
    h.2.1.mono_set hs, h.2.2.mono_set hs⟩

/-- The gap of the source, for the continuous version. -/
theorem measurable_srcC (j : ℕ) : Measurable fun x : Radial × ℝ≥0 => src j (N21_2Fin.radC x.1) x.2 := by
  have h1 := (N21_2Fin.measurable_radC_V j).comp (measurable_swap (α := Radial) (β := ℝ≥0))
  have h2 := N21_2Fin.measurable_radC_W.comp (measurable_swap (α := Radial) (β := ℝ≥0))
  exact (h1.add_const _).sub h2

/-- The Borel event of regular paths. -/
def RegEv (S : List (ℝ × ℤ)) (j : ℕ) : Set Radial :=
  {d | d.life = ⊤} ∩ N21_3.Cset ∩ {d | radialValidityEvent S.length d} ∩
  {d | ∀ s : ℚ, (N21_2Fin.radC d).rest (s : ℝ).toNNReal ∈ WinEvent j (2 * π)} ∩
  {d | ∀ n : ℕ, noCollisionTime (src j (N21_2Fin.radC d)) n} ∩
  {d | ∀ s : ℚ, d.W (s : ℝ).toNNReal + src j d (s : ℝ).toNNReal =
    d.W 0 + src j d 0 + cotInt (src j (N21_2Fin.radC d)) (s : ℝ).toNNReal} ∩
  {d | ∀ s : ℚ, src j d (s : ℝ).toNNReal ∈ Icc 0 (2 * π)} ∩
  {d | ∀ s : ℚ, (wd S (d.W (s : ℝ).toNNReal) fun i => d.V i (s : ℝ).toNNReal).ordered} ∩
  {d | d.W ∈ N20_1P.EvAll}

theorem measurable_src (j : ℕ) (t : ℝ≥0) : Measurable fun d : Radial => src j d t :=
  ((N21_2Fin.measurable_radV j t).add_const _).sub (N21_2Fin.measurable_radW t)

theorem measurableSet_ordered_wd {α : Type} [MeasurableSpace α] {w : α → ℝ} {v : α → ℕ → ℝ}
    (hw : Measurable w) (hv : ∀ i, Measurable fun x => v x i) :
    MeasurableSet {x | (wd S (w x) (v x)).ordered} := by
  simp only [ordered_wd_iff]
  have h (i : Fin S.length) : Measurable fun x => v x i + 2 * π * ((S.get i).2 : ℝ) - w x :=
    ((hv i).add_const _).sub hw
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_setOfPred.2 (Measurable.forall fun x => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_le (h x.1) (h x.2))))
  · exact measurableSet_setOfPred.2 (Measurable.forall fun i =>
      measurableSet_setOfPred.1 ((h i) measurableSet_Icc))

theorem measurableSet_RegEv (S : List (ℝ × ℤ)) (j : ℕ) : MeasurableSet (RegEv S j) := by
  have hc := measurable_srcC j
  refine (((((((MeasurableSet.inter ?_ N21_3.measurableSet_Cset).inter ?_).inter ?_).inter ?_).inter ?_).inter
    ?_).inter ?_).inter ?_
  · exact N21_2Fin.measurable_radlife (measurableSet_singleton _)
  · exact measurableSet_setOfPred.2 (measurable_radialValidityEvent _)
  · have : {d : Radial | ∀ s : ℚ, (N21_2Fin.radC d).rest (s : ℝ).toNNReal ∈ WinEvent j (2 * π)} =
        ⋂ s : ℚ, {d | (N21_2Fin.radC d).rest (s : ℝ).toNNReal ∈ WinEvent j (2 * π)} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun s => (N21_2Fin.measurable_radC_rest.comp
      (measurable_const.prodMk measurable_id)) (measurableSet_winEvent _ _)
  · exact measurableSet_setOfPred.2 (Measurable.forall fun n =>
      measurable_noCollisionTime_at (g := fun d => src j (N21_2Fin.radC d)) hc measurable_const)
  · have : {d : Radial | ∀ s : ℚ, d.W (s : ℝ).toNNReal + src j d (s : ℝ).toNNReal =
        d.W 0 + src j d 0 + cotInt (src j (N21_2Fin.radC d)) (s : ℝ).toNNReal} =
        ⋂ s : ℚ, {d | d.W (s : ℝ).toNNReal + src j d (s : ℝ).toNNReal =
        d.W 0 + src j d 0 + cotInt (src j (N21_2Fin.radC d)) (s : ℝ).toNNReal} := by ext; simp
    rw [this]
    refine MeasurableSet.iInter fun s => measurableSet_eq_fun
      ((N21_2Fin.measurable_radW _).add (measurable_src j _)) ?_
    exact ((N21_2Fin.measurable_radW _).add (measurable_src j _)).add
      (measurable_cotInt_at (g := fun d => src j (N21_2Fin.radC d)) hc measurable_const)
  · have : {d : Radial | ∀ s : ℚ, src j d (s : ℝ).toNNReal ∈ Icc 0 (2 * π)} =
        ⋂ s : ℚ, {d | src j d (s : ℝ).toNNReal ∈ Icc 0 (2 * π)} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun s => measurable_src j _ measurableSet_Icc
  · have : {d : Radial | ∀ s : ℚ,
        (wd S (d.W (s : ℝ).toNNReal) fun i => d.V i (s : ℝ).toNNReal).ordered} =
        ⋂ s : ℚ, {d | (wd S (d.W (s : ℝ).toNNReal) fun i => d.V i (s : ℝ).toNNReal).ordered} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iInter fun s => measurableSet_ordered_wd (N21_2Fin.measurable_radW _)
      fun i => N21_2Fin.measurable_radV i _
  · exact N20_1R.measurable_W N20_1P.measurableSet_EvAll

theorem dense_rat : DenseRange fun s : ℚ => (s : ℝ).toNNReal :=
  DenseRange.comp (g := Real.toNNReal) (f := fun s : ℚ => (s : ℝ))
    (Function.Surjective.denseRange fun x => ⟨(x : ℝ), Real.toNNReal_coe⟩) Rat.denseRange_cast
    continuous_real_toNNReal

theorem reg_of_mem (h : d ∈ RegEv S j) : Reg S j d := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hc⟩, hv⟩, hw⟩, hn⟩, he⟩, hi⟩, ho⟩, ht⟩ := h
  have hC : N21_2Fin.radC d = d := N21_2Fin.radC_of_mem hc
  simp only [mem_ofPred_eq, hC] at hw hn he hi ho hl hv
  have hA : AllGen d.W := allGen_of_event hl hc hv
  have hXc : Continuous (src j d) := ((hc.2 j).add continuous_const).sub hc.1
  have hnc : ∀ t, noCollisionTime (src j d) t := fun t => by
    obtain ⟨n, hn'⟩ := exists_nat_ge t
    exact noCollision_mono hn' (hn n)
  have hci : Continuous (cotInt (src j d)) := OneRad.continuous_cotInt hXc hnc
  have hrule := contact_of_events (X := src j d) hA (c := 2 * π) (fun t => rfl) hw
  have hval : d.valid := ⟨hA.tip0.continuousOn, fun t _ => hA.gen0 t⟩
  refine ⟨hl, hc, ⟨hA, ⟨hXc, fun t => ?_, hnc, fun t => ?_⟩, past_of_contact hrule,
    next_of_contact hrule⟩, N20_1P.tendsto_of_mem_EvAll hc.1 hval hl ht, fun t => ?_⟩
  · exact dense_rat.induction_on (p := fun t => src j d t ∈ Icc 0 (2 * π)) t
      (isClosed_Icc.preimage hXc) hi
  · exact dense_rat.induction_on (p := fun t => d.W t + src j d t = d.W 0 + src j d 0 +
      cotInt (src j d) t) t (isClosed_eq (hc.1.add hXc) (continuous_const.add hci)) he
  · refine dense_rat.induction_on (p := fun t => (wd S (d.W t) fun i => d.V i t).ordered) t ?_ ho
    simp only [ordered_wd_iff]
    have h (i : Fin S.length) : Continuous fun t => d.V i t + 2 * π * ((S.get i).2 : ℝ) - d.W t :=
      ((hc.2 i).add continuous_const).sub hc.1
    refine IsClosed.inter ?_ ?_
    · have := isClosed_iInter fun x : {x : Fin S.length × Fin S.length // x.1 ≤ x.2} =>
        isClosed_le (h x.1.1) (h x.1.2)
      refine (congrArg IsClosed (Set.ext fun t => ?_)).mp this
      simp only [mem_iInter, Subtype.forall]; rfl
    · have := isClosed_iInter fun i => (isClosed_Icc (a := (0 : ℝ)) (b := 2 * π)).preimage (h i)
      refine (congrArg IsClosed (Set.ext fun t => ?_)).mp this
      simp only [mem_iInter]; rfl

theorem total_eq_pre (a : CircleWord) : a.total = pre a a.data.length :=
  Finset.sum_congr rfl fun i _ => (ite_eq_left i.2).symm

/-- **The regular paths have full mass for every strict word with the list `S`.** -/
theorem ae_regEv (hq : ordinary q) (h : Strict q j a) (hS : shape a = S)
    (hoff : a.offset ⟨j, h.lt⟩ = 2 * π) (μ : ℝ) :
    ∀ᵐ d ∂radial q μ a, d ∈ RegEv S j ∧ d.atCut a 0 = a := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  have htot : -2 < a.total := by rw [total_eq_pre]; exact h.pre _
  have hC : ∀ᵐ r ∂radial q μ a, ∀ t, Strict q j (r.atCut a t) ∧
      ∀ hl : j < (r.atCut a t).data.length, (r.atCut a t).offset ⟨j, hl⟩ = 2 * π := by
    filter_upwards [N35_2Fin.ae_good (μ := μ) hq.1 hε hcl] with r hr t
    exact ⟨h.cut (hr.1.cut t).ord, fun hl => (cutLabel_offset r a t ⟨j, h.lt⟩).trans hoff⟩
  have hgen : ∀ b : CircleWord, b.legal → ∀ᵐ r ∂radial q μ b, AllGen r.W := by
    intro b hb
    obtain ⟨ε', hε', hcl'⟩ := N35_2Fin.exists_cls hb
    filter_upwards [N35_2Fin.ae_good (μ := μ) hq.1 hε' hcl', ae_radialValidityEvent (μ := μ) hq.1 hb.1]
      with r h1 h2
    exact allGen_of_event h1.1.life ⟨h1.1.contW, h1.1.contV⟩ h2
  have hev : ∀ᵐ r ∂radial q μ a, ∀ s : ℚ, r.rest (s : ℝ).toNNReal ∈ WinEvent j (2 * π) := by
    refine ae_all_iff.2 fun s => ae_rest (C := fun b => Strict q j b ∧
      ∀ hl : j < b.data.length, b.offset ⟨j, hl⟩ = 2 * π) hq.1 h.legal
      (measurableSet_winEvent _ _) hC ?_ _
    rintro b ⟨hb, hoff'⟩
    filter_upwards [hgen b hb.legal, ae_short hq hb μ] with r h1 h2
    exact mem_winEvent (X := r.gap b ⟨j, hb.lt⟩) h1 (by unfold Radial.gap; rw [hoff' hb.lt]) h2
  filter_upwards [N35_2Fin.ae_good (μ := μ) hq.1 hε hcl, ae_radialValidityEvent (μ := μ) hq.1 h.ord, hev,
    ae_nice hq h μ, N35_2Fin.clause_one (μ := μ) hq.1 h.legal htot] with r h1 h2 h3 h4 h5
  have hc : r ∈ N21_3.Cset := ⟨h1.1.contW, h1.1.contV⟩
  have hrC : N21_2Fin.radC r = r := N21_2Fin.radC_of_mem hc
  have hsrc : r.gap a ⟨j, h.lt⟩ = src j r := funext fun t => by unfold Radial.gap src; rw [hoff]
  rw [hsrc] at h4
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1.1.life, hc⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, h1.2⟩
  · show radialValidityEvent S.length r
    rw [shape_length hS]; exact h2
  · intro s; rw [hrC]; exact h3 s
  · intro n; rw [hrC]; exact h4.force.coll n
  · intro s; rw [hrC]; exact h4.force.eqn _
  · intro s; exact h4.force.mem _
  · intro s; rw [← atCut_eq_wd hS]; exact (h1.1.cut _).ord
  · exact N20_1P.mem_EvAll h1.1.contW h1.1.valid h1.1.life h5.2.2

end IGBlueprint.Lib.N40_2Rep
