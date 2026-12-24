import IGBlueprint.Lib.N11_4TrimChoiceSel
import IGBlueprint.Lib.N11_4TrimCut
import IGBlueprint.Lib.N11_4TrimHang

/-! # Node 11.4: the records at which a given curve is good form a Borel set

`MeasStep` of `N11_4TrimChoiceSel`. The sets in the clauses of `Good` are compact and depend on the record so that
for each open set the records at which they meet it form a Borel set (`Hits`). This property passes to unions,
intersections and continuous images, and gives the Borel sets of records with `F ⊆ G` or `F` at most one point. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace ChoiceMeas

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := CurveBorel.sphMetric

/-- A set which depends on a parameter meets each open set on a Borel set of parameters. -/
def Hits {α : Type*} [MeasurableSpace α] (F : α → Set Sph) : Prop :=
  ∀ V : Set Sph, IsOpen V → MeasurableSet {z | (F z ∩ V).Nonempty}

variable {α : Type*} [MeasurableSpace α] {F G : α → Set Sph}

theorem hits_const (X : Set Sph) : Hits fun _ : α => X := fun _ _ => MeasurableSet.const _

theorem Hits.union (hF : Hits F) (hG : Hits G) : Hits fun z => F z ∪ G z := fun V hV => by
  have e : {z | ((F z ∪ G z) ∩ V).Nonempty} = {z | (F z ∩ V).Nonempty} ∪ {z | (G z ∩ V).Nonempty} := by
    ext z
    simp only [union_inter_distrib_right, union_nonempty, mem_ofPred_eq, mem_union]
  rw [e]
  exact (hF V hV).union (hG V hV)

theorem Hits.iUnion {ι : Type*} [Countable ι] {F : ι → α → Set Sph} (h : ∀ i, Hits (F i)) :
    Hits fun z => ⋃ i, F i z := fun V hV => by
  have e : {z | ((⋃ i, F i z) ∩ V).Nonempty} = ⋃ i, {z | (F i z ∩ V).Nonempty} := by
    ext z
    simp only [iUnion_inter, nonempty_iUnion, mem_ofPred_eq, mem_iUnion]
  rw [e]
  exact .iUnion fun i => h i V hV

theorem exists_basis_nbhd {V : Set Sph} (hV : IsOpen V) {p : Sph} (hp : p ∈ V) :
    ∃ B ∈ countableBasis Sph, p ∈ B ∧ closure B ⊆ V := by
  obtain ⟨C, hC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hp)
  obtain ⟨B, hB, hpB, hBC⟩ := (isBasis_countableBasis Sph).mem_nhds_iff.1 hC
  exact ⟨B, hB, hpB, (closure_minimal hBC hCc).trans hCV⟩

theorem measurableSet_inter_closed (hF : Hits F) (hG : Hits G) (cF : ∀ z, IsClosed (F z))
    (cG : ∀ z, IsClosed (G z)) {C : Set Sph} (hC : IsClosed C) :
    MeasurableSet {z | (F z ∩ G z ∩ C).Nonempty} := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense Sph
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have rpos : ∀ n, 0 < r n := fun n => by positivity
  have e : {z | (F z ∩ G z ∩ C).Nonempty} = ⋂ n, ⋃ d ∈ D,
      {z | (F z ∩ ball d (r n)).Nonempty} ∩ {z | (G z ∩ ball d (r n)).Nonempty} ∩
        {_z : α | (C ∩ ball d (r n)).Nonempty} := by
    ext z
    simp only [mem_iInter, mem_iUnion, exists_prop, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨hpF, hpG⟩, hpC⟩ n
      obtain ⟨d, hd, hdp⟩ := hDd.exists_mem_open isOpen_ball ⟨p, mem_ball_self (rpos n)⟩
      have h : p ∈ ball d (r n) := by
        rw [mem_ball, dist_comm]
        exact hdp
      exact ⟨d, hd, ⟨⟨p, hpF, h⟩, p, hpG, h⟩, p, hpC, h⟩
    · intro h
      choose d _ h using h
      choose p hp using fun n => (h n).1.1
      choose q hq using fun n => (h n).1.2
      choose k hk using fun n => (h n).2
      obtain ⟨a, ha, φ, hφ, hlim⟩ := (cF z).isCompact.tendsto_subseq fun n => (hp n).1
      have h0 : Tendsto (fun n => r (φ n) + r (φ n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => r (φ n)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
        simpa only [add_zero] using h1.add h1
      have near : ∀ x : ℕ → Sph, (∀ n, x n ∈ ball (d n) (r n)) → Tendsto (x ∘ φ) atTop (𝓝 a) := by
        intro x hx
        refine hlim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0)
        exact (dist_triangle_right _ _ (d (φ n))).trans (add_le_add (hp (φ n)).2.le (hx (φ n)).le)
      exact ⟨a, ⟨ha, (cG z).mem_of_tendsto (near q fun n => (hq n).2)
          (Eventually.of_forall fun n => (hq _).1)⟩,
        hC.mem_of_tendsto (near k fun n => (hk n).2) (Eventually.of_forall fun n => (hk _).1)⟩
  rw [e]
  exact .iInter fun n => .biUnion hDc fun d _ =>
    ((hF _ isOpen_ball).inter (hG _ isOpen_ball)).inter (MeasurableSet.const _)

theorem Hits.inter (hF : Hits F) (hG : Hits G) (cF : ∀ z, IsClosed (F z)) (cG : ∀ z, IsClosed (G z)) :
    Hits fun z => F z ∩ G z := fun V hV => by
  have e : {z | (F z ∩ G z ∩ V).Nonempty} =
      ⋃ B ∈ {B | B ∈ countableBasis Sph ∧ closure B ⊆ V}, {z | (F z ∩ G z ∩ closure B).Nonempty} := by
    ext z
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, hpV⟩
      obtain ⟨B, hB, hpB, hBV⟩ := exists_basis_nbhd hV hpV
      exact ⟨B, ⟨hB, hBV⟩, p, hp, subset_closure hpB⟩
    · rintro ⟨B, ⟨-, hBV⟩, p, hp, hpB⟩
      exact ⟨p, hp, hBV hpB⟩
  rw [e]
  exact .biUnion ((countable_countableBasis Sph).mono fun B hB => hB.1) fun B _ =>
    measurableSet_inter_closed hF hG cF cG isClosed_closure

theorem measurableSet_disjoint (hF : Hits F) (hG : Hits G) (cF : ∀ z, IsClosed (F z))
    (cG : ∀ z, IsClosed (G z)) : MeasurableSet {z | Disjoint (F z) (G z)} := by
  have e : {z | Disjoint (F z) (G z)} = {z | (F z ∩ G z ∩ univ).Nonempty}ᶜ := by
    ext z
    simp only [inter_univ, mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  rw [e]
  exact (measurableSet_inter_closed hF hG cF cG isClosed_univ).compl

theorem measurableSet_subset (hF : Hits F) (hG : Hits G) (cG : ∀ z, IsClosed (G z)) {O : Set Sph}
    (hO : IsOpen O) : MeasurableSet {z | F z ∩ O ⊆ G z} := by
  have e : {z | F z ∩ O ⊆ G z} = (⋃ B ∈ countableBasis Sph,
      {z | (F z ∩ (B ∩ O)).Nonempty} ∩ {z | (G z ∩ closure B).Nonempty}ᶜ)ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_inter_iff, mem_ofPred_eq, not_exists, not_and, not_not]
    constructor
    · rintro h B - ⟨p, hpF, hpB, hpO⟩
      exact ⟨p, h ⟨hpF, hpO⟩, subset_closure hpB⟩
    · intro h p hp
      by_contra hn
      obtain ⟨B, hB, hpB, hBG⟩ := exists_basis_nbhd (cG z).isOpen_compl hn
      obtain ⟨q, hqG, hqB⟩ := h B hB ⟨p, hp.1, hpB, hp.2⟩
      exact hBG hqB hqG
  rw [e]
  refine (MeasurableSet.biUnion (countable_countableBasis Sph) fun B hB => ?_).compl
  have ho := (isBasis_countableBasis Sph).isOpen hB
  have m : MeasurableSet {z | (G z ∩ closure B).Nonempty} := by
    have h := measurableSet_inter_closed hG hG cG cG (isClosed_closure (s := B))
    simpa only [inter_self] using h
  exact (hF _ (ho.inter hO)).inter m.compl

theorem measurableSet_subsingleton (hF : Hits F) {O : Set Sph} (hO : IsOpen O) :
    MeasurableSet {z | (F z ∩ O).Subsingleton} := by
  have e : {z | (F z ∩ O).Subsingleton} = (⋃ B ∈ countableBasis Sph, ⋃ B' ∈ countableBasis Sph,
      ⋃ _ : Disjoint B B', {z | (F z ∩ (B ∩ O)).Nonempty} ∩ {z | (F z ∩ (B' ∩ O)).Nonempty})ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_inter_iff, mem_ofPred_eq, not_exists, not_and]
    constructor
    · rintro h B - B' - hd ⟨p, hpF, hpB, hpO⟩ ⟨q, hqF, hqB, hqO⟩
      exact disjoint_left.1 hd hpB (h ⟨hpF, hpO⟩ ⟨hqF, hqO⟩ ▸ hqB)
    · intro h p hp q hq
      by_contra hn
      obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hn
      obtain ⟨B, hB, hpB, hBU⟩ := exists_basis_nbhd hU hpU
      obtain ⟨B', hB', hqB, hBV⟩ := exists_basis_nbhd hV hqV
      exact h B hB B' hB' (hUV.mono (subset_closure.trans hBU) (subset_closure.trans hBV))
        ⟨p, hp.1, hpB, hp.2⟩ ⟨q, hq.1, hqB, hq.2⟩
  rw [e]
  refine (MeasurableSet.biUnion (countable_countableBasis Sph) fun B hB =>
    .biUnion (countable_countableBasis Sph) fun B' hB' => .iUnion fun _ => ?_).compl
  have b := isBasis_countableBasis Sph
  exact (hF _ ((b.isOpen hB).inter hO)).inter (hF _ ((b.isOpen hB').inter hO))

theorem hits_image {β : Type*} [TopologicalSpace β] [SecondCountableTopology β] {K : Set β}
    {f : α → β → Sph} (hc : ∀ z, ContinuousOn (f z) K) (hm : ∀ b ∈ K, Measurable fun z => f z b) :
    Hits fun z => f z '' K := fun V hV => by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense K
  have e : {z | (f z '' K ∩ V).Nonempty} = ⋃ d ∈ D, {z | f z d ∈ V} := by
    ext z
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨b, hb, rfl⟩, hp⟩
      exact hDd.exists_mem_open (hV.preimage (hc z).domRestrict) ⟨⟨b, hb⟩, hp⟩
    · rintro ⟨d, -, hd⟩
      exact ⟨_, mem_image_of_mem _ d.2, hd⟩
  rw [e]
  exact .biUnion hDc fun d _ => hm d d.2 hV.measurableSet

theorem image_dil_zero (X : Set Sph) : dilation (Real.exp 0) '' X = X := by
  have e : ∀ p : Sph, dilation (Real.exp 0) p = p := fun p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show ((((Real.exp 0 : ℝ) : ℂ) * w : ℂ) : Sph) = (w : Sph)
      rw [Real.exp_zero, Complex.ofReal_one, one_mul]
  exact (image_congr fun p _ => e p).trans (image_id' X)

theorem near_antitone (e : End) {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := by
  rintro p (hp | ⟨hp, hl⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨hp, hl.trans_le (neg_le_neg h)⟩

theorem hits_closure_near (e : End) {h : α → ℝ} (hh : Measurable h) :
    Hits fun z => closure (e.near (h z)) := fun V hV => by
  have eq : {z | (closure (e.near (h z)) ∩ V).Nonempty} = h ⁻¹' {x | (e.near x ∩ V).Nonempty} := by
    ext z
    exact closure_inter_open_nonempty_iff hV
  have l : IsLowerSet {x : ℝ | (e.near x ∩ V).Nonempty} := fun _ _ hab ha =>
    ha.mono (inter_subset_inter_left _ (near_antitone e hab))
  rw [eq]
  exact hh l.ordConnected.measurableSet

/-- The closed rectangles which fill `withRails`. -/
def fillRect (n : ℕ) : Set ℂ := Icc (-(4 - 1 / ((n : ℝ) + 1))) (4 - 1 / ((n : ℝ) + 1)) ×ℂ Icc 0 1

theorem iUnion_fillRect : ⋃ n, fillRect n = withRails := by
  ext w
  simp only [mem_iUnion, fillRect, Complex.mem_reProdIm, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨n, hr, hi⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨show |w.re| < 4 by linarith, hi⟩
  · rintro ⟨hr, hi⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show |w.re| < 4 from hr))
    exact ⟨n, by linarith, hi⟩

end ChoiceMeas

namespace Choice
open ChoiceMeas

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := CurveBorel.sphMetric

/-- The records at which the curve `R`, dilated by `exp (a z)`, meets a closing in the half plane form a Borel
set. -/
theorem measurableSet_trace_closings {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (x₀ : MidChord) (R : Curve) {a : MidRec → ℝ} (ha : Measurable a) :
    MeasurableSet {z : MidRec |
      (dilation (Real.exp (a z)) '' R.trace ∩ closings J₀ J₁ κ x₀ z ∩ half).Nonempty} := by
  have mD : Measurable fun z : MidRec => z.1.1 := measurable_fst.comp measurable_fst
  have mD' : Measurable fun z : MidRec => z.1.2 := measurable_snd.comp measurable_fst
  have mc : ∀ t, Measurable fun z : MidRec => z.2.1 t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have HY : Hits fun z : MidRec => closings J₀ J₁ κ x₀ z := by
    refine Hits.iUnion fun t => Hits.union (fun V hV => ?_) (fun V hV => ?_)
    · have h := measurableSet_closing_meets h₀ (x₀.c t) x₀.D₀ t (α := MidRec) (s := fun _ => 0)
        (D := fun z => z.1.1) (c := fun z => z.2.1 t) measurable_const mD (mc t) hV
      simpa only [image_dil_zero] using h
    · have h := measurableSet_closing_meets h₁ (x₀.c t) x₀.D₁ t (α := MidRec) (s := fun _ => 0)
        (D := fun z => z.1.2) (c := fun z => z.2.1 t) measurable_const mD' (mc t) hV
      simpa only [image_dil_zero] using h
  have HA : Hits fun z : MidRec => dilation (Real.exp (a z)) '' R.trace := fun V hV =>
    measurableSet_dil_set_meets hV ha R.trace
  exact (HA.inter HY (fun _ => ((isCompact_trace R).image
    (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed)
    (fun z => (isCompact_closings h₀ h₁ x₀ _).isClosed)) _ N17_2Far.isOpen_half

/-- The records at which the point `p z` lies on the flank set of the side `t` form a Borel set. -/
theorem measurableSet_mem_flankSet {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (x₀ : MidChord) (t : Side) {p : MidRec → Sph} (hp : Measurable p) :
    MeasurableSet {z : MidRec | p z ∈ flankSet J₀ J₁ κ x₀ z t} := by
  have mD : Measurable fun z : MidRec => z.1.1 := measurable_fst.comp measurable_fst
  have mD' : Measurable fun z : MidRec => z.1.2 := measurable_snd.comp measurable_fst
  have mc : Measurable fun z : MidRec => z.2.1 t :=
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have H₀ : Hits fun z : MidRec => closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) := fun V hV => by
    have h := measurableSet_closing_meets h₀ (x₀.c t) x₀.D₀ t (α := MidRec) (s := fun _ => 0)
      (D := fun z => z.1.1) (c := fun z => z.2.1 t) measurable_const mD mc hV
    simpa only [image_dil_zero] using h
  have H₁ : Hits fun z : MidRec => closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) := fun V hV => by
    have h := measurableSet_closing_meets h₁ (x₀.c t) x₀.D₁ t (α := MidRec) (s := fun _ => 0)
      (D := fun z => z.1.2) (c := fun z => z.2.1 t) measurable_const mD' mc hV
    simpa only [image_dil_zero] using h
  have HF : Hits fun z : MidRec => flankSet J₀ J₁ κ x₀ z t :=
    (Hits.union (fun V hV => mc (measurableSet_trace_meets hV)) H₀).union H₁
  have cF : ∀ z : MidRec, IsClosed (flankSet J₀ J₁ κ x₀ z t) := fun z =>
    (((isCompact_trace _).union (isCompact_closing h₀ _ _ _ _ _)).union
      (isCompact_closing h₁ _ _ _ _ _)).isClosed
  have Hp : Hits fun z : MidRec => ({p z} : Set Sph) := fun V hV => by
    simp only [singleton_inter_nonempty]
    exact hp hV.measurableSet
  have m := measurableSet_inter_closed HF Hp cF (fun _ => isClosed_singleton) isClosed_univ
  simpa only [inter_univ, inter_singleton_nonempty] using m

/-- The records which satisfy the clause on the start of `R` form a Borel set: where the dilated curve meets a
closing in the half plane, its start lies on no flank set. -/
theorem measurableSet_start {J₀ J₁ : Junction} {κ : Shape} (h₀ : FlankBoxes J₀ κ)
    (h₁ : FlankBoxes J₁ κ) (x₀ : MidChord) (R : Curve) {a : MidRec → ℝ} (ha : Measurable a) :
    MeasurableSet {z : MidRec |
      (dilation (Real.exp (a z)) '' R.trace ∩ closings J₀ J₁ κ x₀ z ∩ half).Nonempty →
        ∀ t, dilation (Real.exp (a z)) R.start ∉ flankSet J₀ J₁ κ x₀ z t} := by
  have e : {z : MidRec | (dilation (Real.exp (a z)) '' R.trace ∩ closings J₀ J₁ κ x₀ z ∩ half).Nonempty →
        ∀ t, dilation (Real.exp (a z)) R.start ∉ flankSet J₀ J₁ κ x₀ z t} =
      {z : MidRec | (dilation (Real.exp (a z)) '' R.trace ∩ closings J₀ J₁ κ x₀ z ∩ half).Nonempty}ᶜ ∪
        ⋂ t, {z : MidRec | dilation (Real.exp (a z)) R.start ∈ flankSet J₀ J₁ κ x₀ z t}ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, imp_iff_not_or]
  have : Countable Side := by
    have : Finite Side := inferInstance
    infer_instance
  have hp : Measurable fun z : MidRec => dilation (Real.exp (a z)) R.start :=
    measurable_dil ha measurable_const
  rw [e]
  exact (measurableSet_trace_closings h₀ h₁ x₀ R ha).compl.union
    (.iInter fun t => (measurableSet_mem_flankSet h₀ h₁ x₀ t hp).compl)

/-- **`MeasStep`.** -/
theorem measStep (κ : Shape) : MeasStep κ := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ R
  have hB : (J₀.box κ).F.box.valid := (box_valid st.ends.ok₀ st.allows₀).1
  have h₀ : FlankBoxes J₀ κ := flankBoxes st.ends.ok₀ κ
  have h₁ : FlankBoxes J₁ κ := flankBoxes st.ends.ok₁ κ
  have key : MeasurableSet {z : S | Good J₀ J₁ κ x₀ W R z.1} := by
    -- the coordinates of the record
    have mD : Measurable fun z : S => z.1.1.1 := measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)
    have mD' : Measurable fun z : S => z.1.1.2 := measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)
    have mc : ∀ t, Measurable fun z : S => z.1.2.1 t := fun t =>
      (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
    have mP : Measurable fun z : S => z.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
    have ms : Measurable fun z : S => J₀.e.sign * (z.1.1.1 + (J₀.box κ).off) :=
      (mD.add_const _).const_mul _
    set B := (J₀.box κ).F.box with hBdef
    set σ := vHeight B R.finish with hσ
    have mt : Measurable fun z : S => vHeight B z.1.2.2.start :=
      (measurable_vHeight hB).comp (N1_1.measurable_start.comp mP)
    have cv : ∀ z : S, Continuous fun u : ℝ => vPoint B σ (vHeight B z.1.2.2.start) u := fun z =>
      (continuous_vPoint hB).comp (by fun_prop :
        Continuous fun u : ℝ => ((σ, vHeight B z.1.2.2.start), u))
    have mv : ∀ u : ℝ, Measurable fun z : S => vPoint B σ (vHeight B z.1.2.2.start) u := fun u =>
      (continuous_vPoint hB).measurable.comp ((measurable_const.prodMk mt).prodMk measurable_const)
    -- the piece of `v`, the completion, and the other sets
    set v : S → Set Sph := fun z => vSeg B σ (vHeight B z.1.2.2.start) with hv
    have Hv : Hits v := hits_image (fun z => (cv z).continuousOn) (fun u _ => mv u)
    have cv' : ∀ z, IsClosed (v z) := fun z => (isCompact_vSeg hB _ _).isClosed
    set A : S → Set Sph := fun z => dilation (Real.exp (J₀.e.sign * (z.1.1.1 + (J₀.box κ).off))) '' R.trace with hA
    have HA : Hits A := fun V hV => measurableSet_dil_set_meets hV ms R.trace
    have cA : ∀ z, IsClosed (A z) := fun z =>
      ((isCompact_trace R).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
    set C : S → Set Sph := fun z => compl J₀ κ R z.1 with hC
    have eC : ∀ z, C z = A z ∪ dilation (Real.exp (J₀.e.sign * (z.1.1.1 + (J₀.box κ).off))) '' v z := fun z =>
      image_union _ _ _
    have HC : Hits C := by
      have h : Hits fun z : S => dilation (Real.exp (J₀.e.sign * (z.1.1.1 + (J₀.box κ).off))) '' v z := by
        have e : (fun z : S => dilation (Real.exp (J₀.e.sign * (z.1.1.1 + (J₀.box κ).off))) '' v z) =
            fun z => (fun u => dilation (Real.exp (J₀.e.sign * (z.1.1.1 + (J₀.box κ).off)))
              (vPoint B σ (vHeight B z.1.2.2.start) u)) '' Icc (0 : ℝ) 1 := by
          funext z
          exact image_image _ _ _
        rw [e]
        exact hits_image (fun z => ((N17_2Rev.continuous_dilation (Real.exp_pos _)).comp (cv z)).continuousOn)
          (fun u _ => measurable_dil ms (mv u))
      rw [show C = _ from funext eC]
      exact HA.union h
    have cC : ∀ z, IsClosed (C z) := fun z => by
      rw [eC]
      exact (cA z).union (((isCompact_vSeg hB _ _).image
        (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed)
    set T : S → Set Sph := fun z => ⋃ t, (z.1.2.1 t).trace with hT
    have HT : Hits T := Hits.iUnion fun t V hV => mc t (measurableSet_trace_meets hV)
    have cT : ∀ z, IsClosed (T z) := fun z => (isCompact_iUnion fun t => isCompact_trace _).isClosed
    set Y : S → Set Sph := fun z => closings J₀ J₁ κ x₀ z.1 with hY
    have HY : Hits Y := by
      refine Hits.iUnion fun t => Hits.union (fun V hV => ?_) (fun V hV => ?_)
      · have h := measurableSet_closing_meets h₀ (x₀.c t) x₀.D₀ t (α := S) (s := fun _ => 0)
          (D := fun z => z.1.1.1) (c := fun z => z.1.2.1 t) measurable_const mD (mc t) hV
        simpa only [image_dil_zero] using h
      · have h := measurableSet_closing_meets h₁ (x₀.c t) x₀.D₁ t (α := S) (s := fun _ => 0)
          (D := fun z => z.1.1.2) (c := fun z => z.1.2.1 t) measurable_const mD' (mc t) hV
        simpa only [image_dil_zero] using h
    have cY : ∀ z, IsClosed (Y z) := fun z => (isCompact_closings h₀ h₁ x₀ _).isClosed
    set Z : S → Set Sph := fun z => closingRays J₀ κ x₀ z.1 with hZ
    have one : ∀ t, Hits (fun z : S => ⋃ P ∈ J₀.flank κ t,
          dilation (Real.exp (J₀.e.sign * (z.1.1.1 - x₀.D₀))) ''
            endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) ∧
        ∀ z : S, IsCompact (⋃ P ∈ J₀.flank κ t,
          dilation (Real.exp (J₀.e.sign * (z.1.1.1 - x₀.D₀))) ''
            endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) := by
      intro t
      cases J₀.flank κ t with
      | none =>
        simp only [Option.mem_def, reduceCtorEq, iUnion_of_empty, iUnion_empty]
        exact ⟨hits_const _, fun _ => isCompact_empty⟩
      | some P =>
        have e : ∀ f : Piece → Set Sph, (⋃ Q ∈ (some P : Option Piece), f Q) = f P := fun f => by
          ext p
          simp
        simp only [e]
        refine ⟨fun V hV => measurableSet_dil_set_meets hV ((mD.sub_const _).const_mul _) _, fun z => ?_⟩
        exact (isCompact_range (continuous_endRay _ _)).image (N17_2Rev.continuous_dilation (Real.exp_pos _))
    have HZ : Hits Z ∧ ∀ z, IsClosed (Z z) :=
      ⟨Hits.iUnion fun t => (one t).1, fun z => (isCompact_iUnion fun t => (one t).2 z).isClosed⟩
    set Zn : S → Set Sph := fun z => ⋃ t ∈ {t : Side | J₀.e.turn '' t.physicalRay = realPt '' Iio 0},
      ⋃ P ∈ J₀.flank κ t, dilation (Real.exp (J₀.e.sign * (z.1.1.1 - x₀.D₀))) ''
        endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish with hZn
    have HZn : Hits Zn ∧ ∀ z, IsClosed (Zn z) := by
      have two : ∀ t, Hits (fun z : S => ⋃ (_ : t ∈ {t : Side | J₀.e.turn '' t.physicalRay = realPt '' Iio 0}),
            ⋃ P ∈ J₀.flank κ t, dilation (Real.exp (J₀.e.sign * (z.1.1.1 - x₀.D₀))) ''
              endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) ∧
          ∀ z : S, IsCompact (⋃ (_ : t ∈ {t : Side | J₀.e.turn '' t.physicalRay = realPt '' Iio 0}),
            ⋃ P ∈ J₀.flank κ t, dilation (Real.exp (J₀.e.sign * (z.1.1.1 - x₀.D₀))) ''
              endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) := fun t => by
        by_cases h : t ∈ {t : Side | J₀.e.turn '' t.physicalRay = realPt '' Iio 0}
        · simp only [h, iUnion_true]
          exact one t
        · simp only [h, iUnion_false]
          exact ⟨hits_const _, fun _ => isCompact_empty⟩
      exact ⟨Hits.iUnion fun t => (two t).1, fun z => (isCompact_iUnion fun t => (two t).2 z).isClosed⟩
    set Q : S → Set Sph := fun z => z.1.2.2.trace with hQ
    have HQ : Hits Q := fun V hV => mP (measurableSet_trace_meets hV)
    have cQ : ∀ z, IsClosed (Q z) := fun z => (isCompact_trace _).isClosed
    have Hs : Hits fun z : S => ({z.1.2.2.start} : Set Sph) := fun V hV => by
      simp only [singleton_inter_nonempty]
      exact (N1_1.measurable_start.comp mP) hV.measurableSet
    set N : S → Set Sph := fun z => closure (J₀.e.near (z.1.1.1 + 8 * J₀.L)) with hN
    have HN : Hits N := hits_closure_near J₀.e (mD.add_const _)
    have ho : IsOpen (half : Set Sph) := N17_2Far.isOpen_half
    -- the clauses
    have free : MeasurableSet {z : S | ∀ i, Disjoint (W z.1 i '' withRails) (A z)} := by
      have e : {z : S | ∀ i, Disjoint (W z.1 i '' withRails) (A z)} =
          ⋂ i, ⋂ n, {z : S | Disjoint (W z.1 i '' fillRect n) (A z)} := by
        ext z
        simp only [← iUnion_fillRect, image_iUnion, disjoint_iUnion_left, mem_iInter, mem_ofPred_eq]
      rw [e]
      refine .iInter fun i => .iInter fun n => ?_
      have sub : fillRect n ⊆ withRails := iUnion_fillRect ▸ subset_iUnion fillRect n
      have co : ∀ z : S, ContinuousOn (W z.1 i) (fillRect n) := fun z => (st.cont z.1 z.2 i).mono sub
      refine measurableSet_disjoint (hits_image co fun b _ => ?_) HA (fun z => ?_) cA
      · exact (st.meas i).comp (measurable_subtype_coe.prodMk measurable_const)
      · exact ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (co z)).isClosed
    have off : MeasurableSet {z : S | Disjoint (C z ∩ half) (T z)} := by
      have e : {z : S | Disjoint (C z ∩ half) (T z)} = {z : S | (C z ∩ T z ∩ half).Nonempty}ᶜ := by
        ext z
        simp only [mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty,
          inter_right_comm]
      rw [e]
      exact ((HC.inter HT cC cT) _ ho).compl
    have CY : Hits fun z => C z ∩ Y z := HC.inter HY cC cY
    have once : MeasurableSet {z : S | (C z ∩ Y z ∩ half).Subsingleton} := measurableSet_subsingleton CY ho
    have onRay : MeasurableSet {z : S | C z ∩ Y z ∩ half ⊆ Z z} := measurableSet_subset CY HZ.1 HZ.2 ho
    have cross : MeasurableSet {z : S | (R.trace ∪ v z) ∩ Q z ⊆ {z.1.2.2.start}} := by
      have H := ((hits_const R.trace).union Hv).inter HQ
        (fun z => (isCompact_trace R).isClosed.union (cv' z)) cQ
      have h := measurableSet_subset H Hs (fun _ => isClosed_singleton) isOpen_univ
      simpa only [inter_univ] using h
    have edge : MeasurableSet {z : S | C z ∩ (half : Set Sph)ᶜ ⊆ N z} := by
      have H := HC.inter (hits_const (half : Set Sph)ᶜ) cC (fun _ => ho.isClosed_compl)
      have h := measurableSet_subset H HN (fun _ => isClosed_closure) isOpen_univ
      simpa only [inter_univ] using h
    have joint : MeasurableSet {z : S | R.trace ∩ v z ⊆ {R.finish}} := by
      have H := (hits_const R.trace).inter Hv (fun _ => (isCompact_trace R).isClosed) cv'
      have h := measurableSet_subset H (hits_const {R.finish}) (fun _ => isClosed_singleton) isOpen_univ
      simpa only [inter_univ] using h
    have negRay : MeasurableSet {z : S | C z ∩ Y z ∩ half ⊆ Zn z} := measurableSet_subset CY HZn.1 HZn.2 ho
    have onStart : MeasurableSet {z : S | (A z ∩ Y z ∩ half).Nonempty →
        ∀ t, dilation (Real.exp (J₀.e.sign * (z.1.1.1 + (J₀.box κ).off))) R.start ∉ flankSet J₀ J₁ κ x₀ z.1 t} :=
      measurable_subtype_coe (measurableSet_start h₀ h₁ x₀ R
        (a := fun z => J₀.e.sign * (z.1.1 + (J₀.box κ).off))
        (((measurable_fst.comp measurable_fst).add_const _).const_mul _))
    have e : {z : S | Good J₀ J₁ κ x₀ W R z.1} =
        {_z : S | R.trace ⊆ J₀.e.near (-(5 * J₀.L))} ∩ {_z : S | R.start ∉ half} ∩
        {_z : S | R.finish ∈ vMid (J₀.box κ).F.box} ∩ {z : S | ∀ i, Disjoint (W z.1 i '' withRails) (A z)} ∩
        {z : S | Disjoint (C z ∩ half) (T z)} ∩ {z : S | (C z ∩ Y z ∩ half).Subsingleton} ∩
        {z : S | C z ∩ Y z ∩ half ⊆ Z z} ∩ {z : S | (R.trace ∪ v z) ∩ Q z ⊆ {z.1.2.2.start}} ∩
        {z : S | C z ∩ (half : Set Sph)ᶜ ⊆ N z} ∩
        {_z : S | R.trace ∩ halfᶜ ⊆ J₀.e.turn '' (realPt '' Iio 0)} ∩ {_z : S | R.Simple} ∩
        {z : S | R.trace ∩ v z ⊆ {R.finish}} ∩ {_z : S | R.trace ∩ halfᶜ ⊆ {R.start}} ∩
        {z : S | C z ∩ Y z ∩ half ⊆ Zn z} ∩
        {z : S | (A z ∩ Y z ∩ half).Nonempty →
          ∀ t, dilation (Real.exp (J₀.e.sign * (z.1.1.1 + (J₀.box κ).off))) R.start ∉ flankSet J₀ J₁ κ x₀ z.1 t} := by
      ext z
      exact ⟨fun g => ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g.near, g.first⟩, g.joinR⟩, g.free⟩, g.offFlanks⟩, g.once⟩, g.onRay⟩, g.cross⟩,
        g.edge⟩, g.side⟩, g.simple⟩, g.joint⟩, g.bdry⟩, g.negRay⟩, g.start⟩,
        fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, l⟩, m⟩, n⟩, o⟩ =>
          ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩⟩
    rw [e]
    exact ((((((((((((((MeasurableSet.const _).inter (MeasurableSet.const _)).inter (MeasurableSet.const _)).inter
      free).inter off).inter once).inter onRay).inter cross).inter edge).inter (MeasurableSet.const _)).inter
      (MeasurableSet.const _)).inter joint).inter (MeasurableSet.const _)).inter negRay).inter onStart
  have e : S ∩ {z | Good J₀ J₁ κ x₀ W R z} = Subtype.val '' {z : S | Good J₀ J₁ κ x₀ W R z.1} := by
    ext z
    constructor
    · rintro ⟨hz, hg⟩
      exact ⟨⟨z, hz⟩, hg, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
  rw [e]
  exact MeasurableSet.subtype_image st.measS key

end Choice
end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.Choice.measStep
#print axioms IGBlueprint.Lib.N11_4.Choice.measurableSet_start
