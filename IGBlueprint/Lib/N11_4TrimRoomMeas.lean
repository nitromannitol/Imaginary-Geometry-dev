import IGBlueprint.Lib.N11_4TrimGeomParts
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N15_6R

/-! # Node 11.4: the records on which `Room` holds form a Borel set

The component of a fixed point in the complement of a closed set which depends on a parameter meets an open set
on a Borel set of parameters, if the closed set does (`hits_component`): the component is the union of the chains
of small connected open sets whose closures miss the closed set.  With this and the tools of
`N11_4TrimChoiceMeas` each field of `Choice.Room` is a Borel condition on the record. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace ChoiceMeas

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := CurveBorel.sphMetric
local instance : LocallyConnectedSpace Sph := SphereTopology.locallyConnectedSpace_sph

variable {α : Type} [MeasurableSpace α]

/-- The components of the basis sets: countably many connected open sets which are still a basis. -/
def cells : Set (Set Sph) :=
  ⋃ B ∈ countableBasis Sph, (fun d => connectedComponentIn B d) '' Classical.choose (exists_countable_dense Sph)

theorem countable_cells : cells.Countable :=
  (countable_countableBasis Sph).biUnion fun _ _ =>
    (Classical.choose_spec (exists_countable_dense Sph)).1.image _

theorem cell_open {C : Set Sph} (h : C ∈ cells) : IsOpen C ∧ IsPreconnected C := by
  obtain ⟨B, hB, d, -, rfl⟩ := mem_iUnion₂.1 h
  exact ⟨((isBasis_countableBasis Sph).isOpen hB).connectedComponentIn, isPreconnected_connectedComponentIn⟩

theorem exists_cell {V : Set Sph} (hV : IsOpen V) {p : Sph} (hp : p ∈ V) :
    ∃ C ∈ cells, p ∈ C ∧ closure C ⊆ V := by
  obtain ⟨B, hB, hpB, hBV⟩ := exists_basis_nbhd hV hp
  have hBo := (isBasis_countableBasis Sph).isOpen hB
  have hC : IsOpen (connectedComponentIn B p) := hBo.connectedComponentIn
  have hD := (Classical.choose_spec (exists_countable_dense Sph)).2
  obtain ⟨d, hdC, hdD⟩ := hD.inter_open_nonempty _ hC ⟨p, mem_connectedComponentIn hpB⟩
  have e : connectedComponentIn B p = connectedComponentIn B d := connectedComponentIn_eq hdC
  refine ⟨connectedComponentIn B p, mem_iUnion₂.2 ⟨B, hB, d, hdD, e.symm⟩, mem_connectedComponentIn hpB, ?_⟩
  exact (closure_mono (connectedComponentIn_subset B p)).trans hBV

/-- A chain of cells from `b` which ends with `C`. -/
inductive Chain (K : Set Sph) (b : Sph) : Set Sph → Prop
  | start {C} : C ∈ cells → b ∈ C → Disjoint (closure C) K → Chain K b C
  | step {C C'} : Chain K b C → C' ∈ cells → (C ∩ C').Nonempty → Disjoint (closure C') K → Chain K b C'

/-- The same as a list, the last cell first. -/
def GoodList (b : Sph) : List (Set Sph) → Prop
  | [] => False
  | [C] => C ∈ cells ∧ b ∈ C
  | C' :: C :: l => GoodList b (C :: l) ∧ C' ∈ cells ∧ (C ∩ C').Nonempty

theorem chain_iff (K : Set Sph) (b : Sph) (C : Set Sph) :
    Chain K b C ↔ ∃ l, GoodList b (C :: l) ∧ ∀ D ∈ C :: l, Disjoint (closure D) K := by
  constructor
  · intro h
    induction h with
    | start hC hb hd =>
      exact ⟨[], ⟨hC, hb⟩, fun D hD => by rw [List.mem_singleton.1 hD]; exact hd⟩
    | step _ hC' hm hd ih =>
      obtain ⟨l, g, m⟩ := ih
      refine ⟨_ :: l, ⟨g, hC', hm⟩, fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | h
      · exact hd
      · exact m D h
  · rintro ⟨l, g, m⟩
    induction l generalizing C with
    | nil => exact .start g.1 g.2 (m C (List.mem_singleton_self _))
    | cons D l ih =>
      exact .step (ih D g.1 fun E hE => m E (List.mem_cons_of_mem _ hE)) g.2.1 g.2.2 (m C List.mem_cons_self)

theorem chain_cell {K b C} (h : Chain K b C) : C ∈ cells ∧ Disjoint (closure C) K := by
  cases h with
  | start hC _ hd => exact ⟨hC, hd⟩
  | step _ hC _ hd => exact ⟨hC, hd⟩

/-- The closure of each cell of a chain lies in the component of `b`. -/
theorem chain_sub {K : Set Sph} {b : Sph} {C : Set Sph} (h : Chain K b C) :
    closure C ⊆ connectedComponentIn Kᶜ b ∧ b ∈ connectedComponentIn Kᶜ b := by
  have key : ∀ C, Chain K b C → ∃ T : Set Sph, IsPreconnected T ∧ b ∈ T ∧ C ⊆ T ∧ T ⊆ Kᶜ := by
    intro C h
    induction h with
    | start hC hb hd =>
      exact ⟨_, (cell_open hC).2, hb, Subset.rfl, fun p hp => disjoint_left.1 hd (subset_closure hp)⟩
    | step _ hC' hm hd ih =>
      obtain ⟨T, hT, hbT, hCT, hTK⟩ := ih
      obtain ⟨q, hq, hq'⟩ := hm
      exact ⟨T ∪ _, hT.union q (hCT hq) hq' (cell_open hC').2, Or.inl hbT, subset_union_right,
        union_subset hTK fun p hp => disjoint_left.1 hd (subset_closure hp)⟩
  obtain ⟨T, hT, hbT, hCT, hTK⟩ := key C h
  have hTS := hT.subset_connectedComponentIn hbT hTK
  refine ⟨?_, hTS hbT⟩
  obtain ⟨hC, hd⟩ := chain_cell h
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  have h1 : closure C ⊆ connectedComponentIn Kᶜ q :=
    (cell_open hC).2.closure.subset_connectedComponentIn (subset_closure hq) fun p hp => disjoint_left.1 hd hp
  rwa [← connectedComponentIn_eq (hTS (hCT hq))] at h1

theorem comp_cover {K : Set Sph} (hK : IsClosed K) {b : Sph} {p : Sph} (hp : p ∈ connectedComponentIn Kᶜ b) :
    ∃ C, Chain K b C ∧ p ∈ C := by
  have hbK : b ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩
  set W : Set Sph := ⋃ C ∈ {C | Chain K b C}, C with hW
  have hWo : IsOpen W := isOpen_biUnion fun C hC => (cell_open (chain_cell hC).1).1
  have h1 : (connectedComponentIn Kᶜ b ∩ W).Nonempty := by
    obtain ⟨C, hC, hbC, hCK⟩ := exists_cell hK.isOpen_compl hbK
    exact ⟨b, mem_connectedComponentIn hbK,
      mem_iUnion₂.2 ⟨C, Chain.start hC hbC (disjoint_left.2 fun _ h => hCK h), hbC⟩⟩
  have h2 : closure W ∩ connectedComponentIn Kᶜ b ⊆ W := by
    rintro q ⟨hqW, hqS⟩
    obtain ⟨C', hC', hqC, hCK⟩ := exists_cell hK.isOpen_compl (connectedComponentIn_subset _ _ hqS)
    obtain ⟨r, hrC, hrW⟩ := mem_closure_iff.1 hqW C' (cell_open hC').1 hqC
    obtain ⟨C, hC, hrC'⟩ := mem_iUnion₂.1 hrW
    exact mem_iUnion₂.2 ⟨C', Chain.step hC hC' ⟨r, hrC', hrC⟩ (disjoint_left.2 fun _ h => hCK h), hqC⟩
  have := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hWo h1 h2
  obtain ⟨C, hC, hpC⟩ := mem_iUnion₂.1 (this hp)
  exact ⟨C, hC, hpC⟩

theorem measurableSet_chain {K : α → Set Sph} (hK : Hits K) (cK : ∀ z, IsClosed (K z)) (b : Sph)
    (P : Set Sph → α → Prop) (hP : ∀ C ∈ cells, MeasurableSet {z | P C z}) :
    MeasurableSet {z | ∃ C, Chain (K z) b C ∧ P C z} := by
  have : Countable cells := countable_cells.to_subtype
  have e : {z | ∃ C, Chain (K z) b C ∧ P C z} = ⋃ C : cells, ⋃ l : List cells,
      ⋃ _ : GoodList b ((C : Set Sph) :: l.map Subtype.val),
        (⋂ D ∈ C :: l, {z | Disjoint (closure (D : Set Sph)) (K z)}) ∩ {z | P C z} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨C, hC, hPC⟩
      obtain ⟨l, g, m⟩ := (chain_iff _ _ _).1 hC
      have hl : ∀ (l : List (Set Sph)) (C), GoodList b (C :: l) → ∀ D ∈ C :: l, D ∈ cells := by
        intro l
        induction l with
        | nil =>
          intro C g D hD
          rw [List.mem_singleton.1 hD]
          exact g.1
        | cons E l ih =>
          intro C g D hD
          rcases List.mem_cons.1 hD with rfl | h
          · exact g.2.1
          · exact ih E g.1 D h
      have hC' := hl l C g C List.mem_cons_self
      lift l to List cells using fun D hD => hl l C g D (List.mem_cons_of_mem _ hD) with l'
      refine ⟨⟨C, hC'⟩, l', g, fun D hD => ?_, hPC⟩
      refine m D ?_
      rcases List.mem_cons.1 hD with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
    · rintro ⟨C, l, g, m, hPC⟩
      refine ⟨C, (chain_iff _ _ _).2 ⟨_, g, fun D hD => ?_⟩, hPC⟩
      rcases List.mem_cons.1 hD with rfl | h
      · exact m C List.mem_cons_self
      · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 h
        exact m E (List.mem_cons_of_mem _ hE)
  rw [e]
  refine .iUnion fun C => .iUnion fun l => .iUnion fun _ => .inter ?_ (hP C C.2)
  refine MeasurableSet.biInter (List.finite_toSet (C :: l)).countable fun D _ => ?_
  exact measurableSet_disjoint (hits_const _) hK (fun _ => isClosed_closure) cK

/-- **The component of `b` off a closed set which depends on a parameter.** -/
theorem hits_component {K : α → Set Sph} (hK : Hits K) (cK : ∀ z, IsClosed (K z)) (b : Sph) :
    Hits fun z => connectedComponentIn (K z)ᶜ b := fun V _ => by
  have e : {z | (connectedComponentIn (K z)ᶜ b ∩ V).Nonempty} =
      {z | ∃ C, Chain (K z) b C ∧ (C ∩ V).Nonempty} := by
    ext z
    constructor
    · rintro ⟨p, hp, hpV⟩
      obtain ⟨C, hC, hpC⟩ := comp_cover (cK z) hp
      exact ⟨C, hC, p, hpC, hpV⟩
    · rintro ⟨C, hC, p, hpC, hpV⟩
      exact ⟨p, (chain_sub hC).1 (subset_closure hpC), hpV⟩
  rw [e]
  exact measurableSet_chain hK cK b (fun C _ => (C ∩ V).Nonempty) fun _ _ => MeasurableSet.const _

/-- The same component meets a closed set which depends on the parameter. -/
theorem measurableSet_component_meets {K Y : α → Set Sph} (hK : Hits K) (cK : ∀ z, IsClosed (K z))
    (hY : Hits Y) (cY : ∀ z, IsClosed (Y z)) (b : Sph) :
    MeasurableSet {z | (Y z ∩ connectedComponentIn (K z)ᶜ b).Nonempty} := by
  have e : {z | (Y z ∩ connectedComponentIn (K z)ᶜ b).Nonempty} =
      {z | ∃ C, Chain (K z) b C ∧ ¬ Disjoint (closure C) (Y z)} := by
    ext z
    constructor
    · rintro ⟨p, hpY, hp⟩
      obtain ⟨C, hC, hpC⟩ := comp_cover (cK z) hp
      exact ⟨C, hC, not_disjoint_iff.2 ⟨p, subset_closure hpC, hpY⟩⟩
    · rintro ⟨C, hC, h⟩
      obtain ⟨p, hpC, hpY⟩ := not_disjoint_iff.1 h
      exact ⟨p, hpY, (chain_sub hC).1 hpC⟩
  rw [e]
  exact measurableSet_chain hK cK b _ fun _ _ =>
    (measurableSet_disjoint (hits_const _) hY (fun _ => isClosed_closure) cY).compl

theorem hits_closure {F : α → Set Sph} (h : Hits F) : Hits fun z => closure (F z) := fun V hV => by
  have e : {z | (closure (F z) ∩ V).Nonempty} = {z | (F z ∩ V).Nonempty} := by
    ext z
    exact closure_inter_open_nonempty_iff hV
  rw [e]
  exact h V hV

/-- A point lies in the closure of the set. -/
theorem measurableSet_mem_closure {F : α → Set Sph} (h : Hits F) (q : Sph) :
    MeasurableSet {z | q ∈ closure (F z)} := by
  have e : {z | q ∈ closure (F z)} = {z | Disjoint ({q} : Set Sph) (closure (F z))}ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, disjoint_singleton_left, not_not]
  rw [e]
  exact (measurableSet_disjoint (hits_const _) (hits_closure h) (fun _ => isClosed_singleton)
    fun _ => isClosed_closure).compl

/-- A compact set of the sphere under a dilation with a measurable exponent. -/
theorem hits_dil {s : α → ℝ} (hs : Measurable s) {X : Set Sph} (hX : IsCompact X) :
    Hits fun z => dilation (Real.exp (s z)) '' X :=
  hits_image (K := X) (f := fun z p => dilation (Real.exp (s z)) p)
    (fun _ => (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn)
    fun p _ => measurable_dil hs measurable_const

/-- A closed set which depends on the parameter misses a dilated countable union of compact sets. -/
theorem measurableSet_disjoint_sigma {F : α → Set Sph} (h : Hits F) (cF : ∀ z, IsClosed (F z)) {s : α → ℝ}
    (hs : Measurable s) {N : Set Sph} (hN : IsSigmaCompact N) :
    MeasurableSet {z | Disjoint (F z) (dilation (Real.exp (s z)) '' N)} := by
  obtain ⟨K, hK, e⟩ := hN
  have e' : {z | Disjoint (F z) (dilation (Real.exp (s z)) '' N)} =
      ⋂ n, {z | Disjoint (F z) (dilation (Real.exp (s z)) '' K n)} := by
    ext z
    simp only [← e, image_iUnion, disjoint_iUnion_right, mem_iInter, mem_ofPred_eq]
  rw [e']
  exact .iInter fun n => measurableSet_disjoint h (hits_dil hs (hK n)) cF
    fun _ => ((hK n).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

/-- Near `0` on the left a continuous arc stays off the closure of the set. -/
theorem measurableSet_eventually_off {F : α → Set Sph} (h : Hits F) {g : ℝ → Sph} (hg : Continuous g) :
    MeasurableSet {z | ∀ᶠ r in 𝓝[<] (0 : ℝ), g r ∉ closure (F z)} := by
  have e : {z | ∀ᶠ r in 𝓝[<] (0 : ℝ), g r ∉ closure (F z)} =
      ⋃ n : ℕ, ⋂ m : ℕ, {z | Disjoint (closure (F z)) (g '' Icc (-(1 / (n + 1))) (-(1 / (n + 1)) / (m + 1)))} := by
    ext z
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hz
      obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (show l < 0 from hl))
      refine ⟨n, fun m => disjoint_left.2 ?_⟩
      rintro p hp ⟨r, hr, rfl⟩
      refine hsub ⟨by linarith [hr.1], lt_of_le_of_lt hr.2 ?_⟩ hp
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
    · rintro ⟨n, hn⟩
      have ha : (0 : ℝ) < 1 / (n + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos ha)] with r hr hmem
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (n + 1) / (-r) : ℝ)
      have h0 : 0 < -r := neg_pos.2 hr.2
      have h1 : 1 / (n + 1) / (m + 1 : ℝ) < -r := by
        rw [div_lt_iff₀ h0] at hm
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
        nlinarith
      refine disjoint_left.1 (hn m) hmem ⟨r, ⟨hr.1.le, ?_⟩, rfl⟩
      rw [neg_div]
      linarith
  rw [e]
  refine .iUnion fun n => .iInter fun m => ?_
  have c : IsCompact (g '' Icc (-(1 / (n + 1))) (-(1 / (n + 1)) / (m + 1))) := isCompact_Icc.image hg
  exact measurableSet_disjoint (hits_closure h) (hits_const _) (fun _ => isClosed_closure) fun _ => c.isClosed

/-- The closure meets a dilated countable union of compact sets only in the closed set `G z`. -/
theorem measurableSet_closure_inter_sigma {F G : α → Set Sph} (hF : Hits F) (hG : Hits G)
    (cG : ∀ z, IsClosed (G z)) {s : α → ℝ} (hs : Measurable s) {N : Set Sph} (hN : IsSigmaCompact N) :
    MeasurableSet {z | closure (F z) ∩ dilation (Real.exp (s z)) '' N ⊆ G z} := by
  obtain ⟨K, hK, e⟩ := hN
  have e' : {z | closure (F z) ∩ dilation (Real.exp (s z)) '' N ⊆ G z} =
      ⋂ n, {z | (closure (F z) ∩ dilation (Real.exp (s z)) '' K n) ∩ univ ⊆ G z} := by
    ext z
    simp only [← e, image_iUnion, inter_iUnion, iUnion_subset_iff, inter_univ, mem_iInter, mem_ofPred_eq]
  rw [e']
  have c : ∀ n z, IsClosed (dilation (Real.exp (s z)) '' K n) := fun n z =>
    ((hK n).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
  exact .iInter fun n => measurableSet_subset
    (Hits.inter (hits_closure hF) (hits_dil hs (hK n)) (fun _ => isClosed_closure) (c n)) hG cG isOpen_univ

theorem isOpen_low (h : ℝ) : IsOpen {p : Sph | low h p} := by
  have e : {p : Sph | low h p} = pt '' ball (0 : ℂ) (Real.exp h) := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      constructor
      · rintro (h0 | ⟨h0, -⟩)
        · exact absurd h0 (OnePoint.infty_ne_coe _)
        · exact absurd rfl h0
      · rintro ⟨w, -, hw⟩
        exact absurd hw (OnePoint.coe_ne_infty _)
    | coe w =>
      have key : w = 0 ∨ Real.log ‖w‖ < h ↔ ‖w‖ < Real.exp h := by
        rcases eq_or_ne w 0 with rfl | hw
        · simp [Real.exp_pos]
        · rw [Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)]
          simp [hw]
      constructor
      · intro hp
        refine ⟨w, mem_ball_zero_iff.2 (key.1 ?_), rfl⟩
        rcases hp with h0 | ⟨-, h0⟩
        · exact Or.inl (OnePoint.coe_injective h0)
        · exact Or.inr h0
      · rintro ⟨v, hv, e⟩
        obtain rfl : v = w := OnePoint.coe_injective e
        rcases key.2 (mem_ball_zero_iff.1 hv) with h0 | h0
        · exact Or.inl (congrArg pt h0)
        · exact Or.inr ⟨OnePoint.coe_ne_infty _, h0⟩
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

theorem measurableSet_forall_mem {β : Type*} (o : Option β) {Q : β → α → Prop}
    (h : ∀ P, MeasurableSet {z | Q P z}) : MeasurableSet {z | ∀ P ∈ o, Q P z} := by
  cases o with
  | none =>
    have e : {z | ∀ P ∈ (none : Option β), Q P z} = univ := by
      ext
      simp
    rw [e]
    exact .univ
  | some P =>
    have e : {z | ∀ P' ∈ some P, Q P' z} = {z | Q P z} := by
      ext
      simp
    rw [e]
    exact h P

end ChoiceMeas

namespace Choice
open ChoiceMeas

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := CurveBorel.sphMetric

/-- The crossings of a box form a Borel set of curves. -/
theorem measurableSet_across {B : EndBox} (hB : B.valid) : MeasurableSet {c : Curve | B.across c} := by
  set R : Set ℂ := Icc 0 2 ×ℂ Icc (-1) 1 with hR
  set E : Set ℂ := Icc 0 2 ×ℂ {-1, 1} with hE
  have hRf : R ⊆ EndBox.frame := fun z hz => by
    obtain ⟨⟨a, b⟩, c, d⟩ := hz
    exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hER : E ⊆ R := fun z hz => ⟨hz.1, by
    show z.im ∈ Icc (-1 : ℝ) 1
    rcases hz.2 with h | h
    · rw [h]; exact ⟨le_rfl, by norm_num⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨by norm_num, le_rfl⟩⟩
  have cR : IsCompact (B.F '' R) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hB.1.mono hRf)
  have cE : IsCompact (B.F '' E) :=
    (isCompact_Icc.reProdIm ((Set.toFinite ({-1, 1} : Set ℝ)).isCompact)).image_of_continuousOn
      (hB.1.mono (hER.trans hRf))
  have eS : B.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2} = B.F '' R \ B.F '' E := by
    rw [← (hB.2.1.mono hRf).image_diff_subset hER]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨hf, hs⟩, hr⟩
      have h := abs_lt.1 hs
      refine ⟨⟨hr, h.1.le, h.2.le⟩, fun hz => ?_⟩
      rcases hz.2 with e | e
      · exact absurd h.1 (by rw [e]; exact lt_irrefl _)
      · exact absurd h.2 (by rw [mem_singleton_iff.1 e]; exact lt_irrefl _)
    · rintro ⟨hz, hne⟩
      have h1 : z.im ≠ -1 := fun h => hne ⟨hz.1, Or.inl h⟩
      have h2 : z.im ≠ 1 := fun h => hne ⟨hz.1, Or.inr h⟩
      exact ⟨⟨hRf hz, abs_lt.2 ⟨lt_of_le_of_ne hz.2.1 h1.symm, lt_of_le_of_ne hz.2.2 h2⟩⟩, hz.1⟩
  have line : ∀ x : ℝ, IsClosed (B.line x) := fun x => by
    have hf : IsCompact EndBox.frame := by
      have e : EndBox.frame = Icc (-4) 5 ×ℂ Icc (-4) 4 := by
        ext z
        simp only [EndBox.frame, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc, abs_le]
      rw [e]
      exact isCompact_Icc.reProdIm isCompact_Icc
    have h : IsCompact {z ∈ EndBox.frame | z.re = x} :=
      hf.inter_right (isClosed_eq Complex.continuous_re continuous_const)
    exact (h.image_of_continuousOn (hB.1.mono fun z hz => hz.1)).isClosed
  have cV : IsClosed (B.v ∪ B.w) := (line 0).union (line 2)
  have tr : Hits fun c : Curve => c.trace := fun V hV => measurableSet_trace_meets hV
  have ct : ∀ c : Curve, IsClosed c.trace := fun c => (isCompact_trace c).isClosed
  have ends : Hits fun c : Curve => ({c.start, c.finish} : Set Sph) := fun V hV => by
    have e : {c : Curve | (({c.start, c.finish} : Set Sph) ∩ V).Nonempty} =
        Curve.start ⁻¹' V ∪ Curve.finish ⁻¹' V := by
      ext c
      constructor
      · rintro ⟨p, h | h, hp⟩
        · exact Or.inl (show c.start ∈ V from h ▸ hp)
        · exact Or.inr (show c.finish ∈ V from mem_singleton_iff.1 h ▸ hp)
      · rintro (h | h)
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
    rw [e]
    exact (N1_1.measurable_start hV.measurableSet).union (N1_1.measurable_finish hV.measurableSet)
  have m : MeasurableSet {c : Curve | c.trace ∩ (B.v ∪ B.w) ∩ univ ⊆ {c.start, c.finish}} :=
    measurableSet_subset (Hits.inter tr (hits_const _) ct fun _ => cV) ends
      (fun c => (Set.toFinite ({c.start, c.finish} : Set Sph)).isClosed) isOpen_univ
  have e : {c : Curve | B.across c} = {c | c.Simple} ∩ (Curve.start ⁻¹' B.v) ∩ (Curve.finish ⁻¹' B.w) ∩
      ({c | c.trace ⊆ B.F '' R} ∩ {c | Disjoint c.trace (B.F '' E)}) ∩
      {c | c.trace ∩ (B.v ∪ B.w) ∩ univ ⊆ {c.start, c.finish}} := by
    ext c
    have key : c.Simple → (Disjoint c.openTrace (B.v ∪ B.w) ↔
        c.trace ∩ (B.v ∪ B.w) ∩ univ ⊆ {c.start, c.finish}) := by
      intro hs
      rw [inter_univ]
      constructor
      · rintro h p ⟨⟨u, hu, rfl⟩, hp⟩
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · exact Or.inl (by rw [← h0]; rfl)
        rcases eq_or_lt_of_le hu.2 with h1 | h1
        · exact Or.inr (by rw [h1]; rfl)
        exact absurd hp (disjoint_left.1 h (mem_image_of_mem _ ⟨h0, h1⟩))
      · intro h
        rw [disjoint_left]
        rintro p ⟨u, hu, rfl⟩ hp
        have hu' : u ∈ unitInterval := Ioo_subset_Icc_self hu
        rcases h ⟨mem_image_of_mem _ hu', hp⟩ with e | e
        · exact hu.1.ne' (hs hu' unitInterval.zero_mem e)
        · exact hu.2.ne (hs hu' unitInterval.one_mem (mem_singleton_iff.1 e))
    have sub : c.trace ⊆ B.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2} ↔
        c.trace ⊆ B.F '' R ∧ Disjoint c.trace (B.F '' E) := by
      rw [eS, subset_sdiff]
    constructor
    · rintro ⟨hs, hv, hw, ht, ho⟩
      exact ⟨⟨⟨⟨hs, hv⟩, hw⟩, sub.1 ht⟩, (key hs).1 ho⟩
    · rintro ⟨⟨⟨⟨hs, hv⟩, hw⟩, ht⟩, ho⟩
      exact ⟨hs, hv, hw, sub.2 ht, (key hs).2 ho⟩
  rw [e]
  have mV : MeasurableSet {c : Curve | c.trace ⊆ B.F '' R} := by
    have e : {c : Curve | c.trace ⊆ B.F '' R} = {c | (c.trace ∩ (B.F '' R)ᶜ).Nonempty}ᶜ := by
      ext c
      simp only [mem_compl_iff, mem_ofPred_eq, inter_compl_nonempty_iff, not_not]
    rw [e]
    exact (measurableSet_trace_meets cR.isClosed.isOpen_compl).compl
  exact (((N15_6P.measurableSet_simple.inter (N1_1.measurable_start (line 0).measurableSet)).inter
    (N1_1.measurable_finish (line 2).measurableSet)).inter
    (mV.inter (measurableSet_disjoint tr (hits_const _) ct fun _ => cE.isClosed))).inter m

instance : Finite Side := by
  refine Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => ?_
  cases s
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

theorem continuous_turn (e : End) : Continuous e.turn := by
  unfold End.turn
  split
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

theorem continuous_turnRay (e : End) : Continuous fun r : ℝ => e.turn (realPt r) :=
  (continuous_turn e).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem isOpen_near (e : End) (d : ℝ) : IsOpen (e.near d) :=
  (isOpen_low (-d)).preimage (continuous_turn e)

theorem isSigmaCompact_nearRay (e : End) (d : ℝ) : IsSigmaCompact (e.near d ∩ e.turn '' (realPt '' Iio 0)) := by
  set g := fun r : ℝ => e.turn (realPt r) with hg
  have hU : IsOpen (Iio 0 ∩ g ⁻¹' e.near d) := isOpen_Iio.inter ((isOpen_near e d).preimage (continuous_turnRay e))
  have : LocallyCompactSpace ↥(Iio 0 ∩ g ⁻¹' e.near d) := hU.locallyCompactSpace
  have h : IsSigmaCompact (Iio 0 ∩ g ⁻¹' e.near d) := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  have e' : e.near d ∩ e.turn '' (realPt '' Iio 0) = g '' (Iio 0 ∩ g ⁻¹' e.near d) := by
    rw [image_inter_preimage, inter_comm, image_image]
  rw [e']
  exact h.image (continuous_turnRay e)

section
variable (J₀ J₁ : Junction) (x₀ : MidChord)

theorem measurable_midS : Measurable (midS J₁ .redraw) := by
  unfold midS
  exact (((measurable_snd.comp measurable_fst).add_const _).const_mul _).neg

theorem measurable_midT : Measurable (midT J₀ J₁ .redraw) := by
  unfold midT
  exact (((measurable_fst.comp measurable_fst).add_const _).const_mul _).add (measurable_midS J₁)

theorem measurable_flank (t : Side) : Measurable fun z : MidRec => z.2.1 t :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)

variable {J₀ J₁}

theorem isClosed_seenFlank (h₀ : FlankBoxes J₀ .redraw) (h₁ : FlankBoxes J₁ .redraw) (z : MidRec) (t : Side) :
    IsClosed (seenFlank J₀ J₁ x₀ z t) :=
  ((((isCompact_trace _).union (isCompact_closing h₀ _ _ _ _ _)).union
    (isCompact_closing h₁ _ _ _ _ _)).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

theorem hits_seenFlank (h₀ : FlankBoxes J₀ .redraw) (h₁ : FlankBoxes J₁ .redraw) (t : Side) :
    Hits fun z => seenFlank J₀ J₁ x₀ z t := by
  have mc := measurable_flank t
  have ms := measurable_midS J₁
  have htr : Hits fun z : MidRec => dilation (Real.exp (midS J₁ .redraw z)) '' (z.2.1 t).trace := by
    have e : (fun z : MidRec => dilation (Real.exp (midS J₁ .redraw z)) '' (z.2.1 t).trace) =
        fun z => (fun u => dilation (Real.exp (midS J₁ .redraw z)) ((z.2.1 t).run u)) '' unitInterval := by
      funext z
      rw [Curve.trace, image_image]
    rw [e]
    refine hits_image (fun z => ?_) fun u _ => ?_
    · exact (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn (N1_2.continuousOn_run _)
    · exact measurable_dil ms ((N1_1.measurable_run u).comp mc)
  have hcl : ∀ (J : Junction) (h : FlankBoxes J .redraw) (c₀ : Curve) (D₀ : ℝ) (D : MidRec → ℝ), Measurable D →
      Hits fun z : MidRec => dilation (Real.exp (midS J₁ .redraw z)) '' closing J .redraw c₀ D₀ (D z) t (z.2.1 t) :=
    fun J h c₀ D₀ D hD V hV => measurableSet_closing_meets h c₀ D₀ t ms hD mc hV
  have e : (fun z => seenFlank J₀ J₁ x₀ z t) = fun z =>
      dilation (Real.exp (midS J₁ .redraw z)) '' (z.2.1 t).trace ∪
      dilation (Real.exp (midS J₁ .redraw z)) '' closing J₀ .redraw (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
      dilation (Real.exp (midS J₁ .redraw z)) '' closing J₁ .redraw (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) := by
    funext z
    simp only [seenFlank, flankSet, image_union]
  rw [e]
  exact (htr.union (hcl J₀ h₀ _ _ _ (measurable_fst.comp measurable_fst))).union
    (hcl J₁ h₁ _ _ _ (measurable_snd.comp measurable_fst))

theorem isCompact_frame : IsCompact EndBox.frame := by
  have e : EndBox.frame = Icc (-4) 5 ×ℂ Icc (-4) 4 := by
    ext z
    simp only [EndBox.frame, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc, abs_le]
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem isCompact_boxArea {B : EndBox} (hB : B.valid) : IsCompact B.area :=
  isCompact_frame.image_of_continuousOn hB.1

theorem isClosed_seenBox (hB : (J₀.box .redraw).F.box.valid) (z : MidRec) : IsClosed (seenBox J₀ J₁ z) :=
  ((isCompact_boxArea hB).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

theorem hits_seenBox (hB : (J₀.box .redraw).F.box.valid) : Hits fun z => seenBox J₀ J₁ z :=
  hits_dil (measurable_midT J₀ J₁) (isCompact_boxArea hB)

/-- The closed set whose complement holds `bare`. -/
theorem hits_cut (h₀ : FlankBoxes J₀ .redraw) (h₁ : FlankBoxes J₁ .redraw) :
    Hits (fun z => halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ z t) ∧
      ∀ z, IsClosed (halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ z t) := by
  have ho : IsOpen half := OnePoint.isOpenMap_coe _ N1_1.isOpen_H
  exact ⟨(hits_const _).union (Hits.iUnion fun t => hits_seenFlank x₀ h₀ h₁ t), fun z =>
    ho.isClosed_compl.union (isClosed_iUnion_of_finite fun t => isClosed_seenFlank x₀ h₀ h₁ z t)⟩

theorem hits_bare (h₀ : FlankBoxes J₀ .redraw) (h₁ : FlankBoxes J₁ .redraw) :
    Hits fun z => bare J₀ J₁ x₀ z :=
  hits_component (hits_cut x₀ h₀ h₁).1 (hits_cut x₀ h₀ h₁).2 _

/-- **The records on which `Room` holds form a Borel set.** -/
theorem measurableSet_room (h₀ : FlankBoxes J₀ .redraw) (h₁ : FlankBoxes J₁ .redraw)
    (hB : (J₀.box .redraw).F.box.valid) : MeasurableSet {z | Room J₀ J₁ x₀ z} := by
  have hS := fun t => hits_seenFlank x₀ h₀ h₁ t
  have cS := fun t z => isClosed_seenFlank (J₀ := J₀) (J₁ := J₁) x₀ h₀ h₁ z t
  have hX := hits_seenBox (J₀ := J₀) (J₁ := J₁) hB
  have cX := isClosed_seenBox (J₀ := J₀) (J₁ := J₁) hB
  have hbare := hits_bare x₀ h₀ h₁
  have mT := measurable_midT J₀ J₁
  have tr : ∀ t : Side, Hits fun z : MidRec => (z.2.1 t).trace := fun t V hV =>
    measurable_flank t (measurableSet_trace_meets hV)
  have ct : ∀ (t : Side) (z : MidRec), IsClosed (z.2.1 t).trace := fun _ _ => (isCompact_trace _).isClosed
  have mA : MeasurableSet {z : MidRec | (J₀.box .redraw).F.box.across z.2.2} :=
    (measurableSet_across hB).preimage (measurable_snd.comp measurable_snd)
  have mS : MeasurableSet {z : MidRec | ∀ t, (z.2.1 t).Simple} := by
    rw [setOf_forall]
    exact .iInter fun t => N15_6P.measurableSet_simple.preimage (measurable_flank t)
  have mO : MeasurableSet {z : MidRec | ∀ t, pt 0 ∉ (z.2.1 t).trace ∧ pole ∉ (z.2.1 t).trace} := by
    have e : {z : MidRec | ∀ t, pt 0 ∉ (z.2.1 t).trace ∧ pole ∉ (z.2.1 t).trace} =
        ⋂ t, {z : MidRec | Disjoint ({pt 0, pole} : Set Sph) (z.2.1 t).trace} := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq, disjoint_insert_left, disjoint_singleton_left]
    rw [e]
    exact .iInter fun t => measurableSet_disjoint (hits_const _) (tr t)
      (fun _ => (Set.toFinite ({pt 0, pole} : Set Sph)).isClosed) (ct t)
  have mW : MeasurableSet {z : MidRec | ∀ t, J₀.flank .redraw t = none ∨ J₁.flank .redraw t = none →
      ((z.2.1 t).trace ∩ halfᶜ).Nonempty} := by
    simp only [setOf_forall]
    refine .iInter fun t => .iInter fun _ => ?_
    have e : {z : MidRec | ((z.2.1 t).trace ∩ halfᶜ).Nonempty} = {z | Disjoint (z.2.1 t).trace halfᶜ}ᶜ := by
      ext z
      simp only [mem_compl_iff, mem_ofPred_eq, not_disjoint_iff_nonempty_inter]
    rw [e]
    exact (measurableSet_disjoint (tr t) (hits_const _) (ct t)
      fun _ => (OnePoint.isOpenMap_coe _ N1_1.isOpen_H).isClosed_compl).compl
  have mN : MeasurableSet {z : MidRec | ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
      ∀ P ∈ J₀.flank .redraw t, (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Iio 0), J₀.e.turn (realPt r) ∉ closure (bare J₀ J₁ x₀ z)} := by
    simp only [setOf_forall (ι := Side), setOf_forall (ι := _ '' _ = _)]
    refine .iInter fun t => .iInter fun _ => measurableSet_forall_mem _ fun P => ?_
    simp only [setOf_forall]
    exact .iInter fun _ => measurableSet_eventually_off hbare (continuous_turnRay J₀.e)
  have mR : MeasurableSet {z : MidRec | ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
      ∀ P ∈ J₀.flank .redraw t, (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
      closure (bare J₀ J₁ x₀ z) ∩ dilation (Real.exp (midT J₀ J₁ .redraw z)) ''
        (J₀.e.near (-(5 * J₀.L)) ∩ J₀.e.turn '' (realPt '' Iio 0)) ⊆ ⋃ t', seenFlank J₀ J₁ x₀ z t'} := by
    simp only [setOf_forall (ι := Side), setOf_forall (ι := _ '' _ = _)]
    refine .iInter fun t => .iInter fun _ => measurableSet_forall_mem _ fun P => ?_
    simp only [setOf_forall]
    exact .iInter fun _ => measurableSet_closure_inter_sigma hbare (Hits.iUnion hS)
        (fun z => isClosed_iUnion_of_finite fun t => cS t z) mT (isSigmaCompact_nearRay _ _)
  have mBF : MeasurableSet {z : MidRec | ∀ t, Disjoint (seenFlank J₀ J₁ x₀ z t) (seenBox J₀ J₁ z)} := by
    rw [setOf_forall]
    exact .iInter fun t => measurableSet_disjoint (hS t) hX (cS t) cX
  have mPF : MeasurableSet {z : MidRec | ∀ t, pt (midBasePoint J₁ .redraw) ∉ seenFlank J₀ J₁ x₀ z t} := by
    simp only [setOf_forall, ← disjoint_singleton_left]
    exact .iInter fun t => measurableSet_disjoint (hits_const _) (hS t) (fun _ => isClosed_singleton) (cS t)
  have mPB : MeasurableSet {z : MidRec | pt (midBasePoint J₁ .redraw) ∉ seenBox J₀ J₁ z} := by
    simp only [← disjoint_singleton_left]
    exact measurableSet_disjoint (hits_const _) hX (fun _ => isClosed_singleton) cX
  have mPN : MeasurableSet {z : MidRec | pt (midBasePoint J₁ .redraw) ∉
      dilation (Real.exp (midT J₀ J₁ .redraw z)) '' J₀.e.near (-(5 * J₀.L))} := by
    simp only [mem_dil_exp_iff]
    exact ((isOpen_near _ _).measurableSet.preimage (measurable_dil mT.neg measurable_const)).compl
  have mM : MeasurableSet {z : MidRec | (seenBox J₀ J₁ z ∩ bare J₀ J₁ x₀ z).Nonempty} :=
    measurableSet_component_meets (hits_cut x₀ h₀ h₁).1 (hits_cut x₀ h₀ h₁).2 hX cX _
  have m0 := measurableSet_mem_closure hbare (J₀.e.turn (pt 0))
  have m1 := measurableSet_mem_closure hbare (J₁.e.turn (pt 0))
  have e : {z | Room J₀ J₁ x₀ z} = _ := Set.ext fun z =>
    show Room J₀ J₁ x₀ z ↔ z ∈ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ ∩ _ from
      ⟨fun r => ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r.across, r.flankSimple⟩, r.flankOff⟩, r.flankWall⟩, r.flankNeg⟩, r.flankOffRay⟩,
        r.boxOff⟩, r.baseFlank⟩, r.baseBox⟩, r.baseNear⟩, r.meetsBox⟩, r.atFirst⟩, r.atOther⟩,
      fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, l⟩, m⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩⟩
  rw [e]
  exact (((((((((((mA.inter mS).inter mO).inter mW).inter mN).inter mR).inter mBF).inter mPF).inter mPB).inter
    mPN).inter mM).inter m0).inter m1

end

/-- **It is enough that `Room` holds on the trimmed records**: the Borel set is the set of `Room`. -/
theorem roomFactsStep_of (h : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Room J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) :
    RoomFactsStep := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st h₀ h₁ hρ
  refine ⟨{z | Room J₀ J₁ x₀ z}, ?_, h _ _ _ _ _ _ _ _ _ _ _ st h₀ h₁ hρ, fun _ hz => hz⟩
  exact measurableSet_room x₀ (flankBoxes st.ends.ok₀ .redraw) (flankBoxes st.ends.ok₁ .redraw)
    (box_valid st.ends.ok₀ st.allows₀).1

end Choice
end IGBlueprint.Lib.N11_4
