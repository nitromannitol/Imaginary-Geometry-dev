import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.S81Ends
section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

/-- The clause of `marked` with the ray, for a cut that has all the other clauses, is an analytic condition on the cut.
Used the author (`GrowthAnalytic` of 79.1, for the grown cut) and the author (`GoodBorel` of the selector). -/
def RayAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ((∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ↔ ∃ y, (I, y) ∈ Q)


/-- The clauses of `marked` other than the ray form an analytic set of cuts. -/
def MapAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, (I.outer.good ∧ I.fill ⊆ I.outer.region ∧ IsCompact I.fill ∧ 0 < I.modulus ∧
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region ∧ I.logPoint (I.driver*Complex.I) = I.stub.finish ∧
      I.force-I.driver ∈ Icc 0 fullTurn ∧ I.fits) ↔ ∃ y, (I, y) ∈ Q

end IGBlueprint.Piece
end Piece


/-! # The marked cuts with matched outer data are null measurable

`goodBorelAE` is the weak form of `GoodBorel`. It takes two pieces as hypotheses: `RayAnalytic` (the clause "there is a
generated ray", copied from `lead/pieces/P31_rayAnalytic.lean`) and `MapAnalytic` (all other clauses of `marked`). -/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.QGood

open IGBlueprint

/-! ## Projections of measurable sets -/

/-- `S` is the projection of a measurable set along a standard Borel space. -/
def Proj {X : Type} [MeasurableSpace X] (S : Set X) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (B : Set (X × Y)),
    MeasurableSet B ∧ S = Prod.fst '' B

variable {X X' Z : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Z]

theorem proj_of_measurable {S : Set X} (hS : MeasurableSet S) : Proj S := by
  refine ⟨Unit, inferInstance, inferInstance, Prod.fst ⁻¹' S, measurable_fst hS, ?_⟩
  ext x
  exact ⟨fun h => ⟨(x, ()), h, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy⟩

theorem Proj.iInter {ι : Type} [Countable ι] {S : ι → Set X} (h : ∀ i, Proj (S i)) : Proj (⋂ i, S i) := by
  choose Y mY sY B hB hS using h
  refine ⟨∀ i, Y i, inferInstance, inferInstance, ⋂ i, (fun z : X × (∀ i, Y i) => (z.1, z.2 i)) ⁻¹' B i,
    MeasurableSet.iInter fun i => (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) (hB i), ?_⟩
  ext x
  constructor
  · intro hx
    have : ∀ i, ∃ y : Y i, (x, y) ∈ B i := by
      intro i
      have := mem_iInter.1 hx i
      rw [hS i] at this
      obtain ⟨⟨a, y⟩, hy, rfl⟩ := this
      exact ⟨y, hy⟩
    choose y hy using this
    exact ⟨(x, y), mem_iInter.2 hy, rfl⟩
  · rintro ⟨⟨a, y⟩, hy, rfl⟩
    refine mem_iInter.2 fun i => ?_
    rw [hS i]
    exact ⟨(a, y i), mem_iInter.1 hy i, rfl⟩

theorem Proj.inter {S T : Set X} (hS : Proj S) (hT : Proj T) : Proj (S ∩ T) := by
  rw [inter_eq_iInter]
  exact Proj.iInter fun b => by cases b <;> assumption

theorem Proj.nullMeasurableSet [StandardBorelSpace X] {S : Set X} (hS : Proj S) (μ : Measure X)
    [IsFiniteMeasure μ] : NullMeasurableSet S μ := by
  obtain ⟨Y, mY, sY, B, hB, rfl⟩ := hS
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  exact IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic μ (hB.analyticSet.image_of_continuous continuous_fst)

/-! ## The records are standard Borel -/

theorem std_of_equiv {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  letI := upgradeStandardBorel β
  letI : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have : PolishSpace α := (e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩).isClosedEmbedding.polishSpace
  have : BorelSpace α := ⟨e.measurableEmbedding.comap_eq.symm.trans
    ((congrArg (MeasurableSpace.comap e) (BorelSpace.measurable_eq (α := β))).trans borel_comap.symm)⟩
  infer_instance

theorem meas_some {α : Type} [MeasurableSpace α] : Measurable (some : α → Option α) :=
  measurable_generateFrom fun s hs => by
    rcases hs with rfl | ⟨A, hA, rfl⟩
    · convert MeasurableSet.empty
      ext
      simp
    · rwa [preimage_image_eq _ (Option.some_injective α)]

theorem meas_getD {α : Type} [MeasurableSpace α] (d : α) : Measurable (fun o : Option α => o.getD d) := by
  intro A hA
  have h : (fun o : Option α => o.getD d) ⁻¹' A = some '' A ∪ {o | o = none ∧ d ∈ A} := by
    ext o
    cases o <;> simp
  rw [h]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)) ?_
  by_cases hd : d ∈ A
  · have : {o : Option α | o = none ∧ d ∈ A} = {none} := by
      ext
      simp [hd]
    rw [this]
    exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · have : {o : Option α | o = none ∧ d ∈ A} = ∅ := by
      ext
      simp [hd]
    rw [this]
    exact MeasurableSet.empty

def codeL (l : Marks) : ℕ × (ℕ → ℝ × ℝ) := (l.length, fun i => (l[i]?).getD 0)

def decodeL (z : ℕ × (ℕ → ℝ × ℝ)) : Marks := List.ofFn fun i : Fin z.1 => z.2 i

theorem measurable_getL (i : ℕ) : Measurable (fun l : Marks => l[i]?) :=
  (measurable_pi_apply i).comp (comap_measurable fun l : Marks => fun j : ℕ => l[j]?)

theorem measurable_codeL : Measurable codeL := by
  refine Measurable.prodMk (measurable_to_countable' fun n => ?_)
    (measurable_pi_iff.2 fun i => (meas_getD 0).comp (measurable_getL i))
  have h : (fun l : Marks => l.length) ⁻¹' {n} =
      (fun l : Marks => l[n]?) ⁻¹' {none} ∩ ({_l | n = 0} ∪ ((fun l : Marks => l[n - 1]?) ⁻¹' {none})ᶜ) := by
    ext l
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_union, mem_compl_iff,
      List.getElem?_eq_none_iff]
    change l.length = n ↔ l.length ≤ n ∧ (n = 0 ∨ ¬ l.length ≤ n - 1)
    omega
  rw [h]
  have hn : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  exact (measurable_getL n hn).inter ((MeasurableSet.const _).union (measurable_getL (n - 1) hn).compl)

theorem measurable_decodeL : Measurable decodeL := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun j => ?_)
  have h : (fun z : ℕ × (ℕ → ℝ × ℝ) => (decodeL z)[j]?) =
      fun z => if j < z.1 then some (z.2 j) else none := by
    funext z
    simp [decodeL, List.getElem?_ofFn]
  change Measurable fun z : ℕ × (ℕ → ℝ × ℝ) => (decodeL z)[j]?
  rw [h]
  exact Measurable.ite (measurable_fst (measurableSet_Ioi (a := j)))
    (meas_some.comp ((measurable_pi_apply j).comp measurable_snd)) measurable_const

def rangeL : Set (ℕ × (ℕ → ℝ × ℝ)) := {z | ∀ i, z.1 ≤ i → z.2 i = 0}

theorem measurableSet_rangeL : MeasurableSet rangeL := by
  have h : rangeL = ⋂ i : ℕ, {z : ℕ × (ℕ → ℝ × ℝ) | z.1 ≤ i}ᶜ ∪ {z | z.2 i = 0} := by
    ext z
    simp only [rangeL, mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_fst (measurableSet_Iic (a := i))).compl.union
    (((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton 0))

def marksEquiv : Marks ≃ᵐ rangeL where
  toFun l := ⟨codeL l, fun i hi => by
    change (l[i]?).getD 0 = 0
    rw [List.getElem?_eq_none hi]
    rfl⟩
  invFun z := decodeL z.1
  left_inv l := by
    change decodeL (codeL l) = l
    refine List.ext_getElem (by simp [decodeL, codeL]) fun i h1 h2 => ?_
    simp [decodeL, codeL, h2]
  right_inv z := by
    refine Subtype.ext (Prod.ext (by simp [decodeL, codeL]) (funext fun i => ?_))
    change ((decodeL z.1)[i]?).getD 0 = z.1.2 i
    by_cases hi : i < z.1.1
    · simp [decodeL, hi]
    · rw [z.2 i (not_lt.1 hi)]
      simp [decodeL, hi]
  measurable_toFun := measurable_codeL.subtype_mk
  measurable_invFun := measurable_decodeL.comp measurable_subtype_coe

instance : StandardBorelSpace Marks := by
  haveI := measurableSet_rangeL.standardBorel
  exact std_of_equiv marksEquiv

theorem std_prod {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (_a : StandardBorelSpace A)
    (_b : StandardBorelSpace B) : StandardBorelSpace (A × B) := inferInstance

def outerEquiv : OuterObservation ≃ᵐ
    (DirectedPair × (Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) where
  toFun M := (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := comap_measurable _
  measurable_invFun := measurable_comap_iff.2 measurable_id

instance : StandardBorelSpace OuterObservation := by
  haveI : StandardBorelSpace (DirectedPair × (Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) :=
    std_prod (inferInstanceAs (StandardBorelSpace (Curve × Curve))) (std_prod inferInstance
      (std_prod inferInstance (std_prod inferInstance (std_prod inferInstance inferInstance))))
  exact std_of_equiv outerEquiv

def cutEquiv : AnnularCut ≃ᵐ (OuterObservation × Curve × ℝ × ℝ × ℝ × ℝ) where
  toFun I := (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := comap_measurable _
  measurable_invFun := measurable_comap_iff.2 measurable_id

instance : StandardBorelSpace AnnularCut := by
  haveI : StandardBorelSpace (OuterObservation × Curve × ℝ × ℝ × ℝ × ℝ) :=
    std_prod inferInstance (std_prod inferInstance (std_prod inferInstance
      (std_prod inferInstance (std_prod inferInstance inferInstance))))
  exact std_of_equiv cutEquiv

/-! ## The clause on the outer data -/

theorem fullTurn_pos' : (0 : ℝ) < fullTurn := by
  unfold fullTurn
  positivity

theorem two_intervals (l0 r0 l1 r1 α β T : ℝ) :
    (∀ a ∈ Ioo l0 r0, ∀ b ∈ Ioo l1 r1, (b + β) - (a + α) ∈ Ioo 0 T) ↔
      r0 ≤ l0 ∨ r1 ≤ l1 ∨ (r0 + α ≤ l1 + β ∧ r1 + β ≤ l0 + α + T) := by
  constructor
  · intro h
    by_cases h0 : r0 ≤ l0
    · exact Or.inl h0
    by_cases h1 : r1 ≤ l1
    · exact Or.inr (Or.inl h1)
    rw [not_le] at h0 h1
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · by_contra hc
      rw [not_le] at hc
      obtain ⟨ε, hε, e0, e1, e2⟩ : ∃ ε > 0, ε ≤ r0 - l0 ∧ ε ≤ r1 - l1 ∧ ε ≤ r0 + α - (l1 + β) :=
        ⟨min (min (r0 - l0) (r1 - l1)) (r0 + α - (l1 + β)),
          lt_min (lt_min (by linarith) (by linarith)) (by linarith),
          (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
      have := (h (r0 - ε/4) ⟨by linarith, by linarith⟩ (l1 + ε/4) ⟨by linarith, by linarith⟩).1
      linarith
    · by_contra hc
      rw [not_le] at hc
      obtain ⟨ε, hε, e0, e1, e2⟩ : ∃ ε > 0, ε ≤ r0 - l0 ∧ ε ≤ r1 - l1 ∧ ε ≤ r1 + β - (l0 + α + T) :=
        ⟨min (min (r0 - l0) (r1 - l1)) (r1 + β - (l0 + α + T)),
          lt_min (lt_min (by linarith) (by linarith)) (by linarith),
          (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
      have := (h (l0 + ε/4) ⟨by linarith, by linarith⟩ (r1 - ε/4) ⟨by linarith, by linarith⟩).2
      linarith
  · rintro (h | h | ⟨h1, h2⟩) a ha b hb
    · exact absurd (ha.1.trans ha.2) (not_lt.2 h)
    · exact absurd (hb.1.trans hb.2) (not_lt.2 h)
    · exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩

/-- The angle of `a` in one turn. -/
def turn (a : ℝ) : ℝ := a - fullTurn * (⌊a / fullTurn⌋ : ℤ)

theorem right_const (M : OuterObservation) (a : ℝ) : ∀ᶠ b in 𝓝[>] a,
    ⌊b / fullTurn⌋ = ⌊a / fullTurn⌋ ∧ M.boundary.value (turn b) = M.boundary.value (turn a) ∧
      turn b ∈ Ioo 0 fullTurn ∧ turn b ∉ M.boundary.changes := by
  have hT := fullTurn_pos'
  set n : ℤ := ⌊a / fullTurn⌋ with hn
  have h0 : (n : ℝ) * fullTurn ≤ a := (le_div_iff₀ hT).1 (Int.floor_le _)
  have h1 : a < ((n : ℝ) + 1) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
  have hc : Tendsto (fun b : ℝ => b - fullTurn * n) (𝓝[>] a) (𝓝 (a - fullTurn * n)) :=
    ((continuous_id.sub continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ b in 𝓝[>] a, b - fullTurn * n < fullTurn :=
    hc.eventually_lt_const (by nlinarith)
  have h3 : ∀ᶠ b in 𝓝[>] a, ∀ c ∈ M.boundary.changes, a - fullTurn * n < c → b - fullTurn * n < c := by
    refine (Finset.eventually_all _).2 fun c _ => ?_
    by_cases h : a - fullTurn * n < c
    · exact (hc.eventually_lt_const h).mono fun b hb _ => hb
    · exact Eventually.of_forall fun b h' => absurd h' h
  filter_upwards [self_mem_nhdsWithin, h2, h3] with b hab hbT hb
  have hab' : a < b := hab
  have hf : ⌊b / fullTurn⌋ = n := by
    rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
    exact ⟨by linarith, by nlinarith⟩
  have hta : turn a = a - fullTurn * n := rfl
  have htb : turn b = b - fullTurn * n := by rw [turn, hf]
  have h0' : 0 ≤ a - fullTurn * n := by nlinarith
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [hta, htb]
    change (M.jumps.map fun m => if m.1 ≤ b - fullTurn * n then m.2 else 0).sum =
      (M.jumps.map fun m => if m.1 ≤ a - fullTurn * n then m.2 else 0).sum
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have hm' : m.1 ∈ M.boundary.changes := List.mem_toFinset.2 (List.mem_map_of_mem hm)
    refine if_congr ⟨fun h => ?_, fun h => by linarith⟩ rfl rfl
    by_contra h'
    exact absurd (hb _ hm' (not_le.1 h')) (not_lt.2 h)
  · rw [htb]
    exact ⟨by linarith, hbT⟩
  · rw [htb]
    intro h
    exact lt_irrefl _ (hb _ h (by linarith))

/-- The datum of side `s` at the angle `a`, moved by the offset. -/
def sideValue (p : PairParameters) (M : OuterObservation) (s : Bool) (a : ℝ) : ℝ :=
  M.boundary.value (turn a) - ((⌊a / fullTurn⌋ + M.offsets s : ℤ) : ℝ) * p.r + (if s then p.d else 0)

theorem side_iff_rat (p : PairParameters) (M : OuterObservation) (s : Bool) (l r c : ℝ) :
    (∀ a ∈ Ioo l r, turn a ∈ Ioo 0 fullTurn → turn a ∉ M.boundary.changes → sideValue p M s a = c) ↔
      ∀ q : ℚ, (q : ℝ) ∈ Ioo l r → sideValue p M s q = c := by
  have key : ∀ a, ∀ᶠ b in 𝓝[>] a, sideValue p M s b = sideValue p M s a ∧
      turn b ∈ Ioo 0 fullTurn ∧ turn b ∉ M.boundary.changes := fun a =>
    (right_const M a).mono fun b h => ⟨by simp only [sideValue, h.1, h.2.1], h.2.2⟩
  constructor
  · intro h q hq
    have hr : ∀ᶠ b in 𝓝[>] (q : ℝ), b < r := nhdsWithin_le_nhds (Iio_mem_nhds hq.2)
    obtain ⟨b, hb, hbr, hqb⟩ := ((key q).and (hr.and self_mem_nhdsWithin)).exists
    rw [← hb.1]
    exact h b ⟨hq.1.trans hqb, hbr⟩ hb.2.1 hb.2.2
  · intro h a ha _ _
    have hr : ∀ᶠ b in 𝓝[>] a, b < r := nhdsWithin_le_nhds (Iio_mem_nhds ha.2)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((key a).and hr)
    obtain ⟨q, haq, hqu⟩ := exists_rat_btwn (show a < u from hu)
    have hq := hsub ⟨haq, hqu⟩
    rw [← hq.1.1]
    exact h q ⟨ha.1.trans haq, hq.2⟩

theorem matched_iff (p : PairParameters) (M : OuterObservation) :
    M.matched p ↔
      (((M.receiverEnds false).2 ≤ (M.receiverEnds false).1 ∨ (M.receiverEnds true).2 ≤ (M.receiverEnds true).1 ∨
        ((M.receiverEnds false).2 + fullTurn * M.offsets false ≤
            (M.receiverEnds true).1 + fullTurn * M.offsets true ∧
          (M.receiverEnds true).2 + fullTurn * M.offsets true ≤
            (M.receiverEnds false).1 + fullTurn * M.offsets false + fullTurn))) ∧
      ∀ s : Bool, ∃ c ∈ ({π*chi p.q/2-lam p.q, lam p.q-3*π*chi p.q/2} : Set ℝ),
        ∀ q : ℚ, (q : ℝ) ∈ Ioo (M.receiverEnds s).1 (M.receiverEnds s).2 → sideValue p M s q = c := by
  have hT : (fullTurn : ℝ) ≠ 0 := fullTurn_pos'.ne'
  have shift : ∀ (s : Bool) (a : ℝ),
      ⌊(a + fullTurn * M.offsets s) / fullTurn⌋ = ⌊a / fullTurn⌋ + M.offsets s := fun s a => by
    rw [add_div, mul_div_cancel_left₀ _ hT, Int.floor_add_intCast]
  have angle : ∀ (s : Bool) (a : ℝ), a + fullTurn * M.offsets s -
      fullTurn * ((⌊(a + fullTurn * M.offsets s) / fullTurn⌋ : ℤ) : ℝ) = turn a := fun s a => by
    rw [shift, turn]
    push_cast
    ring
  have value : ∀ (s : Bool) (a : ℝ), M.height p (a + fullTurn * M.offsets s) + (if s then p.d else 0) =
      sideValue p M s a := fun s a => by
    have h : a + fullTurn * M.offsets s - fullTurn * ((⌊a / fullTurn⌋ + M.offsets s : ℤ) : ℝ) = turn a := by
      rw [turn]
      push_cast
      ring
    simp only [OuterObservation.height, sideValue, shift]
    rw [h]
  unfold OuterObservation.matched OuterObservation.receivers
  refine and_congr (two_intervals _ _ _ _ _ _ _) (forall_congr' fun s => ?_)
  refine exists_congr fun c => and_congr (by simp only [mem_insert_iff, mem_singleton_iff]) ?_
  rw [← side_iff_rat]
  simp only [angle, value]

theorem sum_map_range {α : Type} (g : α → ℝ) (d : α) (l : List α) :
    (l.map g).sum = ∑ i ∈ Finset.range l.length, g ((l[i]?).getD d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

theorem measurable_value (y : ℝ) : Measurable (fun M : OuterObservation => M.boundary.value y) := by
  have hF : Measurable (fun z : ℕ × (ℕ → ℝ × ℝ) =>
      ∑ i ∈ Finset.range z.1, if (z.2 i).1 ≤ y then (z.2 i).2 else 0) := by
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun f : ℕ → ℝ × ℝ => ∑ i ∈ Finset.range n, if (f i).1 ≤ y then (f i).2 else 0
    refine Finset.measurable_sum (Finset.range n) fun i _ => ?_
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i).fst measurable_const)
      (measurable_pi_apply i).snd measurable_const
  have hj : Measurable (fun M : OuterObservation => M.jumps) := outerEquiv.measurable.snd.snd.fst
  have h : (fun M : OuterObservation => M.boundary.value y) =
      (fun z : ℕ × (ℕ → ℝ × ℝ) => ∑ i ∈ Finset.range z.1, if (z.2 i).1 ≤ y then (z.2 i).2 else 0) ∘
        codeL ∘ fun M => M.jumps := by
    funext M
    exact sum_map_range (fun m : ℝ × ℝ => if m.1 ≤ y then m.2 else 0) 0 M.jumps
  rw [h]
  exact hF.comp (measurable_codeL.comp hj)

theorem matched_meas (p : PairParameters) : MeasurableSet {J : AnnularCut | J.outer.matched p} := by
  have hout : Measurable (fun J : AnnularCut => J.outer) := cutEquiv.measurable.fst
  refine hout (show MeasurableSet {M : OuterObservation | M.matched p} from ?_)
  have hR : ∀ s : Bool, Measurable (fun M : OuterObservation => M.receiverEnds s) := fun s =>
    (measurable_pi_apply s).comp outerEquiv.measurable.snd.fst
  have hO : ∀ s : Bool, Measurable (fun M : OuterObservation => ((M.offsets s : ℤ) : ℝ)) := fun s =>
    (measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp
      ((measurable_pi_apply s).comp outerEquiv.measurable.snd.snd.snd.fst)
  have hV : ∀ (s : Bool) (a : ℝ), Measurable (fun M : OuterObservation => sideValue p M s a) := fun s a => by
    have h : (fun M : OuterObservation => sideValue p M s a) = fun M =>
        M.boundary.value (turn a) - (((⌊a / fullTurn⌋ : ℤ) : ℝ) + ((M.offsets s : ℤ) : ℝ)) * p.r +
          (if s then p.d else 0) := by
      funext M
      simp only [sideValue, Int.cast_add]
    rw [h]
    exact ((measurable_value _).sub ((measurable_const.add (hO s)).mul_const _)).add_const _
  have h : {M : OuterObservation | M.matched p} =
      ({M | (M.receiverEnds false).2 ≤ (M.receiverEnds false).1} ∪
        ({M | (M.receiverEnds true).2 ≤ (M.receiverEnds true).1} ∪
        ({M | (M.receiverEnds false).2 + fullTurn * M.offsets false ≤
            (M.receiverEnds true).1 + fullTurn * M.offsets true} ∩
          {M | (M.receiverEnds true).2 + fullTurn * M.offsets true ≤
            (M.receiverEnds false).1 + fullTurn * M.offsets false + fullTurn}))) ∩
      ⋂ s : Bool, ⋃ c ∈ ({π*chi p.q/2-lam p.q, lam p.q-3*π*chi p.q/2} : Set ℝ),
        ⋂ q : ℚ, {M : OuterObservation | (M.receiverEnds s).1 < q ∧ (q : ℝ) < (M.receiverEnds s).2}ᶜ ∪
          {M | sideValue p M s q = c} := by
    ext M
    simp only [mem_setOf_eq, matched_iff, mem_inter_iff, mem_union, mem_iInter, mem_iUnion, mem_compl_iff,
      mem_Ioo, exists_prop, imp_iff_not_or]
  rw [h]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun s => ?_)
  · refine (measurableSet_le (hR false).snd (hR false).fst).union
      ((measurableSet_le (hR true).snd (hR true).fst).union ?_)
    exact (measurableSet_le ((hR false).snd.add ((hO false).const_mul _))
        ((hR true).fst.add ((hO true).const_mul _))).inter
      (measurableSet_le ((hR true).snd.add ((hO true).const_mul _))
        (((hR false).fst.add ((hO false).const_mul _)).add_const _))
  · refine MeasurableSet.biUnion (Set.toFinite _).countable fun c _ => MeasurableSet.iInter fun q => ?_
    exact ((measurableSet_lt (hR s).fst measurable_const).inter
        (measurableSet_lt measurable_const (hR s).snd)).compl.union
      (measurableSet_eq_fun (hV s q) measurable_const)

/-! ## The disc chart and the ring map -/

/-- All clauses of `marked` but the ray. -/
def mapPart (J : AnnularCut) : Prop :=
  J.outer.good ∧ J.fill ⊆ J.outer.region ∧ IsCompact J.fill ∧ 0 < J.modulus ∧
    Extended J.map (pt '' AnnularCut.ring J.modulus) J.region ∧
    J.logPoint (J.driver * Complex.I) = J.stub.finish ∧ J.force - J.driver ∈ Icc 0 fullTurn ∧ J.fits

theorem proj_mapPart (hmap : IGBlueprint.Piece.MapAnalytic) : Proj {J : AnnularCut | mapPart J} := by
  obtain ⟨Y, mY, sY, Q, hQ, hiff⟩ := hmap
  refine ⟨Y, mY, sY, Q, hQ, ?_⟩
  ext J
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  exact hiff J

/-! ## Assembly -/

/-- The marked cuts with matched outer data are null measurable for every finite measure. -/
theorem goodNull (hray : IGBlueprint.Piece.RayAnalytic) (hmap : IGBlueprint.Piece.MapAnalytic)
    (p : PairParameters) (μ : Measure AnnularCut)
    [IsFiniteMeasure μ] : NullMeasurableSet {J : AnnularCut | J.marked ∧ J.outer.matched p} μ := by
  obtain ⟨Y, mY, sY, Q, hQ, hiff⟩ := hray
  have hP : Proj (Prod.fst '' Q) := ⟨Y, mY, sY, Q, hQ, rfl⟩
  have h : {J : AnnularCut | J.marked ∧ J.outer.matched p} =
      {J | J.outer.matched p} ∩ ({J | mapPart J} ∩ Prod.fst '' Q) := by
    ext J
    have key : J.marked ↔ mapPart J ∧
        ∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ J.readsTip e := by
      unfold AnnularCut.marked mapPart
      tauto
    have ray : mapPart J → ((∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ J.readsTip e) ↔
        J ∈ Prod.fst '' Q) := by
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hiff J h1 h2 h3 h4 h5 h6 h7 h8]
      simp
    simp only [mem_setOf_eq, mem_inter_iff, key]
    constructor
    · rintro ⟨⟨hm, he⟩, hp⟩
      exact ⟨hp, hm, (ray hm).1 he⟩
    · rintro ⟨hp, hm, he⟩
      exact ⟨⟨hm, (ray hm).2 he⟩, hp⟩
  rw [h]
  exact ((proj_of_measurable (matched_meas p)).inter ((proj_mapPart hmap).inter hP)).nullMeasurableSet μ

/-- The weak form of `GoodBorel`, with the quantifiers in the order of the per-measure `GrowthBorel`: the measures first,
then one Borel set for all of them. -/
def GoodBorelAE (p : PairParameters) : Prop :=
  ∀ μ : ℕ → Measure AnnularCut, (∀ n, IsFiniteMeasure (μ n)) → ∃ G : Set AnnularCut, MeasurableSet G ∧
    G ⊆ {J | J.marked ∧ J.outer.matched p} ∧ ∀ n, ∀ᵐ J ∂(μ n), J.marked → J.outer.matched p → J ∈ G

theorem goodBorelAE (hray : IGBlueprint.Piece.RayAnalytic) (hmap : IGBlueprint.Piece.MapAnalytic)
    (p : PairParameters) : GoodBorelAE p := by
  intro μ hμ
  obtain ⟨G, hGS, hG, hae⟩ :=
    (goodNull hray hmap p (Measure.sum μ).toFinite).exists_measurable_subset_ae_eq
  refine ⟨G, hG, hGS, fun n => ?_⟩
  have hac : μ n ≪ (Measure.sum μ).toFinite :=
    (Measure.absolutelyContinuous_of_le (Measure.le_sum μ n)).trans (absolutelyContinuous_toFinite _)
  filter_upwards [hac.ae_le hae] with J hJ hm hp
  exact Eq.mpr (show (J ∈ G) = (J ∈ {J : AnnularCut | J.marked ∧ J.outer.matched p}) from hJ) ⟨hm, hp⟩

#print axioms matched_meas
#print axioms goodBorelAE

end IGBlueprint.QGood
