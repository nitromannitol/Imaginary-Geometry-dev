import IGBlueprint.Lib.N72_8FinSid
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N7_4FinYCH
import IGBlueprint.Lib.RationalBallCover

/-!
# Node 72.8: the banks are Borel functions of the path

`meas_comp`: whether a point is in a component of the complement of the path in the strip is measurable (finite chains of rational balls). `code`: which rational balls a bank meets.
`exists_side`: **for each side there is a Borel map `β` with `Z s = β X` for all banks `Z` of all paths `X`** (`Bd Z X`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N15_3P (rball rUnion chain_of_open)

theorem meas_miss {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {c : Curve | Disjoint (Ko c) K} := by
  have hc : IsCompact (dL '' (K ∩ {w | |w.im| ≤ π / 2})) :=
    (hK.inter_right (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)).image dL_cont
  have e : {c : Curve | Disjoint (Ko c) K} = {c : Curve | Disjoint c.trace (dL '' (K ∩ {w | |w.im| ≤ π / 2}))} := by
    ext c
    show Disjoint (Ko c) K ↔ Disjoint c.trace _
    rw [disjoint_left, disjoint_left]
    constructor
    · rintro h _ hx ⟨w, ⟨hw, hi⟩, rfl⟩
      exact h ⟨hi, hx⟩ hw
    · exact fun h w hw hK' => h hw.2 ⟨w, ⟨hK', hw.1⟩, rfl⟩
  rw [e]; exact N15_3P.measurableSet_disjoint hc

theorem mem_comp_iff {c : Curve} {a q : ℂ} : q ∈ connectedComponentIn (Ko c)ᶜ a ↔
    ∃ s : Finset (ℚ × ℚ × ℚ), (IsPreconnected (rUnion s) ∧ a ∈ rUnion s ∧ q ∈ rUnion s) ∧ ∀ b ∈ s, Disjoint (Ko c) (rball b) := by
  have hA : IsOpen (Ko c)ᶜ := (Ko_closed c).isOpen_compl
  constructor
  · intro h
    have ha : a ∈ (Ko c)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    obtain ⟨s, h1, h2, h3, h4⟩ := chain_of_open hA.connectedComponentIn isPreconnected_connectedComponentIn (mem_connectedComponentIn ha) h
    refine ⟨s, ⟨h1, h3, h4⟩, fun b hb => disjoint_left.2 fun w hw hw' => ?_⟩
    exact connectedComponentIn_subset _ _ (h2 (mem_biUnion hb hw')) hw
  · rintro ⟨s, ⟨h1, h2, h3⟩, h4⟩
    have h5 : rUnion s ⊆ (Ko c)ᶜ := fun w hw hk => ?_
    · exact h1.subset_connectedComponentIn h2 h5 h3
    obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.1 hw
    exact disjoint_left.1 (h4 b hb) hk hwb

theorem meas_comp (a q : ℂ) : MeasurableSet {c : Curve | q ∈ connectedComponentIn (Ko c)ᶜ a} := by
  simp only [mem_comp_iff]
  refine measurableSet_setOfPred.2 (Measurable.exists fun s => Measurable.and measurable_const ?_)
  refine Measurable.forall fun b => Measurable.imp measurable_const ?_
  exact measurableSet_setOfPred.1 (meas_miss (isCompact_closedBall _ _))

/-- The rational open ball. -/
def ob (b : ℚ × ℚ × ℚ) : Set ℂ := ball (N14_1.ctr b) (b.2.2 : ℝ)

theorem meas_miss_ob (b : ℚ × ℚ × ℚ) : MeasurableSet {c : Curve | Disjoint (Ko c) (ob b)} := by
  have e : {c : Curve | Disjoint (Ko c) (ob b)} = ⋂ n : ℕ, {c : Curve | Disjoint (Ko c) (closedBall (N14_1.ctr b) ((b.2.2 : ℝ) - 1 / ((n:ℝ) + 1)))} := by
    ext c
    simp only [mem_iInter]
    constructor
    · intro h n
      refine Disjoint.mono_right (closedBall_subset_ball ?_) h
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
    · intro h
      refine disjoint_left.2 fun w hw hb => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hb))
      exact disjoint_left.1 (h n) hw (mem_closedBall.2 (by linarith))
  rw [e]; exact MeasurableSet.iInter fun n => meas_miss (isCompact_closedBall _ _)

/-- Which rational balls a curve in the strip meets. -/
def code (c : Curve) (b : ℚ × ℚ × ℚ) : Prop := ¬ Disjoint (Ko c) (ob b)

theorem meas_code : Measurable code :=
  Measurable.of_eval fun b => measurableSet_setOfPred.1 (meas_miss_ob b).compl

theorem code_inj {c c' : Curve} (h : Wal c) (h' : Wal c') (e : code c = code c') : c = c' := by
  have key : ∀ {a b : Curve}, code a = code b → Ko a ⊆ Ko b := fun {a b} e w hw => by
    by_contra hn
    obtain ⟨r, -, h2, h3⟩ := N14_1.exists_rat_ball (Ko_closed b).isOpen_compl hn
    have h4 : code a r := not_disjoint_iff.2 ⟨w, hw, h3⟩
    rw [e] at h4
    exact h4 (disjoint_left.2 fun v hv hv' => h2 (ball_subset_closedBall hv') hv)
  exact h.ext h' ((key e).antisymm (key e.symm))

theorem meas_wal : MeasurableSet {c : Curve | Wal c} := by
  have e : {c : Curve | Wal c} = {c | c.Simple} ∩ ({c | c.run 0 = pt 0} ∩ ({c | c.run 1 = pole} ∩ {c | c.trace ⊆ closure half})) := by
    ext c; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [e]
  exact N4_5I.measurableSet_simple.inter (((N1_1.measurable_run 0) (measurableSet_singleton _)).inter
    (((N1_1.measurable_run 1) (measurableSet_singleton _)).inter N7_4Fin.meas_sub))

/-- A bank from its code. -/
theorem exists_dec : ∃ g : (ℚ × ℚ × ℚ → Prop) → Curve, Measurable g ∧ ∀ c, Wal c → g (code c) = c := by
  have : StandardBorelSpace {c : Curve // Wal c} := meas_wal.standardBorel
  have hE := (meas_code.comp measurable_subtype_coe : Measurable fun c : {c : Curve // Wal c} => code c.1).measurableEmbedding
    fun a b e => Subtype.ext (code_inj a.2 b.2 e)
  obtain ⟨g, hg, he⟩ := hE.exists_measurable_extend measurable_subtype_coe fun _ => ⟨Curve.const pole⟩
  exact ⟨g, hg, fun c hc => congrFun he ⟨c, hc⟩⟩

/-- A ball meets a line exactly if it has rational points in one side and out of it. -/
theorem edge_iff {f : ℝ → ℂ} (hf : ProperLine f) {S S' : Set ℂ} (h : N29_1.SidePair f S S') (b : ℚ × ℚ × ℚ) : ¬ Disjoint (range f) (ob b) ↔
    (∃ q : ℚ × ℚ × ℚ, N14_1.ctr q ∈ ob b ∧ N14_1.ctr q ∈ S) ∧ ∃ q : ℚ × ℚ × ℚ, N14_1.ctr q ∈ ob b ∧ N14_1.ctr q ∉ S := by
  obtain ⟨o1, o2, d, cv⟩ := h.props hf
  have hcl : range f ⊆ closure S ∩ closure S' := by
    have h1 := hf.subset_closure_sides
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1, h1.trans (inter_comm _ _).subset]
  have hrat : ∀ {V : Set ℂ}, IsOpen V → V.Nonempty → ∃ q : ℚ × ℚ × ℚ, N14_1.ctr q ∈ V := fun {V} hV ⟨z, hz⟩ => by
    obtain ⟨r, h1, h2, -⟩ := N14_1.exists_rat_ball hV hz
    exact ⟨r, h2 (mem_closedBall_self h1.le)⟩
  constructor
  · intro hn
    obtain ⟨w, hw, hb⟩ := not_disjoint_iff.1 hn
    obtain ⟨q, q1, q2⟩ := hrat (isOpen_ball.inter o1) (_root_.mem_closure_iff.1 (hcl hw).1 _ isOpen_ball hb)
    obtain ⟨r, r1, r2⟩ := hrat (isOpen_ball.inter o2) (_root_.mem_closure_iff.1 (hcl hw).2 _ isOpen_ball hb)
    exact ⟨⟨q, q1, q2⟩, r, r1, fun h3 => disjoint_left.1 d h3 r2⟩
  · rintro ⟨⟨q, q1, q2⟩, r, r1, r2⟩ hd
    have h1 : ob b ⊆ S ∪ S' := by rw [cv]; exact fun w hw hr => disjoint_left.1 hd hr hw
    exact r2 ((convex_ball _ _).isPreconnected.subset_left_of_subset_union o1 o2 d h1 ⟨_, q1, q2⟩ r1)

/-- **The banks are Borel functions of the path.** -/
theorem exists_side (s : Side) : ∃ β : Curve → Curve, Measurable β ∧ ∀ (Z : BankPair) (X : Curve), Bd Z X → β X = Z s := by
  obtain ⟨g, hg, hg'⟩ := exists_dec
  let a : ℂ := s.select (-(2 * Complex.I)) (2 * Complex.I)
  let E : Curve → ℚ × ℚ × ℚ → Prop := fun X b =>
    (∃ q : ℚ × ℚ × ℚ, N14_1.ctr q ∈ ob b ∧ N14_1.ctr q ∈ connectedComponentIn (Ko X)ᶜ a) ∧
      ∃ q : ℚ × ℚ × ℚ, N14_1.ctr q ∈ ob b ∧ N14_1.ctr q ∉ connectedComponentIn (Ko X)ᶜ a
  have hE : Measurable E := Measurable.of_eval fun b => by
    have h1 : ∀ q : ℚ × ℚ × ℚ, Measurable fun X : Curve => N14_1.ctr q ∈ connectedComponentIn (Ko X)ᶜ a := fun q => measurableSet_setOfPred.1 (meas_comp _ _)
    exact (Measurable.exists fun q => measurable_const.and (h1 q)).and (Measurable.exists fun q => measurable_const.and (h1 q).not)
  refine ⟨fun X => g (E X), hg.comp hE, fun Z X h => ?_⟩
  have h1 : ∃ S', N29_1.SidePair (ln (Z s)) (connectedComponentIn (Ko X)ᶜ a) S' := by
    cases s
    · exact ⟨_, Or.inr ⟨h.out_left, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨h.out_right, rfl⟩⟩
  obtain ⟨S', h1⟩ := h1
  have e : E X = code (Z s) := by
    funext b
    refine propext (Iff.trans (edge_iff (h.wal s).line h1 b).symm ?_)
    rw [(h.wal s).range_ln]; rfl
  show g (E X) = _
  rw [e]; exact hg' _ (h.wal s)

end IGBlueprint.Lib.N72_8Fin
