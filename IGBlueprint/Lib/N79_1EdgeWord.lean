import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.PlaneGrowth
import IGBlueprint.Boundary

open MeasureTheory Set Filter InteractingSLE
open scoped Topology

/-!
# The boundary word is Borel in a parameter of its data

The word of step data lists its genuine jumps in order. If the jumps lie among finitely many candidate points
which are Borel in a parameter, and the one-sided limits there are Borel, then the word is Borel in the parameter.
This is the second measurability behind the piece `EdgeBorel` of node 79.1.
-/

namespace IGBlueprint.Lib.EdgeWord

open IGBlueprint IGBlueprint.Lib.N14_1

/-- One-sided limits, as pointwise limits along a sequence, are Borel. -/
theorem measurable_of_tendsto_side {α : Type*} [MeasurableSpace α] {g : α → ℝ → ℝ}
    (hg : Measurable fun p : α × ℝ => g p.1 p.2) {v L : α → ℝ} (hv : Measurable v) {s : α → ℕ → ℝ}
    {l : α → Filter ℝ} (hs : ∀ n, Measurable fun a => s a n) (ht : ∀ a, Tendsto (s a) atTop (l a))
    (hL : ∀ a, Tendsto (g a) (l a) (𝓝 (L a))) : Measurable L :=
  measurable_of_tendsto_metrizable (f := fun n a => g a (s a n))
    (fun n => hg.comp (measurable_id.prodMk (hs n)))
    (tendsto_pi_nhds.2 fun a => (hL a).comp (ht a))

theorem seq_left (x : ℝ) : Tendsto (fun n : ℕ => x - 1/((n : ℝ)+1)) atTop (𝓝[<] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub x
    rwa [sub_zero] at h
  · show x - 1/((n : ℝ)+1) < x
    have : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    linarith

theorem seq_right (x : ℝ) : Tendsto (fun n : ℕ => x + 1/((n : ℝ)+1)) atTop (𝓝[>] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
    rwa [add_zero] at h
  · show x < x + 1/((n : ℝ)+1)
    have : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    linarith

/-- A list with a fixed head and a fixed pattern of indices is Borel. -/
theorem measurable_consMap {α : Type} [MeasurableSpace α] {ι : Type*} (l : List ι)
    {h : α → ℝ × ℝ} {f : α → ι → ℝ × ℝ} (hh : Measurable h) (hf : ∀ i, Measurable fun a => f a i) :
    Measurable fun a => h a :: l.map (f a) := by
  have e : (fun a => h a :: l.map (f a)) =
      fun a => List.ofFn (Fin.cons (α := fun _ => ℝ × ℝ) (h a) fun j : Fin l.length => f a l[j]) := by
    funext a
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    exact (List.ofFn_getElem_eq_map l (f a)).symm
  rw [e]
  refine IGBlueprint.Lib.N4_6.measurable_ofFn fun i => ?_
  induction i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hh
  | succ j => simpa only [Fin.cons_succ] using hf l[j]

/-- The word, written with the sorted lists of jumps on the two sides. -/
theorem wordOf_eq_lists (b : ℝ → ℝ) (J : Finset ℝ) (k x θ : ℝ) :
    wordOf b J k x θ =
      ⟨(0, -(PiecewiseConstantBoundaryData.leftLim b x + θ * QuantumZipper.chiC k) / sleLambda k - 1) ::
          ((J.filter (· < x)).sort (· ≤ ·)).reverse.map (fun y => (y - x,
            (PiecewiseConstantBoundaryData.rightLim b y - PiecewiseConstantBoundaryData.leftLim b y) /
              sleLambda k)),
        (0, (PiecewiseConstantBoundaryData.rightLim b x + θ * QuantumZipper.chiC k) / sleLambda k - 1) ::
          ((J.filter (x < ·)).sort (· ≤ ·)).map (fun y => (y - x,
            (PiecewiseConstantBoundaryData.rightLim b y - PiecewiseConstantBoundaryData.leftLim b y) /
              sleLambda k))⟩ := by
  have hget : ∀ (S : Finset ℝ) (i : Fin S.card),
      S.orderEmbOfFin rfl i = (S.sort (· ≤ ·))[i.val]'(by rw [Finset.length_sort]; exact i.isLt) :=
    fun S i => Finset.orderEmbOfFin_apply S rfl i
  unfold wordOf
  congr 1
  · rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_reverse, hget, Fin.val_rev,
      Finset.length_sort]
    have h3 : i < (J.filter (· < x)).card := by simpa using h1
    have e : (J.filter (· < x)).card - (i+1) = (J.filter (· < x)).card - 1 - i := by omega
    simp only [e]
  · rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map, hget]

/-- **The word is Borel** when its jumps are among finitely many Borel candidates. -/
theorem measurable_wordOf_family {α : Type} [MeasurableSpace α] {M : ℕ} {b : α → ℝ → ℝ}
    {J : α → Finset ℝ} {v : α → Fin M → ℝ} {P : α → Fin M → Prop} {x θ : α → ℝ} {k : ℝ}
    (hJ : ∀ a y, y ∈ J a ↔ ∃ i, P a i ∧ v a i = y)
    (hv : ∀ i, Measurable fun a => v a i) (hP : ∀ i, MeasurableSet {a | P a i})
    (hx : Measurable x) (hθ : Measurable θ)
    (hL : ∀ i, Measurable fun a => PiecewiseConstantBoundaryData.leftLim (b a) (v a i))
    (hR : ∀ i, Measurable fun a => PiecewiseConstantBoundaryData.rightLim (b a) (v a i))
    (hLx : Measurable fun a => PiecewiseConstantBoundaryData.leftLim (b a) (x a))
    (hRx : Measurable fun a => PiecewiseConstantBoundaryData.rightLim (b a) (x a)) :
    Measurable fun a => wordOf (b a) (J a) k (x a) (θ a) := by
  classical
  set jmp : α → Fin M → ℝ × ℝ := fun a i => (v a i - x a,
    (PiecewiseConstantBoundaryData.rightLim (b a) (v a i) -
      PiecewiseConstantBoundaryData.leftLim (b a) (v a i)) / sleLambda k) with hjmp
  have hjm : ∀ i, Measurable fun a => jmp a i := fun i =>
    ((hv i).sub hx).prodMk (((hR i).sub (hL i)).div_const _)
  set F : List (Fin M) × List (Fin M) → α → Word := fun q a =>
    ⟨(0, -(PiecewiseConstantBoundaryData.leftLim (b a) (x a) + θ a * QuantumZipper.chiC k) /
        sleLambda k - 1) :: q.1.reverse.map (jmp a),
      (0, (PiecewiseConstantBoundaryData.rightLim (b a) (x a) + θ a * QuantumZipper.chiC k) /
        sleLambda k - 1) :: q.2.map (jmp a)⟩ with hF
  have hFm : ∀ q, Measurable (F q) := by
    intro q
    refine IGBlueprint.Lib.StageLaw.measurable_of_comap (F := fun w : Word => (w.left, w.right))
      (Measurable.prodMk ?_ ?_)
    · exact measurable_consMap q.1.reverse (measurable_const.prodMk
        (((hLx.add (hθ.mul_const _)).neg.div_const _).sub_const _)) hjm
    · exact measurable_consMap q.2 (measurable_const.prodMk
        (((hRx.add (hθ.mul_const _)).div_const _).sub_const _)) hjm
  -- the set on which `l` indexes the jumps in a given set, in increasing order
  have hset : ∀ (l : List (Fin M)) (Q : α → ℝ → Prop), (∀ i, MeasurableSet {a | Q a (v a i)}) →
      MeasurableSet {a | (l.map (v a)).Pairwise (· < ·) ∧ (∀ i ∈ l, P a i ∧ Q a (v a i)) ∧
        ∀ i, P a i → Q a (v a i) → ∃ j ∈ l, v a j = v a i} := by
    intro l Q hQ
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · have e : {a | (l.map (v a)).Pairwise (· < ·)} =
          ⋂ i : Fin l.length, ⋂ j : Fin l.length, ⋂ _ : i < j, {a | v a l[i] < v a l[j]} := by
        ext a
        simp only [mem_setOf_eq, mem_iInter]
        rw [List.pairwise_map, List.pairwise_iff_getElem]
        exact ⟨fun h i j hij => h i.val j.val i.isLt j.isLt hij,
          fun h i j hi hj hij => h ⟨i, hi⟩ ⟨j, hj⟩ hij⟩
      refine (congrArg MeasurableSet e).mpr ?_
      exact .iInter fun i => .iInter fun j => .iInter fun _ => measurableSet_lt (hv _) (hv _)
    · have e : {a | ∀ i ∈ l, P a i ∧ Q a (v a i)} =
          ⋂ i ∈ {i | i ∈ l}, ({a | P a i} ∩ {a | Q a (v a i)}) := by
        ext a
        simp
      refine (congrArg MeasurableSet e).mpr ?_
      exact .biInter (Set.to_countable _) fun i _ => (hP i).inter (hQ i)
    · have e : {a | ∀ i, P a i → Q a (v a i) → ∃ j ∈ l, v a j = v a i} =
          ⋂ i, ({a | P a i} ∩ {a | Q a (v a i)})ᶜ ∪ ⋃ j ∈ {j | j ∈ l}, {a | v a j = v a i} := by
        ext a
        simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, mem_iUnion,
          exists_prop]
        refine forall_congr' fun i => ?_
        rw [← imp_iff_not_or, and_imp]
      refine (congrArg MeasurableSet e).mpr ?_
      exact .iInter fun i => ((hP i).inter (hQ i)).compl.union
        (.biUnion (Set.to_countable _) fun j _ => measurableSet_eq_fun (hv j) (hv i))
  set E : List (Fin M) × List (Fin M) → Set α := fun q =>
    {a | (q.1.map (v a)).Pairwise (· < ·) ∧ (∀ i ∈ q.1, P a i ∧ v a i < x a) ∧
        ∀ i, P a i → v a i < x a → ∃ j ∈ q.1, v a j = v a i} ∩
    {a | (q.2.map (v a)).Pairwise (· < ·) ∧ (∀ i ∈ q.2, P a i ∧ x a < v a i) ∧
        ∀ i, P a i → x a < v a i → ∃ j ∈ q.2, v a j = v a i} with hE
  have hEm : ∀ q, MeasurableSet (E q) := fun q =>
    (hset q.1 (fun a y => y < x a) fun i => measurableSet_lt (hv i) hx).inter
      (hset q.2 (fun a y => x a < y) fun i => measurableSet_lt hx (hv i))
  have hsort : ∀ a (l : List (Fin M)) (Q : ℝ → Prop) [DecidablePred Q],
      (l.map (v a)).Pairwise (· < ·) → (∀ i ∈ l, P a i ∧ Q (v a i)) →
      (∀ i, P a i → Q (v a i) → ∃ j ∈ l, v a j = v a i) →
      ((J a).filter Q).sort (· ≤ ·) = l.map (v a) := by
    intro a l Q _ h1 h2 h3
    have e : (J a).filter Q = (l.map (v a)).toFinset := by
      ext y
      rw [Finset.mem_filter, hJ, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hq⟩
        exact h3 i hi hq
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, (h2 i hi).1, rfl⟩, (h2 i hi).2⟩
    rw [e]
    exact (List.toFinset_sort (· ≤ ·) (h1.imp ne_of_lt)).2 (h1.imp le_of_lt)
  have heq : ∀ q, ∀ a ∈ E q, wordOf (b a) (J a) k (x a) (θ a) = F q a := by
    rintro q a ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    have e1 := hsort a q.1 (fun y => y < x a) h1 h2 h3
    have e2 := hsort a q.2 (fun y => x a < y) h4 h5 h6
    rw [wordOf_eq_lists, e1, e2]
    simp only [hF, hjmp, ← List.map_reverse, List.map_map]
    rfl
  have hcover : ∀ a, ∃ q, a ∈ E q := by
    intro a
    have key : ∀ (Q : ℝ → Prop) [DecidablePred Q], ∃ l : List (Fin M), (l.map (v a)).Pairwise (· < ·) ∧
        (∀ i ∈ l, P a i ∧ Q (v a i)) ∧ ∀ i, P a i → Q (v a i) → ∃ j ∈ l, v a j = v a i := by
      intro Q _
      set S := ((J a).filter Q).sort (· ≤ ·) with hS
      have hmem : ∀ y ∈ S, ∃ i, P a i ∧ v a i = y := fun y hy =>
        (hJ a y).1 (Finset.mem_filter.1 ((Finset.mem_sort _).1 hy)).1
      set l := S.pmap (fun y (h : ∃ i, P a i ∧ v a i = y) => h.choose) hmem with hl
      have hmap : l.map (v a) = S := by
        refine List.ext_getElem (by simp [hl]) fun n h1 h2 => ?_
        simp only [hl, List.getElem_map, List.getElem_pmap]
        exact (hmem _ (List.getElem_mem _)).choose_spec.2
      refine ⟨l, ?_, fun i hi => ?_, fun i hi hq => ?_⟩
      · rw [hmap]
        exact (Finset.sortedLT_sort _).pairwise
      · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hi
        have h := (hmem y hy).choose_spec
        refine ⟨h.1, ?_⟩
        rw [h.2]
        exact (Finset.mem_filter.1 ((Finset.mem_sort _).1 hy)).2
      · have h : v a i ∈ l.map (v a) := by
          rw [hmap, hS, Finset.mem_sort, Finset.mem_filter]
          exact ⟨(hJ a _).2 ⟨i, hi, rfl⟩, hq⟩
        exact List.mem_map.1 h
    obtain ⟨l, hl⟩ := key (fun y => y < x a)
    obtain ⟨r, hr⟩ := key (fun y => x a < y)
    exact ⟨(l, r), hl, hr⟩
  intro B hB
  have e : (fun a => wordOf (b a) (J a) k (x a) (θ a)) ⁻¹' B = ⋃ q, E q ∩ F q ⁻¹' B := by
    ext a
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨q, hq⟩ := hcover a
      refine ⟨q, hq, ?_⟩
      rw [mem_preimage, ← heq q a hq]
      exact h
    · rintro ⟨q, hq, h⟩
      rw [mem_preimage, heq q a hq]
      exact h
  rw [e]
  exact .iUnion fun q => (hEm q).inter (hFm q hB)


/-! ## The staircase data of a marked edge -/

open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- Data with finitely many changes has a limit from each side, which is its value on a short interval. -/
theorem exists_side {b : ℝ → ℝ} {J : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J) (y : ℝ) :
    (∃ L, Tendsto b (𝓝[<] y) (𝓝 L)) ∧ ∃ R, Tendsto b (𝓝[>] y) (𝓝 R) := by
  obtain ⟨δ, hδ, hJ⟩ : ∃ δ > 0, ∀ t ∈ J, t ≠ y → δ ≤ |t - y| := by
    have h : ((↑J : Set ℝ) \ {y})ᶜ ∈ 𝓝 y :=
      (J.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    obtain ⟨δ, hδ, h'⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨δ, hδ, fun t ht hne => le_of_not_gt fun hlt => ?_⟩
    exact h' (show t ∈ Metric.ball y δ by rwa [Metric.mem_ball, Real.dist_eq]) ⟨ht, hne⟩
  have const : ∀ u v : ℝ, (∀ t ∈ Ioo u v, t ∉ J) → ∀ s ∈ Ioo u v, ∀ t ∈ Ioo u v, b s = b t := by
    intro u v h s hs t ht
    have : PreconnectedSpace (Ioo u v) := Subtype.preconnectedSpace isPreconnected_Ioo
    have hlc : IsLocallyConstant fun z : Ioo u v => b z :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
        continuous_subtype_val.continuousAt.eventually (hb z.1 (h z.1 z.2))
    exact hlc.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
  have hL : ∀ t ∈ Ioo (y-δ) y, t ∉ J := fun t ht htJ => by
    have h := hJ t htJ ht.2.ne
    rw [abs_of_neg (sub_neg.2 ht.2)] at h
    have := ht.1
    linarith
  have hR : ∀ t ∈ Ioo y (y+δ), t ∉ J := fun t ht htJ => by
    have h := hJ t htJ ht.1.ne'
    rw [abs_of_pos (sub_pos.2 ht.1)] at h
    have := ht.2
    linarith
  refine ⟨⟨b (y-δ/2), ?_⟩, ⟨b (y+δ/2), ?_⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show y-δ < y by linarith)] with t ht
    exact const _ _ hL _ ⟨by linarith, by linarith⟩ t ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show y < y+δ by linarith)] with t ht
    exact const _ _ hR _ ⟨by linarith, by linarith⟩ t ht

/-- The staircase with steps at the two marks `d`, `f` in every period. -/
noncomputable def stair (A B C r d f y : ℝ) : ℝ :=
  A + (if y - fullTurn*(⌊(y-d)/fullTurn⌋ : ℝ) < f then B else C) - (⌊(y-d)/fullTurn⌋ : ℝ)*r

theorem measurable_stair {α : Type} [MeasurableSpace α] {d f y : α → ℝ} (hd : Measurable d)
    (hf : Measurable f) (hy : Measurable y) (A B C r : ℝ) :
    Measurable fun a => stair A B C r (d a) (f a) (y a) := by
  have hn : Measurable fun a => ((⌊(y a - d a)/fullTurn⌋ : ℤ) : ℝ) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp ((hy.sub hd).div_const _))
  refine (measurable_const.add ?_).sub (hn.mul_const _)
  exact Measurable.ite (measurableSet_lt (hy.sub (measurable_const.mul hn)) hf) measurable_const
    measurable_const

/-- The staircase, clamped to a window and read with the sign of the edge coordinate. -/
noncomputable def edgeData (A B C r c ε d f x : ℝ) : ℝ :=
  stair A B C r d f (max (c-2*ε) (min (c+2*ε) (-x)))

theorem fullTurn_pos' : (0 : ℝ) < fullTurn := by
  unfold fullTurn
  positivity

/-- The candidate jumps of the clamped staircase. -/
noncomputable def cand (c ε d x : ℝ) (j : ℕ) : ℝ :=
  -(x + fullTurn*((⌈(c-2*ε-d)/fullTurn⌉ : ℝ) + j)) + 0*d

theorem edgeData_valid (A B C r c ε d f : ℝ) (J : Finset ℝ)
    (hJd : ∀ (x : ℝ) (n : ℤ), c-2*ε ≤ -x → -x ≤ c+2*ε → -x = d+fullTurn*n → x ∈ J)
    (hJf : ∀ (x : ℝ) (n : ℤ), c-2*ε ≤ -x → -x ≤ c+2*ε → -x = f+fullTurn*n → x ∈ J) :
    IsPiecewiseConstantBoundaryData (edgeData A B C r c ε d f) J := by
  have hT := fullTurn_pos'
  intro x hx
  by_cases hin : c-2*ε ≤ -x ∧ -x ≤ c+2*ε
  · have hd : ∀ n : ℤ, -x ≠ d+fullTurn*n := fun n h => hx (hJd x n hin.1 hin.2 h)
    have hf : ∀ n : ℤ, -x ≠ f+fullTurn*n := fun n h => hx (hJf x n hin.1 hin.2 h)
    have hloc : ∀ᶠ y in 𝓝 (-x), stair A B C r d f y = stair A B C r d f (-x) := by
      set n : ℤ := ⌊(-x-d)/fullTurn⌋ with hn
      have h1 : (n : ℝ) < (-x-d)/fullTurn := by
        refine lt_of_le_of_ne (Int.floor_le _) fun h => hd n ?_
        rw [eq_div_iff hT.ne'] at h
        linarith
      have h2 : (-x-d)/fullTurn < n+1 := Int.lt_floor_add_one _
      have hcont : Continuous fun y : ℝ => (y-d)/fullTurn := by fun_prop
      have hfl : ∀ᶠ y in 𝓝 (-x), ⌊(y-d)/fullTurn⌋ = n := by
        filter_upwards [(hcont.tendsto (-x)).eventually (Ioo_mem_nhds h1 h2)] with y hy
        exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
      have hcont' : Continuous fun y : ℝ => y-fullTurn*n := by fun_prop
      have hside : ∀ᶠ y in 𝓝 (-x), (y-fullTurn*n < f ↔ -x-fullTurn*n < f) := by
        rcases lt_or_gt_of_ne (show -x-fullTurn*n ≠ f from fun h => hf n (by linarith)) with h | h
        · filter_upwards [(hcont'.tendsto (-x)).eventually (gt_mem_nhds h)] with y hy
          exact iff_of_true hy h
        · filter_upwards [(hcont'.tendsto (-x)).eventually (lt_mem_nhds h)] with y hy
          exact iff_of_false hy.not_gt h.not_gt
      filter_upwards [hfl, hside] with y hy hy'
      unfold stair
      simp only [hy, ← hn, hy']
    have hcl : Tendsto (fun z : ℝ => max (c-2*ε) (min (c+2*ε) (-z))) (𝓝 x) (𝓝 (-x)) := by
      have h : Continuous fun z : ℝ => max (c-2*ε) (min (c+2*ε) (-z)) := by fun_prop
      have e : max (c-2*ε) (min (c+2*ε) (-x)) = -x := by rw [min_eq_right hin.2, max_eq_right hin.1]
      have := h.tendsto x
      rwa [e] at this
    filter_upwards [hcl.eventually hloc] with z hz
    unfold edgeData
    rw [hz, min_eq_right hin.2, max_eq_right hin.1]
  · have hconst : ∀ᶠ z in 𝓝 x, max (c-2*ε) (min (c+2*ε) (-z)) = max (c-2*ε) (min (c+2*ε) (-x)) := by
      rcases not_and_or.1 hin with h | h
      · filter_upwards [(continuous_neg.tendsto x).eventually (gt_mem_nhds (not_le.1 h))] with z hz
        rw [max_eq_left ((min_le_right _ _).trans hz.le),
          max_eq_left ((min_le_right _ _).trans (not_le.1 h).le)]
      · filter_upwards [(continuous_neg.tendsto x).eventually (lt_mem_nhds (not_le.1 h))] with z hz
        rw [min_eq_left hz.le, min_eq_left (not_le.1 h).le]
    filter_upwards [hconst] with z hz
    unfold edgeData
    rw [hz]

/-- **The boundary word of the edge data is Borel** in a parameter of the two marks and the height. Any step data
which agree with the staircase off their change points may be used. -/
theorem measurable_edge_word {α : Type} [MeasurableSpace α] {d f : α → ℝ} (hd : Measurable d)
    (hf : Measurable f) (A B C r c ε k θ : ℝ) {b : α → Steps} (hb : ∀ a, (b a).valid)
    (hbg : ∀ a x, x ∉ (b a).changes → (b a).value x = edgeData A B C r c ε (d a) (f a) x) :
    Measurable fun q : α × ℝ => (b q.1).word k (-q.2) θ := by
  classical
  have hT := fullTurn_pos'
  set K : ℕ := ⌊4*ε/fullTurn⌋₊ + 2 with hK
  set n0 : ℝ → ℤ := fun m => ⌈(c-2*ε-m)/fullTurn⌉ with hn0
  set v : α → Fin K ⊕ Fin K → ℝ := fun a i =>
    Sum.elim (fun j : Fin K => -(d a + fullTurn*((n0 (d a) : ℝ) + (j.val : ℝ))))
      (fun j : Fin K => -(f a + fullTurn*((n0 (f a) : ℝ) + (j.val : ℝ)))) i with hv
  set g : α → ℝ → ℝ := fun a x => edgeData A B C r c ε (d a) (f a) x with hg
  have hmem : ∀ (m x : ℝ) (n : ℤ), c-2*ε ≤ -x → -x ≤ c+2*ε → -x = m+fullTurn*n →
      ∃ j : Fin K, -(m + fullTurn*((n0 m : ℝ) + (j.val : ℝ))) = x := by
    intro m x n h1 h2 h
    have hlow : n0 m ≤ n := Int.ceil_le.2 (by rw [div_le_iff₀ hT]; linarith)
    have hup : (n : ℝ) ≤ (c-2*ε-m)/fullTurn + 4*ε/fullTurn := by
      rw [← add_div, le_div_iff₀ hT]
      linarith
    have hge : (c-2*ε-m)/fullTurn ≤ (n0 m : ℝ) := Int.le_ceil _
    have h0 : (0 : ℤ) ≤ n - n0 m := by omega
    have h3 : (n - n0 m).toNat < K := by
      have hcast : (((n - n0 m).toNat : ℕ) : ℝ) = (n : ℝ) - (n0 m : ℝ) := by
        have : (((n - n0 m).toNat : ℕ) : ℤ) = n - n0 m := Int.toNat_of_nonneg h0
        exact_mod_cast this
      have h4 : (n - n0 m).toNat ≤ ⌊4*ε/fullTurn⌋₊ := Nat.le_floor (by rw [hcast]; linarith)
      omega
    refine ⟨⟨(n - n0 m).toNat, h3⟩, ?_⟩
    have : (((n - n0 m).toNat : ℕ) : ℝ) = (n : ℝ) - (n0 m : ℝ) := by
      have : (((n - n0 m).toNat : ℕ) : ℤ) = n - n0 m := Int.toNat_of_nonneg h0
      exact_mod_cast this
    show -(m + fullTurn*((n0 m : ℝ) + (((n - n0 m).toNat : ℕ) : ℝ))) = x
    rw [this, add_sub_cancel]
    linarith
  have hgvalid : ∀ a, IsPiecewiseConstantBoundaryData (g a) (Finset.univ.image (v a)) := by
    intro a
    refine edgeData_valid A B C r c ε (d a) (f a) _ (fun x n h1 h2 h => ?_) (fun x n h1 h2 h => ?_)
    · obtain ⟨j, hj⟩ := hmem (d a) x n h1 h2 h
      exact Finset.mem_image.2 ⟨Sum.inl j, Finset.mem_univ _, hj⟩
    · obtain ⟨j, hj⟩ := hmem (f a) x n h1 h2 h
      exact Finset.mem_image.2 ⟨Sum.inr j, Finset.mem_univ _, hj⟩
  have hgL : ∀ a y, Tendsto (g a) (𝓝[<] y) (𝓝 (leftLim (g a) y)) := fun a y => by
    obtain ⟨L, hL⟩ := (exists_side (hgvalid a) y).1
    rwa [show leftLim (g a) y = L from hL.limUnder_eq]
  have hgR : ∀ a y, Tendsto (g a) (𝓝[>] y) (𝓝 (rightLim (g a) y)) := fun a y => by
    obtain ⟨R, hR⟩ := (exists_side (hgvalid a) y).2
    rwa [show rightLim (g a) y = R from hR.limUnder_eq]
  have hoff : ∀ a (y : ℝ) (l : Filter ℝ), l ≤ 𝓝[≠] y → g a =ᶠ[l] (b a).value := by
    intro a y l hl
    have h : (((b a).changes : Set ℝ) \ {y})ᶜ ∈ 𝓝 y :=
      ((b a).changes.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    refine Filter.Eventually.filter_mono hl ?_
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with t ht hty
    exact (hbg a t fun htJ => ht ⟨htJ, hty⟩).symm
  have hbL : ∀ a y, leftLim (b a).value y = leftLim (g a) y := fun a y =>
    ((hgL a y).congr' (hoff a y _ (nhdsLT_le_nhdsNE y))).limUnder_eq
  have hbR : ∀ a y, rightLim (b a).value y = rightLim (g a) y := fun a y =>
    ((hgR a y).congr' (hoff a y _ (nhdsGT_le_nhdsNE y))).limUnder_eq
  have hsame : ∀ a (M : Finset ℝ), IsPiecewiseConstantBoundaryData (g a) M → ∀ y ∉ M,
      leftLim (g a) y = rightLim (g a) y := by
    intro a M hM y hy
    have h : Tendsto (g a) (𝓝 y) (𝓝 (g a y)) :=
      tendsto_const_nhds.congr' ((hM y hy).mono fun z hz => hz.symm)
    have h1 : leftLim (g a) y = g a y := (h.mono_left nhdsWithin_le_nhds).limUnder_eq
    have h2 : rightLim (g a) y = g a y := (h.mono_left nhdsWithin_le_nhds).limUnder_eq
    rw [h1, h2]
  set J : α → Finset ℝ := fun a => jumpSet (b a).value (b a).changes with hJdef
  have hJ : ∀ a y, y ∈ J a ↔ ∃ i, (leftLim (g a) (v a i) ≠ rightLim (g a) (v a i)) ∧ v a i = y := by
    intro a y
    have hy : y ∈ J a ↔ y ∈ (b a).changes ∧ leftLim (g a) y ≠ rightLim (g a) y := by
      show y ∈ (b a).changes.filter _ ↔ _
      rw [Finset.mem_filter, hbL, hbR]
    rw [hy]
    constructor
    · rintro ⟨-, hne⟩
      have : y ∈ Finset.univ.image (v a) := by
        by_contra h
        exact hne (hsame a _ (hgvalid a) y h)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨i, hne, rfl⟩
    · rintro ⟨i, hne, rfl⟩
      refine ⟨?_, hne⟩
      by_contra h
      have h1 : leftLim (b a).value (v a i) = (b a).value (v a i) := by
        have ht : Tendsto (b a).value (𝓝 (v a i)) (𝓝 ((b a).value (v a i))) :=
          tendsto_const_nhds.congr' ((hb a (v a i) h).mono fun z hz => hz.symm)
        exact (ht.mono_left nhdsWithin_le_nhds).limUnder_eq
      have h2 : rightLim (b a).value (v a i) = (b a).value (v a i) := by
        have ht : Tendsto (b a).value (𝓝 (v a i)) (𝓝 ((b a).value (v a i))) :=
          tendsto_const_nhds.congr' ((hb a (v a i) h).mono fun z hz => hz.symm)
        exact (ht.mono_left nhdsWithin_le_nhds).limUnder_eq
      rw [hbL] at h1
      rw [hbR] at h2
      exact hne (h1.trans h2.symm)
  have hgm : Measurable fun q : α × ℝ => g q.1 q.2 := by
    refine measurable_stair (hd.comp measurable_fst) (hf.comp measurable_fst) ?_ A B C r
    exact measurable_const.max (measurable_const.min measurable_snd.neg)
  have hn0m : ∀ m : α → ℝ, Measurable m → Measurable fun a => ((n0 (m a) : ℤ) : ℝ) := fun m hm =>
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_ceil.comp ((measurable_const.sub hm).div_const _))
  have hvm : ∀ i, Measurable fun a => v a i := by
    rintro (j | j)
    · exact (hd.add (measurable_const.mul ((hn0m d hd).add_const _))).neg
    · exact (hf.add (measurable_const.mul ((hn0m f hf).add_const _))).neg
  have hside : ∀ w : α × ℝ → ℝ, Measurable w →
      (Measurable fun q : α × ℝ => leftLim (g q.1) (w q)) ∧
      Measurable fun q : α × ℝ => rightLim (g q.1) (w q) := by
    intro w hw
    have hg' : Measurable fun p : (α × ℝ) × ℝ => g p.1.1 p.2 :=
      hgm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    refine ⟨measurable_of_tendsto_side (g := fun q : α × ℝ => g q.1) hg' hw
        (s := fun q n => w q - 1/((n : ℝ)+1)) (l := fun q => 𝓝[<] (w q))
        (fun n => hw.sub_const _) (fun q => seq_left _) (fun q => hgL _ _),
      measurable_of_tendsto_side (g := fun q : α × ℝ => g q.1) hg' hw
        (s := fun q n => w q + 1/((n : ℝ)+1)) (l := fun q => 𝓝[>] (w q))
        (fun n => hw.add_const _) (fun q => seq_right _) (fun q => hgR _ _)⟩
  set e : Fin (K+K) ≃ Fin K ⊕ Fin K := finSumFinEquiv.symm with he
  have hfam : Measurable fun q : α × ℝ => wordOf (g q.1) (J q.1) k (-q.2) θ := by
    refine measurable_wordOf_family (M := K+K) (v := fun q i => v q.1 (e i))
      (P := fun q i => leftLim (g q.1) (v q.1 (e i)) ≠ rightLim (g q.1) (v q.1 (e i)))
      (fun q y => ?_) (fun i => (hvm (e i)).comp measurable_fst) (fun i => ?_) measurable_snd.neg
      measurable_const (fun i => (hside _ ((hvm (e i)).comp measurable_fst)).1)
      (fun i => (hside _ ((hvm (e i)).comp measurable_fst)).2)
      (hside _ measurable_snd.neg).1 (hside _ measurable_snd.neg).2
    · rw [hJ]
      constructor
      · rintro ⟨i, h1, h2⟩
        exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact h1, by rw [e.apply_symm_apply]; exact h2⟩
      · rintro ⟨i, h1, h2⟩
        exact ⟨e i, h1, h2⟩
    · exact (measurableSet_eq_fun (hside _ ((hvm (e i)).comp measurable_fst)).1
        (hside _ ((hvm (e i)).comp measurable_fst)).2).compl
  have hword : (fun q : α × ℝ => (b q.1).word k (-q.2) θ) =
      fun q => wordOf (g q.1) (J q.1) k (-q.2) θ := by
    funext q
    show wordOf (b q.1).value (J q.1) k (-q.2) θ = _
    unfold wordOf
    simp only [hbL, hbR]
  rw [hword]
  exact hfam

end IGBlueprint.Lib.EdgeWord
