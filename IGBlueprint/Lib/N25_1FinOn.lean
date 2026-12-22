import IGBlueprint.Lib.N25_1FinCut

/-!
# Node 25.1: measurability on a set, and the state of a list of requests

`On D f`: the restriction of `f` to `D` is measurable. `state` keeps, for a list of requests, its
report, its reference integer and whether all its requests are seeds; `state_append` computes the
state after one more request from the data `en` of that request.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Rec

/-! ## Measurability on a set -/

section On

variable {X E E' : Type} [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace E']

/-- The function is measurable on the set. -/
def On (D : Set X) (f : X → E) : Prop := Measurable fun x : D => f x

variable {D D' : Set X} {f f' : X → E} {g : X → E'}

theorem On.mono (h : On D f) (hD : D' ⊆ D) : On D' f :=
  Measurable.comp (g := fun x : D => f x) h (measurable_inclusion hD)

theorem On.of (h : Measurable f) : On D f := h.comp measurable_subtype_coe

theorem On.comp {k : E → E'} (h : On D f) (hk : Measurable k) : On D fun x => k (f x) :=
  Measurable.comp hk h

theorem On.prodMk (h : On D f) (h' : On D g) : On D fun x => (f x, g x) := Measurable.prodMk h h'

theorem On.congr (h : On D f) (hf : ∀ x ∈ D, f' x = f x) : On D f' := by
  have : (fun x : D => f' x) = fun x : D => f x := funext fun x => hf x x.2
  show Measurable _
  rw [this]; exact h

theorem On.inter (h : On D f) (hD : MeasurableSet D) {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet {x | x ∈ D ∧ f x ∈ B} := by
  have h1 := hD.subtype_image (h hB)
  convert h1 using 1
  ext x
  simp [and_comm]

theorem On.of_sets (h : ∀ B : Set E, MeasurableSet B → MeasurableSet {x | x ∈ D ∧ f x ∈ B}) :
    On D f := fun B hB => by
  refine ⟨_, h B hB, ?_⟩
  ext x
  simp

theorem On.iUnion {ι : Type} [Countable ι] {D : ι → Set X} (hD : ∀ i, MeasurableSet (D i))
    (h : ∀ i, On (D i) f) : On (⋃ i, D i) f := On.of_sets fun B hB => by
  have : {x | x ∈ ⋃ i, D i ∧ f x ∈ B} = ⋃ i, {x | x ∈ D i ∧ f x ∈ B} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => (h i).inter (hD i) hB

theorem On.union (hD : MeasurableSet D) (hD' : MeasurableSet D') (h : On D f) (h' : On D' f) :
    On (D ∪ D') f := On.of_sets fun B hB => by
  have : {x | x ∈ D ∪ D' ∧ f x ∈ B} = {x | x ∈ D ∧ f x ∈ B} ∪ {x | x ∈ D' ∧ f x ∈ B} := by
    ext x; simp only [mem_union, mem_ofPred_eq]; tauto
  rw [this]
  exact (h.inter hD hB).union (h'.inter hD' hB)

/-- A real function is measurable if its strict sublevel sets are. -/
theorem On.of_lt {f : X → ℝ} (h : ∀ a : ℝ, MeasurableSet {x | x ∈ D ∧ f x < a}) : On D f := by
  refine measurable_of_Iio fun a => ⟨_, h a, ?_⟩
  ext x
  simp

end On

/-! ## Rays at random times -/

theorem measurable_eval {β : Type} [TopologicalSpace β] [MeasurableSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {u : PlaneRay → ℝ → β}
    (hc : ∀ e ∈ Good, Continuous (u e)) (hm : ∀ t, Measurable fun e : PlaneRay => u e t) :
    Measurable fun q : ℝ × Good => u q.2.1 q.1 := by
  have h : Measurable (Function.uncurry fun (t : ℝ) (e : Good) => u e.1 t) :=
    measurable_uncurry_of_continuous_of_measurable (fun e => hc e.1 e.2)
      fun t => (hm t).comp measurable_subtype_coe
  exact h

theorem On.absolute {X : Type} [MeasurableSpace X] {D : Set X} {R : X → PlaneRay} {τ : X → ℝ}
    (hR : On D R) (hG : ∀ x ∈ D, R x ∈ Good) (hτ : On D τ) :
    On D fun x => (R x).absolute (τ x) := by
  have hq : ∀ t, Measurable fun x : D => (min (τ x) t, (⟨R x, hG x x.2⟩ : Good)) := fun t =>
    (Measurable.min hτ measurable_const).prodMk (Measurable.subtype_mk hR)
  refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact (measurable_eval (u := fun e => e.U) (fun e he => he.1) N22_1Fin.measurable_rayU).comp (hq t)
  · exact (measurable_eval (u := fun e => e.X) (fun e he => he.2.2) N22_1Fin.measurable_rayX).comp
      (hq t)
  · exact (measurable_eval (u := fun e => e.η) (fun e he => he.2.1) N22_1Fin.measurable_rayη).comp
      (hq t)
  · have : (fun x : D => decide (Continuous ((R x).absolute (τ x)).U ∧
        Continuous ((R x).absolute (τ x)).η)) = fun _ => true := funext fun x =>
      have h := good_absolute (hG x x.2) (τ x)
      decide_eq_true ⟨h.1, h.2.1⟩
    rw [this]; exact measurable_const
  · have : (fun x : D => decide (Continuous ((R x).absolute (τ x)).X)) = fun _ => true := funext
      fun x => decide_eq_true (good_absolute (hG x x.2) (τ x)).2.2
    rw [this]; exact measurable_const

theorem On.exitTime {X : Type} [MeasurableSpace X] {D : Set X} {R : X → PlaneRay}
    (hR : On D R) (hG : ∀ x ∈ D, R x ∈ Good) (V : Window) : On D fun x => (R x).exitTime V :=
  (measurable_exitTime V).comp (g := fun e : Good => e.1.exitTime V)
    (f := fun x : D => (⟨R x, hG x x.2⟩ : Good)) (Measurable.subtype_mk hR)

theorem On.leaves {X : Type} [MeasurableSpace X] {D : Set X} (hD : MeasurableSet D)
    {R : X → PlaneRay} (hR : On D R) (hG : ∀ x ∈ D, R x ∈ Good)
    (h0 : ∀ x ∈ D, Tendsto (R x).η atBot (𝓝 0)) {V : Window} (hV : (0 : ℂ) ∈ points V) :
    MeasurableSet {x | x ∈ D ∧ Leaves V (R x)} := by
  have hK : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have h1 : MeasurableSet {e : Good | ∃ s, e.1.η s ∉ points V} := by
    have : {e : Good | ∃ s, e.1.η s ∉ points V} =
        ⋃ n : ℕ, (Subtype.val : Good → PlaneRay) ⁻¹' hits (points V)ᶜ (-n) n := by
      ext e
      have := nonempty_iff (e := e.1) (K := (points V)ᶜ)
      simp only [mem_iUnion] at this
      simp only [mem_iUnion, mem_preimage, ← this]; rfl
    rw [this]
    exact MeasurableSet.iUnion fun n => measurableSet_val_hits hK _ _
  have h2 := hD.subtype_image ((Measurable.subtype_mk hR (h := fun x : D => hG x x.2)) h1)
  convert h2 using 1
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨h, hl⟩; exact ⟨h, _, hl.1⟩
  · rintro ⟨h, hs⟩; exact ⟨h, leaves_of hV (h0 x h) (hG x h).2.1 hs⟩

/-! ## The state of a list of requests -/

section State

variable {n : ℕ}

/-- The report, the reference integer, and whether all requests are seeds. -/
abbrev St (n : ℕ) := Reports n × ℤ × Bool

/-- The data of one request. -/
abbrev En (n : ℕ) := Fin n × RayCut × Ray × ℤ

/-- The reference integer after one more request. -/
def refOf (U : Window) (q : St n × En n) : ℤ :=
  if U = ⊤ ∧ q.1.2.2 = true ∧ q.2.2.1 ≠ .seed then q.2.2.2.2 else q.1.2.1

/-- The state after one more request. -/
def upd (U : Window) (q : St n × En n) : St n :=
  (q.1.1 ++ [(q.2.1, q.2.2.1, true,
    if q.2.2.1 = .seed then default else Ray.addIndex q.2.2.2.1 (-refOf U q))], refOf U q,
    q.1.2.2 && decide (q.2.2.1 = .seed))

theorem measurable_append {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → List α} {g : β → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun b => f b ++ [g b] := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · exact measurable_of_empty _
  have : Inhabited α := ⟨g b₀⟩
  refine measurable_list_of fun k => ?_
  have hk : ∀ i : ℕ, MeasurableSet {b | (f b)[i]? = none} := fun i =>
    ((measurable_getElem?' i).comp hf) N2_3.measurableSet_none_opt
  have hlen : ∀ i : ℕ, MeasurableSet {b | (f b).length ≤ i} := fun i => by
    convert hk i using 1
    ext b; simp
  have e : (fun b => (f b ++ [g b])[k]?) = fun b => if (f b).length ≤ k then
      (if k ≤ (f b).length then some (g b) else none) else (f b)[k]? := by
    funext b
    split_ifs with h1 h2
    · rw [List.getElem?_append_right h1, le_antisymm h1 h2]; simp
    · rw [List.getElem?_append_right h1]
      exact List.getElem?_eq_none (by simp; omega)
    · exact List.getElem?_append_left (not_le.1 h1)
  rw [e]
  refine Measurable.ite (hlen k) (Measurable.ite ?_ (measurable_some'.comp hg) measurable_const)
    ((measurable_getElem?' k).comp hf)
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · convert (hlen (k - 1)).compl using 1
    ext b; simp only [mem_ofPred_eq, mem_compl_iff]; omega

theorem measurable_refOf (U : Window) : Measurable (refOf (n := n) U) := by
  have h1 : MeasurableSet {q : St n × En n | q.1.2.2 = true} :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) (measurableSet_singleton true)
  have h2 : MeasurableSet {q : St n × En n | q.2.2.1 ≠ .seed} :=
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)) measurableSet_seed).compl
  refine Measurable.ite ?_ (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_snd))) (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact (MeasurableSet.const _).inter (h1.inter h2)

theorem measurable_upd (U : Window) : Measurable (upd (n := n) U) := by
  have hc : Measurable fun q : St n × En n => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hs : MeasurableSet {q : St n × En n | q.2.2.1 = .seed} := hc measurableSet_seed
  have hd : Measurable fun q : St n × En n => decide (q.2.2.1 = .seed) := by
    refine measurable_to_bool ?_
    convert hs using 1
    ext q; simp
  refine (measurable_append (measurable_fst.comp measurable_fst) ?_).prodMk
    ((measurable_refOf U).prodMk ?_)
  · refine (measurable_fst.comp measurable_snd).prodMk (hc.prodMk (measurable_const.prodMk ?_))
    refine Measurable.ite hs measurable_const ?_
    exact measurable_rayAddIndex.comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      measurable_snd))).prodMk (measurable_refOf U).neg)
  · exact (measurable_of_countable fun q : Bool × Bool => q.1 && q.2).comp
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk hd)

variable (U : Window) (z : Fin n → ℂ) (g : Fin n → Ray)

/-- The state of a list. -/
def state (l : RequestList n) : St n :=
  (Request.report U z g l .all, Request.origin U z g l, decide (∀ r ∈ l, r.atCut = .seed))

/-- The data of a request. -/
def en (r : Request n) : En n :=
  (r.label, r.atCut, if r.atCut = .seed then default else r.atCut.sample (g r.label),
    if r.atCut = .seed then 0 else r.index U z g)

theorem origin_append (l : RequestList n) (r : Request n) :
    Request.origin U z g (l ++ [r]) = refOf U (state U z g l, en U z g r) := by
  unfold refOf state en Request.origin
  by_cases hU : U = ⊤
  · simp only [hU, ite_true, true_and]
    rw [List.find?_append]
    by_cases hl : ∀ r ∈ l, r.atCut = .seed
    · have h1 : l.find? (fun r => r.atCut != .seed) = none :=
        List.find?_eq_none.2 fun r hr => by simp [hl r hr]
      rw [h1]
      by_cases hr : r.atCut = .seed
      · simp [hr]
      · have h2 : (r.atCut != RayCut.seed) = true := by simpa using hr
        have h3 : decide (∀ r ∈ l, r.atCut = .seed) = true := decide_eq_true hl
        simp only [h3, List.find?_singleton, h2, hr, ne_eq, not_false_eq_true, and_self, ite_true,
          ite_false, Option.none_or]
    · have h1 : (l.find? (fun r => r.atCut != .seed)).isSome := by
        rw [List.find?_isSome]
        push Not at hl
        obtain ⟨r, hr, hs⟩ := hl
        exact ⟨r, hr, by simpa using hs⟩
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 h1
      rw [hr']
      simp [hl]
  · simp [hU]

theorem report_append (l : RequestList n) (r : Request n) :
    Request.report U z g (l ++ [r]) .all = (upd U (state U z g l, en U z g r)).1 := by
  unfold upd
  rw [← origin_append]
  unfold Request.report
  rw [List.map_append]
  have h1 : ∀ q : Request n, q.shows .all = true := fun _ => rfl
  congr 1
  · show l.map _ = l.map _
    refine List.map_congr_left fun q hq => ?_
    by_cases hs : q.atCut = .seed
    · simp [hs]
    · have h2 : ¬ ∀ r ∈ l, r.atCut = .seed := fun h => hs (h q hq)
      rw [origin_append]
      unfold refOf state
      simp only [h2, decide_false, Bool.false_eq_true, false_and, and_false, ite_false]
  · unfold en
    simp only [List.map_cons, List.map_nil, h1, ite_true]
    by_cases hs : r.atCut = .seed <;> simp [hs]

/-- **The state after one more request.** -/
theorem state_append (l : RequestList n) (r : Request n) :
    state U z g (l ++ [r]) = upd U (state U z g l, en U z g r) := by
  refine Prod.ext (report_append U z g l r) (Prod.ext (origin_append U z g l r) ?_)
  show decide _ = (decide _ && decide _)
  rw [← Bool.decide_and]
  refine decide_eq_decide.2 ?_
  simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  rfl

end State

end IGBlueprint.Lib.N25_1Fin
