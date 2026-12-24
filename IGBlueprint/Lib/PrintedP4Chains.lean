import Mathlib

/-!
# Connectedness of the closure of a countable family, by chains

The closure of a family of points in the plane is connected if any two of its points are joined by chains of
arbitrarily small steps which stay in a bounded set. For a countable family this is a countable condition, and a
family which is dense in a connected set satisfies it.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Relation

namespace IGBlueprint.PrintedIV

variable {ι : Type*}

/-- A step of size below `ε` to a point of norm at most `M`. -/
def Step (f : ι → ℂ) (ε M : ℝ) (a b : ι) : Prop := dist (f a) (f b) < ε ∧ ‖f b‖ ≤ M

/-- Any two points of the family are joined by chains of small steps in a bounded set. -/
def Chained (f : ι → ℂ) : Prop :=
  ∀ a b : ι, ∃ M : ℕ, ∀ n : ℕ, ReflTransGen (Step f (1 / ((n : ℝ) + 1)) M) a b

theorem isPreconnected_of_chained {f : ι → ℂ} (hf : Chained f) : IsPreconnected (closure (range f)) := by
  rw [isPreconnected_closed_iff]
  intro U V hU hV hcov hUne hVne
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hmem (a : ι) : f a ∈ closure (range f) := subset_closure (mem_range_self a)
  have side : ∀ {U V : Set ℂ}, IsClosed V → closure (range f) ⊆ U ∪ V → (closure (range f) ∩ U).Nonempty →
      closure (range f) ∩ (U ∩ V) = ∅ → ∃ a, f a ∈ U ∧ f a ∉ V := by
    intro U V hV hcov hUne hne
    obtain ⟨x, hx, hxU⟩ := hUne
    have hxV : x ∉ V := fun h => eq_empty_iff_forall_notMem.1 hne x ⟨hx, hxU, h⟩
    obtain ⟨y, hyV, ⟨a, rfl⟩⟩ := mem_closure_iff.1 hx _ hV.isOpen_compl hxV
    exact ⟨a, (hcov (hmem a)).resolve_right hyV, hyV⟩
  obtain ⟨a, haU, haV⟩ := side hV hcov hUne hne
  obtain ⟨b, hbV, hbU⟩ := side hU (by rwa [union_comm]) hVne (by rwa [inter_comm V])
  obtain ⟨M, hM⟩ := hf a b
  let R : ℝ := max (M : ℝ) ‖f a‖
  have hA : IsCompact (closure (range f) ∩ U ∩ closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left (isClosed_closure.inter hU)
  have hB : IsClosed (closure (range f) ∩ V) := isClosed_closure.inter hV
  have hd : Disjoint (closure (range f) ∩ U ∩ closedBall 0 R) (closure (range f) ∩ V) :=
    disjoint_left.2 fun x h1 h2 => eq_empty_iff_forall_notMem.1 hne x ⟨h1.1.1, h1.1.2, h2.2⟩
  obtain ⟨δ, hδ, hdist⟩ := hd.exists_thickenings hA hB
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hstay : ∀ c, ReflTransGen (Step f (1 / ((n : ℝ) + 1)) M) a c → f c ∈ U ∧ ‖f c‖ ≤ R := by
    intro c hc
    induction hc with
    | refl => exact ⟨haU, le_max_right _ _⟩
    | @tail d e _ h ih =>
      have heR : ‖f e‖ ≤ R := h.2.trans (le_max_left _ _)
      refine ⟨(hcov (hmem e)).resolve_right fun heV => ?_, heR⟩
      have h1 : f e ∈ thickening δ (closure (range f) ∩ U ∩ closedBall 0 R) :=
        mem_thickening_iff.2 ⟨f d, ⟨⟨hmem d, ih.1⟩, mem_closedBall_zero_iff.2 ih.2⟩, by
          rw [dist_comm]; exact h.1.trans hn⟩
      have h2 : f e ∈ thickening δ (closure (range f) ∩ V) :=
        self_subset_thickening hδ _ ⟨hmem e, heV⟩
      exact disjoint_left.1 hdist h1 h2
  exact hbU (hstay b (hM n)).1

/-- A family dense in a bounded connected set is chained inside it. -/
theorem reflTransGen_of_dense {f : ι → ℂ} {T : Set ℂ} (hT : IsPreconnected T) {M ε : ℝ} (hε : 0 < ε)
    (hM : ∀ a, f a ∈ T → ‖f a‖ ≤ M) (hd : T ⊆ closure (range f ∩ T)) {a b : ι} (ha : f a ∈ T)
    (hb : f b ∈ T) : ReflTransGen (Step f ε M) a b := by
  set C : Set ι := {c | f c ∈ T ∧ ReflTransGen (Step f ε M) a c} with hC
  let U := ⋃ c ∈ C, ball (f c) (ε / 2)
  let V := ⋃ c ∈ {c | f c ∈ T ∧ c ∉ C}, ball (f c) (ε / 2)
  have hε2 : 0 < ε / 2 := by positivity
  by_contra hab
  have hbC : b ∉ C := fun h => hab h.2
  have haC : a ∈ C := ⟨ha, .refl⟩
  have hcov : T ⊆ U ∪ V := fun x hx => by
    obtain ⟨y, ⟨⟨c, rfl⟩, hcT⟩, hy⟩ := Metric.mem_closure_iff.1 (hd hx) _ hε2
    by_cases hc : c ∈ C
    · exact Or.inl (mem_iUnion₂.2 ⟨c, hc, hy⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨c, ⟨hcT, hc⟩, hy⟩)
  obtain ⟨x, -, hxU, hxV⟩ := hT U V (isOpen_biUnion fun _ _ => isOpen_ball) (isOpen_biUnion fun _ _ => isOpen_ball)
    hcov ⟨f a, ha, mem_iUnion₂.2 ⟨a, haC, mem_ball_self hε2⟩⟩
    ⟨f b, hb, mem_iUnion₂.2 ⟨b, ⟨hb, hbC⟩, mem_ball_self hε2⟩⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxU
  obtain ⟨d, hd', hxd⟩ := mem_iUnion₂.1 hxV
  refine hd'.2 ⟨hd'.1, hc.2.tail ⟨?_, hM d hd'.1⟩⟩
  calc dist (f c) (f d) ≤ dist x (f c) + dist x (f d) := dist_triangle_left _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxc hxd
    _ = ε := add_halves ε

/-- Whether two indices are joined by a chain is measurable in a parameter. -/
theorem measurableSet_reflTransGen {X ι : Type*} [MeasurableSpace X] [Countable ι] {R : X → ι → ι → Prop}
    (hR : ∀ a b, MeasurableSet {x | R x a b}) (a b : ι) : MeasurableSet {x | ReflTransGen (R x) a b} := by
  let p : ℕ → ι → X → Prop := Nat.rec (fun c _ => a = c) fun _ q c x => ∃ d, q d x ∧ R x d c
  have hp : ∀ n c, MeasurableSet {x | p n c x} := by
    intro n
    induction n with
    | zero => exact fun c => MeasurableSet.const (a = c)
    | succ n ih =>
      intro c
      have e : {x | p (n + 1) c x} = ⋃ d, {x | p n d x} ∩ {x | R x d c} := by
        ext x
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        rfl
      rw [e]
      exact MeasurableSet.iUnion fun d => (ih d).inter (hR d c)
  have e : {x | ReflTransGen (R x) a b} = ⋃ n, {x | p n b x} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ h ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, _, hn, h⟩
    · rintro ⟨n, hn⟩
      induction n generalizing b with
      | zero =>
        change a = b at hn
        exact hn ▸ .refl
      | succ n ih =>
        obtain ⟨d, hd, h⟩ := hn
        exact (ih d hd).tail h
  rw [e]
  exact MeasurableSet.iUnion fun n => hp n b

theorem measurableSet_chained {X : Type*} [MeasurableSpace X] [Countable ι] {f : X → ι → ℂ}
    (hf : ∀ a, Measurable fun x => f x a) : MeasurableSet {x | Chained (f x)} := by
  simp only [Chained, ← mem_ofPred_eq (p := fun x => ReflTransGen _ _ _), setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iUnion fun M =>
    MeasurableSet.iInter fun n => measurableSet_reflTransGen (fun c d => ?_) a b
  exact (measurableSet_lt ((hf c).dist (hf d)) measurable_const).inter
    (measurableSet_le (hf d).norm measurable_const)

end IGBlueprint.PrintedIV
