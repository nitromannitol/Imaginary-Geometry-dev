import IGBlueprint.Lib.N30_3FinKern
import IGBlueprint.Lib.N30_3FinCir
import IGBlueprint.Lib.N30_3FinJo

/-!
# Node 30.3: joined entries have a known difference (`JoinStep`)

If the closures of two increasing unions of connected plates meet at a point `y` of `U`, then a plate function which
is `a i` on the first and `a j` on the second takes both values on all circles of radius `ρ ∈ (ε, R)` around `y`, so its
energy is at least `(a i - a j)² log (R/ε) / (4π²)`. Bounded costs therefore force `a i = a j` (`eq_of_touch`). The
geometry of the plates comes from `StageGeo` at each stage (`plates_mono`, `plates_conn`, `plates_far`). So the law of the
integers given the records lives where `k i - k j` has one value, and this value is read from the kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinJn

open IGBlueprint IGBlueprint.Lib.N30_3Fin

/-! ### Bounded costs at a point of contact -/

/-- A connected set with points near `y` and far from `y` meets the circles between. -/
theorem meets_sphere {E : Set ℂ} (hE : IsPreconnected E) {y p : ℂ} {ε R ρ : ℝ} (hρ : ρ ∈ Ioo ε R)
    (hn : (Metric.ball y ε ∩ E).Nonempty) (hp : p ∈ E) (hR : R ≤ dist p y) :
    ∃ w ∈ Metric.sphere y ρ, w ∈ E := by
  obtain ⟨q, hq, hqE⟩ := hn
  obtain ⟨w, hw, hwρ⟩ := hE.intermediate_value hqE hp (f := fun w => dist w y)
    (continuous_id.dist continuous_const).continuousOn
    ⟨((Metric.mem_ball.1 hq).trans hρ.1).le, hρ.2.le.trans hR⟩
  exact ⟨w, hwρ, hw⟩

variable {m : ℕ}

/-- **Plates which touch in the limit have the same value** if the costs are bounded. -/
theorem eq_of_touch {U : Window} {E : ℕ → Plates m} {a : Charges m} (ha : finiteCost U E a) {i j : Fin m}
    (hmi : Monotone fun t => E t i) (hmj : Monotone fun t => E t j)
    (hci : ∀ t, IsPreconnected (E t i)) (hcj : ∀ t, IsPreconnected (E t j)) {y : ℂ} (hy : y ∈ points U)
    (hfi : ∃ p ∈ E 0 i, p ≠ y) (hfj : ∃ p ∈ E 0 j, p ≠ y)
    (hyi : y ∈ closure (⋃ t, E t i)) (hyj : y ∈ closure (⋃ t, E t j)) : a i = a j := by
  by_contra hne
  obtain ⟨p, hp, hpy⟩ := hfi
  obtain ⟨q, hq, hqy⟩ := hfj
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 U.isOpen y hy
  obtain ⟨hex, C, hC⟩ := ha
  set R := min δ (min (dist p y) (dist q y)) with hRdef
  have hR : 0 < R := lt_min hδ (lt_min (dist_pos.2 hpy) (dist_pos.2 hqy))
  have hRU : Metric.ball y R ⊆ (U : Set ℂ) := (Metric.ball_subset_ball (min_le_left _ _)).trans hδU
  have hRp : R ≤ dist p y := (min_le_right _ _).trans (min_le_left _ _)
  have hRq : R ≤ dist q y := (min_le_right _ _).trans (min_le_right _ _)
  have hD : (0 : ℝ) < ((a i : ℝ) - a j) ^ 2 := by
    have : (a i : ℝ) - a j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    positivity
  set M : ℝ := (|C| + 1) * (4 * π ^ 2) / ((a i : ℝ) - a j) ^ 2 with hM
  have hπ := Real.pi_pos
  have hMpos : 0 < M := by positivity
  set ε := R * Real.exp (-M) with hε
  have hε0 : 0 < ε := by positivity
  have hεR : ε < R := by
    have : Real.exp (-M) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    calc ε < R * 1 := mul_lt_mul_of_pos_left this hR
      _ = R := mul_one R
  have hlog : Real.log (R / ε) = M := by
    have : R / ε = Real.exp M := by rw [hε, Real.exp_neg]; field_simp
    rw [this, Real.log_exp]
  have near : ∀ {l : Fin m}, y ∈ closure (⋃ t, E t l) → ∃ t, (Metric.ball y ε ∩ E t l).Nonempty := by
    intro l hl
    obtain ⟨w, hw, hwE⟩ := mem_closure_iff.1 hl _ Metric.isOpen_ball (Metric.mem_ball_self hε0)
    obtain ⟨t, ht⟩ := mem_iUnion.1 hwE
    exact ⟨t, w, hw, ht⟩
  obtain ⟨t₁, w₁, hw₁, h₁⟩ := near hyi
  obtain ⟨t₂, w₂, hw₂, h₂⟩ := near hyj
  set t := max t₁ t₂
  have hle : (|C| + 1 : ℝ) ≤ plateCost U (E t) a := by
    obtain ⟨g₀, hg₀⟩ := hex t
    refine le_csInf ⟨_, g₀, hg₀, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have val : ∀ l, ∀ w ∈ E t l, g w = a l := fun l w hw => by
      obtain ⟨V, -, hV, hVe⟩ := hg.2.2.2 l
      exact hVe (hV hw)
    have h := N30_3FinCir.circle_bound (points U) g y ε R (a i) (a j) U.isOpen hg.1 hg.2.1 hε0 hεR hRU
      (fun ρ hρ => by
        obtain ⟨w, hw, hwE⟩ := meets_sphere (hci t) hρ ⟨w₁, hw₁, hmi (le_max_left _ _) h₁⟩
          (hmi (Nat.zero_le t) hp) hRp
        exact ⟨w, hw, val i w hwE⟩)
      (fun ρ hρ => by
        obtain ⟨w, hw, hwE⟩ := meets_sphere (hcj t) hρ ⟨w₂, hw₂, hmj (le_max_right _ _) h₂⟩
          (hmj (Nat.zero_le t) hq) hRq
        exact ⟨w, hw, val j w hwE⟩)
    rw [hlog] at h
    refine le_trans (le_of_eq ?_) h
    rw [hM]
    generalize ((a i : ℝ) - a j) ^ 2 = D at hD
    have hD' := hD.ne'
    field_simp
  have h3 : plateCost U (E t) a ≤ C := hC ⟨t, rfl⟩
  linarith [le_abs_self C]

/-! ### Reading a constant from a kernel -/

/-- **The value of a difference which is almost surely constant** is a measurable function of the law. -/
theorem read_const {X : Type} [MeasurableSpace X] {K : X → Measure (Charges m)} (hK : Measurable K)
    (i j : Fin m) : ∃ f : X → ℤ, Measurable f ∧ ∀ z c, IsProbabilityMeasure (K z) →
      K z {k | k i - k j = c}ᶜ = 0 → f z = c := by
  let S : ℤ → Set (Charges m) := fun c => {k | k i - k j = c}
  have hS : ∀ c, MeasurableSet (S c) := fun c => (Set.to_countable _).measurableSet
  let e : ℕ → ℤ := Equiv.intEquivNat.symm
  let p : X → ℕ → Prop := fun z N => K z (S (e N))ᶜ = 0 ∨ ∀ N', K z (S (e N'))ᶜ ≠ 0
  have hp : ∀ z, ∃ N, p z N := fun z => by
    by_cases h : ∃ N, K z (S (e N))ᶜ = 0
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr fun N' h' => h ⟨N', h'⟩⟩
  have h1 : ∀ N, MeasurableSet {z | K z (S (e N))ᶜ = 0} := fun N =>
    ((Measure.measurable_coe (hS (e N)).compl).comp hK) (measurableSet_singleton 0)
  have hm : ∀ N, MeasurableSet {z | p z N} := fun N => by
    have : {z | p z N} = {z | K z (S (e N))ᶜ = 0} ∪ ⋂ N', {z | K z (S (e N'))ᶜ = 0}ᶜ := by
      ext z; simp [p]
    rw [this]
    exact (h1 N).union (.iInter fun N' => (h1 N').compl)
  refine ⟨fun z => e (Nat.find (hp z)), (measurable_of_countable e).comp (measurable_find hp hm),
    fun z c hz hc => ?_⟩
  have hec : e (Equiv.intEquivNat c) = c := Equiv.symm_apply_apply _ c
  have h2 : K z (S (e (Nat.find (hp z))))ᶜ = 0 := by
    rcases Nat.find_spec (hp z) with h | h
    · exact h
    · exact absurd (by rw [hec]; exact hc) (h (Equiv.intEquivNat c))
  have h3 : K z ((S (e (Nat.find (hp z))))ᶜ ∪ (S c)ᶜ) = 0 := measure_union_null h2 hc
  by_contra hne
  have h4 : (S (e (Nat.find (hp z))))ᶜ ∪ (S c)ᶜ = univ := by
    refine eq_univ_of_forall fun k => ?_
    by_contra hk
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hk
    exact hne (hk.1.symm.trans hk.2)
  rw [h4, measure_univ] at h3
  exact one_ne_zero h3

/-! ### The plates of the stages -/

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {r : SurveyRun d m Ω}

/-- A request of a prefix is found in the longer schedule. -/
theorem exists_of_prefix {k k' : ℕ} {s : Schedule n k} {s' : Schedule n k'}
    (h : (List.ofFn s).IsPrefix (List.ofFn s')) (l : Fin k) : ∃ l', s' l' = s l := by
  have h1 : s l ∈ List.ofFn s' := h.subset (List.mem_ofFn.2 ⟨l, rfl⟩)
  exact List.mem_ofFn.1 h1

omit [MeasurableSpace Ω] in
theorem mem_plates (g : Advances r) {x : Ω} {i : Fin m} (hi : r.active x i) {t : ℕ} {y : ℂ} :
    y ∈ g.plates x t i ↔ ∃ l, (g.requests t x l).label = (r.s x i).label ∧ y ∈ (g.stage t).pieces x l := by
  unfold Advances.plates
  rw [ite_eq_left hi]
  simp only [mem_iUnion, exists_prop]

/-- The geometry of the pieces of one stage which is used. -/
def Nice (r' : SurveyRun d m Ω) (x : Ω) : Prop :=
  ∀ i, r'.active x i → IsConnected (r'.pieces x i) ∧ r'.anchor x i ∈ r'.pieces x i ∧
    ∃ y ∈ r'.pieces x i, y ≠ r'.anchor x i

omit [MeasurableSpace Ω] in
theorem active_of_mem {r' : SurveyRun d m Ω} {x : Ω} {l : Fin m} {y : ℂ} (h : y ∈ r'.pieces x l) :
    r'.active x l := by
  by_contra hl
  unfold SurveyRun.pieces at h
  rw [ite_eq_right hl] at h
  exact h

omit [MeasurableSpace Ω] in
theorem plates_mono (g : Advances r) {x : Ω} {i : Fin m} (hi : r.active x i)
    (h : ∀ t, (List.ofFn (g.requests t x)).IsPrefix (List.ofFn (g.requests (t + 1) x))) :
    Monotone fun t => g.plates x t i := by
  refine monotone_nat_of_le_succ fun t y hy => ?_
  obtain ⟨l, hl, hyl⟩ := (mem_plates g hi).1 hy
  obtain ⟨l', hl'⟩ := exists_of_prefix (h t) l
  refine (mem_plates g hi).2 ⟨l', by rw [hl', hl], ?_⟩
  have e : (g.stage (t + 1)).pieces x l' = (g.stage t).pieces x l := by
    simp only [SurveyRun.pieces, SurveyRun.active, Advances.stage, hl']
    congr
  rw [e]; exact hyl

omit [MeasurableSpace Ω] in
theorem plates_conn (g : Advances r) {x : Ω} {i : Fin m} (hi : r.active x i) {t : ℕ}
    (h : Nice (g.stage t) x) : IsPreconnected (g.plates x t i) := by
  refine isPreconnected_of_forall (d.z (r.s x i).label) fun y hy => ?_
  obtain ⟨l, hl, hyl⟩ := (mem_plates g hi).1 hy
  obtain ⟨h1, h2, -⟩ := h l (active_of_mem hyl)
  refine ⟨(g.stage t).pieces x l, fun w hw => (mem_plates g hi).2 ⟨l, hl, hw⟩, ?_, hyl, h1.isPreconnected⟩
  have e : (g.stage t).anchor x l = d.z (r.s x i).label := congrArg d.z hl
  rw [← e]; exact h2

omit [MeasurableSpace Ω] in
theorem plates_far (g : Advances r) {x : Ω} {i : Fin m} (hi : r.active x i) {t : ℕ}
    (h : Nice (g.stage t) x) (hp : (List.ofFn (r.s x)).IsPrefix (List.ofFn (g.requests t x))) (y : ℂ) :
    ∃ p ∈ g.plates x t i, p ≠ y := by
  obtain ⟨l, hl⟩ := exists_of_prefix hp i
  have hact : (g.stage t).active x l := by
    show (g.requests t x l).atCut ≠ .seed
    rw [hl]; exact hi
  obtain ⟨-, h2, w, hw, hwa⟩ := h l hact
  have hs : ∀ v ∈ (g.stage t).pieces x l, v ∈ g.plates x t i := fun v hv =>
    (mem_plates g hi).2 ⟨l, by rw [hl], hv⟩
  by_cases hy : w = y
  · exact ⟨_, hs _ h2, fun e => hwa (hy.trans e.symm)⟩
  · exact ⟨w, hs _ hw, hy⟩

omit [MeasurableSpace Ω] in
/-- **Joined entries have equal displacements** in the lattice of the limit. -/
theorem lattice_joined (g : Advances r) {x : Ω} (hn : ∀ t, Nice (g.stage t) x)
    (h0 : (List.ofFn (r.s x)).IsPrefix (List.ofFn (g.requests 0 x)))
    (h : ∀ t, (List.ofFn (g.requests t x)).IsPrefix (List.ofFn (g.requests (t + 1) x)))
    {i j : Fin m} (hij : g.joined x i j) {a : Charges m} (ha : a ∈ r.lattice x (g.plates x)) : a i = a j := by
  obtain ⟨hi, hj, y, ⟨hyU, hyi⟩, hyj⟩ := hij
  exact eq_of_touch ha.2 (plates_mono g hi h) (plates_mono g hj h) (fun t => plates_conn g hi (hn t))
    (fun t => plates_conn g hj (hn t)) hyU (plates_far g hi (hn 0) h0 y) (plates_far g hj (hn 0) h0 y) hyi hyj

/-- The mass outside the coset vanishes. -/
theorem null_off {B : Set (Charges m)} {k : Charges m} {ν : Measure (Charges m)}
    (h : ∀ a, 0 < ν {k + a} ↔ a ∈ B) {i j : Fin m} (hB : ∀ a ∈ B, a i = a j) :
    ν {l | l i - l j = k i - k j}ᶜ = 0 := by
  rw [← biUnion_of_singleton {l : Charges m | l i - l j = k i - k j}ᶜ, measure_biUnion_null_iff (Set.to_countable _)]
  intro l hl
  by_contra hne
  have h1 : l - k ∈ B := (h _).1 (by rw [add_sub_cancel]; exact pos_iff_ne_zero.2 hne)
  have h2 := hB _ h1
  refine hl ?_
  show l i - l j = k i - k j
  simp only [Pi.sub_apply] at h2
  omega

/-- **Joined entries have a known difference.** -/
theorem join_step_of (hG : StageGeo) : JoinStep := by
  intro n m Ω _ d P r hs ha hc hpos g hg hK
  obtain ⟨K, ⟨hZ, -, hKm, hKp, -⟩, hlaw⟩ := hK
  obtain ⟨hst, hpre⟩ := hg
  have hposs : ∀ t, ∀ᵐ x ∂P, x ∈ (g.stage t).positive := fun t => by
    filter_upwards [hpos, hpre] with x ⟨i, hi⟩ hx
    obtain ⟨l, hl⟩ := exists_of_prefix (s' := g.requests 0 x) (hx 0).1 i
    obtain ⟨l, hl⟩ := exists_of_prefix (s' := g.requests t x) (hx t).1 i
    exact ⟨l, by show (g.requests t x l).atCut ≠ .seed; rw [hl]; exact hi⟩
  have hnice : ∀ᵐ x ∂P, ∀ t, Nice (g.stage t) x := ae_all_iff.2 fun t => by
    filter_upwards [hG P (g.stage t) hs (hst t).1 (hst t).2 (hposs t)] with x hx i hi
    obtain ⟨-, h1, h2, -, h3⟩ := hx.1 i hi
    exact ⟨h1, h2, h3⟩
  have hD : ∀ i j : Fin m, ∃ D : Set (ℕ → Reports n), MeasurableSet D ∧ ∀ᵐ x ∂P,
      (g.records x ∈ D ↔ g.joined x i j) :=
    N30_3FinJo.joined_known P r g.count g.stage hs (fun t => ⟨rfl, rfl, (hst t).1, (hst t).2⟩)
      (hpre.mono fun x hx => (hx 0).1)
  choose D hDm hDe using hD
  choose f hfm hf using fun i j => read_const (m := m) hKm.measurable_mk i j
  refine ⟨hZ, fun z i j => if z ∈ D i j then some (f i j z) else none, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      Measurable.ite (hDm i j) (N30_2Rec.measurable_some'.comp (hfm i j)) measurable_const
  · filter_upwards [hlaw, hnice, hpre, ae_all_iff.2 fun i => ae_all_iff.2 fun j => hDe i j,
      ae_of_ae_map hZ hKm.ae_eq_mk] with x h1 h2 h3 h4 h5
    funext i j
    show (if g.records x ∈ D i j then some (f i j (g.records x)) else none) = _
    by_cases hij : g.joined x i j
    · rw [ite_eq_left ((h4 i j).2 hij), ite_eq_left hij]
      congr 1
      refine hf i j _ _ (h5 ▸ h1.1) ?_
      rw [← h5]
      exact null_off h1.2.1 fun a ha => lattice_joined g h2 (h3 0).1 (fun t => (h3 t).2.1) hij ha
    · rw [ite_eq_right fun h => hij ((h4 i j).1 h), ite_eq_right hij]

end IGBlueprint.Lib.N30_3FinJn
