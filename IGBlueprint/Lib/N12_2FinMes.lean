import IGBlueprint.Lib.N12_2FinDom
import IGBlueprint.Lib.N12_2FinSel
import IGBlueprint.Lib.N12_2FinAsm

/-!
# Node 12.2: the law of the selected records

`rel_all`: the cuts are reliable. `lev_aem`, `pick_aem`, `data_aem`: measurability. `tail_of`: the tail of the levels.
`law_of`: the first and the second vertex have the same law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem measurable_cut : Measurable BadMask.cut := N10_10Fin.measurable_cut

/-- **The cuts are reliable**, with the same constants for both ends. -/
theorem rel_all (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : ∃ C c D₁ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ D, D₁ ≤ D → ∀ P, StripChain p k P → ∀ e full, BadMask.reliable P ((S.T e).mask p k e S.L D full) C c := by
  obtain ⟨n, a, hv⟩ := S.tests
  have hs : 2 * Real.sqrt (1 / 4096) < 1 / 16 := by
    rw [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have H : ∀ e, ∃ C c D₁ : ℝ, 0 < C ∧ 0 < c ∧ ∀ D, D₁ ≤ D → ∀ P, StripChain p k P →
      ∀ full, BadMask.reliable P ((S.T e).mask p k e S.L D full) C c := by
    intro e
    obtain ⟨-, -, -, ⟨C, c, h1, h2, h⟩, -⟩ := N10_10Fin.n10_10_fix (S.T e) p k e S.L (1 / 4096) hp hw hk (hv e).2.2.2.2.2.2.1
      (hv e).2.2.2.2.2.2.2.1 (S.works e) (one_pos.trans_le S.hL) (by norm_num) hs
    obtain ⟨D₁, h3⟩ := eventually_atTop.1 h
    exact ⟨C, c, D₁, h1, h2, h3⟩
  choose C c D₁ h1 h2 h3 using H
  have hC : ∀ e, C e ≤ max (C .bottom) (C .top) := fun e => by cases e; exacts [le_max_left _ _, le_max_right _ _]
  have hc : ∀ e, min (c .bottom) (c .top) ≤ c e := fun e => by cases e; exacts [min_le_left _ _, min_le_right _ _]
  have hD : ∀ e, D₁ e ≤ max (D₁ .bottom) (D₁ .top) := fun e => by cases e; exacts [le_max_left _ _, le_max_right _ _]
  refine ⟨max (C .bottom) (C .top), min (c .bottom) (c .top), max (D₁ .bottom) (D₁ .top), (h1 .bottom).trans_le (hC _), lt_min (h2 _) (h2 _), fun D hD' P hP e full => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h3 e D ((hD e).trans hD') P hP full
  have hle : ∀ r : ℕ, C e * Real.exp (-c e * r) ≤ max (C .bottom) (C .top) * Real.exp (-min (c .bottom) (c .top) * r) := fun r => by
    refine mul_le_mul (hC e) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((h1 e).le.trans (hC e))
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [hc e]
  exact ⟨a1, a2, fun j r => ⟨(a3 j r).1.trans (hle r), (a3 j r).2.trans (hle r)⟩⟩

section Meas

variable {S : Sys k p} {D : ℝ} {P : Measure Chain}

theorem lev_aem (h : ∀ e, AEMeasurable ((S.T e).mask p k e S.L D true) P) (j : ℤ) : AEMeasurable (fun X => S.lev k p D true X j) P :=
  have := finite_end
  AEMeasurable.of_eval fun e => ((measurable_pi_apply j).comp measurable_cut).comp_aemeasurable (h e)

theorem meas_fits {A : ArcLabel} {e : End} {L : ℝ} {b : Bool} (h : A.localTest e L b) (d : ℝ) : MeasurableSet {c | A.fits e d b c} := by
  have h3 : Measurable fun c : Curve => c.map (dilation (Real.exp (-(e.sign * d)))) :=
    N8_1Fin.measurable_dil (Real.exp_pos _).ne'
  exact h3 h.1

theorem mid_meas (S : Sys k p) (e : End) (i : Fin (S.A e).m) (d : ℝ) : MeasurableSet {c | ((S.A e).mid i).fits e d true c} :=
  meas_fits (((S.av e).1 i).2.2.2.2.2.2 rfl).2.1 d

theorem first_meas {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {R : Fin n → Ω → Prop} (h : ∀ i, MeasurableSet {ω | R i ω}) (i : Fin n) :
    MeasurableSet {ω | IsFirst (fun i => R i ω) i} := by
  have e : {ω | IsFirst (fun i => R i ω) i} = {ω | R i ω} ∩ ⋂ j, ⋂ _ : j < i, {ω | R j ω}ᶜ := by
    ext ω; simp [IsFirst]
  rw [e]
  exact (h i).inter (.iInter fun j => .iInter fun _ => (h j).compl)

/-- The updates read as `C` at two levels. -/
theorem sel_meas (S : Sys k p) (D : ℝ) (a b : End → ℕ) (C : Copy S.A) : MeasurableSet {u | S.Sel D a b u C} := by
  have := finite_end
  have m0 : Measurable (Update.old) := measurable_fst
  have m1 : Measurable (Update.draws) := measurable_fst.comp measurable_snd
  have m2 : Measurable (Update.new) := measurable_snd.comp measurable_snd
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  refine MeasurableSet.congr (s := ⋂ e, {u | IsFirst (fun i => ((S.A e).mid i).fits e (D + a e * S.L) true u.old) (C.i e) ∧
    IsFirst (fun j => ((S.A e).mid j).fits e (D + b e * S.L) true u.new) (C.j e) ∧
    IsFirst (fun h => (S.A e).fits (C.i e) h (C.j e) (a e - min (a e) (b e)) (b e - min (a e) (b e)) ∧
      ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false)) (C.h e)})
    (.iInter fun e => ?_) (by ext u; exact mem_iInter)
  refine (first_meas (fun i => m0 (mid_meas S e i _)) _).inter ((first_meas (fun i => m2 (mid_meas S e i _)) _).inter
    (first_meas (R := fun h (u : Update) => (S.A e).fits (C.i e) h (C.j e) (a e - min (a e) (b e)) (b e - min (a e) (b e)) ∧
      ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false))
      (fun h => (MeasurableSet.const _).inter ?_) _))
  refine MeasurableSet.congr (s := ⋂ s, ⋂ _ : e.wallValue (p.wall s) ≠ 0, {u | ((S.A e).edge h s).fits e
    (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false)}) ?_ (by ext u; exact mem_iInter₂)
  exact .iInter fun s => .iInter fun hs => ((meas_walkArc s false).comp m1) (meas_fits ((S.av e).2.1 h s hs).2.2.2.2.1 _)

variable [Nonempty (Copy S.A)]

variable (S D) in
theorem meas_pickAt : Measurable fun q : ((End → ℕ) × (End → ℕ)) × Update => S.pickAt D q.1.1 q.1.2 q.2 := by
  have := finite_end
  refine measurable_from_prod_countable_right fun ab => ?_
  refine measurable_to_countable' fun C => ?_
  by_cases hC : C = Classical.epsilon fun _ : Copy S.A => False
  · have e : (fun u => S.pickAt D ab.1 ab.2 u) ⁻¹' {C} = {u | S.Sel D ab.1 ab.2 u C} ∪ (⋃ C', {u | S.Sel D ab.1 ab.2 u C'})ᶜ := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      constructor
      · intro h2
        by_cases h3 : ∃ C', S.Sel D ab.1 ab.2 u C'
        · exact Or.inl (h2 ▸ Classical.epsilon_spec h3)
        · exact Or.inr h3
      · rintro (h2 | h2)
        · exact sel_unique (Classical.epsilon_spec (p := S.Sel D ab.1 ab.2 u) ⟨C, h2⟩) h2
        · rw [hC]
          unfold Sys.pickAt
          congr 1
          exact funext fun C' => eq_false fun h3 => h2 ⟨C', h3⟩
    show MeasurableSet ((fun u => S.pickAt D ab.1 ab.2 u) ⁻¹' {C})
    rw [e]
    exact (sel_meas S D _ _ C).union (MeasurableSet.iUnion fun C' => sel_meas S D _ _ C').compl
  · have e : (fun u => S.pickAt D ab.1 ab.2 u) ⁻¹' {C} = {u | S.Sel D ab.1 ab.2 u C} := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · intro h2
        by_cases h3 : ∃ C', S.Sel D ab.1 ab.2 u C'
        · exact h2 ▸ Classical.epsilon_spec h3
        · refine absurd (h2.symm.trans ?_) hC
          unfold Sys.pickAt
          congr 1
          exact funext fun C' => eq_false fun h4 => h3 ⟨C', h4⟩
      · intro h2
        exact sel_unique (Classical.epsilon_spec (p := S.Sel D ab.1 ab.2 u) ⟨C, h2⟩) h2
    show MeasurableSet ((fun u => S.pickAt D ab.1 ab.2 u) ⁻¹' {C})
    rw [e]
    exact sel_meas S D _ _ C

theorem pick_aem (h : ∀ e, AEMeasurable ((S.T e).mask p k e S.L D true) P) (hu : AEMeasurable (Sys.upd k p) P) :
    AEMeasurable (S.pick D) P :=
  (meas_pickAt S D).comp_aemeasurable (((lev_aem h 0).prodMk (lev_aem h 1)).prodMk hu)

omit [Nonempty (Copy S.A)] in
theorem obs_meas (S : Sys k p) (D : ℝ) : Measurable fun q : Copy S.A × Update => (q.1, S.obs D q.1 q.2) :=
  measurable_fst.prodMk (measurable_from_prod_countable_right fun C => meas_obs S C D)

theorem data_aem (h : ∀ e, AEMeasurable ((S.T e).mask p k e S.L D true) P) (hu : AEMeasurable (Sys.upd k p) P) :
    AEMeasurable (fun X => (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))) P :=
  (obs_meas S D).comp_aemeasurable ((pick_aem h hu).prodMk hu)

/-! ### The tail -/

/-- **The tail of the index.** -/
theorem tail_of {A : Measure Update} (hP : ChainOf k p A P) {C c : ℝ} (hC : 0 < C)
    (h : ∀ e, BadMask.reliable P ((S.T e).mask p k e S.L D true) C c)
    (hs : ∀ᵐ X ∂P, S.Sel D (S.lev k p D true X 0) (S.lev k p D true X 1) (Sys.upd k p X) (S.pick D X)) (n : ℕ) :
    S.aLaw P D {z | n ≤ idx z.1} ≤ ENNReal.ofReal ((2 * C) * Real.exp (-(c / 2) * n)) := by
  have := hP.1.1
  have ha := data_aem (S := S) (D := D) (fun e => (h e).1) hP.2.1
  have hm : MeasurableSet {z : Copy S.A × Update | n ≤ idx z.1} := measurable_fst (MeasurableSpace.measurableSet_top (s := {C | n ≤ idx C}))
  rw [Sys.aLaw, Measure.map_apply_of_aemeasurable ha hm]
  by_cases hc : 0 ≤ c
  · set r : ℕ := (n + 1) / 2 with hr
    have hr1 : (n : ℝ) / 2 ≤ r := by
      have : n ≤ 2 * r := by omega
      have : (n : ℝ) ≤ 2 * r := by exact_mod_cast this
      linarith
    have one : ∀ e, P {X | r ≤ ((S.T e).mask p k e S.L D true X).cut 0} ≤ ENNReal.ofReal (C * Real.exp (-(c / 2) * n)) := fun e => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      refine ENNReal.ofReal_le_ofReal ((((h e).2.2 0 r).1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le))
      nlinarith
    calc _ ≤ P ({X | r ≤ ((S.T .bottom).mask p k .bottom S.L D true X).cut 0} ∪ {X | r ≤ ((S.T .top).mask p k .top S.L D true X).cut 0}) := by
          refine measure_mono_ae ?_
          filter_upwards [hs] with X hX (h1 : n ≤ (S.pick D X).x .bottom + (S.pick D X).x .top)
          rw [hX.1] at h1
          have h2 : n ≤ ((S.T .bottom).mask p k .bottom S.L D true X).cut 0 + ((S.T .top).mask p k .top S.L D true X).cut 0 := h1
          by_cases h3 : r ≤ ((S.T .bottom).mask p k .bottom S.L D true X).cut 0
          · exact Or.inl h3
          · exact Or.inr (show r ≤ _ by omega)
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add (one _) (one _)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · push Not at hc
    have h1 := ((h .bottom).2.2 0 0).1
    simp only [Nat.zero_le, ofPred_true, probReal_univ, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 1 ≤ Real.exp (-(c / 2) * n) := Real.one_le_exp (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
    nlinarith

/-! ### The two vertices -/

theorem mask_shift (T : BandTests) (e : End) (L D : ℝ) (X : Chain) (j : ℤ) :
    T.mask p k e L D true (X.shift j) = (T.mask p k e L D true X).shift j := by
  have h1 : ∀ i, (X.shift j).visible p k i = X.visible p k (i + j) := fun i => by
    show ((X.old (i + j), shields ((X (i + j)).walks p k), X.old (i + 1 + j)) : Visible) = _
    rw [add_right_comm]; rfl
  have h2 : ∀ i e d, (X.shift j).hidden p k i e d ↔ X.hidden p k (i + j) e d := fun i e d => Iff.rfl
  funext z
  unfold BandTests.mask BandTests.visibleMask BadMask.shift BandTests.missing
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, h1, h2, sub_add_eq_add_sub]

/-- The vertex `0` with its record, read from the path there. -/
def vert (S : Sys k p) [Nonempty (Copy S.A)] (D : ℝ) (X : Chain) : (((e : End) → Fin (S.A e).m) × (End → ℕ)) × Curve :=
  have : ∀ e, Nonempty (Fin (S.A e).m) := fun e => ⟨(Classical.arbitrary (Copy S.A)).i e⟩
  let i : (e : End) → Fin (S.A e).m := fun e => Classical.epsilon (IsFirst fun i =>
    ((S.A e).mid i).fits e (D + S.lev k p D true X 0 e * S.L) true (X.old 0))
  ((i, S.lev k p D true X 0), (X.old 0).betweenCuts fun e => ((S.A e).mid (i e)).gate e (D + S.lev k p D true X 0 e * S.L))

/-- **The two vertices of the row have the same law.** -/
theorem law_of {A : Measure Update} (hP : ChainOf k p A P) (h : ∀ e, AEMeasurable ((S.T e).mask p k e S.L D true) P)
    (hs : ∀ᵐ X ∂P, S.Sel D (S.lev k p D true X 0) (S.lev k p D true X 1) (Sys.upd k p X) (S.pick D X)) :
    (S.aLaw P D).map S.vtx = (S.aLaw P D).map (S.vtx ∘ S.flip) := by
  have ha := data_aem (S := S) (D := D) h hP.2.1
  have mf : Measurable S.flip := ((measurable_of_countable turn).comp measurable_fst).prodMk (measurable_swapU.comp measurable_snd)
  have mv : Measurable S.vtx := ((measurable_of_countable fun C : Copy S.A => (C.i, C.x)).comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)
  have ms : Measurable fun X : Chain => X.shift 1 := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hne : ∀ e, Nonempty (Fin (S.A e).m) := fun e => ⟨(Classical.arbitrary (Copy S.A)).i e⟩
  have e1 : ∀ᵐ X ∂P, S.vtx (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X)) = vert S D X := by
    filter_upwards [hs] with X hX
    obtain ⟨h1, -, h3⟩ := hX
    have h4 : (S.pick D X).i = fun e => Classical.epsilon (IsFirst fun i =>
        ((S.A e).mid i).fits e (D + S.lev k p D true X 0 e * S.L) true (X.old 0)) :=
      funext fun e => fst_unique (h3 e).1 (Classical.epsilon_spec (p := IsFirst _) ⟨_, (h3 e).1⟩)
    show (((S.pick D X).i, (S.pick D X).x), (X.old 0).betweenCuts fun e => ((S.A e).mid ((S.pick D X).i e)).gate e
      (D + (S.pick D X).x e * S.L)) = _
    rw [h1, h4]; rfl
  have e2 : ∀ᵐ X ∂P, S.vtx (S.flip (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))) = vert S D (X.shift 1) := by
    filter_upwards [hs] with X hX
    obtain ⟨-, h1, h3⟩ := hX
    have h0 : S.lev k p D true (X.shift 1) 0 = S.lev k p D true X 1 := funext fun e => by
      show ((S.T e).mask p k e S.L D true (X.shift 1)).cut 0 = _
      rw [mask_shift, N10_10Fin.cut_shift]; rfl
    have h4 : (S.pick D X).j = fun e => Classical.epsilon (IsFirst fun i =>
        ((S.A e).mid i).fits e (D + S.lev k p D true X 1 e * S.L) true (X.old 1)) :=
      funext fun e => fst_unique (h3 e).2.1 (Classical.epsilon_spec (p := IsFirst _) ⟨_, (h3 e).2.1⟩)
    show (((S.pick D X).j, (S.pick D X).y), (X.old 1).betweenCuts fun e => ((S.A e).mid ((S.pick D X).j e)).gate e
      (D + (S.pick D X).y e * S.L)) = _
    unfold vert
    rw [h1, h4, h0]; rfl
  have m1 : AEMeasurable (vert S D) P := (mv.comp_aemeasurable ha).congr e1
  have hsh := (hP.1.2 1).1
  rw [Sys.aLaw, AEMeasurable.map_map_of_aemeasurable mv.aemeasurable ha, AEMeasurable.map_map_of_aemeasurable (mv.comp mf).aemeasurable ha]
  calc _ = P.map (vert S D) := Measure.map_congr e1
    _ = (P.map fun X => X.shift 1).map (vert S D) := by rw [hsh]
    _ = P.map fun X => vert S D (X.shift 1) := AEMeasurable.map_map_of_aemeasurable (by rwa [hsh]) ms.aemeasurable
    _ = _ := (Measure.map_congr e2).symm

end Meas

end IGBlueprint.Lib.N12_2Fin
