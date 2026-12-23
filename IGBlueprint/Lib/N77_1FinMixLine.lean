import IGBlueprint.Lib.N77_1FinMixAna
import IGBlueprint.Lib.N77_1FinLinMap

/-!
# Node 77.1, mixtures: the order of two lines is analytic

The order `Core f g` of two continuous lines is a projection of a Borel relation: a point is above a line if a path joins it to a high
point of the imaginary axis (`far_iff`), and the order of two lines is read at the rational times (`below_iff`, `arc_iff`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N77_2Fin (Core proper_deck)

/-- Continuous lines in the plane. -/
abbrev Ln := C(ℝ,ℂ)

instance : PolishSpace C(unitInterval,ℂ) := LQGMetric.polishSpace_continuousMap _ _

variable {f g : ℝ → ℂ} {z : ℂ}

/-! ### Proper lines -/

abbrev Rd := {q : ℝ × ℝ // q.1 ≠ q.2}

instance : LocallyCompactSpace Rd :=
  (isOpen_ne_fun continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace

theorem lo_iff : Tendsto (Complex.re ∘ f) atBot atBot ↔ ∀ R : ℕ, ∃ N : ℕ, ∀ t : ℝ, t ≤ -(N:ℝ) → (f t).re < -(R:ℝ) := by
  rw [tendsto_atBot]
  constructor
  · intro h R
    obtain ⟨a,ha⟩ := eventually_atBot.1 (h (-(R:ℝ)-1))
    obtain ⟨N,hN⟩ := exists_nat_ge (-a)
    exact ⟨N,fun t ht => (ha t (by linarith)).trans_lt (by linarith)⟩
  · intro h b
    obtain ⟨R,hR⟩ := exists_nat_ge (-b)
    obtain ⟨N,hN⟩ := h R
    exact eventually_atBot.2 ⟨-(N:ℝ),fun t ht => (hN t ht).le.trans (by linarith)⟩

theorem hi_iff : Tendsto (Complex.re ∘ f) atTop atTop ↔ ∀ R : ℕ, ∃ N : ℕ, ∀ t : ℝ, (N:ℝ) ≤ t → (R:ℝ) < (f t).re := by
  rw [tendsto_atTop]
  constructor
  · intro h R
    obtain ⟨a,ha⟩ := eventually_atTop.1 (h ((R:ℝ)+1))
    obtain ⟨N,hN⟩ := exists_nat_ge a
    exact ⟨N,fun t ht => lt_of_lt_of_le (by linarith) (ha t (hN.trans ht))⟩
  · intro h b
    obtain ⟨R,hR⟩ := exists_nat_ge b
    obtain ⟨N,hN⟩ := h R
    exact eventually_atTop.2 ⟨N,fun t ht => hR.trans (hN t ht).le⟩

theorem meas_proper : Measurable fun f : Ln => ProperLine f := by
  have h1 : Measurable fun f : Ln => ∀ s t : ℝ, s ≠ t → f s ≠ f t := by
    convert (meas_ex (S := {q : Ln × Rd | q.1 q.2.1.1 = q.1 q.2.1.2}) (isClosed_eq (by fun_prop) (by fun_prop))).not using 2 with f
    exact ⟨fun h ⟨q,hq⟩ => h _ _ q.2 hq,fun h s t hst he => h ⟨⟨(s,t),hst⟩,he⟩⟩
  have h2 : Measurable fun f : Ln => ∀ R : ℕ, ∃ N : ℕ, ∀ t : ℝ, t ≤ -(N:ℝ) → (f t).re < -(R:ℝ) := by
    refine .forall fun R => .exists fun N => ?_
    convert (meas_ex (S := {q : Ln × ℝ | q.2 ≤ -(N:ℝ)} ∩ {q | -(R:ℝ) ≤ (q.1 q.2).re})
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))).not using 2 with f
    exact ⟨fun h ⟨t,h1,h2⟩ => absurd (h t h1) (not_lt.2 h2),fun h t ht => not_le.1 fun h2 => h ⟨t,ht,h2⟩⟩
  have h3 : Measurable fun f : Ln => ∀ R : ℕ, ∃ N : ℕ, ∀ t : ℝ, (N:ℝ) ≤ t → (R:ℝ) < (f t).re := by
    refine .forall fun R => .exists fun N => ?_
    convert (meas_ex (S := {q : Ln × ℝ | (N:ℝ) ≤ q.2} ∩ {q | (q.1 q.2).re ≤ R})
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))).not using 2 with f
    exact ⟨fun h ⟨t,h1,h2⟩ => absurd (h t h1) (not_lt.2 h2),fun h t ht => not_le.1 fun h2 => h ⟨t,ht,h2⟩⟩
  convert h1.and (h2.and h3) using 2 with f
  exact ⟨fun h => ⟨fun s t hst he => hst (h.inj he),lo_iff.1 h.lo,hi_iff.1 h.hi⟩,fun h =>
    ⟨f.continuous,fun s t he => by_contra fun hst => h.1 s t hst he,lo_iff.2 h.2.1,hi_iff.2 h.2.2⟩⟩

/-! ### The sides -/

/-- The side of the far points of the half axis with the sign `σ`. -/
def far (σ : ℝ) (f : ℝ → ℂ) : Set ℂ := {z | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range f)ᶜ (((σ*y : ℝ) : ℂ)*Complex.I)}

theorem far_up : far 1 f = upSet f := by simp [far,upSet]

theorem far_down : far (-1) f = downSet f := by
  ext z
  show (∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range f)ᶜ (((-1*y : ℝ) : ℂ)*Complex.I)) ↔
    ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range f)ᶜ (y*Complex.I)
  rw [←map_neg_atTop,eventually_map]
  simp only [neg_mul,one_mul]

/-- `w.2` joins `z` to the point `w.1` of the half axis, which is free from there on. -/
def Side (σ : ℝ) (f : ℝ → ℂ) (z : ℂ) (w : ℕ × C(unitInterval,ℂ)) : Prop :=
  w.2 0 = z ∧ w.2 1 = ((σ*w.1 : ℝ) : ℂ)*Complex.I ∧ (∀ (s : unitInterval) (t : ℝ), w.2 s ≠ f t) ∧
    ∀ y : ℝ, w.1 ≤ y → ∀ t : ℝ, ((σ*y : ℝ) : ℂ)*Complex.I ≠ f t

theorem far_iff (hf : IsClosed (range f)) (σ : ℝ) : z ∈ far σ f ↔ ∃ w, Side σ f z w := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := eventually_atTop.1 (show ∀ᶠ y : ℝ in atTop, _ from h)
    obtain ⟨N,hN⟩ := exists_nat_ge a
    have hz := ha N hN
    have hm : ((σ*N : ℝ) : ℂ)*Complex.I ∈ (range f)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨z,hz⟩
    have hp : IsPathConnected (connectedComponentIn (range f)ᶜ (((σ*N : ℝ) : ℂ)*Complex.I)) :=
      (hf.isOpen_compl.connectedComponentIn).isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hm)
    obtain ⟨γ,hγ⟩ := hp.joinedIn _ hz _ (mem_connectedComponentIn hm)
    refine ⟨(N,γ.toContinuousMap),γ.source,γ.target,fun s t he => connectedComponentIn_subset _ _ (hγ s) ⟨t,he.symm⟩,fun y hy t he => ?_⟩
    exact connectedComponentIn_nonempty_iff.1 ⟨z,ha y (hN.trans hy)⟩ ⟨t,he.symm⟩
  · rintro ⟨⟨N,γ⟩,h0,h1,h2,h3⟩
    refine eventually_atTop.2 ⟨N,fun y hy => ?_⟩
    let V : Set ℂ := (fun y : ℝ => ((σ*y : ℝ) : ℂ)*Complex.I) '' Ici (N:ℝ)
    have hV : IsPreconnected V := isPreconnected_Ici.image _ (by fun_prop : Continuous fun y : ℝ => ((σ*y : ℝ) : ℂ)*Complex.I).continuousOn
    have hG : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have hU : IsPreconnected (V ∪ range γ) := hV.union (((σ*N : ℝ) : ℂ)*Complex.I) ⟨(N:ℝ),self_mem_Ici,rfl⟩ ⟨1,h1⟩ hG
    refine hU.subset_connectedComponentIn (Or.inl ⟨y,hy,rfl⟩) ?_ (Or.inr ⟨0,h0⟩)
    rintro _ (⟨y,hy,rfl⟩ | ⟨s,rfl⟩) ⟨t,ht⟩
    · exact h3 y hy t ht.symm
    · exact h2 s t ht.symm

theorem meas_side (σ : ℝ) : Measurable fun q : (Ln × ℂ) × (ℕ × C(unitInterval,ℂ)) => Side σ q.1.1 q.1.2 q.2 := by
  have cN : Continuous fun q : (Ln × ℂ) × (ℕ × C(unitInterval,ℂ)) => (q.2.1 : ℝ) := continuous_of_discreteTopology.comp (by fun_prop)
  have h1 : Measurable fun q : (Ln × ℂ) × (ℕ × C(unitInterval,ℂ)) => q.2.2 0 = q.1.2 :=
    measurableSet_setOfPred.1 (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have h2 : Measurable fun q : (Ln × ℂ) × (ℕ × C(unitInterval,ℂ)) => q.2.2 1 = ((σ*q.2.1 : ℝ) : ℂ)*Complex.I :=
    measurableSet_setOfPred.1 (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have h3 : Measurable fun q : (Ln × ℂ) × (ℕ × C(unitInterval,ℂ)) => ∀ (s : unitInterval) (t : ℝ), q.2.2 s ≠ q.1.1 t := by
    convert (meas_ex (S := {w : ((Ln × ℂ) × (ℕ × C(unitInterval,ℂ))) × (unitInterval × ℝ) | w.1.2.2 w.2.1 = w.1.1.1 w.2.2})
      (isClosed_eq (by fun_prop) (by fun_prop))).not using 2 with q
    exact ⟨fun h ⟨⟨s,t⟩,he⟩ => h s t he,fun h s t he => h ⟨(s,t),he⟩⟩
  have h4 : Measurable fun q : (Ln × ℂ) × (ℕ × C(unitInterval,ℂ)) => ∀ y : ℝ, q.2.1 ≤ y → ∀ t : ℝ, ((σ*y : ℝ) : ℂ)*Complex.I ≠ q.1.1 t := by
    convert (meas_ex (S := {w : ((Ln × ℂ) × (ℕ × C(unitInterval,ℂ))) × (ℝ × ℝ) | (w.1.2.1 : ℝ) ≤ w.2.1 ∧
      ((σ*w.2.1 : ℝ) : ℂ)*Complex.I = w.1.1.1 w.2.2})
      ((isClosed_le (cN.comp continuous_fst) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))).not using 2 with q
    exact ⟨fun h ⟨⟨y,t⟩,h1,h2⟩ => h y h1 t h2,fun h y hy t he => h ⟨(y,t),hy,he⟩⟩
  exact h1.and (h2.and (h3.and h4))

theorem range_closed (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨a1,a2,-,a4,-⟩ := hf.sides
  rw [←isOpen_compl_iff,←a4]
  exact a1.union a2

theorem ana_far (σ : ℝ) : Ana fun q : Ln × ℂ => ProperLine q.1 ∧ q.2 ∈ far σ q.1 := by
  have h := (Ana.of_meas (meas_proper.comp measurable_fst)).and (Ana.ex (.of_meas (meas_side σ)))
  exact h.congr fun q => and_congr_right fun hq => (far_iff (z := q.2) (range_closed hq) σ).symm

/-! ### The order -/

theorem below_iff (hf : ProperLine f) (hg : ProperLine g) : Below f g ↔ ∀ t : ℚ, g t ∈ far 1 f ∨ ∃ s, f s = g t := by
  have key (z : ℂ) : z ∈ closure (upSet f) ↔ z ∈ far 1 f ∨ ∃ s, f s = z := by
    rw [far_up,mem_closure_upSet hf]
    constructor
    · intro h
      by_cases h1 : z ∈ upSet f
      · exact Or.inl h1
      · exact Or.inr (mem_range_of_notMem hf h1 h)
    · rintro (h | ⟨s,rfl⟩)
      · exact Set.disjoint_left.1 hf.sides.2.2.1 h
      · exact (mem_closure_upSet hf).1 (hf.sides'.2.2.2.2.2.2.2.2 ⟨s,rfl⟩).1
  simp only [←key]
  constructor
  · exact fun h t => closure_mono h.2 (hg.sides'.2.2.2.2.2.2.2.2 ⟨_,rfl⟩).1
  · refine fun h => below_of_up hf hg ?_
    rintro _ ⟨t,rfl⟩
    exact Rat.denseRange_cast.induction_on (p := fun t : ℝ => g t ∈ closure (upSet f)) t (isClosed_closure.preimage hg.cont) h

theorem arc_iff (hf : Continuous f) (hg : IsClosed (range g)) : (∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g) ↔
    ∀ s t : ℚ, s < t → ∃ u : ℚ, s ≤ u ∧ u ≤ t ∧ ¬ ∃ x, g x = f u := by
  constructor
  · intro h s t hst
    by_contra hn
    push Not at hn
    refine h s t (Rat.cast_lt.2 hst) ?_
    rintro _ ⟨u,hu,rfl⟩
    have h1 : u ∈ closure (Ioo (s:ℝ) t) := by rwa [closure_Ioo (Rat.cast_lt.2 hst).ne]
    have h2 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := (s:ℝ)) (b := t))
    refine closure_minimal ?_ (hg.preimage hf) (closure_minimal h2 isClosed_closure h1)
    rintro _ ⟨hv,v,rfl⟩
    exact hn v (Rat.cast_le.1 hv.1.le) (Rat.cast_le.1 hv.2.le)
  · intro h s t hst hs
    obtain ⟨s',h1,h2⟩ := exists_rat_btwn hst
    obtain ⟨t',h3,h4⟩ := exists_rat_btwn h2
    obtain ⟨u,h5,h6,h7⟩ := h s' t' (Rat.cast_lt.1 h3)
    exact h7 (hs ⟨u,⟨h1.le.trans (Rat.cast_le.2 h5),(Rat.cast_le.2 h6).trans h4.le⟩,rfl⟩)

theorem ana_below : Ana fun q : Ln × Ln => (ProperLine q.1 ∧ ProperLine q.2) ∧ Below q.1 q.2 := by
  have h1 : Ana fun q : Ln × Ln => ProperLine q.1 ∧ ProperLine q.2 :=
    .of_meas ((meas_proper.comp measurable_fst).and (meas_proper.comp measurable_snd))
  have h2 (t : ℚ) : Ana fun q : Ln × Ln => ∃ w : (ℕ × C(unitInterval,ℂ)) × ℝ, Side 1 q.1 (q.2 t) w.1 ∨ q.1 w.2 = q.2 t := by
    refine Ana.ex (P := fun z : (Ln × Ln) × ((ℕ × C(unitInterval,ℂ)) × ℝ) => Side 1 z.1.1 (z.1.2 t) z.2.1 ∨ z.1.1 z.2.2 = z.1.2 t) (.of_meas (.or ?_ ?_))
    · exact (meas_side 1).comp (f := fun z : (Ln × Ln) × ((ℕ × C(unitInterval,ℂ)) × ℝ) => ((z.1.1,z.1.2 (t:ℝ)),z.2.1))
        (((by fun_prop : Measurable fun z : (Ln × Ln) × ((ℕ × C(unitInterval,ℂ)) × ℝ) => z.1.1).prodMk
          (by fun_prop : Continuous fun z : (Ln × Ln) × ((ℕ × C(unitInterval,ℂ)) × ℝ) => z.1.2 (t:ℝ)).measurable).prodMk (by fun_prop))
    · exact measurableSet_setOfPred.1 (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  refine (h1.and (.forall h2)).congr fun q => and_congr_right fun hq => ?_
  rw [below_iff hq.1 hq.2]
  refine forall_congr' fun t => ?_
  rw [far_iff (range_closed hq.1)]
  exact ⟨fun ⟨w,h⟩ => h.imp (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩,fun h => h.elim (fun ⟨w,h⟩ => ⟨(w,0),Or.inl h⟩) fun ⟨s,h⟩ => ⟨((0,0),s),Or.inr h⟩⟩

theorem meas_arcs : Measurable fun q : Ln × Ln => ∀ s t : ℚ, s < t → ∃ u : ℚ, s ≤ u ∧ u ≤ t ∧ ¬ ∃ x, q.2 x = q.1 u := by
  refine .forall fun s => .forall fun t => measurable_const.imp (.exists fun u => measurable_const.and (measurable_const.and ?_))
  exact (meas_ex (S := {w : (Ln × Ln) × ℝ | w.1.2 w.2 = w.1.1 u}) (isClosed_eq (by fun_prop) (by fun_prop))).not

/-- The next sheet. -/
def up1 (f : Ln) : Ln := (⟨deck 1,continuous_deck 1⟩ : C(ℂ,ℂ)).comp f

theorem cont_up1 : Continuous up1 := ContinuousMap.continuous_postcomp _

/-- **The order of two lines is analytic.** -/
theorem ana_core : Ana fun q : Ln × Ln => Core q.1 q.2 := by
  have cu := cont_up1.measurable
  have h1 := ana_below
  have h2 := ana_below.comp (f := fun q : Ln × Ln => (q.2,up1 q.1)) (measurable_snd.prodMk (cu.comp measurable_fst))
  have h3 := Ana.of_meas meas_arcs
  have h4 := Ana.of_meas (meas_arcs.comp (f := fun q : Ln × Ln => (q.2,up1 q.1)) (measurable_snd.prodMk (cu.comp measurable_fst)))
  refine (h1.and (h2.and (h3.and h4))).congr fun q => ⟨fun ⟨⟨⟨a,b⟩,c⟩,⟨⟨_,b'⟩,c'⟩,d,d'⟩ => ⟨a,b,c,c',?_,?_⟩,fun h => ?_⟩
  · exact (arc_iff a.cont (range_closed b)).2 d
  · exact (arc_iff b.cont (range_closed b')).2 d'
  · have b' : ProperLine (up1 q.1) := proper_deck h.lf 1
    exact ⟨⟨⟨h.lf,h.lg⟩,h.lo⟩,⟨⟨h.lg,b'⟩,h.hi⟩,(arc_iff h.lf.cont (range_closed h.lg)).1 h.n1,(arc_iff h.lg.cont (range_closed b')).1 h.n2⟩

/-- **A point in the gap of a line and its next sheet**, as an analytic condition. -/
theorem ana_gap (z : ℂ) : Ana fun f : Ln => ProperLine f ∧ z ∈ Gap f (deck 1 ∘ f) := by
  have h1 := (ana_far 1).comp (f := fun f : Ln => (f,z)) (measurable_id.prodMk measurable_const)
  have h2 := (ana_far (-1)).comp (f := fun f : Ln => (up1 f,z)) (cont_up1.measurable.prodMk measurable_const)
  refine (h1.and h2).congr fun f => ?_
  show (ProperLine f ∧ z ∈ far 1 f) ∧ (ProperLine (deck 1 ∘ f) ∧ z ∈ far (-1) (deck 1 ∘ f)) ↔ _
  rw [far_up,far_down]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,proper_deck h.1 1,h.2.2⟩⟩

end IGBlueprint.Lib.N77_1Fin
