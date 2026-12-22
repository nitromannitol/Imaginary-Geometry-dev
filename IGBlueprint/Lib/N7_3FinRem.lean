import IGBlueprint.Lib.N7_3FinInd
import IGBlueprint.Lib.N8_1FinWall
import IGBlueprint.Lib.N7_3FinArc

/-!
# Node 7.3: the remaining wall is a measurable function of the data and the retained chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local instance : CompactSpace N3_2.BankDomain :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

instance instBankMapSB : StandardBorelSpace BankMap := inferInstance

/-- The closed ray with the point at infinity is closed. -/
theorem isClosed_rayC (s : Side) :
    IsClosed {x : Sph | x = pole ∨ ∃ y : ℝ, 0 ≤ s.sign * y ∧ x = realPt y} := by
  refine (OnePoint.isClosed_iff_of_mem (Or.inl rfl)).2 ?_
  have e : ((↑) : ℂ → Sph) ⁻¹' {x : Sph | x = pole ∨ ∃ y : ℝ, 0 ≤ s.sign * y ∧ x = realPt y} =
      {z : ℂ | z.im = 0 ∧ 0 ≤ s.sign * z.re} := by
    ext z
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty z)
      · have hz : z = (y : ℂ) := OnePoint.coe_injective h
        rw [hz]
        exact ⟨Complex.ofReal_im y, hy⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨z.re, h2, congrArg pt (Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1))⟩
  rw [e]
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))

/-- The chart sends a rational neighbourhood of `y` into the ray. -/
def nearQ (s : Side) (f : SphereMap) (y : ℝ) : Prop :=
  ∃ p q : ℚ, (p : ℝ) < y ∧ y < q ∧ ∀ a : ℚ, p < a → a < q → f (realPt a) ∈ s.physicalRay

theorem near_iff {s : Side} {f : SphereMap} (hc : ContinuousOn f (closure half))
    (hi : InjOn f (closure half)) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, near s f y ↔ nearQ s f y := by
  have hf : Continuous fun y : ℝ => f (realPt y) :=
    hc.comp_continuous N4_5ZE.continuous_realPt fun y => realPt_mem y
  have hfi : ∀ x y : ℝ, f (realPt x) = f (realPt y) → x = y := fun x y e =>
    realPt_inj (hi (realPt_mem x) (realPt_mem y) e)
  have hfin : ∀ q : Sph, {y : ℝ | f (realPt y) = q}.Finite := fun q =>
    Set.Subsingleton.finite fun x hx y hy => hfi x y (hx.trans hy.symm)
  refine ⟨{y | f (realPt y) = pole} ∪ {y | f (realPt y) = pt 0}, (hfin _).union (hfin _),
    fun y hy => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨a, b, ⟨h1, h2⟩, h3⟩ := (mem_nhds_iff_exists_Ioo_subset.1 (show {z | _} ∈ 𝓝 y from h))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
    refine ⟨p, q, hp2, hq1, fun c hc1 hc2 => h3 ⟨?_, ?_⟩⟩
    · exact hp1.trans (by exact_mod_cast hc1)
    · exact lt_trans (by exact_mod_cast hc2) hq2
  · rintro ⟨p, q, h1, h2, h3⟩
    have hcl : IsClosed {z : ℝ | f (realPt z) = pole ∨ ∃ y : ℝ, 0 ≤ s.sign * y ∧ f (realPt z) = realPt y} :=
      (isClosed_rayC s).preimage hf
    have h4 : ∀ z ∈ Ioo (p : ℝ) q, f (realPt z) = pole ∨ ∃ y : ℝ, 0 ≤ s.sign * y ∧ f (realPt z) = realPt y := by
      intro z hz
      by_contra hm
      have h5 : ∀ᶠ w in 𝓝 z, w ∈ Ioo (p : ℝ) q ∧ ¬ (f (realPt w) = pole ∨ ∃ y : ℝ, 0 ≤ s.sign * y ∧
          f (realPt w) = realPt y) :=
        Filter.Eventually.and (Ioo_mem_nhds hz.1 hz.2) (hcl.isOpen_compl.mem_nhds hm)
      obtain ⟨a, ha⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open isOpen_interior
        ⟨z, mem_interior_iff_mem_nhds.2 h5⟩
      have ha' := interior_subset ha
      obtain ⟨w, hw, e⟩ := h3 a (by exact_mod_cast ha'.1.1) (by exact_mod_cast ha'.1.2)
      exact ha'.2 (Or.inr ⟨w, le_of_lt hw, e.symm⟩)
    have h6 : ∀ᶠ z in 𝓝 y, z ∉ {y | f (realPt y) = pole} ∪ {y | f (realPt y) = pt 0} :=
      ((hfin _).union (hfin _)).isClosed.isOpen_compl.mem_nhds hy
    filter_upwards [h6, Ioo_mem_nhds h1 h2] with z hz hz'
    rcases h4 z hz' with h7 | ⟨w, hw, h7⟩
    · exact absurd (Or.inl h7) hz
    · refine ⟨w, lt_of_le_of_ne hw fun e => hz (Or.inr ?_), h7.symm⟩
      have hw0 : w = 0 := (mul_eq_zero.1 e.symm).resolve_left (sign_ne s)
      show f (realPt z) = pt 0
      rw [h7, hw0, realPt_zero]

/-- The wall seen in the chart, with the measurable condition. -/
def seenQ (s : Side) (q : (Wall × BankMap) × ℝ) : ℝ :=
  if nearQ s (fillChart q.1.2) q.2 then q.1.1.val |(value (fillChart q.1.2 (realPt q.2))).re| else 0

theorem measurable_seenQ (s : Side) : Measurable (seenQ s) := by
  have h0 : Measurable fun q : (Wall × BankMap) × ℝ => fillChart q.1.2 (realPt q.2) :=
    measurable_fillChart.comp ((measurable_snd.comp measurable_fst).prodMk
      (N4_5ZE.continuous_realPt.measurable.comp measurable_snd))
  refine Measurable.ite ?_ ?_ measurable_const
  · have e : {q : (Wall × BankMap) × ℝ | nearQ s (fillChart q.1.2) q.2} = ⋃ a : ℚ, ⋃ b : ℚ,
        ({q : (Wall × BankMap) × ℝ | (a : ℝ) < q.2} ∩ ({q : (Wall × BankMap) × ℝ | q.2 < (b : ℝ)} ∩ ⋂ c : ℚ, ({_q | a < c}ᶜ ∪ ({_q | c < b}ᶜ ∪
          {q : (Wall × BankMap) × ℝ | fillChart q.1.2 (realPt c) ∈ s.physicalRay})))) := by
      ext q
      simp only [nearQ, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        imp_iff_not_or]
    rw [e]
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      (measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_const).inter (MeasurableSet.iInter fun c =>
          (MeasurableSet.const _).compl.union ((MeasurableSet.const _).compl.union ?_)))
    exact (measurable_fillChart.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const))
      (measurableSet_ray s)
  · refine measurable_val.comp ((measurable_fst.comp measurable_fst).prodMk ?_)
    exact continuous_abs.measurable.comp (Complex.measurable_re.comp (N1_1.measurable_value.comp h0))

/-- The walls described by the data and the chart. -/
def remG (s : Side) : Set ((Wall × BankMap) × Wall) := {q | q.2.valid ∧ (∀ i, q.2.diff i ≠ 0) ∧
  ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), q.2.val r = seenQ s (q.1, s.sign * r)}

theorem measurableSet_remG (s : Side) : MeasurableSet (remG s) := by
  refine (measurable_snd measurableSet_valid).inter ((measurable_snd measurableSet_nz).inter ?_)
  let D : Set (((Wall × BankMap) × Wall) × ℝ) := {q | q.1.2.val q.2 = seenQ s (q.1.1, s.sign * q.2)}
  have hD : MeasurableSet D := measurableSet_eq_fun
    (measurable_val.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    ((measurable_seenQ s).comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.const_mul _)))
  have h1 : Measurable fun x : (Wall × BankMap) × Wall =>
      (volume.restrict (Ioi (0 : ℝ))) (Prod.mk x ⁻¹' Dᶜ) := measurable_measure_prodMk_left hD.compl
  exact h1 (measurableSet_singleton 0)

theorem exists_rem (s : Side) : ∃ g : Wall × BankMap → Wall, Measurable g ∧
    ∀ x y, (x, y) ∈ remG s → y = g x := by
  refine exists_of_graph (measurableSet_remG s) fun x y y' h h' => ?_
  exact N8_1Fin.wall_ext h.1 h'.1 h.2.1 h'.2.1 fun r hr => val_eq_of_ae h.2.2 h'.2.2 hr

/-- The remaining wall, read from the data and the retained chart. -/
def rem (s : Side) : Wall × BankMap → Wall := (exists_rem s).choose

theorem measurable_rem (s : Side) : Measurable (rem s) := (exists_rem s).choose_spec.1

theorem rem_of {s : Side} {u v : Wall} {f : SphereMap} (hE : Emb f) (h1 : v.valid)
    (h2 : ∀ i, v.diff i ≠ 0)
    (h3 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = seen s u f (s.sign * r)) :
    v = rem s (u, bk f) := by
  refine (exists_rem s).choose_spec.2 _ _ ⟨h1, h2, ?_⟩
  obtain ⟨S, hS, h1⟩ := near_iff (s := s) hE.cont hE.inj
  have h2 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), s.sign * r ∉ S := by
    refine ae_restrict_of_ae ?_
    have h3 : ((fun r => s.sign * r) ⁻¹' S).Finite :=
      hS.preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e
    exact h3.countable.ae_notMem volume
  filter_upwards [h3, h2] with r h3 h4
  have hq : ∀ x : ℝ, fillChart (bk f) (realPt x) = f (realPt x) :=
    fun x => fill_bk hE.cont (realPt_mem x)
  have h5 : nearQ s (fillChart (bk f)) (s.sign * r) ↔ nearQ s f (s.sign * r) := by
    unfold nearQ
    simp only [hq]
  show v.val r = _
  rw [h3]
  unfold seen seenQ
  simp only [hq]
  exact if_congr ((h1 _ h4).trans h5.symm) rfl rfl

theorem rem_eq {p : Pass} (hd : p.describes p.remaining) (hE : Emb p.retained.chart) :
    p.remaining = rem p.side (p.data, bk p.retained.chart) :=
  rem_of hE hd.1 hd.2.1 (hd.2.2.mono fun r h => h.trans (exposed_eq p r))

end IGBlueprint.Lib.N7_3Fin
