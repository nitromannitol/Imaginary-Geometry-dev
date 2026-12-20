import IGBlueprint.Lib.N29_4PositiveCap
import IGBlueprint.ForceMeans
import InteractingSLE.Spec.Sec7.Lemma71DUsual
import IGBlueprint.Lib.N29_4Observation
import IGBlueprint.Lib.N30_2KnownMean
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE
open InteractingSLE.Sec2.Assembly

/-- A level strictly below the observed capacity has a right endpoint
already observed in the original clock. -/
theorem exists_lastAt_before {a : HalfPath} (ha : a.valid) {u t : ℝ≥0} (h : u < a.cap t) :
    ∃ s ≤ t, a.lastAt u s := by
  let C := Icc 0 t ∩ a.cap ⁻¹' {u}
  have hC : IsCompact C := isCompact_Icc.inter_right (isClosed_singleton.preimage (n29_3 a ha).2.2.1)
  have hmem : u ∈ Icc (a.cap 0) (a.cap t) := by rw [(n29_3 a ha).2.1]; exact ⟨zero_le,h.le⟩
  obtain ⟨v,hv,hve⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ t from zero_le)
    (n29_3 a ha).2.2.1.continuousOn hmem
  have hne : C.Nonempty := ⟨v,hv,hve⟩
  obtain ⟨s,hs,hsmax⟩ := hC.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨s,hs.1.2,hs.2,fun z hsz => ?_⟩
  by_cases hzt : z ≤ t
  · have hle := (n29_3 a ha).2.2.2.1 hsz.le
    rw [show a.cap s = u from hs.2] at hle
    apply lt_of_le_of_ne hle
    intro he
    have hZ : z ∈ C := ⟨⟨zero_le,hzt⟩,he.symm⟩
    exact (not_le.2 hsz) (hsmax hZ)
  · exact h.trans_le ((n29_3 a ha).2.2.2.1 (le_of_not_ge hzt))

theorem lastAt_unique {a : HalfPath} {u s t : ℝ≥0}
    (hs : a.lastAt u s) (ht : a.lastAt u t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (by have he := hs.2 t h; rw [ht.1] at he; exact (lt_irrefl u) he)
  · exact h
  · exact False.elim (by have he := ht.2 s h; rw [hs.1] at he; exact (lt_irrefl u) he)

/-- Total read of a driver at a right endpoint if that endpoint has been
observed by the given time. -/
def lastRead {Ω : Type} (X : Ω → HalfPath) (V : Ω → ℝ≥0 → ℝ) (u t : ℝ≥0) (x : Ω) : ℝ :=
  if h : ∃ s ≤ t, (X x).lastAt u s then V x (Classical.choose h) else 0

theorem lastRead_eq {Ω : Type} {X : Ω → HalfPath} {V : Ω → ℝ≥0 → ℝ}
    {u t s : ℝ≥0} {x : Ω} (hst : s ≤ t) (hs : (X x).lastAt u s) :
    lastRead X V u t x = V x s := by
  have h : ∃ v ≤ t, (X x).lastAt u v := ⟨s,hst,hs⟩
  unfold lastRead
  rw [dif_pos h,lastAt_unique (Classical.choose_spec h).2 hs]

/-- The right-end observation assumption gives a measurable version of
each fixed-level read in the original filtration. -/
theorem measurable_lastRead_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {V : Ω → ℝ≥0 → ℝ}
    (h : ∀ u t : ℝ≥0, ∀ B, MeasurableSet B →
      Known P (F t) {x | ∃ s ≤ t, (X x).lastAt u s ∧ V x s ∈ B}) (u t : ℝ≥0) :
    ∃ Z : Ω → ℝ, Measurable[F t] Z ∧ lastRead X V u t =ᵐ[P] Z := by
  apply N30_2KnownMean.exists_measurable_of_known_cuts
  intro q
  obtain ⟨B,hB,hBe⟩ := h u t (Iio (q : ℝ)) measurableSet_Iio
  obtain ⟨C,hC,hCe⟩ := h u t univ MeasurableSet.univ
  let D := if (0:ℝ) < q then B ∪ Cᶜ else B
  refine ⟨D,by dsimp [D]; split_ifs <;> first | exact hB.union hC.compl | exact hB,?_⟩
  filter_upwards [hBe,hCe] with x hx hy
  by_cases he : ∃ s ≤ t, (X x).lastAt u s
  · obtain ⟨s,hst,hs⟩ := he
    have hC' : x ∈ C := hy.1 ⟨s,hst,hs,mem_univ _⟩
    have hB' : V x s < (q:ℝ) ↔ x ∈ B := by
      rw [←hx]
      constructor
      · exact fun h => ⟨s,hst,hs,h⟩
      · rintro ⟨v,hvt,hv,hV⟩
        rwa [lastAt_unique hv hs] at hV
    change lastRead X V u t x < (q:ℝ) ↔ x ∈ D
    rw [lastRead_eq hst hs,hB']
    by_cases hq : 0 < q <;> simp [D,hq,hC']
  · have hC' : x ∉ C := fun hx => he (by obtain ⟨s,hst,hs,_⟩ := hy.2 hx; exact ⟨s,hst,hs⟩)
    have hB' : x ∉ B := fun hB => he (by obtain ⟨s,hst,hs,_⟩ := hx.2 hB; exact ⟨s,hst,hs⟩)
    change lastRead X V u t x < (q:ℝ) ↔ x ∈ D
    by_cases hq : 0 < q <;> simp [lastRead,he,D,hq,hC',hB']

/-- A dyadic level strictly below a positive clock value tends up to that
value. -/
theorem lowerDyad_tendsto (u : ℝ≥0) :
    Tendsto (fun n : ℕ => dyad n (flr n u-1)) atTop (𝓝 u) := by
  rw [←NNReal.tendsto_coe]
  have h1 : Tendsto (fun n : ℕ => (u : ℝ)-2/2^n) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub (NNReal.tendsto_coe.2 Sec7.Lemma71D.tendsto_two_div_two_pow)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
  · intro n
    have he : (flr n u : ℝ) ≤ (flr n u-1 : ℕ)+1 := by exact_mod_cast (show flr n u ≤ flr n u-1+1 by omega)
    have h := sub_lt_dyad_flr n u
    change (u : ℝ)-1/2^n < (dyad n (flr n u) : ℝ) at h
    rw [show (dyad n (flr n u) : ℝ) = (flr n u : ℝ)/2^n by simp [dyad]] at h
    change (u : ℝ)-2/2^n ≤ (dyad n (flr n u-1) : ℝ)
    rw [show (dyad n (flr n u-1) : ℝ) = ((flr n u-1 : ℕ):ℝ)/2^n by simp only [dyad,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat]]
    have hn : (0:ℝ) < 2^n := by positivity
    have h' : (flr n u : ℝ)/2^n ≤ ((flr n u-1 : ℕ):ℝ)/2^n+1/2^n := by
      rw [←add_div]; exact div_le_div_of_nonneg_right he hn.le
    rw [show (2:ℝ)/2^n = 2*(1/2^n) by ring]
    linarith
  · intro n
    exact_mod_cast (show dyad n (flr n u-1) ≤ u from
      (by unfold dyad; gcongr; exact Nat.sub_le _ _ : dyad n (flr n u-1) ≤ dyad n (flr n u)).trans (dyad_flr_le n u))

theorem lowerDyad_lt {u : ℝ≥0} (hu : 0 < u) (n : ℕ) : dyad n (flr n u-1) < u := by
  by_cases h : flr n u = 0
  · simpa [dyad,h] using hu
  · refine (lt_of_lt_of_le ?_ (dyad_flr_le n u))
    unfold dyad
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one) (by positivity)

/-- The supplied capacity-continuous right-end driver has an adapted
version at every strictly positive original time. -/
theorem rightEnd_driver_measurable_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    {V : Ω → ℝ≥0 → ℝ} (hV : ∀ᵐ x ∂P, (X x).capContinuous (V x))
    (h : ∀ u t : ℝ≥0, ∀ B, MeasurableSet B →
      Known P (F t) {x | ∃ s ≤ t, (X x).lastAt u s ∧ V x s ∈ B})
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ Z : Ω → ℝ, Measurable[F t] Z ∧ (fun x => V x t) =ᵐ[P] Z := by
  have hex (n k : ℕ) := measurable_lastRead_version h (dyad n k) t
  choose Z hZm hZe using hex
  let k := fun n x => flr n (observedCapacity (X x) t).toNNReal-1
  have hk (n : ℕ) : Measurable[F t] (k n) := by
    letI : MeasurableSpace Ω := F t
    have hc : Measurable (fun x => (observedCapacity (X x) t).toNNReal) :=
      measurable_real_toNNReal.comp (@measurable_observedCapacity Ω mΩ F X hA t)
    have hf : Measurable (fun x => flr n (observedCapacity (X x) t).toNNReal) :=
      Nat.measurable_floor.comp (hc.mul_const _)
    exact hf.sub_const 1
  have hstep (n : ℕ) : StronglyMeasurable[F t] (fun x => Z n (k n x) x) := by
    letI : MeasurableSpace Ω := F t
    have hm : Measurable (fun p : Ω × ℕ => Z n p.2 p.1) :=
      measurable_from_prod_countable_left fun k => hZm n k
    exact (hm.comp (measurable_id.prodMk (hk n))).stronglyMeasurable
  let Z' := fun x => limUnder atTop fun n => Z n (k n x) x
  refine ⟨Z',(@StronglyMeasurable.limUnder ℕ Ω ℝ (F t) _ _ atTop _ _ _ _ hstep).measurable,?_⟩
  have hAll := ae_all_iff.2 fun n => ae_all_iff.2 (hZe n)
  filter_upwards [hX,hV,hAll] with x hx hv hEq
  obtain ⟨f,hfc,hfe⟩ := hv
  let u := (X x).cap t
  have hu : 0 < u := cap_pos_of_time_pos hx ht
  have hk' (n : ℕ) : k n x = flr n u-1 := by
    dsimp [k,u]
    rw [observedCapacity_eq hx,Real.toNNReal_coe]
  have he (n : ℕ) : Z n (k n x) x = f (dyad n (flr n u-1)) := by
    rw [hk',←hEq n (flr n u-1)]
    obtain ⟨s,hst,hs⟩ := exists_lastAt_before hx (lowerDyad_lt hu n)
    rw [lastRead_eq hst hs,hfe,Function.comp_apply,hs.1]
  have hm (n : ℕ) : dyad n (flr n u-1) ∈ range (X x).cap := by
    obtain ⟨s,_,hs⟩ := exists_lastAt_before hx (lowerDyad_lt hu n)
    exact ⟨s,hs.1⟩
  have hlim := (hfc u (mem_range_self t)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨lowerDyad_tendsto u,Eventually.of_forall hm⟩)
  have hz := hlim.congr fun n => (he n).symm
  change V x t = Z' x
  rw [hfe,Function.comp_apply,show Z' x = f u from hz.limUnder_eq]

end IGBlueprint.Lib.N29_4
