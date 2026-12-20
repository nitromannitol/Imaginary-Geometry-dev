import IGBlueprint.Lib.N29_4InfiniteCapacity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Measurable least-index choice from a countable bank of measurable
conditions. The default zero is used on the empty event. -/
def firstIndex {Ω : Type} (E : ℕ → Set Ω) (x : Ω) : ℕ :=
  if h : ∃ j, x ∈ E j then Nat.find h else 0

theorem measurable_firstIndex {Ω : Type} [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (hE : ∀ j, MeasurableSet (E j)) : Measurable (firstIndex E) := by
  refine measurable_to_countable' fun k => ?_
  have he : firstIndex E ⁻¹' {k} = (E k ∩ ⋂ i, {x | i < k → x ∉ E i}) ∪
      ((⋂ j, (E j)ᶜ) ∩ {x | k = 0}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_iInter,mem_setOf_eq,mem_compl_iff]
    unfold firstIndex
    by_cases h : ∃ j, x ∈ E j
    · rw [dif_pos h,Nat.find_eq_iff]
      exact ⟨Or.inl,fun hh => hh.elim id (fun hz => False.elim (h.elim fun j hj => hz.1 j hj))⟩
    · rw [dif_neg h]
      have hh : ∀ j, x ∉ E j := fun j hj => h ⟨j,hj⟩
      simp [hh,eq_comm]
  rw [he]
  refine ((hE k).inter (MeasurableSet.iInter fun i => ?_)).union
    ((MeasurableSet.iInter fun j => (hE j).compl).inter (MeasurableSet.const _))
  by_cases hi : i < k
  · have he : {x | i < k → x ∉ E i} = (E i)ᶜ := by ext x; simp [hi]
    rw [he]; exact (hE i).compl
  · have he : {x | i < k → x ∉ E i} = univ := by ext x; simp [hi]
    rw [he]; exact MeasurableSet.univ

/-- Infinite capacity makes the recovered capacity driver a measurable
random function. Countably many observed physical times suffice. -/
theorem full_capacity_driver {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {V : Ω → ℝ≥0 → ℝ} (hV : ∀ᵐ x ∂P, (X x).capContinuous (V x))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    (hinf : ∀ᵐ x ∂P, Tendsto (X x).cap atTop atTop) :
    ∃ W : Ω → ℝ≥0 → ℝ, Measurable W ∧ ∀ᵐ x ∂P, Continuous (W x) ∧ V x = W x ∘ (X x).cap := by
  obtain ⟨enumerate,henum⟩ := exists_surjective_nat ℚ
  let r := fun j : ℕ => ((enumerate j : ℚ) : ℝ).toNNReal
  have hr : DenseRange r := by
    have hsurj : Function.Surjective (Real.toNNReal : ℝ → ℝ≥0) := fun t => ⟨t,Real.toNNReal_coe⟩
    have hr' : DenseRange (fun q : ℚ => (q:ℝ).toNNReal) := hsurj.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
    have heq : range r = range (fun q : ℚ => (q:ℝ).toNNReal) := by
      ext u
      constructor
      · rintro ⟨j,rfl⟩; exact ⟨enumerate j,rfl⟩
      · rintro ⟨q,rfl⟩; obtain ⟨j,rfl⟩ := henum q; exact ⟨j,rfl⟩
    unfold DenseRange
    rw [heq]
    exact hr'
  choose A hAm hAe using fun j : ℕ => hVa (r j)
  let E := fun (u : ℝ≥0) (n j : ℕ) => {x | |observedCapacity (X x) (r j)-(u:ℝ)| < 1/((n:ℝ)+1)}
  have hEm (u : ℝ≥0) (n j : ℕ) : MeasurableSet (E u n j) := measurableSet_lt
    (((measurable_observedCapacity hA (r j)).mono (F.le _) le_rfl).sub_const _).abs measurable_const
  let Z := fun (u : ℝ≥0) (n : ℕ) x => A (firstIndex (E u n) x) x
  have hZm (u : ℝ≥0) (n : ℕ) : StronglyMeasurable (Z u n) := by
    have hm : Measurable (fun p : Ω × ℕ => A p.2 p.1) := measurable_from_prod_countable_left
      fun j => (hAm j).mono ((usualAugmentation F P).le _) le_rfl
    exact (hm.comp (measurable_id.prodMk (measurable_firstIndex (hEm u n)))).stronglyMeasurable
  let W := fun x (u : ℝ≥0) => limUnder atTop (fun n => Z u n x)
  have hWm : Measurable W := measurable_pi_iff.2 fun u => (StronglyMeasurable.limUnder (hZm u)).measurable
  refine ⟨W,hWm,?_⟩
  filter_upwards [hX,hV,hinf,ae_all_iff.2 hAe] with x hx hv hcap ha
  obtain ⟨c,hc,he⟩ := hv
  have hsurj : Function.Surjective (X x).cap := fun u => by
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hcap.eventually_ge_atTop u)
    obtain ⟨t,_,ht⟩ := cap_range_Icc hx (hT T le_rfl)
    exact ⟨t,ht⟩
  have hc' : Continuous c := continuousOn_univ.1 (by rwa [hsurj.range_eq] at hc)
  have hWc (u : ℝ≥0) : W x u = c u := by
    have hex (n : ℕ) : ∃ j, x ∈ E u n j := by
      obtain ⟨t,ht⟩ := hsurj u
      have hopen : IsOpen {v : ℝ≥0 | |((X x).cap v:ℝ)-(u:ℝ)| < 1/((n:ℝ)+1)} :=
        isOpen_lt ((NNReal.continuous_coe.comp (n29_3 _ hx).2.2.1).sub continuous_const).abs continuous_const
      have hmem : t ∈ {v : ℝ≥0 | |((X x).cap v:ℝ)-(u:ℝ)| < 1/((n:ℝ)+1)} := by simp [ht]; positivity
      obtain ⟨v,hv',hv⟩ := hr.inter_open_nonempty _ hopen ⟨t,hmem⟩
      obtain ⟨j,rfl⟩ := hv
      exact ⟨j,by rw [show x ∈ E u n j ↔ |observedCapacity (X x) (r j)-(u:ℝ)| < 1/((n:ℝ)+1) from Iff.rfl,observedCapacity_eq hx]; exact hv'⟩
    have hnear (n : ℕ) : |((X x).cap (r (firstIndex (E u n) x)):ℝ)-(u:ℝ)| < 1/((n:ℝ)+1) := by
      have hh := Nat.find_spec (hex n)
      rw [←show firstIndex (E u n) x = Nat.find (hex n) from dif_pos (hex n)] at hh
      exact (by simpa [E,observedCapacity_eq hx] using hh)
    have ht : Tendsto (fun n => (X x).cap (r (firstIndex (E u n) x))) atTop (𝓝 u) := by
      apply tendsto_iff_dist_tendsto_zero.2
      refine squeeze_zero (g := fun n : ℕ => 1/((n:ℝ)+1)) (fun _ => dist_nonneg) (fun n => ?_) ?_
      · rw [NNReal.dist_eq]; exact (hnear n).le
      · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hZ (n : ℕ) : Z u n x = c ((X x).cap (r (firstIndex (E u n) x))) := by
      unfold Z
      rw [←ha,he]
      rfl
    exact ((hc'.tendsto u).comp ht |>.congr (fun n => (hZ n).symm)).limUnder_eq
  have hW : W x = c := funext hWc
  exact ⟨hW ▸ hc',hW ▸ he⟩

end IGBlueprint.Lib.N29_4
