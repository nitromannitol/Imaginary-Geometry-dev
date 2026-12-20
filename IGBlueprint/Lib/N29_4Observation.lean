import IGBlueprint.Lib.N29_4Hull
import IGBlueprint.Laws
import InteractingSLE.Spec.Theorem15D5Code
import InteractingSLE.Spec.Restart.RetPlumbProofFilled
import InteractingSLE.Spec.Sec7.SideHeightRange

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Theorem15D5

/-- Decode the observed prefix capped at the observation time. Subtracting the
initial point makes every decoded prefix start at zero, including the null exceptional codes. -/
def decodedPrefix (a : HalfPath) (t : ℝ≥0) : ℝ≥0 → ℂ :=
  let q := encC (fun u => a.η (min u t))
  if GoodAll q then fun u => decC q u - decC q 0 else fun _ => 0

theorem decodedPrefix_continuous (a : HalfPath) (t : ℝ≥0) : Continuous (decodedPrefix a t) := by
  unfold decodedPrefix
  dsimp only
  split_ifs with h
  · exact h.continuous.sub continuous_const
  · exact continuous_const

theorem decodedPrefix_zero (a : HalfPath) (t : ℝ≥0) : decodedPrefix a t 0 = 0 := by
  unfold decodedPrefix
  split_ifs <;> simp

theorem decodedPrefix_eq {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    decodedPrefix a t = fun u => a.η (min u t) := by
  let q := encC (fun u => a.η (min u t))
  have hc : Continuous (fun u => a.η (min u t)) := ha.1.comp (continuous_id.min continuous_const)
  have hq : GoodAll q := goodAll_encC hc
  have he : decC q = fun u => a.η (min u t) := decC_encC_of_continuous hc
  unfold decodedPrefix
  change (if GoodAll q then _ else _) = _
  rw [if_pos hq,he]
  simp [ha.2.1]

private theorem measurable_decC_eval (u : ℝ≥0) : Measurable (fun q : CCode => decC q u) := by
  unfold decC
  have hre : Measurable (fun q : CCode => Sec2.Assembly.dec (reCode q) u) :=
    Sec2.Assembly.measurable_dec.comp (measurable_reCode.prodMk measurable_const)
  have him : Measurable (fun q : CCode => Sec2.Assembly.dec (imCode q) u) :=
    Sec2.Assembly.measurable_dec.comp (measurable_imCode.prodMk measurable_const)
  exact (Complex.continuous_ofReal.measurable.comp hre).add ((Complex.continuous_ofReal.measurable.comp him).mul_const _)

/-- Evaluation of the decoded prefix uses only observations made by time `t`. -/
theorem measurable_decodedPrefix {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (t u : ℝ≥0) :
    Measurable[F t] fun x => decodedPrefix (X x) t u := by
  letI : MeasurableSpace Ω := F t
  let q := fun x => encC (fun v => (X x).η (min v t))
  have hq : Measurable q := measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun k =>
    (hA _).mono (F.mono (min_le_right (Sec2.Assembly.dyad n k) t)) le_rfl
  have hgood : MeasurableSet {x | GoodAll (q x)} := by
    simpa using (measurable_goodAll.comp hq) (measurableSet_singleton True)
  have h : Measurable (fun x => if GoodAll (q x) then decC (q x) u-decC (q x) 0 else 0) :=
    Measurable.ite hgood (((measurable_decC_eval u).comp hq).sub ((measurable_decC_eval 0).comp hq)) measurable_const
  convert h using 1
  funext x
  unfold decodedPrefix
  change ((if GoodAll (q x) then (fun v : ℝ≥0 => decC (q x) v-decC (q x) 0) else fun _ => 0) : ℝ≥0 → ℂ) u = _
  split_ifs <;> rfl

/-- At each fixed cut the survival of a compact subset of the half-plane
is known in the actual filtration, using only the a.e. valid observation. -/
theorem known_compact_survival {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (t : ℝ≥0) {C : Set ℂ} (hC : IsCompact C) :
    Known P (F t) {x | C ⊆ (X x).exterior t} := by
  let η := fun x => decodedPrefix (X x) t
  let K := fun x => η x '' Icc 0 t
  have hc : ∀ x, Continuous (η x) := fun x => decodedPrefix_continuous (X x) t
  have hKc : ∀ x, IsCompact (K x) := fun x => isCompact_Icc.image (hc x)
  have hdy := @Restart.RetAux79.isDyadicHitMeasurable_prefix Ω (F t) η t hc
    (fun u _ => measurable_decodedPrefix hA t u)
  refine ⟨{x | C ⊆ H \ fillH (K x)},Sec7.SideHeight.measurableSet_subset_H_diff_fillH hdy hKc hC,?_⟩
  filter_upwards [hX] with x hx
  have he : K x = (X x).track t := by
    unfold K η HalfPath.track
    rw [decodedPrefix_eq hx]
    apply image_congr
    intro u hu
    rw [min_eq_left hu.2]
  change (C ⊆ (X x).exterior t) ↔ (C ⊆ H \ fillH (K x))
  rw [exterior_eq_fill hx,he]

/-- A total observed mapping-out value, with zero used outside the surviving exterior. -/
def observedMap (a : HalfPath) (t : ℝ≥0) (z : ℂ) : ℂ :=
  let K := decodedPrefix a t '' Icc 0 t
  if z ∈ H \ fillH K then ConformalImage.mapOut (fillH K) z else 0

/-- The observed mapping-out value is adapted at each fixed point. -/
theorem measurable_observedMap {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (t : ℝ≥0) (z : ℂ) :
    Measurable[F t] fun x => observedMap (X x) t z := by
  let η := fun x => decodedPrefix (X x) t
  let K := fun x => η x '' Icc 0 t
  have hc : ∀ x, Continuous (η x) := fun x => decodedPrefix_continuous (X x) t
  have hKc : ∀ x, IsCompact (K x) := fun x => isCompact_Icc.image (hc x)
  have hKp : ∀ x, IsPreconnected (K x ∪ Restart.lowerHalf) := by
    intro x
    have h0 : (0 : ℂ) ∈ K x := ⟨0,⟨le_rfl,by positivity⟩,decodedPrefix_zero (X x) t⟩
    exact (isPreconnected_Icc.image _ (hc x).continuousOn).union 0 h0 Restart.zero_mem_lowerHalf isPreconnected_lowerHalf
  have hdy := @Restart.RetAux79.isDyadicHitMeasurable_prefix Ω (F t) η t hc
    (fun u _ => measurable_decodedPrefix hA t u)
  have hm := @Restart.measurable_indicator_mapOut Ω (F t) K hdy hKc hKp z
  convert hm using 1
  funext x
  unfold observedMap
  simp [Set.indicator,K,η]
  rfl

/-- For a valid observation the decoded map agrees with the actual map on the exterior. -/
theorem observedMap_eq {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {z : ℂ} (hz : z ∈ a.exterior t) :
    observedMap a t z = a.g t z := by
  have he : decodedPrefix a t '' Icc 0 t = a.track t := by
    unfold HalfPath.track
    rw [decodedPrefix_eq ha]
    apply image_congr
    intro u hu
    rw [min_eq_left hu.2]
  rw [exterior_eq_fill ha] at hz
  unfold observedMap
  dsimp only
  rw [he,if_pos hz]
  have hK := prefix_hull ha t
  exact IsMapOut.eqOn hK (ConformalImage.isMapOut_mapOut hK) (actual_mapOut ha t) hz

/-- Capacity reconstructed by the imaginary-axis hydrodynamic limit, in the original clock. -/
def observedCapacity (a : HalfPath) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n : ℕ => ((n : ℂ)*Complex.I*(observedMap a t ((n : ℂ)*Complex.I)-(n : ℂ)*Complex.I)).re/2)

theorem measurable_observedCapacity {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (t : ℝ≥0) :
    Measurable[F t] fun x => observedCapacity (X x) t := by
  letI : MeasurableSpace Ω := F t
  have hm (n : ℕ) : Measurable (fun x => observedMap (X x) t ((n : ℂ)*Complex.I)) :=
    @measurable_observedMap Ω mΩ F X hA t _
  exact (StronglyMeasurable.limUnder fun n : ℕ =>
    ((Complex.measurable_re.comp (measurable_const.mul ((hm n).sub measurable_const))).div_const 2).stronglyMeasurable).measurable

/-- The observable limit is the actual half-capacity on every valid path. -/
theorem observedCapacity_eq {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    observedCapacity a t = a.cap t := by
  have hK := prefix_hull ha t
  have hg := actual_mapOut ha t
  have hlim := (HPHull.tendsto_hcap ⟨_,hK⟩ hg).comp
    (hK.tendsto_ofReal_mul_I.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hcap : HPHull.hcap ⟨fillH (a.track t),hK⟩ = 2*(a.cap t : ℝ) :=
    (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) hK).symm
  have hreal := ((Complex.continuous_re.tendsto _).comp hlim).div_const 2
  have hl : Tendsto (fun n : ℕ => ((n : ℂ)*Complex.I*(a.g t ((n : ℂ)*Complex.I)-(n : ℂ)*Complex.I)).re/2)
      atTop (𝓝 (a.cap t : ℝ)) := by simpa [Function.comp_def,hcap] using hreal
  have hev := (hK.tendsto_ofReal_mul_I.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (mem_inf_of_right (mem_principal_self (QuantumZipper.H \ fillH (a.track t))))
  unfold observedCapacity
  apply Filter.Tendsto.limUnder_eq
  refine hl.congr' ?_
  filter_upwards [hev] with n hn
  have hn' : (n : ℂ)*Complex.I ∈ a.exterior t := by rw [exterior_eq_fill ha]; exact_mod_cast hn
  rw [observedMap_eq ha t hn']

end IGBlueprint.Lib.N29_4
