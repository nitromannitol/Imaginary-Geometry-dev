import IGBlueprint.Lib.N30_3FinLiPf
import IGBlueprint.Lib.N30_3FinLiLevy
import IGBlueprint.Lib.N30_3FinPl
import IGBlueprint.Lib.N30_3FinRi

/-!
# Node 30.3, law at the limit: the weights of half a translation

For a value `k` of the integers and a displacement `a`, `Wgt` describes the weight `K{k} * exp (expo (-r/2))`
taken at any plate for `a`; it does not depend on the plate (`weight_same`). `exists_wgt`: there is such a
function of the record. `wgt_hit`: it is the conditional expectation of the density of half a translation on
`{J = k}`. `liminf_fin`: by `TiltDown` and Fatou's lemma the weights along prolongations have a finite lower
limit. `bdd_of_liminf`: then the energies stay bounded where the limit weights are positive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinLi

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_3Fin LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB QuantumZipper.K3

/-! ### Functions given on a sequence of events -/

/-- A function which on the union of the events is one of the given functions. -/
theorem exists_first {X : Type} [MeasurableSpace X] {H : ℕ → Set X} (hH : ∀ j, MeasurableSet (H j))
    {w : ℕ → X → ℝ≥0∞} (hw : ∀ j, Measurable (w j)) : ∃ S : X → ℝ≥0∞, Measurable S ∧
      (∀ z, (∀ j, z ∉ H j) → S z = 0) ∧ ∀ z, (∃ j, z ∈ H j) → ∃ j, z ∈ H j ∧ S z = w j z := by
  refine ⟨fun z => ∑' j, (disjointed H j).indicator (w j) z,
    Measurable.tsum fun j => (hw j).indicator (MeasurableSet.disjointed hH j), fun z hz => ?_, fun z hz => ?_⟩
  · refine ENNReal.tsum_eq_zero.2 fun j => indicator_of_notMem (fun h => hz j (disjointed_subset H j h)) _
  · have h1 : z ∈ ⋃ j, disjointed H j := by rw [iUnion_disjointed]; exact mem_iUnion.2 hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    refine ⟨j, disjointed_subset H j hj, ?_⟩
    show ∑' i, (disjointed H i).indicator (w i) z = _
    rw [tsum_eq_single j fun i hi => indicator_of_notMem (fun h => ?_) _, indicator_of_mem hj]
    exact disjoint_left.1 (disjoint_disjointed H hi) h hj

/-- **Bounded energies.** -/
theorem bdd_of_liminf {u w ℓ Q : ℕ → ℝ} {u' w' q : ℝ} (hq : q ≠ 0) (hu : Tendsto u atTop (𝓝 u'))
    (hw : Tendsto w atTop (𝓝 w')) (hu' : 0 < u') (hw' : 0 < w') (hu0 : ∀ j, 0 ≤ u j) (hQ : Monotone Q)
    (h : ∀ j, w j = u j * Real.exp (ℓ j - q ^ 2 * Q j / 2))
    (hl : liminf (fun j => ENNReal.ofReal (u j * Real.exp (ℓ j / 2 - q ^ 2 * Q j / 8))) atTop ≠ ⊤) :
    BddAbove (range Q) := by
  by_contra hb
  have h1 : Tendsto Q atTop atTop := tendsto_atTop_atTop_of_monotone' hQ hb
  have h2 : ∀ j, u j * Real.exp (ℓ j / 2 - q ^ 2 * Q j / 8) = √(u j * w j) * Real.exp (q ^ 2 / 8 * Q j) := fun j => by
    have e : u j * w j = (u j * Real.exp ((ℓ j - q ^ 2 * Q j / 2) / 2)) ^ 2 := by
      have e' : Real.exp (ℓ j - q ^ 2 * Q j / 2) = Real.exp ((ℓ j - q ^ 2 * Q j / 2) / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h j, e']; ring
    rw [e, Real.sqrt_sq (mul_nonneg (hu0 j) (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h3 : Tendsto (fun j => √(u j * w j) * Real.exp (q ^ 2 / 8 * Q j)) atTop atTop := by
    refine Tendsto.pos_mul_atTop (Real.sqrt_pos.2 (mul_pos hu' hw')) ((hu.mul hw).sqrt) ?_
    exact Real.tendsto_exp_atTop.comp (h1.const_mul_atTop (by positivity))
  refine hl (Tendsto.liminf_eq ?_)
  simp only [h2]
  exact ENNReal.tendsto_ofReal_atTop.comp h3

/-! ### The weights -/

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- The weight of a value and a displacement at the record of a prolongation. -/
structure Wgt (P : Measure Ω) (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω)
    (𝒱 : Set (zsSub (d.b.U : Set ℂ))) (K : Reports n → Measure (Charges m))
    (N : Reports n → Charges m → Fld d.b.U) (k a : Charges m) (S : Reports n → ℝ≥0∞) : Prop where
  meas : Measurable S
  top : ∀ z, S z ≠ ⊤
  off : ∀ᵐ x ∂P, (∀ v ∈ 𝒱, x ∉ Hit r r' v.1 a) → S (r'.Z x) = 0
  on : ∀ᵐ x ∂P, ∀ v ∈ 𝒱, x ∈ Hit r r' v.1 a → S (r'.Z x) =
    K (r'.Z x) {k} * ENNReal.ofReal (Real.exp (expo d r' x v (-(d.p.r / 2)) (N (r'.Z x) k)))

variable {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} {𝒱 : Set (zsSub (d.b.U : Set ℂ))}
  {K : Reports n → Measure (Charges m)} {N : Reports n → Charges m → Fld d.b.U} {k a : Charges m}

omit [MeasurableSpace Ω] in
/-- The weight does not depend on the plate. -/
theorem weight_same (hr : d.p.r ≠ 0) {x : Ω} (pf : PF r r' x) {κ : ℝ≥0∞} {κ' : ℝ≥0∞} (hκ : κ ≠ ⊤) {M : Fld d.b.U}
    {v w : zsSub (d.b.U : Set ℂ)} (hv : ∀ l, d.z l ∈ Flat v.1) (hw : ∀ l, d.z l ∈ Flat w.1)
    (h1 : x ∈ Hit r r' v.1 a) (h2 : x ∈ Hit r r' w.1 a)
    (e1 : κ' = κ * ENNReal.ofReal (Real.exp (expo d r' x v (-d.p.r) M)))
    (e2 : κ' = κ * ENNReal.ofReal (Real.exp (expo d r' x w (-d.p.r) M))) :
    κ * ENNReal.ofReal (Real.exp (expo d r' x v (-(d.p.r / 2)) M)) =
      κ * ENNReal.ofReal (Real.exp (expo d r' x w (-(d.p.r / 2)) M)) := by
  rcases eq_or_ne κ 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  · have e3 : expo d r' x v (-d.p.r) M = expo d r' x w (-d.p.r) M := by
      have h3 := (ENNReal.mul_right_inj h0 hκ).1 (e1.symm.trans e2)
      exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 h3)
    have e4 : plateQ d.b.U (hole r' x) v.1 = plateQ d.b.U (hole r' x) w.1 :=
      (hit_cost plateTopo N30_3FinPl.plate_min pf hv h1).trans (hit_cost plateTopo N30_3FinPl.plate_min pf hw h2).symm
    unfold expo at e3 ⊢
    rw [e4] at e3 ⊢
    have e5 := mul_left_cancel₀ (neg_ne_zero.2 hr) (sub_left_injective e3)
    rw [e5]

/-- **There is such a weight.** -/
theorem exists_wgt (hr : d.p.r ≠ 0) (hc : 𝒱.Countable) (hne : 𝒱.Nonempty) (hz : ∀ v ∈ 𝒱, ∀ l, d.z l ∈ Flat v.1)
    (hk : Kern P r r' 𝒱 K N) (hpf : ∀ᵐ x ∂P, PF r r' x) (k a : Charges m) :
    ∃ S, Wgt P r r' 𝒱 K N k a S := by
  obtain ⟨v, rfl⟩ := hc.exists_eq_range hne
  choose H hHm hH using fun j => hk.read (v j) (mem_range_self j) a
  choose q hqm hq using fun j => hk.cost (v j) (mem_range_self j)
  let w : ℕ → Reports n → ℝ≥0∞ := fun j z => K z {k} * ENNReal.ofReal (Real.exp
    (-(d.p.r / 2) * (N z k (cmTestOn (v j)) - ∫ y, d.b.m y * cmTestOn (v j) y) - (-(d.p.r / 2)) ^ 2 * q j z / 2))
  have hw : ∀ j, Measurable (w j) := fun j => by
    have h1 : Measurable fun z => N z k (cmTestOn (v j)) := (measurable_distOn_apply (cmTestOn (v j))).comp (hk.measN k)
    exact (measurable_sing hk.meas k).mul (Real.measurable_exp.comp
      (((h1.sub_const _).const_mul _).sub (((hqm j).const_mul _).div_const 2))).ennreal_ofReal
  have hwt : ∀ j z, w j z ≠ ⊤ := fun j z => by
    have := hk.prob z
    exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  obtain ⟨S, hS, h0, h1⟩ := exists_first hHm hw
  refine ⟨S, hS, fun z => ?_, ?_, ?_⟩
  · by_cases hzH : ∃ j, z ∈ H j
    · obtain ⟨j, -, hj⟩ := h1 z hzH
      rw [hj]; exact hwt j z
    · rw [h0 z (not_exists.1 hzH)]; exact ENNReal.zero_ne_top
  · filter_upwards [ae_all_iff.2 hH] with x hx hno
    exact h0 _ fun j hj => hno (v j) (mem_range_self j) ((hx j).1 hj)
  · filter_upwards [ae_all_iff.2 hH, ae_all_iff.2 hq, hk.move, hpf] with x hx hqx hmv pf
    rintro _ ⟨i, rfl⟩ hi
    obtain ⟨j, hj, hSj⟩ := h1 (r'.Z x) ⟨i, (hx i).2 hi⟩
    have hj' := (hx j).1 hj
    have e : w j (r'.Z x) = K (r'.Z x) {k} *
        ENNReal.ofReal (Real.exp (expo d r' x (v j) (-(d.p.r / 2)) (N (r'.Z x) k))) := by
      show K (r'.Z x) {k} * ENNReal.ofReal (Real.exp (_ - _ * q j (r'.Z x) / 2)) = _
      rw [hqx j]; rfl
    rw [hSj, e]
    have := hk.prob (r'.Z x)
    have m1 := (hmv (v j) (mem_range_self j) hj'.1 k).1
    have m2 := (hmv (v i) (mem_range_self i) hi.1 k).1
    rw [hj'.2] at m1
    rw [hi.2] at m2
    exact weight_same hr pf (measure_ne_top _ _) (hz _ (mem_range_self j)) (hz _ (mem_range_self i)) hj' hi m1 m2

/-- The density of half a translation, on the event that the integers are `k`. -/
def half (r : SurveyRun d m Ω) (k : Charges m) (v : zsSub (d.b.U : Set ℂ)) : Ω → ℝ≥0∞ :=
  {x | r.J x = k}.indicator fun x => ENNReal.ofReal (N26_1Fin.dens d.b.m v (-(d.p.r / 2)) (r.h x))

theorem aemeasurable_half (hh : AEMeasurable r.h P) (hJ : AEMeasurable r.J P) (v : zsSub (d.b.U : Set ℂ)) :
    AEMeasurable (half r k v) P := by
  refine AEMeasurable.indicator₀ ?_ (hJ.nullMeasurableSet_preimage (measurableSet_singleton k))
  have h1 : Measurable fun T : Fld d.b.U => ENNReal.ofReal (N26_1Fin.dens d.b.m v (-(d.p.r / 2)) T) :=
    (Real.measurable_exp.comp (((measurable_distOn_apply (cmTestOn v)).const_mul _).add_const _)).ennreal_ofReal
  exact h1.comp_aemeasurable hh

/-- **The weight is a conditional expectation.** -/
theorem wgt_hit {S : Reports n → ℝ≥0∞} (hk : Kern P r r' 𝒱 K N) (hS : Wgt P r r' 𝒱 K N k a S)
    {v : zsSub (d.b.U : Set ℂ)} (hv : v ∈ 𝒱) {B : Set (Reports n)} (hB : MeasurableSet B) :
    ∫⁻ x in Hit r r' v.1 a ∩ r'.Z ⁻¹' B, S (r'.Z x) ∂P = ∫⁻ x in Hit r r' v.1 a ∩ r'.Z ⁻¹' B, half r k v x ∂P := by
  obtain ⟨H, hHm, hH⟩ := hk.read v hv a
  have hA : NullMeasurableSet (r'.Z ⁻¹' (B ∩ H)) P := hk.given.1.nullMeasurableSet_preimage (hB.inter hHm)
  have hJ : NullMeasurableSet {x | r.J x = k} P := hk.given.2.1.nullMeasurableSet_preimage (measurableSet_singleton k)
  have e1 : (Hit r r' v.1 a ∩ r'.Z ⁻¹' B : Set Ω) =ᵐ[P] r'.Z ⁻¹' (B ∩ H) := by
    filter_upwards [hH] with x hx
    exact propext ⟨fun h => ⟨h.2, hx.2 h.1⟩, fun h => ⟨hx.1 h.2, h.1⟩⟩
  have e2 : (Gd r' v.1 ∩ r'.Z ⁻¹' (B ∩ H) : Set Ω) =ᵐ[P] r'.Z ⁻¹' (B ∩ H) := by
    filter_upwards [hH] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨(hx.1 h.2).1, h⟩⟩
  have e3 : ((Gd r' v.1 ∩ r'.Z ⁻¹' (B ∩ H)) ∩ {x | r.J x = k} : Set Ω) =ᵐ[P]
      (r'.Z ⁻¹' (B ∩ H) ∩ {x | r.J x = k} : Set Ω) := e2.inter (ae_eq_refl _)
  have h1 := hk.half v hv k (B ∩ H) (hB.inter hHm)
  rw [setLIntegral_congr e2, setLIntegral_congr e3] at h1
  rw [setLIntegral_congr e1, setLIntegral_congr e1]
  have hJr : NullMeasurableSet {x | r.J x = k} (P.restrict (r'.Z ⁻¹' (B ∩ H))) :=
    hJ.mono_ac Measure.restrict_le_self.absolutelyContinuous
  unfold half
  rw [lintegral_indicator₀ hJr, Measure.restrict_restrict₀ hJr, inter_comm {x | r.J x = k}, h1]
  refine lintegral_congr_ae ((ae_restrict_iff'₀ hA).2 ?_)
  filter_upwards [hH, hS.on] with x hx hon hxA
  exact hon v hv (hx.1 hxA.2)

/-- **Finite lower limits.** -/
theorem liminf_fin [IsProbabilityMeasure P] (hT : TiltDown) (hs : d.samples P r.h r.γ) (hpos : ∀ᵐ x ∂P, x ∈ r.positive)
    (hrr : Ext P r r) (hc : 𝒱.Countable) (hz : ∀ v ∈ 𝒱, ∀ l, d.z l ∈ Flat v.1) {M : ℕ → ℕ}
    (r' : ∀ j, SurveyRun d (M j) Ω) (hE : ∀ j, Ext P r (r' j)) {k a : Charges m}
    (K : ∀ m' : ℕ, SurveyRun d m' Ω → Reports n → Measure (Charges m))
    (N : ∀ m' : ℕ, SurveyRun d m' Ω → Reports n → Charges m → Fld d.b.U)
    (S : ∀ m' : ℕ, SurveyRun d m' Ω → Reports n → ℝ≥0∞)
    (hk : ∀ (m' : ℕ) (q : SurveyRun d m' Ω), Ext P r q → Kern P r q 𝒱 (K m' q) (N m' q))
    (hS : ∀ (m' : ℕ) (q : SurveyRun d m' Ω), Ext P r q → Wgt P r q 𝒱 (K m' q) (N m' q) k a (S m' q)) :
    ∀ᵐ x ∂P, liminf (fun j => S _ (r' j) ((r' j).Z x)) atTop ≠ ⊤ := by
  have hh : AEMeasurable r.h P := hs.2.2.2.2.2.1.1
  have hJ : AEMeasurable r.J P := (hk _ r hrr).given.2.1
  have hZ : AEMeasurable r.Z P := (hk _ r hrr).given.1
  have hT' := fun j => hT P r 𝒱 a (half r k) (fun {m'} q => S m' q) hs hpos hc hz
    (fun v _ => aemeasurable_half hh hJ v)
    (fun {m'} q hq => ⟨(hS m' q hq).meas, fun v hv B hB => wgt_hit (hk m' q hq) (hS m' q hq) hv hB, (hS m' q hq).off⟩)
    r (r' j) hrr (hE j) (hE j).pre
  have hSm : ∀ j, AEMeasurable (fun x => S _ (r' j) ((r' j).Z x)) P := fun j =>
    (hS _ _ (hE j)).meas.comp_aemeasurable (hk _ _ (hE j)).given.1
  have h1 : ∀ i : ℕ, ∀ᵐ x ∂P, r.Z x ∈ {z | S _ r z ≤ i} →
      liminf (fun j => S _ (r' j) ((r' j).Z x)) atTop ≠ ⊤ := fun i => by
    have hB : MeasurableSet {z | S _ r z ≤ i} := (hS _ r hrr).meas measurableSet_Iic
    have hA : NullMeasurableSet (r.Z ⁻¹' {z | S _ r z ≤ i}) P := hZ.nullMeasurableSet_preimage hB
    refine (ae_restrict_iff'₀ hA).1 ?_
    have h2 : ∫⁻ x in r.Z ⁻¹' {z | S _ r z ≤ i}, S _ r (r.Z x) ∂P ≤ i := by
      refine (lintegral_mono_ae ((ae_restrict_iff'₀ hA).2 (ae_of_all _ fun x hx => hx))).trans ?_
      rw [lintegral_const]
      exact mul_le_of_le_one_right' (by rw [Measure.restrict_apply_univ]; exact prob_le_one)
    have h3 : ∫⁻ x in r.Z ⁻¹' {z | S _ r z ≤ i}, liminf (fun j => S _ (r' j) ((r' j).Z x)) atTop ∂P ≤ i := by
      refine (lintegral_liminf_le' fun j => (hSm j).restrict).trans ?_
      refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      obtain ⟨j, hj⟩ := hb.exists
      exact (hj.trans (hT' j _ hB)).trans h2
    have h4 : AEMeasurable (fun x => liminf (fun j => S _ (r' j) ((r' j).Z x)) atTop)
        (P.restrict (r.Z ⁻¹' {z | S _ r z ≤ i})) := by
      refine AEMeasurable.restrict ⟨fun x => liminf (fun j => (hSm j).mk _ x) atTop,
        Measurable.liminf fun j => (hSm j).measurable_mk, ?_⟩
      filter_upwards [ae_all_iff.2 fun j => (hSm j).ae_eq_mk] with x hx
      exact congrArg (fun f : ℕ → ℝ≥0∞ => liminf f atTop) (funext hx)
    exact (ae_lt_top' h4 (h3.trans_lt (ENNReal.natCast_lt_top i)).ne).mono fun x hx => hx.ne
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨i, hi⟩ := ENNReal.exists_nat_gt ((hS _ r hrr).top (r.Z x))
  exact hx i hi.le

end IGBlueprint.Lib.N30_3FinLi
