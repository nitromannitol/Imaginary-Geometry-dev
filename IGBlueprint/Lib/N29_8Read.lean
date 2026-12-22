import IGBlueprint.Lib.N29_8Path
import IGBlueprint.Lib.N29_8TestDefs
import IGBlueprint.Lib.N29_4Observation
import IGBlueprint.Lib.N29_4ObservedDeriv
import IGBlueprint.Lib.N29_4ObservedMark
import IGBlueprint.Lib.N25_1ZeroOnly

/-! At a fixed time the surviving conditional character of a half path is, up to
a null set, a function of the path up to that time. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_8
open IGBlueprint InteractingSLE QuantumZipper IGBlueprint.Lib.N29_4

/-- Dyadic rounding of a complex number. -/
def dy (n : ℕ) (z : ℂ) : ℂ :=
  ⟨(⌊z.re*2^n⌋ : ℝ)/2^n, (⌊z.im*2^n⌋ : ℝ)/2^n⟩

theorem dy_tendsto (z : ℂ) : Tendsto (fun n => dy n z) atTop (𝓝 z) := by
  have h (x : ℝ) : Tendsto (fun n : ℕ => (⌊x*2^n⌋ : ℝ)/2^n) atTop (𝓝 x) := by
    have h2 : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hl : Tendsto (fun n : ℕ => x - ((2 : ℝ)^n)⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have hp : (0 : ℝ) < 2^n := by positivity
      rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
      exact (Int.sub_one_lt_floor _).le
    · have hp : (0 : ℝ) < 2^n := by positivity
      rw [div_le_iff₀ hp]
      exact Int.floor_le _
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (h z.re)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (h z.im)
  have h3 := h1.add (h2.mul_const I)
  rw [re_add_im] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, dy, mk_eq_add_mul_I]

/-- A limit along dyadic points of a function measurable at each point is jointly
measurable. -/
theorem measurable_dyadic_lim {α : Type*} [MeasurableSpace α] {P : α → ℂ → ℝ}
    (hP : ∀ z, Measurable fun x => P x z) :
    Measurable fun p : α × ℂ => limUnder atTop fun n => P p.1 (dy n p.2) := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  have hf : Measurable fun q : α × (ℤ × ℤ) =>
      P q.1 ⟨(q.2.1 : ℝ)/2^n, (q.2.2 : ℝ)/2^n⟩ :=
    measurable_from_prod_countable_left fun k => hP ⟨(k.1 : ℝ)/2^n, (k.2 : ℝ)/2^n⟩
  have hk : Measurable fun p : α × ℂ => (p.1, (⌊p.2.re*2^n⌋, ⌊p.2.im*2^n⌋)) :=
    measurable_fst.prodMk (((measurable_re.comp measurable_snd).mul_const _).floor.prodMk
      ((measurable_im.comp measurable_snd).mul_const _).floor)
  exact hf.comp hk

/-- The argument branch read from the derivatives of the observed maps. -/
def obsArg (a : HalfPath) (s : ℝ≥0) (z : ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => ∑ k ∈ Finset.range (n+1),
    (observedDeriv a (s*(((k+1 : ℕ) : ℝ≥0)/((n+1 : ℕ) : ℝ≥0))) z /
      observedDeriv a (s*((k : ℝ≥0)/((n+1 : ℕ) : ℝ≥0))) z).arg)

/-- The driver read from the observed maps and capacities. -/
def obsDrive (a : HalfPath) (s : ℝ≥0) : ℝ :=
  if s = 0 then 0 else
    limUnder atTop (fun j : ℕ => limUnder atTop (fun n : ℕ =>
      (observedMap a s (((j : ℂ)+1)*I) -
        2*(((observedCapacity a s) - observedCapacity a (s*(1-((n : ℝ≥0)+2)⁻¹)) : ℝ) : ℂ)/
          (observedMap a s (((j : ℂ)+1)*I) -
            observedMap a (s*(1-((n : ℝ≥0)+2)⁻¹)) (((j : ℂ)+1)*I))).re))

def obsWeighted (a : HalfPath) (w : Word) (side : Side) (s : ℝ≥0) (z : ℂ) : ℝ :=
  let l := w.atSide side
  ∑ i : Fin l.length, (l.get i).2 * (z - observedMark a side s (l.get i).1).arg

def obsPoint (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (s : ℝ≥0) (z : ℂ) : ℝ :=
  let y := observedMap a s z
  b - (Real.sqrt q)⁻¹ * (2*(y-obsDrive a s).arg +
    (obsWeighted a w .left s y + obsWeighted a w .right s y)) - chi q * obsArg a s z

section Measurability
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}

theorem measurable_obsArg (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (s : ℝ≥0) (z : ℂ) :
    Measurable[F s] fun x => obsArg (X x) s z := by
  letI : MeasurableSpace Ω := F s
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
  refine (Finset.measurable_sum _ fun k hk => ?_).stronglyMeasurable
  have hle : ∀ j ≤ n+1, s*((j : ℝ≥0)/((n+1 : ℕ) : ℝ≥0)) ≤ s := fun j hj =>
    mul_le_of_le_one_right zero_le (div_le_one_of_le₀ (by exact_mod_cast hj) zero_le)
  have hk' := Finset.mem_range.1 hk
  exact measurable_arg.comp
    (((measurable_observedDeriv (mΩ := mΩ) hA _ z).mono (F.mono (hle (k+1) (by omega))) le_rfl).div
      ((measurable_observedDeriv (mΩ := mΩ) hA _ z).mono (F.mono (hle k (by omega))) le_rfl))

theorem measurable_obsDrive (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (s : ℝ≥0) :
    Measurable[F s] fun x => obsDrive (X x) s := by
  letI : MeasurableSpace Ω := F s
  unfold obsDrive
  split_ifs
  · exact measurable_const
  have hle : ∀ n : ℕ, s*(1-((n : ℝ≥0)+2)⁻¹) ≤ s := fun n =>
    mul_le_of_le_one_right zero_le tsub_le_self
  refine (StronglyMeasurable.limUnder (l := atTop) fun j => ?_).measurable
  refine StronglyMeasurable.limUnder (l := atTop) fun n => ?_
  refine Measurable.stronglyMeasurable (measurable_re.comp ?_)
  have h1 := measurable_observedMap (mΩ := mΩ) hA s (((j : ℂ)+1)*I)
  have h2 := (measurable_observedMap (mΩ := mΩ) hA (s*(1-((n : ℝ≥0)+2)⁻¹))
    (((j : ℂ)+1)*I)).mono (F.mono (hle n)) le_rfl
  have h3 := measurable_observedCapacity (mΩ := mΩ) hA s
  have h4 := (measurable_observedCapacity (mΩ := mΩ) hA
    (s*(1-((n : ℝ≥0)+2)⁻¹))).mono (F.mono (hle n)) le_rfl
  exact h1.sub (((measurable_ofReal.comp (h3.sub h4)).const_mul 2).div (h1.sub h2))

theorem measurable_obsPoint (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (q : ℝ) (w : Word) (b : ℝ) (s : ℝ≥0) (z : ℂ) :
    Measurable[F s] fun x => obsPoint (X x) q w b s z := by
  letI : MeasurableSpace Ω := F s
  have hg : Measurable fun x => observedMap (X x) s z := measurable_observedMap (mΩ := mΩ) hA s z
  have hW (side : Side) : Measurable fun x =>
      obsWeighted (X x) w side s (observedMap (X x) s z) := by
    unfold obsWeighted
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
    exact measurable_arg.comp
      (hg.sub (measurable_ofReal.comp (measurable_observedMark (mΩ := mΩ) hA side s _)))
  have hD : Measurable fun x => (observedMap (X x) s z - (obsDrive (X x) s : ℂ)).arg :=
    measurable_arg.comp (hg.sub (measurable_ofReal.comp (measurable_obsDrive (mΩ := mΩ) hA s)))
  exact (measurable_const.sub (((hD.const_mul 2).add ((hW .left).add (hW .right))).const_mul _)).sub
    ((measurable_obsArg (mΩ := mΩ) hA s z).const_mul _)

end Measurability

theorem obsArg_eq {a : HalfPath} (ha : a.valid) {V : ℝ≥0 → ℝ} (hd : a.driven V)
    {s : ℝ≥0} {z : ℂ} (hz : z ∈ a.exterior s) : obsArg a s z = a.argDeriv s z := by
  obtain ⟨w, hw, hw0, _, hK⟩ := local_driver ha hd s
  have h := arg_sum ha hw hw0 s hK hz
  refine (h.congr fun n => Finset.sum_congr rfl fun k hk => ?_).limUnder_eq
  have hle : ∀ j ≤ n+1, s*((j : ℝ≥0)/((n+1 : ℕ) : ℝ≥0)) ≤ s := fun j hj =>
    mul_le_of_le_one_right zero_le (div_le_one_of_le₀ (by exact_mod_cast hj) zero_le)
  have hk' := Finset.mem_range.1 hk
  rw [observedDeriv_eq ha _ (exterior_antitone ha (hle (k+1) (by omega)) hz),
    observedDeriv_eq ha _ (exterior_antitone ha (hle k (by omega)) hz)]

theorem obsDrive_eq {a : HalfPath} (ha : a.valid) (hi : Function.Injective a.η)
    {V : ℝ≥0 → ℝ} (hd : a.driven V) (s : ℝ≥0) : obsDrive a s = V s := by
  unfold obsDrive
  split_ifs with h0
  · rw [h0]
    exact hd.1.symm
  have hs0 : 0 < s := pos_iff_ne_zero.2 h0
  have hm : StrictMono a.cap := ((n29_3 a ha).2.2.2.2.2.2.2 hi).1
  obtain ⟨w, hw, hw0, hVw, hK⟩ := local_driver ha hd s
  obtain ⟨R, hR⟩ := (prefix_hull ha s).2.1.subset_closedBall (0 : ℂ)
  have hev : ∀ᶠ j : ℕ in atTop, ((j : ℂ)+1)*I ∈ a.exterior s := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop R] with j hj
    rw [exterior_eq_fill ha]
    have him : (((j : ℂ)+1)*I).im = (j : ℝ)+1 := by simp
    refine ⟨?_, fun hc => ?_⟩
    · change 0 < (((j : ℂ)+1)*I).im
      rw [him]
      positivity
    · have h1 := mem_closedBall_zero_iff.1 (hR hc)
      have h2 := (abs_im_le_norm (((j : ℂ)+1)*I)).trans h1
      rw [him, abs_of_nonneg (by positivity)] at h2
      linarith
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [hev] with j hj
  rw [hVw s le_rfl]
  have h := driver_limit ha hm hw hw0 hs0 hK hj
  refine (Tendsto.limUnder_eq (h.congr fun n => ?_)).symm
  have hle : s*(1-((n : ℝ≥0)+2)⁻¹) ≤ s := mul_le_of_le_one_right zero_le tsub_le_self
  rw [observedMap_eq ha s hj, observedMap_eq ha _ (exterior_antitone ha hle hj),
    observedCapacity_eq ha, observedCapacity_eq ha]

theorem obsPoint_eq {a : HalfPath} (ha : a.valid) (hi : Function.Injective a.η)
    {V : ℝ≥0 → ℝ} (hd : a.driven V) (q : ℝ) (w : Word)
    (hm : ∀ s : Side, ∀ i : Fin (w.atSide s).length, 0 ≤ s.sign*((w.atSide s).get i).1)
    (b : ℝ) {s : ℝ≥0} {z : ℂ} (hz : z ∈ a.exterior s) :
    obsPoint a q w b s z = a.forceMean q w b s (V s) 0 z := by
  have hW (side : Side) (y : ℂ) : obsWeighted a w side s y = a.weightedArgs w side s y := by
    unfold obsWeighted HalfPath.weightedArgs
    exact Finset.sum_congr rfl fun i _ => by rw [observedMark_eq ha side s (hm side i)]
  unfold obsPoint HalfPath.forceMean
  simp only [observedMap_eq ha s hz, hW, obsDrive_eq ha hi hd, obsArg_eq ha hd hz, zero_mul,
    add_zero]

/-- The tested mean read at dyadic points. -/
def obsMean (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (s : ℝ≥0) (φ : HTest) : ℝ :=
  ∫ z, (limUnder atTop fun n => obsPoint a q w b s (dy n z)) * φ z

theorem obsMean_eq {a : HalfPath} (ha : a.valid) (hi : Function.Injective a.η)
    {V : ℝ≥0 → ℝ} (hd : a.driven V) (q : ℝ) (w : Word)
    (hm : ∀ s : Side, ∀ i : Fin (w.atSide s).length, 0 ≤ s.sign*((w.atSide s).get i).1)
    (b : ℝ) {s : ℝ≥0} {φ : HTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ a.exterior s) :
    obsMean a q w b s φ = ∫ z, a.forceMean q w b s (V s) 0 z * φ z := by
  obtain ⟨v, hv, hv0, hVv, hK⟩ := local_driver ha hd s
  have hc : ContinuousOn (fun z => a.forceMean q w b s (V s) 0 z) (a.exterior s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := (force_continuous ha hv hv0 s hK q w hm b).comp
      (Continuous.prodMk (continuous_const (y := (⟨s, le_refl s⟩ : Iic s)))
        (continuous_id (X := a.exterior s)))
    refine h.congr fun z => ?_
    change a.forceMean q w b s (v (a.cap s)) 0 z.1 = a.forceMean q w b s (V s) 0 z.1
    rw [hVv s le_rfl]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  swap
  · simp [image_eq_zero_of_notMem_tsupport hz]
  have hzs := hφ hz
  have ho := exterior_open ha s
  have hT : Tendsto (fun n => dy n z) atTop (𝓝 z) := dy_tendsto z
  have h := ((hc.continuousAt (ho.mem_nhds hzs)).tendsto.comp hT)
  have h' : Tendsto (fun n => obsPoint a q w b s (dy n z)) atTop
      (𝓝 (a.forceMean q w b s (V s) 0 z)) := by
    refine h.congr' ?_
    filter_upwards [hT.eventually (ho.mem_nhds hzs)] with n hn
    exact (obsPoint_eq ha hi hd q w hm b hn).symm
  exact congrArg (· * φ z) h'.limUnder_eq

theorem measurable_obsMean {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {X : Ω → HalfPath} (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (q : ℝ) (w : Word) (b : ℝ) (s : ℝ≥0) (φ : HTest) :
    Measurable[F s] fun x => obsMean (X x) q w b s φ := by
  letI : MeasurableSpace Ω := F s
  have h := measurable_dyadic_lim (P := fun x z => obsPoint (X x) q w b s z)
    (fun z => measurable_obsPoint (mΩ := mΩ) hA q w b s z)
  have hm : Measurable fun p : Ω × ℂ =>
      (limUnder atTop fun n => obsPoint (X p.1) q w b s (dy n p.2)) * φ p.2 :=
    h.mul (φ.continuous.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Finite Dirichlet energy of the positive and negative parts of a test. -/
theorem green_tendsto {V : ℕ → Set ℂ} (hVo : ∀ n, IsOpen (V n)) (hVm : Monotone V)
    (hVH : (⋃ n, V n) ⊆ H) (φ : HTest) :
    Tendsto (fun n => greenCov (V n) φ φ) atTop (𝓝 (greenCov (⋃ n, V n) φ φ)) := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
  have hb (σ : ℂ → ℝ) (hσ : σ = (fun z => φ z) ∨ σ = fun z => -φ z) :
      K3.BddDens (fun z => ENNReal.ofReal (σ z)) (ENNReal.ofReal C) R := by
    refine ⟨?_, ENNReal.ofReal_lt_top, fun z => ENNReal.ofReal_le_ofReal ?_, fun z hz => ?_⟩
    · refine ENNReal.measurable_ofReal.comp ?_
      rcases hσ with rfl | rfl
      · exact φ.continuous.measurable
      · exact φ.continuous.measurable.neg
    · have h := hC z
      rw [Real.norm_eq_abs, abs_le] at h
      rcases hσ with rfl | rfl
      · exact h.2
      · dsimp only
        linarith [h.1]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hR h)
      rcases hσ with rfl | rfl <;> simp [h0]
  have hU : IsOpen (⋃ n, V n) := isOpen_iUnion hVo
  have hfin {g : ℂ → ℝ≥0∞} {M : ℝ≥0∞} {S : ℝ} (hg : K3.BddDens g M S) :
      dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (volume.withDensity g) < ⊤ :=
    K3.dualNormSq_lt_top_of_subset_H (W := fun _ => 0) continuous_const rfl hU hVH hg
  have hp := hb _ (Or.inl rfl)
  have hn := hb _ (Or.inr rfl)
  have hsum {g k : ℂ → ℝ≥0∞} {M N : ℝ≥0∞} {S T : ℝ} (hg : K3.BddDens g M S)
      (hk : K3.BddDens k N T) : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n))
        (volume.withDensity g + volume.withDensity k) < ⊤ := by
    rw [← withDensity_add_left hg.meas]
    exact hfin (hg.add hk)
  exact Lib.N25_1.tendsto_zeroGFFTestCov_iUnion_of_adm hVo hVm (hfin hp) (hfin hn) (hfin hp)
    (hfin hn) (hsum hp hp) (hsum hp hn) (hsum hn hp) (hsum hn hn)

/-- The Green variance of the surviving domain at a fixed time, up to null sets. -/
theorem known_variance {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hv : ∀ᵐ x ∂Q, (X x).valid) (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (s : ℝ≥0) (φ : HTest) :
    ∃ v : Ω → ℝ, Measurable[F s] v ∧ ∀ᵐ x ∂Q, v x = greenCov ((X x).exterior s) φ φ := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ × ℚ)
  let c : ℕ → ℂ := fun k => ⟨((e k).1 : ℝ), ((e k).2.1 : ℝ)⟩
  let r : ℕ → ℝ := fun k => ((e k).2.2 : ℝ)
  have hk (k : ℕ) := known_compact_survival hv hA s (isCompact_closedBall (c k) (r k))
  choose B hB hBe using hk
  let pat : ∀ n : ℕ, Ω → Fin n → Bool := fun n x k => decide (x ∈ B k)
  let U : ∀ n : ℕ, (Fin n → Bool) → Set ℂ := fun n σ =>
    ⋃ k : Fin n, ⋃ (_ : σ k = true), ball (c k) (r k)
  let vn : ℕ → Ω → ℝ := fun n x => greenCov (U n (pat n x)) φ φ
  refine ⟨fun x => limUnder atTop (fun n => vn n x), ?_, ?_⟩
  · letI : MeasurableSpace Ω := F s
    refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
    have hp : Measurable (pat n) := by
      refine measurable_pi_iff.2 fun k => ?_
      refine measurable_to_countable' fun t => ?_
      cases t
      · have h : (fun x => decide (x ∈ B k)) ⁻¹' {false} = (B k)ᶜ := by
          ext x
          simp
        change MeasurableSet ((fun x => decide (x ∈ B k)) ⁻¹' {false})
        rw [h]
        exact (hB k).compl
      · have h : (fun x => decide (x ∈ B k)) ⁻¹' {true} = B k := by
          ext x
          simp
        change MeasurableSet ((fun x => decide (x ∈ B k)) ⁻¹' {true})
        rw [h]
        exact hB k
    exact ((measurable_of_finite fun σ => greenCov (U n σ) φ φ).comp hp).stronglyMeasurable
  · filter_upwards [hv, ae_all_iff.2 hBe] with x hx hxB
    have ho := exterior_open hx s
    have hVo : ∀ n, IsOpen (U n (pat n x)) := fun n =>
      isOpen_iUnion fun k => isOpen_iUnion fun _ => isOpen_ball
    have hmem (n : ℕ) (z : ℂ) : z ∈ U n (pat n x) ↔
        ∃ k < n, x ∈ B k ∧ z ∈ ball (c k) (r k) := by
      simp only [U, pat, mem_iUnion, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, hz⟩
        exact ⟨k, k.2, hk, hz⟩
      · rintro ⟨k, hkn, hk, hz⟩
        exact ⟨⟨k, hkn⟩, hk, hz⟩
    have hVm : Monotone fun n => U n (pat n x) := by
      intro a b hab z hz
      obtain ⟨k, hka, h⟩ := (hmem a z).1 hz
      exact (hmem b z).2 ⟨k, hka.trans_le hab, h⟩
    have hun : (⋃ n, U n (pat n x)) = (X x).exterior s := by
      ext z
      rw [mem_iUnion]
      constructor
      · rintro ⟨n, hz⟩
        obtain ⟨k, _, hk, hz⟩ := (hmem n z).1 hz
        exact (hxB k).2 hk (ball_subset_closedBall hz)
      · intro hz
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho z hz
        obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show ε/4 < ε/3 by linarith)
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
        obtain ⟨k, hk⟩ := he (p, q, ρ)
        have hck : c k = ⟨(p : ℝ), (q : ℝ)⟩ := by simp only [c, hk]
        have hrk : r k = (ρ : ℝ) := by simp only [r, hk]
        have hd : dist z (c k) < ε/4 := by
          rw [dist_eq_norm, hck]
          refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
          rw [sub_re, sub_im]
          have h1 : |z.re - p| < ε/8 := abs_lt.2 ⟨by linarith, by linarith⟩
          have h2 : |z.im - q| < ε/8 := abs_lt.2 ⟨by linarith, by linarith⟩
          exact (add_lt_add h1 h2).trans_le (by linarith)
        have hcl : closedBall (c k) (r k) ⊆ (X x).exterior s := by
          intro y hy
          refine hsub (mem_ball.2 ?_)
          have h1 := mem_closedBall.1 hy
          have h2 := dist_triangle y (c k) z
          rw [dist_comm (c k) z] at h2
          rw [hrk] at h1
          linarith
        refine ⟨k+1, (hmem (k+1) z).2 ⟨k, k.lt_succ_self, (hxB k).1 hcl, mem_ball.2 ?_⟩⟩
        rw [hrk]
        exact hd.trans hρ1
    have hH : (⋃ n, U n (pat n x)) ⊆ H := by
      rw [hun]
      exact sdiff_subset
    have h := green_tendsto hVo hVm hH φ
    rw [hun] at h
    exact h.limUnder_eq

/-- The surviving conditional character at a fixed time. -/
def value (a : HalfPath) (V : ℝ≥0 → ℝ) (q : ℝ) (w : Word) (b : ℝ) (φ : HTest) (s : ℝ≥0) : ℂ :=
  if tsupport (φ : ℂ → ℝ) ⊆ a.exterior s then
    charGaussian (∫ z, a.forceMean q w b s (V s) 0 z * φ z) (greenCov (a.exterior s) φ φ)
  else 0

theorem known_value {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {W : Ω → ℝ≥0 → ℝ}
    (hg : ∀ᵐ x ∂Q, (X x).valid ∧ Function.Injective (X x).η ∧ (X x).driven (W x))
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (q : ℝ) (w : Word)
    (hm : ∀ s : Side, ∀ i : Fin (w.atSide s).length, 0 ≤ s.sign*((w.atSide s).get i).1)
    (b : ℝ) (φ : HTest) (s : ℝ≥0) :
    ∃ Z : Ω → ℂ, Measurable[F s] Z ∧ ∀ᵐ x ∂Q, Z x = value (X x) (W x) q w b φ s := by
  have hv : ∀ᵐ x ∂Q, (X x).valid := hg.mono fun x h => h.1
  obtain ⟨B, hB, hBe⟩ := known_compact_survival hv hA s φ.hasCompactSupport
  obtain ⟨v, hvm, hve⟩ := known_variance hv hA s φ
  refine ⟨B.indicator fun x => charGaussian (obsMean (X x) q w b s φ) (v x), ?_, ?_⟩
  · letI : MeasurableSpace Ω := F s
    refine Measurable.indicator ?_ hB
    have h1 : Measurable fun x => obsMean (X x) q w b s φ := measurable_obsMean (mΩ := mΩ) hA q w b s φ
    unfold charGaussian
    exact Complex.measurable_exp.comp
      (((measurable_ofReal.comp h1).const_mul I).sub ((measurable_ofReal.comp hvm).div_const 2))
  · filter_upwards [hg, hBe, hve] with x hx hxB hxv
    unfold value
    by_cases h : tsupport (φ : ℂ → ℝ) ⊆ (X x).exterior s
    · rw [indicator_of_mem (hxB.1 h), if_pos h, hxv,
        obsMean_eq hx.1 hx.2.1 hx.2.2 q w hm b h]
    · rw [indicator_of_notMem (fun hc => h (hxB.2 hc)), if_neg h]

end IGBlueprint.Lib.N29_8
end
