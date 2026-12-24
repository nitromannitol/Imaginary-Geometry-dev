import IGBlueprint.Lib.PrintedIV1_1UniqueDefs
import IGBlueprint.Lib.PrintedP1IntegerMain
import IGBlueprint.Lib.PrintedP1IntegerTest
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N22_1FinCap
import IGBlueprint.Lib.N21_2FinCondA
import IGBlueprint.Lib.N26_1FinIndex

/-!
# Imaginary Geometry IV, Theorem 1.1 in a domain: the law of the lift

The prescribed exit law is a mixture over the integer lift of the path. The integer is a
function of the path up to the stopping time and of the field, and given the path and the
integer the field is Gaussian with the grounded mean of that lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1
  IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper

variable {U : Window}

/-! ### The ray and its lifts -/

theorem fracTurn_fracTurn (u : ℝ) : fracTurn (fracTurn u) = fracTurn u := by
  have h : cis (fracTurn u) = cis u := by
    unfold fracTurn cis
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp (u * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at this
    exact this
  change (cis (fracTurn u)).arg = (cis u).arg
  rw [h]

theorem noLift_angle (a : PlaneRay) (t : ℝ) : (a.noLift t).U t = fracTurn (a.U t) := by
  show fracTurn (a.U t) + (a.U (min t t) - a.U t) = _
  rw [min_self, sub_self, add_zero]

theorem noLift_lift (a : PlaneRay) (t : ℝ) (n : ℤ) :
    (liftRay (a.noLift t) n).noLift t = a.noLift t := by
  have h1 : fracTurn ((liftRay (a.noLift t) n).U t) = fracTurn (a.U t) := by
    rw [liftRay_frac, noLift_angle, fracTurn_fracTurn]
  change (⟨fun s => fracTurn ((liftRay (a.noLift t) n).U t)
        + ((liftRay (a.noLift t) n).U (min s t) - (liftRay (a.noLift t) n).U t),
      (liftRay (a.noLift t) n).X ∘ min t, (liftRay (a.noLift t) n).η ∘ min t⟩ : PlaneRay)
    = ⟨fun s => fracTurn (a.U t) + (a.U (min s t) - a.U t), a.X ∘ min t, a.η ∘ min t⟩
  rw [h1]
  congr 1
  · funext s
    show fracTurn (a.U t)
        + ((fracTurn (a.U t) + (a.U (min (min s t) t) - a.U t) + (n : ℝ) * fullTurn)
          - (fracTurn (a.U t) + (a.U (min t t) - a.U t) + (n : ℝ) * fullTurn))
      = fracTurn (a.U t) + (a.U (min s t) - a.U t)
    rw [min_assoc, min_self]
    ring
  · funext s
    show a.X (min t (min t s)) = a.X (min t s)
    rw [← min_assoc, min_self]
  · funext s
    show a.η (min t (min t s)) = a.η (min t s)
    rw [← min_assoc, min_self]

theorem index_noLift (a : PlaneRay) (t : ℝ) : (a.noLift t).index t = 0 := by
  rw [turnIndex_eq]
  unfold turnIndex
  rw [noLift_angle, fracTurn_fracTurn, sub_self, zero_div, zero_add]
  norm_num

theorem trace_noLift (a : PlaneRay) (t : ℝ) : (a.noLift t).trace t = a.trace t := by
  show insert (0 : ℂ) ((a.η ∘ min t) '' Iic t) = insert 0 (a.η '' Iic t)
  congr 1
  refine image_congr fun s hs => ?_
  show a.η (min t s) = a.η s
  rw [min_eq_right (mem_Iic.1 hs)]

theorem trace_lift (a : PlaneRay) (t : ℝ) (n : ℤ) :
    (liftRay (a.noLift t) n).trace t = a.trace t :=
  trace_noLift a t

theorem lift_lift (e : PlaneRay) (i j : ℤ) : liftRay (liftRay e i) j = liftRay e (i + j) := by
  unfold liftRay
  congr 1
  funext s
  push_cast
  ring

theorem noLift_cont {e : PlaneRay} (he : e ∈ planeCont) (t : ℝ) : e.noLift t ∈ planeCont :=
  ⟨⟨continuous_const.add ((he.1.1.comp (continuous_id.min continuous_const)).sub
      continuous_const), he.1.2.comp (continuous_const.min continuous_id)⟩,
    he.2.comp (continuous_const.min continuous_id)⟩

theorem planeContinuous_of_mem {e : PlaneRay} (he : e ∈ planeCont) : planeContinuous e = e :=
  if_pos he

/-- The trace of an admissible ray stopped before the exit. -/
theorem trace_facts {p : Seed} {V : Window} {e : PlaneRay} {s : ℝ} (hV : exitWindow V U)
    (h : Adm p V e) (hs : s ≤ e.exitTime V) :
    IsCompact (e.trace s) ∧ IsConnected (e.trace s) ∧ (0 : ℂ) ∈ e.trace s ∧
      (∃ z ∈ e.trace s, z ≠ 0) ∧ e.trace s ⊆ points U ∧ (points U \ e.trace s).Nonempty := by
  have hP := h.pit hs
  have e1 : (e.outside s)ᶜ = e.trace s := compl_compl _
  have hK : IsCompact (e.trace s) := h.compact_trace s
  have hc : IsConnected (e.trace s) := e1 ▸ hP.conn
  have h0 : (0 : ℂ) ∈ e.trace s := e1 ▸ hP.zero
  have hz : ∃ z ∈ e.trace s, z ≠ 0 := e1 ▸ hP.pt
  have hT : e.η '' Iic (e.exitTime V) ⊆ closure (points V) := by
    rw [← closure_Iio]
    refine (image_closure_subset_closure_image h.continuous_η).trans (closure_mono ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact h.1.2.1 u hu
  have hsub : e.trace s ⊆ points U := by
    refine insert_subset (hV.2.2.2 (subset_closure hV.1)) ?_
    exact ((image_mono (Iic_subset_Iic.2 hs)).trans hT).trans hV.2.2.2
  refine ⟨hK, hc, h0, hz, hsub, ?_⟩
  by_contra hh
  rw [not_nonempty_iff_eq_empty, diff_eq_empty] at hh
  have e2 : points U = e.trace s := hh.antisymm hsub
  have hcl : IsClopen (e.trace s) := ⟨hK.isClosed, e2 ▸ U.isOpen⟩
  have := hcl.eq_univ ⟨0, h0⟩
  exact noncompact_univ ℂ (this ▸ hK)

/-! ### The distance to the trace is read from the record -/

def rayDist (c : ℂ) (q : ℝ × PlaneRay) : ℝ :=
  min (dist c 0) (⨅ r : ℚ, dist c ((planeContinuous q.2).η (min (r : ℝ) q.1)))

theorem measurable_rayDist (c : ℂ) : Measurable (rayDist c) := by
  refine measurable_const.min (Measurable.iInf fun r => ?_)
  have h := (measurable_planeEval (R := fun q : ℝ × PlaneRay => planeContinuous q.2)
    (measurable_planeContinuous.comp measurable_snd) (fun q => planeContinuous_cont _)
    (s := fun q => min (r : ℝ) q.1) (measurable_const.min measurable_fst)).2.2
  exact measurable_const.dist h

theorem infDist_trace {e : PlaneRay} (hc : Continuous e.η) (t : ℝ) (c : ℂ) :
    Metric.infDist c (e.trace t)
      = min (dist c 0) (⨅ r : ℚ, dist c (e.η (min (r : ℝ) t))) := by
  set g : ℚ → ℂ := fun r => e.η (min (r : ℝ) t) with hg
  have hne : (range g).Nonempty := range_nonempty g
  have hne' : (e.η '' Iic t).Nonempty := nonempty_Iic.image _
  have h1 : Metric.infDist c (e.η '' Iic t) = ⨅ r, dist c (g r) := by
    have hsub : range g ⊆ e.η '' Iic t :=
      range_subset_iff.2 fun r => ⟨_, mem_Iic.2 (min_le_right _ _), rfl⟩
    have hcl : e.η '' Iic t ⊆ closure (range g) := by
      have hr : range g = (fun u => e.η (min u t)) '' range ((↑) : ℚ → ℝ) := by
        rw [← range_comp]
        rfl
      rw [hr]
      rintro _ ⟨u, hu, rfl⟩
      have hcont : Continuous fun u => e.η (min u t) :=
        hc.comp (continuous_id.min continuous_const)
      refine image_closure_subset_closure_image hcont ⟨u, Rat.denseRange_cast u, ?_⟩
      show e.η (min u t) = e.η u
      rw [min_eq_left (mem_Iic.1 hu)]
    have h2 : Metric.infDist c (e.η '' Iic t) = Metric.infDist c (range g) := by
      refine le_antisymm (Metric.infDist_le_infDist_of_subset hsub hne) ?_
      rw [← Metric.infDist_closure (s := range g)]
      exact Metric.infDist_le_infDist_of_subset hcl hne'
    rw [h2, Metric.infDist_eq_iInf, ← sInf_image' (s := range g) (f := fun y => dist c y),
      ← range_comp]
    rfl
  have h3 : Metric.infDist c (e.trace t) = min (dist c 0) (Metric.infDist c (e.η '' Iic t)) := by
    show Metric.infDist c (insert (0 : ℂ) (e.η '' Iic t)) = _
    rw [dist_edist]
    unfold Metric.infDist
    rw [insert_eq, Metric.infEDist_union, Metric.infEDist_singleton,
      ENNReal.toReal_min (edist_ne_top _ _) (Metric.infEDist_ne_top hne')]
  rw [h3, h1]

theorem read_meas {Ω H β : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace β]
    {P : Measure Ω} {F : Ω → H} (hF : AEMeasurable F P) {Φ : H → β} (hΦ : Measurable Φ) :
    Measurable[readSigma P F] (fun x => Φ (hF.mk F x)) := by
  intro B hB
  rw [IGBlueprint.Lib.N22_1Fin.mem_readSigma]
  refine ⟨(hΦ.comp hF.measurable_mk) hB, Φ ⁻¹' B, hΦ hB, ?_⟩
  filter_upwards [hF.ae_eq_mk] with x hx
  rw [hx]
  rfl

/-! ### From the law given the path and the integer to the Green kernel -/

theorem AnchAt.tv_zero {B : Set ℂ} (hB : AnchAt B) : greenCov B (0 : Test U) (0 : Test U) = 0 := by
  refine le_antisymm ?_ (hB.nonneg _)
  obtain ⟨C, rfl, hC, hne⟩ := hB
  have e : ∀ z, planeT (0 : Test U) z = 0 := fun _ => rfl
  refine gc_le (A := C) hC hne (φ := planeT (0 : Test U)) le_rfl fun f => ?_
  simp [e]

theorem green_of_pieces {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {J : Measure Ω} [IsProbabilityMeasure J] {F0 : Ω → H} (hF0 : AEMeasurable F0 J)
    {h : Ω → Fld U} {M : ℤ → Ω → Fld U} {w : ℤ → Ω → ℝ} {A : Ω → Set ℂ}
    (Hm : Mixed J (readSigma J F0) h M w A)
    (hM : ∀ n, AEMeasurable (M n) J ∧
      ∀ B : Set (Fld U), MeasurableSet B → Known J (readSigma J F0) (M n ⁻¹' B))
    {N : Ω → ℤ} (hN : Measurable N)
    (hlaw : ∀ (n : ℤ) (φ : Test U) (B : Set Ω), MeasurableSet[readSigma J F0] B →
      ∫ x in B ∩ N ⁻¹' {n}, cis (h x φ) ∂J =
        ∫ x in B, (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ) ∂J) :
    GreenGiven J (readSigma J (fun x => (F0 x, N x))) h (fun x => M (N x) x) A := by
  set G := readSigma J F0 with hGdef
  letI i1 : MeasurableSpace Ω := mΩ
  set G' := readSigma J (fun x => (F0 x, N x)) with hG'def
  letI i2 : MeasurableSpace Ω := mΩ
  have hle : G ≤ mΩ := Hm.le
  have hle' : G' ≤ mΩ := fun B hB => (IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hB).1
  have hGG' : G ≤ G' := by
    intro B hB
    obtain ⟨hBm, C, hC, hae⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hB
    exact IGBlueprint.Lib.N22_1Fin.mem_readSigma.2
      ⟨hBm, Prod.fst ⁻¹' C, measurable_fst hC, hae⟩
  have hNset (n : ℤ) : MeasurableSet[G'] (N ⁻¹' {n}) :=
    IGBlueprint.Lib.N22_1Fin.mem_readSigma.2
      ⟨hN (measurableSet_singleton n), Prod.snd ⁻¹' {n},
        measurable_snd (measurableSet_singleton n), Eventually.of_forall fun _ => Iff.rfl⟩
  have hN' : Measurable[G'] N := @measurable_to_countable' ℤ Ω _ _ G' N hNset
  refine ⟨?_, fun B hB => ?_, fun φ => ?_⟩
  · have hg : Measurable fun q : ℤ × Ω => (hM q.1).1.mk (M q.1) q.2 :=
      measurable_from_prod_countable_right fun n => (hM n).1.measurable_mk
    refine ⟨fun x => (hM (N x)).1.mk (M (N x)) x, hg.comp (hN.prodMk measurable_id), ?_⟩
    have he : ∀ᵐ x ∂J, ∀ n, M n x = (hM n).1.mk (M n) x :=
      ae_all_iff.2 fun n => (hM n).1.ae_eq_mk
    filter_upwards [he] with x hx
    exact hx (N x)
  · have hC := fun n => (hM n).2 B hB
    choose C hCm hCae using hC
    refine ⟨⋃ n, N ⁻¹' {n} ∩ C n,
      MeasurableSet.iUnion fun n => (hNset n).inter (hGG' _ (hCm n)), ?_⟩
    filter_upwards [ae_all_iff.2 hCae] with x hx
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro hxB
      exact ⟨N x, rfl, (hx _).1 hxB⟩
    · rintro ⟨n, rfl, hxC⟩
      exact (hx _).2 hxC
  · set f : Ω → ℂ := fun x => cis (h x φ) with hf
    set term : ℤ → Ω → ℂ := fun n x => charGaussian (M n x φ) (greenCov (A x) φ φ) with hterm
    have hfm : AEStronglyMeasurable f J :=
      continuous_cis'.comp_aestronglyMeasurable (Hm.meas φ).aestronglyMeasurable
    have hfint : Integrable f J :=
      Integrable.of_bound hfm 1 (Eventually.of_forall fun x => (norm_cis_one _).le)
    have htm (n : ℤ) : AEStronglyMeasurable[G] (term n) J := by
      have h1 : AEStronglyMeasurable[G] (fun x => cis (M n x φ)) J :=
        continuous_cis'.comp_aestronglyMeasurable (Hm.mean n φ)
      have h2 : AEStronglyMeasurable[G]
          (fun x => (Real.exp (-greenCov (A x) φ φ / 2) : ℂ)) J := by
        have hc : Continuous fun v : ℝ => (Real.exp (-v / 2) : ℂ) := by fun_prop
        exact hc.comp_aestronglyMeasurable (Hm.var_aesm φ)
      refine (h1.mul h2).congr (Eventually.of_forall fun x => ?_)
      exact (charGaussian_eq _ _).symm
    have htn : ∀ᵐ x ∂J, ∀ n, ‖term n x‖ ≤ 1 := by
      filter_upwards [Hm.anch] with x hA n
      show ‖charGaussian (M n x φ) (greenCov (A x) φ φ)‖ ≤ 1
      have h0 : 0 ≤ greenCov (A x) φ φ := hA.nonneg φ
      rw [charGaussian_eq, norm_mul, norm_cis_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith
    set g : Ω → ℂ := fun x => term (N x) x with hgdef
    have hgm : AEStronglyMeasurable[G'] g J := by
      have hκ : Measurable[G'] fun x => Equiv.intEquivNat (N x) :=
        (measurable_of_countable Equiv.intEquivNat).comp hN'
      have h1 := aesm_choose (mΩ := mΩ) hle' hκ (fun j => term (Equiv.intEquivNat.symm j))
        (fun j => (htm _).mono hGG')
      refine h1.congr (Eventually.of_forall fun x => ?_)
      simp only [Equiv.symm_apply_apply, g]
    have hgint : Integrable g J := by
      refine Integrable.of_bound (hgm.mono hle') 1 ?_
      filter_upwards [htn] with x hx
      exact hx (N x)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := J) (f := f) (g := g) hle' hfint
      (fun _ _ _ => hgint.integrableOn) (fun C hC _ => ?_) hgm).symm
    obtain ⟨hCm, C', hC', hae⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hC
    set B : ℤ → Set Ω := fun n => (fun x => hF0.mk F0 x) ⁻¹' ((fun y => (y, n)) ⁻¹' C') with hBdef
    have hB (n : ℤ) : MeasurableSet[G] (B n) :=
      read_meas hF0 measurable_id (measurable_prodMk_right hC')
    have hCB (n : ℤ) : (C ∩ N ⁻¹' {n} : Set Ω) =ᵐ[J] (B n ∩ N ⁻¹' {n} : Set Ω) := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [hae, hF0.ae_eq_mk] with x h1 h2
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, B]
      refine and_congr_left fun hn => ?_
      rw [h1, h2, hn]
    have hsplit (u : Ω → ℂ) (hu : Integrable u J) :
        ∫ x in C, u x ∂J = ∑' n, ∫ x in C ∩ N ⁻¹' {n}, u x ∂J := by
      have hU : C = ⋃ n, C ∩ N ⁻¹' {n} := by
        ext x
        simp
      conv_lhs => rw [hU]
      refine integral_iUnion (fun n => hCm.inter (hN (measurableSet_singleton n))) ?_
        hu.integrableOn
      intro i j hij
      refine Set.disjoint_left.2 fun x hi hj => hij ?_
      exact (mem_singleton_iff.1 hi.2).symm.trans (mem_singleton_iff.1 hj.2)
    rw [hsplit g hgint, hsplit f hfint]
    refine tsum_congr fun n => ?_
    rw [setIntegral_congr_set (hCB n), setIntegral_congr_set (hCB n), hlaw n φ (B n) (hB n)]
    have hBm : MeasurableSet (B n) := hle _ (hB n)
    have hNm : MeasurableSet (N ⁻¹' {n}) := hN (measurableSet_singleton n)
    set one : Ω → ℂ := (N ⁻¹' {n}).indicator fun _ => 1 with hone
    have honeint : Integrable one J := (integrable_const (1 : ℂ)).indicator hNm
    have hwm : AEStronglyMeasurable[G] (fun x => (w n x : ℂ)) J :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Hm.weight n).stronglyMeasurable.aestronglyMeasurable
    have hwle : ∀ᵐ x ∂J, ‖(w n x : ℂ)‖ ≤ 1 := by
      filter_upwards [Hm.sum] with x hx
      rw [Complex.norm_real, Real.norm_of_nonneg (hx.1 n)]
      exact le_hasSum hx.2 n fun m _ => hx.1 m
    have hwint : Integrable (fun x => (w n x : ℂ)) J :=
      Integrable.of_bound (hwm.mono hle) 1 hwle
    -- the chance of the integer given the path is its weight
    have hW : (fun x => (w n x : ℂ)) =ᵐ[J] J[one|G] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (μ := J) hle honeint
        (fun _ _ _ => hwint.integrableOn) (fun D hD _ => ?_) hwm
      have h0 := hlaw n 0 D hD
      have e1 : (∫ x in D ∩ N ⁻¹' {n}, cis (h x (0 : Test U)) ∂J)
          = ∫ x in D, one x ∂J := by
        rw [hone, setIntegral_indicator hNm]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show cis (h x 0) = 1
        rw [map_zero, cis_zero']
      have e2 : (∫ x in D, (w n x : ℂ) * charGaussian (M n x (0 : Test U))
          (greenCov (A x) (0 : Test U) (0 : Test U)) ∂J) = ∫ x in D, (w n x : ℂ) ∂J := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Hm.anch] with x hA
        rw [map_zero, hA.tv_zero, charGaussian_eq, cis_zero']
        simp
      rw [← e1, h0, e2]
    have hprod : Integrable (term n * one) J := by
      have he : term n * one = (N ⁻¹' {n}).indicator (term n) := by
        funext x
        by_cases hx : x ∈ N ⁻¹' {n}
        · simp [one, indicator_of_mem hx]
        · simp [one, indicator_of_notMem hx]
      rw [he]
      refine (Integrable.of_bound ((htm n).mono hle) 1 ?_).indicator hNm
      filter_upwards [htn] with x hx
      exact hx n
    have hpull : J[term n * one|G] =ᵐ[J] term n * J[one|G] :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (htm n)
        hprod honeint
    have e3 : (∫ x in B n ∩ N ⁻¹' {n}, g x ∂J) = ∫ x in B n, (term n * one) x ∂J := by
      have he : (∫ x in B n ∩ N ⁻¹' {n}, g x ∂J) = ∫ x in B n ∩ N ⁻¹' {n}, term n x ∂J := by
        refine setIntegral_congr_fun (hBm.inter hNm) fun x hx => ?_
        show term (N x) x = term n x
        rw [mem_singleton_iff.1 hx.2]
      rw [he, ← setIntegral_indicator hNm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ N ⁻¹' {n}
      · simp [one, indicator_of_mem hx]
      · simp [one, indicator_of_notMem hx]
    rw [e3, ← setIntegral_condExp hle hprod (hB n)]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hpull, hW] with x h1 h2
    rw [h1, Pi.mul_apply, ← h2, mul_comm]

/-! ### The law of the lift -/

theorem lift_law : LiftLawStmt := by
  intro p hp U m hU V hV J hJ τ hτ hle
  obtain ⟨hGFF, hadm, hpre⟩ := hJ
  have : IsProbabilityMeasure J := hGFF.1
  have hAdm : ∀ᵐ x ∂J, Adm p V x.1 := hadm
  have hcont : ∀ᵐ x ∂J, x.1 ∈ planeCont := hAdm.mono fun x h =>
    ⟨⟨h.continuous_U, h.continuous_η⟩, h.continuous_X⟩
  have hτm : AEMeasurable (fun x : ExitPair U => τ x.1) J :=
    hτ.1.comp_measurable measurable_fst
  set F0 : ExitPair U → ℝ × PlaneRay := fun x => (τ x.1, x.1.noLift (τ x.1)) with hF0d
  have hF0 : AEMeasurable F0 J := hτm.prodMk (aemeasurable_noLift measurable_fst hcont hτm)
  obtain ⟨M, w, hg, hmix⟩ := hpre τ hτ hle
  set A : ExitPair U → Set ℂ := fun x => points U \ x.1.trace (τ x.1) with hAd
  change MixtureGreen J (readSigma J F0) Prod.snd M w A at hmix
  have hfacts : ∀ᵐ x ∂J, IsCompact (x.1.trace (τ x.1)) ∧ IsConnected (x.1.trace (τ x.1)) ∧
      (0 : ℂ) ∈ x.1.trace (τ x.1) ∧ (∃ z ∈ x.1.trace (τ x.1), z ≠ 0) ∧
      x.1.trace (τ x.1) ⊆ points U ∧ (points U \ x.1.trace (τ x.1)).Nonempty := by
    filter_upwards [hAdm, hle] with x h1 h2
    exact trace_facts hV h1 h2
  have H : Mixed J (readSigma J F0) Prod.snd M w A := by
    refine ⟨fun B hB => (IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hB).1,
      fun φ => ((measurable_apply_fld φ).comp measurable_snd).aemeasurable,
      fun n φ => ?_, hmix.2.1, hmix.2.2.1, ?_, hmix.2.2.2⟩
    · exact aesm_of_known ((measurable_apply_fld φ).comp_aemeasurable (hmix.1 n).1)
        fun B hB => (hmix.1 n).2 _ (measurable_apply_fld φ hB)
    · filter_upwards [hfacts] with x h
      exact anchAt_diff h.1.isClosed h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2
  obtain ⟨T, κ, hκ, htests⟩ := exists_tests H (fun x => x.1.trace (τ x.1))
    (fun c => by
      refine ⟨fun x => rayDist c (hF0.mk F0 x), read_meas hF0 (measurable_rayDist c), ?_⟩
      filter_upwards [hF0.ae_eq_mk, hcont] with x h1 h2
      rw [← h1]
      show rayDist c (τ x.1, x.1.noLift (τ x.1)) = Metric.infDist c (x.1.trace (τ x.1))
      unfold rayDist
      rw [planeContinuous_of_mem (noLift_cont h2 _),
        ← infDist_trace (noLift_cont h2 _).1.2 (τ x.1), trace_noLift])
    hfacts (Eventually.of_forall fun _ => rfl)
  have hex : ∀ x : ExitPair U, ∃ k : ℕ,
      w (Equiv.intEquivNat.symm k) x ≠ 0 ∨ ∀ n, w n x = 0 := by
    intro x
    by_cases h : ∀ n, w n x = 0
    · exact ⟨0, Or.inr h⟩
    · push Not at h
      obtain ⟨n, hn⟩ := h
      exact ⟨Equiv.intEquivNat n, Or.inl (by rwa [Equiv.symm_apply_apply])⟩
  let n0 : ExitPair U → ℤ := fun x => Equiv.intEquivNat.symm (Nat.find (hex x))
  have hn0 : Measurable[readSigma J F0] n0 := by
    have h1 : Measurable[readSigma J F0] fun x => Nat.find (hex x) := by
      refine @measurable_find _ (readSigma J F0) _ _ hex fun k => ?_
      have h2 : MeasurableSet[readSigma J F0] {x | w (Equiv.intEquivNat.symm k) x ≠ 0} :=
        (hmix.2.1 _ (measurableSet_singleton (0 : ℝ))).compl
      have h3 : MeasurableSet[readSigma J F0] {x | ∀ n, w n x = 0} := by
        rw [setOf_forall]
        exact @MeasurableSet.iInter _ _ (readSigma J F0) _ _
          fun n => hmix.2.1 n (measurableSet_singleton (0 : ℝ))
      exact @MeasurableSet.union _ (readSigma J F0) _ _ h2 h3
    exact (measurable_of_countable Equiv.intEquivNat.symm).comp h1
  have hn0spec : ∀ᵐ x ∂J, w (n0 x) x ≠ 0 := by
    filter_upwards [H.sum] with x hx
    rcases Nat.find_spec (hex x) with h | h
    · exact h
    · exact (one_ne_zero (hx.2.unique (by simpa only [h] using hasSum_zero))).elim
  have hr : 0 < p.r := by
    have h1 : 0 < p.ρ + 2 := by linarith [hp.2]
    have h2 : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
    exact mul_pos h1 h2
  have hv : ∀ᵐ x ∂J, Tendsto (fun k => tv (A x) (T (κ k x))) atTop (𝓝 0) :=
    htests.mono fun x h => h.2.2.2
  have hδ : ∀ᵐ x ∂J, ∀ n, w n x ≠ 0 →
      Tendsto (fun k => M n x (T (κ k x)) - M (n0 x) x (T (κ k x))) atTop
        (𝓝 (((n - n0 x : ℤ) : ℝ) * p.r)) := by
    filter_upwards [hfacts, ae_all_iff.2 hg, hn0spec, htests, H.anch] with x hf hgx h0 ht hA n hn
    obtain ⟨hsup, hnear, hint, hvx⟩ := ht
    set s := τ x.1 with hs
    set e : ℤ → PlaneRay := fun i => liftRay (x.1.noLift s) i with he
    have htr (i : ℤ) : (e i).trace s = x.1.trace s := trace_lift x.1 s i
    have key (i : ℤ) (hi : w i x ≠ 0) :
        Tendsto (fun k => M i x (T (κ k x)) - ∫ z, (e i).mean p s z * T (κ k x) z)
          atTop (𝓝 0) := by
      refine tendsto_grounded (e := e i) hU.2.2.2.2 (hgx i hi) ?_ ?_ ?_ (fun k => T (κ k x))
        ?_ ?_ ?_
      · rw [htr]
        exact hf.1
      · rw [htr]
        exact hf.2.2.2.2.1
      · rw [htr]
        exact hA
      · rw [htr]
        exact Eventually.of_forall hsup
      · intro W hW hsub
        rw [htr] at hsub
        obtain ⟨δ, hδ0, hδW⟩ := hf.1.exists_thickening_subset_open hW hsub
        have : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < δ :=
          tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ0)
        filter_upwards [this] with k hk y hy
        exact hδW ((Metric.mem_thickening_iff_infDist_lt ⟨0, hf.2.2.1⟩).2 ((hnear k y hy).trans hk))
      · rw [htr]
        exact hvx
    have hb := (hgx (n0 x) h0).1
    have hopen : IsOpen ((e (n0 x)).outside s) := by
      show IsOpen ((e (n0 x)).trace s)ᶜ
      rw [htr]
      exact hf.1.isClosed.isOpen_compl
    have hbank := liftRay_banks p hp (e (n0 x)) (n - n0 x) s hb hopen
    have hee : liftRay (e (n0 x)) (n - n0 x) = e n := by
      show liftRay (liftRay (x.1.noLift s) (n0 x)) (n - n0 x) = liftRay (x.1.noLift s) n
      rw [lift_lift, add_sub_cancel]
    rw [hee] at hbank
    have hdiff (k : ℕ) : (∫ z, (e n).mean p s z * T (κ k x) z)
        = (∫ z, (e (n0 x)).mean p s z * T (κ k x) z) + ((n - n0 x : ℤ) : ℝ) * p.r := by
      have hsup' : tsupport (T (κ k x)) ⊆ (e (n0 x)).outside s := by
        show _ ⊆ ((e (n0 x)).trace s)ᶜ
        rw [htr]
        exact (hsup k).trans fun z hz => hz.2
      have hint0 : Integrable (fun z => (e (n0 x)).mean p s z * T (κ k x) z) := by
        exact N26_1Fin.integrable_mul_test (T (κ k x))
          fun z hz => (hb.1 z (hsup' hz)).1.continuousAt
      have hT : Integrable (fun z => T (κ k x) z) :=
        (T (κ k x)).continuous.integrable_of_hasCompactSupport (T (κ k x)).hasCompactSupport
      have hcongr : (fun z => (e n).mean p s z * T (κ k x) z)
          = fun z => (e (n0 x)).mean p s z * T (κ k x) z
            + (((n - n0 x : ℤ) : ℝ) * p.r) * T (κ k x) z := by
        funext z
        by_cases hz : z ∈ tsupport (T (κ k x))
        · rw [hbank.1 (hsup' hz)]
          ring
        · simp [image_eq_zero_of_notMem_tsupport hz]
      rw [hcongr, integral_add hint0 (hT.const_mul _), integral_const_mul, hint k, mul_one]
    have h1 := ((key n hn).sub (key (n0 x) h0)).add_const (((n - n0 x : ℤ) : ℝ) * p.r)
    rw [sub_zero, zero_add] at h1
    refine h1.congr fun k => ?_
    rw [hdiff]
    ring
  obtain ⟨N, hN, hlaw, hwN⟩ := integer_of_mixture H hr T κ hκ n0 hn0 hv hδ
  have hgreen := green_of_pieces hF0 H hmix.1 hN hlaw
  refine ⟨N, ?_⟩
  set F : ExitPair U → ℝ × PlaneRay :=
    fun x => (τ x.1, liftRay (x.1.noLift (τ x.1)) (N x)) with hFd
  set S : (ℝ × PlaneRay) × ℤ → ℝ × PlaneRay :=
    fun q => (q.1.1, liftRay (planeContinuous q.1.2) q.2) with hSd
  set D : ℝ × PlaneRay → (ℝ × PlaneRay) × ℤ := fun q =>
    ((q.1, (planeContinuous q.2).noLift q.1), turnIndex ((planeContinuous q.2).U q.1)) with hDd
  have hS : Measurable S := (measurable_fst.comp measurable_fst).prodMk
    (measurable_liftRay (measurable_planeContinuous.comp (measurable_snd.comp measurable_fst))
      (fun _ => planeContinuous_cont _) measurable_snd)
  have hD : Measurable D := by
    have hR : Measurable fun q : ℝ × PlaneRay => planeContinuous q.2 :=
      measurable_planeContinuous.comp measurable_snd
    have h1 := measurable_noLift_cont hR (fun _ => planeContinuous_cont _) (s := Prod.fst)
      measurable_fst
    have h2 := (measurable_planeEval hR (fun _ => planeContinuous_cont _) (s := Prod.fst)
      measurable_fst).1
    exact (measurable_fst.prodMk h1).prodMk (measurable_turnIndex.comp h2)
  have hFS : ∀ᵐ x ∂J, F x = S (F0 x, N x) := by
    filter_upwards [hcont] with x h
    show (τ x.1, liftRay (x.1.noLift (τ x.1)) (N x))
      = (τ x.1, liftRay (planeContinuous (x.1.noLift (τ x.1))) (N x))
    rw [planeContinuous_of_mem (noLift_cont h _)]
  have hGD : ∀ᵐ x ∂J, (F0 x, N x) = D (F x) := by
    filter_upwards [hcont] with x h
    have h1 := planeContinuous_of_mem (liftRay_cont (noLift_cont h (τ x.1)) (N x))
    show ((τ x.1, x.1.noLift (τ x.1)), N x)
      = ((τ x.1, (planeContinuous (liftRay (x.1.noLift (τ x.1)) (N x))).noLift (τ x.1)),
        turnIndex ((planeContinuous (liftRay (x.1.noLift (τ x.1)) (N x))).U (τ x.1)))
    rw [h1, noLift_lift, ← turnIndex_eq, liftRay_index, index_noLift, zero_add]
  have hF : AEMeasurable F J :=
    (hS.comp_aemeasurable (hF0.prodMk hN.aemeasurable)).congr (hFS.mono fun _ h => h.symm)
  have hread : readSigma J F = readSigma J (fun x => (F0 x, N x)) :=
    IGBlueprint.Lib.N21_2Fin.readSigma_recode hD hS hGD hFS
  have hG : GreenGiven J (readSigma J F) Prod.snd (fun x => M (N x) x) A := by
    rw [hread]
    exact hgreen
  have hgr : ∀ᵐ x ∂J, (liftRay (x.1.noLift (τ x.1)) (N x)).grounded p m (τ x.1) (M (N x) x) := by
    filter_upwards [ae_all_iff.2 hg, hwN] with x h1 h2
    exact h1 (N x) h2
  unfold LiftAt
  exact ⟨hF, fun x => M (N x) x, hgr, hG⟩

end IGBlueprint.PrintedIV
