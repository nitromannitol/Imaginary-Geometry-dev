import IGBlueprint.Lib.N32_3FinSpB
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 51.1: a field on two disjoint open sets, given a record

Given the record `Z` the field `H` is Gaussian on the open set `O` with the two parts `A`, `B`. `char_split`: the characters of the
readings on the two sides factorize. `given_off`: a variable which is read from the record and the readings on `B` has the same
conditional law given the record and given the record with the readings on `A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N32_3Fin (Parts)
open IGBlueprint.Lib.N32_3FinSp (ev char_ev ev_add gc_nonneg gc_off gc_sum gc_zero adm_parts off_of_supp law_reads zeroC)
open IGBlueprint.Lib.N25_3Fin (wt norm_wt)
open IGBlueprint.Lib.N25_1Fin (norm_cis measurable_cis cis_add)

variable {Ω X Y ι : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {U : Window} {P : Measure Ω}

/-- The readings of a family of tests on the window `A`. -/
def rdn (τ : ι → Test U) (A : Ω → Window) (H : Ω → Fld U) (x : Ω) (i : ι) : ℝ :=
  if tsupport (τ i : ℂ → ℝ) ⊆ points (A x) then H x (τ i) else 0

/-- The sum of the tests with the labels in `S`. -/
def comb (τ : ι → Test U) (a : ι → ℝ) (S : Finset ι) : Test U := ∑ i ∈ S, a i • τ i

/-- `B` is one of two open parts of `O`, and `A` is off `B`. -/
def Spl (O A B : Window) : Prop := (∃ A' : Window, Parts O A' B) ∧ Disjoint (points A) (points B)

section Two
variable {O A B : Window}

theorem big (φ : Test U) : ((asTest ⊤ φ : PlaneTest) : ℂ → ℝ) = φ := N2_3.coe_asTest φ fun _ _ => trivial

/-- Two tests on the two sides. -/
theorem gc_two (hO : ZBAdmissible O) (hS : Spl O A B) {ψ φ : Test U} (hψ : tsupport (ψ : ℂ → ℝ) ⊆ points A)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points B) :
    greenCov (points O) (φ + ψ : Test U) (φ + ψ : Test U) = greenCov (points O) φ φ + greenCov (points O) ψ ψ := by
  obtain ⟨⟨A', hP⟩, hd⟩ := hS
  have h1 : ∀ z ∈ points B, (asTest ⊤ ψ : PlaneTest) z = 0 := off_of_supp (by rw [big]; exact hψ) hd
  have h2 : ∀ z ∈ points A', (asTest ⊤ φ : PlaneTest) z = 0 := off_of_supp (by rw [big]; exact hφ) hP.2.symm
  have h3 := gc_sum hO hP h1 h2
  have h4 := gc_off hO hP h2
  rw [← h4] at h3
  have e : (((asTest ⊤ ψ : PlaneTest) + (asTest ⊤ φ : PlaneTest) : PlaneTest) : ℂ → ℝ) = ((φ + ψ : Test U) : ℂ → ℝ) := by
    funext z
    show (asTest ⊤ ψ : PlaneTest) z + (asTest ⊤ φ : PlaneTest) z = φ z + ψ z
    rw [big, big, add_comm]
  rw [e, big, big] at h3
  rw [h3, add_comm]

theorem gc_nn (hO : ZBAdmissible O) (φ : Test U) : 0 ≤ greenCov (points O) φ φ := by
  have := gc_nonneg hO (asTest ⊤ φ); rwa [big] at this

theorem supp_comb (τ : ι → Test U) (a : ι → ℝ) (S : Finset ι) {C : Set ℂ} (h : ∀ i ∈ S, tsupport (τ i : ℂ → ℝ) ⊆ C) :
    tsupport (comb τ a S : ℂ → ℝ) ⊆ C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    show tsupport ((0 : Test U) : ℂ → ℝ) ⊆ C
    rw [show ((0 : Test U) : ℂ → ℝ) = 0 from rfl, tsupport_zero]; exact empty_subset _
  | insert i S hi ih =>
    unfold comb
    rw [Finset.sum_insert hi]
    refine (tsupport_add (f := ((a i • τ i : Test U) : ℂ → ℝ)) (g := (comb τ a S : ℂ → ℝ))).trans (union_subset ?_ (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
    exact (tsupport_smul_subset_right (fun _ => a i) (τ i : ℂ → ℝ)).trans (h i (Finset.mem_insert_self i S))

theorem read_comb (τ : ι → Test U) (a : ι → ℝ) (J : Finset ι) (C : Window) (T : Fld U) :
    ∑ i ∈ J, a i * (if tsupport (τ i : ℂ → ℝ) ⊆ points C then T (τ i) else 0) =
      T (comb τ a (J.filter fun i => tsupport (τ i : ℂ → ℝ) ⊆ points C)) := by
  unfold comb
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul]
  · rw [mul_zero]

end Two

/-! ### Conditional expectations -/

theorem int_cis [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun x => cis (f x)) P :=
  Integrable.of_bound (measurable_cis.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_cis _).le)

section Cond
variable {G : MeasurableSpace Ω}

/-- Two functions which agree on a known event have the same conditional expectation there. -/
theorem ce_on {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P) {C : Set Ω} (hC : MeasurableSet[G] C)
    (h : ∀ x ∈ C, f x = g x) : ∀ᵐ x ∂P, x ∈ C → (P[f | G]) x = (P[g | G]) x := by
  have h1 := condExp_indicator (m := G) hf hC
  have h2 := condExp_indicator (m := G) hg hC
  have e : C.indicator f = C.indicator g := indicator_congr h
  rw [e] at h1
  filter_upwards [h1, h2] with x a1 a2 hx
  rw [a1, indicator_of_mem hx, indicator_of_mem hx] at a2
  exact a2

/-- A known factor. -/
theorem int_pull [IsProbabilityMeasure P] (hG : G ≤ mΩ) {w f : Ω → ℂ} (hw : AEStronglyMeasurable[G] w P) (hf : Integrable f P)
    (hwf : Integrable (fun x => w x * f x) P) : ∫ x, w x * f x ∂P = ∫ x, w x * (P[f | G]) x ∂P := by
  have h := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := G) (ContinuousLinearMap.mul ℝ ℂ) hw hwf hf
  exact (integral_condExp hG).symm.trans (integral_congr_ae h)

end Cond

/-! ### The two sides -/

section Split
variable [IsProbabilityMeasure P] {Z : Ω → X} {H M : Ω → Fld U} {o a b : X → Window} {τ : ι → Test U}

theorem rdn_meas (hZ : Measurable Z) (hH : Measurable H) (ha : Measurable a) (i : ι) :
    Measurable fun x => rdn τ (fun x => a (Z x)) H x i :=
  Measurable.ite ((ha.comp hZ) (N2_3.measurableSet_subset_window (τ i).hasCompactSupport.isCompact))
    ((measurable_distOn_apply (τ i)).comp hH) measurable_const

theorem sum_meas (hZ : Measurable Z) (hH : Measurable H) (ha : Measurable a) (J : Finset ι) (c : ι → ℝ) :
    Measurable fun x => ∑ i ∈ J, c i * rdn τ (fun x => a (Z x)) H x i :=
  Finset.measurable_fun_sum _ fun i _ => (rdn_meas hZ hH ha i).const_mul _

/-- **The characters of the readings on the two sides factorize.** -/
theorem char_split (hZ : Measurable Z) (hH : Measurable H) (ha : Measurable a) (hb : Measurable b)
    (hM : ∀ φ : Test U, P[fun x => cis (H x φ) | observed Z] =ᵐ[P] fun x => charGaussian (M x φ) (greenCov (points (o (Z x))) φ φ))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (o (Z x)) ∧ Spl (o (Z x)) (a (Z x)) (b (Z x))) (J J' : Finset ι) (c c' : ι → ℝ) :
    P[fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i) * cis (∑ i ∈ J', c' i * rdn τ (fun x => a (Z x)) H x i) | observed Z]
      =ᵐ[P] fun x => (P[fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i) | observed Z]) x *
        (P[fun x => cis (∑ i ∈ J', c' i * rdn τ (fun x => a (Z x)) H x i) | observed Z]) x := by
  classical
  have hG : observed Z ≤ mΩ := hZ.comap_le
  have hR : ∀ φ : Test U, Measurable fun x => H x φ := fun φ => (measurable_distOn_apply φ).comp hH
  -- the event on which exactly the tests of `S` are read
  let L : (X → Window) → Finset ι → Finset ι → Set Ω := fun d J S => {x | J.filter (fun i => tsupport (τ i : ℂ → ℝ) ⊆ points (d (Z x))) = S}
  have hL : ∀ d : X → Window, Measurable d → ∀ J S, MeasurableSet[observed Z] (L d J S) := fun d hd J S => by
    have h1 : MeasurableSet {z : X | J.filter (fun i => tsupport (τ i : ℂ → ℝ) ⊆ points (d z)) = S} := by
      have e : {z : X | J.filter (fun i => tsupport (τ i : ℂ → ℝ) ⊆ points (d z)) = S} =
          (⋂ i ∈ J, {z | tsupport (τ i : ℂ → ℝ) ⊆ points (d z) ↔ i ∈ S}) ∩ {z | S ⊆ J} := by
        ext z
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
        constructor
        · rintro rfl
          exact ⟨fun i hi => by simp [hi], Finset.filter_subset _ _⟩
        · rintro ⟨h1, h2⟩
          ext i
          rw [Finset.mem_filter]
          exact ⟨fun h => (h1 i h.1).1 h.2, fun h => ⟨h2 h, (h1 i (h2 h)).2 h⟩⟩
      rw [e]
      refine (Finset.measurableSet_biInter _ fun i _ => ?_).inter (MeasurableSet.const _)
      exact (hd (N2_3.measurableSet_subset_window (τ i).hasCompactSupport.isCompact)).iff (MeasurableSet.const _)
    exact ⟨_, h1, rfl⟩
  have key : ∀ S ∈ J.powerset, ∀ S' ∈ J'.powerset, ∀ᵐ x ∂P, x ∈ L b J S ∩ L a J' S' →
      (P[fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i) * cis (∑ i ∈ J', c' i * rdn τ (fun x => a (Z x)) H x i) | observed Z]) x =
        charGaussian (M x (comb τ c S + comb τ c' S')) (greenCov (points (o (Z x))) (comb τ c S + comb τ c' S' : Test U) (comb τ c S + comb τ c' S' : Test U)) ∧
      (P[fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i) | observed Z]) x =
        charGaussian (M x (comb τ c S)) (greenCov (points (o (Z x))) (comb τ c S) (comb τ c S)) ∧
      (P[fun x => cis (∑ i ∈ J', c' i * rdn τ (fun x => a (Z x)) H x i) | observed Z]) x =
        charGaussian (M x (comb τ c' S')) (greenCov (points (o (Z x))) (comb τ c' S') (comb τ c' S')) := by
    intro S _ S' _
    have m1 := sum_meas (τ := τ) hZ hH hb J c
    have m2 := sum_meas (τ := τ) hZ hH ha J' c'
    have r1 : ∀ x ∈ L b J S, ∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i = H x (comb τ c S) := fun x hx =>
      (read_comb τ c J (b (Z x)) (H x)).trans (by rw [show J.filter _ = S from hx])
    have r2 : ∀ x ∈ L a J' S', ∑ i ∈ J', c' i * rdn τ (fun x => a (Z x)) H x i = H x (comb τ c' S') := fun x hx =>
      (read_comb τ c' J' (a (Z x)) (H x)).trans (by rw [show J'.filter _ = S' from hx])
    have i0 : Integrable (fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i) * cis (∑ i ∈ J', c' i * rdn τ (fun x => a (Z x)) H x i)) P := by
      simp only [← cis_add]; exact int_cis (m1.add m2)
    have h1 := ce_on (P := P) i0 (int_cis (hR (comb τ c S + comb τ c' S'))) (@MeasurableSet.inter _ (observed Z) _ _ (hL b hb J S) (hL a ha J' S'))
      fun x hx => by rw [r1 x hx.1, r2 x hx.2, ← cis_add, map_add]
    have h2 := ce_on (P := P) (int_cis m1) (int_cis (hR (comb τ c S))) (hL b hb J S) fun x hx => by rw [r1 x hx]
    have h3 := ce_on (P := P) (int_cis m2) (int_cis (hR (comb τ c' S'))) (hL a ha J' S') fun x hx => by rw [r2 x hx]
    filter_upwards [h1, h2, h3, hM (comb τ c S + comb τ c' S'), hM (comb τ c S), hM (comb τ c' S')] with x a1 a2 a3 a4 a5 a6 hx
    exact ⟨(a1 hx).trans a4, (a2 hx.1).trans a5, (a3 hx.2).trans a6⟩
  have key' : ∀ᵐ x ∂P, ∀ S ∈ J.powerset, ∀ S' ∈ J'.powerset, x ∈ L b J S ∩ L a J' S' → _ :=
    (Finset.eventually_all _).2 fun S hS => (Finset.eventually_all _).2 fun S' hS' => key S hS S' hS'
  filter_upwards [key', hO] with x h1 h2
  obtain ⟨a1, a2, a3⟩ := h1 _ (Finset.mem_powerset.2 (Finset.filter_subset (fun i => tsupport (τ i : ℂ → ℝ) ⊆ points (b (Z x))) J)) _
    (Finset.mem_powerset.2 (Finset.filter_subset (fun i => tsupport (τ i : ℂ → ℝ) ⊆ points (a (Z x))) J')) ⟨rfl, rfl⟩
  rw [a1, a2, a3, char_ev _ (gc_nn h2.1 _), char_ev _ (gc_nn h2.1 _), char_ev _ (gc_nn h2.1 _),
    gc_two h2.1 h2.2 (supp_comb _ _ _ fun i hi => (Finset.mem_filter.1 hi).2) (supp_comb _ _ _ fun i hi => (Finset.mem_filter.1 hi).2),
    ev_add (gc_nn h2.1 _) (gc_nn h2.1 _), map_add, cis_add]
  ring

theorem conj_cis (x : ℝ) : (starRingEnd ℂ) (cis x) = cis (-x) := by
  unfold cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

/-- `zeroC` for the readings of tests. -/
theorem zero_reads (hZ : Measurable Z) {R : Ω → ι → ℝ} (hR : Measurable R) {q : Ω → ℂ} (hq : Integrable q P)
    (h0 : ∀ C, MeasurableSet C → ∀ (J : Finset ι) (c : ι → ℝ), ∫ x, wt (Z ⁻¹' C) x * q x * cis (∑ i ∈ J, c i * R x i) ∂P = 0)
    {D : Set Ω} (hD : MeasurableSet[observed fun x => (Z x, R x)] D) : ∫ x in D, q x ∂P = 0 :=
  zeroC hZ hR (fun (p : Finset ι × (ι → ℝ)) w => cis (∑ i ∈ p.1, p.2 i * w i))
    (fun _ => measurable_cis.comp (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _))
    (fun _ _ => (norm_cis _).le) (fun p => ⟨(p.1, fun i => -p.2 i), fun w => by
      simp only [neg_mul, Finset.sum_neg_distrib]; exact (conj_cis _).symm⟩)
    (fun μ ν _ _ h => law_reads h) hq (fun C hC p => h0 C hC p.1 p.2) hD

theorem wt_meas {S : Set Ω} (hS : MeasurableSet S) : Measurable (wt S) :=
  Complex.measurable_ofReal.comp (measurable_const.indicator hS)

theorem wt_int {S : Set Ω} (hS : MeasurableSet S) : Integrable (wt S) P :=
  Integrable.of_bound (wt_meas hS).aestronglyMeasurable 1 (ae_of_all _ fun x => norm_wt S x)

omit [IsProbabilityMeasure P] in
theorem mul_int {f g : Ω → ℂ} (hf : Measurable f) (h1 : ∀ x, ‖f x‖ ≤ 1) (hg : Integrable g P) : Integrable (fun x => f x * g x) P :=
  hg.bdd_mul hf.aestronglyMeasurable (ae_of_all _ h1)

omit [IsProbabilityMeasure P] in
theorem set_wt {S : Set Ω} (hS : MeasurableSet S) (f : Ω → ℂ) : ∫ x in S, f x ∂P = ∫ x, wt S x * f x ∂P := by
  rw [← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ S <;> simp [wt, h]

omit mΩ in
theorem wt_inter (S T : Set Ω) (x : Ω) : wt (S ∩ T) x = wt S x * wt T x := by
  by_cases h : x ∈ S <;> by_cases h' : x ∈ T <;> simp [wt, h, h']

/-- **An event of the side `A`** is independent of the side `B`, given the record. -/
theorem ci_event (hZ : Measurable Z) (hH : Measurable H) (ha : Measurable a) (hb : Measurable b)
    (hM : ∀ φ : Test U, P[fun x => cis (H x φ) | observed Z] =ᵐ[P] fun x => charGaussian (M x φ) (greenCov (points (o (Z x))) φ φ))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (o (Z x)) ∧ Spl (o (Z x)) (a (Z x)) (b (Z x)))
    {D E : Set Ω} (hD : MeasurableSet[observed fun x => (Z x, rdn τ (fun x => a (Z x)) H x)] D)
    (hE : MeasurableSet[observed fun x => (Z x, rdn τ (fun x => b (Z x)) H x)] E) :
    ∫ x in E, (wt D x - (P[wt D | observed Z]) x) ∂P = 0 := by
  have hG : observed Z ≤ mΩ := hZ.comap_le
  have hRa : Measurable (rdn τ (fun x => a (Z x)) H) := measurable_pi_iff.2 fun i => rdn_meas hZ hH ha i
  have hRb : Measurable (rdn τ (fun x => b (Z x)) H) := measurable_pi_iff.2 fun i => rdn_meas hZ hH hb i
  have hDm : MeasurableSet D := (hZ.prodMk hRa).comap_le _ hD
  have wZ : ∀ C, MeasurableSet C → Measurable[observed Z] (wt (Z ⁻¹' C)) := fun C hC =>
    Complex.measurable_ofReal.comp (measurable_const.indicator ⟨C, hC, rfl⟩)
  -- the side `B` against the events of the side `A`
  have h1 : ∀ (J : Finset ι) (c : ι → ℝ) {D' : Set Ω}, MeasurableSet[observed fun x => (Z x, rdn τ (fun x => a (Z x)) H x)] D' →
      ∫ x in D', (cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i) -
        (P[fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i) | observed Z]) x) ∂P = 0 := fun J c D' hD' => by
    have m1 := sum_meas (τ := τ) hZ hH hb J c
    refine zero_reads hZ hRa ((int_cis m1).sub integrable_condExp) (fun C hC J' c' => ?_) hD'
    have m2 := sum_meas (τ := τ) hZ hH ha J' c'
    set fB : Ω → ℂ := fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i)
    set fA : Ω → ℂ := fun x => cis (∑ i ∈ J', c' i * rdn τ (fun x => a (Z x)) H x i)
    have iB : Integrable fB P := int_cis m1
    have iA : Integrable fA P := int_cis m2
    have iBA : Integrable (fun x => fB x * fA x) P := by simp only [fB, fA, ← cis_add]; exact int_cis (m1.add m2)
    have w0 := wZ C hC
    have w1 : ∀ x, ‖wt (Z ⁻¹' C) x‖ ≤ 1 := norm_wt _
    have w2 : Measurable (wt (Z ⁻¹' C)) := w0.mono hG le_rfl
    have hsplit := char_split (τ := τ) hZ hH ha hb hM hO J J' c c'
    have e1 : ∫ x, wt (Z ⁻¹' C) x * (fB x * fA x) ∂P = ∫ x, wt (Z ⁻¹' C) x * ((P[fB | observed Z]) x * (P[fA | observed Z]) x) ∂P := by
      rw [int_pull hG w0.stronglyMeasurable.aestronglyMeasurable iBA (mul_int w2 w1 iBA)]
      exact integral_congr_ae (hsplit.mono fun x hx => by show _ * _ = _ * _; rw [hx])
    have i3 : Integrable (fun x => wt (Z ⁻¹' C) x * (P[fB | observed Z]) x) P := mul_int w2 w1 integrable_condExp
    have i4 : Integrable (fun x => wt (Z ⁻¹' C) x * (P[fB | observed Z]) x * fA x) P := by
      simp_rw [mul_comm _ (fA _)]
      exact mul_int (measurable_cis.comp m2) (fun _ => (norm_cis _).le) i3
    have e2 : ∫ x, wt (Z ⁻¹' C) x * (P[fB | observed Z]) x * fA x ∂P =
        ∫ x, wt (Z ⁻¹' C) x * (P[fB | observed Z]) x * (P[fA | observed Z]) x ∂P :=
      int_pull hG (w0.stronglyMeasurable.mul stronglyMeasurable_condExp).aestronglyMeasurable iA i4
    have e3 : ∀ x, wt (Z ⁻¹' C) x * (fB x - (P[fB | observed Z]) x) * fA x =
        wt (Z ⁻¹' C) x * (fB x * fA x) - wt (Z ⁻¹' C) x * (P[fB | observed Z]) x * fA x := fun x => by ring
    show ∫ x, wt (Z ⁻¹' C) x * (fB x - (P[fB | observed Z]) x) * fA x ∂P = 0
    simp only [e3]
    rw [integral_sub (mul_int w2 w1 iBA) i4, e1, e2, sub_eq_zero]
    exact integral_congr_ae (ae_of_all _ fun x => (mul_assoc _ _ _).symm)
  refine zero_reads hZ hRb ((wt_int hDm).sub integrable_condExp) (fun C hC J c => ?_) hE
  have m1 := sum_meas (τ := τ) hZ hH hb J c
  set fB : Ω → ℂ := fun x => cis (∑ i ∈ J, c i * rdn τ (fun x => b (Z x)) H x i)
  set cB := P[fB | observed Z]
  have iB : Integrable fB P := int_cis m1
  have w0 := wZ C hC
  have w1 : ∀ x, ‖wt (Z ⁻¹' C) x‖ ≤ 1 := norm_wt _
  have w2 : Measurable (wt (Z ⁻¹' C)) := w0.mono hG le_rfl
  have hCD : MeasurableSet[observed fun x => (Z x, rdn τ (fun x => a (Z x)) H x)] (Z ⁻¹' C ∩ D) :=
    @MeasurableSet.inter _ (observed fun x => (Z x, rdn τ (fun x => a (Z x)) H x)) _ _ ⟨C ×ˢ univ, hC.prod .univ, by ext x; simp⟩ hD
  have hCDm : MeasurableSet (Z ⁻¹' C ∩ D) := (hZ hC).inter hDm
  have wD : Measurable (wt D) := wt_meas hDm
  have e1 := h1 J c hCD
  rw [integral_sub iB.integrableOn integrable_condExp.integrableOn, set_wt hCDm, set_wt hCDm, sub_eq_zero] at e1
  have i1 : Integrable (fun x => wt (Z ⁻¹' C) x * cB x) P := mul_int w2 w1 integrable_condExp
  have e2 : ∫ x, wt (Z ⁻¹' C ∩ D) x * cB x ∂P = ∫ x, wt (Z ⁻¹' C) x * cB x * (P[wt D | observed Z]) x ∂P := by
    refine Eq.trans ?_ (int_pull (w := fun x => wt (Z ⁻¹' C) x * cB x) hG
      (w0.stronglyMeasurable.mul stronglyMeasurable_condExp).aestronglyMeasurable (wt_int hDm) (by
        simp_rw [mul_comm _ (wt D _)]; exact mul_int wD (norm_wt D) i1))
    exact integral_congr_ae (ae_of_all _ fun x => by show wt (Z ⁻¹' C ∩ D) x * _ = _; rw [wt_inter]; ring)
  have i5 : Integrable (fun x => wt (Z ⁻¹' C) x * (P[wt D | observed Z]) x) P := mul_int w2 w1 integrable_condExp
  have i6 : Integrable (fun x => wt (Z ⁻¹' C) x * (P[wt D | observed Z]) x * fB x) P := by
    simp_rw [mul_comm _ (fB _)]; exact mul_int (measurable_cis.comp m1) (fun _ => (norm_cis _).le) i5
  have e3 : ∫ x, wt (Z ⁻¹' C) x * (P[wt D | observed Z]) x * fB x ∂P =
      ∫ x, wt (Z ⁻¹' C) x * (P[wt D | observed Z]) x * cB x ∂P :=
    int_pull hG (w0.stronglyMeasurable.mul stronglyMeasurable_condExp).aestronglyMeasurable iB i6
  have e4 : ∀ x, wt (Z ⁻¹' C) x * (wt D x - (P[wt D | observed Z]) x) * fB x =
      wt (Z ⁻¹' C ∩ D) x * fB x - wt (Z ⁻¹' C) x * (P[wt D | observed Z]) x * fB x := fun x => by rw [wt_inter]; ring
  show ∫ x, wt (Z ⁻¹' C) x * (wt D x - (P[wt D | observed Z]) x) * fB x ∂P = 0
  simp only [e4]
  rw [integral_sub (mul_int (wt_meas hCDm) (norm_wt _) iB) i6, e1, e2, e3, sub_eq_zero]
  exact integral_congr_ae (ae_of_all _ fun x => by show _ * _ * _ = _ * _ * _; ring)

end Split

end IGBlueprint.Lib.N51_1Fin
