import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinTurn

/-! # Node 81.3: the tails of the process and the stubs of the two rays have equivalent laws

`psi` is the circle data of two rays and an integer at level `n`: the two circle paths up to `-n` and the displacement. `equiv_law`: for `n ≥ 1` its law under
two independent stationary rays and the reference integer is equivalent to the law of the tail of the process. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

theorem Eqv.map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X} (h : Equivalent μ ν) {f : X → Y} (hf : Measurable f) :
    Equivalent (μ.map f) (ν.map f) := ⟨h.1.map hf, h.2.map hf⟩
theorem Eqv.symm {X : Type} [MeasurableSpace X] {μ ν : Measure X} (h : Equivalent μ ν) : Equivalent ν μ := ⟨h.2, h.1⟩
theorem Eqv.trans {X : Type} [MeasurableSpace X] {μ ν κ : Measure X} (h : Equivalent μ ν) (h' : Equivalent ν κ) : Equivalent μ κ :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩
theorem Eqv.of_eq {X : Type} [MeasurableSpace X] {μ ν : Measure X} (h : μ = ν) : Equivalent μ ν := h ▸ ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
theorem Eqv.prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X} {κ l : Measure Y} [SFinite μ] [SFinite ν] [SFinite κ] [SFinite l]
    (h : Equivalent μ ν) (h' : Equivalent κ l) : Equivalent (μ.prod κ) (ν.prod l) := ⟨h.1.prod h'.1, h.2.prod h'.2⟩

theorem Eqv.smul {X : Type} [MeasurableSpace X] (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) : Equivalent (c • μ) μ := by
  refine ⟨Measure.smul_absolutelyContinuous, Measure.AbsolutelyContinuous.mk fun s _ h => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hc

/-- The reference law of the integer is equivalent to the counting measure. -/
theorem ref_count : Equivalent integerReference Measure.count := by
  have hm : Measurable fun j : ℤ => ENNReal.ofReal ((1/2 : ℝ)^(j.natAbs+1)) := measurable_from_top
  have h0 : ∀ j : ℤ, ENNReal.ofReal ((1/2 : ℝ)^(j.natAbs+1)) ≠ 0 := fun j => (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h1 : Equivalent (weight Measure.count (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1))) Measure.count :=
    ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ h0)⟩
  have hfin : (weight Measure.count (fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1))) univ ≠ ⊤ := by
    have hs : Summable fun j : ℤ => (1/2 : ℝ)^(j.natAbs+1) := by
      refine Summable.of_nat_of_neg ?_ ?_
      · simpa [pow_succ] using (summable_geometric_two.mul_right (1/2 : ℝ))
      · simpa [pow_succ] using (summable_geometric_two.mul_right (1/2 : ℝ))
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  unfold integerReference normalize
  exact Eqv.trans (Eqv.smul _ (ENNReal.inv_ne_zero.2 hfin)) h1

theorem ref_prob : IsProbabilityMeasure integerReference := by
  have h := ref_count
  refine ⟨?_⟩
  have h2 : integerReference univ ≠ 0 := fun h0 => by
    have := h.2 h0
    simp at this
  unfold integerReference normalize at h2 ⊢
  rw [Measure.smul_apply, smul_eq_mul] at h2 ⊢
  refine ENNReal.inv_mul_cancel (fun h0 => h2 (by rw [h0, mul_zero])) fun h1 => h2 (by rw [h1]; simp)

theorem neg_measurable : Measurable fun (g : Path) t => -(g t) := measurable_pi_iff.2 fun t => (measurable_pi_apply t).neg

/-- A path after `n` and its negative have the same law. -/
theorem fut_neg (n : ℝ≥0) : (W0.map (fut n)).map (fun g t => -(g t)) = W0.map (fut n) := by
  have hB := brown0.toIsPreBrownianReal.shift n
  have hm : ∀ t, Measurable fun f => canonBM0 (n + t) f - canonBM0 n f := fun t => (measurable_canonBM0 _).sub (measurable_canonBM0 _)
  rw [Measure.map_map neg_measurable (fut_measurable n)]
  exact BesselHit.map_path_eq hB.neg hB (fun t => (hm t).neg) hm

theorem out_neg (n : ℝ≥0) : (outLaw n).map neg2 = outLaw n := by
  have e : neg2 = Prod.map id (fun (g : Path) t => -(g t)) := rfl
  rw [outLaw_eq, e, ← Measure.map_prod_map _ _ measurable_id neg_measurable, Measure.map_id, fut_neg]

/-- The law of the sum is equivalent to Lebesgue measure. -/
theorem sum_eqv {𝕀 : Type} [MeasurableSpace 𝕀] (C : Cut 𝕀) : Equivalent C.sum volume :=
  ⟨gaussianReal_absolutelyContinuous _ C.hS, gaussianReal_absolutelyContinuous' _ C.hS⟩

/-- **The law of the tail of the process**, up to equivalence. -/
theorem tails_eqv {v m₀ m₁ : ℝ} (hv : 0 < v) {n : ℕ} (hn : 1 ≤ n) : Equivalent ((Q0.map (pr v m₀ m₁)).map (circleTails n))
    (((outLaw n).prod (uniformPhase.prod volume)).map (glue v m₀ m₁ n)) := by
  have hS : (0 : ℝ≥0) < 1/2 := by positivity
  have hSn : ((1/2 : ℝ≥0) : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  have hp := pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁)
  have hp1 := fun t => (measurable_pi_apply t).comp hp
  have hm : Measurable fun x : EntranceSample => (outer n x.1, (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)))) :=
    ((outer_measurable n).comp measurable_fst).prodMk ((N73_1Fin.measurable_cis.comp (hp1 _)).prodMk ((hp1 _).sub (hp1 _)))
  have hn2 : Measurable (Prod.map neg2 (id : ℂ × ℝ → ℂ × ℝ)) := neg2_measurable.prodMap measurable_id
  have e : circleTails n ∘ pr v m₀ m₁ = glue v m₀ m₁ n ∘ Prod.map neg2 id ∘
      fun x : EntranceSample => (outer n x.1, (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)))) := funext fun x => tails_pr n x
  rw [Measure.map_map (tails_measurable n) hp, e, ← Measure.map_map (glue_measurable n) (hn2.comp hm), ← Measure.map_map hn2 hm,
    outer_law hv hS hSn, ← Measure.map_prod_map _ _ neg2_measurable measurable_id, out_neg, Measure.map_id]
  exact Eqv.map (Eqv.prod (Eqv.of_eq rfl) (Eqv.prod (Eqv.of_eq rfl) (sum_eqv _))) (glue_measurable n)

/-- The circle data of two rays and an integer at level `n`. -/
def psi (ρ : ℝ) (n : ℕ) (x : (PlaneRay × PlaneRay) × ℤ) : Tl :=
  (fun t => cis (ph ρ x.1.1 (min t (-(n : ℝ)))), fun t => cis (ph ρ x.1.2 (min t (-(n : ℝ)))),
    fullTurn*x.2 - ph ρ x.1.1 (-(n : ℝ)) - ph ρ x.1.2 (-(n : ℝ)))

theorem ph_measurable (ρ s : ℝ) : Measurable fun e : PlaneRay => ph ρ e s := by
  have : (fun e : PlaneRay => ph ρ e s) = fun e => e.U s - ρ * (fullTurn - e.X s)/(ρ+2) := funext fun e => ph_apply ρ e s
  rw [this]
  exact ((measurable_pi_apply s).comp measurable_planeU).sub (((measurable_const.sub ((measurable_pi_apply s).comp measurable_planeX)).const_mul _).div_const _)

theorem psi_measurable (ρ : ℝ) (n : ℕ) : Measurable (psi ρ n) := by
  have hc := N73_1Fin.measurable_cis
  have h1 : ∀ s, Measurable fun x : (PlaneRay × PlaneRay) × ℤ => ph ρ x.1.1 s := fun s => (ph_measurable ρ s).comp (measurable_fst.comp measurable_fst)
  have h2 : ∀ s, Measurable fun x : (PlaneRay × PlaneRay) × ℤ => ph ρ x.1.2 s := fun s => (ph_measurable ρ s).comp (measurable_snd.comp measurable_fst)
  have h5 : Measurable fun x : (PlaneRay × PlaneRay) × ℤ => fullTurn * (x.2 : ℝ) :=
    ((measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp measurable_snd).const_mul _
  exact (measurable_pi_iff.2 fun t => hc.comp (h1 _)).prodMk ((measurable_pi_iff.2 fun t => hc.comp (h2 _)).prodMk ((h5.sub (h1 _)).sub (h2 _)))

variable {q ρ : ℝ}

/-- The circle data of two sampled rays, glued from their pieces. -/
theorem psi_raw (hq : 0 < q) (hρ : -2 < ρ) (μ μ' : ℝ) (n : ℕ) (x y : EntranceSample) (j : ℤ) :
    psi ρ n ((rawEntranceRay q ρ μ x, rawEntranceRay q ρ μ' y), j) =
      glue (4*q/(ρ+2)^2) (2*q*μ/(ρ+2)) (2*q*μ'/(ρ+2)) n (twoObs q ρ μ μ' n ((x, y), j)) := by
  have h2 : 0 < ρ + 2 := by linarith
  have hsq : Real.sqrt (4*q/(ρ+2)^2) = 2*Real.sqrt q/(ρ+2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq h2.le, show (4 : ℝ)*q = 2^2*q by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have key : ∀ (ν : ℝ) (z : EntranceSample) (t : ℝ), exc (4*q/(ρ+2)^2) (2*q*ν/(ρ+2)) n (fut n z.1.1) t =
      ph ρ (rawEntranceRay q ρ ν z) (min t (-(n : ℝ))) - ph ρ (rawEntranceRay q ρ ν z) (-(n : ℝ)) := fun ν z t => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : min t (-(n : ℝ)) ≤ -(n : ℝ) := min_le_right _ _
    rw [exc_left (m₁ := 0), nz_sub, ph_sub hq hρ, hsq]
    unfold driftAcross
    rw [min_eq_left (hm.trans (by linarith)), min_eq_left (by linarith : -(n : ℝ) ≤ 0), max_eq_right (hm.trans (by linarith)),
      max_eq_right (by linarith : -(n : ℝ) ≤ 0)]
    field_simp
    ring
  unfold psi glue twoObs
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) rfl)
  · show cis _ = cis _ * cis _
    rw [← cis_add, key]
    congr 1; ring
  · show cis _ = star (cis _ * cis _) * cis _
    rw [← cis_add, ← cis_neg, ← cis_add, key, ← cis_turn _ (-j)]
    congr 1; push_cast; ring

/-- **The law of the circle data of two rays and an integer**, up to equivalence. -/
theorem psi_eqv (hq : 0 < q) (hρ : -2 < ρ) (μ μ' : ℝ) (n : ℕ) :
    Equivalent ((((wpLaw q ρ μ).prod (wpLaw q ρ μ')).prod integerReference).map (psi ρ n))
      (((outLaw n).prod (uniformPhase.prod volume)).map (glue (4*q/(ρ+2)^2) (2*q*μ/(ρ+2)) (2*q*μ'/(ρ+2)) n)) := by
  obtain ⟨R, hRm, hR, he⟩ := exists_ray μ hq hρ
  obtain ⟨R', hRm', hR', he'⟩ := exists_ray μ' hq hρ
  have hrp := ref_prob
  have p1 : IsProbabilityMeasure (wpLaw q ρ μ) := hR ▸ prob_map' hRm
  have p2 : IsProbabilityMeasure (wpLaw q ρ μ') := hR' ▸ prob_map' hRm'
  have h1 := Eqv.map (Eqv.prod (Eqv.of_eq (rfl : (wpLaw q ρ μ).prod (wpLaw q ρ μ') = _)) ref_count) (psi_measurable ρ n)
  refine Eqv.trans h1 ?_
  have hrr : Measurable (Prod.map R R') := hRm.prodMap hRm'
  have h2 : ((wpLaw q ρ μ).prod (wpLaw q ρ μ')).prod (Measure.count : Measure ℤ) =
      ((Q0.prod Q0).prod Measure.count).map (Prod.map (Prod.map R R') id) := by
    rw [← Measure.map_prod_map _ _ hrr measurable_id, ← Measure.map_prod_map _ _ hRm hRm', hR, hR', Measure.map_id]
  have h3 : psi ρ n ∘ Prod.map (Prod.map R R') id =ᵐ[(Q0.prod Q0).prod Measure.count]
      glue (4*q/(ρ+2)^2) (2*q*μ/(ρ+2)) (2*q*μ'/(ρ+2)) n ∘ twoObs q ρ μ μ' n := by
    have f1 : ∀ᵐ x ∂(Q0.prod Q0).prod (Measure.count : Measure ℤ), R x.1.1 = rawEntranceRay q ρ μ x.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae he)
    have f2 : ∀ᵐ x ∂(Q0.prod Q0).prod (Measure.count : Measure ℤ), R' x.1.2 = rawEntranceRay q ρ μ' x.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae he')
    filter_upwards [f1, f2] with x h1 h2
    show psi ρ n ((R x.1.1, R' x.1.2), x.2) = _
    rw [h1, h2, psi_raw hq hρ]; rfl
  rw [h2, Measure.map_map (psi_measurable ρ n) (hrr.prodMap measurable_id), Measure.map_congr h3, ← Measure.map_map (glue_measurable n) (twoObs_measurable hρ μ μ' n),
    stub_law hρ]
  exact Eqv.map (Eqv.smul _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)) (glue_measurable n)

/-- **Equivalence of the two laws at every level `n ≥ 1`.** -/
theorem equiv_law (hq : 0 < q) (hρ : -2 < ρ) (μ μ' : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Equivalent ((Q0.map (pr (4*q/(ρ+2)^2) (2*q*μ/(ρ+2)) (2*q*μ'/(ρ+2)))).map (circleTails n))
      ((((wpLaw q ρ μ).prod (wpLaw q ρ μ')).prod integerReference).map (psi ρ n)) :=
  Eqv.trans (tails_eqv (by have : 0 < ρ + 2 := by linarith
                           positivity) hn) (Eqv.symm (psi_eqv hq hρ μ μ' n))

end IGBlueprint.Lib.N81_3Fin
