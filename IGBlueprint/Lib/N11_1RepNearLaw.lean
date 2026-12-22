import IGBlueprint.Lib.N11_1RepNearVar
import IGBlueprint.Lib.N11_1RepNearFin
import IGBlueprint.Lib.N11_1RepBank
import IGBlueprint.Lib.N11_1RepSum

/-! # Node 11.1, `Near`: the law of finitely many values in the gates -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinAff (Gs)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells mem_cells isOpen_box)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCap (Mv mv_exists)

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ} {e : Curve} {K : Measure HField} {m : ℂ → ℝ}

/-- The physical domain off the record. -/
def Qd (P : Partition n) (e : Curve) : Set ℂ := fc P.d '' off (e.map P.core)

/-- The mean in the gate. -/
def Ei (k : ℝ) (P : Partition n) (m : ℂ → ℝ) (i : Fin n) (z : ℂ) : ℝ := m (gp P i z) - chi k * lf P i z

theorem off_H (c : Curve) : off c ⊆ H := sdiff_subset

theorem Qd_open (h : P.valid N B δ) (e : Curve) : IsOpen (Qd P e) :=
  (QuantumZipper.CA.univalentOPH (isOpen_ofc _) ((fc_diff h.1).mono (off_H _))
    ((fc_inj h.1).mono (off_H _))).open_target

theorem Qd_dm (e : Curve) : Qd P e ⊆ dm P.d := image_mono (off_H _)

theorem Qd_H (h : P.valid N B δ) (e : Curve) : Qd P e ⊆ H := (Qd_dm e).trans (dm_H h.1)

/-- The record misses the gates. -/
theorem gate_miss (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) (i : Fin n) {z : ℂ}
    (hz : z ∈ tall) : pt (gp P i z) ∉ (e.map P.core).trace := fun h1 => by
  refine disjoint_left.1 hd h1 (mem_iUnion.2 ⟨i, z, withRails_eq ▸ hz, ?_⟩)
  exact gate_pt h i hz

theorem gate_off (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) (i : Fin n) {z : ℂ}
    (hz : z ∈ box J 0 1) : gp P i z ∈ off (e.map P.core) :=
  ⟨gp_up h i hz, gate_miss h hd i (box_tall hz)⟩

theorem gate_Qd (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) (i : Fin n) {z : ℂ}
    (hz : z ∈ box J 0 1) : gf P i z ∈ Qd P e :=
  ⟨_, gate_off h hd i hz, (gf_eq h i (box_tall hz)).symm⟩

theorem cells_one : cells 1 4 = J := by
  ext x
  simp [mem_cells, mem_J]

theorem cpt_one : N11_1FinCov.cpt (((0 : Fin 1) : ℕ) : ℝ) = rCenter := by
  apply Complex.ext <;> simp [N11_1FinCov.cpt, rCenter]

theorem slab_J : points slab ⊆ box (cells 1 (31 / 10)) 0 1 := fun z hz => by
  refine ⟨mem_cells.2 ⟨0, ?_⟩, hz.2⟩
  have h1 : 1 < z.re ∧ z.re < 3 := hz.1
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, abs_lt]
  constructor <;> linarith [h1.1, h1.2]

theorem gp_gated (h : P.valid N B δ) (i : Fin n) : N11_1FinCov.Gated (cells 1 4) 1 (gp P i) QuantumZipper.H := by
  have h1 : Gt (dm P.d) (nc P.d) (gf P i) (gp P i) := gate_gt h i
  have h2 := h1.gated
  rw [cell_zero] at h2
  rw [cells_one]
  refine ⟨isOpen_J, one_pos, (gp_rail h i).diff, (gp_rail h i).inj.mono box_tall, fun z hz => gp_up h i hz,
    fun p hp hr K hK hKc => ?_⟩
  have hpt : p ∈ tall := ⟨hp, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  have h3 : gp P i p ∉ K := fun hc => by
    have h4 : (0 : ℝ) < (gp P i p).im := hK hc
    rw [(gp_rail h i).real p hp hr] at h4
    exact lt_irrefl _ h4
  exact (((gp_rail h i).cont p hpt).mono box_tall).tendsto.eventually (hKc.isClosed.isOpen_compl.mem_nhds h3)

/-- The physical test. -/
theorem exists_phys (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) (i : Fin n)
    (φ : Test slab) : ∃ g : HTest, Mv (fc P.d) (off (e.map P.core)) (pushT P i φ) g ∧
      tsupport g ⊆ gf P i '' points slab ∧ ∀ z ∈ points slab, g (gf P i z) * ‖deriv (gf P i) z‖ ^ 2 = φ z := by
  obtain ⟨h1, h2⟩ := pushT_spec h i φ
  have h3 : tsupport (pushT P i φ : ℂ → ℝ) ⊆ off (e.map P.core) := h1.trans (by
    rintro _ ⟨z, hz, rfl⟩; exact gate_off h hd i (slab_box hz))
  have hD := (fc_diff h.1).mono (off_H (e.map P.core))
  have hI := (fc_inj h.1).mono (off_H (e.map P.core))
  obtain ⟨g, hg⟩ := mv_exists (isOpen_ofc _) hD hI (fun z hz => (fc_pt h.1 hz.1).2) h3
  refine ⟨g, hg, ?_, fun z hz => ?_⟩
  · refine (hg.tight hD fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_ofc _) hD hI hz).trans ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h1 hw
    exact ⟨z, hz, gf_eq h i (box_tall (slab_box hz))⟩
  · have hz' := slab_box hz
    have e1 : gf P i =ᶠ[𝓝 z] fc P.d ∘ gp P i := by
      filter_upwards [(isOpen_box isOpen_J 0 1).mem_nhds hz'] with w hw using gf_eq h i (box_tall hw)
    have h4 := gate_off h hd i hz'
    rw [e1.deriv_eq, gf_eq h i (box_tall hz'),
      deriv_comp z ((fc_diff h.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds h4.1))
        ((gp_rail h i).diff.differentiableAt ((isOpen_box isOpen_J 0 1).mem_nhds hz')),
      norm_mul, mul_pow, ← mul_assoc, hg.eq _ h4, h2 z hz]

theorem Lam_val {M : ℕ} (ψ : Fin M → HTest) (u : Fin M → ℝ) (y : ℂ) : Lam ψ u y = ∑ a, u a * ψ a y := by
  classical
  have key : ∀ s : Finset (Fin M), (∑ a ∈ s, u a • ψ a : HTest) y = ∑ a ∈ s, u a * ψ a y := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  exact key Finset.univ

theorem Mv_sum {f : ℂ → ℂ} {S : Set ℂ} {M : ℕ} {φ ψ : Fin M → HTest} (h : ∀ a, Mv f S (φ a) (ψ a))
    (v : Fin M → ℝ) : Mv f S (Lam φ v) (Lam ψ v) := by
  classical
  have h0 : Mv f S 0 0 := ⟨by
    have : ((0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [this, tsupport_zero]; exact empty_subset _, by
    have : ((0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [this, tsupport_zero]; exact empty_subset _, fun z _ => zero_mul _⟩
  have key : ∀ s : Finset (Fin M), Mv f S (∑ a ∈ s, v a • φ a) (∑ a ∈ s, v a • ψ a) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).comb ih (v i)
  exact key Finset.univ

/-- **The law of finitely many values.** -/
theorem law_vals (h : P.valid N B δ) (hL : Law k P e K m) {M : ℕ} (x : Fin M → Fin n × Test slab)
    {g : Fin M → HTest} (hg : ∀ a, Mv (fc P.d) (off (e.map P.core)) (pushT P (x a).1 (x a).2) (g a)) :
    Gs ((K.map (obs k P)).map (vals x)) (fun a => ∫ z, Ei k P m (x a).1 z * (x a).2 z)
      fun v => greenCov (Qd P e) (Lam g v) (Lam g v) := by
  have := hL.prob
  obtain ⟨st, T, hf, hT, hc, hm, hφ⟩ := hL.run
  have hmo := measurable_obs (k := k) h
  have hmv := measurable_vals x
  have hp : ∀ i (φ : Test slab), tsupport (pushT P i φ : ℂ → ℝ) ⊆ off (e.map P.core) := fun i φ =>
    (pushT_spec h i φ).1.trans (by rintro _ ⟨z, hz, rfl⟩; exact gate_off h hL.off i (slab_box hz))
  set ψ : Fin M → HTest := fun a => pushT P (x a).1 (x a).2 with hψ
  have hI : ∀ (u : ℂ → ℝ) (φ : Test slab), ContinuousOn u (points slab) → Integrable fun z => u z * φ z :=
    fun u φ hu => by
      have h1 : IntegrableOn (fun z => u z * φ z) (tsupport φ) :=
        ((hu.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
          φ.hasCompactSupport
      rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
      · exact h1
      · intro z hz
        refine subset_tsupport _ fun h => hz ?_
        show u z * φ z = 0
        rw [h, mul_zero]
  have hE : ∀ a, ∫ z, Ei k P m (x a).1 z * (x a).2 z =
      (∫ y, m y * ψ a y) - chi k * ∫ z, lf P (x a).1 z * (x a).2 z := fun a => by
    rw [hψ, int_pushT h, ← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show (m _ - chi k * _) * _ = _
      ring
    · refine hI (fun z => m (gp P (x a).1 z)) _ ?_
      refine ContinuousOn.comp (t := off (e.map P.core)) ?_ (gp_diff h _).continuousOn
        fun z hz => gate_off h hL.off _ (slab_box hz)
      rw [hc]
      exact hm.harm.continuousOn
    · exact (hI _ _ (lf_cont h _)).const_mul _
  have hψs : ∀ a, tsupport (ψ a : ℂ → ℝ) ⊆ off (e.map P.core) := fun a => hp _ _
  have hsum : ∀ u : Fin M → ℝ, ∫ y, m y * Lam ψ u y = ∑ a, u a * ∫ y, m y * ψ a y := fun u => by
    have e1 : ∀ y, m y * Lam ψ u y = ∑ a, u a * (m y * ψ a y) := fun y => by
      rw [Lam_val, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [e1]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    · refine fun a _ => (int_mean (U := off (e.map P.core)) ?_ (hψs a)).const_mul _
      rw [hc]; exact hm.harm
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2
    ((Measure.isProbabilityMeasure_map_iff hmo.aemeasurable).2 inferInstance), fun u => ?_⟩
  have hcis := N11_1FinAff.measurable_cis u
  have hcis' : Measurable fun y : Row n => Complex.exp (((∑ j, u j * vals x y j : ℝ) : ℂ) * Complex.I) :=
    hcis.comp hmv
  rw [integral_map hmv.aemeasurable hcis.aestronglyMeasurable,
    integral_map hmo.aemeasurable hcis'.aestronglyMeasurable]
  set C : ℝ := ∑ a, u a * (chi k * ∫ z, lf P (x a).1 z * (x a).2 z) with hC
  have e2 : ∀ y : HField, Complex.exp (((∑ j, u j * vals x (obs k P y) j : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(C : ℂ) * Complex.I) * Complex.exp (Complex.I * ((y (Lam ψ u) : ℝ) : ℂ)) := fun y => by
    have : ∑ j, u j * vals x (obs k P y) j = y (Lam ψ u) - C := by
      rw [Lam_apply, map_sum, hC, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, ← mul_sub]
      congr 1
      exact obs_apply h _ _ _
    rw [this, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [e2]
  obtain ⟨-, -, h5⟩ := hφ (Lam ψ u) (Lam_supp hψs u)
  have h6 : (⨅ j : ℕ, N11_1FinKer.offCov st (min T (j : ℝ≥0∞)).toNNReal (Lam ψ u)) =
      greenCov (off (e.map P.core)) (Lam ψ u) (Lam ψ u) := by
    rw [hc, Lam_apply]
    refine offCov_lim hf hT Finset.univ (F := fun a => gp P (x a).1) (fun a => gp_gated h _) (fun a z hz => ?_)
      (fun a => ?_) (fun a => ?_) (fun a => ?_) fun a z hz => ?_
    · rw [cells_one] at hz
      rw [← hc]; exact gate_off h hL.off _ hz
    · rw [cpt_one, norm_ne_zero_iff]
      exact fun h0 => by
        have : (0 : ℝ) < (gp P (x a).1 rCenter).im := gp_up h (x a).1 center_box
        rw [h0] at this
        exact lt_irrefl _ this
    · rw [cpt_one, norm_ne_zero_iff]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_box isOpen_J 0 1) (gp_rail h _).diff
        ((gp_rail h _).inj.mono box_tall) center_box
    · rw [← hc]
      exact tsupport_smul' _ (hψs a)
    · have h7 : ψ a z ≠ 0 := (mul_ne_zero_iff.1 (show u a * ψ a z ≠ 0 from hz)).2
      exact image_mono slab_J ((pushT_spec h _ _).1 (subset_tsupport _ h7))
  have h7 : greenCov (off (e.map P.core)) (Lam ψ u) (Lam ψ u) = greenCov (Qd P e) (Lam g u) (Lam g u) :=
    ((Mv_sum hg u).cov (isOpen_ofc _) ((fc_diff h.1).mono (off_H _)) ((fc_inj h.1).mono (off_H _))
      (Mv_sum hg u)).symm
  rw [integral_const_mul, h5, h6, h7, hsum]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  have h8 : ∑ a, u a * ∫ z, Ei k P m (x a).1 z * (x a).2 z = (∑ a, u a * ∫ y, m y * ψ a y) - C := by
    rw [hC, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hE, mul_sub]
  rw [h8]
  push_cast
  ring

end IGBlueprint.Lib.N11_1RepNear
