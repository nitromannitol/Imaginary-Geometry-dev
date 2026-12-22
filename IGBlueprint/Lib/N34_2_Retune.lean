import IGBlueprint.S21Radial
import IGBlueprint.Lib.N21_2TurnGeometry
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_1DiskKernelsAll
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1DiskMean
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_2_Identify
import IGBlueprint.Lib.N24_2_Restart
import IGBlueprint.Lib.N34_2_Reciprocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N34_2

/-! ### General transport facts -/

/-- Conditional expectation commutes with a measurable change of the carrier
which exchanges the two conditioning σ-fields. -/
theorem condExp_equiv {X : Type} (G₁ G₂ : MeasurableSpace X) [mX : MeasurableSpace X]
    (κ : Measure X) [IsFiniteMeasure κ] (E : X ≃ᵐ X) (hG₁ : G₁ ≤ mX) (hG₂ : G₂ ≤ mX)
    (h₁ : G₁.comap E ≤ G₂) (h₂ : G₂.comap E.symm ≤ G₁) (f : X → ℂ)
    (hf : Integrable f (κ.map E)) :
    (fun x => ((κ.map E)[f|G₁]) (E x)) =ᵐ[κ] κ[f ∘ E|G₂] := by
  set g : X → ℂ := κ[f ∘ E|G₂] with hg
  have hfE : Integrable (f ∘ E) κ := (integrable_map_equiv E f).1 hf
  have hsymm : (κ.map E).map E.symm = κ := by
    rw [Measure.map_map E.symm.measurable E.measurable]
    simp
  have hgint : Integrable (g ∘ E.symm) (κ.map E) := by
    refine (integrable_map_equiv E (g ∘ E.symm)).2 ?_
    have : (g ∘ E.symm) ∘ E = g := by
      funext x
      simp
    rw [this]
    exact integrable_condExp
  have hgm : StronglyMeasurable[G₁] (g ∘ E.symm) := by
    have hgs : StronglyMeasurable[G₂] g := stronglyMeasurable_condExp
    have hE : @Measurable X X G₁ G₂ E.symm := fun s hs => h₂ _ ⟨s, hs, rfl⟩
    exact hgs.comp_measurable hE
  have hkey : (g ∘ E.symm) =ᵐ[κ.map E] (κ.map E)[f|G₁] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG₁ hf (fun s _ _ => hgint.integrableOn) ?_
      hgm.aestronglyMeasurable
    intro s hs _
    have hs' : MeasurableSet[G₂] (E ⁻¹' s) := h₁ _ ⟨s, hs, rfl⟩
    rw [setIntegral_map_equiv E, setIntegral_map_equiv E]
    have : (fun x => (g ∘ E.symm) (E x)) = g := by
      funext x
      simp
    rw [this, hg, setIntegral_condExp hG₂ hfE hs']
    rfl
  have h3 := (E.measurableEmbedding.ae_map_iff (μ := κ)
    (p := fun y => (g ∘ E.symm) y = ((κ.map E)[f|G₁]) y)).1 hkey
  filter_upwards [h3] with x hx
  rw [← hx]
  simp

/-- A recorded σ-field pulls back to a recorded σ-field when the new record is
read measurably from the old one. -/
theorem readSigma_comap_le {X U V : Type} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace V] (κ : Measure X) (E : X ≃ᵐ X) (F : X → U) (F' : X → V) (g : V → U)
    (hg : Measurable g) (he : (fun x => F (E x)) =ᵐ[κ] fun x => g (F' x)) :
    (readSigma (κ.map E) F).comap E ≤ readSigma κ F' := by
  unfold readSigma
  rw [MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨A, ⟨hA, B, ⟨C, hC, hCB⟩, hAB⟩, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨E.measurable hA, (fun x => g (F' x)) ⁻¹' C, ⟨g ⁻¹' C, hg hC, rfl⟩, ?_⟩
  have h1 := (E.measurableEmbedding.ae_map_iff (μ := κ) (p := fun y => y ∈ A ↔ y ∈ B)).1 hAB
  filter_upwards [h1, he] with x hx hxe
  change E x ∈ A ↔ g (F' x) ∈ C
  rw [hx, ← hCB, ← hxe]
  rfl

theorem readSigma_le_top {X U : Type} [mX : MeasurableSpace X] [MeasurableSpace U] (κ : Measure X)
    (F : X → U) : readSigma κ F ≤ mX :=
  MeasurableSpace.generateFrom_le fun _ h => h.1

/-! ### The full-turn change of coordinates -/

private theorem shift_add_shift {U : Window} (h : Fld U) (c : ℝ) :
    shift (shift h c) (-c) = h := by
  unfold shift
  rw [add_assoc]
  have : regular U (fun _ => c) + regular U (fun _ => -c) = 0 := by
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [ContinuousLinearMap.add_apply, IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const c),
      IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const (-c)),
      ContinuousLinearMap.zero_apply]
    simp only [neg_mul, integral_neg, add_neg_cancel]
  rw [this, add_zero]

/-- Translate the field by a constant. -/
def shiftEquiv (c : ℝ) : DiskField ≃ᵐ DiskField where
  toFun h := shift h c
  invFun h := shift h (-c)
  left_inv h := shift_add_shift h c
  right_inv h := by
    have := shift_add_shift h (-c)
    rwa [neg_neg] at this
  measurable_toFun := IGBlueprint.Lib.N25_2.measurable_add_fld _
  measurable_invFun := IGBlueprint.Lib.N25_2.measurable_add_fld _

private theorem turnRadial_neg (c : ℝ) (r : Radial) :
    IGBlueprint.Lib.N21_2.turnRadial (-c) (IGBlueprint.Lib.N21_2.turnRadial c r) = r := by
  obtain ⟨W, V, life⟩ := r
  unfold IGBlueprint.Lib.N21_2.turnRadial IGBlueprint.Lib.N20_1R.Sh
  simp only [Radial.mk.injEq, and_true]
  refine ⟨funext fun t => by ring, funext fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    funext t
    simp
  · simp [hi]

/-- Turn both active angles of a radial path. -/
def turnEquiv (c : ℝ) : Radial ≃ᵐ Radial where
  toFun := IGBlueprint.Lib.N21_2.turnRadial c
  invFun := IGBlueprint.Lib.N21_2.turnRadial (-c)
  left_inv := turnRadial_neg c
  right_inv r := by
    have := turnRadial_neg (-c) r
    rwa [neg_neg] at this
  measurable_toFun := IGBlueprint.Lib.N21_2.measurable_turnRadial c
  measurable_invFun := IGBlueprint.Lib.N21_2.measurable_turnRadial (-c)

/-- The turn of the retained history. -/
def turnPast (c : ℝ) (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) :
    (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ :=
  (fun u => p.1 u + c, fun i u => if i = 0 then p.2.1 0 u + c else p.2.1 i u, p.2.2)

theorem measurable_turnPast (c : ℝ) : Measurable (turnPast c) := by
  have h1 : Measurable fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => fun u => p.1 u + c := by
    refine Measurable.of_eval fun u => ?_
    have h3 : Measurable fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => p.1 u :=
      (measurable_pi_apply u).comp measurable_fst
    exact h3.add_const c
  have h2 : Measurable fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ =>
      fun (i : ℕ) (u : ℝ≥0) => if i = 0 then p.2.1 0 u + c else p.2.1 i u := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun u => ?_
    by_cases hi : i = 0
    · simp only [hi, if_true]
      have hm : Measurable (fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => p.2.1 0 u) :=
        (measurable_pi_apply u).comp ((measurable_pi_apply 0).comp measurable_snd.fst)
      exact hm.add_const c
    · simp only [if_neg hi]
      exact (measurable_pi_apply u).comp ((measurable_pi_apply i).comp measurable_snd.fst)
  exact h1.prodMk (h2.prodMk measurable_snd.snd)

theorem past_turn (c : ℝ) (r : Radial) (t : ℝ≥0) :
    (IGBlueprint.Lib.N21_2.turnRadial c r).past t = turnPast c (r.past t) := by
  unfold Radial.past turnPast IGBlueprint.Lib.N21_2.turnRadial IGBlueprint.Lib.N20_1R.Sh
  refine Prod.ext rfl (Prod.ext (funext fun i => funext fun u => ?_) rfl)
  by_cases hi : i = 0 <;> simp [hi]

/-! ### Record stops -/

theorem recordStop_turn {ν : Measure Radial} {c : ℝ} {τ : Radial → ℝ≥0}
    (h : RecordStop (ν.map (turnEquiv c)) Radial.past τ) :
    RecordStop ν Radial.past (fun r => τ (turnEquiv c r)) := by
  refine ⟨h.1.comp_measurable (turnEquiv c).measurable, fun t => ?_⟩
  obtain ⟨B, ⟨C, hC, hCB⟩, hAB⟩ := h.2 t
  refine ⟨(fun r : Radial => r.past t) ⁻¹' (turnPast c ⁻¹' C),
    ⟨turnPast c ⁻¹' C, measurable_turnPast c hC, rfl⟩, ?_⟩
  have h1 := ((turnEquiv c).measurableEmbedding.ae_map_iff (μ := ν)
    (p := fun y => y ∈ {ω | τ ω ≤ t} ↔ y ∈ B)).1 hAB
  filter_upwards [h1] with r hr
  refine hr.trans ?_
  rw [← hCB]
  change (IGBlueprint.Lib.N21_2.turnRadial c r).past t ∈ C ↔ turnPast c (r.past t) ∈ C
  rw [past_turn]

/-! ### The harmonic data after a full turn -/

private theorem harmonic_reciprocal (w v ρ q C : ℝ) (z : ℂ) :
    (CircleWord.reciprocal w v ρ).harmonic q C z =
      C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg -
        ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  unfold CircleWord.harmonic
  change C - (w + (∑ i : Fin 1, ρ * v) / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg -
    (∑ i : Fin 1, ρ / Real.sqrt q * (1 - z * cis (-v)).arg) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]

private theorem cis_turn (x : ℝ) (i : ℤ) : cis (-(x + 2 * π * i)) = cis (-x) := by
  rw [show -(x + 2 * π * i) = -x + 2 * π * ((-i : ℤ) : ℝ) by push_cast; ring,
    IGBlueprint.Lib.N21_2.cis_add, IGBlueprint.Lib.N21_2.cis_int, mul_one]

private theorem harmonic_turn (p : Seed) (hq : 0 < p.q) (w v : ℝ) (i : ℤ) (z : ℂ) :
    (CircleWord.reciprocal (w + 2 * π * i) (v + 2 * π * i) p.ρ).harmonic p.q p.C z =
      (CircleWord.reciprocal w v p.ρ).harmonic p.q (p.C + p.P) z + (-p.P - (i : ℝ) * p.r) := by
  rw [harmonic_reciprocal, harmonic_reciprocal, cis_turn, cis_turn]
  have hr : p.r = π * (p.ρ + 2) / Real.sqrt p.q := by
    unfold Seed.r lam InteractingSLE.sleLambda
    ring
  have hs : Real.sqrt p.q ≠ 0 := Real.sqrt_ne_zero'.2 hq
  rw [hr]
  field_simp
  ring

private theorem atCut_reciprocal' (p : Seed) (w v : ℝ) (r : Radial) (t : ℝ≥0) :
    r.atCut (CircleWord.reciprocal w v p.ρ) t =
      CircleWord.reciprocal (r.W t) (r.V 0 t) p.ρ := rfl

private theorem survivorMean_turn (p : Seed) (hq : 0 < p.q) (w v : ℝ) (i : ℤ) (r : Radial)
    (t : ℝ≥0) (z : ℂ) :
    (IGBlueprint.Lib.N21_2.turnRadial (2 * π * i) r).survivorMean
        (CircleWord.reciprocal (w + 2 * π * i) (v + 2 * π * i) p.ρ) p.q p.b p.C t z =
      r.survivorMean (CircleWord.reciprocal w v p.ρ) p.q p.b (p.C + p.P) t z +
        (-p.P - (i : ℝ) * p.r) := by
  unfold Radial.survivorMean
  rw [IGBlueprint.Lib.N21_2.turnRadial_dom, IGBlueprint.Lib.N21_2.turnRadial_g,
    atCut_reciprocal', atCut_reciprocal']
  have h1 : (IGBlueprint.Lib.N21_2.turnRadial (2 * π * i) r).W t = r.W t + 2 * π * i := rfl
  have h2 : (IGBlueprint.Lib.N21_2.turnRadial (2 * π * i) r).V 0 t = r.V 0 t + 2 * π * i := by
    simp [IGBlueprint.Lib.N21_2.turnRadial, IGBlueprint.Lib.N20_1R.Sh]
  have h3 : (CircleWord.reciprocal (w + 2 * π * i) (v + 2 * π * i) p.ρ).strength p.q =
      (CircleWord.reciprocal w v p.ρ).strength p.q := rfl
  simp only [h1, h2, h3, harmonic_turn p hq]
  ring

/-! ### Remainders and coefficients -/

private theorem regular_add_const {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (c : ℝ) :
    regular dWin (fun z => m z + c) = regular dWin m + regular dWin (fun _ => c) := by
  have hc : LocallyIntegrableOn (fun _ : ℂ => c) (points dWin) := locallyIntegrableOn_const c
  have hmc : LocallyIntegrableOn (fun z => m z + c) (points dWin) := hm.add hc
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  have hint (f : ℂ → ℝ) (hf : LocallyIntegrableOn f (points dWin)) :
      Integrable (fun z => f z * φ z) := by
    have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
    have h1 : IntegrableOn (fun z => φ z • f z) (tsupport φ) :=
      (hf.integrableOn_compact_subset φ.tsupport_subset hK).continuousOn_smul
        φ.continuous.continuousOn hK
    have h2 : IntegrableOn (fun z => f z * φ z) (tsupport φ) := by
      simpa only [smul_eq_mul, mul_comm] using h1
    exact (integrableOn_iff_integrable_of_support_subset
      (fun z hz => subset_tsupport _ ((right_ne_zero_of_mul (Function.mem_support.1 hz))))).1 h2
  rw [ContinuousLinearMap.add_apply, IGBlueprint.Lib.N25_2.regular_apply hmc,
    IGBlueprint.Lib.N25_2.regular_apply hm, IGBlueprint.Lib.N25_2.regular_apply hc,
    ← integral_add (hint m hm) (hint _ hc)]
  congr 1
  funext z
  ring

private theorem coefficients_shift {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (c : ℝ)
    {n : ℕ} (v : Fin n → Test dWin) (h : DiskField) :
    coefficients v (fun z => m z + c) (shift h c) = coefficients v m h := by
  funext i
  unfold coefficients shift
  rw [regular_add_const hm c, add_sub_add_right_eq_sub]

private theorem remainder_shift {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (c : ℝ)
    {n : ℕ} (v : Fin n → Test dWin) (h : DiskField) :
    remainder v (fun z => m z + c) (shift h c) = shift (remainder v m h) c := by
  unfold remainder
  rw [coefficients_shift hm c]
  unfold shift
  abel

private theorem measurable_coefficients (m : ℂ → ℝ) {n : ℕ} (v : Fin n → Test dWin) (i : Fin n) :
    Measurable fun h : DiskField => coefficients v m h i := by
  have h1 : Measurable fun h : DiskField => h - regular dWin m :=
    IGBlueprint.Lib.N25_2.measurable_sub_fld _
  exact (LQGMetric.measurable_distOn_apply _).comp h1

private theorem measurable_remainder (m : ℂ → ℝ) {n : ℕ} (v : Fin n → Test dWin) :
    Measurable (remainder v m : DiskField → DiskField) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have he : (fun h : DiskField => remainder v m h φ) =
      fun h => h φ - ∑ i, coefficients v m h i * regular dWin (v i) φ := by
    funext h
    unfold remainder
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
    rfl
  rw [he]
  exact (LQGMetric.measurable_distOn_apply φ).sub
    (Finset.measurable_sum _ fun i _ => (measurable_coefficients m v i).mul_const _)

private theorem measurable_cis : Measurable cis :=
  Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.mul_const Complex.I)

private theorem integrable_cis {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) : Integrable (fun x => cis (f x)) μ :=
  Integrable.of_bound (measurable_cis.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I])

/-! ### Card 30 -/

/-- 34.2, card 30. Turning both entrance angles by full turns moves the disk
kernel by the same turn of the path and a constant shift of the field. -/
theorem Retune {p : Seed} (hp : p.good) (w v : ℝ) (hw : w - v ∈ Icc 0 fullTurn) (i : ℤ) :
    let a := CircleWord.reciprocal w v p.ρ
    let b := CircleWord.reciprocal (w + i * fullTurn) (v + i * fullTurn) p.ρ
    let T := fun x : DiskPair =>
      ((⟨fun t => x.1.W t + i * fullTurn,
        fun l t => if l = 0 then x.1.V 0 t + i * fullTurn else 0,
        x.1.life⟩ : Radial), shift x.2 (-p.P - (i : ℝ) * p.r))
    (diskK p.q p.b (p.C + p.P) a).map T = diskK p.q p.b p.C b := by
  intro a b T
  have hq : 0 < p.q := hp.1
  have hcT : (i : ℝ) * fullTurn = 2 * π * i := by
    unfold fullTurn
    ring
  set c : ℝ := 2 * π * i with hc
  set c' : ℝ := -p.P - (i : ℝ) * p.r with hc'
  have hb_eq : b = CircleWord.reciprocal (w + c) (v + c) p.ρ := by
    change CircleWord.reciprocal (w + i * fullTurn) (v + i * fullTurn) p.ρ = _
    rw [hcT]
  have hgap (x y : ℝ) (hxy : x - y ∈ Icc 0 (2 * π)) :
      (CircleWord.reciprocal x y p.ρ).ordered := by
    have he (j : (CircleWord.reciprocal x y p.ρ).Idx) :
        (CircleWord.reciprocal x y p.ρ).gap j = y + 2 * π * ((1 : ℤ) : ℝ) - x := by
      have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst this
      rfl
    refine ⟨fun j k _ => ?_, fun j => ?_⟩
    · rw [he j, he k]
    · rw [he j]
      push_cast
      exact ⟨by linarith [hxy.2], by linarith [hxy.1]⟩
  have hw' : w - v ∈ Icc 0 (2 * π) := hw
  have hao : a.ordered := hgap w v hw'
  have hbo : (CircleWord.reciprocal (w + c) (v + c) p.ρ).ordered :=
    hgap _ _ (by rwa [show w + c - (v + c) = w - v by ring])
  have hal : a.legal := legal_reciprocal hp.2 w v hao
  have hbl : (CircleWord.reciprocal (w + c) (v + c) p.ρ).legal := legal_reciprocal hp.2 _ _ hbo
  have hex (C : ℝ) : ∃ L, DiskKernels p.q p.b C L :=
    IGBlueprint.Lib.N21_1Pair.exists_diskKernels_all p.q p.b C hq
  have hsurv (C : ℝ) {d : CircleWord} (hd : d.legal) :
      DiskSurvival p.q p.b C d (diskK p.q p.b C d) :=
    IGBlueprint.Lib.N24_1.diskSurvival_of_diskKernels hq (Classical.epsilon_spec (hex C)) hd
  set κ := diskK p.q p.b (p.C + p.P) a with hκdef
  have hκ : DiskSurvival p.q p.b (p.C + p.P) a κ := hsurv _ hal
  haveI : IsProbabilityMeasure κ := hκ.1
  set E : DiskPair ≃ᵐ DiskPair := (turnEquiv c).prodCongr (shiftEquiv c') with hE
  -- the radial marginal
  have hrad : κ.map Prod.fst = radial p.q (p.b / Real.sqrt p.q) a := hκ.2.1.1
  have hspec {d : CircleWord} (hd : d.ordered) :
      RadialLaw p.q (p.b / Real.sqrt p.q) d (radial p.q (p.b / Real.sqrt p.q) d) :=
    Classical.epsilon_spec
      (IGBlueprint.Lib.N21_1Pair.existsUnique_radialLaw_all hq hd).exists
  -- the coordinates which are unused vanish
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hpad : ∀ᵐ x ∂κ, (Continuous x.1.W ∧ ∀ l, Continuous (x.1.V l)) ∧
      ∀ l : ℕ, l ≠ 0 → x.1.V l = fun _ => 0 := by
    let S : Set Radial := {r | (Continuous r.W ∧ ∀ l, Continuous (r.V l)) ∧
      ∀ (l k : ℕ), r.V (l + 1) (u k) = 0}
    have hS : MeasurableSet S := by
      have hm := IGBlueprint.Lib.RadTransfer.measurable_obs
      have hbit : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ l, Continuous (r.V l)} := by
        have h1 : Measurable fun r : Radial =>
            decide (Continuous r.W ∧ ∀ l, Continuous (r.V l)) :=
          (comap_measurable (fun r : Radial => (r.W, r.V, r.life,
            decide (Continuous r.W ∧ ∀ l, Continuous (r.V l))))).snd.snd.snd
        have h2 := h1 (measurableSet_singleton true)
        simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using h2
      refine hbit.inter ?_
      have : {r : Radial | ∀ (l k : ℕ), r.V (l + 1) (u k) = 0} =
          ⋂ (l : ℕ) (k : ℕ), {r : Radial | r.V (l + 1) (u k) = 0} := by
        ext r
        simp
      change MeasurableSet {r : Radial | ∀ (l k : ℕ), r.V (l + 1) (u k) = 0}
      rw [this]
      refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun k => ?_
      exact measurableSet_eq_fun
        ((measurable_pi_apply (u k)).comp ((measurable_pi_apply (l + 1)).comp hm.snd.fst))
        measurable_const
    have hae : ∀ᵐ r ∂radial p.q (p.b / Real.sqrt p.q) a, r ∈ S := by
      obtain ⟨e, F, X, B, hs, hl⟩ := hspec hao
      rw [← hl.2]
      refine (ae_map_iff hl.1 hS).2 (hs.2.2.2.2.mono fun ω hsol => ?_)
      obtain ⟨⟨hW, hV, hz, -⟩, -⟩ := hsol
      refine ⟨⟨hW, hV⟩, fun l k => ?_⟩
      rw [hz (l + 1) (by change 1 ≤ l + 1; omega)]
    rw [← hrad] at hae
    have := ae_of_ae_map measurable_fst.aemeasurable hae
    filter_upwards [this] with x hx
    refine ⟨hx.1, fun l hl => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    exact (hx.1.2 (m + 1)).ext_on hu continuous_const (by
      rintro _ ⟨k, rfl⟩
      exact hx.2 m k)
  have hTE : T =ᵐ[κ] E := by
    filter_upwards [hpad] with x hx
    have h1 : (T x).1 = (E x).1 := by
      change (⟨fun t => x.1.W t + i * fullTurn,
        fun l t => if l = 0 then x.1.V 0 t + i * fullTurn else 0, x.1.life⟩ : Radial) =
          IGBlueprint.Lib.N21_2.turnRadial c x.1
      unfold IGBlueprint.Lib.N21_2.turnRadial IGBlueprint.Lib.N20_1R.Sh
      simp only [hcT, Radial.mk.injEq, and_true, true_and]
      funext l
      by_cases hl : l = 0
      · simp [hl]
      · simp only [if_neg hl]
        exact (hx.2 l hl).symm
    exact Prod.ext h1 rfl
  rw [Measure.map_congr hTE, hb_eq]
  set J := κ.map E with hJdef
  set d := CircleWord.reciprocal (w + c) (v + c) p.ρ with hddef
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 inferInstance
  have hEJ : J.map E.symm = κ := by
    rw [hJdef, Measure.map_map E.symm.measurable E.measurable]
    simp
  have haei (P : DiskPair → Prop) : (∀ᵐ y ∂J, P y) ↔ ∀ᵐ x ∂κ, P (E x) :=
    E.measurableEmbedding.ae_map_iff
  set ma := a.harmonic p.q (p.C + p.P) with hma
  have hmaint : LocallyIntegrableOn ma (points dWin) :=
    IGBlueprint.Lib.N21_1Pair.locallyIntegrable_diskHarmonic a p.q (p.C + p.P)
  have hmb : d.harmonic p.q p.C = fun z => ma z + c' := by
    funext z
    exact harmonic_turn p hq w v i z
  have hmbint : LocallyIntegrableOn (fun z => ma z + c') (points dWin) :=
    hmaint.add (locallyIntegrableOn_const c')
  have hcoup : Coupling J (radial p.q (p.b / Real.sqrt p.q) d)
      (gffLaw dWin (d.harmonic p.q p.C)) := by
    constructor
    · have h1 : J.map Prod.fst = (κ.map Prod.fst).map (IGBlueprint.Lib.N21_2.turnRadial c) := by
        rw [hJdef, Measure.map_map measurable_fst E.measurable,
          Measure.map_map (IGBlueprint.Lib.N21_2.measurable_turnRadial c) measurable_fst]
        rfl
      rw [h1, hrad]
      exact IGBlueprint.Lib.N21_1Pair.radialLaw_unique hq
        (IGBlueprint.Lib.N21_2.turnRadial_radialLaw (c := c) (k := 1) (hspec hao)) (hspec hbo)
    · have h1 : J.map Prod.snd = (κ.map Prod.snd).map (fun h => shift h c') := by
        rw [hJdef, Measure.map_map measurable_snd E.measurable,
          Measure.map_map (show Measurable (fun h : DiskField => shift h c') from (shiftEquiv c').measurable)
            measurable_snd]
        rfl
      rw [h1, hκ.2.1.2, hmb, IGBlueprint.Lib.N21_1Pair.diskGffLaw_eq_map_add hmbint,
        IGBlueprint.Lib.N21_1Pair.diskGffLaw_eq_map_add hmaint,
        Measure.map_map (show Measurable (fun h : DiskField => shift h c') from (shiftEquiv c').measurable)
          (IGBlueprint.Lib.N25_2.measurable_add_fld _),
        regular_add_const hmaint c']
      congr 1
      funext h
      exact add_assoc _ _ _
  have hlife : ∀ᵐ y ∂J, y.1.life = ⊤ := (haei _).2 hκ.2.2.1
  have hJ : DiskSurvival p.q p.b p.C d J := by
    refine ⟨inferInstance, hcoup, hlife, fun τ hτ => ?_⟩
    intro recd A
    set τ' : Radial → ℝ≥0 := fun r => τ (turnEquiv c r) with hτ'
    have hstop : RecordStop (κ.map Prod.fst) Radial.past τ' := by
      refine recordStop_turn (c := c) ?_
      have h1 : (κ.map Prod.fst).map (turnEquiv c) = J.map Prod.fst := by
        rw [hJdef, Measure.map_map measurable_fst E.measurable,
          Measure.map_map (turnEquiv c).measurable measurable_fst]
        rfl
      rw [h1]
      exact hτ
    obtain ⟨hproj, hchar⟩ := hκ.2.2.2 τ' hstop
    set recda := fun x : DiskPair => x.1.record a (τ' x.1) with hrecda
    set Aa := fun x : DiskPair => x.1.dom (τ' x.1) with hAa
    have hA (x : DiskPair) : A (E x) = Aa x := by
      change (IGBlueprint.Lib.N21_2.turnRadial c x.1).dom (τ' x.1) = x.1.dom (τ' x.1)
      rw [hc, IGBlueprint.Lib.N21_2.turnRadial_dom]
    have hg (e x y : ℝ) : Measurable fun z : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) ×
        CircleWord => (z.1, turnPast e z.2.1,
          CircleWord.reciprocal (z.2.2.w + e) (IGBlueprint.Lib.RMk.headV z.2.2 + e) p.ρ) := by
      have hwm : Measurable fun z : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) ×
          CircleWord => z.2.2 := measurable_snd.snd
      refine measurable_fst.prodMk (((measurable_turnPast e).comp measurable_snd.fst).prodMk ?_)
      exact (IGBlueprint.Lib.N21_3.measurable_reciprocal p.ρ).comp
        (((IGBlueprint.Lib.RMk.measurable_cw.comp hwm).add_const e).prodMk
          ((IGBlueprint.Lib.RMk.measurable_headV.comp hwm).add_const e))
    have h1 : (readSigma J recd).comap E ≤ readSigma κ recda := by
      refine readSigma_comap_le κ E recd recda _ (hg c 0 0) (ae_of_all _ fun x => ?_)
      change (τ' x.1, (IGBlueprint.Lib.N21_2.turnRadial c x.1).past (τ' x.1),
          (IGBlueprint.Lib.N21_2.turnRadial c x.1).atCut d (τ' x.1)) =
        (τ' x.1, turnPast c (x.1.past (τ' x.1)),
          CircleWord.reciprocal (x.1.W (τ' x.1) + c) (x.1.V 0 (τ' x.1) + c) p.ρ)
      rw [past_turn]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      rw [hddef, atCut_reciprocal']
      congr 1
    have h2 : (readSigma κ recda).comap E.symm ≤ readSigma J recd := by
      have hh := readSigma_comap_le J E.symm recda recd _ (hg (-c) 0 0)
        (ae_of_all _ fun y => by
          have hτy : τ' (E.symm y).1 = τ y.1 := by
            change τ (turnEquiv c ((turnEquiv c).symm y.1)) = τ y.1
            rw [MeasurableEquiv.apply_symm_apply]
          change (τ' (E.symm y).1, (E.symm y).1.past (τ' (E.symm y).1),
              (E.symm y).1.atCut a (τ' (E.symm y).1)) =
            (τ y.1, turnPast (-c) (y.1.past (τ y.1)),
              CircleWord.reciprocal (y.1.W (τ y.1) + -c) (y.1.V 0 (τ y.1) + -c) p.ρ)
          rw [hτy]
          change (τ y.1, (IGBlueprint.Lib.N21_2.turnRadial (-c) y.1).past (τ y.1),
              (IGBlueprint.Lib.N21_2.turnRadial (-c) y.1).atCut a (τ y.1)) = _
          rw [past_turn]
          refine Prod.ext rfl (Prod.ext rfl ?_)
          change (IGBlueprint.Lib.N21_2.turnRadial (-c) y.1).atCut
            (CircleWord.reciprocal w v p.ρ) (τ y.1) = _
          rw [atCut_reciprocal']
          congr 1)
      rwa [hEJ] at hh
    have hGa : readSigma κ recda ≤ (inferInstance : MeasurableSpace DiskPair) := readSigma_le_top _ _
    have hGb : readSigma J recd ≤ (inferInstance : MeasurableSpace DiskPair) := readSigma_le_top _ _
    refine ⟨?_, fun φ => ?_⟩
    · intro n vv hvv uu
      set Y : DiskPair → ℂ :=
        fun x => cis (∑ j, uu j * coefficients vv (d.harmonic p.q p.C) x.2 j) with hYdef
      set Y1 : DiskPair → ℂ := fun x => cis (∑ j, uu j * coefficients vv ma x.2 j) with hY1
      change ∀ᵐ x ∂J, (∀ j, tsupport (vv j) ⊆ A x) →
        (J[Y|readSigma J recd ⊔ observed (remainder vv (d.harmonic p.q p.C) ∘ Prod.snd)]) x =
          charGaussian 0 (∑ j, uu j ^ 2)
      rw [hmb]
      have hbase : ∀ᵐ x ∂κ, (∀ j, tsupport (vv j) ⊆ Aa x) →
          (κ[Y1|readSigma κ recda ⊔ observed (remainder vv ma ∘ Prod.snd)]) x =
            charGaussian 0 (∑ j, uu j ^ 2) := hproj n vv hvv uu
      have hrem (x : DiskPair) : remainder vv (fun z => ma z + c') (E x).2 =
          shift (remainder vv ma x.2) c' := remainder_shift hmaint c' vv x.2
      have hcoef (x : DiskPair) : coefficients vv (fun z => ma z + c') (E x).2 =
          coefficients vv ma x.2 := coefficients_shift hmaint c' vv x.2
      have h3 : (readSigma J recd ⊔ observed (remainder vv (fun z => ma z + c') ∘ Prod.snd)).comap E ≤
          readSigma κ recda ⊔ observed (remainder vv ma ∘ Prod.snd) := by
        rw [MeasurableSpace.comap_sup]
        refine sup_le (h1.trans le_sup_left) (le_trans ?_ le_sup_right)
        unfold observed
        rw [MeasurableSpace.comap_comp]
        have he : (remainder vv (fun z => ma z + c') ∘ Prod.snd) ∘ E =
            (shiftEquiv c') ∘ (remainder vv ma ∘ Prod.snd) := funext hrem
        rw [he, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (shiftEquiv c').measurable.comap_le
      have h4 : (readSigma κ recda ⊔ observed (remainder vv ma ∘ Prod.snd)).comap E.symm ≤
          readSigma J recd ⊔ observed (remainder vv (fun z => ma z + c') ∘ Prod.snd) := by
        rw [MeasurableSpace.comap_sup]
        refine sup_le (h2.trans le_sup_left) (le_trans ?_ le_sup_right)
        unfold observed
        rw [MeasurableSpace.comap_comp]
        have he : (remainder vv ma ∘ Prod.snd) ∘ E.symm =
            (shiftEquiv c').symm ∘ (remainder vv (fun z => ma z + c') ∘ Prod.snd) := by
          funext y
          have h5 := hrem (E.symm y)
          rw [E.apply_symm_apply] at h5
          change remainder vv ma (E.symm y).2 =
            (shiftEquiv c').symm (remainder vv (fun z => ma z + c') y.2)
          rw [h5]
          exact ((shiftEquiv c').symm_apply_apply _).symm
        rw [he, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (shiftEquiv c').symm.measurable.comap_le
      have hJ1le : readSigma κ recda ⊔ observed (remainder vv ma ∘ Prod.snd) ≤
          (inferInstance : MeasurableSpace DiskPair) :=
        sup_le hGa ((measurable_remainder ma vv).comp measurable_snd).comap_le
      have hJσle : readSigma J recd ⊔ observed (remainder vv (fun z => ma z + c') ∘ Prod.snd) ≤
          (inferInstance : MeasurableSpace DiskPair) :=
        sup_le hGb ((measurable_remainder _ vv).comp measurable_snd).comap_le
      have hYint : Integrable Y J :=
        integrable_cis J (Finset.measurable_sum _ fun j _ =>
          ((measurable_coefficients _ vv j).comp measurable_snd).const_mul _)
      have hYE : Y ∘ E = Y1 := by
        funext x
        change cis (∑ j, uu j * coefficients vv (d.harmonic p.q p.C) (E x).2 j) = _
        rw [hmb, hcoef]
      have htr := condExp_equiv _ _ κ E hJσle hJ1le h3 h4 Y hYint
      rw [hYE] at htr
      refine (haei _).2 ?_
      filter_upwards [hbase, htr] with x hx hxt hsupp
      rw [hxt]
      exact hx fun j => (hsupp j).trans (hA x).le
    · set k : ℂ := cis (c' * mass φ) with hk
      set Ya : DiskPair → ℂ := fun x => cis (x.2 φ) with hYa
      set Yb : DiskPair → ℂ := fun y => cis (y.2 φ) with hYb
      have hYint : Integrable Yb J :=
        integrable_cis J ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
      have hYE : Yb ∘ E = k • Ya := by
        funext x
        change cis (shift x.2 c' φ) = k * cis (x.2 φ)
        have : shift x.2 c' φ = x.2 φ + c' * mass φ := by
          unfold shift
          rw [ContinuousLinearMap.add_apply,
            IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const c')]
          unfold mass
          rw [integral_const_mul]
        rw [this, IGBlueprint.Lib.N21_2.cis_add, mul_comm]
      have htr := condExp_equiv (readSigma J recd) (readSigma κ recda) κ E hGb hGa h1 h2 Yb hYint
      rw [hYE] at htr
      refine (haei _).2 ?_
      filter_upwards [htr, condExp_smul (μ := κ) k Ya (readSigma κ recda), hchar φ, hpad]
        with x hxt hxs hx hxc hsupp
      have hsupp' : tsupport φ ⊆ Aa x := hsupp.trans (hA x).le
      change ((κ.map E)[Yb|readSigma (κ.map E) recd]) (E x) = _
      rw [hxt, hxs, Pi.smul_apply, hx hsupp', hA x]
      have hsm : ∀ z, (E x).1.survivorMean d p.q p.b p.C (τ (E x).1) z =
          x.1.survivorMean a p.q p.b (p.C + p.P) (τ' x.1) z + c' := by
        intro z
        exact survivorMean_turn p hq w v i x.1 (τ' x.1) z
      have hag : against ((E x).1.survivorMean d p.q p.b p.C (τ (E x).1)) φ =
          against (x.1.survivorMean a p.q p.b (p.C + p.P) (τ' x.1)) φ + c' * mass φ := by
        have hcont : ContinuousOn (x.1.survivorMean a p.q p.b (p.C + p.P) (τ' x.1))
            (x.1.dom (τ' x.1)) := fun z hz =>
          (IGBlueprint.Lib.N21_1Pair.survivorMean_harmonic x.1 hxc.1.1 a p.q p.b (p.C + p.P)
            (τ' x.1) z hz).1.continuousAt.continuousWithinAt
        have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
        have hint : Integrable fun z =>
            x.1.survivorMean a p.q p.b (p.C + p.P) (τ' x.1) z * φ z := by
          have h5 : IntegrableOn (fun z =>
              x.1.survivorMean a p.q p.b (p.C + p.P) (τ' x.1) z * φ z) (tsupport φ) :=
            ((hcont.mono hsupp').mul φ.continuous.continuousOn).integrableOn_compact hK
          exact (integrableOn_iff_integrable_of_support_subset
            (fun z hz => subset_tsupport _ ((right_ne_zero_of_mul (Function.mem_support.1 hz))))).1 h5
        unfold against mass
        simp only [hsm]
        rw [← integral_const_mul, ← integral_add hint]
        · congr 1
          funext z
          ring
        · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c'
      rw [hag, hk, smul_eq_mul]
      unfold charGaussian cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  exact (IGBlueprint.Lib.N24_2.identify hq hbl hJ (hsurv _ hbl)
    (IGBlueprint.Lib.N24_2.restart hq hbl hJ)
    (IGBlueprint.Lib.N24_2.restart hq hbl (hsurv _ hbl))).2

end IGBlueprint.Lib.N34_2
