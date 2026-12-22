import IGBlueprint.Lib.N19_4FinDrv
import IGBlueprint.Lib.N7_1

/-!
# Node 19.4: the two gaps as functions of the path

`gL c`, `gR c`: the distances of the driver `drv c` from the images of `0⁻` and `0⁺`. `iL c`, `iR c`: the integrals of
their inverses. `mart l r c`: the driver without the two drifts. `exists_ok`: a run of the word `(l, r)` whose path
has the law `adjLaw K l r`, along which `mart l r` is `√K` times a Brownian motion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N14_3 (rp limg0 rimg rp_coe continuous_rp continuous_rimg continuous_limg0)

variable {K l r : ℝ}

/-- The left gap. -/
def gL (c : Curve) (s : ℝ) : ℝ := drv c s.toNNReal - limg0 (drv c) s

/-- The right gap. -/
def gR (c : Curve) (s : ℝ) : ℝ := rimg (drv c) 0 s - drv c s.toNNReal

/-- The integral of the inverse left gap. -/
def iL (c : Curve) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (gL c s)⁻¹

/-- The integral of the inverse right gap. -/
def iR (c : Curve) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (gR c s)⁻¹

/-- The driver without the drifts of the weights `l`, `r`. -/
def mart (l r : ℝ) (c : Curve) (t : ℝ) : ℝ := drv c t.toNNReal - l * iL c t + r * iR c t

theorem gL_cont (c : Curve) : Continuous (gL c) :=
  (continuous_rp (drv_continuous c)).sub (continuous_limg0 (drv_continuous c))

theorem gR_cont (c : Curve) : Continuous (gR c) :=
  (continuous_rimg (drv_continuous c) 0).sub (continuous_rp (drv_continuous c))

theorem gR_nonneg (c : Curve) (s : ℝ) : 0 ≤ gR c s := by
  have h := le_rightImg (continuous_rp (drv_continuous c)) 0 (NNReal.coe_nonneg s.toNNReal)
  rw [rp_coe] at h
  exact sub_nonneg.2 h

theorem gL_nonneg (c : Curve) (s : ℝ) : 0 ≤ gL c s := by
  have h := le_rightImg (continuous_rp (drv_continuous c)).neg 0 (NNReal.coe_nonneg s.toNNReal)
  have h1 : -rp (drv c) (s.toNNReal : ℝ) ≤ rightImg (fun u => -rp (drv c) u) 0 (s.toNNReal : ℝ) := h
  rw [rp_coe] at h1
  unfold gL limg0
  linarith

theorem gR_meas (s : ℝ) : Measurable fun c => gR c s :=
  (MartChar.measurable_rightImg_realPath
    (𝓕 := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace Curve) le_rfl)
    (W := fun u c => drv c u) (fun u => drv_measurable u) drv_continuous 0 s.toNNReal).sub (drv_measurable _)

theorem gL_meas (s : ℝ) : Measurable fun c => gL c s :=
  (drv_measurable _).sub (MartChar.measurable_rightImg_realPath
    (𝓕 := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace Curve) le_rfl)
    (W := fun u c => -drv c u) (fun u => (drv_measurable u).neg) (fun c => (drv_continuous c).neg) 0
      s.toNNReal).neg

/-- An integral of the inverse of a gap is measurable. -/
theorem int_meas {g : Curve → ℝ → ℝ} (hc : ∀ c, Continuous (g c)) (hm : ∀ s, Measurable fun c => g c s) (t : ℝ) :
    Measurable fun c => ∫ s in (0 : ℝ)..t, (g c s)⁻¹ := by
  have hj : Measurable (Function.uncurry fun s c => (g c s)⁻¹) :=
    (measurable_uncurry_of_continuous_of_measurable hc hm).inv
  unfold intervalIntegral
  exact (hj.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) t))).measurable.sub
    (hj.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc t (0 : ℝ)))).measurable

theorem iL_meas (t : ℝ) : Measurable fun c => iL c t := int_meas gL_cont gL_meas t

theorem iR_meas (t : ℝ) : Measurable fun c => iR c t := int_meas gR_cont gR_meas t

theorem mart_meas (l r t : ℝ) : Measurable fun c => mart l r c t :=
  ((drv_measurable _).sub ((iL_meas t).const_mul l)).add ((iR_meas t).const_mul r)

/-- The facts of a path of the word `(l, r)` with the noise `b`. -/
structure Ok (K l r : ℝ) (c : Curve) (b : ℝ≥0 → ℝ) : Prop where
  intL : ∀ t : ℝ≥0, IntervalIntegrable (fun s => (gL c s)⁻¹) volume 0 t
  intR : ∀ t : ℝ≥0, IntervalIntegrable (fun s => (gR c s)⁻¹) volume 0 t
  eq : ∀ t : ℝ≥0, mart l r c t = √K * b t
  left : ∀ t : ℝ≥0, drv c t - gL c t = -(2 * iL c t)
  right : ∀ t : ℝ≥0, drv c t + gR c t = 2 * iR c t
  nzL : ∀ᵐ s : ℝ, 0 ≤ s → gL c s ≠ 0
  nzR : ∀ᵐ s : ℝ, 0 ≤ s → gR c s ≠ 0

theorem ok_of {a : Stage} {b : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath K (Word.adjacent l r).xL (Word.adjacent l r).xR (Word.adjacent l r).ρL
      (Word.adjacent l r).ρR a.W (a.toDrive.left (.adjacent l r)) (a.toDrive.right (.adjacent l r)) b a.life)
    (hl : a.life = ⊤) (hW : Continuous a.W) (h : drv a.path = a.W) :
    Ok K l r a.path b ∧ (∀ s : ℝ≥0, gL a.path s = a.W s - a.toDrive.left (.adjacent l r) ⟨0, Nat.one_pos⟩ s) ∧
      ∀ s : ℝ≥0, gR a.path s = a.toDrive.right (.adjacent l r) ⟨0, Nat.one_pos⟩ s - a.W s := by
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life := fun s => by rw [hl]; exact ENNReal.coe_lt_top
  let i0 : Fin (Word.adjacent l r).left.length := ⟨0, Nat.one_pos⟩
  let j0 : Fin (Word.adjacent l r).right.length := ⟨0, Nat.one_pos⟩
  have hVR : ∀ s : ℝ, a.toDrive.right (.adjacent l r) j0 s.toNNReal = rimg a.W 0 s := fun s =>
    WangWu.vR_eq_rightImg hp hW (hlt _) j0
  have hVL : ∀ s : ℝ, a.toDrive.left (.adjacent l r) i0 s.toNNReal = limg0 a.W s := fun s => by
    rw [WangWu.vL_eq_neg_rightImg hp hW (hlt _) i0]
    have e : -(Word.adjacent l r).xL i0 = 0 := by
      show -(0 : ℝ) = 0
      exact neg_zero
    rw [e]; rfl
  have eL : ∀ s : ℝ, gL a.path s = a.W s.toNNReal - a.toDrive.left (.adjacent l r) i0 s.toNNReal := fun s => by
    rw [hVL, gL, h]
  have eR : ∀ s : ℝ, gR a.path s = a.toDrive.right (.adjacent l r) j0 s.toNNReal - a.W s.toNNReal := fun s => by
    rw [hVR, gR, h]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hIL, hIR, hWe, hLe, hRe, hcL, hcR, -⟩ := hp
  have fL : (fun s => (gL a.path s)⁻¹) =
      fun s : ℝ => (a.W s.toNNReal - a.toDrive.left (.adjacent l r) i0 s.toNNReal)⁻¹ := funext fun s => by rw [eL]
  have fR : (fun s => (gR a.path s)⁻¹) =
      fun s : ℝ => -(a.W s.toNNReal - a.toDrive.right (.adjacent l r) j0 s.toNNReal)⁻¹ := funext fun s => by
    rw [eR, ← inv_neg, neg_sub]
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩, fun s => ?_, fun s => ?_⟩
  · rw [fL]; exact hIL t (hlt t) i0
  · rw [fR]; exact (hIR t (hlt t) j0).neg
  · have h1 := hWe t (hlt t)
    have e1 : ∑ i, ∫ s in (0 : ℝ)..t, (Word.adjacent l r).ρL i /
        (a.W s.toNNReal - a.toDrive.left (.adjacent l r) i s.toNNReal) = l * iL a.path t := by
      refine (Fin.sum_univ_one (fun i => ∫ s in (0 : ℝ)..t, (Word.adjacent l r).ρL i /
        (a.W s.toNNReal - a.toDrive.left (.adjacent l r) i s.toNNReal))).trans ?_
      rw [iL, fL, ← intervalIntegral.integral_const_mul]
      rfl
    have e2 : ∑ i, ∫ s in (0 : ℝ)..t, (Word.adjacent l r).ρR i /
        (a.W s.toNNReal - a.toDrive.right (.adjacent l r) i s.toNNReal) = -(r * iR a.path t) := by
      refine (Fin.sum_univ_one (fun i => ∫ s in (0 : ℝ)..t, (Word.adjacent l r).ρR i /
        (a.W s.toNNReal - a.toDrive.right (.adjacent l r) i s.toNNReal))).trans ?_
      rw [iR, fR, intervalIntegral.integral_neg, mul_neg, neg_neg, ← intervalIntegral.integral_const_mul]
      rfl
    rw [e1, e2] at h1
    rw [mart, h, Real.toNNReal_coe]
    linarith
  · have h1 := hLe t (hlt t) i0
    have e1 := eL t
    rw [Real.toNNReal_coe] at e1
    have e0 : (Word.adjacent l r).xL i0 = 0 := rfl
    rw [h, e1, sub_sub_cancel, h1, e0, zero_add, iL, fL, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    congr 1; funext s
    rw [div_eq_mul_inv, ← neg_sub, inv_neg, mul_neg]
  · have h1 := hRe t (hlt t) j0
    have e1 := eR t
    rw [Real.toNNReal_coe] at e1
    have e0 : (Word.adjacent l r).xR j0 = 0 := rfl
    rw [h, e1, add_sub_cancel, h1, e0, zero_add, iR, ← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [eR, div_eq_mul_inv]
  · rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (hcL i0)
    simp only [mem_ofPred_eq, not_forall, not_not, ne_eq] at hs
    obtain ⟨h0, h1⟩ := hs
    rw [eL] at h1
    exact ⟨h0, hlt _, sub_eq_zero.1 h1⟩
  · rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (hcR j0)
    simp only [mem_ofPred_eq, not_forall, not_not, ne_eq] at hs
    obtain ⟨h0, h1⟩ := hs
    rw [eR] at h1
    exact ⟨h0, hlt _, (sub_eq_zero.1 h1).symm⟩
  · have := eL s; rwa [Real.toNNReal_coe] at this
  · have := eR s; rwa [Real.toNNReal_coe] at this

/-- A process adapted before `ζ`, set to `0` from `ζ` on. -/
theorem kill_meas {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (h : AdaptedBefore F ζ X) (t : ℝ≥0) :
    ∃ Z : Ω → ℝ, Measurable[F t] Z ∧ ∀ ω, ζ ω = ⊤ → Z ω = X t ω := by
  classical
  refine ⟨fun ω => if (t : ℝ≥0∞) < ζ ω then X t ω else 0, fun A hA => ?_, fun ω hω => ?_⟩
  · have h1 := h t A hA
    have h2 := h t univ MeasurableSet.univ
    have h3 : MeasurableSet[F t] {ω | (t : ℝ≥0∞) < ζ ω} := by simpa using h2
    have e : (fun ω => if (t : ℝ≥0∞) < ζ ω then X t ω else 0) ⁻¹' A =
        {ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A} ∪ ({ω | (t : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ A}) := by
      ext ω
      by_cases h4 : (t : ℝ≥0∞) < ζ ω <;> simp [h4]
    rw [e]
    exact h1.union (h3.compl.inter (MeasurableSet.const _))
  · exact ite_eq_left (by rw [hω]; exact ENNReal.coe_lt_top)

/-- **A run read through its path.** -/
theorem exists_ok (hK : 0 < K) (hl : 0 ≤ l) (hr : 0 ≤ r) : ∃ (e : Experiment) (U : e.space → Curve)
    (F : Filtration ℝ≥0 e.sigma) (B : ℝ≥0 → e.space → ℝ), IsFilteredBrownianReal F B e.law ∧
      IsProbabilityMeasure e.law ∧ AEMeasurable U e.law ∧ e.law.map U = adjLaw K l r ∧
      (∀ᵐ ω ∂e.law, Ok K l r (U ω) fun t => B t ω) ∧
      ∀ s : ℝ≥0, (∃ Z : e.space → ℝ, Measurable[F s] Z ∧ ∀ᵐ ω ∂e.law, Z ω = gL (U ω) s) ∧
        ∃ Z : e.space → ℝ, Measurable[F s] Z ∧ ∀ᵐ ω ∂e.law, Z ω = gR (U ω) s := by
  have hw : (Word.adjacent l r).legal := N7_1.legal_adj (by linarith) (by linarith)
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw.1)
  have hlaw : e.law.map X = stageLaw K (.adjacent l r) := hlaw₀
  have hlife := N6_3.life_eq_top_of_legal hw hR
  obtain ⟨-, ⟨F, B, hE⟩, hfg⟩ := id hR
  have hpm : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hK hw.1
  have key : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧ Ok K l r (X ω).path (fun t => B t ω) ∧
      (∀ s : ℝ≥0, gL (X ω).path s = (X ω).W s - (X ω).toDrive.left (.adjacent l r) ⟨0, Nat.one_pos⟩ s) ∧
      ∀ s : ℝ≥0, gR (X ω).path s = (X ω).toDrive.right (.adjacent l r) ⟨0, Nat.one_pos⟩ s - (X ω).W s := by
    filter_upwards [hE.2.2.2.2.2, hlife, hfg] with ω h1 h2 h3
    exact ⟨h2, ok_of h1 h2 h3.1.1 (drv_eq h3.2 h2 h3.1.1 h1.1)⟩
  refine ⟨e, fun ω => (X ω).path, F, B, hE.2.1, hE.1, hpm.comp_aemeasurable hXa, ?_, key.mono fun ω h => h.2.1,
    fun s => ⟨?_, ?_⟩⟩
  · rw [show (fun ω => (X ω).path) = Stage.path ∘ X from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hpm hXa, hlaw]
    rfl
  · obtain ⟨Z, hZ, h1⟩ := kill_meas hE.2.2.1 s
    obtain ⟨V, hV, h2⟩ := kill_meas (hE.2.2.2.1 ⟨0, Nat.one_pos⟩) s
    exact ⟨fun ω => Z ω - V ω, hZ.sub hV, key.mono fun ω h => by
      show Z ω - V ω = _
      rw [h1 ω h.1, h2 ω h.1, h.2.2.1 s]; rfl⟩
  · obtain ⟨Z, hZ, h1⟩ := kill_meas hE.2.2.1 s
    obtain ⟨V, hV, h2⟩ := kill_meas (hE.2.2.2.2.1 ⟨0, Nat.one_pos⟩) s
    exact ⟨fun ω => V ω - Z ω, hV.sub hZ, key.mono fun ω h => by
      show V ω - Z ω = _
      rw [h1 ω h.1, h2 ω h.1, h.2.2.2 s]; rfl⟩

end IGBlueprint.Lib.N19_4Fin
