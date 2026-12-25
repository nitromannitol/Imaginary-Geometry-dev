import MoT.S03F2H
import MoT.S03F2F

/-!
# F2, part I: the even part of the local field of a reflected cell is the local field of the cell
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace MoT.S03F2

open MoT.S03F1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {C : Cell} {G Y : Ω → PlaneField}

/-- `(φ + φ ∘ conj)/√2` as a test on the reflected cell -/
def dt (C : Cell) (φ : Test C.dom) : Test C.dbl :=
  (√2)⁻¹ • (LQGMetric.GM.testIncl C.dom C.dbl φ +
    Lib.N76_1Reflection.conjTest (U := C.dbl) (fun _ hz => dbl_star hz)
      (LQGMetric.GM.testIncl C.dom C.dbl φ))

theorem dt_apply (φ : Test C.dom) (z : ℂ) : dt C φ z = (√2)⁻¹ * (φ z + φ (star z)) := by
  have e := LQGMetric.GM.coe_testIncl (dom_le_dbl C) φ
  change (√2)⁻¹ * (LQGMetric.GM.testIncl C.dom C.dbl φ z +
    LQGMetric.GM.testIncl C.dom C.dbl φ (star z)) = _
  rw [e]

/-- the test on the plane -/
def dT (C : Cell) (φ : Test C.dom) : PlaneTest := LQGMetric.GM.testIncl C.dbl ⊤ (dt C φ)

theorem dT_apply (φ : Test C.dom) (z : ℂ) : dT C φ z = (√2)⁻¹ * (φ z + φ (star z)) := by
  rw [← dt_apply]; exact congrFun (LQGMetric.GM.coe_testIncl le_top _) z

theorem dT_supp (φ : Test C.dom) : tsupport (dT C φ) ⊆ (C.dbl : Set ℂ) := by
  rw [dT, LQGMetric.GM.coe_testIncl le_top]; exact (dt C φ).tsupport_subset

theorem dT_eq (φ : Test C.dom) : dT C φ = (√2)⁻¹ •
    (LQGMetric.GM.testIncl C.dom ⊤ φ + cj (LQGMetric.GM.testIncl C.dom ⊤ φ)) := by
  refine DFunLike.ext _ _ fun z => ?_
  have e := LQGMetric.GM.coe_testIncl (le_top (a := C.dom)) φ
  rw [dT_apply]
  change _ = (√2)⁻¹ * (LQGMetric.GM.testIncl C.dom ⊤ φ z + LQGMetric.GM.testIncl C.dom ⊤ φ (star z))
  rw [e]

/-- the pairing of the even part, restricted to the cell -/
theorem cell_eval (hC : C.Fits hWin) (T : PlaneField) (φ : Test C.dom) :
    restrictField C.dom (evenFld hWin T) φ = T (dT C φ) := by
  rw [restrict_eval (dom_le_half hC), even_eval]
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  rw [evenTest_apply, dT_apply, asTest_apply (dom_le_half hC), asTest_apply (dom_le_half hC)]

theorem loc_disk [IsProbabilityMeasure P] {z : ℂ} {r : ℝ} (hC : (Cell.disk z r).Fits hWin)
    (h : Part P G (Cell.disk z r).dbl Y) : IsZeroBoundaryGFF (ballWin z r)
      (fun ω => restrictField (ballWin z r) (evenFld hWin (Y ω))) P := by
  have hm : Measurable fun ω => restrictField (ballWin z r) (evenFld hWin (Y ω)) :=
    ((Lib.N2_3R.measurable_restrictField (dom_le_half hC)).comp
      (measurable_evenFld top_star le_top)).comp h.meas
  have he : ∀ φ : Test (ballWin z r), (fun ω => restrictField (ballWin z r) (evenFld hWin (Y ω)) φ) =
      fun ω => Y ω (dT (.disk z r) φ) := fun φ => funext fun ω => cell_eval hC (Y ω) φ
  refine ⟨hm, fun φ => (measurable_eval φ).comp hm, ?_, fun φ => ?_, fun φ ψ => ?_⟩
  · have h1 := h.ext.gaussian.comp_right (dT (.disk z r))
    have h2 : (fun (φ : Test (ballWin z r)) ω => restrictField (ballWin z r) (evenFld hWin (Y ω)) φ) =
      (fun (φ : TestC) ω => Y ω φ) ∘ dT (.disk z r) := funext he
    rw [h2]; exact h1
  · rw [he]; exact h.ext.centered _
  rw [he, he]
  set V := (Cell.disk z r).dbl
  let D₂ : Window := ⟨star ⁻¹' (ballWin z r : Set ℂ), (ballWin z r).isOpen.preimage continuous_star⟩
  have hU : (V : Set ℂ) = (ballWin z r : Set ℂ) ∪ D₂ := rfl
  have hd : Disjoint (ballWin z r : Set ℂ) D₂ := Set.disjoint_left.2 fun w h1 h2 => by
    have a1 : 0 < w.im := hC h1
    have a2 : 0 < (star w).im := hC h2
    simp at a2; linarith
  let a : Test (ballWin z r) → PlaneTest := LQGMetric.GM.testIncl (ballWin z r) ⊤
  have ea : ∀ φ, ⇑(a φ) = φ := fun φ => LQGMetric.GM.coe_testIncl le_top φ
  have h0 : ∀ φ : Test (ballWin z r), ∀ x ∉ (ballWin z r : Set ℂ), φ x = 0 := fun φ x hx =>
    φ.zero_on_compl hx
  have a2 : ∀ φ, ∀ x ∈ (D₂ : Set ℂ), a φ x = 0 := fun φ x hx => by
    rw [ea]; exact h0 φ x fun h => Set.disjoint_left.1 hd h hx
  have b1 : ∀ φ, ∀ x ∈ (ballWin z r : Set ℂ), cj (a φ) x = 0 := fun φ x hx => by
    rw [cj_apply, ea]
    exact h0 φ _ fun h => Set.disjoint_left.1 hd h (by change star (star x) ∈ (ballWin z r : Set ℂ); rwa [star_star])
  have ind : ∀ {χ : PlaneTest}, (∀ x ∉ (V : Set ℂ), χ x = 0) → (V : Set ℂ).indicator χ = χ :=
    fun {χ} hχ => by
      funext x
      by_cases hx : x ∈ (V : Set ℂ)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hχ x hx]
  have ia : ∀ φ, (V : Set ℂ).indicator (a φ) = a φ := fun φ => ind fun x hx => by
    rw [ea]; exact h0 φ x fun h => hx (Or.inl h)
  have ib : ∀ φ, (V : Set ℂ).indicator (cj (a φ)) = cj (a φ) := fun φ => ind fun x hx => by
    rw [cj_apply, ea]; exact h0 φ _ fun h => hx (Or.inr h)
  have adm := fun χ : PlaneTest => admissible_bddOn (dbl_bdd (.disk z r)) (extZeroTest V χ)
  have c1 : gq V (a φ) (a ψ) = zeroGFFTestCov (ballWin z r) φ ψ := by
    rw [gq, ia, ia, LQGMetric.GM.zeroGFFTestCov_union_eq_left hU (ballWin z r).isOpen D₂.isOpen hd
      (a2 φ) (a2 ψ), ea, ea]
  have c2 : ∀ φ ψ, gq V (a φ) (cj (a ψ)) = 0 := fun φ ψ => by
    have k1 := adm (a φ)
    have k2 := adm (cj (a ψ))
    change IsAdmissibleDual _ _ (testMeasPos ((V : Set ℂ).indicator (a φ))) ∧
      IsAdmissibleDual _ _ (testMeasNeg ((V : Set ℂ).indicator (a φ))) at k1
    change IsAdmissibleDual _ _ (testMeasPos ((V : Set ℂ).indicator (cj (a ψ)))) ∧
      IsAdmissibleDual _ _ (testMeasNeg ((V : Set ℂ).indicator (cj (a ψ)))) at k2
    rw [ia] at k1
    rw [ib] at k2
    rw [gq, ia, ib]
    exact LQGMetric.GM.zeroGFFTestCov_eq_zero_of_split hU (ballWin z r).isOpen D₂.isOpen hd (a2 φ)
      (b1 ψ) k1.1.2.2 k1.2.2.2 k2.1.2.2 k2.2.2.2
  have hs : ∀ w, w ∈ (V : Set ℂ) ↔ star w ∈ (V : Set ℂ) := fun w =>
    ⟨fun h => dbl_star h, fun h => by rw [← star_star w]; exact dbl_star h⟩
  have c3 : gq V (cj (a φ)) (cj (a ψ)) = zeroGFFTestCov (ballWin z r) φ ψ :=
    (zcov_conj V _ _ hs).trans c1
  have L := h.memLp
  have cc : ∀ φ ψ, cov[fun ω => Y ω φ, fun ω => Y ω ψ; P] = gq V φ ψ := h.ext.covariance_eq
  have e : ∀ φ, (fun ω => Y ω (dT (.disk z r) φ)) =
      fun ω => (√2)⁻¹ * ((fun ω => Y ω (a φ)) + fun ω => Y ω (cj (a φ))) ω := fun φ => funext fun ω => by
    rw [dT_eq, map_smul, map_add]; rfl
  refine (congrArg₂ (fun A B => cov[A, B; P]) (e φ) (e ψ)).trans ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_add_left (L _) (L _) ((L _).add (L _)), covariance_add_right (L _) (L _) (L _),
    covariance_add_right (L _) (L _) (L _), cc, cc, cc, cc, c1, c2, c3]
  have c4 : gq V (cj (a φ)) (a ψ) = 0 := by
    rw [← cc, covariance_comm, cc, c2]
  rw [c4]
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [← mul_assoc, h2]
  change 2⁻¹ * (zeroGFFTestCov (ballWin z r) φ ψ + 0 + (0 + zeroGFFTestCov (ballWin z r) φ ψ)) =
    zeroGFFTestCov (ballWin z r) φ ψ
  ring

theorem loc_half {x r : ℝ} (h : Part P G (Cell.half x r).dbl Y) :
    IsMixed x r P (fun ω => restrictField (Cell.half x r).dom (evenFld hWin (Y ω))) := by
  have hC : (Cell.half x r).Fits hWin := rfl
  have h' : Part P G (ballWin (x : ℂ) r) Y := by rw [← dbl_half]; exact h
  refine ⟨((Lib.N2_3R.measurable_restrictField (dom_le_half hC)).comp
      (measurable_evenFld top_star le_top)).comp h.meas, Ω, mΩ, P, _, h'.zb, ?_⟩
  congr 1
  funext ω
  refine DFunLike.ext _ _ fun φ => ?_
  have hs : MapsTo star (points (ballWin (x : ℂ) r)) (points (ballWin (x : ℂ) r)) := fun z hz =>
    ball_star hz
  have hl : (Cell.half x r).dom ≤ ballWin (x : ℂ) r := dom_le_full _
  rw [cell_eval hC, evenFld_eval hs hl]
  change _ = Y ω (LQGMetric.GM.testIncl _ ⊤ (evenTest (ballWin (x : ℂ) r) φ))
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  rw [LQGMetric.GM.coe_testIncl le_top, dT_apply]
  change _ = (√2)⁻¹ * (asTest _ φ z + asTest _ (fun z => φ (star z)) z)
  rw [asTest_apply hl, exists_flip hs hl]

theorem loc_cell [IsProbabilityMeasure P] (hC : C.Fits hWin) (h : Part P G C.dbl Y) :
    C.IsLocal P fun ω => restrictField C.dom (evenFld hWin (Y ω)) := by
  cases C with
  | disk z r => exact loc_disk hC h
  | half x r => exact loc_half h

/-- the even part of a harmonic function on the reflected cell -/
theorem harm_cell {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (C.dbl : Set ℂ)) {T : PlaneField}
    (hC : C.Fits hWin) (hT : ∀ φ : Test C.dbl, T (LQGMetric.GM.testIncl C.dbl ⊤ φ) = ∫ x, g x * φ x) :
    ∃ g : ℂ → ℝ, C.Harm g ∧ restrictField C.dom (evenFld hWin T) = regular C.dom g := by
  have hs : ∀ z, z ∈ C.dbl → star z ∈ C.dbl := fun z hz => dbl_star hz
  have h1 : InnerProductSpace.HarmonicOnNhd (fun z => (√2)⁻¹ * (g z + g (star z))) (C.dbl : Set ℂ) :=
    fun z hz => ((hg z hz).add (harm_star hs hg z hz)).const_smul (c := (√2)⁻¹)
  refine ⟨fun z => (√2)⁻¹ * (g z + g (star z)), ?_, eq_regular fun φ => ?_⟩
  · have hf : ∀ z ∈ (C.full : Set ℂ), z ∈ (C.dbl : Set ℂ) := fun z hz => Or.inl hz
    cases C with
    | disk z r => exact fun w hw => h1 w (hf w hw)
    | half x r => exact ⟨fun w hw => h1 w (hf w hw), fun z => by
        change (√2)⁻¹ * (g (star z) + g (star (star z))) = _
        rw [star_star, add_comm (g (star z))]⟩
  · rw [cell_eval hC, dT, hT]
    have hi : ∀ {k : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd k (C.dbl : Set ℂ) →
        Integrable fun x => k x * φ x := fun {k} hk => by
      have hc : Continuous fun x => k x * φ x := by
        refine continuous_iff_continuousAt.2 fun x => ?_
        by_cases hx : x ∈ (C.dbl : Set ℂ)
        · exact (hk x hx).1.continuousAt.mul φ.continuous.continuousAt
        · have hx' : x ∉ tsupport φ := fun h => hx (dom_le_dbl C (φ.tsupport_subset h))
          have : (fun x => k x * φ x) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
            simp [hy]
          exact continuousAt_const.congr this.symm
      exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have i1 := hi hg
    have i2 := hi (harm_star hs hg)
    have e1 : ∀ x, g x * dt C φ x = (√2)⁻¹ * (g x * φ x + g x * φ (star x)) := fun x => by
      rw [dt_apply]; ring
    have e2 : ∀ x, (√2)⁻¹ * (g x + g (star x)) * φ x = (√2)⁻¹ * (g x * φ x + g (star x) * φ x) :=
      fun x => by ring
    have i3 : Integrable fun x => g x * φ (star x) := by
      have := measurePreserving_star.integrable_comp_of_integrable i2
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, star_star]
    simp only [e1, e2]
    rw [integral_const_mul, integral_const_mul, integral_add i1 i3, integral_add i1 i2,
      ← integral_star fun x => g x * φ (star x)]
    simp only [star_star]

end MoT.S03F2
