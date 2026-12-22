import IGBlueprint.Lib.N21_3FinTot
import IGBlueprint.Lib.N21_3FinLawV

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: the recovered ray is a function of its phase path

`kapR_event`: every event of the recovered ray is, almost surely, an event of the circle path
`t ↦ phase at t`, the same one for all prescriptions. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- The circle path of the phases. -/
def Pth (p : Seed) (e : PlaneRay) : CPath := fun t => ((phv p t e / (2 * π) : ℝ) : UnitAddCircle)

variable {p : Seed}

theorem measurable_Pth : Measurable (Pth p) := Measurable.of_eval fun t =>
  (AddCircle.measurable_mk' (a := (1 : ℝ))).comp ((measurable_phv p t).div_const _)

theorem fourier_Pth (k : ℤ) (t : ℝ) (e : PlaneRay) : fourier k (Pth p e t) = ep p k t e := by
  unfold Pth ep
  rw [fourier_coe_apply]
  congr 1; push_cast
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem fourier_one_Pth (t : ℝ) (e : PlaneRay) : fourier 1 (Pth p e t) = cis (phv p t e) := by
  rw [fourier_Pth, ep_eq, zpow_one]

/-- Products of characters of the phase path are admissible. -/
theorem adm_trig (S : Finset ℝ) (k : ℝ → ℤ) : ∀ u, (∀ t ∈ S, t ≤ u) →
    Adm p u fun e => trig S k (Pth p e) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => intro u _; simpa [trig] using Adm.one (p := p) u
  | insert a S hS ih =>
    intro u hu
    have h1 := (ih a fun t ht => (hS t ht).le).step (hu a (Finset.mem_insert_self a S)) (k a)
    refine (congrArg (Adm p u) (funext fun e => ?_)).mp h1
    unfold trig
    rw [Finset.prod_insert fun h => lt_irrefl a (hS a h), fourier_Pth, mul_comm]

/-- The noise path read off the phase path. -/
def readB (p : Seed) (y : CPath) (t : ℝ) : ℝ :=
  dco p * ((if 0 ≤ t then liftInc (fun s => fourier 1 (y s)) 0 t else 0) -
    if 0 ≤ t then 0 else liftInc (fun s => fourier 1 (y s)) t (-t)) + p.b * t

theorem measurable_readB : Measurable (readB p) := by
  have h : ∀ c r : ℝ, Measurable fun y : CPath => liftInc (fun s => fourier 1 (y s)) c r := fun c r =>
    (measurable_liftInc c r).comp (f := fun (y : CPath) s => ((fourier 1 (y s) : ℂ), (0 : ℂ)))
      (Measurable.of_eval fun s =>
      (((fourier (T := (1 : ℝ)) 1).continuous.measurable).comp (measurable_pi_apply s)).prodMk
        measurable_const)
  refine Measurable.of_eval fun t => ?_
  unfold readB
  by_cases ht : 0 ≤ t
  · simp only [ht, ite_true]
    exact (((h 0 t).sub measurable_const).const_mul _).add_const _
  · simp only [ht, ite_false]
    exact ((measurable_const.sub (h t (-t))).const_mul _).add_const _

theorem continuous_phv (e : PlaneRay) : Continuous fun t => phv p t e :=
  (continuous_rU e).add (continuous_const.mul (continuous_rX e))

theorem readB_eq (hp : p.good) {e : PlaneRay} (he : e.admissible) (t : ℝ) :
    readB p (Pth p e) t = Bp p t e := by
  have hd := dco_pos hp
  have h := phv_sub hp he 0 t
  rw [eq_div_iff hd.ne'] at h
  have hc : (fun s => (fourier 1 (Pth p e s) : ℂ)) = fun s => cis (phv p s e) :=
    funext fun s => fourier_one_Pth s e
  unfold readB Bp
  rw [hc]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, liftInc_eq (continuous_phv e) 0 ht, zero_add]
    linear_combination h
  · rw [ite_eq_right ht, ite_eq_right ht, liftInc_eq (continuous_phv e) t (by linarith), add_neg_cancel]
    linear_combination h

/-- The phase at `0` read off the phase path. -/
def read0 (y : CPath) : AddCircle fullTurn := ((arg (fourier 1 (y 0)) : ℝ) : AddCircle fullTurn)

theorem measurable_read0 : Measurable read0 :=
  (AddCircle.measurable_mk' (a := fullTurn)).comp (Complex.measurable_arg.comp
    (((fourier (T := (1 : ℝ)) 1).continuous.measurable).comp (measurable_pi_apply 0)))

theorem read0_eq (e : PlaneRay) : read0 (Pth p e) = ph0 p e := by
  unfold read0 ph0
  rw [fourier_one_Pth]
  exact coe_arg_cis _

/-- **The events of the recovered ray are events of the phase path.** -/
theorem kapR_event (hp : p.good) {H : Set PlaneRay} (hH : MeasurableSet H) :
    ∃ A : Set CPath, MeasurableSet A ∧ ∀ K : Measure (PlanePair p), PlanePrescription p K →
      ∀ᵐ x ∂K, kapR x.1 ∈ H ↔ Pth p x.1 ∈ A := by
  obtain ⟨S, hS, rfl⟩ : ∃ S, MeasurableSet S ∧ obsT ⁻¹' S = H := hH
  have h1 : MeasurableSet ((fun z => obsR (drvF p z)) ⁻¹' S) :=
    (measurable_obsR.comp (measurable_drvF hp)) hS
  have hle : (inferInstance : MeasurableSpace (AddCircle fullTurn × CP)) ≤
      MeasurableSpace.comap (fun z : AddCircle fullTurn × CP => (z.1, z.2.1)) inferInstance := by
    have h0 : @Measurable _ _ (MeasurableSpace.comap
        (fun z : AddCircle fullTurn × CP => (z.1, z.2.1)) inferInstance)
        _ fun z : AddCircle fullTurn × CP => (z.1, z.2.1) := comap_measurable _
    have h2 : @Measurable _ _ (MeasurableSpace.comap
        (fun z : AddCircle fullTurn × CP => (z.1, z.2.1)) inferInstance)
        _ (Prod.snd : AddCircle fullTurn × CP → CP) := Measurable.subtype_mk (measurable_snd.comp h0)
    exact fun S hS => ((measurable_fst.comp h0).prodMk h2) hS
  obtain ⟨H', hH', he'⟩ := hle _ h1
  refine ⟨(fun y => (read0 y, readB p y)) ⁻¹' H', (measurable_read0.prodMk measurable_readB) hH',
    fun K hK => ?_⟩
  filter_upwards [obsT_kapR hp hK, U_eq_drvF hp hK, hK.2.2.1] with x h2 h3 he
  have h4 : (ph0 p x.1, Bc p x.1) ∈ (fun z => obsR (drvF p z)) ⁻¹' S ↔
      (ph0 p x.1, fun t => Bp p t x.1) ∈ H' := by rw [← he']; rfl
  have h5 : (fun t => Bp p t x.1) = readB p (Pth p x.1) :=
    funext fun t => (readB_eq hp he t).symm
  show obsT (kapR x.1) ∈ S ↔ (read0 (Pth p x.1), readB p (Pth p x.1)) ∈ H'
  rw [h2, h3, read0_eq, ← h5, ← h4]
  rfl

end IGBlueprint.Lib.N21_3Fin
