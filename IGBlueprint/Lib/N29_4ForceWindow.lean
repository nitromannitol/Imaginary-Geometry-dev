import IGBlueprint.Lib.N29_4ForceWordRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar
open InteractingSLE.Sec7.PocketTraversal

/-- The normalized capacity martingale supplies both stopped martingale
identities for the full geometric force word, including the two support
ends. The endpoint is a stopping time of the sampled filtration. -/
theorem actual_force_window {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b e : ℝ)
    {V : Ω → ℝ≥0 → ℝ} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (usualAugmentation F P) σ)
    {T : ℝ≥0} (hσT : ∀ x, σ x ≤ T) {R : ℝ} (hR : 0 < R)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (V x) ∧ (X x).driven (V x) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ x → (X x).track t ⊆ closedBall 0 R ∧
        fillH ((X x).track t) ⊆ closedBall 0 R ∧
        V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    {U Z : ℝ≥0 → Ω → ℝ} (hU : Martingale U (usualAugmentation F P) P)
    (hZ : Martingale Z (usualAugmentation F P) P)
    (hUZ : ∀ᵐ x ∂P, ∀ t, U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt σ t x) (V x (cutAt σ t x)) e) ∧
      Z t x = U t x^2-4*((X x).cap (cutAt σ t x) : ℝ)) :
    ∃ (G : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (C : Ω → ℝ≥0),
      (∀ x, Continuous (W · x)) ∧ (∀ x, W 0 x = 0) ∧
      (∀ t x, W t x = W (min t (C x)) x) ∧ StronglyAdapted G W ∧ IsStoppingTime G (fun x => (C x : WithTop ℝ≥0)) ∧
      IsLocalMartingaleBefore G P (fun x => (C x : WithTop ℝ≥0))
        (martProc (jointρ (augRho w .left e) (augRho w .right e)) W
          (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right)))) ∧
      IsLocalMartingaleBefore G P (fun x => (C x : WithTop ℝ≥0)) (fun t x =>
        martProc (jointρ (augRho w .left e) (augRho w .right e)) W
          (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))) t x^2-q*t) ∧
      Martingale (stoppedProcess (martProc (jointρ (augRho w .left e) (augRho w .right e)) W
        (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))))
        (fun x => (C x : WithTop ℝ≥0))) G P ∧
      ∀ᵐ x ∂P, C x = (X x).cap (cutAt σ T x) ∧
        ∀ t : ℝ≥0, t ≤ cutAt σ T x → W ((X x).cap t) x = V x t := by
  have hg' : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (V x) ∧ V x 0 = 0 ∧
      (X x).capContinuous (V x) ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ x →
        (X x).track t ⊆ closedBall 0 R ∧ fillH ((X x).track t) ⊆ closedBall 0 R ∧
        V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) ∧ |e| ≤ |e| :=
    hgeom.mono fun x hx => ⟨hx.1,hx.2.1,hx.2.2.1.1,hx.2.2.1.2.1,
    fun t ht => ⟨(hx.2.2.2 t ht).1,(hx.2.2.2 t ht).2.1,(hx.2.2.2 t ht).2.2,le_rfl (a := |e|)⟩⟩
  obtain ⟨G,B,W,C,τ,hB,hB2,hWa,hC,hBc,hWc,hB0,hW0,hstop,hτb,hEq⟩ :=
    actual_clock_model hq hw b (e := fun _ => e) hσ hσT hR (abs_nonneg e) hg' hVa hU hZ hUZ
  let VL := geomLW W (fun _ => augX w .left)
  let VR := geomRW W (fun _ => augX w .right)
  let ρ := jointρ (augRho w .left e) (augRho w .right e)
  let M := martProc ρ W (jointV VL VR)
  let C' := fun x => (C x : WithTop ℝ≥0)
  have hmatch : ∀ᵐ x ∂P, ∀ t ≤ C x, M t x = Real.sqrt q*B t x := by
    filter_upwards [hgeom,hEq] with x hx he t ht
    obtain ⟨aV,haV,hVw⟩ := hx.2.2.1.2.1
    have hWv (u : ℝ≥0) : W u x = aV (min u (C x)) := by
      rw [(he.2 u).2.1,hVw]
      exact congrArg aV (he.2 u).2.2
    let t₀ := cutAt σ T x
    let v := cutAt σ (τ t x) x
    have hv : v ≤ t₀ := WithTop.coe_le_coe.1 (by
      rw [coe_cutAt,coe_cutAt]
      exact min_le_min_right _ (WithTop.coe_le_coe.2 (hτb t x)))
    have hcap : (X x).cap v = t := by
      rw [show (X x).cap v = min t (C x) from (he.2 t).2.2,min_eq_left ht]
    have hword := sampled_force_martProc hx.1 hw hx.2.2.1 haV hVw t₀ (hWc x) (hW0 x)
      (fun u => by rw [←show C x = (X x).cap t₀ from he.1]; exact hWv u) e hv
    rw [←hcap]
    change M ((X x).cap v) x = Real.sqrt q*B ((X x).cap v) x
    have hword' : M ((X x).cap v) x = readA (X x) w v (V x v) e-initialA w := by
      change _ = _
      simp only [M,VL,VR,ρ,martProc,martValue,Fintype.sum_sum_type,jointV,jointρ,Sum.elim_inl,Sum.elim_inr,geomLW,geomRW,Bessel.realPath] at hword ⊢
      exact hword
    rw [hword',hcap,(he.2 t).1]
    change _ = Real.sqrt q*((readA (X x) w v (V x v) e-initialA w)/Real.sqrt q)
    field_simp [(Real.sqrt_pos.2 hq).ne']
  have hVLa : ∀ i, StronglyAdapted G (VL i) :=
    fun i => stronglyAdapted_geomLW hWa hWc measurable_const i
  have hVRa : ∀ j, StronglyAdapted G (VR j) :=
    fun j => stronglyAdapted_geomRW hWa hWc measurable_const j
  have hVLc : ∀ i x, Continuous (VL i · x) := fun i x => (isForcePath_geomLW hWc _ x i).1
  have hVRc : ∀ j x, Continuous (VR j · x) := fun j x => (isForcePath_geomRW hWc _ x j).1
  have hMc : ∀ x, Continuous (M · x) :=
    fun x => continuous_martProc hWc (fun j x => by cases j with
      | inl i => exact hVLc i x
      | inr j => exact hVRc j x) x
  have hMa : StronglyAdapted G M :=
    stronglyAdapted_martProc hWa (fun j => by cases j with
      | inl i => exact hVLa i
      | inr j => exact hVRa j)
  have hsM : ∀ t, stoppedProcess M C' t =ᵐ[P] fun x => Real.sqrt q*B t x := by
    intro t
    filter_upwards [hmatch] with x hx
    change M (min t (C x)) x = _
    rw [hx _ (min_le_right _ _),←(hstop t x).1]
  have hsM2 : ∀ t, stoppedProcess (fun u x => M u x^2-q*u) C' t =ᵐ[P]
    fun x => q*(B t x^2-min (t:ℝ) (C x:ℝ)) := by
    intro t
    filter_upwards [hmatch] with x hx
    change M (min t (C x)) x^2-q*(min t (C x):ℝ) = _
    rw [hx _ (min_le_right _ _),←(hstop t x).1,mul_pow,Real.sq_sqrt hq.le]
    ring
  have hMs : Martingale (stoppedProcess M C') G P := by
    have hh := hB.smul (Real.sqrt q)
    refine ⟨stronglyAdapted_stoppedProcess_of_continuous hMa hMc hC,fun s t hst => ?_⟩
    exact (condExp_congr_ae (hsM t)).trans ((hh.2 s t hst).trans (hsM s).symm)
  have hM2s : Martingale (stoppedProcess (fun u x => M u x^2-q*u) C') G P := by
    have hh := hB2.smul q
    refine ⟨stronglyAdapted_stoppedProcess_of_continuous (fun t => ((hMa t).pow 2).sub stronglyMeasurable_const)
      (fun x => ((hMc x).pow 2).sub (continuous_const.mul NNReal.continuous_coe)) hC,fun s t hst => ?_⟩
    exact (condExp_congr_ae (hsM2 t)).trans ((hh.2 s t hst).trans (hsM2 s).symm)
  refine ⟨G,W,C,hWc,hW0,fun t x => (hstop t x).2,hWa,hC,
    ⟨fun _ => C',fun _ => hC,fun _ _ => le_rfl,ae_of_all _ fun x r hr => Eventually.of_forall fun _ => hr,fun _ => hMs⟩,
    ⟨fun _ => C',fun _ => hC,fun _ _ => le_rfl,ae_of_all _ fun x r hr => Eventually.of_forall fun _ => hr,fun _ => hM2s⟩,hMs,?_⟩
  filter_upwards [hgeom,hEq] with x hx he
  refine ⟨he.1,fun t ht => ?_⟩
  obtain ⟨v,hv,hVv⟩ := hx.2.2.1.2.1
  rw [(he.2 ((X x).cap t)).2.1,hVv]
  have hh : (X x).cap t ≤ C x := by rw [he.1]; exact (n29_3 (X x) hx.1).2.2.2.1 ht
  exact congrArg v (by rw [(he.2 ((X x).cap t)).2.2,min_eq_left hh])

end IGBlueprint.Lib.N29_4
