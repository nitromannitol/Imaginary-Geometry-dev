import IGBlueprint.Lib.N21_3FinLawB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 21.3: the law of the driver is the same for all prescriptions -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N20_0

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

section Ext

variable {E : Type*} [MeasurableSpace E]

/-- Keep the path from `-n` on. -/
def cutPath (n : ℕ) (w : ℝ → ℝ) (t : ℝ) : ℝ := w (max t (-(n : ℝ)))

theorem measurable_cutPath (n : ℕ) : Measurable (cutPath n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem le_of_cuts {m : MeasurableSpace (E × (ℝ → ℝ))}
    (h1 : ∀ n : ℕ, @Measurable _ _ m Prod.instMeasurableSpace
      fun z : E × (ℝ → ℝ) => (z.1, cutPath n z.2)) :
    (Prod.instMeasurableSpace : MeasurableSpace (E × (ℝ → ℝ))) ≤ m := by
  have h2 : Measurable[m] fun z : E × (ℝ → ℝ) => z.1 := by
    have h := (measurable_fst (α := E) (β := ℝ → ℝ)).comp (h1 0)
    exact h
  have h5 : ∀ t : ℝ, Measurable[m] fun z : E × (ℝ → ℝ) => z.2 t := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    have h4 : Measurable[m] fun z : E × (ℝ → ℝ) => cutPath n z.2 t := by
      have h := ((measurable_pi_apply (X := fun _ : ℝ => ℝ) t).comp
        (measurable_snd (α := E) (β := ℝ → ℝ))).comp (h1 n)
      exact h
    have e : (fun z : E × (ℝ → ℝ) => cutPath n z.2 t) = fun z => z.2 t := funext fun z => by
      unfold cutPath; rw [max_eq_left (by linarith)]
    rwa [e] at h4
  have h3 : Measurable[m] fun z : E × (ℝ → ℝ) => z.2 := by
    exact @Measurable.of_eval _ _ _ m _ _ h5
  exact fun S hS => (h2.prodMk h3) hS

/-- A measure on paths is determined by the laws of the paths cut from below. -/
theorem ext_cutPath {P Q : Measure (E × (ℝ → ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ n : ℕ, P.map (fun z => (z.1, cutPath n z.2)) = Q.map (fun z => (z.1, cutPath n z.2))) :
    P = Q := by
  have hm : ∀ n : ℕ, Measurable fun z : E × (ℝ → ℝ) => (z.1, cutPath n z.2) := fun n =>
    measurable_fst.prodMk ((measurable_cutPath n).comp measurable_snd)
  let C : Set (Set (E × (ℝ → ℝ))) :=
    {S | ∃ (n : ℕ) (T : Set (E × (ℝ → ℝ))), MeasurableSet T ∧
      S = (fun z => (z.1, cutPath n z.2)) ⁻¹' T}
  have hcut : ∀ {n m : ℕ}, n ≤ m → ∀ w, cutPath n (cutPath m w) = cutPath n w := fun {n m} hnm w => by
    funext t
    unfold cutPath
    congr 1
    refine max_eq_left (le_trans ?_ (le_max_right _ _))
    exact neg_le_neg (Nat.cast_le.2 hnm)
  have hmono : ∀ {n m : ℕ}, n ≤ m → ∀ T : Set (E × (ℝ → ℝ)), MeasurableSet T →
      ∃ T', MeasurableSet T' ∧ (fun z : E × (ℝ → ℝ) => (z.1, cutPath n z.2)) ⁻¹' T =
        (fun z => (z.1, cutPath m z.2)) ⁻¹' T' := fun {n m} hnm T hT =>
    ⟨(fun z => (z.1, cutPath n z.2)) ⁻¹' T, hm n hT, by
      ext z; simp only [mem_preimage, hcut hnm]⟩
  refine ext_of_generate_finite C (le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)) ?_ ?_
    (by rw [measure_univ, measure_univ])
  · exact le_of_cuts fun n => measurable_iff_comap_le.2 (by
      rintro _ ⟨T, hT, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨n, T, hT, rfl⟩)
  · rintro _ ⟨n, T, hT, rfl⟩; exact hm n hT
  · rintro _ ⟨n, T, hT, rfl⟩ _ ⟨m, T', hT', rfl⟩ -
    obtain ⟨T1, hT1, e1⟩ := hmono (le_max_left n m) T hT
    obtain ⟨T2, hT2, e2⟩ := hmono (le_max_right n m) T' hT'
    exact ⟨max n m, T1 ∩ T2, hT1.inter hT2, by rw [e1, e2, preimage_inter]⟩
  · rintro _ ⟨n, T, hT, rfl⟩
    have h1 := congrArg (fun μ => μ T) (h n)
    rwa [Measure.map_apply (hm n) hT, Measure.map_apply (hm n) hT] at h1

/-- The continuous paths, with the product σ-algebra. -/
abbrev CP := {f : ℝ → ℝ // Continuous f}

/-- A measure on continuous paths is determined by its law on all paths. -/
theorem ext_CP {P Q : Measure (E × CP)}
    (h : P.map (fun z => (z.1, z.2.1)) = Q.map (fun z => (z.1, z.2.1))) : P = Q := by
  have hm : Measurable fun z : E × CP => (z.1, z.2.1) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hle : (inferInstance : MeasurableSpace (E × CP)) ≤
      MeasurableSpace.comap (fun z : E × CP => (z.1, z.2.1)) inferInstance := by
    have h0 : @Measurable _ _ (MeasurableSpace.comap (fun z : E × CP => (z.1, z.2.1)) inferInstance)
        _ fun z : E × CP => (z.1, z.2.1) := comap_measurable _
    have h2 : @Measurable _ _ (MeasurableSpace.comap (fun z : E × CP => (z.1, z.2.1)) inferInstance)
        _ (Prod.snd : E × CP → CP) := Measurable.subtype_mk (measurable_snd.comp h0)
    exact fun S hS => ((measurable_fst.comp h0).prodMk h2) hS
  refine Measure.ext fun S hS => ?_
  obtain ⟨T, hT, rfl⟩ := hle S hS
  rw [← Measure.map_apply hm hT, h, Measure.map_apply hm hT]

end Ext

/-- The phase at `0` on the circle. -/
def ph0 (p : Seed) (e : PlaneRay) : AddCircle fullTurn := ((phv p 0 e : ℝ) : AddCircle fullTurn)

/-- The noise as a continuous path. -/
def Bc (p : Seed) (e : PlaneRay) : CP := ⟨fun t => Bp p t e, continuous_Bp p e⟩

theorem measurable_ph0 (p : Seed) : Measurable (ph0 p) :=
  (AddCircle.measurable_mk' (a := fullTurn)).comp (measurable_phv p 0)

theorem measurable_Bc (p : Seed) : Measurable (Bc p) :=
  Measurable.subtype_mk (Measurable.of_eval fun t => measurable_Bp p t)

theorem coe_arg_cis (y : ℝ) :
    (((cis y).arg : ℝ) : AddCircle fullTurn) = ((y : ℝ) : AddCircle fullTurn) := by
  have h : cis ((cis y).arg) = cis y := cis_fracTurn' y
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : (cis y).arg = y + n * (2 * π) := by
    have h3 : (((cis y).arg : ℝ) : ℂ) = ((y + n * (2 * π) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      unfold cis
      rw [hn]; push_cast; ring
    exact_mod_cast h3
  rw [h2, AddCircle.coe_add]
  have h4 : ((n * (2 * π) : ℝ) : AddCircle fullTurn) = 0 :=
    (AddCircle.coe_eq_zero_iff fullTurn).2 ⟨n, by simp [fullTurn]⟩
  rw [h4, add_zero]

section Law

variable {p : Seed} (hp : p.good)
include hp

/-- **The joint law of the phase at `0` and of the two-sided noise.** -/
theorem map_phase_noise_eq {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    (hJ' : PlanePrescription p J') :
    J.map (fun x : PlanePair p => (ph0 p x.1, Bc p x.1)) =
      J'.map (fun x : PlanePair p => (ph0 p x.1, Bc p x.1)) := by
  have : IsProbabilityMeasure J := hJ.1
  have : IsProbabilityMeasure J' := hJ'.1
  have hd := dco_pos hp
  have hm : Measurable fun x : PlanePair p => (ph0 p x.1, Bc p x.1) :=
    ((measurable_ph0 p).comp measurable_fst).prodMk ((measurable_Bc p).comp measurable_fst)
  have hv : Measurable fun z : AddCircle fullTurn × CP => (z.1, z.2.1) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hmv := hv.comp hm
  refine ext_CP ?_
  rw [Measure.map_map hv hm, Measure.map_map hv hm]
  have : IsProbabilityMeasure (J.map ((fun z : AddCircle fullTurn × CP => (z.1, z.2.1)) ∘
      fun x : PlanePair p => (ph0 p x.1, Bc p x.1))) :=
    (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (J'.map ((fun z : AddCircle fullTurn × CP => (z.1, z.2.1)) ∘
      fun x : PlanePair p => (ph0 p x.1, Bc p x.1))) :=
    (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2 inferInstance
  refine ext_cutPath fun n => ?_
  have hcm : Measurable fun z : AddCircle fullTurn × (ℝ → ℝ) => (z.1, cutPath n z.2) :=
    measurable_fst.prodMk ((measurable_cutPath n).comp measurable_snd)
  rw [Measure.map_map hcm hmv, Measure.map_map hcm hmv]
  -- both sides are the same functional of the phase and the noise from `-n`
  let F : AddCircle fullTurn × (ℝ≥0 → ℝ) → AddCircle fullTurn × (ℝ → ℝ) := fun z =>
    (z.1 + (((z.2 n - p.b * n) / dco p : ℝ) : AddCircle fullTurn),
      fun t => z.2 (max t (-(n : ℝ)) + n).toNNReal - z.2 n)
  have hF : Measurable F := by
    have h1 : ∀ r : ℝ≥0, Measurable fun z : AddCircle fullTurn × (ℝ≥0 → ℝ) => z.2 r := fun r =>
      (measurable_pi_apply r).comp measurable_snd
    refine Measurable.prodMk ?_ (Measurable.of_eval fun t => (h1 _).sub (h1 _))
    exact measurable_fst.add ((AddCircle.measurable_mk' (a := fullTurn)).comp
      (((h1 _).sub measurable_const).div_const _))
  have key : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
      K.map ((fun z : AddCircle fullTurn × (ℝ → ℝ) => (z.1, cutPath n z.2)) ∘
        ((fun z : AddCircle fullTurn × CP => (z.1, z.2.1)) ∘
          fun x : PlanePair p => (ph0 p x.1, Bc p x.1))) = (circleAngleLaw.prod wiener).map F := by
    intro K hK
    have : IsProbabilityMeasure K := hK.1
    let Y : PlanePair p → AddCircle fullTurn := fun x =>
      ((phv p (-(n : ℝ)) x.1 : ℝ) : AddCircle fullTurn)
    have hY : Measurable[recFilt K p.ρ (-(n : ℝ))] Y := by
      have e : Y = fun x => (((cis (phv p (-(n : ℝ)) x.1)).arg : ℝ) : AddCircle fullTurn) :=
        funext fun x => (coe_arg_cis _).symm
      rw [e]
      exact (AddCircle.measurable_mk' (a := fullTurn)).comp
        (Complex.measurable_arg.comp (measurable_phase hK _))
    have hWm : Measurable fun (x : PlanePair p) (t : ℝ≥0) =>
        noiseN p (-(n : ℝ) + t) x.1 - noiseN p (-(n : ℝ)) x.1 := Measurable.of_eval fun t =>
      ((measurable_noiseN p _).sub (measurable_noiseN p _)).comp measurable_fst
    have hY' : Measurable Y := hY.mono ((recFilt K p.ρ).le _) le_rfl
    rw [← map_phase hp hK (-(n : ℝ)), ← map_noise_prod hp hK (-(n : ℝ)) hY,
      Measure.map_map hF (hY'.prodMk hWm)]
    refine Measure.map_congr ?_
    filter_upwards [hK.2.2.1] with x hx
    have e0 : -(n : ℝ) + ((n : ℝ≥0) : ℝ) = 0 := by push_cast; ring
    refine Prod.ext ?_ (funext fun t => ?_)
    · show ((phv p 0 x.1 : ℝ) : AddCircle fullTurn) = ((phv p (-(n : ℝ)) x.1 : ℝ) :
        AddCircle fullTurn) + _
      rw [← AddCircle.coe_add]
      congr 1
      have h := phv_sub hp hx (-(n : ℝ)) 0
      have h2 : p.b * (0 - -(n : ℝ)) = p.b * n := by ring
      rw [h2] at h
      show _ = _ + (noiseN p (-(n : ℝ) + ((n : ℝ≥0) : ℝ)) x.1 - noiseN p (-(n : ℝ)) x.1 - p.b * n) /
        dco p
      rw [e0]
      linarith
    · have h1 : -(n : ℝ) + ((max t (-(n : ℝ)) + n).toNNReal : ℝ) = max t (-(n : ℝ)) := by
        rw [Real.coe_toNNReal _ (by linarith [le_max_right t (-(n : ℝ))])]; ring
      show Bp p (max t (-(n : ℝ))) x.1 = (noiseN p (-(n : ℝ) + _) x.1 - noiseN p (-(n : ℝ)) x.1) -
        (noiseN p (-(n : ℝ) + _) x.1 - noiseN p (-(n : ℝ)) x.1)
      rw [h1, e0]
      unfold Bp; ring
  rw [key hJ, key hJ']

end Law

end IGBlueprint.Lib.N21_3Fin
