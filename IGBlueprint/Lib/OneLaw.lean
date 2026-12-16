import IGBlueprint.Lib.OneRad
import InteractingSLE.Spec.Sec2.OneForceLaw

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # One force: the radial process of a Brownian motion

For a Brownian motion `B` with continuous paths started at zero, `radProc q ρ μ w x B` is the radial
path built from the limit gap path on the good event `Fin0` (a default path elsewhere). It is
measurable (`measurable_radProc`), its pasts are adapted to the natural filtration augmented by the
null event where `Fin0` fails (`augFilt`), `B` is a filtered Brownian motion there
(`isFilteredBrownianReal_augFilt`), and together they solve the radial equation of the one-force
word (`radialSDE_radProc`). -/

namespace IGBlueprint.Lib.OneLaw

open IGBlueprint IGBlueprint.Lib.OneRad InteractingSLE.Bessel IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.GapTest IGBlueprint.Lib.GapEst IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou
  IGBlueprint.Lib.GapProps IGBlueprint.Lib.GapEqn IGBlueprint.Lib.GapSol

/-! ### Null augmentation preserves independence -/

section Aug

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Sets equal almost everywhere to a set of `m₂`. -/
def aeHull (m₂ : MeasurableSpace Ω) (P : @Measure Ω mΩ) : MeasurableSpace Ω where
  MeasurableSet' S := ∃ A, MeasurableSet[m₂] A ∧ S =ᵐ[P] A
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m₂, EventuallyEqSet.rfl⟩
  measurableSet_compl := fun _ ⟨A, hA, h⟩ => ⟨Aᶜ, hA.compl, h.compl⟩
  measurableSet_iUnion := fun f hf => by
    choose A hA h using hf
    exact ⟨⋃ i, A i, MeasurableSet.iUnion hA, EventuallyEqSet.countable_iUnion h⟩

theorem indep_sup_null {P : @Measure Ω mΩ} {m₁ m₂ : MeasurableSpace Ω}
    (h : Indep m₁ m₂ (_mΩ := mΩ) P) {N : Set Ω} (hN : P N = 0) :
    Indep m₁ (m₂ ⊔ MeasurableSpace.generateFrom {N}) (_mΩ := mΩ) P := by
  rw [Indep_iff] at h ⊢
  intro t₁ t₂ h₁ h₂
  have hle : m₂ ⊔ MeasurableSpace.generateFrom {N} ≤ aeHull m₂ P := by
    refine sup_le (fun s hs => ⟨s, hs, EventuallyEqSet.rfl⟩) (MeasurableSpace.generateFrom_le ?_)
    rintro _ rfl
    exact ⟨∅, @MeasurableSet.empty _ m₂, ae_eq_empty.2 hN⟩
  obtain ⟨A, hA, hAe⟩ := hle _ h₂
  rw [measure_congr (EventuallyEqSet.rfl.inter hAe), measure_congr hAe]
  exact h t₁ A h₁ hA

/-- The filtration `F` augmented by one measurable set. -/
def augFilt (F : Filtration ℝ≥0 mΩ) (N : Set Ω) (hN : MeasurableSet N) : Filtration ℝ≥0 mΩ where
  seq t := F t ⊔ MeasurableSpace.generateFrom {N}
  mono' _ _ hst := sup_le_sup_right (F.mono hst) _
  le' t := sup_le (F.le t) (MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hN))

theorem le_augFilt (F : Filtration ℝ≥0 mΩ) (N : Set Ω) (hN : MeasurableSet N) (t : ℝ≥0) :
    F t ≤ augFilt F N hN t := le_sup_left

theorem measurableSet_augFilt (F : Filtration ℝ≥0 mΩ) (N : Set Ω) (hN : MeasurableSet N)
    (t : ℝ≥0) : MeasurableSet[augFilt F N hN t] N :=
  (le_sup_right : MeasurableSpace.generateFrom {N} ≤ augFilt F N hN t) _
    (MeasurableSpace.measurableSet_generateFrom rfl)

end Aug

/-! ### Measurability of the limit gap path -/

section Meas

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {a m e x : ℝ}

theorem measurable_intervalIntegral' {α : Type*} {mα : MeasurableSpace α} {g : α → ℝ → ℝ}
    (hg : Measurable fun p : α × ℝ => g p.1 p.2) (d : ℝ≥0) :
    Measurable fun x => ∫ s in (0 : ℝ)..d, g x s := by
  have e : (fun x => ∫ s in (0 : ℝ)..d, g x s) = fun x => ∫ s in Ioc 0 (d : ℝ), g x s :=
    funext fun x => intervalIntegral.integral_of_le d.coe_nonneg
  rw [e]
  exact (hg.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (d : ℝ)))).measurable

theorem measurable_gLim_Iic (F : Filtration ℝ≥0 mΩ) (hBad : ∀ t, Measurable[F t] (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (t : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (F t)]
      (fun p : Iic t × Ω => gLim a m e x B p.1 p.2) := by
  have hpi := pi_gt_two
  have hU : ∀ n, IsStronglyProgressive F (U a m e x B n) := fun n =>
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun s => (gProc_measurable F hBad hBc ha.le (eps_pos ha n)
        (by linarith [eps_le_pi (m := m) (e := e) ha n]) s).stronglyMeasurable)
      (fun ω => continuous_gProc hBc ha.le (eps_pos ha n)
        (by linarith [eps_le_pi (m := m) (e := e) ha n]) ω)
  exact Measurable.limsup fun n => (hU n t).measurable

theorem measurable_cotInt_gLim (F : Filtration ℝ≥0 mΩ) (hBad : ∀ t, Measurable[F t] (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[F t] (fun ω => cotInt (fun r => gLim a m e x B r ω) s) := by
  have hφ : Measurable[(F t).prod (inferInstance : MeasurableSpace ℝ),
      Subtype.instMeasurableSpace.prod (F t)]
      (fun p : Ω × ℝ => ((⟨min p.2.toNNReal t, mem_Iic.2 (min_le_right _ _)⟩ : Iic t), p.1)) := by
    refine Measurable.prodMk ?_ (@measurable_fst Ω ℝ (F t) _)
    exact Measurable.subtype_mk
      ((measurable_real_toNNReal.comp (@measurable_snd Ω ℝ (F t) _)).min measurable_const)
  have hg : Measurable[(F t).prod (inferInstance : MeasurableSpace ℝ)]
      (fun p : Ω × ℝ => Real.cot (gLim a m e x B (min p.2.toNNReal t) p.1 / 2)) :=
    GapContraction.measurable_cot'.comp
      (((measurable_gLim_Iic F hBad hBc ha t).comp hφ).div_const 2)
  have h := measurable_intervalIntegral' (mα := F t)
    (g := fun ω u => Real.cot (gLim a m e x B (min u.toNNReal t) ω / 2)) hg s
  convert h using 1
  funext ω
  unfold cotInt
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le s.coe_nonneg] at hu
  have : u.toNNReal ≤ t := by
    rw [Real.toNNReal_le_iff_le_coe]; exact hu.2.trans (by exact_mod_cast hst)
  simp only [min_eq_left this]

theorem summable_iff_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Summable f ↔ ∑' n, ENNReal.ofReal (f n) ≠ ⊤ := by
  constructor
  · intro h; rw [← ENNReal.ofReal_tsum_of_nonneg hf h]; exact ENNReal.ofReal_ne_top
  · intro h
    have := ENNReal.summable_toReal h
    simpa [ENNReal.toReal_ofReal (hf _)] using this

theorem measurableSet_fin0 (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (ha : 0 < a) : MeasurableSet {ω | Fin0 a m e x B ω} := by
  have h1 : {ω | Fin0 a m e x B ω} =
      (⋂ N : ℕ, {ω | ∑' n, ENNReal.ofReal (Jd a m e x B n (N : ℝ≥0) ω) ≠ ⊤}) ∩
        ⋂ N : ℕ, {ω | Yv a m e x B (eps a m e 0) (N : ℝ≥0) ω < ⊤} := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Fin0, Good]
    exact and_congr (forall_congr' fun N =>
      summable_iff_tsum_ofReal_ne_top fun n => Jd_nonneg n _ ω) Iff.rfl
  rw [h1]
  refine MeasurableSet.inter (MeasurableSet.iInter fun N => ?_) (MeasurableSet.iInter fun N => ?_)
  · exact (Measurable.ennreal_tsum fun n => (Jd_measurable hBm hBc ha n _).ennreal_ofReal)
      (measurableSet_singleton ⊤).compl
  · exact measurableSet_lt (measurable_Yv hBm hBc ha _ _) measurable_const

end Meas

/-! ### The radial process -/

section Proc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}

/-- The gap path. -/
def gapPath (q ρ μ x : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Angle :=
  fun t => gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B t ω

/-- The good event. -/
def Fin (q ρ μ x : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  Fin0 ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B ω

/-- The default radial path. -/
def radDefault : Radial := ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

open Classical in
/-- **The radial process.** -/
def radProc (q ρ μ w x : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Radial :=
  if Fin q ρ μ x B ω then build w x (gapPath q ρ μ x B ω) else radDefault

variable {q ρ μ w x : ℝ}

theorem continuous_build {G : Angle} (hG : Continuous G) (h : ∀ t, noCollisionTime G t) :
    Continuous (build w x G).W ∧ ∀ i, Continuous ((build w x G).V i) := by
  have hcI := continuous_cotInt hG h
  refine ⟨(continuous_const.add hcI).sub hG, fun i => ?_⟩
  simp only [build]
  split_ifs
  · exact continuous_const.add hcI
  · exact continuous_const

theorem radProc_W (t : ℝ≥0) (ω : Ω) : (radProc q ρ μ w x B ω).W t =
    if Fin q ρ μ x B ω then w + x + cotInt (gapPath q ρ μ x B ω) t - gapPath q ρ μ x B ω t
    else 0 := by
  unfold radProc; split_ifs <;> rfl

theorem radProc_V (i : ℕ) (t : ℝ≥0) (ω : Ω) : (radProc q ρ μ w x B ω).V i t =
    if Fin q ρ μ x B ω then (if i = 0 then w + x + cotInt (gapPath q ρ μ x B ω) t else 0)
    else 0 := by
  by_cases h : Fin q ρ μ x B ω
  · by_cases hi : i = 0
    · simp [radProc, build, h, hi]
    · simp [radProc, build, h, hi]
  · simp [radProc, radDefault, h]

theorem radProc_life (ω : Ω) : (radProc q ρ μ w x B ω).life = ⊤ := by
  unfold radProc; split_ifs <;> rfl

theorem continuous_radProc (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (ω : Ω) :
    Continuous (radProc q ρ μ w x B ω).W ∧ ∀ i, Continuous ((radProc q ρ μ w x B ω).V i) := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  unfold radProc
  split_ifs with h
  · exact continuous_build (continuous_gLim hBc ha h.1) (noCollisionTime_gLim hBc ha h)
  · exact ⟨continuous_const, fun _ => continuous_const⟩

theorem measurableSet_fin (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) : MeasurableSet {ω | Fin q ρ μ x B ω} :=
  measurableSet_fin0 hBm hBc (by linarith)

/-- The pasts of the radial process are measurable for a filtration in which `B` is adapted and
the good event is known from the start. -/
theorem measurable_past (F : Filtration ℝ≥0 mΩ) (hBad : ∀ t, Measurable[F t] (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hF : ∀ t, MeasurableSet[F t] {ω | Fin q ρ μ x B ω}) (t : ℝ≥0) :
    Measurable[F t] fun ω => (radProc q ρ μ w x B ω).past t := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hG : ∀ s, s ≤ t → Measurable[F t] fun ω => gapPath q ρ μ x B ω s := fun s hs =>
    (gLim_measurable F hBad hBc ha s).mono (F.mono hs) le_rfl
  have hC : ∀ s, s ≤ t → Measurable[F t] fun ω => cotInt (gapPath q ρ μ x B ω) s := fun s hs =>
    measurable_cotInt_gLim F hBad hBc ha hs
  letI : MeasurableSpace Ω := F t
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · refine Measurable.of_eval fun s => ?_
    simp only [radProc_W]
    exact Measurable.ite (hF t) (((measurable_const.add (hC _ (min_le_left t s))).sub
      (hG _ (min_le_left t s)))) measurable_const
  · refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    simp only [radProc_V]
    refine Measurable.ite (hF t) ?_ measurable_const
    split_ifs
    · exact measurable_const.add (hC _ (min_le_left t s))
    · exact measurable_const
  · have : (fun ω => if (radProc q ρ μ w x B ω).life ≤ (t : ℝ≥0∞) then
        (radProc q ρ μ w x B ω).life else ⊤) = fun _ => ⊤ := by
      funext ω; rw [radProc_life]; simp
    rw [this]; exact measurable_const

theorem measurable_radProc (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) : Measurable (radProc q ρ μ w x B) := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  set F := natFilt hBm
  have hBad : ∀ t, Measurable[F t] (B t) := natFilt_adapted hBm
  have hfin := measurableSet_fin (q := q) (μ := μ) (x := x) hBm hBc hρ
  have hG : ∀ s, Measurable fun ω => gapPath q ρ μ x B ω s := fun s =>
    (gLim_measurable F hBad hBc ha s).mono (F.le s) le_rfl
  have hC : ∀ s, Measurable fun ω => cotInt (gapPath q ρ μ x B ω) s := fun s =>
    (measurable_cotInt_gLim F hBad hBc ha le_rfl).mono (F.le s) le_rfl
  refine measurable_comap_iff.2 ?_
  show Measurable fun ω => ((radProc q ρ μ w x B ω).W, (radProc q ρ μ w x B ω).V,
    (radProc q ρ μ w x B ω).life, decide (Continuous (radProc q ρ μ w x B ω).W ∧
      ∀ i, Continuous ((radProc q ρ μ w x B ω).V i)))
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · refine Measurable.of_eval fun s => ?_
    simp only [radProc_W]
    exact Measurable.ite hfin ((measurable_const.add (hC s)).sub (hG s)) measurable_const
  · refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    simp only [radProc_V]
    refine Measurable.ite hfin ?_ measurable_const
    split_ifs
    · exact measurable_const.add (hC s)
    · exact measurable_const
  · have : (fun ω => (radProc q ρ μ w x B ω).life) = fun _ => ⊤ := funext fun ω => radProc_life ω
    rw [this]; exact measurable_const
  · have : (fun ω => decide (Continuous (radProc q ρ μ w x B ω).W ∧
        ∀ i, Continuous ((radProc q ρ μ w x B ω).V i))) = fun _ => true :=
      funext fun ω => decide_eq_true (continuous_radProc hBc hρ ω)
    rw [this]; exact measurable_const

theorem goodGap_gapPath (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) {ω : Ω}
    (hfin : Fin q ρ μ x B ω)
    (heq : ∀ t : ℝ≥0, gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B t ω =
      x + B t ω * -Real.sqrt q + ∫ r in (0 : ℝ)..t,
        ((ρ + 2) / 2 * Real.cot (gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B r.toNNReal ω / 2)
          - q * μ)) :
    GoodGap q ρ μ x (fun t => B t ω) (gapPath q ρ μ x B ω) := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hc := continuous_gLim hBc ha hfin.1
  have hnc := noCollisionTime_gLim hBc ha hfin
  refine ⟨hc, gLim_mem_Icc hBc ha hfin, hnc, fun t => ?_⟩
  have hi := GapContraction.intervalIntegrable_cot hc (hnc t)
  have h := heq t
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  unfold gapPath cotInt
  rw [h]; ring

end Proc

/-! ### Existence -/

section Exist

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {q ρ μ w x : ℝ}

theorem ae_fin_eq (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, Fin q ρ μ x B ω ∧ ∀ t : ℝ≥0, gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B t ω =
      x + B t ω * -Real.sqrt q + ∫ r in (0 : ℝ)..t,
        ((ρ + 2) / 2 * Real.cot (gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B r.toNNReal ω / 2)
          - q * μ) :=
  ae_gapSolution hB.toIsPreBrownianReal hBc hBm (by linarith) hx

/-- The augmented filtration of the construction. -/
def radFilt (q ρ μ x : ℝ) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) : Filtration ℝ≥0 mΩ :=
  augFilt (natFilt hBm) {ω | Fin q ρ μ x B ω}ᶜ (measurableSet_fin hBm hBc hρ).compl

theorem radFilt_apply (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (t : ℝ≥0) : radFilt q ρ μ x hBm hBc hρ t =
      natFilt hBm t ⊔ MeasurableSpace.generateFrom {{ω | Fin q ρ μ x B ω}ᶜ} := rfl

theorem adapted_radFilt (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (t : ℝ≥0) : Measurable[radFilt q ρ μ x hBm hBc hρ t] (B t) := by
  rw [radFilt_apply]
  exact (natFilt_adapted hBm t).mono le_sup_left le_rfl

theorem measurableSet_radFilt (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (t : ℝ≥0) :
    MeasurableSet[radFilt q ρ μ x hBm hBc hρ t] {ω | Fin q ρ μ x B ω} := by
  rw [radFilt_apply]
  have : MeasurableSet[natFilt hBm t ⊔ MeasurableSpace.generateFrom {{ω | Fin q ρ μ x B ω}ᶜ}]
      {ω | Fin q ρ μ x B ω}ᶜ :=
    (le_sup_right : MeasurableSpace.generateFrom {{ω | Fin q ρ μ x B ω}ᶜ} ≤ _) _
      (MeasurableSpace.measurableSet_generateFrom rfl)
  simpa using this.compl

theorem measure_not_fin (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    P {ω | Fin q ρ μ x B ω}ᶜ = 0 := by
  have h : ∀ᵐ ω ∂P, Fin q ρ μ x B ω :=
    (ae_fin_eq (μ := μ) (q := q) hB hBm hBc hρ hx).mono fun ω h => h.1
  exact h

theorem indep_radFilt [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (radFilt q ρ μ x hBm hBc hρ s) P := by
  have h1 : Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (natFilt hBm s) P :=
    (InteractingSLE.OneForce.isFilteredBrownianReal_natFilt hB hBm).2.2 s t hst
  have h2 : P {ω | Fin q ρ μ x B ω}ᶜ = 0 := measure_not_fin (q := q) (μ := μ) hB hBm hBc hρ hx
  rw [radFilt_apply]
  exact indep_sup_null h1 h2

theorem isFilteredBrownianReal_radFilt [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) :
    InteractingSLE.IsFilteredBrownianReal (radFilt q ρ μ x hBm hBc hρ) B P := by
  exact ⟨hB, adapted_radFilt hBm hBc hρ, fun s t hst => indep_radFilt hB hBm hBc hρ hx hst⟩

/-- **Existence for the one-force radial equation.** -/
theorem radialSDE_radProc [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    RadialSDE q μ (CircleWord.one w (w + x) ρ) P (radFilt q ρ μ x hBm hBc hρ)
      (radProc q ρ μ w x B) B := by
  refine ⟨inferInstance, measurable_radProc hBm hBc hρ,
    isFilteredBrownianReal_radFilt hB hBm hBc hρ hx, fun t => ?_, ?_⟩
  · exact measurable_past _ (adapted_radFilt hBm hBc hρ) hBc hρ
      (measurableSet_radFilt hBm hBc hρ) t
  · filter_upwards [ae_fin_eq (μ := μ) (q := q) hB hBm hBc hρ hx] with ω ⟨hfin, heq⟩
    have hr : radProc q ρ μ w x B ω = build w x (gapPath q ρ μ x B ω) := by
      unfold radProc; rw [if_pos hfin]
    rw [hr]
    exact solves_build hρ (goodGap_gapPath hBc hρ hfin heq)

end Exist

end IGBlueprint.Lib.OneLaw
