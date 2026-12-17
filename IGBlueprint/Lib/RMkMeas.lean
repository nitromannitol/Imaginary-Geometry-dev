import IGBlueprint.Lib.RadTransfer

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # The one-force radial process as a measurable function of its start

The start `x` of the gap enters the construction only through the pathwise solution of
`X = x + e B + ∫ b(X)`, which equals the solution started at `0` and driven by `B + x / e`
(`gProc_bsh`). So every ingredient of the construction at `(x, ω)` equals the same ingredient at
start `0` for the process `bsh e B` on `ℝ × Ω` (`gLim_bsh`, `fin_bsh`, `radProc_bsh`), and the
measurability statements for a fixed start apply jointly in `(x, ω)`:

* `measurableSet_fin2`: the good event is jointly measurable;
* `measurable_radProc2`: the radial process is jointly measurable in `(w, x, ω)`;
* `measurable_kern`, `kern_eq`: its law is a measurable kernel in `(w, x)`, equal to the radial law
  of the one-force word for `x ∈ [0, 2π]`. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
  InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest IGBlueprint.Lib.GapEst
  IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou IGBlueprint.Lib.GapProps

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}

/-- The driving path with the start absorbed. -/
def bsh (e : ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → ℝ × Ω → ℝ := fun t p => B t p.2 + p.1 / e

theorem measurable_bsh (hBm : ∀ r, Measurable (B r)) (e : ℝ) (t : ℝ≥0) :
    Measurable (bsh e B t) :=
  ((hBm t).comp measurable_snd).add (measurable_fst.div_const e)

theorem continuous_bsh (hBc : ∀ ω, Continuous (B · ω)) (e : ℝ) (p : ℝ × Ω) :
    Continuous (bsh e B · p) := (hBc p.2).add continuous_const

theorem pathSol_shift {b w : ℝ → ℝ} (hb : Admissible b) (hw : Continuous w) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : pathSol b x w t = pathSol b 0 (fun s => w s + x) t := by
  have hw' : Continuous fun s => w s + x := hw.add continuous_const
  refine eq_pathSol (x := 0) hb hw' ht (continuousOn_pathSol hb hw ht) (fun s hs => ?_) t
    ⟨ht, le_rfl⟩
  rw [pathSol_eq hb hw hs.1]
  ring

variable {a m ε e : ℝ}

theorem gProc_bsh (hBc : ∀ ω, Continuous (B · ω)) (he : e ≠ 0) (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    gProc a m ε e x B t ω = gProc a m ε e 0 (bsh e B) t (x, ω) := by
  unfold gProc
  rw [pathSol_shift (w := fun s => e * realPath B ω s) (admissible_gDrift ha hε hεπ)
    (continuous_const.mul (continuous_realPath hBc ω)) x t.coe_nonneg]
  congr 1
  funext s
  simp only [realPath, bsh]
  field_simp

theorem gJ_bsh (hBc : ∀ ω, Continuous (B · ω)) (he : e ≠ 0) (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (x η : ℝ) (t : ℝ≥0) (ω : Ω) :
    gJ a m ε e x η B t ω = gJ a m ε e 0 η (bsh e B) t (x, ω) := by
  unfold gJ
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [gProc_bsh hBc he ha hε hεπ x _ ω]

section Lim

variable (hBc : ∀ ω, Continuous (B · ω)) (he : e ≠ 0) (ha : 0 < a)
include hBc he ha

theorem U_bsh (x : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    U a m e x B n t ω = U a m e 0 (bsh e B) n t (x, ω) := by
  have hpi := pi_gt_two
  exact gProc_bsh hBc he ha.le (eps_pos ha n) (by linarith [eps_le_pi (m := m) (e := e) ha n]) x t ω

theorem gLim_bsh (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    gLim a m e x B t ω = gLim a m e 0 (bsh e B) t (x, ω) := by
  unfold gLim
  simp only [U_bsh hBc he ha x _ t ω]

theorem Jd_bsh (x : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    Jd a m e x B n t ω = Jd a m e 0 (bsh e B) n t (x, ω) := by
  have hpi := pi_gt_two
  exact gJ_bsh hBc he ha.le (eps_pos ha (n + 1))
    (by linarith [eps_le_pi (m := m) (e := e) ha (n + 1)]) x _ t ω

theorem Yv_bsh (x η : ℝ) (t : ℝ≥0) (ω : Ω) :
    Yv a m e x B η t ω = Yv a m e 0 (bsh e B) η t (x, ω) := by
  have hpi := pi_gt_two
  unfold Yv
  congr 1
  funext n
  rw [gJ_bsh hBc he ha.le (eps_pos ha n) (by linarith [eps_le_pi (m := m) (e := e) ha n])]

theorem fin0_bsh (x : ℝ) (ω : Ω) :
    Fin0 a m e x B ω ↔ Fin0 a m e 0 (bsh e B) (x, ω) := by
  unfold Fin0 Good
  simp only [Jd_bsh hBc he ha x, Yv_bsh hBc he ha x]

end Lim

variable {q ρ μ : ℝ}

theorem e_ne (hq : 0 < q) : -Real.sqrt q ≠ 0 := neg_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)

theorem fin_bsh (hBc : ∀ ω, Continuous (B · ω)) (hq : 0 < q) (hρ : -2 < ρ) (x : ℝ) (ω : Ω) :
    Fin q ρ μ x B ω ↔ Fin q ρ μ 0 (bsh (-Real.sqrt q) B) (x, ω) :=
  fin0_bsh hBc (e_ne hq) (by linarith) x ω

theorem gapPath_bsh (hBc : ∀ ω, Continuous (B · ω)) (hq : 0 < q) (hρ : -2 < ρ) (x : ℝ)
    (ω : Ω) : gapPath q ρ μ x B ω = gapPath q ρ μ 0 (bsh (-Real.sqrt q) B) (x, ω) :=
  funext fun t => gLim_bsh hBc (e_ne hq) (by linarith) x t ω

theorem measurableSet_fin2 (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hq : 0 < q) (hρ : -2 < ρ) : MeasurableSet {p : ℝ × Ω | Fin q ρ μ p.1 B p.2} := by
  have h := measurableSet_fin (q := q) (μ := μ) (x := 0)
    (measurable_bsh hBm (-Real.sqrt q)) (continuous_bsh hBc (-Real.sqrt q)) hρ
  convert h using 1
  ext p
  exact fin_bsh hBc hq hρ p.1 p.2

theorem measurable_gapPath2 (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ≥0) :
    Measurable fun p : ℝ × Ω => gapPath q ρ μ p.1 B p.2 s := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hBm' := measurable_bsh hBm (-Real.sqrt q)
  have hBc' := continuous_bsh hBc (-Real.sqrt q)
  set F := natFilt hBm'
  have h := (gLim_measurable (m := q * μ) (e := -Real.sqrt q) (x := 0) F (natFilt_adapted hBm') hBc' ha s).mono
    (F.le s) le_rfl
  convert h using 1
  funext p
  rw [gapPath_bsh hBc hq hρ p.1 p.2]
  rfl

theorem measurable_cotInt2 (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ≥0) :
    Measurable fun p : ℝ × Ω => cotInt (gapPath q ρ μ p.1 B p.2) s := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hBm' := measurable_bsh hBm (-Real.sqrt q)
  have hBc' := continuous_bsh hBc (-Real.sqrt q)
  set F := natFilt hBm'
  have h := (measurable_cotInt_gLim (m := q * μ) (e := -Real.sqrt q) (x := 0) F (natFilt_adapted hBm') hBc' ha
    (le_refl s)).mono (F.le s) le_rfl
  convert h using 1
  funext p
  rw [gapPath_bsh hBc hq hρ p.1 p.2]
  rfl

open Classical in
/-- **The radial process is jointly measurable in `(w, x, ω)`.** -/
theorem measurable_radProc2 (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hq : 0 < q) (hρ : -2 < ρ) :
    Measurable fun p : (ℝ × ℝ) × Ω => radProc q ρ μ p.1.1 p.1.2 B p.2 := by
  have hpr : Measurable fun p : (ℝ × ℝ) × Ω => (p.1.2, p.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hfin : MeasurableSet {p : (ℝ × ℝ) × Ω | Fin q ρ μ p.1.2 B p.2} :=
    hpr (measurableSet_fin2 (μ := μ) hBm hBc hq hρ)
  have hG : ∀ s, Measurable fun p : (ℝ × ℝ) × Ω => gapPath q ρ μ p.1.2 B p.2 s := fun s => by
    have h := (measurable_gapPath2 (μ := μ) hBm hBc hq hρ s).comp hpr
    exact h
  have hC : ∀ s, Measurable fun p : (ℝ × ℝ) × Ω => cotInt (gapPath q ρ μ p.1.2 B p.2) s :=
    fun s => by
      have h := (measurable_cotInt2 (μ := μ) hBm hBc hq hρ s).comp hpr
      exact h
  have hw : Measurable fun p : (ℝ × ℝ) × Ω => p.1.1 + p.1.2 :=
    (measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
  refine measurable_comap_iff.2 ?_
  show Measurable fun p : (ℝ × ℝ) × Ω => ((radProc q ρ μ p.1.1 p.1.2 B p.2).W,
    (radProc q ρ μ p.1.1 p.1.2 B p.2).V, (radProc q ρ μ p.1.1 p.1.2 B p.2).life,
    decide (Continuous (radProc q ρ μ p.1.1 p.1.2 B p.2).W ∧
      ∀ i, Continuous ((radProc q ρ μ p.1.1 p.1.2 B p.2).V i)))
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · refine Measurable.of_eval fun s => ?_
    simp only [radProc_W]
    exact Measurable.ite hfin ((hw.add (hC s)).sub (hG s)) measurable_const
  · refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    simp only [radProc_V]
    refine Measurable.ite hfin ?_ measurable_const
    split_ifs
    · exact hw.add (hC s)
    · exact measurable_const
  · have : (fun p : (ℝ × ℝ) × Ω => (radProc q ρ μ p.1.1 p.1.2 B p.2).life) = fun _ => ⊤ :=
      funext fun p => radProc_life p.2
    rw [this]; exact measurable_const
  · have : (fun p : (ℝ × ℝ) × Ω => decide (Continuous (radProc q ρ μ p.1.1 p.1.2 B p.2).W ∧
        ∀ i, Continuous ((radProc q ρ μ p.1.1 p.1.2 B p.2).V i))) = fun _ => true :=
      funext fun p => decide_eq_true (continuous_radProc hBc hρ p.2)
    rw [this]; exact measurable_const

/-- The law of the radial process from `(w, x)`. -/
def kern (q ρ μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (p : ℝ × ℝ) : Measure Radial :=
  P.map (radProc q ρ μ p.1 p.2 B)

/-- **The law is a measurable kernel.** -/
theorem measurable_kern (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hq : 0 < q) (hρ : -2 < ρ) (P : Measure Ω) [SFinite P] :
    Measurable (kern q ρ μ B P) := by
  have hR := measurable_radProc2 (μ := μ) hBm hBc hq hρ
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : (fun p : ℝ × ℝ => kern q ρ μ B P p S) =
      fun p => P (Prod.mk p ⁻¹' ((fun p : (ℝ × ℝ) × Ω => radProc q ρ μ p.1.1 p.1.2 B p.2) ⁻¹' S)) :=
    funext fun p => by
      have hm : Measurable (radProc q ρ μ p.1 p.2 B) := measurable_radProc hBm hBc hρ
      rw [kern, Measure.map_apply hm hS]
      congr 1
  rw [e]
  exact measurable_measure_prodMk_left (hR hS)

theorem kern_eq (hρ : -2 < ρ) {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (w : ℝ) : kern q ρ μ B P (w, x) = radial q μ (CircleWord.one w (w + x) ρ) :=
  (radial_eq_map hρ hx hB hBm hBc hB0).symm

end IGBlueprint.Lib.RMk
