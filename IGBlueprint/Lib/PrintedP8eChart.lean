import IGBlueprint.Lib.PrintedP8eHull
import IGBlueprint.Lib.PrintedP8eLaw
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N37_3Gm
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# The chart of a stopped line as a bank chart

The inverse Loewner map of the line up to a time, on a half disk anchored on the real line, is a
bank chart of the complement of the line up to that time. It is measurable in the record of the
stopped line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N42_1Announced InteractingSLE QuantumZipper

/-- The half plane off the line up to a time, with possibly the time `⊤`. -/
def offLine (a : Stage) (σ : ℝ≥0∞) : Set ℂ :=
  IGBlueprint.H \ closure (range fun s : ℝ≥0 => a.η (min (s : ℝ≥0∞) σ).toNNReal)

theorem isOpen_offLine (a : Stage) (σ : ℝ≥0∞) : IsOpen (offLine a σ) :=
  QuantumZipper.isOpen_H.sdiff isClosed_closure

theorem stoppedDomain_eq_offLine {a : Stage} (ha : a.generated) {σ : ℝ≥0∞} (hσ : σ ≤ a.life) :
    stoppedDomain a σ = offLine a σ := by
  have h := rest_eq (x := 0) ha hσ (s := fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) σ).toNNReal)
    fun t => by simp
  unfold offLine
  refine Eq.trans ?_ h.symm
  ext z
  simp

theorem offLine_anti (a : Stage) {σ τ : ℝ≥0∞} (h : σ ≤ τ) (hσ : σ ≠ ⊤) :
    offLine a τ ⊆ offLine a σ := by
  refine sdiff_subset_sdiff_right (closure_mono ?_)
  rintro _ ⟨s, rfl⟩
  have h1 : min (s : ℝ≥0∞) σ ≠ ⊤ := ne_top_of_le_ne_top hσ (min_le_right _ _)
  refine ⟨(min (s : ℝ≥0∞) σ).toNNReal, ?_⟩
  show a.η (min (((min (s : ℝ≥0∞) σ).toNNReal : ℝ≥0) : ℝ≥0∞) τ).toNNReal = _
  rw [ENNReal.coe_toNNReal h1, min_eq_left ((min_le_right _ _).trans h)]

theorem offLine_coe {w : Word} {a : Stage} (h : Reg w a) (t : ℝ≥0) :
    offLine a t = IGBlueprint.H \ a.η '' Icc 0 t := by
  have h1 : range (fun s : ℝ≥0 => a.η (min (s : ℝ≥0∞) t).toNNReal) = a.η '' Icc 0 t := by
    have e : ∀ s : ℝ≥0, (min (s : ℝ≥0∞) t).toNNReal = min s t := fun s => by
      rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨min s t, ⟨zero_le, min_le_right _ _⟩, by simp only [e]⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, by simp only [e, min_eq_left hs.2]⟩
  unfold offLine
  rw [h1, (isCompact_Icc.image h.cont).isClosed.closure_eq]

/-- The inverse map of the line up to `t` on the half disk of radius `ρ` at `p` is a bank chart of
the complement of the line up to `t`. -/
theorem bank_chart_line {w : Word} {a : Stage} (h : Reg w a) (hl : 0 < a.life) {t : ℝ≥0}
    (htl : (t : ℝ≥0∞) ≤ a.life) {p ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ∀ z, 0 < z.im → f z = fwdMapInv a.toDrive.realDriver t (p + ρ * z)) :
    bankChart (IGBlueprint.H \ a.η '' Icc 0 t) 1 f := by
  have hW : Continuous a.toDrive.realDriver := h.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact h.zero
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  have him : ∀ z : ℂ, z ∈ halfDisk 1 → (p + ρ * z : ℂ) ∈ QuantumZipper.H := fun z hz => by
    show 0 < ((p : ℂ) + ρ * z).im
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos hρ hz.1
  have he : EqOn f (fun z => fwdMapInv a.toDrive.realDriver t (p + ρ * z)) (halfDisk 1) :=
    fun z hz => hf z hz.1
  have hmem : ∀ z ∈ halfDisk 1, f z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t :=
    fun z hz => by
      rw [he hz]
      exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht (him z hz)
  have hg : ∀ z ∈ halfDisk 1, fwdMap a.toDrive.realDriver t (f z) = p + ρ * z := fun z hz => by
    rw [he hz]
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht (him z hz)
  refine ⟨one_pos, ?_, ?_, fun z hz => off_hull_off_line h hl htl (hmem z hz), ?_⟩
  · refine DifferentiableOn.congr ?_ he
    exact (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).comp
      (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => (p : ℂ) + ρ * z) (halfDisk 1)) him
  · intro z hz z' hz' h1
    have h2 := congrArg (fwdMap a.toDrive.realDriver t) h1
    rw [hg z hz, hg z' hz'] at h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel h2)
  · intro x hx L hL hLc
    by_contra hcon
    have h1 : NeBot (𝓝[halfDisk 1] (x : ℂ) ⊓ 𝓟 {z | f z ∈ L}) := by
      refine frequently_mem_iff_neBot.1 ?_
      exact (not_eventually.1 hcon).mono fun z hz => not_not.1 hz
    set U := Ultrafilter.of (𝓝[halfDisk 1] (x : ℂ) ⊓ 𝓟 {z | f z ∈ L}) with hU
    have hUl := Ultrafilter.of_le (𝓝[halfDisk 1] (x : ℂ) ⊓ 𝓟 {z | f z ∈ L})
    rw [← hU] at hUl
    have hUd : ∀ᶠ z in (U : Filter ℂ), z ∈ halfDisk 1 :=
      (hUl.trans inf_le_left) eventually_mem_nhdsWithin
    have hUL : ∀ᶠ z in (U : Filter ℂ), f z ∈ L :=
      (hUl.trans inf_le_right) (mem_principal_self _)
    obtain ⟨y, hyL, hy⟩ := hLc.ultrafilter_le_nhds (U.map f) (le_principal_iff.2 hUL)
    have hfy : Tendsto f U (𝓝 y) := hy
    have hyc : y ∈ closure (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) :=
      mem_closure_of_tendsto hfy (hUd.mono fun z hz => hmem z hz)
    have hyo : y ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t :=
      sub_off_hull h hl htl (C := {y}) isPreconnected_singleton
        (singleton_subset_iff.2 (hL hyL)) rfl hyc rfl
    have hcont : ContinuousAt (fwdMap a.toDrive.realDriver t) y :=
      (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW ht).continuousOn.continuousAt
        ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hyo)
    have h2 : Tendsto (fun z => fwdMap a.toDrive.realDriver t (f z)) U
        (𝓝 (fwdMap a.toDrive.realDriver t y)) := hcont.tendsto.comp hfy
    have h3 : Tendsto (fun z : ℂ => (p : ℂ) + ρ * z) U (𝓝 (p + ρ * x)) := by
      have h4 : Tendsto (fun z : ℂ => z) U (𝓝 (x : ℂ)) :=
        (hUl.trans inf_le_left).trans nhdsWithin_le_nhds
      exact (h4.const_mul _).const_add _
    have h5 := tendsto_nhds_unique (h2.congr' (hUd.mono fun z hz => hg z hz)) h3
    have h6 := QuantumZipper.Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW
      (show 0 < y.im from hyo.1) ht hyo.2 (t := t) ⟨ht, le_rfl⟩
    rw [h5] at h6
    simp at h6

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The chart of the record of a stopped line, as a function of the point. -/
def lineChart (Z : Stage) (p ρ : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then fwdMapInv Z.toDrive.realDriver Z.life.toNNReal (p + ρ * z) else 0

/-- The record, replaced where its drive does not start at `0`. -/
def startRecord (Z : Stage) : Stage := if Z.W 0 = 0 then Z else default

theorem measurable_lineChart {Z : Ω → Stage} (hZ : Measurable Z)
    (hZc : ∀ ω, Continuous (Z ω).W) (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Measurable fun ω => lineChart (startRecord (Z ω)) p ρ := by
  have hG : Measurable fun ω => startRecord (Z ω) :=
    Measurable.ite (((N37_3Stage.measurable_W_at 0).comp hZ) (measurableSet_singleton 0)) hZ
      measurable_const
  have hGc : ∀ ω, Continuous (startRecord (Z ω)).W := fun ω => by
    unfold startRecord
    split
    · exact hZc ω
    · exact continuous_const
  have hG0 : ∀ ω, (startRecord (Z ω)).W 0 = 0 := fun ω => by
    unfold startRecord
    split
    · assumption
    · rfl
  have hs : Measurable fun ω => (startRecord (Z ω)).life.toNNReal :=
    (Lib.PathMeasurable.measurable_life.comp hG).ennreal_toNNReal
  refine measurable_pi_iff.2 fun z => ?_
  unfold lineChart
  by_cases hz : 0 < z.im
  · simp only [ite_eq_left hz]
    refine Lib.N37_3Gm.measurable_unzip hG hGc hG0 hs ?_
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos hρ hz
  · simp only [ite_eq_right hz, measurable_const]

/-- The chart of a record which agrees with the line up to the time `t` is the chart of the line. -/
theorem lineChart_eq {Z a : Stage} (hZc : Continuous Z.W) (hac : Continuous a.W)
    (ha0 : a.W 0 = 0) {t : ℝ≥0} (hl : Z.life = t)
    (hW : ∀ s : ℝ≥0, Z.W s = a.W (min (s : ℝ≥0∞) t).toNNReal) (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {z : ℂ} (hz : 0 < z.im) :
    lineChart (startRecord Z) p ρ z = fwdMapInv a.toDrive.realDriver t (p + ρ * z) := by
  have e : ∀ s : ℝ≥0, (min (s : ℝ≥0∞) t).toNNReal = min s t := fun s => by
    rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]
  have hZ0 : Z.W 0 = 0 := by
    rw [hW 0, e, min_eq_left (zero_le : (0 : ℝ≥0) ≤ t)]
    exact ha0
  have hZr : startRecord Z = Z := by simp only [startRecord, hZ0, ite_true]
  rw [hZr]
  simp only [lineChart, ite_eq_left hz, hl, ENNReal.toNNReal_coe]
  have him : ((p : ℂ) + ρ * z) ∈ QuantumZipper.H := by
    show 0 < ((p : ℂ) + ρ * z).im
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos hρ hz
  refine congrFun (congrFun (congrFun rfl _) _) _ |>.trans
    (InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc (hZc.comp continuous_real_toNNReal)
      (hac.comp continuous_real_toNNReal) ?_ ?_ t.coe_nonneg ?_ him)
  · show Z.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero]; exact hZ0
  · show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero]; exact ha0
  · intro r hr
    show Z.W r.toNNReal = a.W r.toNNReal
    rw [hW, e, min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]

end IGBlueprint.PrintedIV.Segment
