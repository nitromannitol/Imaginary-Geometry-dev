import IGBlueprint.Lib.OneUnique
import InteractingSLE.Spec.Sec2.AssemblyCode

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # One force: the solution is a functional of the driving path

The pathwise construction does not anticipate: the gap path up to time `t` only depends on the
driving path up to time `t` (`gLim_congr`). Decoding a path from its dyadic values
(`InteractingSLE.Sec2.Assembly`) gives a measurable map `decC` from all paths to continuous paths
that fixes continuous paths. Hence the past of every solution at time `t` is a measurable function
of the Brownian motion stopped at `t` (`radialStrong_one`). -/

namespace IGBlueprint.Lib.OneStrong

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
  IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapEst IGBlueprint.Lib.GapLimit InteractingSLE.Bessel
open QuantumZipper.RS (CPath canonBM toCPath)
open InteractingSLE.Sec2.Assembly (PCode enc dec UC)

/-! ### Decoding paths -/

/-- The code of `g` is uniformly continuous on the dyadic times of every `[0, N]`. -/
def goodCode (g : ℝ≥0 → ℝ) : Prop := ∀ N : ℕ, UC (enc g) N

/-- The decoded path (zero when the code is not good). -/
def decP (g : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := if goodCode g then dec (enc g) else fun _ => 0

theorem continuous_decP (g : ℝ≥0 → ℝ) : Continuous (decP g) := by
  unfold decP
  split_ifs with h
  · refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact ((h N).continuousOn).continuousAt (Iic_mem_nhds hN)
  · exact continuous_const

theorem decP_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) : decP g = g := by
  have hgood : goodCode g := fun N => InteractingSLE.Sec2.Assembly.uc_enc hg.continuousOn
  unfold decP; rw [if_pos hgood]
  funext t; exact InteractingSLE.Sec2.Assembly.dec_enc hg.continuousWithinAt

theorem measurable_enc : Measurable (enc : (ℝ≥0 → ℝ) → PCode) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurableSet_goodCode : MeasurableSet {g : ℝ≥0 → ℝ | goodCode g} := by
  have : {g : ℝ≥0 → ℝ | goodCode g} = ⋂ N : ℕ, enc ⁻¹' {c | UC c N} := by
    ext g; simp [goodCode]
  rw [this]
  exact MeasurableSet.iInter fun N =>
    measurable_enc (InteractingSLE.Sec2.Assembly.measurableSet_UC _)

theorem measurable_decP : Measurable decP := by
  refine Measurable.of_eval fun t => ?_
  have : (fun g : ℝ≥0 → ℝ => decP g t) = fun g => if goodCode g then dec (enc g) t else 0 := by
    funext g; unfold decP; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite measurableSet_goodCode
    (InteractingSLE.Sec2.Assembly.measurable_dec.comp (measurable_enc.prodMk measurable_const))
    measurable_const

/-- The decoded continuous path. -/
def decC (g : ℝ≥0 → ℝ) : CPath := ⟨decP g, continuous_decP g⟩

theorem measurable_decC : Measurable decC := measurable_decP.subtype_mk

/-! ### Non-anticipation -/

theorem pathSol_congr {b w₁ w₂ : ℝ → ℝ} {x : ℝ} (hb : Admissible b) (hw₁ : Continuous w₁)
    (hw₂ : Continuous w₂) {T : ℝ} (hT : 0 ≤ T) (heq : ∀ s ∈ Icc (0 : ℝ) T, w₁ s = w₂ s) :
    ∀ s ∈ Icc (0 : ℝ) T, pathSol b x w₁ s = pathSol b x w₂ s := by
  refine eq_pathSol hb hw₂ hT (continuousOn_pathSol hb hw₁ hT) (fun s hs => ?_)
  rw [← heq s hs]; exact pathSol_eq hb hw₁ hs.1

theorem gLim_congr {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ} (hc₁ : ∀ ω, Continuous (B₁ · ω))
    (hc₂ : ∀ ω, Continuous (B₂ · ω)) {a m e x : ℝ} (ha : 0 < a) {ω₁ : Ω₁} {ω₂ : Ω₂} {t : ℝ≥0}
    (h : ∀ s ≤ t, B₁ s ω₁ = B₂ s ω₂) {u : ℝ≥0} (hu : u ≤ t) :
    gLim a m e x B₁ u ω₁ = gLim a m e x B₂ u ω₂ := by
  unfold gLim
  congr 1
  funext n
  unfold U gProc
  have hpi := GapTest.pi_gt_two
  have hε := eps_pos (m := m) (e := e) ha n
  have hεπ : eps a m e n < π := by linarith [eps_le_pi (m := m) (e := e) ha n]
  refine pathSol_congr (admissible_gDrift ha.le hε hεπ)
    ((continuous_realPath hc₁ ω₁).const_mul e) ((continuous_realPath hc₂ ω₂).const_mul e)
    t.coe_nonneg (fun s hs => ?_) u ⟨u.coe_nonneg, hu⟩
  simp only [realPath]
  rw [h _ (Real.toNNReal_le_iff_le_coe.2 hs.2)]

theorem past_build_congr {w x : ℝ} {G₁ G₂ : Angle} {t : ℝ≥0} (h : ∀ u ≤ t, G₁ u = G₂ u) :
    (build w x G₁).past t = (build w x G₂).past t := by
  have hc : ∀ v ≤ t, cotInt G₁ v = cotInt G₂ v := fun v hv => by
    unfold cotInt
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le v.coe_nonneg] at hu
    have : u.toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (by exact_mod_cast hv))
    simp only [h _ this]
  simp only [Radial.past, build]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext s
    simp only
    rw [hc _ (min_le_left _ _), h _ (min_le_left _ _)]
  · funext i s
    by_cases hi : i = 0
    · simp only [hi, if_true]; rw [hc _ (min_le_left _ _)]
    · simp only [hi, if_false]

/-! ### The past as a functional of the path -/

/-- The past at `t` of the radial path built from a continuous path. -/
def pastMap (q ρ μ w x : ℝ) (t : ℝ≥0) (p : CPath) :=
  (build w x (gapPath q ρ μ x canonBM p)).past t

theorem measurable_pastMap {q ρ μ w x : ℝ} (hρ : -2 < ρ) (t : ℝ≥0) :
    Measurable (pastMap q ρ μ w x t) := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  set F := natFilt QuantumZipper.RS.measurable_canonBM
  have hBad : ∀ s, Measurable[F s] (canonBM s) :=
    natFilt_adapted QuantumZipper.RS.measurable_canonBM
  have hc := QuantumZipper.RS.continuous_canonBM
  have hG : ∀ s, Measurable fun p => gapPath q ρ μ x canonBM p s := fun s =>
    (gLim_measurable F hBad hc ha s).mono (F.le s) le_rfl
  have hC : ∀ s, Measurable fun p => cotInt (gapPath q ρ μ x canonBM p) s := fun s =>
    (measurable_cotInt_gLim F hBad hc ha le_rfl).mono (F.le s) le_rfl
  unfold pastMap
  simp only [Radial.past, build]
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_const)
  · exact Measurable.of_eval fun s => (measurable_const.add (hC _)).sub (hG _)
  · refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    by_cases hi : i = 0
    · simp only [hi, if_true]; exact measurable_const.add (hC _)
    · simp only [hi, if_false]; exact measurable_const

/-- **Strong solutions for one force.** -/
theorem radialStrong_one {q ρ μ w x : ℝ} (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    RadialStrong q μ (CircleWord.one w (w + x) ρ) := by
  intro e F X B h t
  have ha : 0 < (ρ + 2) / 2 := by linarith
  obtain ⟨B', hm, hc, h0, hB', hae⟩ := QuantumZipper.RS.exists_good_version0 h.2.2.1.1
  have hBm : ∀ s, Measurable (B s) := fun s => (h.2.2.1.2.1 s).mono (F.le s) le_rfl
  refine ⟨(Measurable.of_eval fun s => hBm (min t s)).aemeasurable,
    fun g => pastMap q ρ μ w x t (decC g), (measurable_pastMap hρ t).comp measurable_decC, ?_⟩
  filter_upwards [ae_eq_radProc hρ hx h hB' hm hc h0 hae, hae,
    ae_fin_eq (μ := μ) (q := q) hB' hm hc hρ hx] with ω hX hBeq hfe
  have hfin := hfe.1
  have hstop : (fun s => B (min t s) ω) = fun s => B' (min t s) ω :=
    funext fun s => (hBeq _).symm
  have hcont : Continuous fun s => B' (min t s) ω :=
    (hc ω).comp (continuous_const.min continuous_id)
  rw [hstop, hX]
  unfold radProc
  rw [if_pos hfin]
  unfold pastMap
  apply past_build_congr
  intro u hu
  refine gLim_congr QuantumZipper.RS.continuous_canonBM hc ha (t := t) (fun s hs => ?_) hu
  show decP (fun s => B' (min t s) ω) s = B' s ω
  rw [decP_of_continuous hcont]
  show B' (min t s) ω = B' s ω
  rw [min_eq_right hs]

end IGBlueprint.Lib.OneStrong
