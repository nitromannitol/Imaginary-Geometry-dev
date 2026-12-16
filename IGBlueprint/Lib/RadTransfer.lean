import IGBlueprint.Lib.OneStrong

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Almost sure path properties of the one-force radial law

The radial law is the image of Wiener measure on continuous paths under `radProc`. The driving
path can be read back from the radial path (`bOf`, decoded by `decC`), so almost sure statements
about `radProc` of the coordinate process pass to the radial law, with no measurability
requirement on the statement (`ae_radial_of_ae`). -/

namespace IGBlueprint.Lib.RadTransfer

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
  IGBlueprint.Lib.OneStrong IGBlueprint.Lib.GapLimit
open QuantumZipper.RS (CPath canonBM toCPath)
open InteractingSLE.Sec2.Assembly (enc dec dyad)

/-! ### Transfer along a map with an almost sure left inverse -/

theorem ae_map_of_leftInverse {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Ω → α} (hX : Measurable X) {L : α → Ω} (hL : Measurable L)
    {R : Set α} (hR : MeasurableSet R) (hRX : ∀ r ∈ R, X (L r) = r)
    (hgood : ∀ᵐ ω ∂P, X ω ∈ R ∧ L (X ω) = ω) {p : α → Prop} (hp : ∀ᵐ ω ∂P, p (X ω)) :
    ∀ᵐ r ∂(P.map X), p r := by
  have hall : ∀ᵐ ω ∂P, (X ω ∈ R ∧ L (X ω) = ω) ∧ p (X ω) := hgood.and hp
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  set T : Set α := Rᶜ ∪ L ⁻¹' N with hT
  have hTm : MeasurableSet T := hR.compl.union (hL hNm)
  have hsub : {r | ¬ p r} ⊆ T := by
    intro r hr
    by_contra hrT
    simp only [hT, mem_union, mem_compl_iff, not_or, not_not, mem_preimage] at hrT
    obtain ⟨hrR, hrN⟩ := hrT
    have hω : ¬ ¬ ((X (L r) ∈ R ∧ L (X (L r)) = L r) ∧ p (X (L r))) := fun h => hrN (hNsub h)
    push_neg at hω
    have := hω.2
    rw [hRX r hrR] at this
    exact hr this
  have hT0 : P.map X T = 0 := by
    rw [Measure.map_apply hX hTm]
    refine measure_mono_null (t := N) ?_ hN0
    intro ω hω
    simp only [hT, mem_preimage, mem_union, mem_compl_iff] at hω
    by_contra hωN
    have hω' : ¬ ¬ ((X ω ∈ R ∧ L (X ω) = ω) ∧ p (X ω)) := fun h => hωN (hNsub h)
    push_neg at hω'
    rcases hω with h | h
    · exact h hω'.1.1
    · rw [hω'.1.2] at h; exact hωN h
  exact measure_mono_null hsub hT0

/-! ### Measurable readings of a radial path -/

theorem measurable_obs : Measurable fun r : Radial => (r.W, r.V, r.life,
    decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := Measurable.of_comap_le le_rfl

theorem measurable_W (t : ℝ≥0) : Measurable fun r : Radial => r.W t :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_obs)

theorem measurable_V (i : ℕ) (t : ℝ≥0) : Measurable fun r : Radial => r.V i t :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp measurable_obs)))

/-- Radial paths with continuous coordinates. -/
def Cont : Set Radial := {r | Continuous r.W ∧ ∀ i, Continuous (r.V i)}

theorem measurableSet_cont : MeasurableSet Cont := by
  have hd : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_obs))
  have : Cont = (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹'
      {true} := by
    ext r; simp [Cont]
  rw [this]
  exact hd (measurableSet_singleton _)

theorem eq_of_dyad {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n k, f (dyad n k) = g (dyad n k)) : f = g := by
  have he : enc f = enc g := funext fun n => funext fun k => h n k
  funext t
  rw [← InteractingSLE.Sec2.Assembly.dec_enc hf.continuousWithinAt,
    ← InteractingSLE.Sec2.Assembly.dec_enc hg.continuousWithinAt, he]

/-- The set where a measurable self-map of radial paths with continuous values fixes a continuous
path is measurable. -/
theorem measurableSet_fixed {f : Radial → Radial} (hf : Measurable f) (hfc : ∀ r, f r ∈ Cont) :
    MeasurableSet {r | r ∈ Cont ∧ f r = r} := by
  have e : {r | r ∈ Cont ∧ f r = r} = Cont ∩ ((⋂ n : ℕ, ⋂ k : ℕ,
      {r | (f r).W (dyad n k) = r.W (dyad n k)}) ∩
      ((⋂ i : ℕ, ⋂ n : ℕ, ⋂ k : ℕ, {r | (f r).V i (dyad n k) = r.V i (dyad n k)}) ∩
      {r | (f r).life = r.life})) := by
    ext r
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hc, he⟩
      exact ⟨hc, fun n k => by rw [he], fun i n k => by rw [he], by rw [he]⟩
    · rintro ⟨hc, hW, hV, hl⟩
      refine ⟨hc, ?_⟩
      have h1 : (f r).W = r.W := eq_of_dyad (hfc r).1 hc.1 hW
      have h2 : (f r).V = r.V := funext fun i => eq_of_dyad ((hfc r).2 i) (hc.2 i) (hV i)
      cases hfr : f r with
      | mk W V l =>
        cases r with
        | mk W' V' l' =>
          rw [hfr] at h1 h2 hl
          simp only at h1 h2 hl
          rw [h1, h2, hl]
  rw [e]
  have hW : ∀ t, Measurable fun r => (f r).W t := fun t => (measurable_W t).comp hf
  have hV : ∀ i t, Measurable fun r => (f r).V i t := fun i t => (measurable_V i t).comp hf
  have hl : Measurable fun r => (f r).life := measurable_life.comp hf
  refine measurableSet_cont.inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun (hW _) (measurable_W _)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun (hV i _) (measurable_V i _)
  · exact measurableSet_eq_fun hl measurable_life

/-! ### The coordinate Brownian motion started at zero -/

/-- The coordinate process started at zero. -/
def canonBM0 : ℝ≥0 → CPath → ℝ := fun t f => f.1 t - f.1 0

theorem measurable_canonBM0 (t : ℝ≥0) : Measurable (canonBM0 t) :=
  (QuantumZipper.RS.measurable_canonBM t).sub (QuantumZipper.RS.measurable_canonBM 0)

theorem continuous_canonBM0 (f : CPath) : Continuous (canonBM0 · f) :=
  f.2.sub continuous_const

theorem canonBM0_zero (f : CPath) : canonBM0 0 f = 0 := sub_self _

/-- Wiener measure on continuous paths. -/
theorem exists_wiener : ∃ P : Measure CPath, IsProbabilityMeasure P ∧
    IsBrownianReal canonBM0 P ∧ ∀ᵐ f ∂P, f.1 0 = 0 := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  have hm := QuantumZipper.RS.measurable_toCPath hBm hBc
  refine ⟨P.map (toCPath B hBc), inferInstance, ?_, ?_⟩
  · have hW := QuantumZipper.RS.isBrownianReal_canonBM hB.toIsPreBrownianReal hBm hBc
    have h0 : ∀ᵐ f ∂(P.map (toCPath B hBc)), f.1 0 = 0 := by
      have hS : MeasurableSet {f : CPath | f.1 0 = 0} :=
        measurableSet_eq_fun (QuantumZipper.RS.measurable_canonBM 0) measurable_const
      exact (ae_map_iff hm.aemeasurable hS).2 (Eventually.of_forall fun ω => hB0 ω)
    refine ⟨hW.toIsPreBrownianReal.congr fun t => ?_,
      Eventually.of_forall continuous_canonBM0⟩
    filter_upwards [h0] with f hf
    simp [canonBM0, canonBM, hf]
  · have hS : MeasurableSet {f : CPath | f.1 0 = 0} :=
      measurableSet_eq_fun (QuantumZipper.RS.measurable_canonBM 0) measurable_const
    exact (ae_map_iff hm.aemeasurable hS).2 (Eventually.of_forall fun ω => hB0 ω)

/-! ### Reading the driving path back -/

variable {q ρ μ w x : ℝ}

/-- The driving path of a one-force radial path. -/
def bOf (q ρ μ w x : ℝ) (r : Radial) (t : ℝ≥0) : ℝ :=
  (r.W t - w - q * μ * t + ρ / 2 * (r.V 0 t - (w + x))) / Real.sqrt q

theorem measurable_bOf : Measurable (bOf q ρ μ w x) := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold bOf
  exact ((((measurable_W t).sub measurable_const).sub measurable_const).add
    (measurable_const.mul ((measurable_V 0 t).sub measurable_const))).div_const _

theorem bOf_build {b G : Angle} (hq : 0 < q) (h : GoodGap q ρ μ x b G) (t : ℝ≥0) :
    bOf q ρ μ w x (build w x G) t = b t := by
  have hG := h.2.2.2 t
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  show ((w + x + cotInt G t - G t) - w - q * μ * t + ρ / 2 * ((w + x + cotInt G t) - (w + x)))
    / Real.sqrt q = b t
  rw [div_eq_iff hs, hG]; ring

/-- The left inverse of the radial process. -/
def readB (q ρ μ w x : ℝ) (r : Radial) : CPath := decC (bOf q ρ μ w x r)

theorem measurable_readB : Measurable (readB q ρ μ w x) :=
  measurable_decC.comp measurable_bOf

theorem readB_radProc (hq : 0 < q) (hρ : -2 < ρ) {f : CPath}
    (hfin : Fin q ρ μ x canonBM0 f)
    (heq : ∀ t : ℝ≥0, gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x canonBM0 t f =
      x + canonBM0 t f * -Real.sqrt q + ∫ r in (0 : ℝ)..t,
        ((ρ + 2) / 2 * Real.cot (gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x canonBM0
          r.toNNReal f / 2) - q * μ))
    (hf0 : f.1 0 = 0) :
    readB q ρ μ w x (radProc q ρ μ w x canonBM0 f) = f := by
  have hgood := goodGap_gapPath continuous_canonBM0 hρ hfin heq
  have hr : radProc q ρ μ w x canonBM0 f = build w x (gapPath q ρ μ x canonBM0 f) := by
    unfold radProc; rw [if_pos hfin]
  have hb : bOf q ρ μ w x (radProc q ρ μ w x canonBM0 f) = fun t => canonBM0 t f := by
    funext t; rw [hr]; exact bOf_build hq hgood t
  have hf : (fun t => canonBM0 t f) = f.1 := by
    funext t; simp [canonBM0, hf0]
  apply Subtype.ext
  show decP (bOf q ρ μ w x (radProc q ρ μ w x canonBM0 f)) = f.1
  rw [hb, decP_of_continuous (continuous_canonBM0 f), hf]

/-- **Almost sure statements pass from the coordinate process to the radial law.** -/
theorem ae_radial_of_ae (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    {P : Measure CPath} [IsProbabilityMeasure P] (hB : IsBrownianReal canonBM0 P)
    (hP0 : ∀ᵐ f ∂P, f.1 0 = 0) {p : Radial → Prop}
    (hp : ∀ᵐ f ∂P, p (radProc q ρ μ w x canonBM0 f)) :
    ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), p r := by
  rw [radial_eq_map hρ hx hB measurable_canonBM0 continuous_canonBM0 canonBM0_zero]
  set X := radProc q ρ μ w x canonBM0 with hXdef
  have hX : Measurable X := measurable_radProc measurable_canonBM0 continuous_canonBM0 hρ
  have hXc : ∀ f, X f ∈ Cont := fun f => continuous_radProc continuous_canonBM0 hρ f
  have hR := measurableSet_fixed (f := fun r => X (readB q ρ μ w x r))
    (hX.comp measurable_readB) (fun r => hXc _)
  refine ae_map_of_leftInverse hX measurable_readB hR (fun r hr => hr.2) ?_ hp
  filter_upwards [ae_fin_eq (q := q) (μ := μ) hB measurable_canonBM0 continuous_canonBM0 hρ hx,
    hP0] with f ⟨hfin, heq⟩ hf0
  have hL := readB_radProc (w := w) hq hρ hfin heq hf0
  exact ⟨⟨hXc f, show X (readB q ρ μ w x (X f)) = X f by rw [hL]⟩, hL⟩

end IGBlueprint.Lib.RadTransfer
