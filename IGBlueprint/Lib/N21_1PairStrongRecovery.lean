import IGBlueprint.Lib.N21_1PairCanonicalRead
import IGBlueprint.RadialMarkov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

def decodePast (c : RadialCode) : Angle × (ℕ → Angle) × ℝ≥0∞ :=
  ((decodeRadial c).W,(decodeRadial c).V,(decodeRadial c).life)

theorem measurable_decodePast : Measurable decodePast :=
  (measurable_decodeAngle.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => measurable_decodeAngle.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- The measurable frozen past of every actual solution is recovered
from the Brownian path stopped at the observation time. The measurable
reading is obtained from the one-point conditional law of its code. -/
theorem radial_recovers_continuous {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXm : Measurable X)
    (hs : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω)) (t : ℝ≥0) :
    Recovers P (fun ω s => B (min t s) ω) (fun ω => (X ω).past t) := by
  let b (ω : Ω) := enc (B · ω)
  have hBm (s : ℝ≥0) : Measurable (B s) := (hB.2.1 s).mono (F.le s) le_rfl
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval hBm)
  obtain ⟨g,hg,hread,hpast⟩ := exists_canonical_radial_read hq hB hBc hB0 hX hXm hs
  obtain ⟨f,hf,he⟩ := hpast t
  have hm : MeasurableSet {c : PCode | stopRadialCode t (g c)=f (stopAngleCode t c)} :=
    measurableSet_eq_fun ((measurable_stopRadialCode t).comp hg) (hf.comp (measurable_stopAngleCode t))
  have he' := (ae_map_iff hb.aemeasurable hm).1 he
  have hXc : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i) :=
    hs.mono fun ω hω => ⟨hω.1.1,hω.1.2.1⟩
  refine ⟨(Measurable.of_eval fun s => hBm (min t s)).aemeasurable,
    fun path => decodePast (f (enc path)),measurable_decodePast.comp (hf.comp IGBlueprint.Lib.OneStrong.measurable_enc),?_⟩
  filter_upwards [hread,hXc,he'] with ω hreadω hcont heω
  have hu : enc (fun s => B (min t s) ω)=stopAngleCode t (b ω) := by
    simp [b,stopAngleCode,decodeAngle_enc (hBc ω)]
  change stopRadialCode t (g (b ω))=f (stopAngleCode t (b ω)) at heω
  change g (b ω)=encodeRadial (X ω) at hreadω
  change decodePast (f (enc (fun s => B (min t s) ω)))=(X ω).past t
  rw [hu,← heω,hreadω]
  have hstop := (past_of_stopRadialCode (encodeRadial (X ω)) t).symm
  simpa only [decodePast,decodeRadial_encode hcont] using hstop

/-- A continuous measurable version of the Brownian path may be used in
the completed original filtration even if the original experiment has
exceptional discontinuous paths. -/
theorem filteredBrownian_hull_version {B B' : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hB' : IsBrownianReal B' P)
    (hm : ∀ t, Measurable (B' t)) (hae : ∀ᵐ ω ∂P, ∀ t, B' t ω=B t ω) :
    IsFilteredBrownianReal (IGBlueprint.Lib.RMk.hullFilt F P) B' P := by
  have h := filteredBrownian_hull hB
  refine ⟨hB',?_,?_⟩
  · intro t S hS
    exact MeasurableSpace.measurableSet_inf.2 ⟨hm t hS,⟨B t ⁻¹' S,hB.2.1 t hS,
      hae.mono fun ω he => by simp only [mem_preimage,he t]⟩⟩
  · intro s t hst
    have hi := h.2.2 s t hst
    rw [Indep_iff] at hi ⊢
    intro A C hA hC
    obtain ⟨R,hR,rfl⟩ := hA
    have he : (fun ω => B' t ω-B' s ω) ⁻¹' R =ᵐ[P] (fun ω => B t ω-B s ω) ⁻¹' R :=
      hae.mono fun ω hh => by simp only [mem_preimage,hh t,hh s]
    rw [measure_congr (he.inter EventuallyEqSet.rfl),measure_congr he]
    exact hi _ _ ⟨R,hR,rfl⟩ hC

/-- The precise frozen strong recovery assertion for every radial word,
on every original experiment allowed by the frozen radial equation. -/
theorem radialStrong_all {q μ : ℝ} (hq : 0 < q) (a : CircleWord) : RadialStrong q μ a := by
  intro e F X B hs t
  letI : IsProbabilityMeasure e.law := hs.1
  have hB := hs.2.2.1
  have hX := hs.2.2.2.1
  obtain ⟨B',hm,hc,h0,hB',hae⟩ := QuantumZipper.RS.exists_good_version0 hB.1
  let F' := IGBlueprint.Lib.RMk.hullFilt F e.law
  have hF' : IsFilteredBrownianReal F' B' e.law := filteredBrownian_hull_version hB hB' hm hae
  have hs' : ∀ᵐ ω ∂e.law, (X ω).solves q μ a (B' · ω) := by
    filter_upwards [hs.2.2.2.2,hae] with ω hsol he
    rw [show (B' · ω)=(B · ω) from funext he]
    exact hsol
  obtain ⟨-,f,hf,he⟩ := radial_recovers_continuous hq hF' hc h0
    (fun t => (hX t).mono (IGBlueprint.Lib.RMk.le_hullFilt F e.law t) le_rfl) hs.2.1 hs' t
  refine ⟨(Measurable.of_eval fun s => (hB.2.1 (min t s)).mono (F.le _) le_rfl).aemeasurable,f,hf,?_⟩
  filter_upwards [he,hae] with ω hω hh
  rw [← show (fun s => B' (min t s) ω)=(fun s => B (min t s) ω) from funext fun s => hh (min t s)]
  exact hω

end IGBlueprint.Lib.N21_1Pair
