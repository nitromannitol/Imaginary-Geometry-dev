import IGBlueprint.Lib.N27_1CoverWords
import IGBlueprint.Lib.N27_1CapChain
import IGBlueprint.Lib.N27_1ChordalStep

/-! Node 27.1 (board draft, igc-c2): **the cap chain of a countable cap cover with one fixed bare
decoder.**

On the word set of a template the single mark of the template word sits at the explicit location
`CoverWords.loc z (2π − X(s))` (`location_opening`). If it also lies off the outer flat
(`farSet`, measurable), the identity launch of the word matches the bare identity launch on the
nest (`idLaunch_matches_bare`). So the bare 4.6 graph `Gb` of the nest decodes the model of every
template word (`hDmod_bare`, through 4.1 clause 1 `Launch41`, proved). The map-back extension is
the measurable cap-box code of each opening (`CapChain.exists_capBox_code`).

`ae_cap_chain_bare`: for a valid cover whose word sets lie in `wordSet ∩ farSet`, there are a
measurable `Gb` and per-stop measurable map-back codes `F` such that, at every radial-clock cap
stop, a.s. under the exit law on the cap event, the chain state at the next stop is the cap-step
decoder (with `Gb` and `F`) of the field and the chain state at the stop. The premises are the
original 22.1–26.1 inputs (`H22`, `InteriorTests`, the exit window data, `CandidateRep`), the
cover and its measurable first index, the chart read `Gc`, and the chain start `σ0`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapChainBare

/-- Stop data at which the mark of the template word lies off the outer flat. -/
def farSet (N : Nest) (T : CapOpening.Template) : Set (ℝ × PlaneRay) :=
  {x | CoverWords.loc T.z (2 * π - CoverWords.angle x) ∉ Ioo N.outer.l N.outer.r}

theorem measurableSet_farSet (N : Nest) (T : CapOpening.Template) :
    MeasurableSet (farSet N T) :=
  (CoverWords.measurable_loc T.z measurableSet_Ioo).compl

/-- The mark location of a template opening. -/
theorem location_opening {ρ : ℝ} {N : Nest} {T : CapOpening.Template}
    (hs : CapOpening.Small N T) {x : ℝ × PlaneRay} (hpc : x.2 ∈ N20_0.planeCont)
    (j : (CapOpening.opening ρ T x).a.Idx) :
    (CapOpening.opening ρ T x).location j =
      CoverWords.loc T.z (2 * π - CoverWords.angle x) := by
  have ho := CapOpening.opening_a (ρ := ρ) (T := T) hpc
  have hz : 0 < (CapOpening.opening ρ T x).z.im := CapSelect.z_pos_of_small hs
  have h1 := OpeningWord.location_eq _ hz j
  rw [OpeningWord.gap_lifted' _ ho j] at h1
  rw [h1, CoverWords.angle_eq hpc]
  rfl

/-- **The bare graph decodes the model of a word with no mark in the outer flat.** -/
theorem hDmod_bare {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {N : Nest} (hN : N.valid)
    {w : Word} (hw : w.ready)
    (hno : ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ Set.range w.xL ∪ Set.range w.xR)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ c ∂paired k w,
      G ((N4_6.idLaunch w).localField N k c.2) = (N4_6.idLaunch w).segment N c.1 := by
  have h := ae_decode_model_of_launch41 hk h41 hN (N4_6.idLaunch_valid hN hw)
    (N4_6.idLaunch_valid hN N4_6.ready_bare) (idLaunch_matches_bare hN k hw.1 hno)
    (ae_decode_idLaunch hk hN hG)
  have hf := N4_1.experiment_aemeasurable hN (N4_6.idLaunch_valid hN hw) hk
  have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hG.1.comp measurable_snd) measurable_fst
  unfold Launch.experiment at h
  rw [ae_map_iff hf hs] at h
  filter_upwards [h] with c hc
  exact hc

/-- **The cap chain of a countable cap cover, with one fixed bare decoder.** -/
theorem ae_cap_chain_bare (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {cv : CapSelect.Cover} (hc : cv.Valid N V U)
    (hG : ∀ i, cv.G i ⊆ CoverWords.wordSet (cv.T i) ∩ farSet N (cv.T i))
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (hGc : FieldRead.PrefixChartRead Gc)
    {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    (hsel : ∀ x ∈ cv.event Gc p.ρ, x ∈ cv.sel Gc p.ρ (ι x))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) :
    ∃ Gb : Fld N.middle.inside → Curve, Measurable Gb ∧
    ∃ F : (x : ℝ × PlaneRay) → Curve →
        C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T (ι x)).R}, Sph),
      (∀ x, Measurable (F x)) ∧
      ∀ (n : ℕ) (c0 : Curve × Fld N.middle.inside), ∀ᵐ y ∂exitJoint p m V U,
        stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
          (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y ∈ cv.event Gc p.ρ →
        CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) (n + 1) =
          capStepDecoder (U := U)
            (CapRead.capChart Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
            (CapRead.capTerm Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)) N p)
            Gb
            (F (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
            (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) := by
  have h41 := launch41_of hk
  obtain ⟨Gb, hGb⟩ := N4_6.exists_atOpening hk h41 N4_6.ready_bare hN
  have hex : ∀ x : ℝ × PlaneRay, ∃ F : Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T (ι x)).R}, Sph), Measurable F ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T (ι x)).R},
          F c w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T (ι x)) x).f (value (w : Sph)))) :=
    fun x => CapChain.exists_capBox_code _ (CapSelect.z_pos_of_small (hc.small (ι x)))
      (by linarith [(hc.small (ι x)).1])
  choose F hFm hFe using hex
  refine ⟨Gb, hGb.1, F, hFm, fun n c0 => ?_⟩
  have hw := CoverWords.words_of_subset hp.2 hc fun i _ hx => (hG i hx).1
  refine CapChainCover.ae_cap_chain_cover h22 hk hIT hU hV hp hpk hrep hV0 hb hN hc hw hGcm hGc
    hι hsel (Dc := fun _ => Gb) (hGb.1.comp measurable_snd) ?_ (fun x _ => hFe x) hσ0 h0 n c0
  intro x hx
  have hgx := hG (ι x) (hsel x hx).2
  obtain ⟨-, -, hrdy⟩ := CoverWords.words_of_mem hp.2 (hc.small (ι x)) hgx.1
  refine hDmod_bare hk h41 hN hrdy (OpeningWord.word_locations_outside fun j => ?_) hGb
  rw [location_opening (hc.small (ι x)) hgx.1.1 j]
  exact hgx.2

end CapChainBare

end IGBlueprint.Lib.N27_1
