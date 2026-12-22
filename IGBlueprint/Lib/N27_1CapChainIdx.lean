import IGBlueprint.Lib.N27_1CapChainBare

/-! Node 27.1 (board draft, igc-c2): **the cover cap chain with map-back codes indexed by
(opening, template index).**

`ae_cap_chain_idx` is `CapChainBare.ae_cap_chain_bare` with the map-back code of the step at a stop
datum `x` of the form `F₀ (opening x) (ι x)`: the code depends on the datum only through the
template opening and the template index. With `CoverFiber`/`TurnRead` (the opening and the index
are read from the path and the turn), the whole step decoder at a stop is a function of the
prefix read, the opening and the index: the input shape for `positive_of_corridor`'s h1s. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapChainIdx

open CapChainBare

theorem ae_cap_chain_idx (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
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
    ∃ F₀ : Opening → (i : ℕ) → Curve →
        C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph),
      (∀ o i, Measurable (F₀ o i)) ∧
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
            (F₀ (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
              (ι (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
            (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) := by
  have h41 := launch41_of hk
  obtain ⟨Gb, hGb⟩ := N4_6.exists_atOpening hk h41 N4_6.ready_bare hN
  have hex : ∀ (o : Opening) (i : ℕ), ∃ F : Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph), Measurable F ∧
      (0 < o.z.im → ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          F c w = e.inv s (pt (o.f (value (w : Sph))))) := by
    intro o i
    by_cases hz : 0 < o.z.im
    · obtain ⟨F, hF, hFe⟩ := CapChain.exists_capBox_code o hz
        (R := 3 * (cv.T i).R) (by linarith [(hc.small i).1])
      exact ⟨F, hF, fun _ => hFe⟩
    · exact ⟨fun _ => ContinuousMap.const _ (pt 0), measurable_const, fun h => absurd h hz⟩
  choose F₀ hF₀m hF₀e using hex
  refine ⟨Gb, hGb.1, F₀, hF₀m, fun n c0 => ?_⟩
  have hw := CoverWords.words_of_subset hp.2 hc fun i _ hx => (hG i hx).1
  refine CapChainCover.ae_cap_chain_cover h22 hk hIT hU hV hp hpk hrep hV0 hb hN hc hw hGcm hGc
    hι hsel (Dc := fun _ => Gb) (hGb.1.comp measurable_snd)
    (F := fun x => F₀ (CapOpening.opening p.ρ (cv.T (ι x)) x) (ι x)) ?_
    (fun x _ => hF₀e _ _ (CapSelect.z_pos_of_small (hc.small (ι x)))) hσ0 h0 n c0
  intro x hx
  have hgx := hG (ι x) (hsel x hx).2
  obtain ⟨-, -, hrdy⟩ := CoverWords.words_of_mem hp.2 (hc.small (ι x)) hgx.1
  refine hDmod_bare hk h41 hN hrdy (OpeningWord.word_locations_outside fun j => ?_) hGb
  rw [location_opening (hc.small (ι x)) hgx.1.1 j]
  exact hgx.2

end CapChainIdx

end IGBlueprint.Lib.N27_1
