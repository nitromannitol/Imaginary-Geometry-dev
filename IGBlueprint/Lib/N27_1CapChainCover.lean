import IGBlueprint.Lib.N27_1CapSelect
import IGBlueprint.Lib.N27_1CapChainReg

/-! Node 27.1 (board draft, igc-c2): **the cap chain of the exit law for a countable cap cover.**

The selection rule is a cover (`CapSelect.Cover`): countably many small templates, each tested
through the chart read on countable dense subsets of the closed outer cap and the middle cap, with
a measurable first-index choice `ι`. The cap event is the union of the selection sets. The opening
at stop data `x` is the template `ι x` with the lifted word of the frozen ray.

`ae_cap_chain_cover` is `CapChainReg.ae_cap_chain_reg` for this rule: the chart conditions come
from the tests (`CapSelect.mapsTo_outer`, `CapSelect.mapsTo_middle`), the reading from
`CapSelect.hφ_cover`, the radius and the distance to the opening point from smallness, and the
lifted word from `CapOpening.opening_a`. What is left as premises:

* `Cover.Words`: the word conditions (valid, unforced, ready) on the measurable word sets;
* the decoders `Dc`/`hDmod` of the paired law of the template words, and the frozen extension
  `F`/`hFe`, as in `CapChainExit.ae_cap_chain`;
* the chain start `σ0`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapChainCover

/-- **The cap chain step at every radial-clock stop of a countable cap cover.** -/
theorem ae_cap_chain_cover (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {cv : CapSelect.Cover} (hc : cv.Valid N V U)
    (hw : cv.Words p.ρ) {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc)
    (hGc : FieldRead.PrefixChartRead Gc) {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    (hsel : ∀ x ∈ cv.event Gc p.ρ, x ∈ cv.sel Gc p.ρ (ι x))
    {Dc : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hDc : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => Dc z.1 z.2)
    (hDmod : ∀ x ∈ cv.event Gc p.ρ,
      ∀ᵐ c ∂paired k (CapOpening.opening p.ρ (cv.T (ι x)) x).word,
        Dc x ((N4_6.idLaunch (CapOpening.opening p.ρ (cv.T (ι x)) x).word).localField N k c.2) =
          (N4_6.idLaunch (CapOpening.opening p.ρ (cv.T (ι x)) x).word).segment N c.1)
    {F : (x : ℝ × PlaneRay) → Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T (ι x)).R}, Sph)}
    (hFe : ∀ x ∈ cv.event Gc p.ρ, ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
          ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T (ι x)).R},
            F x c w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T (ι x)) x).f (value (w : Sph)))))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) (n : ℕ)
    (c0 : Curve × Fld N.middle.inside) :
    ∀ᵐ y ∂exitJoint p m V U,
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
          (Dc (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
          (F (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
          (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) := by
  have ho : ∀ x ∈ cv.event Gc p.ρ, RadCap.Reg x →
      (CapOpening.opening p.ρ (cv.T (ι x)) x).a = x.2.lifted p.ρ x.1 ∧
      (CapOpening.opening p.ρ (cv.T (ι x)) x).usable N ∧
      (CapOpening.opening p.ρ (cv.T (ι x)) x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (CapOpening.opening p.ρ (cv.T (ι x)) x).f)
        (closure (points N.outer.inside)) (points V) ∧
      (CapOpening.opening p.ρ (cv.T (ι x)) x).word.ready := by
    intro x hx hreg
    have hsx := hsel x hx
    obtain ⟨hval, hunf, hrdy⟩ := hw (ι x) x hsx.2 hreg
    exact ⟨CapOpening.opening_a hsx.1.2, ⟨hval, hN, CapSelect.z_not_mem_of_small (hc.small (ι x))⟩,
      hunf, CapSelect.mapsTo_outer hN hc hGc hsx hreg, hrdy⟩
  have hgeom : ∀ x ∈ cv.event Gc p.ρ, RadCap.Reg x →
      0 < (CapOpening.opening p.ρ (cv.T (ι x)) x).z.im ∧
      (∀ w ∈ closure (points N.inner.inside), ‖w‖ ≤ 3 * (cv.T (ι x)).R) ∧
      (CapOpening.opening p.ρ (cv.T (ι x)) x).z ∉ closure (points N.inner.inside) ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (CapOpening.opening p.ρ (cv.T (ι x)) x).f)
        (closure (points N.inner.inside)) (points V) ∧
      ∀ z ∈ points N.middle.inside,
        0 < z.im ∧ z ≠ (CapOpening.opening p.ρ (cv.T (ι x)) x).z := by
    intro x hx hreg
    have hsx := hsel x hx
    have hs := hc.small (ι x)
    refine ⟨CapSelect.z_pos_of_small hs, fun w hw' => ?_,
      fun h => CapSelect.z_not_mem_of_small hs (CapSelect.inner_sub_outer hN h),
      (CapSelect.mapsTo_outer hN hc hGc hsx hreg).mono_left (CapSelect.inner_sub_outer hN),
      CapOpening.away_of_small (o := CapOpening.opening p.ρ (cv.T (ι x)) x) hN hs.1 hs.2.1
        hs.2.2⟩
    have h1 := hs.2.2 (CapSelect.inner_sub_outer hN hw')
    rwa [mem_closedBall, dist_zero_right] at h1
  exact CapChainReg.ae_cap_chain_reg h22 hk hIT hU hV hp hpk hrep hV0 hb hN
    (CapSelect.measurableSet_event hc hGcm p.ρ) ho hDc hDmod hGc
    (R := fun x => 3 * (cv.T (ι x)).R) hgeom hFe
    (CapOpening.measurable_inv (ρ := p.ρ) (T := cv.T) hι) (CapOpening.measurable_capLen hι N)
    hσ0 h0 n c0 (CapSelect.hφ_cover hp hrep hN hc hGcm hGc hι hsel hV0 hb hσ0 h0 n c0)

end CapChainCover

end IGBlueprint.Lib.N27_1
