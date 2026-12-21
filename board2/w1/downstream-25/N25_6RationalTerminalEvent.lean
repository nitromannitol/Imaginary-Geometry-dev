import IGBlueprint.Lib.N25_6MaxCutTerminal
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N25_6MaxGeneratedSource
import IGBlueprint.Lib.N25_6InteriorComplete
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.S22
import IGBlueprint.S23

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1

/-- One event contains every rational live fresh landing cut, all
ordinary and admissible records, and their full generated sources.
The comparison from an arbitrary receiving chart to the countable
event is a deterministic geometric step. -/
theorem rational_terminal_event {z : ℂ} (hz : z∈H) {k x : ℝ} (hk : flowing k)
    {d : Steps} (hd : d.valid) (hInt : InteriorTests k)
    (hOrdInput : ∀ U V m,properData U m→exitWindow V U→
      ∀ᵐ y∂exitJoint (Seed.flow k 0 0) m V U,y.1.ordinaryTo (y.1.exitTime V)) :
    let U:=around hWin z
    let p:=Seed.flow k 0 0
    let m (w:ℂ):=d.mean (w+z)
    let P:=maximal p U m
    let hL:=limUnder (𝓝[<] x) d.value
    let hR:=limUnder (𝓝[>] x) d.value
    Exhausts U (exhauster U) ∧
    ∀ᵐ y∂P,Ray.consistent (exhauster U) y.1 ∧
      (∀ n,(y.1 n).admissibleTo (Ray.endTime U y.1 n)) ∧
      (∀ n,(y.1 n).ordinaryTo (Ray.endTime U y.1 n)) ∧
      (∀ n,y.1 n∈planeCont) ∧
      (∀ n,∃ e : PlaneRay,e.generated∧y.1 n=e.exitRay (exhauster U n)) ∧
      (∀ q : ℚ,Ray.live U y.1 q→
        (Ray.atClock U y.1 q).X q∈Ioo 0 fullTurn) ∧
      ∀ q : ℚ,terminalFresh z q y.1→terminalLands z x y.1→
        (hR-hL)/lam k≤-2∧
        avoid k≤ -(hR-chi k*(terminalRayAngle z x q y.1-fullTurn))/lam k-1∧
        avoid k≤ (hL-chi k*terminalRayAngle z x q y.1)/lam k-1 := by
  intro U p m P hL hR
  have hp : p.good := ordinary_seed_good hk
  have hU : properData U m := proper_seed_steps hd hz
  have h22 := n22_1 p U m hp hU
  have hEx : Exhausts U (exhauster U) := Classical.epsilon_spec h22.2.1
  have hMax : Maximal p U m (exhauster U) P :=
    Classical.epsilon_spec (h22.2.2.1 _ hEx).exists
  have hPres (n : ℕ) : ExitPrescription p m (exhauster U n)
      (exitJoint p m (exhauster U n) U) :=
    Classical.epsilon_spec (h22.1 _ (hEx.1 n).1).1.exists
  have hAdOne (n : ℕ) : ∀ᵐ y∂P,(y.1 n).admissibleTo (Ray.endTime U y.1 n) := by
    have h := (hPres n).2.1.mono fun _ hy=>hy.2.1
    rw [←(hMax.2.2 n).2] at h
    exact ae_of_ae_map (hMax.2.2 n).1 h
  have hAd := ae_all_iff.2 hAdOne
  have hContOne (n : ℕ) : ∀ᵐ y∂P,y.1 n∈planeCont := by
    have h := exit_continuous (hPres n)
    rw [←(hMax.2.2 n).2] at h
    exact ae_of_ae_map (hMax.2.2 n).1 h
  have hCont := ae_all_iff.2 hContOne
  have hOrd := maximal_ordinary_levels hEx hMax
    (fun V hV=>hOrdInput U V m hU hV)
  have hGen := maximal_generated_sources p hp hU hEx hMax
  have hSep := maximal_rational_separated p hp hU hEx hMax
  have hEvery (q : ℚ) (n : ℕ) := maximal_cut_terminal hz hk hd hInt hEx hMax hPres hAd hCont n q
    (hSep.mono fun _ hy=>hy q)
  have hRats := ae_all_iff.2 (fun q : ℚ=>ae_all_iff.2 (hEvery q))
  refine ⟨hEx,?_⟩
  filter_upwards [hAd,hCont,hOrd,hGen,hSep,hRats] with y hA hC hO hG hS hT
  refine ⟨hO.1,hA,hO.2,hC,hG,hS,?_⟩
  intro q hFresh hLand
  obtain ⟨n,hn⟩ := hFresh.1
  have hstrict := hn.trans_lt (adjacent_strict_record hEx hO.1 hA n).1
  exact hT q (n+1) hstrict hFresh hLand

end IGBlueprint.Lib.N25_6
