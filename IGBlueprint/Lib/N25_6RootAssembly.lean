import IGBlueprint.Lib.N25_6RationalTerminalEvent
import IGBlueprint.Lib.N25_6RayLaterAimed
import IGBlueprint.Lib.N25_6Tested

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Assemble the exact receiving assertion from one rational-cut
conditional event and absolute angle transport of every Aimed
chart to a later separated rational cut. -/
theorem terminal_complete {k : ℝ} (hk : flowing k) (hInt : InteriorTests k)
    (hOrdInput : ∀ U V m,properData U m→exitWindow V U→
      ∀ᵐ y∂exitJoint (Seed.flow k 0 0) m V U,y.1.ordinaryTo (y.1.exitTime V)) :
    ∀ d : Steps,d.valid→∀ z∈H,∀ x : ℝ,
      let J:=maximal (.flow k 0 0) (around hWin z) (fun u=>d.mean (u+z))
      ∀ᵐ y∂J,terminalLands z x y.1→
        (limUnder (𝓝[>] x) d.value-limUnder (𝓝[<] x) d.value)/lam k≤-2∧
        (∃ s F α,RayAimedData k z y.1 x s F α)∧
        ∀ s F α,RayAimedData k z y.1 x s F α→
          let hL:=limUnder (𝓝[<] x) d.value
          let hR:=limUnder (𝓝[>] x) d.value
          ∃ a:ℝ,Tendsto (fun t:ℝ=>α (t+Complex.I)) atTop (𝓝 a)∧
            Tendsto (fun t:ℝ=>α (t+Complex.I)) atBot (𝓝 (a-fullTurn))∧
            avoid k≤ -(hR-chi k*(a-fullTurn))/lam k-1∧
            avoid k≤ (hL-chi k*a)/lam k-1 := by
  intro d hd z hz x J
  have hχ : chi k≠0 := by
    unfold chi QuantumZipper.chiC
    have hsq:=Real.sq_sqrt hk.1.le
    have hp:=Real.sqrt_pos.2 hk.1
    intro h
    field_simp [hp.ne'] at h
    nlinarith [hk.2]
  obtain ⟨hEx,hEvent⟩:=rational_terminal_event hz hk (x:=x) hd hInt hOrdInput
  filter_upwards [hEvent] with y hy
  obtain ⟨hC,hAd,hOrd,hCont,hGen,hSep,hTerminal⟩:=hy
  intro hLand
  have hzx : z≠(x:ℂ):=fun h=>by rw [h] at hz;exact absurd (show 0<(x:ℂ).im from hz) (by simp)
  have hNoX (u:ℝ) (hu:Ray.live (around hWin z) y.1 u) : Ray.atPoint hWin z y.1 u≠(x:ℂ) := by
    intro he
    have hH:=mem_centered_window.1 (live_point_mem hEx hC hAd hu)
    change Ray.atPoint hWin z y.1 u∈H at hH
    rw [he] at hH
    exact absurd (show 0<(x:ℂ).im from hH) (by simp)
  obtain ⟨s,hs,hsi,hsf⟩:=exists_fresh_tail hEx hC hAd hOrd hzx hNoX hLand
  obtain ⟨q,hq,hqLive⟩:=exists_later_rational_live hEx hC hAd hs
  have hFreshQ : terminalFresh z q y.1 :=
    ⟨hqLive,fresh_later hEx hC hAd hs hqLive hq.le hsi hsf⟩
  have hQ := hTerminal q hFreshQ hLand
  refine ⟨hQ.1,?_,?_⟩
  · obtain ⟨F,α,hData⟩ := actual_aimed_data hz hk hEx hC hAd hCont hqLive
      hFreshQ.2.1 hFreshQ.2.2 (hSep q hqLive) hLand
    exact ⟨q,F,α,hFreshQ,hData⟩
  · intro t F α hAim hL hR
    obtain ⟨r,hr,hrLive⟩:=exists_later_rational_live hEx hC hAd hAim.1.1
    have hFreshR : terminalFresh z r y.1 :=
      ⟨hrLive,fresh_later hEx hC hAd hAim.1.1 hrLive hr.le hAim.1.2.1 hAim.1.2.2⟩
    have hRtest:=hTerminal r hFreshR hLand
    obtain ⟨hTop,hBot⟩:=ray_later_aimed hz hk hχ hEx hC hAd hCont hGen hr hrLive
      (hSep r hrLive) hLand hAim
    exact ⟨terminalRayAngle z x r y.1,hTop,hBot,hRtest.2.1,hRtest.2.2⟩

end IGBlueprint.Lib.N25_6
