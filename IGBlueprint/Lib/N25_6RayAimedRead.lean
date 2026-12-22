import IGBlueprint.Lib.N25_6FrontTrace
import IGBlueprint.Lib.N25_6AimedAngleRead
import IGBlueprint.Lib.N25_6AimedInverseRead
import IGBlueprint.Lib.N25_6TerminalFiberAssembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped unitInterval Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3

/-- The actual Aimed chart data at any live fresh cut identify its
horizontal angle limits with the fixed sampled read. The exact
local-collar header matches advisor Q012. -/
theorem ray_aimed_read {z : ℂ} (hz : z∈H) {k x s : ℝ} (hk : flowing k) (hχ : chi k≠0)
    {γ : Ray}
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hc : ∀ n,γ n∈N20_0.planeCont)
    (hFresh : terminalFresh z s γ) (hLand : terminalLands z x γ)
    {F : SphereMap} {α : ℂ→ℝ}
    (hUpper : F '' half⊆half\(Ray.front hWin z γ s).trace)
    (hOldBank : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈(Ray.front hWin z γ s).trace)
    (hRecBank : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    (hChord : ChordChart F (F '' half) (Ray.front hWin z γ s).finish (realPt x))
    (hα : Lift H (localCoord F) α)
    (hTail : ∀ t,s<t→Ray.live (around hWin z) γ t→pt (Ray.atPoint hWin z γ t)∈F '' half)
    (hLaunch : Tendsto (fun u=>InverseOn F half (pt (Ray.atPoint hWin z γ u)))
      (𝓝[>] s) (𝓝 (pt 0)))
    (hBanks : ∃ r>0,∀ side:Side,∀ u∈side.ray,|u|<r→
      Tendsto (fun w=>(Ray.atClock (around hWin z) γ s).mean (Seed.flow k 0 0) s
        (localCoord F w-z)-chi k*α w) (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k))) :
    Tendsto (fun t:ℝ=>α (t+Complex.I)) atTop (𝓝 (terminalRayAngle z x s γ))∧
      Tendsto (fun t:ℝ=>α (t+Complex.I)) atBot (𝓝 (terminalRayAngle z x s γ-fullTurn)) := by
  let e:=Ray.atClock (around hWin z) γ s
  have hs := hFresh.1
  obtain ⟨hK,hFront⟩ := actual_front_clearance hz hEx hC hAd hc hs
  obtain ⟨hTrace,hFinish⟩ := front_trace_finish hAd hs
  have hgeo:=atClock_geometric hAd hs
  have hAt:=(hgeo.2.2.2 s le_rfl).2.1
  have hX:=(hgeo.2.2.2 s le_rfl).1
  obtain ⟨η,hηc,hηi,hη0,hη1,hηExt,hηH,hηRead,hDisk⟩ :=
    actual_fresh_centered_arc hz hEx hC hAd hc hs hFresh.2.1 hFresh.2.2 hLand
  let clock:=tailClock (Ray.endTime (around hWin z) γ) s
  have hE : StrictMono (Ray.endTime (around hWin z) γ) :=
    strictMono_nat_of_lt_succ fun n=>(adjacent_strict_record hEx hC hAd n).1
  obtain ⟨hcc,hcm,hc0,hcIm⟩ := tailClock_spec hE hs
  have hLive (u:ℝ) (hu:u∈Ioo 0 1) : s<clock u∧Ray.live (around hWin z) γ (clock u) := by
    have hu' : u∈Ico (0:ℝ) 1:=⟨hu.1.le,hu.2⟩
    have hle := hcm (show (0:ℝ)∈Ico 0 1 from by norm_num) hu' hu.1
    rw [hc0] at hle
    have hmem : clock u∈{t|s≤t∧Ray.live (around hWin z) γ t} := hcIm ▸ mem_image_of_mem clock hu'
    exact ⟨hle,hmem.2⟩
  have hTail' (u:ℝ) (hu:u∈Ioo 0 1) : pt (η u+z)∈F '' half := by
    rw [hηRead u ⟨hu.1.le,hu.2⟩]
    exact hTail _ (hLive u hu).1 (hLive u hu).2
  have hclock : Tendsto clock (𝓝[Ioo (0:ℝ) 1] 0) (𝓝[>] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_mem_nhdsWithin.mono fun u hu=>(hLive u hu).1⟩
    rw [←hc0]
    exact (hcc 0 (by norm_num)).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
  have hLaunch' : Tendsto (fun u=>InverseOn F half (pt (η u+z)))
      (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (pt 0)) := by
    refine (hLaunch.comp hclock).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hηRead u ⟨hu.1.le,hu.2⟩]
    rfl
  have hIL:=aimed_inverse_launch hChord (hUpper.trans diff_subset)
    (eventually_mem_nhdsWithin.mono fun u hu=>hTail' u hu) hLaunch'
  have hDisk' : Tendsto (e.jCoord s∘η) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (cis (-e.U s))) := by
    rw [←N29_1.cis_neg_fracTurn,←PlaneRay.w]
    exact hDisk.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  rw [hTrace] at hUpper hOldBank
  rw [hFinish] at hChord
  have hA := aimed_angle_read hk hχ hAt.1 hX hK hFront hηc hηi hη0 hη1 hηExt hηH
    hChord hUpper hOldBank hRecBank hα hTail' hIL hDisk' hBanks
  have heq : terminalRayAngle z x s γ=
    terminalAngleRead (exteriorPhase e s ((x:ℂ)-z)) (-(e.U s))
      (fun u=>if u=0 then cis (-e.U s) else e.jCoord s (η u))
      (fun u=>η u+z) x := by
    unfold terminalRayAngle
    apply terminalAngleRead_congr
    · intro u hu
      by_cases h0:u=0
      · simp [h0,e]
      · rcases hu.2.lt_or_eq with hu1|rfl
        · simp only [if_neg h0,if_pos hu1]
          rw [←hηRead u ⟨hu.1,hu1⟩,add_sub_cancel_right]
        · simp [e,show η 1=(x:ℂ)-z by rw [←hη1,add_sub_cancel_right]]
    · intro u hu
      rcases hu.2.lt_or_eq with hu1|rfl
      · simpa [hu1,clock] using (hηRead u ⟨hu.1,hu1⟩).symm
      · simp [hη1]
  rw [heq]
  exact hA

end IGBlueprint.Lib.N25_6
