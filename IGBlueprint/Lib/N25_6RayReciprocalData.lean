import IGBlueprint.Lib.N25_6AimedReciprocal
import IGBlueprint.Lib.N25_6AimedInverseRead
import IGBlueprint.Lib.N25_6PhaseClip
import IGBlueprint.Lib.N25_6ActualTailArc

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3 N22_1

/-- Reflect the reciprocal launch of a genuine Aimed chart using
one full generated source of the actual compact history. All
means and chart phases are read from the same absolute record. -/
theorem ray_reciprocal_data {z : ℂ} {x s T : ℝ} {γ : Ray}
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hc : ∀ n,γ n∈N20_0.planeCont)
    (hst : s<T) (hT : Ray.live (around hWin z) γ T)
    {e : PlaneRay} (he : e.generated)
    (hClock : ∀ u≤T,Ray.atClock (around hWin z) γ u=e.absolute u)
    {F : SphereMap}
    (hChord : ChordChart F (F '' half) (pt (e.η s+z)) (realPt x))
    (hUpper : F '' half⊆half\(translate z '' (pt '' e.trace s)))
    (hOldBank : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' e.trace s))
    (hRecBank : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    (hK : IsCompact (e.trace s)) (hFront : ∀ w∈e.trace s,-z.im<w.im)
    (hTail : ∀ u,s<u→Ray.live (around hWin z) γ u→pt (Ray.atPoint hWin z γ u)∈F '' half)
    (hLaunch : Tendsto (fun u=>InverseOn F half (pt (Ray.atPoint hWin z γ u))) (𝓝[>] s) (𝓝 (pt 0))) :
    let f:=localCoord F
    let g:=fun w=>e.jCoord s (f w-z)
    DifferentiableOn ℂ f H∧InjOn f H∧MapsTo (fun w=>f w-z) H (e.exterior s)∧
      DifferentiableOn ℂ g H∧InjOn g H∧MapsTo g H puncDisc∧
      ∃ r>0,∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball 0 r)∧
        EqOn G g (ball 0 r∩H)∧
        (∀ w∈ball 0 r,w.im=0→‖G w‖=1)∧G 0=cis (-e.U s) := by
  intro f g
  have hf := (N24_5Ray.atTip_of_generated he s).1
  obtain ⟨hFd,hFi,hExt⟩:=aimed_exterior hChord hUpper hRecBank hK hFront
  have hFin (w:ℂ) (hw:w∈H) : F (pt w)≠pole :=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ (hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩).1)
  have hLive (u:ℝ) (hu:u≤T) : Ray.live (around hWin z) γ u := by
    obtain ⟨n,hn⟩:=hT
    exact ⟨n,hu.trans hn⟩
  have hPath (u:ℝ) (hu:u∈Ioo s T) :
      (Ray.atPoint hWin z γ u)-z∈e.exterior s := by
    obtain ⟨v,hv,hvE⟩:=hTail u hu.1 (hLive _ hu.2.le)
    obtain ⟨w,hw,rfl⟩:=hv
    have h := congrArg value hvE
    change f w=Ray.atPoint hWin z γ u at h
    rw [←h]
    exact hExt hw
  have hClip := phase_absolute_at (e:=e) (T:=s) le_rfl
  have hRead : Ray.atClock (around hWin z) γ s=e.absolute s:=hClock s hst.le
  have hPath' (u:ℝ) (hu:u∈Ioo s T) :
      Ray.atPoint hWin z γ u-z∈(Ray.atClock (around hWin z) γ s).exterior s := by
    rw [hRead,hClip.2.1]
    exact hPath u hu
  have hDisk := actual_reciprocal_launch hEx hC hAd hc hst hT hPath'
  rw [hRead] at hDisk
  dsimp only at hDisk
  rw [hClip.2.2.1] at hDisk
  have hw : cis ((e.absolute s).w s)=cis (-e.U s) := by
    simp only [PlaneRay.w,PlaneRay.absolute,Function.comp_apply,min_self,N29_1.cis_neg_fracTurn]
  rw [hw] at hDisk
  let I (u:ℝ):=Function.invFunOn f H (Ray.atPoint hWin z γ u)
  have hTailEv : ∀ᶠ u in 𝓝[>] s,pt (Ray.atPoint hWin z γ u)∈F '' half :=
    (show ∀ᶠ u in 𝓝[>] s,u∈Ioo s T from Ioo_mem_nhdsGT hst).mono fun u hu=>hTail u hu.1 (hLive _ hu.2.le)
  have hIL := aimed_inverse_launch hChord (hUpper.trans diff_subset) hTailEv hLaunch
  have hIH : Tendsto I (𝓝[>] s) (𝓝[H] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hIL,hTailEv.mono fun _ h=>(aimed_inverse_coord hChord (hUpper.trans diff_subset) h).1⟩
  have hTip : Tendsto (fun u=>g (I u)) (𝓝[>] s) (𝓝 (cis (-e.U s))) := by
    refine hDisk.congr' ?_
    filter_upwards [hTailEv] with u hu
    change e.jCoord s (Ray.atPoint hWin z γ u-z)=e.jCoord s (f (I u)-z)
    exact (congrArg (fun a=>e.jCoord s (a-z))
      (aimed_inverse_coord hChord (hUpper.trans diff_subset) hu).2.2).symm
  exact ⟨hFd,hFi,hExt,aimed_reciprocal_launch hf hChord.1.2 hFd hFi hExt hFin hOldBank hIH hTip⟩

end IGBlueprint.Lib.N25_6
