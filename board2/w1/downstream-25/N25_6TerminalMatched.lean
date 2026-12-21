import IGBlueprint.Lib.N25_6ReceivingGrounded
import IGBlueprint.Lib.N25_6TerminalWord
import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.N4_1CorrA

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The matching law for the two-ended corridor includes its jumps.
A bounded harmonic discrepancy with zero adjacent bank values has
zero limit also at each of the finitely many omitted jump points. -/
theorem terminal_corridor_matched {C : Corridor} {k : ℝ} {w : Word} {m : ℂ→ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd
      (fun z=>m (C.f z)-chi k*C.a z-w.mean k z) (points C.outer))
    {E : Set ℝ} (hE : E.Finite)
    (hlocal : ∀ x∈C.contacts,∃ r>0,
      ball (x:ℂ) r∩H⊆points C.outer∧
      (∀ t∈Ioo (x-r) (x+r),t∉E→
        Tendsto (fun z=>m (C.f z)-chi k*C.a z-w.mean k z) (𝓝[H] (t:ℂ)) (𝓝 0))∧
      (∀ t∈Ioo (x-r) (x+r),t∈E→∃ δ>0,∃ M : ℝ,
        ∀ z∈ball (t:ℂ) δ∩H,|m (C.f z)-chi k*C.a z-w.mean k z|≤M)) :
    C.matched k w m := by
  intro x hx
  obtain ⟨r,hr,hsub,hlim,hbound⟩:=hlocal x hx
  exact ⟨r,hr,HarmRemovable.tendsto_zero_of_finite hE (hh.mono hsub)
    (fun t hEt ht=>hbound t ht hEt) hlim⟩

/-- The harmonic discrepancy is the literal corrected proper mean
minus the finite word mean on the outer comparison domain. -/
theorem terminal_corridor_harmonic {C : Corridor} {V : Window}
    {k : ℝ} {w : Word} {m : ℂ→ℝ} (hfit : C.fits V)
    (hm : Harmonic (points V) m) :
    InnerProductSpace.HarmonicOnNhd
      (fun z=>m (C.f z)-chi k*C.a z-w.mean k z) (points C.outer) := by
  obtain ⟨_,hR,hH,_,_,_,_,_,_,_,hd,_,hmap,hLift,_⟩:=hfit
  intro z hz
  exact ((N4_1.harmonicAt_comp (hm _ (hmap hz))
    (hd.analyticAt (hR.1.mem_nhds hz))).sub
      ((N4_1.harmonicOnNhd_lift hR.1 hd hLift z hz).const_smul (c:=chi k))).sub
      ((N2_2Integrand.mean_ext w k).1 _ (hH hz))

end IGBlueprint.Lib.N25_6
