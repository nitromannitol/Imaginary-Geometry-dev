import IGBlueprint.Lib.N78_MyvJnd
import IGBlueprint.Lib.N78_MsmFolTop

/-!
# Node 78.1, `WorldStepJ`: a common outgoing arc at the first contact gives `Joined`

`Go.joined`: the ray stays on the boundary line (`N78_Msm.Go.stays`) and runs along it with an increasing clock (`N78_Mld.run_time`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc)
open IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N78_Mld (ry lv run_time)

variable {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField}

/-- **From its first contact on the seed line runs along the boundary line.** -/
theorem Go.joined (G : Go q w z d h) {L : Curve} {κ : ℝ → ℝ} {T : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (kc : ContinuousOn κ (Ioo 0 1)) (km : StrictMonoOn κ (Ioo 0 1))
    (kr : ∀ r ∈ Ioo (0:ℝ) 1, κ r ∈ lv q w z h ∧ L.run r = pt (ry q w z h (κ r))) (hoff : ∀ r ∈ Ico (0:ℝ) T, L.run r ∉ (graphPath q w h).trace)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hco : Co (ry q w z h) (fun r => value ((graphPath q w h).run r)) (κ T) t) : N78_Myu.Joined (graphPath q w h) L := by
  set X := graphPath q w h
  have hP := path_of_fine G.fine
  have hs := (kr T hT).1
  have hhalf : ∀ r ∈ lv q w z h, pt (ry q w z h r) ∈ half := fun r hr => ⟨_, hP.maps hr, rfl⟩
  obtain ⟨ψ, p1, p2, p3, -⟩ := run_time (X := X) (p := ry q w z h) G.simple (A := lv q w z h ∩ Ici (κ T)) (hP.oc.inter ordConnected_Ici)
    (fun r hr => locArc_of_fine G.fine r hr.1) (fun r hr => G.stays hs ht hco hr.1 hr.2)
    (fun r hr h1 => by
      obtain ⟨y, hy⟩ := G.start
      obtain ⟨v, hv, h2⟩ := hhalf r hr.1
      rw [h1, hy] at h2
      have h3 : 0 < v.im := hv
      rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3)
    (fun r hr h1 => OnePoint.coe_ne_infty _ (h1.trans G.last))
    (fun r hr τ hτ h1 => by
      obtain ⟨j, τ', h2⟩ := G.ride τ hτ (h1 ▸ hhalf r hr.1)
      exact ⟨_, τ', h2.germ, G.norev j r hr.1 τ' h2.mem⟩)
  have hI : ∀ r ∈ Ico T 1, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨hT.1.trans_le hr.1, hr.2⟩
  have hA : MapsTo κ (Ico T 1) (lv q w z h ∩ Ici (κ T)) := fun r hr => ⟨(kr r (hI r hr)).1, km.monotoneOn hT (hI r hr) hr.1⟩
  exact N78_Myv.joined_of_clock ⟨hT.1.le, hT.2⟩ hoff (ψ := ψ ∘ κ) (p1.comp (kc.mono hI) hA) (p2.comp (km.mono hI) hA)
    fun r hr => ⟨(p3 _ (hA hr)).1, (kr r (hI r hr)).2.trans (p3 _ (hA hr)).2.symm⟩

end IGBlueprint.Lib.N78_Msm
