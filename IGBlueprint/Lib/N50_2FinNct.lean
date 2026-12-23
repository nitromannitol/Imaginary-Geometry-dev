import IGBlueprint.Lib.N50_2FinNlf
import IGBlueprint.Lib.N50_2FinGbl

/-!
# Node 50.2, `InnerStep` and `LaterStep`: the common disk seen from both walks

`ctr_of`: up to the point where the common disk ends, the two sides of the band do not meet the common disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H Rel Cod path01_of)

variable {d : Host} {F : SphereMap} {C T : Chamber} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ}

theorem leave_eq (hF : Fra d F C) : C.leave = pt (Rch F 0) := by
  rw [hF.val zero_cl]; exact hF.strip'.1.2.1.symm

/-- **The common disk seen from both walks.** -/
theorem ctr_of (hc : d.clean) (S : Site d) (hT : Tame d) (hF : Fra d F C) (hZ : BandEq d F C Z)
    (hf : Fct d.K (depth d) (field d)) (hL : Lat d F C Z Φ ζ j) :
    ∃ t : Side → ℝ, Ctr (fun s => wk Z s) t (Rch F) ∧ ∀ s, (Z s).run (t s) = C.leave := by
  have hlc : ∀ s, C.leave ∈ (Z s).trace := fun s => by
    have h1 : C.leave ∈ Z.contacts := hZ.bnd.leave
    cases s
    · exact h1.1
    · exact h1.2
  set t : Side → ℝ := fun s => (Z s).firstTime {C.leave} with ht
  have hr : ∀ s, (Z s).run (t s) = C.leave := fun s => first_run (hlc s)
  have hI : ∀ s, t s ∈ Icc (0:ℝ) 1 := fun s => N4_1.firstTime_mem (Z s) _
  have hP : ∀ s, Path01 (wk Z s) ∧ wk Z s 0 = 0 := fun s => by
    obtain ⟨a1, a2⟩ := band_arc hZ s
    obtain ⟨p1, p2, -, -⟩ := path01_of a1.simple ⟨a1.zero, a2, a1.half⟩
    exact ⟨p1, p2⟩
  have hI' : ∀ s, t s ∈ Ico (0:ℝ) 1 := fun s => ⟨(hI s).1, (hI s).2.lt_of_ne fun e => by
    have h1 : (Z s).run 1 = pole := (band_arc hZ s).2
    have h2 := hr s
    rw [e, h1, leave_eq hF] at h2
    exact OnePoint.coe_ne_infty _ h2.symm⟩
  have hb : ∀ s, wk Z s (t s) = Rch F 0 := fun s => by
    show value ((Z s).run (t s)) = _
    rw [hr s, leave_eq hF]; rfl
  refine ⟨t, ⟨fun s => (hP s).1, fun s => (hP s).2, hI', hF.rcont, hF.rdiff, hF.rinj, hF.rmaps, hb, fun s z hz r hr' e => ?_, hF.rinf⟩, hr⟩
  have hrI : r ∈ Ico (0:ℝ) 1 := ⟨hr'.1, hr'.2.trans_lt (hI' s).2⟩
  have h1 : (Z s).run r = (F ∘ exchange) (pt z) := by
    rw [← hF.val (subset_closure hz), ← e]; exact ((band_arc hZ s).1.val hrI).1.symm
  have hU : (F ∘ exchange) (pt z) ∈ C.U := by rw [← hF.val (subset_closure hz)]; exact hF.rU hz
  have hz0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0:ℝ) hz
  have hnl : (F ∘ exchange) (pt z) ≠ C.leave := fun e => by
    rw [← hF.strip'.1.2.1] at e
    exact hz0 (OnePoint.coe_injective (hF.strip'.2 (clH_half (subset_closure hz)) (clH_half zero_cl) e))
  obtain ⟨Φ', k1, k2⟩ := hZ.tr
  have h2 : (Z s).run r ∈ (Z s).trace := ⟨r, Ico_subset_Icc_self hrI, rfl⟩
  rw [k2 s] at h2
  rcases h2 with h2 | ⟨p, hp, h2⟩
  · obtain ⟨σ, hσ, hσ0⟩ := bnk_sh hF hZ hf s (hI' s) (hb s)
    have hsub : (bnk d s).trace ⊆ closure half := (bnk_chord hf s).2.2.2
    rw [N19_2.trace_map_eq hsub hF.strip'.1.1.2] at h2
    obtain ⟨_, ⟨q, hq, rfl⟩, e2⟩ := h2
    have h3 : r = σ q := (band_arc hZ s).1.simple (Ico_subset_Icc_self hrI) (hσ.mem q hq) (e2.symm.trans (hσ.run q hq).symm)
    have h4 : t s ≤ σ q := by rw [← hσ0]; exact hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hq hq.1
    have h5 : r = t s := le_antisymm hr'.2 (h3 ▸ h4)
    exact hnl (by rw [← h1, h5, hr s])
  · rw [lft_uniq hc S hT.lin hL.lft k1 s hp] at h2
    have h3 : Φ p ∈ closure C.U := by rw [h2, h1]; exact subset_closure hU
    have h4 := hL.off s p hp h3
    exact hnl (by rw [← h1, ← h2, h4, hL.lft.entry])

end IGBlueprint.Lib.N50_2Fin
