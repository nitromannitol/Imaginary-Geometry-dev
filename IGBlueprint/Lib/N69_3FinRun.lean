import IGBlueprint.Lib.N69_3FinDefs
import IGBlueprint.Lib.N69_2FinCht
import IGBlueprint.Lib.N47_4FinTog
import IGBlueprint.Lib.N47_3FinCon
import IGBlueprint.Lib.N47_3FinAsm

/-!
# Node 69.3: the programs of the shared main in the copies

`run_eq`: the program of a copy, as the shared main writes it, is `rn`, the run of a fixed plan which depends on the arrival only. `out_eq`: its path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (gapV cht_out cht_strip Rm_mob gap_ne)
open IGBlueprint.Lib.N47_3Fin (planOf logG mv hitTurn after)

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {l : ℝ} {Ψ : SphereMap} {α : ℕ → ℂ → ℝ} {i : ℕ} {q : HitProgram} {a : Arrival} {S : Curve}

theorem Can.gap (h : Can K w u g l Ψ α) (i : ℕ) : gapV (low K w u g) i ≠ 0 := gap_ne h.stem.slit.mid

/-- The plan depends on the map on the closed half-plane only. -/
theorem planOf_congr {F F' : SphereMap} (h : EqOn F F' (closure half)) : planOf q D F = planOf q D F' := by
  have e : logG F = logG F' := by
    funext l z; exact h (N1_1.pt_mem_cl (le_of_lt (mv l z).2))
  unfold planOf hitTurn
  rw [e]

/-- **The map to the disk.** -/
theorem toD_eq (hu : u ∈ H) (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) : EqOn (coverDisk u ∘ chtV a i Ψ ∘ exchange) (toD u a i) (closure half) := fun z hz => by
  have hm : chtV a i Ψ (exchange z) ∈ closure half := by
    have h1 := (cht_strip hg hU).1.1
    have h2 : chtV a i Ψ (exchange z) ∈ closure (coverShift (N69_2Fin.shfV a i) '' (Ψ '' half)) := by
      rw [← h1.1.2.2.1.image_eq]
      exact h1.2.image_closure ⟨_, N17_2Raw.mapsTo_exchange hz, rfl⟩
    exact closure_mono (N69_2Fin.region_sub hU) h2
  have h3 : coverDisk u (chtV a i Ψ (exchange z)) ∈ closure disc := by
    by_cases h0 : chtV a i Ψ (exchange z) = pt 0
    · rw [h0, N57_2Fin.cov_zero]; exact subset_closure (show pt 0 ∈ disc from ⟨0, by simp [IGBlueprint.D], rfl⟩)
    · have h4 : MapsTo (coverDisk u) half disc := fun x hx => N57_2Fin.cov_disc u hx
      exact (N57_2Fin.cov_cont u h0).continuousWithinAt.mem_closure hm h4
  show coverDisk u _ = roundOut u (a.stem.hydroChart (Rm a i z))
  rw [← cht_out hg hU hz]
  exact (N47_4Fin.out_back hu h3).symm

/-- The map of a copy in the disk is continuous on the closed half-plane. -/
theorem toO_cont (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) : ContinuousOn (toO a i) (closure half) :=
  hz.contF.comp (Rm_mob hg).cont.continuousOn (Rm_mob hg).closed

theorem toO_maps (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) : MapsTo (toO a i) (closure half) (closure half) := fun z hx => by
  have h1 := (Rm_mob hg).closed hx
  have h2 : MapsTo a.stem.hydroChart half half := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := hy
    have h3 := (hz.ext_sub_H (hz.bij.mapsTo hv)).1
    rw [N59_2Fin.hydroChart_pt hz.hy (le_of_lt hv)]
    exact ⟨_, h3, rfl⟩
  exact h2.closure_of_continuousOn hz.contF h1

theorem toD_cont (hu : u ∈ H) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) : ContinuousOn (toD u a i) (closure half) :=
  (N47_3Fin.roundOut_cont hu).comp (toO_cont hz hg) (toO_maps hz hg)

/-- A program is the run of its plan. -/
theorem result_plan {k : ℝ} {b : Steps} {h : HField} {F : SphereMap} (hF : ContinuousOn F (closure half))
    (hP : N42_1Fin.Path k ((Outward.initial k b h).stepMean k) (planOf q D F) h) :
    q.result D F k (Outward.initial k b h) = Outward.result k ((Outward.initial k b h).stepMean k) (planOf q D F) h := by
  have e0 : (Outward.initial k b h).state.h = h := N42_1Fin.pullAdd_zero h
  have ea : after (planOf q D F) [] = planOf q D F := by
    unfold after; exact List.map_id' _
  have key : ∀ n, q.atStep D F k (Outward.initial k b h) n = Outward.atStage k ((Outward.initial k b h).stepMean k) (planOf q D F) h n := fun n => by
    show (q.step D F k)^[n] (Outward.initial k ((Outward.initial k b h).stepMean k) (Outward.initial k b h).state.h) = _
    rw [e0]
    have := N47_3Fin.atStep_eq (p := q) (D := D) (F := F) (F₀ := F) (f₀ := id) (l := []) (k := k) (b := (Outward.initial k b h).stepMean k) (h := h)
      (N47_3Fin.isClosed_aim q D) hF continuousOn_id (mapsTo_id _) (fun z => rfl) (fun _ => rfl) (by rw [ea]; exact hP) n
    rwa [ea] at this
  have key' : q.atStep D F k (Outward.initial k b h) = Outward.atStage k ((Outward.initial k b h).stepMean k) (planOf q D F) h := funext key
  show (q.atStep D F k (Outward.initial k b h)) (sInf {n | q.ended (q.atStep D F k (Outward.initial k b h) n)}) = _
  rw [key']
  show _ = Outward.atStage _ _ _ _ (sInf {n | (Outward.atStage k ((Outward.initial k b h).stepMean k) (planOf q D F) h n).ended (planOf q D F)})
  unfold HitProgram.ended Outward.ended
  rw [N47_3Fin.planOf_length]

variable (hu : u ∈ H) (h : Can K w u g l Ψ α) (hi : i ≤ (low K w u g).index.natAbs)
include hu h hi

/-- **The program of a copy.** -/
theorem run_eq (hP : N42_1Fin.Path (dual K) (dat K (low K w u g) i) (pln D u (low K w u g) i q) (fldO K (low K w u g) i)) :
    N69_4Fin.run (cpy K (low K w u g) l Ψ (α i) i) D K u q g = rn D K u (low K w u g) i q := by
  have hE := toD_eq (i := i) hu (h.gap i) h.unf
  have hc : ContinuousOn (coverDisk u ∘ chtV (low K w u g) i Ψ ∘ exchange) (closure half) := (toD_cont hu h.stem.slit (h.gap i)).congr hE
  have e : pln D u (low K w u g) i q = planOf q D (coverDisk u ∘ chtV (low K w u g) i Ψ ∘ exchange) := (planOf_congr hE).symm
  unfold rn
  rw [e] at hP ⊢
  show q.result D (coverDisk u ∘ chtV (low K w u g) i Ψ ∘ exchange) (dual K) (Outward.initial (dual K) ((wrdV (low K w u g) i K).outerSteps K)
    (centeredOut (dual K) ((cpy K (low K w u g) l Ψ (α i) i).field K u g))) = _
  rw [(h.sheet i hi).2]
  exact result_plan hc hP

/-- **Its path in the cover.** -/
theorem out_eq (hP : N42_1Fin.Path (dual K) (dat K (low K w u g) i) (pln D u (low K w u g) i q) (fldO K (low K w u g) i)) :
    N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g = (way D K u (low K w u g) i q).map (chtV (low K w u g) i Ψ ∘ exchange) := by
  unfold N69_4Fin.out way
  rw [run_eq hu h hi hP]; rfl

end IGBlueprint.Lib.N69_3Fin
