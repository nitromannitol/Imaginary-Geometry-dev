import IGBlueprint.Lib.N69_1FinDns
import IGBlueprint.Lib.N69_3FinRoI
import IGBlueprint.Lib.N47_4FinVEnd
import IGBlueprint.Lib.N69_4FinUseRfn

/-!
# Gap by gap: programs with interior stops

`prog_reached`: in the half-plane with any data, the program of a list of letters which all stop inside reaches all its tests in the image of a map `F`,
and its path contains every stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N47_3Fin (planOf after Prg way emb stg Time planOf_length planOf_complete aimed_of run_pre)
open IGBlueprint.Lib.N47_4Fin (dic nm angs PL prg prg_letters prg_length prg_aim s0 sim_run tips_inside strict_times reached_of_times pl_length)
open IGBlueprint.HitBook (reached)
open IGBlueprint.Lib.N40_1Fin (Al ds)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N69_1Fin (Chart)
open IGBlueprint.Lib.N69_3Fin (rt run_rt after_nil)

variable {K : ℝ} {C : Set Sample} {b c₀ : Steps} {D : HitBook} {F : SphereMap} {G ω : HField} {l : List (angs × ℕ)} {ψ : angs}

theorem translate_zero (q : Sph) : translate ((0 : ℝ) : ℂ) q = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + ((0 : ℝ) : ℂ)) = pt z; rw [Complex.ofReal_zero, add_zero]

theorem emb_rt (q : Sph) : emb 0 (rt (dual K) b G) q = q := by
  show translate ((0 : ℝ) : ℂ) (translate ((0 : ℝ) : ℂ) q) = q
  rw [translate_zero, translate_zero]

theorem map_idd (X : Curve) : X.map (fun x => x) = X := N15_8Fin.map_ident X fun _ => rfl

theorem pl_plan : PL l ψ D F [] = planOf (prg l ψ) D F := after_nil _

/-- **A program with interior stops reaches its tests.** -/
theorem prog_reached (hK : 4 < K) (hb : b.valid) (hF : Chart F) (hP : Path (dual K) b (planOf (prg l ψ) D F) G)
    (h : Prg (dual K) C c₀ 0 (planOf (prg l ψ) D F) (rt (dual K) b G) ω) (ha : Al (dual K) (s0 (dual K) b G) (ds (dic [] F D) l))
    (hoff : ∀ (hl : 0 < l.length), F (pt 0) ∉ pt '' D.tests (nm l[0].2)) :
    ∀ M, (Outward.atStage (dual K) b (planOf (prg l ψ) D F) G M).ended (planOf (prg l ψ) D F) →
      RchF D (F ∘ (Outward.atStage (dual K) b (planOf (prg l ψ) D F) G M).state.past.run) 1 0 (prg l ψ).tests := by
  intro M hM
  rcases l.eq_nil_or_concat with h0 | ⟨l', a, h0⟩
  · subst h0; exact trivial
  have hlpos : 0 < l.length := by rw [h0]; simp
  set V := planOf (prg l ψ) D F with hV
  set c := rt (dual K) b G with hc
  have hrun : ∀ n, runOf (dual K) V c n = Outward.atStage (dual K) b V G n := run_rt hK hb V G
  have hVl : V.length = l.length + 1 := by rw [hV, planOf_length, prg_length]
  have hsim := fun (j : ℕ) (hj : j ≤ l.length) => sim_run (ψ := ψ) ha hj
  have hPL : PL l ψ D F [] = V := pl_plan
  rw [hPL] at hsim
  have hM' : (runOf (dual K) V c M).ended V := by rw [hrun]; exact hM
  have hfin : (runOf (dual K) V c M).state.past.finish = pole :=
    (h.st M).dead (hM'.elim id fun h3 => by
      have h4 := planOf_complete (p := prg l ψ) (D := D) (F := F) rfl []
      rw [after_nil] at h4
      exact complete_done h4 _ h3)
  have h1 : ∀ m ≤ l.length - 1, (runOf (dual K) V c (1 + m)).insideTip := fun m hm => by
    have := tips_inside (L := []) (ψ := ψ) (by rw [hPL]; exact hP) ha (j := m) (by omega)
    rw [hPL] at this
    rw [hrun, add_comm]; exact this
  have h2 : ∀ n < 1, (runOf (dual K) V c n).index = 0 ∧ (runOf (dual K) V c n).state.done = false := fun n hn => by
    obtain rfl : n = 0 := by omega
    exact ⟨rfl, rfl⟩
  have h3 : (runOf (dual K) V c 1).index = 1 := by rw [hrun, (hsim 1 hlpos).1]
  have hnt : (runOf (dual K) V c M).state.past.Nontrivial :=
    ⟨pt 0, (h.st M).tame.start ▸ N7_3Fin.start_mem _, pole, hfin ▸ N7_3Fin.finish_mem _, OnePoint.coe_ne_infty _⟩
  have hA : N47_3Fin.Aimed (dual K) 0 V c fun j => {q | F q ∈ (prg l ψ).aim D j} := by
    have h4 := aimed_of (k := dual K) (C := C) (b := c₀) (r := 0) (p := prg l ψ) (D := D) (F₀ := F) (G := F) (c := c) (ω := ω) hF.cont
      (fun q => by rw [translate_zero]) (fun z => (translate_zero (pt (z : ℂ))).symm) (by show Prg _ _ _ _ (after _ []) _ _; rw [after_nil]; exact h)
    have e : after (planOf (prg l ψ) D F) c.log = V := after_nil _
    rwa [e] at h4
  obtain ⟨T, hL, hT⟩ := h.legs hA hM' hnt
  have hq : ∀ (hl : 0 < l.length), emb 0 c (pt 0) ∉ {q | F q ∈ (prg l ψ).aim D 0} := fun hl h5 => by
    rw [emb_rt, mem_ofPred_eq, prg_aim hl] at h5; exact hoff hl h5
  obtain ⟨t1, t2, -⟩ := strict_times h (N := 1) (J := l.length - 1) (by omega) hM' hfin h2 h3 h1 hL hT (hq hlpos)
  have hw : way (dual K) 0 V c M = (Outward.atStage (dual K) b V G M).state.past := by
    unfold way
    rw [hrun]
    exact (N60_4Fin.map_congr fun x _ => emb_rt x).trans (map_idd _)
  rw [hw] at hL t2
  have hlt : (prg l ψ).tests.length = l.length := by unfold prg; rw [List.length_map]
  have haim : ∀ (j : ℕ) (hj : j < (prg l ψ).tests.length), (prg l ψ).aim D j = pt '' D.tests (prg l ψ).tests[j].2 := fun j hj => by
    unfold HitProgram.aim; rw [List.getElem?_eq_getElem hj]
  have key := rch_of_times (D := D) (G := F ∘ (Outward.atStage (dual K) b V G M).state.past.run) (c := 1) (prg l ψ).tests T (fun j hj => hL.le_one j)
    (fun j hj => (t2 j (by omega)).1) (fun j hj => by
      rw [← haim j hj]
      exact ⟨(t2 j (by omega)).2, fun t ht => hL.miss j (by omega) t ht⟩)
  rwa [hL.zero] at key

end IGBlueprint.Lib.N69_4Use
