import IGBlueprint.Lib.N72_7FinKlpFn
import IGBlueprint.Lib.N72_7FinKlpRun
import IGBlueprint.Lib.N72_7FinKsiDefs
import IGBlueprint.Lib.N72_7FinKsiWrd

/-!
# Node 72.7: `LineP`

`run_end`: after the end of the plan, a program with the last angle `θ` runs to infinity along the left line from its first visit there, if the readings are `-2`. **`lineP : LineP`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Klp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (realPt_inj realPt_zero)
open IGBlueprint.Lib.N47_2Fin (dual_flowing)
open IGBlueprint.Lib.N72_5Fin (bs bs_valid lp_valid lp_permits lc)
open IGBlueprint.Lib.N72_2Fin.Ch (slit_ae)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc)
open IGBlueprint.Lib.N72_7Fin.Ksi

variable {k m θ c₀ κ : ℝ} {b : Steps} {v : BoundaryPlan} {h : HField}

theorem run_end (hk : flowing k) (hb : b.valid) (hu : (v ++ [foreverTurn θ .left]).valid) (hP : Path k b (v ++ [foreverTurn θ .left]) h)
    (hF : ∀ n, (Outward.atStage k b (v ++ [foreverTurn θ .left]) h n).state.runs k θ →
      Fpl.Fn ((Outward.atStage k b (v ++ [foreverTurn θ .left]) h n).state.turn k θ) ((Outward.atStage k b (v ++ [foreverTurn θ .left]) h n).state.strand k θ))
    (hc₀ : 0 ≤ c₀) (hκ : κ ∈ Ioo c₀ 1) (hpre : (Outward.result k b (v ++ [foreverTurn θ .left]) h).state.past.part 0 c₀ = (Outward.result k b v h).state.past)
    (hm : m < 0) (hc : ∀ m' ≤ m, m' ∉ b.changes) (hR : b.reading k θ .left m = -2) (he : (Outward.result k b (v ++ [foreverTurn θ .left]) h).state.past.run κ = realPt m) :
    ∀ t ∈ Icc κ 1, (Outward.result k b (v ++ [foreverTurn θ .left]) h).state.past.run t = pole ∨
      ∃ y ≤ m, (Outward.result k b (v ++ [foreverTurn θ .left]) h).state.past.run t = realPt y := by
  have hU := hu.2.2
  set U := v ++ [foreverTurn θ .left] with hUd
  have hlen : U.length = v.length + 1 := by rw [hUd]; simp
  have hB := ended_bound hk hU hP
  obtain ⟨N, -, hN2, hN3⟩ := Fot.Tu.Fde.first_end (k := k) (b := b) (u := v) (v := [foreverTurn θ .left]) (h := h)
    ⟨_, hB.imp id fun h1 => by rw [hlen] at h1; exact (Nat.le_succ _).trans h1⟩
  rw [← hUd] at hN2 hN3
  rw [hN3] at hpre
  set S := fun n => Outward.atStage k b U h n with hS
  have hLn : ∀ n, bound b U ≤ n → S n = Outward.result k b U h := fun n hn => by
    rw [result_eq hk hU hP]; exact atStage_ended hn hB
  have hPL : ∀ n, (S n).state.past.Prefix (Outward.result k b U h).state.past := fun n => by
    rw [← hLn _ (le_max_right n _)]; exact N47_3Fin.run_pre hk hP (le_max_left _ _)
  have hT : Tame (Outward.result k b U h).state.past := by rw [← hLn _ le_rfl]; exact (hP.st _).tame
  set L := (Outward.result k b U h).state.past with hLd
  have hκI : κ ∈ Icc (0 : ℝ) 1 := ⟨hc₀.trans hκ.1.le, hκ.2.le⟩
  have hL : L.Simple := hT.simple ⟨L.start, ⟨0, N60_4Fin.i0, rfl⟩, L.run κ, ⟨κ, hκI, rfl⟩, by
    rw [hT.start, he]; exact fun h => hm.ne (realPt_inj (realPt_zero.trans h)).symm⟩
  have hmL : realPt m ∈ L.trace := ⟨κ, hκI, he⟩
  -- the stage which reaches the point
  have hSN : realPt m ∉ (S N).state.past.trace := by
    rw [show (S N).state.past = L.part 0 c₀ from hpre.symm, N60_4Fin.part_tr L le_rfl hc₀ (hκ.1.trans hκ.2).le]
    rintro ⟨t, ht, h1⟩
    have h2 : t = κ := hL ⟨ht.1, ht.2.trans (hκ.1.trans hκ.2).le⟩ hκI (h1.trans he.symm)
    exact absurd ht.2 (not_le.2 (h2 ▸ hκ.1))
  have hex : ∃ n, realPt m ∈ (S n).state.past.trace := ⟨_, by rw [hLn _ le_rfl]; exact hmL⟩
  obtain ⟨M, hNM, hM, hM'⟩ : ∃ M, N ≤ M ∧ realPt m ∉ (S M).state.past.trace ∧ realPt m ∈ (S (M + 1)).state.past.trace := by
    have h1 := Nat.find_spec hex
    have h2 : N < Nat.find hex := by
      by_contra h3
      refine hSN ?_
      obtain ⟨τ, hτ, h4⟩ : (S (Nat.find hex)).state.past.Prefix (S N).state.past := N47_3Fin.run_pre hk hP (not_lt.1 h3)
      rw [← h4, N60_4Fin.part_tr _ le_rfl hτ.1 hτ.2] at h1
      obtain ⟨t, ht, h5⟩ := h1
      exact ⟨t, ⟨ht.1, ht.2.trans hτ.2⟩, h5⟩
    obtain ⟨M, h3⟩ : ∃ M, Nat.find hex = M + 1 := ⟨Nat.find hex - 1, by omega⟩
    exact ⟨M, by omega, Nat.find_min hex (by omega), h3 ▸ h1⟩
  have hstep : S (M + 1) = (S M).step k U := atStage_succ M
  have hne : ¬ (S M).ended U := fun h1 => hM (by rw [hstep, step_ended h1] at hM'; exact hM')
  have hd : (S M).state.done = false := (exists_turn hne).1
  have hidx : (S M).index = v.length := by
    have h1 : (S M).index < U.length := not_le.1 fun h => hne (Or.inr h)
    have h2 : v.length ≤ (S N).index := by
      refine hN2.resolve_left fun h3 => hne ?_
      have h4 : (S N).ended U := Or.inl h3
      rw [show S M = S N from atStage_ended hNM h4]; exact h4
    have h3 : (S N).index ≤ (S M).index := Fot.Tu.Fde.index_mono hNM
    rw [hlen] at h1; omega
  have hi : U[(S M).index]? = some (foreverTurn θ .left) := by rw [hidx, hUd]; simp
  have hnj : ∀ j < M + 1, ¬ (S j).ended U := fun j hj h1 => hne (by rw [show S M = S j from atStage_ended (Nat.lt_succ_iff.1 hj) h1]; exact h1)
  rw [hstep] at hM'
  by_cases hr : (S M).state.runs k θ
  · obtain ⟨a1, a2, a3, a4⟩ := strand_end hk hb (hP.st M) (hstep ▸ hP.st (M + 1)) hd hi hne hr (hP.launch M) (hF M hr) hm hc hR hM hM'
    have hstep2 : S (M + 1 + 1) = (S (M + 1)).step k U := atStage_succ (M + 1)
    rw [← hstep] at a1 a2 a3 a4
    rw [← hstep2] at a3 a4
    have hres : Outward.result k b U h = S (M + 1 + 1) := N42_4Fin.result_at (Or.inl a3) fun j hj h1 => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
      · exact hnj j h2 h1
      · exact a1 h1
    have hgeo : Geo (S (M + 1)).state.chart (S (M + 1)).state.past := ((hP.st (M + 1)).live (exists_turn a1).1).1.geo
    refine curve_end hL hT.inc (hPL (M + 1)) hm hκI he (fun _ => a2) fun z hz => past_walk hgeo z ?_
    rwa [hLd, hres, a4] at hz
  · obtain ⟨a3, a4⟩ := walk_end (hP.st M) hd hi hne hr hm hc hM hM'
    rw [← hstep] at a3 a4
    have hres : Outward.result k b U h = S (M + 1) := N42_4Fin.result_at (Or.inl a3) hnj
    have hgeo : Geo (S M).state.chart (S M).state.past := ((hP.st M).live hd).1.geo
    refine curve_end hL hT.inc (hPL M) hm hκI he (fun h1 => absurd h1 hM) fun z hz => past_walk hgeo z ?_
    rwa [hLd, hres, a4] at hz

/-- **After its first visit of the outward left line the left program runs along the line to infinity.** -/
theorem lineP : LineP := by
  intro _ K hK d he hd
  have hk := dual_flowing hK
  have hleg : N72_2Fin.Ch.Leg d (Wc K) := ⟨wc_legal hK, he⟩
  have hb := bs_valid d K (Wc K)
  have hu := lp_valid hd .left
  have hp := lp_permits hK hleg hd .left
  filter_upwards [slit_ae hK hleg hd (ae_path hk hb hu hp), slit_ae hK hleg hd (ae_fn_all hk hb hu hp)] with g hP hF _ c₀ hc₀ hpre κ hκ m hm hmx hrun
  exact run_end (θ := Side.left.θ) hk hb hu hP (fun n hr => hF n (foreverTurn Side.left.θ .left) (List.mem_append_right _ (List.mem_singleton_self _)) hr) hc₀.1 hκ hpre hm
    (fun m' hm' h => by have := (bs_changes he).1 h; linarith) (wc_two hK he hmx) hrun

end IGBlueprint.Lib.N72_7Fin.Klp
