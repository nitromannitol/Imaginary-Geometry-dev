import IGBlueprint.Lib.N72_7FinFdeFnd

/-!
# Node 72.7: `FindStep`

**`findStep : FindStep`**: the first stage after which the path is not safe is a stage of the last angle, it is active, and its strand reaches the line beyond `m` at `q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (realPt_inj realPt_zero)

variable {k θ m : ℝ}

theorem index_mono {b : Steps} {U : BoundaryPlan} {h : HField} {n n' : ℕ} (hn : n ≤ n') :
    (Outward.atStage k b U h n).index ≤ (Outward.atStage k b U h n').index := by
  induction n', hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih => rw [atStage_succ]; exact ih.trans N47_3Fin.index_step.1

/-- The end of the program `u` is a stage of the longer program. -/
theorem first_end {b : Steps} {u v : BoundaryPlan} {h : HField} (he : ∃ n, (Outward.atStage k b (u ++ v) h n).ended u) :
    ∃ N, (∀ n < N, ¬ (Outward.atStage k b (u ++ v) h n).ended u) ∧ (Outward.atStage k b (u ++ v) h N).ended u ∧
      Outward.result k b u h = Outward.atStage k b (u ++ v) h N := by
  have h1 : ∀ n ≤ Nat.find he, Outward.atStage k b (u ++ v) h n = Outward.atStage k b u h n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      refine N47_2Fin.atStage_append h n fun j hj => ?_
      rw [← ih j hj (hj.le.trans hn)]
      exact Nat.find_min he (hj.trans_le hn)
  refine ⟨Nat.find he, fun n hn => Nat.find_min he hn, Nat.find_spec he, ?_⟩
  rw [h1 _ le_rfl]
  refine N42_4Fin.result_at (by rw [← h1 _ le_rfl]; exact Nat.find_spec he) fun j hj => ?_
  rw [← h1 j hj.le]; exact Nat.find_min he hj

theorem findStep : FindStep := by
  intro k θ m c q s b u h hk hb hv hm _ hP hA
  obtain ⟨hdone, hmq, hq, ⟨c₀, hc₀, hpre⟩, hc1, hfirst⟩ := hA
  have hU := hv.2.2
  have hq0 : 0 < q := hm.trans hmq
  have hlen : (up u θ s).length = u.length + 1 := by unfold up; simp
  have hB := ended_bound hk hU hP
  have hEE : ∀ {x : Outward}, x.ended (up u θ s) → x.ended u := fun {x} hx => hx.imp id fun h => by rw [hlen] at h; omega
  obtain ⟨N, hN1, hN2, hN3⟩ := first_end (k := k) (b := b) (u := u) (v := [foreverTurn θ s]) (h := h) ⟨_, hEE hB⟩
  rw [show u ++ [foreverTurn θ s] = up u θ s from rfl] at hN1 hN2 hN3
  rw [hN3] at hdone
  have hNp : (cu k b (up u θ s) h).part 0 c₀ = (Outward.atStage k b (up u θ s) h N).state.past := by rw [hpre]; unfold cu; rw [hN3]
  -- the full curve
  have hLn : ∀ n, bound b (up u θ s) ≤ n → (Outward.atStage k b (up u θ s) h n).state.past = cu k b (up u θ s) h := fun n hn => by
    unfold cu; rw [result_eq hk hU hP, atStage_ended hn hB]
  have hPL : ∀ n, (Outward.atStage k b (up u θ s) h n).state.past.Prefix (cu k b (up u θ s) h) := fun n => by
    rw [← hLn _ (le_max_right n _)]; exact N47_3Fin.run_pre hk hP (le_max_left _ _)
  have hT : Tame (cu k b (up u θ s) h) := by rw [← hLn _ le_rfl]; exact (hP.st _).tame
  set L := cu k b (up u θ s) h with hLdef
  have hc : c ∈ unitInterval := ⟨hc₀.1.trans hc₀.2.le, hc1.le⟩
  have hL : L.Simple := hT.simple ⟨L.start, ⟨0, N60_4Fin.i0, rfl⟩, L.run c, ⟨c, hc, rfl⟩, by
    rw [hT.start, hq]; exact fun h => hq0.ne (realPt_inj (realPt_zero.trans h))⟩
  have hf : ∀ t ∈ Ico (0 : ℝ) c, ∀ y : ℝ, L.run t = realPt y → y < m := fun t ht => (hfirst t ht).2
  -- the stage
  have hSN : Safe m (Outward.atStage k b (up u θ s) h N) := by
    refine ⟨hdone, fun y hy hy' => ?_⟩
    rw [← hNp, N60_4Fin.part_tr L le_rfl hc₀.1 (hc₀.2.le.trans hc.2)] at hy'
    obtain ⟨t, ht, h1⟩ := hy'
    exact absurd (hf t ⟨ht.1, ht.2.trans_lt hc₀.2⟩ y h1) (not_lt.2 hy)
  have hex : ∃ n, N ≤ n ∧ ¬ Safe m (Outward.atStage k b (up u θ s) h n) :=
    ⟨max N (bound b (up u θ s)), le_max_left _ _, fun hs => not_ended hs (by rw [atStage_ended (le_max_right _ _) hB]; exact hB)⟩
  obtain ⟨M, hNM, hSM, hSM'⟩ : ∃ M, N ≤ M ∧ Safe m (Outward.atStage k b (up u θ s) h M) ∧ ¬ Safe m (Outward.atStage k b (up u θ s) h (M + 1)) := by
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have h3 : Nat.find hex ≠ N := fun h => h2 (by rw [h]; exact hSN)
    obtain ⟨M, hM⟩ : ∃ M, Nat.find hex = M + 1 := ⟨Nat.find hex - 1, by omega⟩
    refine ⟨M, by omega, ?_, hM ▸ h2⟩
    by_contra h4
    exact Nat.find_min hex (by omega) ⟨by omega, h4⟩
  refine ⟨N, M, hNM, hN1, hN2, ?_⟩
  set C := Outward.atStage k b (up u θ s) h M with hC
  have hne : ¬ C.ended (up u θ s) := not_ended hSM
  have hidx : C.index = u.length := by
    have h1 : C.index < (up u θ s).length := not_le.1 fun h => hne (Or.inr h)
    have h2 : u.length ≤ (Outward.atStage k b (up u θ s) h N).index := hN2.resolve_left (by rw [hdone]; exact Bool.false_ne_true)
    have h3 : _ ≤ C.index := index_mono (k := k) (b := b) (U := up u θ s) (h := h) hNM
    rw [hlen] at h1; omega
  have hi : (up u θ s)[C.index]? = some (foreverTurn θ s) := by rw [hidx]; exact up_last
  have hstep : Outward.atStage k b (up u θ s) h (M + 1) = C.step k (up u θ s) := atStage_succ M
  have hqP : realPt q ∈ (Outward.atStage k b (up u θ s) h (M + 1)).state.past.trace := by
    by_cases hd : (Outward.atStage k b (up u θ s) h (M + 1)).state.done = true
    · have h1 := hLn _ (le_max_right (M + 1) _)
      rw [atStage_ended (le_max_left _ _) (Or.inl hd)] at h1
      rw [h1, ← hq]; exact ⟨c, hc, rfl⟩
    · have h1 : ∃ y : ℝ, m ≤ y ∧ realPt y ∈ (Outward.atStage k b (up u θ s) h (M + 1)).state.past.trace := by
        by_contra h2; push Not at h2
        exact hSM' ⟨by simpa using hd, h2⟩
      obtain ⟨y, hy, h2⟩ := h1
      obtain ⟨τ, hτ, h3⟩ := hPL (M + 1)
      rw [← h3, N60_4Fin.part_tr L le_rfl hτ.1 hτ.2] at h2 ⊢
      obtain ⟨t, ht, h4⟩ := h2
      have h5 : c ≤ t := not_lt.1 fun h => absurd (hf t ⟨ht.1, h⟩ y h4) (not_lt.2 hy)
      exact ⟨c, ⟨hc.1, h5.trans ht.2⟩, hq⟩
  obtain ⟨hr, T, y, hTl, hTy, hy, hyq, hTL⟩ := cross (hP.st M) (hP.launch M) hne hi hm hmq hL hc hq hf (hstep ▸ hPL (M + 1)) (hstep ▸ hqP) (hSM.2 q hmq.le)
  have hSt : St k b (up u θ s) C := hP.st M
  obtain ⟨hfit, -⟩ := hSt.live hSM.1
  have hs : StrandOK k (C.state.turn k θ) (C.state.strand k θ) := (hP.launch M _ hi hr).ok
  have hsub := fun {t : ℝ≥0} (ht : t ≤ T) => N47_3Fin.seg_sub (T := t) hs.reg ((ENNReal.coe_le_coe.2 ht).trans hTl)
  have hj : ∀ {t : ℝ≥0}, t ≤ T → C.state.past.finish = (((C.state.strand k θ).segment t).map C.state.chart).start := fun ht => by
    rw [(N7_3Fin.map_facts (hsub ht) hfit.geo.cont).1, N47_3Fin.seg_start hs.reg, hfit.geo.tip]
  have hfn : ∀ {t : ℝ≥0}, t ≤ T → (C.state.past.join (((C.state.strand k θ).segment t).map C.state.chart)).finish = C.state.chart (pt ((C.state.strand k θ).η t)) := fun ht => by
    rw [N42_1Fin.finish_join (hj ht), (N7_3Fin.map_facts (hsub ht) hfit.geo.cont).2.1, seg_fin hs.reg]
  have hY : (C.state.past.join (((C.state.strand k θ).segment T).map C.state.chart)).finish = realPt q := by
    rw [hfn le_rfl, show (C.state.strand k θ).η T = (y : ℂ) from hTy]; exact hyq
  have hqn := hSM.2 q hmq.le
  have hyr : y ∈ Side.right.ray := show 0 < (1 : ℝ) * y by linarith
  refine ⟨hSM, hidx, hr, T, y, hTl, hTy, hyq, fun e he hem => ⟨?_, fun t ht x hx hxt => ?_⟩, (ord_of hL hc hq hf (N43_1Fin.prefix_refl _) hTL hY).1⟩
  · by_contra h1
    rcases (not_lt.1 h1).eq_or_lt with h2 | h2
    · rw [h2, hem] at hyq; exact hmq.ne (realPt_inj hyq)
    · obtain ⟨y', a1, -, a2⟩ := hfit.geo.mono .right y hyr e (by simp only [Side.sign]; linarith) q hyq hqn
      have a3 : y' = m := realPt_inj (a1.symm.trans hem)
      simp only [Side.sign] at a2; linarith
  · obtain ⟨y', hy', h1⟩ := beyond hfit.geo he hem (hSM.2 m le_rfl) hx
    have h2 := N37_4Fin.join_prefix (hj le_rfl) (N11_1Rep.prefix_map (seg_mono hs.reg.cont ht.le) (hfit.geo.cont.mono (hsub le_rfl)))
    have h3 := (ord_of hL hc hq hf h2 hTL hY).2 y' hy' (by rw [hfn ht.le, show (C.state.strand k θ).η t = (x : ℂ) from hxt]; exact h1)
    rw [h3] at h1
    have h4 : x = y := by
      rcases lt_trichotomy x y with h | h | h
      · obtain ⟨z, a1, -, a2⟩ := hfit.geo.mono .right x (show 0 < (1 : ℝ) * x by linarith) y (by simp only [Side.sign]; linarith) q h1 hqn
        have a3 : z = q := realPt_inj (a1.symm.trans hyq)
        rw [a3] at a2; exact absurd a2 (lt_irrefl _)
      · exact h
      · obtain ⟨z, a1, -, a2⟩ := hfit.geo.mono .right y hyr x (by simp only [Side.sign]; linarith) q hyq hqn
        have a3 : z = q := realPt_inj (a1.symm.trans h1)
        rw [a3] at a2; exact absurd a2 (lt_irrefl _)
    exact ht.ne (hs.reg.inj ((ENNReal.coe_le_coe.2 ht.le).trans hTl) hTl (by rw [hxt, h4]; exact hTy.symm))

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
