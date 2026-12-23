import IGBlueprint.Lib.N65_3FinJoi
import IGBlueprint.Lib.N47_2FinPieStp
import IGBlueprint.Lib.N47_2FinPieRun
import IGBlueprint.Lib.N61_4FinGrm
import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N47_2FinPie

/-!
# Node 65.3: a piece of a walk in the open half-plane meets one flow stage

`stage_piece`: the walk `P` of one turn which runs forever is cut by the ends of its stages. A stage along the line does not enter the open
half-plane (`Pie.walk_off`). So a piece of `P` in the open half-plane contains a piece of one flow stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N60_4Fin (join_split run_cont part_start part_finish part_tr part_all part_map)
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clocked)
open IGBlueprint.Lib.N47_2Fin (part_of mem0 mem1)
open IGBlueprint.Lib.N7_3Fin (map_facts)

local notation "I" => unitInterval

/-- The clock of a part, with its order. -/
theorem sub_clock (c : Curve) (u w : ℝ) : ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ κ 1 = 1 ∧ SurjOn κ I I ∧ MapsTo κ I I ∧ MonotoneOn κ I ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (c.part u w).part (κ a) (κ b) = c.part (u + (w - u) * a) (u + (w - u) * b) := by
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => c.run (u + (w - u) * s)) ((run_cont c).comp (by fun_prop)).continuousOn
  refine ⟨κ, hκ.zero, hκ.one, hκ.surj, hκ.maps, hκ.mono, fun a b ha hab hb => ?_⟩
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine (part_of (d := c.part u w) (G := fun s => c.run (u + (w - u) * s)) hab (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)).trans ?_
  refine N1_2.ofFun_congr fun s _ => ?_
  show c.run _ = c.run _
  congr 1; ring

/-- A smaller part is a subarc of a larger part. -/
theorem part_sub (c : Curve) {u w x y : ℝ} (hu : u ≤ x) (hxy : x < y) (hy : y ≤ w) : (c.part x y).subarc (c.part u w) := by
  obtain ⟨κ, -, -, -, km, kmo, hk⟩ := sub_clock c u w
  have hd : 0 < w - u := by linarith
  have hx1 : (x - u) / (w - u) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hy1 : (y - u) / (w - u) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hle : (x - u) / (w - u) ≤ (y - u) / (w - u) := div_le_div_of_nonneg_right (by linarith) hd.le
  refine ⟨_, km hx1, _, ⟨kmo hx1 hy1 hle, (km hy1).2⟩, ?_⟩
  rw [hk _ _ hx1.1 hle hy1.2, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', add_sub_cancel, add_sub_cancel]

/-- **The rest of an initial part of a simple curve after a smaller one.** -/
theorem after_parts {P : Curve} (hP : P.Simple) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (P.part 0 t).after (P.part 0 s) = P.part s t := by
  have ht0 : 0 < t := hs.trans_lt hst
  obtain ⟨κ, k0, k1, ks, km, -, hk⟩ := sub_clock P 0 t
  have ha : s / t ∈ I := ⟨div_nonneg hs ht0.le, (div_le_one ht0).2 hst.le⟩
  have e1 := hk 0 (s / t) le_rfl ha.1 ha.2
  have e2 := hk (s / t) 1 ha.1 ha.2 le_rfl
  have es : 0 + (t - 0) * (s / t) = s := by field_simp; ring
  rw [es] at e1 e2
  rw [show 0 + (t - 0) * (0 : ℝ) = 0 by ring, k0] at e1
  rw [show 0 + (t - 0) * (1 : ℝ) = t by ring, k1] at e2
  obtain ⟨r, hr, h1, h2⟩ := Classical.epsilon_spec (show ∃ d, ∃ u ∈ I,
    (P.part 0 t).part 0 u = P.part 0 s ∧ (P.part 0 t).part u 1 = d from ⟨_, _, km ha, e1, rfl⟩)
  obtain ⟨b, hb, rfl⟩ := ks hr
  have e3 := hk 0 b le_rfl hb.1 hb.2
  have e4 := hk b 1 hb.1 hb.2 le_rfl
  rw [show 0 + (t - 0) * (0 : ℝ) = 0 by ring, k0] at e3
  rw [show 0 + (t - 0) * (1 : ℝ) = t by ring, k1] at e4
  have e5 : 0 + (t - 0) * b = s := by
    have h3 := congrArg Curve.finish (e3.symm.trans h1)
    rw [part_finish, part_finish] at h3
    exact hP ⟨by nlinarith [hb.1], by nlinarith [hb.1, hb.2]⟩ ⟨hs, hst.le.trans ht⟩ h3
  rw [e5] at e4
  exact h2.symm.trans e4

variable {k θ : ℝ} {b : Steps} {s : Side} {h : HField}

/-- A step along the line has no new point in the open half-plane. -/
theorem walk_new (hk : flowing k) {c : Outward} (h : St k b [foreverTurn θ s] c) (he : ¬ c.ended [foreverTurn θ s])
    (h0 : c.state.past.finish ∉ half) (hr : ¬ c.state.runs k θ) {p : Sph} (hp : p ∈ (c.step k [foreverTurn θ s]).state.past.trace)
    (hn : p ∉ c.state.past.trace) : p ∉ half := by
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  obtain rfl := N47_2Fin.Pie.mem_forever hidx
  obtain ⟨hfit, -⟩ := h.live hd
  rw [step_walk he hidx hr] at hp
  have hn' : ¬ (c.state.turn k (foreverTurn θ s).θ).ready := fun h => hr ⟨hd, h⟩
  have key : ∀ X : Curve, X.trace ⊆ closure half → X.start = pt 0 → (∀ p ∈ X.trace, c.state.chart p ∉ half) →
      p ∈ (c.state.past.join (X.map c.state.chart)).trace → p ∉ half := fun X hX hst hoff hm => by
    have h3 := map_facts hX hfit.geo.cont
    rw [N7_3Fin.trace_join (by rw [h3.1, hst, hfit.geo.tip])] at hm
    have h4 := hm.resolve_left hn
    rw [h3.2.2] at h4
    obtain ⟨q, hq, rfl⟩ := h4
    exact hoff q hq
  rcases lt_or_eq_of_le (le_top : wtime c k (foreverTurn θ s) ≤ ⊤) with ht | ht
  · rw [walk_fin ht] at hp
    have hy := wend_nonneg (c := c) (k := k) (i := foreverTurn θ s)
    refine key _ ?_ ?_ (fun p hp => N47_2Fin.Pie.walk_off hk h hd hi hn' h0 (Or.inl hp)) hp
    · rw [linePiece_trace hy]; rintro _ ⟨x, -, rfl⟩; exact N6_4Fin.realPt_mem x
    · have hcum := wside_dead (turnW_ordered hfit.ord _) hn'
      exact (piece_walk hk (turnW_ordered (k := k) hfit.ord _) hy hcum fun x hx hx' => wend_free hx hx').geo.start
  · rw [walk_top ht] at hp
    refine key _ ?_ (N14_1.alongRay_start _) (fun p hp => N47_2Fin.Pie.walk_off hk h hd hi hn' h0 (Or.inr ⟨ht, hp⟩)) hp
    rw [N7_3Fin.alongRay_trace]
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · exact N1_1.pole_mem_closure_half
    · exact N6_4Fin.realPt_mem x

/-- **A piece of the walk in the open half-plane contains a piece of one flow stage.** -/
theorem stage_piece (hk : flowing k) (hP : Path k b [foreverTurn s.θ s] h) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hin : ∀ z ∈ Icc x y, (Outward.result k b [foreverTurn s.θ s] h).state.past.run z ∈ half) :
    ∃ m x' y', x ≤ x' ∧ x' < y' ∧ y' ≤ y ∧ let run := Outward.atStage k b [foreverTurn s.θ s] h
      (run m).index = 0 ∧ (run m).state.runs k s.θ ∧ run (m+1) = (run m).flow k (foreverTurn s.θ s) ∧
      ((Outward.result k b [foreverTurn s.θ s] h).state.past.part x' y').subarc ((run (m+1)).state.past.after (run m).state.past) := by
  obtain ⟨N, hN, hs, h0, -⟩ := N47_2Fin.Pie.walk_chord hk s hP
  rw [hN] at hin ⊢
  set run := Outward.atStage k b [foreverTurn s.θ s] h with hrun
  set P := (run N).state.past with hPd
  have hτ : ∀ m : ℕ, m ≤ N → ∃ t ∈ I, P.part 0 t = (run m).state.past := fun m hm => N47_3Fin.run_pre hk hP hm
  have uniq : ∀ {t t' : ℝ}, t ∈ I → t' ∈ I → P.part 0 t = P.part 0 t' → t = t' := fun h1 h2 e => by
    have h3 := congrArg Curve.finish e
    rw [part_finish, part_finish] at h3
    exact hs h1 h2 h3
  have h00 : P.part 0 0 = (run 0).state.past := by
    obtain ⟨t, ht, e⟩ := hτ 0 N.zero_le
    have h1 : P.run t = pt 0 := by
      rw [← part_finish P 0 t, e]
      exact N47_2Fin.Pie.run_const 1
    obtain rfl : t = 0 := hs ht mem0 (h1.trans h0.symm)
    exact e
  have h11 : P.part 0 1 = (run N).state.past := part_all P
  obtain ⟨m, hm, t, ht, t', ht', e, e', h1, h2⟩ : ∃ m < N, ∃ t ∈ I, ∃ t' ∈ I, P.part 0 t = (run m).state.past ∧
      P.part 0 t' = (run (m+1)).state.past ∧ t ≤ x ∧ x < t' := by
    by_contra hcon
    push Not at hcon
    have key : ∀ m ≤ N, ∃ t ∈ I, P.part 0 t = (run m).state.past ∧ t ≤ x := fun m => by
      induction m with
      | zero => exact fun _ => ⟨0, mem0, h00, hx⟩
      | succ m ih =>
        intro hm
        obtain ⟨t, ht, e, h1⟩ := ih (by omega)
        obtain ⟨t', ht', e'⟩ := hτ (m+1) hm
        exact ⟨t', ht', e', hcon m (by omega) t ht t' ht' e e' h1⟩
    obtain ⟨t, ht, e, h1⟩ := key N le_rfl
    have := uniq ht mem1 (e.trans h11.symm)
    linarith
  have hS := hP.st m
  have hsucc : run (m+1) = (run m).step k [foreverTurn s.θ s] := atStage_succ m
  have he : ¬ (run m).ended [foreverTurn s.θ s] := fun he => by
    rw [hsucc, step_ended he] at e'
    have := uniq ht ht' (e.trans e'.symm)
    linarith
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  obtain rfl := N47_2Fin.Pie.mem_forever hidx
  have hlt : x < min y t' := lt_min hxy h2
  obtain ⟨z, hz1, hz2⟩ := exists_between hlt
  have hz3 : z ≤ y := hz2.le.trans (min_le_left _ _)
  have hz4 : z ≤ t' := hz2.le.trans (min_le_right _ _)
  have hzI : z ∈ I := ⟨hx.trans hz1.le, hz3.trans hy⟩
  have hr : (run m).state.runs k s.θ := by
    by_contra hr
    refine walk_new hk hS he (N47_2Fin.Pie.tip_path hk (N47_2Fin.side_valid s) hP m) hr (p := P.run z) ?_ ?_ (hin z ⟨hz1.le, hz3⟩)
    · rw [← hsucc, ← e', part_tr P le_rfl ht'.1 ht'.2]
      exact ⟨z, ⟨hzI.1, hz4⟩, rfl⟩
    · rw [← e, part_tr P le_rfl ht.1 ht.2]
      rintro ⟨r, hr, e⟩
      have := hs ⟨hr.1, hr.2.trans ht.2⟩ hzI e
      linarith [hr.2]
  refine ⟨m, x, min y t', le_rfl, hlt, min_le_left _ _, ?_, hr, by rw [hsucc, step_flow he hidx hr], ?_⟩
  · have := (List.getElem?_eq_some_iff.1 hidx).1
    simpa using this
  · rw [← e, ← e', after_parts hs ht.1 (h1.trans_lt h2) ht'.2]
    exact part_sub P h1 hlt (min_le_right _ _)

end IGBlueprint.Lib.N65_3Fin
