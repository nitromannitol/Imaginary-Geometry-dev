import IGBlueprint.Lib.N47_3FinTrf

/-!
# Node 47.3, `EarlyStep`

**`earlyStep : EarlyStep`**. A stage of the program whose last test succeeded is the end of a shorter program (`stop_short`). So the chord from the tip
of the slit visits the new tip and runs there along the chord of the longer word (`slit_first`); the chart of the slit carries this to the old cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N7_3Fin

local notation "𝕀" => unitInterval

section Short

variable {k : ℝ} {b : Steps} {v : BoundaryPlan} {h : HField}

theorem push_idx {c : Outward} {d : SwitchState} {i : BoundaryTurn} {a : Option Stage} {s : Option Side} {τ L : ℝ≥0∞} :
    c.index ≤ (c.push d i a s τ L).index ∧ ((∃ e, (c.push d i a s τ L).log.getLast? = some e ∧ e.used = true) →
      (c.push d i a s τ L).index = c.index + 1) := by
  unfold Outward.push
  dsimp only
  constructor
  · split_ifs <;> omega
  · rintro ⟨e, h1, h2⟩
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some_inj] at h1
    rw [← h1] at h2
    exact ite_eq_left (of_decide_eq_true h2)

theorem step_idx {c : Outward} (he : ¬ c.ended v) : c.index ≤ (c.step k v).index ∧
    ((∃ e, (c.step k v).log.getLast? = some e ∧ e.used = true) → (c.step k v).index = c.index + 1) := by
  obtain ⟨-, i, -, hi⟩ := exists_turn he
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hi hr]; exact push_idx
  · rw [step_walk he hi hr]; exact push_idx

/-- **A stage whose last test succeeded is the end of a shorter plan.** -/
theorem stop_short (n : ℕ) (hl : ∃ e, (Outward.atStage k b v h n).log.getLast? = some e ∧ e.used = true) : ∃ j m,
    Outward.atStage k b (v.take (j + 1)) h m = Outward.atStage k b v h n ∧ (Outward.atStage k b v h n).ended (v.take (j + 1)) ∧
      ∀ m' < m, ¬ (Outward.atStage k b (v.take (j + 1)) h m').ended (v.take (j + 1)) := by
  induction n with
  | zero => obtain ⟨e, h1, -⟩ := hl; exact absurd h1 (by simp [Outward.atStage, Outward.initial])
  | succ n ih =>
    by_cases he : (Outward.atStage k b v h n).ended v
    · rw [atStage_succ, step_ended he] at hl ⊢
      exact ih hl
    have hne : ∀ m ≤ n, ¬ (Outward.atStage k b v h m).ended v := fun m hm h1 => he (by rw [atStage_ended hm h1]; exact h1)
    have hmono : ∀ m ≤ n, (Outward.atStage k b v h m).index ≤ (Outward.atStage k b v h n).index := by
      intro m hm
      have : ∀ l, m ≤ l → l ≤ n → (Outward.atStage k b v h m).index ≤ (Outward.atStage k b v h l).index := by
        intro l hl
        induction l, hl using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ l hml ih => intro h1; rw [atStage_succ]; exact (ih (by omega)).trans (step_idx (hne l (by omega))).1
      exact this n hm le_rfl
    set j := (Outward.atStage k b v h n).index with hj
    have hjv : j < v.length := index_lt he
    have hlen : (v.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
    have key : ∀ m ≤ n, Outward.atStage k b (v.take (j + 1)) h m = Outward.atStage k b v h m ∧ ¬ (Outward.atStage k b (v.take (j + 1)) h m).ended (v.take (j + 1)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro hm
        have e1 : Outward.atStage k b (v.take (j + 1)) h m = Outward.atStage k b v h m := by
          have := atStage_append (k := k) (b := b) (u := v.take (j + 1)) (v := v.drop (j + 1)) h m fun m' hm' => (ihm m' hm' (by omega)).2
          rw [List.take_append_drop] at this
          exact this.symm
        refine ⟨e1, ?_⟩
        rw [e1]
        have h1 := hne m hm
        have h2 := hmono m hm
        unfold Outward.ended at h1 ⊢
        push Not at h1 ⊢
        exact ⟨h1.1, by rw [hlen]; omega⟩
    have e2 : Outward.atStage k b (v.take (j + 1)) h (n + 1) = Outward.atStage k b v h (n + 1) := by
      have := atStage_append (k := k) (b := b) (u := v.take (j + 1)) (v := v.drop (j + 1)) h (n + 1) fun m' hm' => (key m' (by omega)).2
      rw [List.take_append_drop] at this
      exact this.symm
    refine ⟨j, n + 1, e2, Or.inr ?_, fun m' hm' => (key m' (by omega)).2⟩
    rw [hlen, atStage_succ, (step_idx he).2 (by rw [← atStage_succ]; exact hl)]

end Short

/-! ### Curves -/

theorem part_part0 (c : Curve) {T u : ℝ} (hT : T ∈ 𝕀) (hu : u ∈ 𝕀) : (c.part 0 T).part 0 u = c.part 0 (T * u) := by
  refine N1_2.ofFun_congr fun s hs => ?_
  have h1 : 0 + (u - 0) * s ∈ 𝕀 := by constructor <;> nlinarith [hu.1, hu.2, hs.1, hs.2, mul_nonneg hu.1 hs.1]
  show (c.part 0 T).run (0 + (u - 0) * s) = _
  rw [N17_1Fin.part_run c hT h1]
  congr 1; ring

theorem seen_of_off {f : SphereMap} {q : Curve} {x : Sph} (hx : x ∈ closure half) (h : f x ∉ q.trace) : x ∈ N42_1Fin.Seen f q := by
  rcases closed_cases hx with h1 | h1 | ⟨y, hy⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · subst hy
    rcases lt_trichotomy y 0 with h2 | h2 | h2
    · exact Or.inr (Or.inr (Or.inr ⟨.left, y, by show 0 < -1 * y; linarith, rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inl (by rw [h2, realPt_zero])))
    · exact Or.inr (Or.inr (Or.inr ⟨.right, y, by show 0 < 1 * y; linarith, rfl, h⟩))

/-- **From the chord of the slit to the old cut.** `T` is the chord from the tip of the slit `q₀`, `X` its image, `a` the path of the program. -/
theorem early_det {P ch cx : SphereMap} {q₀ T bd X r a Tb : Curve} (hPc : ContinuousOn P (closure half)) (hPi : InjOn P (closure half))
    (hg : Geo ch q₀) (hT : T.trace ⊆ closure half) (hbd : P q₀.finish ∈ bd.trace) (hX : X = bd.through {P q₀.finish})
    (hXT : X = T.map (P ∘ ch ∘ exchange)) (ha : a.trace ⊆ closure half) (hat : a.finish ∈ half) (hcx : ContinuousOn cx (closure half))
    (hcm : MapsTo cx (closure half) (closure half)) (hTb : Tb.trace ⊆ closure half)
    (hs : a.trace ⊆ N42_1Fin.Seen ch q₀)
    (hF : First T (a.map exchange) (Tb.map (exchange ∘ cx ∘ exchange))) (hr : X.Prefix r) :
    First X (a.map (P ∘ ch)) (Tb.map ((P ∘ ch) ∘ cx ∘ exchange)) ∧ (a.map (P ∘ ch)).finish ∈ r.trace ∧
      (r.through {(a.map (P ∘ ch)).finish}).StrictPrefix X ∧ r.through {(a.map (P ∘ ch)).finish} = Tb.map ((P ∘ ch) ∘ cx ∘ exchange) := by
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hexm := N17_2Raw.mapsTo_exchange
  have hee := N3_2.exchange_exchange
  have hFc : ContinuousOn (P ∘ ch) (closure half) := hPc.comp hg.cont hg.maps
  have hΦ : ContinuousOn (P ∘ ch ∘ exchange) (closure half) := hFc.comp hex hexm
  obtain ⟨m1, m2, m3⟩ := map_facts ha hex
  obtain ⟨n1, n2, n3⟩ := map_facts ha hFc
  obtain ⟨f1, f2, f3⟩ := hF
  rw [m2] at f1 f2 f3
  rw [m3] at f3
  have hy : (P ∘ ch ∘ exchange) (exchange a.finish) = (a.map (P ∘ ch)).finish := by
    rw [n2]; show P (ch (exchange (exchange a.finish))) = _; rw [hee]; rfl
  have hup : ch a.finish ∉ q₀.trace := (hg.up hat).2
  -- the new tip is seen once
  have hinj : ∀ z ∈ closure half, ∀ y ∈ a.trace, ch y ∉ q₀.trace → P (ch (exchange z)) = P (ch y) → z = exchange y := by
    intro z hz y hy h1 h2
    have h3 := hPi (hg.maps (hexm hz)) (hg.maps (ha hy)) h2
    have h4 := hg.inj_seen (seen_of_off (hexm hz) (by rw [h3]; exact h1)) (hs hy) h3
    rw [← h4, hee]
  have hu : ∀ y ∈ T.trace, (P ∘ ch ∘ exchange) y = (P ∘ ch ∘ exchange) (exchange a.finish) → y = exchange a.finish := by
    intro y hy h1
    refine hinj y (hT hy) _ (finish_mem a) hup ?_
    have h2 : (P ∘ ch ∘ exchange) (exchange a.finish) = P (ch a.finish) := by show P (ch (exchange (exchange a.finish))) = _; rw [hee]
    exact h1.trans h2
  obtain ⟨σ, ⟨c1, c2, c3⟩, s1, s2, s3, s4⟩ := through_map (hΦ.mono hT) f1 hu
  rw [← hXT, hy] at s3 s4
  rw [← hXT] at s2
  have hthr : X.through {(a.map (P ∘ ch)).finish} = Tb.map ((P ∘ ch) ∘ cx ∘ exchange) := by
    rw [s4, f2, N17_2Chart.map_map compact_chalf compact_chalf hTb (hex.comp (hcx.comp hex hexm) fun z hz => hcm (hexm hz))
      (fun z hz => hexm (hcm (hexm hz))) hΦ]
    congr 1
    funext z
    show P (ch (exchange (exchange (cx (exchange z))))) = _
    rw [hee]; rfl
  have hyX : (a.map (P ∘ ch)).finish ∈ X.trace := by
    rw [hXT, ← hy, (map_facts hT hΦ).2.2]; exact ⟨_, f1, rfl⟩
  have hft := N4_1.firstTime_mem X {(a.map (P ∘ ch)).finish}
  have hT0 := N4_1.firstTime_mem T {exchange a.finish}
  -- the old tip is only at the end of the old cut
  have hbt := N4_1.firstTime_mem bd {P q₀.finish}
  have hXf : X.finish = P q₀.finish := by
    rw [hX]; show (bd.part 0 _).run 1 = _
    rw [N17_1Fin.part_run bd hbt ⟨zero_le_one, le_rfl⟩, mul_one]; exact first_run hbd
  have hne : (a.map (P ∘ ch)).finish ≠ P q₀.finish := fun h => by
    rw [n2] at h
    exact hup (hPi (hg.maps (ha (finish_mem a))) (hg.sub (finish_mem q₀)) h ▸ finish_mem q₀)
  have hend : ∀ s ∈ Ico (0 : ℝ) 1, X.run s = P q₀.finish → (a.map (P ∘ ch)).finish = P q₀.finish := by
    intro s hs' h1
    rw [hX] at h1 hyX
    have h2 : (bd.through {P q₀.finish}).run s = bd.run (bd.firstTime {P q₀.finish} * s) := N17_1Fin.part_run bd hbt ⟨hs'.1, hs'.2.le⟩
    rw [h2] at h1
    have h3 := N4_1.firstTime_le (c := bd) (A := {P q₀.finish}) (t := bd.firstTime {P q₀.finish} * s)
      ⟨mul_nonneg hbt.1 hs'.1, by nlinarith [hbt.1, hbt.2, hs'.1, hs'.2]⟩ h1
    have h4 : bd.firstTime {P q₀.finish} = 0 := le_antisymm (not_lt.1 fun h => by nlinarith [hs'.2]) hbt.1
    obtain ⟨t, ht, h5⟩ := hyX
    have h6 : (bd.through {P q₀.finish}).run t = bd.run (bd.firstTime {P q₀.finish} * t) := N17_1Fin.part_run bd hbt ht
    rw [h6, h4, zero_mul] at h5
    rw [← h5, ← h4]; exact first_run hbd
  refine ⟨⟨hyX, hthr, fun s hs' => ?_⟩, ?_⟩
  · -- no earlier point of the program
    rw [disjoint_left]
    intro z hz hza
    rw [N15_1.trace_part X le_rfl hs'.1 (hs'.2.le.trans hft.2)] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have ht1 : t < X.firstTime {(a.map (P ∘ ch)).finish} := ht.2.trans_lt hs'.2
    rw [n3] at hza
    obtain ⟨y, hy1, hy2⟩ := hza
    have ht' : t ∈ 𝕀 := ⟨ht.1, ht1.le.trans hft.2⟩
    obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ 𝕀, x < T.firstTime {exchange a.finish} ∧ X.run t = P (ch (exchange (T.run x))) := by
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one c1.continuousOn (show t ∈ Icc (σ 0) (σ 1) by rw [c2, c3]; exact ht')
      exact ⟨x, hx, not_le.1 fun h => absurd ht1 (not_lt.2 (by rw [s3]; exact s1 h)), s2 x hx⟩
    by_cases hq : ch y ∈ q₀.trace
    · -- only the start of the program lies on the slit
      have h1 : y = pt 0 := by
        rcases hs hy1 with h2 | h2 | h2 | ⟨s, v, hv, h2, h3⟩
        · exact absurd hq (hg.up h2).2
        · rw [h2, hg.inf] at hq; exact absurd hq hg.fin
        · exact h2
        · exact absurd hq h3
      refine hne (hend t ⟨ht.1, ht1.trans_le hft.2⟩ ?_)
      rw [← hy2, h1]; show P (ch (pt 0)) = _; rw [hg.tip]
    · have h1 := hinj (T.run x) (hT (run_mem T hx)) y hy1 hq (hx2.symm.trans hy2.symm)
      obtain ⟨x', h2, h3⟩ := exists_between hx1
      refine disjoint_left.1 (f3 x' ⟨hx.1.trans h2.le, h3⟩) (show T.run x ∈ _ from ?_) ⟨y, hy1, h1.symm⟩
      rw [N15_1.trace_part T le_rfl (hx.1.trans h2.le) (h3.le.trans hT0.2)]
      exact ⟨x, ⟨hx.1, h2.le⟩, rfl⟩
  · obtain ⟨t, ht, hrt⟩ := hr
    rw [← hrt] at hyX hft
    obtain ⟨g1, g2⟩ := prefix_first ht hyX
    have g3 : r.through {(a.map (P ∘ ch)).finish} = X.through {(a.map (P ∘ ch)).finish} := by
      unfold Curve.through
      rw [g2, ← part_part0 r ht hft, hrt]
    refine ⟨g1, ⟨?_, fun h => hne ?_⟩, g3.trans hthr⟩
    · rw [g3]; exact ⟨_, hrt ▸ hft, rfl⟩
    · rw [g3] at h
      have h1 : (X.through {(a.map (P ∘ ch)).finish}).finish = (a.map (P ∘ ch)).finish := by
        show (X.part 0 _).run 1 = _
        rw [N17_1Fin.part_run X (hrt ▸ hft) ⟨zero_le_one, le_rfl⟩, mul_one]; exact first_run (hrt ▸ hyX)
      rw [h, hXf] at h1; exact h1.symm

/-! ### The step -/

theorem take_strict {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {p : HitProgram} {d : Candidate} (hc : Case D K w u p) (hs : p.strict)
    (hd : d.valid K w) (j : ℕ) : BoundaryPlan.strict ((PV p D d u).take (j + 1)) := by
  have h1 := PV_valid hc hd
  refine ⟨plan_valid (fun h => ?_) (fun i hi => h1.2.1 i (List.mem_of_mem_take hi)) fun i hi => PV_angles hc i (List.mem_of_mem_take hi),
    fun i hi => ?_⟩
  · rcases List.take_eq_nil_iff.1 h with h2 | h2
    · omega
    · exact h1.1 h2
  · obtain ⟨j', hj, rfl⟩ := mem_planOf (List.mem_of_mem_take hi)
    have h2 : p.letters[j']?.getD 0 ∈ p.letters := by rw [List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have h3 := hs.2 _ h2
    unfold strictAngles at h3
    show p.letters[j']?.getD 0 - π ∈ Ioo (-(π / 2)) (π / 2)
    constructor <;> linarith [h3.1, h3.2]

/-- **EarlyStep**: the stopped interior tips of a strict program come before the old tip. -/
theorem earlyStep : EarlyStep := by
  intro h42 D K w u p d hc hs hd
  have hK : 4 < K := by linarith [hc.hK]
  have hk := dual_flowing hK
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have hbd : ∀ᵐ g ∂(w.field K).restrict {g | d.available K w g}, N47_2Fin.firstAt (d.slit K w g) K (d.place u) (boundary d K w u g) :=
    (h42 K w disc _ _ d.e (roundIn u) d.x d.plan hK hc.hw.1 (strip_roundIn hc.hu) hd.1 hd.2.1 (fun _ => hc.hw) hd.2.2.1 hd.2.2.2).2.1
  -- the longer plan with the two sides at its end
  set V := PV p D d u ++ tipPlan with hVd
  have hV : V.valid := plan_valid (by simp [hVd, tipPlan]) (fun i hi => (List.mem_append.1 hi).elim ((PV_valid hc hd).2.1 i) (tipPlan_valid.2.1 i))
    fun i hi => (List.mem_append.1 hi).elim (PV_angles hc i) fun h => by obtain ⟨s, rfl⟩ := mem_tipPlan h; exact abs_θ s
  have hVa : ∀ i ∈ V, |i.θ| ≤ π / 2 := fun i hi =>
    (List.mem_append.1 hi).elim (PV_angles hc i) fun h => by obtain ⟨s, rfl⟩ := mem_tipPlan h; exact abs_θ s
  filter_upwards [ae_fine hc hd, ae_all_iff.2 fun j => slit_first h42 hK hc.hw hd (take_strict hc hs hd j), slit_chord h42 hK hc.hw hd,
    ae_imp_of_ae_restrict hbd, cand_path hK hc.hw hd hV hVa, slit_ae hK hc.hw hd (slit_permitsV hK hc.hw hd hV hVa)] with g a1 a2 a3 a4 a5 a6 ha
  have hF := a1 ha
  have hg := hF.geo
  intro hr n
  dsimp only
  rw [hF.eq hc.hu hd n]
  intro hi hl
  set l := (d.slit K w g).log with hld
  set k := dual K with hkd
  obtain ⟨j, m, h1, h2, h3⟩ := stop_short n hl
  set b := runOf k (after (PV p D d u) l) (d.slit K w g) n with hb
  have htk : after ((PV p D d u).take (j + 1)) l = (after (PV p D d u) l).take (j + 1) := by unfold after; exact List.map_take
  have h1' : runOf k (after ((PV p D d u).take (j + 1)) l) (d.slit K w g) m = b := by rw [htk]; exact h1
  have hT := a2 j ha m (by rw [h1', htk]; exact h2) (by rw [h1']; exact hi)
  rw [h1'] at hT
  obtain ⟨t1, t2, t3⟩ := hT
  -- the new tip word is legal
  have hst := hF.path.st n
  have hbl : b.state.done = false := live_of_inside hst hi
  have hgb := (hst.live hbl).1.geo
  have hleg : (b.tipWord K).legal := by
    refine N47_2Fin.Wal.inner_legal hK (tipSteps_valid _ _) ?_
    have e1 : after V l = (after (PV p D d u) l).take (j + 1) ++ ((after (PV p D d u) l).drop (j + 1) ++ after tipPlan l) := by
      rw [← List.append_assoc, List.take_append_drop]; exact List.map_append
    have e2 : Outward.atStage k ((d.slit K w g).stepMean k) (after V l) (d.slit K w g).state.h m = b := by
      rw [e1, atStage_append _ _ h3]; exact h1
    have h4 := ((a5.2 ha).2.2.st m).live (by rw [e2]; exact hbl)
    rw [e2] at h4
    have h5 := tip_permits hk.1 h4.1 (after_permits (a6 (hF.live)) l)
    exact fun i hi' => permits_after h5 i (List.mem_append_right _ hi')
  -- the old cut
  obtain ⟨-, b2, b3, b4, b5⟩ := a4 ha
  have hd1 := (map_facts hg.sub hPc).2.1
  rw [hd1] at b3 b4
  have hX : cut d K w u g = (boundary d K w u g).through {d.place u (d.slit K w g).state.past.finish} := rfl
  have hXT : cut d K w u g = (N47_2Fin.tipChord (d.slit K w g) K).map (d.place u ∘ (d.slit K w g).state.chart ∘ exchange) := by
    rw [hX]; exact b4
  have hsn := hF.seen hK hc hd n
  have key := early_det hPc hPi hg (a3 ha) b3 hX hXT hst.tame.sub hi.1 hgb.cont hgb.maps t2 hsn t3 hr
  have hfin : (b.state.past.map (d.place u ∘ (d.slit K w g).state.chart)).finish = d.chart K w u g b.state.past.finish :=
    (map_facts hst.tame.sub (hPc.comp hg.cont hg.maps)).2.1
  obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6⟩ := key
  refine ⟨⟨hleg, t1, g1, g2, g3⟩, ?_, ?_, ?_⟩
  · rw [← hfin]; exact g4
  · rw [← hfin]; exact g5
  · rw [← hfin]; exact g6

end IGBlueprint.Lib.N47_3Fin
