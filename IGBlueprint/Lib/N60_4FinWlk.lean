import IGBlueprint.Lib.N60_4FinExp
import IGBlueprint.Lib.N60_4FinFil
import IGBlueprint.Lib.N60_4FinRid

/-!
# Node 60.4: the limit of the walks

* `LateAt B σ`: after the time `σ` the path is in `B`, and the filled path does not change off `B`. Late cuts have this (`exists_late`).
* `pass`, `tail_in`: the walks at two late cuts have the same tails off `B`.
* `walk_limit`: the walks at the cuts have a limit walk of the whole path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono prefix_first first_run prec_iff part_arc follow)

local notation "I" => unitInterval

variable {X : Curve} {W V : BankPair} {K σ τ : ℝ} {s : Side} {B : Set Sph} {x y z : Sph}

/-- The time `σ` is late for `B`. -/
structure LateAt (X : Curve) (B : Set Sph) (σ : ℝ) : Prop where
  pos : 0 < σ
  lt : σ < 1
  near : X.run '' Icc σ 1 ⊆ B
  fill : ∀ τ ∈ Icc σ 1, planarFill (X.part 0 τ).trace \ B = planarFill (X.part 0 σ).trace \ B

theorem LateAt.mono {B' : Set Sph} (h : LateAt X B σ) (hB : B ⊆ B') : LateAt X B' σ :=
  ⟨h.pos, h.lt, h.near.trans hB, fun τ hτ => by
    have e : B' = B ∪ B' := (union_eq_self_of_subset_left hB).symm
    rw [e, ← diff_diff, ← diff_diff, h.fill τ hτ]⟩

theorem LateAt.mem (h : LateAt X B σ) : σ ∈ I := ⟨h.pos.le, h.lt.le⟩

theorem cut_mono {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) (h1 : τ ≤ 1) : (X.part 0 σ).trace ⊆ (X.part 0 τ).trace := by
  rw [cut_trace X ⟨h0, h.trans h1⟩, cut_trace X ⟨h0.trans h, h1⟩]; exact image_mono (Icc_subset_Icc le_rfl h)

/-- **Late cuts.** -/
theorem exists_late (hX : Fresh K X) (hp : X.finish ∈ interior B) :
    ∃ σ₀ ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Ioo σ₀ 1, Cut K X σ → LateAt X B σ := by
  obtain ⟨σ₀, h0, h1, h2⟩ := fillStep K X hX _ isOpen_interior hp
  refine ⟨σ₀, h0, fun σ hσ hc => ⟨h0.1.trans_lt hσ.1, hσ.2, (image_mono (Icc_subset_Icc hσ.1.le le_rfl)).trans (h1.trans interior_subset),
    fun τ hτ => Subset.antisymm (fun z hz => ⟨h2 σ hσ hc τ hτ ⟨hz.1, fun h => hz.2 (interior_subset h)⟩, hz.2⟩)
      (diff_subset_diff_left (fill_mono (cut_mono (h0.1.trans hσ.1.le) hτ.1 hτ.2)))⟩⟩

theorem cut_prefix {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) (hτ : 0 < τ) (h1 : τ ≤ 1) : (X.part 0 σ).Prefix (X.part 0 τ) := by
  have hm : σ / τ ∈ I := ⟨by positivity, (div_le_one hτ).2 h⟩
  exact ⟨σ / τ, hm, by rw [N1_1.part_part X ⟨hτ.le, h1⟩ hm, mul_div_cancel₀ _ hτ.ne']⟩

theorem cut_disc (hX : Fresh K X) (hσ : σ ∈ I) : (X.part 0 σ).start ∉ disc ∧ (X.part 0 σ).trace ⊆ insert (X.part 0 σ).start disc := by
  rw [cut_start X hσ, cut_trace X hσ]
  exact ⟨hX.start, (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans hX.sub⟩

/-- **The order of a walk is given by the first visits of the path.** -/
theorem walk_prec (hσ : 0 < σ) (h1 : σ ≤ 1) (hW : W.bandLaw K (X.part 0 σ)) (hx : x ∈ (W s).trace) (hy : y ∈ (W s).trace) :
    (W s).precedes x y ↔ X.firstTime {y} ≤ X.firstTime {x} := by
  have hb := hW.1.2.2.2.2.2.2.1 s
  have h2 := prefix_first ⟨hσ.le, h1⟩ (hb.1 hx)
  have h3 := prefix_first ⟨hσ.le, h1⟩ (hb.1 hy)
  rw [hb.2 x hx y hy, h2.2, h3.2]
  exact ⟨fun h => mul_le_mul_of_nonneg_left h.2.2 hσ.le, fun h => ⟨hb.1 hy, hb.1 hx, le_of_mul_le_mul_left h hσ⟩⟩

theorem walk_sub (hσ : σ ∈ I) (hW : W.bandLaw K (X.part 0 σ)) (s : Side) : (W s).trace ⊆ X.run '' Icc 0 σ := by
  rw [← cut_trace X hσ]; exact (hW.1.2.2.2.2.2.2.1 s).1

theorem walk_finish (hσ : σ ∈ I) (hW : W.bandLaw K (X.part 0 σ)) (s : Side) : (W s).finish = X.start :=
  (hW.1.1 s).2.2.trans (cut_start X hσ)

theorem walk_start (hσ : σ ∈ I) (hW : W.bandLaw K (X.part 0 σ)) (s : Side) : (W s).start = X.run σ :=
  (hW.1.1 s).2.1.trans (cut_finish X hσ)

/-- **A walk at a later time, off `B`, is on the walk at the late time `σ`.** -/
theorem pass (hX : Fresh K X) (hB : IsClosed B) (hL : LateAt X B σ) (hτ : τ ∈ Icc σ 1) (hW : W.bandLaw K (X.part 0 σ))
    (hV : V.bandLaw K (X.part 0 τ)) (hz : z ∈ (V s).trace) (hzB : z ∉ B) : z ∈ (W s).trace := by
  have mτ : τ ∈ I := ⟨hL.pos.le.trans hτ.1, hτ.2⟩
  have h := cut_disc hX mτ
  refine point_pass h.1 h.2 (cut_prefix hL.pos.le hτ.1 (hL.pos.trans_le hτ.1) hτ.2) hV hW hB ?_ (hL.fill τ hτ) ?_ hz hzB
  · refine Subset.antisymm ?_ (diff_subset_diff_left (cut_mono hL.pos.le hτ.1 hτ.2))
    rw [cut_trace X mτ, cut_trace X hL.mem]
    rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
    refine ⟨⟨t, ⟨ht.1, not_lt.1 fun h3 => h2 (hL.near ⟨t, ⟨h3.le, ht.2.trans hτ.2⟩, rfl⟩)⟩, rfl⟩, h2⟩
  · rw [cut_finish X hL.mem]; exact hL.near ⟨σ, ⟨le_rfl, hL.lt.le⟩, rfl⟩

/-- **The tail of a walk at a late time is on the walk at every other late time.** -/
theorem tail_in (hX : Fresh K X) (hB : IsClosed B) (hL : LateAt X B σ) (hL' : LateAt X B τ) (hW : W.bandLaw K (X.part 0 σ))
    (hV : V.bandLaw K (X.part 0 τ)) {r : ℝ} (hr : r ∈ I) (hoff : ∀ q ∈ Icc r 1, (W s).run q ∉ B) : (W s).run r ∈ (V s).trace := by
  rcases le_total τ σ with h | h
  · exact pass hX hB hL' ⟨h, hL.lt.le⟩ hV hW (run_mem _ hr) (hoff r ⟨le_rfl, hr.2⟩)
  have hWs := (hW.1.1 s).1
  have hVs := (hV.1.1 s).1
  have hrun := N17_2Window.continuous_run (V s)
  have e0 : (V s).run 0 ∈ B := by
    rw [show (V s).run 0 = X.run τ from walk_start hL'.mem hV s]; exact hL'.near ⟨τ, ⟨le_rfl, hL'.lt.le⟩, rfl⟩
  have e1 : (V s).run 1 ∉ B := by
    rw [show (V s).run 1 = X.start from walk_finish hL'.mem hV s, ← walk_finish hL.mem hW s]; exact hoff 1 ⟨hr.2, le_rfl⟩
  -- the last visit to `B`
  have hc : IsCompact {q ∈ I | (V s).run q ∈ B} := isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hB.preimage hrun)) fun q h => h.1
  obtain ⟨v, ⟨hv, hvB⟩, hmax⟩ := hc.exists_isGreatest ⟨0, mem0, e0⟩
  have hv1 : v < 1 := hv.2.lt_of_ne fun e => e1 (e ▸ hvB)
  have hsub : (V s).run '' Icc v 1 ⊆ (W s).trace := by
    have h1 : (V s).run '' Ioc v 1 ⊆ (W s).trace := by
      rintro _ ⟨q, hq, rfl⟩
      have mq : q ∈ I := ⟨hv.1.trans hq.1.le, hq.2⟩
      exact pass hX hB hL ⟨h, hL'.lt.le⟩ hW hV (run_mem _ mq) fun h2 => (hmax ⟨mq, h2⟩).not_gt hq.1
    have h2 : Icc v 1 = closure (Ioc v 1) := (closure_Ioc hv1.ne).symm
    rw [h2]
    exact (image_closure_subset_closure_image hrun).trans (closure_minimal h1 (N9_8.isClosed_trace _))
  have ha := part_arc hVs hv mem1 hv1
  have htr : ((V s).part v 1).trace = (V s).run '' Icc v 1 := N15_1.trace_part _ hv.1 hv1.le le_rfl
  have hVV : ((V s).part v 1).trace ⊆ (V s).trace := by rw [htr]; exact image_mono (Icc_subset_Icc hv.1 le_rfl)
  obtain ⟨ψ, hψ⟩ := Rides.mk' ha.simple hWs (htr ▸ hsub) (fun p hp q hq hpq => by
    have mp := run_mem ((V s).part v 1) hp
    have mq := run_mem ((V s).part v 1) hq
    rw [walk_prec hL.pos hL.lt.le hW (hsub (htr ▸ mp)) (hsub (htr ▸ mq)), ← walk_prec hL'.pos hL'.lt.le hV (hVV mp) (hVV mq),
      ← ha.prec _ mp _ mq]
    exact (prec_iff ha.simple hp hq).2 hpq) (ha.finish.trans ((walk_finish hL'.mem hV s).trans (walk_finish hL.mem hW s).symm))
  have h0 : ψ 0 < r := by
    by_contra hle
    refine hoff (ψ 0) ⟨not_lt.1 hle, (hψ.maps mem0).2⟩ ?_
    rw [hψ.run 0 mem0, show ((V s).part v 1).run 0 = (V s).run v from ha.start]; exact hvB
  obtain ⟨t, ht, e⟩ := hψ.surj ⟨h0.le, hr.2⟩
  rw [← e, hψ.run t ht]
  exact hVV (run_mem _ ht)

/-! ### The limit -/

theorem late_time (X : Curve) {O : Set Sph} (hO : IsOpen O) (h : X.finish ∈ O) : ∃ ρ ∈ Ico (0 : ℝ) 1, X.run '' Icc ρ 1 ⊆ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run X)) 1 h
  refine ⟨max 0 (1 - ε / 2), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine hb ?_
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1, le_max_right 0 (1 - ε / 2)], by linarith [ht.2]⟩

theorem first_end (hX : Fresh K X) : X.firstTime {X.finish} = 1 := by
  have h := first_run (c := X) (run_mem X mem1)
  have h1 : X.firstTime {X.run 1} ∈ X.times X.finish := ⟨N4_1.firstTime_mem _ _, h⟩
  rw [hX.once] at h1; exact h1

theorem first_lt (hX : Fresh K X) (hz : z ∈ X.trace) (h : z ≠ X.finish) : X.firstTime {z} < 1 :=
  (N4_1.firstTime_mem _ _).2.lt_of_ne fun e => h (by rw [← first_run hz, e]; rfl)

/-- **The limit of the walks of one side.** -/
theorem walk_limit (hX : Fresh K X) (s : Side) : ∃ c : Curve, c.Simple ∧ c.start = X.finish ∧ c.finish = X.start ∧ BackwardsOn X c ∧
    (∀ θ ∈ Ioo (0 : ℝ) 1, ∃ σ₀ ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Ioo σ₀ 1, ∀ W : BankPair, W.bandLaw K (X.part 0 σ) →
      ∀ r ∈ Icc θ 1, c.run r ∈ (W s).trace) ∧
    ∀ t < 1, ∃ σ₀ ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Ioo σ₀ 1, ∀ W : BankPair, W.bandLaw K (X.part 0 σ) →
      ∀ z ∈ (W s).trace, X.firstTime {z} ≤ t → z ∈ c.trace := by
  have hpf := finite_disc hX.fin
  have hrun := N17_2Window.continuous_run X
  have hne : X.finish ≠ X.start := fun e => hX.start (e ▸ hX.fin)
  obtain ⟨r₀, hr₀, hr⟩ := disk_in hpf (isOpen_compl_singleton (x := X.start)) hne
  set B : ℕ → Set Sph := fun j => disk (value X.finish) (r₀ / (j + 1)) with hBd
  have hrad : ∀ j : ℕ, 0 < r₀ / ((j : ℝ) + 1) := fun j => by positivity
  have hBc : ∀ j, IsClosed (B j) := fun j => disk_isClosed _ _
  have hBp : ∀ j, X.finish ∈ interior (B j) := fun j => by
    have := disk_nhds (value X.finish) (hrad j); rwa [N47_2Fin.pt_value hpf] at this
  have hBm : ∀ i j : ℕ, i ≤ j → B j ⊆ B i := fun i j h => image_mono (closedBall_subset_closedBall
    (div_le_div_of_nonneg_left hr₀.le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)))
  have hBi : ∀ j : ℕ, B (j + 1) ⊆ interior (B j) := fun j => by
    refine Subset.trans ?_ (interior_maximal (image_mono ball_subset_closedBall) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball))
    refine image_mono (closedBall_subset_ball ?_)
    exact div_lt_div_of_pos_left hr₀ (by positivity) (by push_cast; linarith)
  have hBO : ∀ O : Set Sph, IsOpen O → X.finish ∈ O → ∃ j, B j ⊆ O := fun O hO h => by
    obtain ⟨r, hr0, hrO⟩ := disk_in hpf hO h
    obtain ⟨j, hj⟩ := exists_nat_gt (r₀ / r)
    refine ⟨j, (image_mono (closedBall_subset_closedBall ?_)).trans hrO⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr0] at hj
    nlinarith
  have hBa : ∀ j, X.start ∉ B j := fun j h => hr (by
    have := hBm 0 j (Nat.zero_le j) h; simpa [hBd] using this) rfl
  have hBt : ∀ t < (1 : ℝ), ∃ j, Disjoint (B j) (X.run '' Icc 0 t) := fun t ht => by
    have hcl : IsClosed (X.run '' Icc 0 t) := (isCompact_Icc.image hrun).isClosed
    obtain ⟨j, hj⟩ := hBO _ hcl.isOpen_compl (by rintro ⟨q, hq, e⟩; exact hX.ne hq.1 (hq.2.trans_lt ht) e)
    exact ⟨j, disjoint_left.2 hj⟩
  have hex : ∀ j, ∃ σ, ∃ W : BankPair, W.bandLaw K (X.part 0 σ) ∧ LateAt X (B j) σ := fun j => by
    obtain ⟨σ₀, h0, h1⟩ := exists_late hX (hBp j)
    obtain ⟨σ, hσ, hc⟩ := hX.dense σ₀ 1 h0.1 h0.2 le_rfl
    obtain ⟨W, hW⟩ := hc
    exact ⟨σ, W, hW, h1 σ hσ ⟨W, hW⟩⟩
  choose σ W hW hL using hex
  have hWs := fun j => ((hW j).1.1 s).1
  -- the last visit to the disk
  have hlast : ∀ j, ∃ e ∈ I, (W j s).run e ∈ B j ∧ ∀ q ∈ I, (W j s).run q ∈ B j → q ≤ e := fun j => by
    have hc : IsCompact {q ∈ I | (W j s).run q ∈ B j} := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter ((hBc j).preimage (N17_2Window.continuous_run (W j s)))) fun q h => h.1
    obtain ⟨e, h1, h2⟩ := hc.exists_isGreatest ⟨0, mem0, by
      rw [show (W j s).run 0 = X.run (σ j) from walk_start (hL j).mem (hW j) s]
      exact (hL j).near ⟨_, ⟨le_rfl, (hL j).lt.le⟩, rfl⟩⟩
    exact ⟨e, h1.1, h1.2, fun q h3 h4 => h2 ⟨h3, h4⟩⟩
  choose e he heB hemax using hlast
  have he1 : ∀ j, e j < 1 := fun j => (he j).2.lt_of_ne fun h => hBa j (by
    have := heB j; rw [h, show (W j s).run 1 = X.start from walk_finish (hL j).mem (hW j) s] at this; exact this)
  set A : ℕ → Curve := fun j => (W j s).part (e j) 1 with hAd
  have hAa := fun j => part_arc (hWs j) (he j) mem1 (he1 j)
  have hAt : ∀ j, (A j).trace = (W j s).run '' Icc (e j) 1 := fun j => N15_1.trace_part _ (he j).1 (he1 j).le le_rfl
  have hAW : ∀ j, (A j).trace ⊆ (W j s).trace := fun j => by rw [hAt]; exact image_mono (Icc_subset_Icc (he j).1 le_rfl)
  have hAf : ∀ j, (A j).finish = X.start := fun j => (hAa j).finish.trans (walk_finish (hL j).mem (hW j) s)
  have hAs : ∀ j, (A j).start ∈ B j := fun j => by rw [show (A j).start = _ from (hAa j).start]; exact heB j
  -- the tails are on all late walks
  have K1 : ∀ j τ (V : BankPair), LateAt X (B j) τ → V.bandLaw K (X.part 0 τ) → ∃ ψ, Rides (A j) (V s) ψ := by
    intro j τ V hτ hV
    have hrW := N17_2Window.continuous_run (W j s)
    have hsub : (A j).trace ⊆ (V s).trace := by
      rw [hAt, ← closure_Ioc (he1 j).ne]
      refine (image_closure_subset_closure_image hrW).trans (closure_minimal ?_ (N9_8.isClosed_trace _))
      rintro _ ⟨q, hq, rfl⟩
      have mq : q ∈ I := ⟨(he j).1.trans hq.1.le, hq.2⟩
      exact tail_in hX (hBc j) (hL j) hτ (hW j) hV mq fun q' hq' h =>
        (hemax j q' ⟨mq.1.trans hq'.1, hq'.2⟩ h).not_gt (hq.1.trans_le hq'.1)
    refine Rides.mk' (hAa j).simple (hV.1.1 s).1 hsub (fun p hp q hq hpq => ?_) ((hAf j).trans (walk_finish hτ.mem hV s).symm)
    have mp := run_mem (A j) hp
    have mq := run_mem (A j) hq
    rw [walk_prec hτ.pos hτ.lt.le hV (hsub mp) (hsub mq), ← walk_prec (hL j).pos (hL j).lt.le (hW j) (hAW j mp) (hAW j mq),
      ← (hAa j).prec _ mp _ mq]
    exact (prec_iff (hAa j).simple hp hq).2 hpq
  have K4 : ∀ j t, Disjoint (B j) (X.run '' Icc 0 t) → ∀ τ (V : BankPair), LateAt X (B j) τ → V.bandLaw K (X.part 0 τ) →
      ∀ z ∈ (V s).trace, z ∈ (A j).trace ∨ t < X.firstTime {z} := by
    intro j t hd τ V hτ hV z hz
    obtain ⟨ψ, hψ⟩ := K1 j τ V hτ hV
    obtain ⟨q, hq, rfl⟩ := hz
    rcases le_total (ψ 0) q with h | h
    · left; rw [hψ.trace]; exact ⟨q, ⟨h, hq.2⟩, rfl⟩
    · right
      have h1 := (walk_prec hτ.pos hτ.lt.le hV (run_mem _ hq) (run_mem _ (hψ.maps mem0))).1
        ((prec_iff (hV.1.1 s).1 hq (hψ.maps mem0)).2 h)
      refine lt_of_lt_of_le ?_ h1
      by_contra hle
      rw [hψ.run 0 mem0] at hle
      have h2 : (A j).run 0 ∈ X.trace := by
        have h3 := walk_sub (hL j).mem (hW j) s (hAW j (run_mem _ mem0))
        exact image_mono (Icc_subset_Icc le_rfl (hL j).lt.le) h3
      exact disjoint_left.1 hd (hAs j) ⟨_, ⟨(N4_1.firstTime_mem _ _).1, not_lt.1 hle⟩, first_run h2⟩
  have K2 : ∀ j, ∃ ψ, Rides (A j) (A (j + 1)) ψ ∧ 0 < ψ 0 := by
    intro j
    obtain ⟨ψ, hψ⟩ := K1 j (σ (j + 1)) (W (j + 1)) ((hL (j + 1)).mono (hBm _ _ (Nat.le_succ j))) (hW (j + 1))
    have hst : (A j).start ∉ interior (B j) := by
      rw [show (A j).start = _ from (hAa j).start]
      intro h
      have h1 : (W j s).run ⁻¹' interior (B j) ∈ 𝓝[>] (e j) := mem_nhdsWithin_of_mem_nhds
        ((isOpen_interior.preimage (N17_2Window.continuous_run (W j s))).mem_nhds h)
      obtain ⟨q, hq1, hq2, hq3⟩ := Filter.nonempty_of_mem (inter_mem h1 (Ioo_mem_nhdsGT (he1 j)))
      exact (hemax j q ⟨(he j).1.trans (le_of_lt hq2), le_of_lt hq3⟩ (interior_subset hq1)).not_gt hq2
    have hne : ψ 0 ≠ e (j + 1) := fun h => hst (hBi j (by
      have h1 := heB (j + 1); rw [← h, hψ.run 0 mem0] at h1; exact h1))
    have hle : e (j + 1) ≤ ψ 0 := by
      by_contra hlt
      obtain ⟨t, ht, h1⟩ := hψ.surj ⟨(not_le.1 hlt).le, (he (j + 1)).2⟩
      have h2 : (A j).run t ∈ B j := by rw [← hψ.run t ht, h1]; exact hBm _ _ (Nat.le_succ j) (heB (j + 1))
      have ht0 : 0 < t := ht.1.lt_of_ne fun h => hlt (by rw [← h1, ← h])
      have h3 : (A j).run t ∉ B j := by
        obtain ⟨φ, hφ, hφ0⟩ := rides_part (hWs j) ⟨(he j).1, he1 j⟩
        rw [← hφ.run t ht]
        intro h4
        exact (hemax j _ (hφ.maps ht) h4).not_gt (hφ0 ▸ hφ.mono mem0 ht ht0)
      exact h3 h2
    obtain ⟨φ, hφ, hφ0⟩ := rides_part (hWs (j + 1)) ⟨(he (j + 1)).1, he1 (j + 1)⟩
    have hsub : (A j).trace ⊆ (A (j + 1)).trace := by
      rw [hψ.trace, hAt]; exact image_mono (Icc_subset_Icc hle le_rfl)
    obtain ⟨χ, hχ⟩ := Rides.mk' (hAa j).simple (hAa (j + 1)).simple hsub (fun p hp q hq hpq => by
      have mp := run_mem (A j) hp
      have mq := run_mem (A j) hq
      refine (hφ.prec (hWs (j + 1)) (hsub mp) (hsub mq)).2 ((hψ.prec (hWs (j + 1)) mp mq).1 ((prec_iff (hAa j).simple hp hq).2 hpq)))
      ((hAf j).trans (hAf (j + 1)).symm)
    refine ⟨χ, hχ, (hχ.maps mem0).1.lt_of_ne fun h => hst ?_⟩
    have h1 := hχ.run 0 mem0
    rw [← h] at h1
    exact hBi j (by have h2 := hAs (j + 1); rwa [show (A (j + 1)).start = (A j).start from h1] at h2)
  choose ψ hψ hψ0 using K2
  have hmono : ∀ i k, (A i).trace ⊆ (A (i + k)).trace := fun i k => by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact ih.trans (hψ (i + k)).sub
  have hAX : ∀ j, (A j).trace ⊆ X.run '' Icc 0 (σ j) := fun j => (hAW j).trans (walk_sub (hL j).mem (hW j) s)
  have hAp : ∀ j, X.finish ∉ (A j).trace := fun j h => by
    obtain ⟨t, ht, h1⟩ := hAX j h
    exact hX.ne ht.1 (ht.2.trans_lt (hL j).lt) h1
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := glue (p := X.finish) (fun j => (hAa j).simple) hψ hψ0 hAp fun O hO hpO => by
    obtain ⟨ρ, hρ, h1⟩ := late_time X hO hpO
    obtain ⟨j, hj⟩ := hBt ρ hρ.2
    refine ⟨j, fun m => ?_⟩
    rcases le_total m j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hmono m k).trans subset_union_left
    · intro z hz
      refine (K4 j ρ hj (σ m) (W m) ((hL m).mono (hBm _ _ h)) (hW m) z (hAW m hz)).imp id fun h2 => h1 ?_
      have h3 : z ∈ X.trace := image_mono (Icc_subset_Icc le_rfl (hL m).lt.le) (hAX m hz)
      exact ⟨_, ⟨h2.le, (N4_1.firstTime_mem _ _).2⟩, first_run h3⟩
  have hAX' : ∀ j, (A j).trace ⊆ X.trace := fun j => (hAX j).trans (image_mono (Icc_subset_Icc le_rfl (hL j).lt.le))
  have hcX : c.trace ⊆ X.trace := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, show c.run 0 = X.finish from c2]; exact run_mem X mem1
    · rcases hu.2.eq_or_lt with h' | h'
      · rw [h', show c.run 1 = _ from c3, hAf]; exact run_mem X mem0
      · obtain ⟨j, hj⟩ := c5 u ⟨h, h'⟩
        exact hAX' j (hj ⟨u, ⟨le_rfl, h'.le⟩, rfl⟩)
  refine ⟨c, c1, c2, c3.trans (hAf 0), ⟨hcX, ?_⟩, fun θ hθ => ?_, fun t ht => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have mu := hcX (run_mem c hu)
    have mv := hcX (run_mem c hv)
    rw [prec_iff c1 hu hv]
    rcases hu.1.eq_or_lt with h | h
    · subst h
      refine ⟨fun _ => ⟨mv, mu, ?_⟩, fun _ => hv.1⟩
      rw [show c.run 0 = X.finish from c2, first_end hX]; exact (N4_1.firstTime_mem _ _).2
    have hnp : ∀ u ∈ I, 0 < u → c.run u ≠ X.finish := fun u hu h e' => h.ne' (c1 hu mem0 (e'.trans c2.symm))
    rcases hv.1.eq_or_lt with h' | h'
    · subst h'
      refine ⟨fun h1 => absurd h1 (not_le.2 h), fun h1 => absurd h1.2.2 (not_le.2 ?_)⟩
      rw [show c.run 0 = X.finish from c2, first_end hX]; exact first_lt hX mu (hnp u hu h)
    · obtain ⟨j, hj⟩ : ∃ j, c.run u ∈ (A j).trace ∧ c.run v ∈ (A j).trace := by
        have h1 : min u v / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_left u v, hu.2]⟩
        obtain ⟨j, hj⟩ := c5 _ h1
        exact ⟨j, hj ⟨u, ⟨by linarith [min_le_left u v, lt_min h h'], hu.2⟩, rfl⟩,
          hj ⟨v, ⟨by linarith [min_le_right u v, lt_min h h'], hv.2⟩, rfl⟩⟩
      obtain ⟨ρ, hρ⟩ := c4 j
      obtain ⟨φ, hφ, -⟩ := rides_part (hWs j) ⟨(he j).1, he1 j⟩
      rw [← prec_iff c1 hu hv, ← hρ.prec c1 hj.1 hj.2, hφ.prec (hWs j) hj.1 hj.2,
        walk_prec (hL j).pos (hL j).lt.le (hW j) (hAW j hj.1) (hAW j hj.2)]
      exact ⟨fun h1 => ⟨mv, mu, h1⟩, fun h1 => h1.2.2⟩
  · obtain ⟨j, hj⟩ := c5 θ hθ
    obtain ⟨σ₀, h0, h1⟩ := exists_late hX (hBp j)
    refine ⟨σ₀, h0, fun σ hσ W hW r hr => ?_⟩
    obtain ⟨φ, hφ⟩ := K1 j σ W (h1 σ hσ ⟨W, hW⟩) hW
    exact hφ.sub (hj ⟨r, hr, rfl⟩)
  · obtain ⟨j, hj⟩ := hBt t ht
    obtain ⟨σ₀, h0, h1⟩ := exists_late hX (hBp j)
    refine ⟨σ₀, h0, fun σ hσ W hW z hz hzt => ?_⟩
    obtain ⟨ρ, hρ⟩ := c4 j
    exact hρ.sub ((K4 j t hj σ W (h1 σ hσ ⟨W, hW⟩) hW z hz).resolve_right (not_lt.2 hzt))

end IGBlueprint.Lib.N60_4Fin
