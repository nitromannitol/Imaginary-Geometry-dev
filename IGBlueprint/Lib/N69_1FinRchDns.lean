import IGBlueprint.Lib.N69_1FinRchRun
import IGBlueprint.Lib.N69_1FinRchLst
import IGBlueprint.Lib.N69_1FinRchTst
import IGBlueprint.Lib.N69_4FinUseRch

/-!
# Node 69.1 for any alphabet: the programs that reach their tests are dense on the chord of a gap

`prog_reached`: a program with interior stops reaches all its tests. **`dense_ae`**: for one chart, the programs of the alphabet whose first test is in the image
of the gap and which reach all their tests are dense on the chord (node 42.3 for the dictionary `dicG`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N47_3Fin (planOf after way emb Time planOf_length planOf_complete aimed_of run_pre robT logG robT_eq mv_run eta_im mem_cl)
open IGBlueprint.Lib.N47_4Fin (dic dic_valid nm nm_surj s0 evr step_long step_stuck strict_times)
open IGBlueprint.Lib.N40_1Fin (Al ds al_iff run_snoc run_append run_cons run_done al_append al_single)
open IGBlueprint.Lib.N42_3Fin (hK_dual chord)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N69_1Fin (Prg sg sg_mono sg_wall run_at tb_two wallB_two two_permits ae_out ae_prg prg_facts chord_same dicG ins en en_range hit_gap)
open IGBlueprint.Lib.N69_3Fin (rt run_rt after_nil)
open IGBlueprint.Lib.N69_4Use (RchF rch_of_times emb_rt map_idd)

variable {A : Set ℝ} {K k : ℝ} {b c₀ : Steps} {C : Set Sample} {D : HitBook} {F : SphereMap} {G ω : HField} {l : List (angA A × ℕ)} {ψ : angA A}

theorem pl_plan : PL l ψ D F [] = planOf (prg l ψ) D F := after_nil _

theorem dicG_valid (hF : ContinuousOn F half) : (dicG D F).valid (angA A) := fun θ _ n => dic_valid hF [] D θ (en D F n)

/-- The letters in the large dictionary. -/
def enl (D : HitBook) (F : SphereMap) (l : List (angA A × ℕ)) : List (angA A × ℕ) := l.map fun i => (i.1, en D F i.2)

theorem ds_enl (l : List (angA A × ℕ)) : ds (dicG D F) l = ds (dic [] F D) (enl D F l) := by
  unfold enl ds
  rw [List.map_map]; rfl

theorem dicG_dense (hF : Chart F) (hP : ∀ (l : List (angA A × ℕ)) (ψ : angA A), Path k b (PL l ψ D F []) G) : (dicG D F).dense (s0 k b G) k (angA A) := by
  intro p hp hav θ hθ hr u v huv hv
  obtain ⟨l₀, rfl⟩ := list_ds hp
  rw [ds_enl] at hav hr hv ⊢
  set l := enl D F l₀
  obtain ⟨h1, h2⟩ := sim_run (ψ := ⟨θ, hθ⟩) (al_iff.2 hav) le_rfl
  rw [List.take_length] at h1 h2
  have hPl := hP l ⟨θ, hθ⟩
  set c := (s0 k b G).run k (ds (dic [] F D) l) with hc
  have hst := hPl.st l.length
  have hla := hPl.launch l.length _ (by rw [h1]; exact pl_last) (by rw [h1]; exact hr)
  have hmv := mv_run hPl l.length (by rw [h1]; exact h2)
  rw [h1] at hst hla hmv
  have hgeo : Geo c.chart c.past := (hst.live h2).1.geo
  have hreg : Reg (c.turn k θ) (c.strand k θ) := hla.ok.reg
  have hG : ∀ z, logG F ([] ++ c.record.map evr) z = (F ∘ c.chart) (pt z) := fun z => congrArg F (hmv z)
  obtain ⟨q, hq, s, a1, a2, a3⟩ := hit_gap (D := D) hF hgeo hreg huv hv
  obtain ⟨n₀, hn₀⟩ := nm_surj (.inl q)
  obtain ⟨n, hn⟩ : n₀ ∈ range (en D F) := by rw [← en_range]; show pt '' D.tests (nm n₀) ⊆ _; rw [hn₀]; exact hq
  have e : dicG D F θ n c.record (c.strand k θ) = s := by
    unfold dicG dic
    rw [hn, hn₀, ← a1]
    exact robT_eq (Γ := fun z => (F ∘ c.chart) (pt z)) (N47_4Fin.isClosed_test D (.inl q))
      ((hF.cont.comp hgeo.cont hgeo.maps).comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz) hG hreg.cont fun t => eta_im hreg t
  refine ⟨n, by rw [e]; exact a2, hr, ?_, ?_, ?_⟩
  · show 0 < dicG D F θ n c.record (c.strand k θ)
    rw [e]; exact bot_le.trans_lt a2.1
  · show dicG D F θ n c.record (c.strand k θ) < _
    rw [e]; exact a2.2.trans_le hv
  · show (c.strand k θ).η (dicG D F θ n c.record (c.strand k θ)).toNNReal ∈ _
    rw [e]; exact a3

/-- **A program with interior stops reaches its tests.** -/
theorem prog_reached (hK : 4 < K) (hb : b.valid) (hF : Chart F) (hP : Path (dual K) b (planOf (prg l ψ) D F) G)
    (h : N47_3Fin.Prg (dual K) C c₀ 0 (planOf (prg l ψ) D F) (rt (dual K) b G) ω) (ha : Al (dual K) (s0 (dual K) b G) (ds (dic [] F D) l))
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
      (fun q => by rw [N69_4Use.translate_zero]) (fun z => (N69_4Use.translate_zero (pt (z : ℂ))).symm) (by show N47_3Fin.Prg _ _ _ _ (after _ []) _ _; rw [after_nil]; exact h)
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

theorem ang_count [Alph A] : (angA A).Countable :=
  ((Alph.count (A := A)).image fun θ : ℝ => θ - π).mono fun (x : ℝ) hx => (⟨x + π, hx, by show x + π - π = x; ring⟩ : x ∈ (fun θ : ℝ => θ - π) '' A)

theorem ang_sub [Alph A] : angA A ⊆ ordinaryAngles := fun x hx => by
  have h : x + π ∈ Ioo (π / 2) (3 * π / 2) := Alph.strict (A := A) hx
  show -(π / 2) < x ∧ x < π / 2
  constructor <;> linarith [h.1, h.2]

theorem ang_dense [Alph A] : ordinaryAngles ⊆ closure (angA A) := fun x hx => by
  have h : -(π / 2) < x ∧ x < π / 2 := hx
  have h1 : x + π ∈ strictAngles := by show x + π ∈ Ioo (π / 2) (3 * π / 2); constructor <;> linarith [h.1, h.2]
  have h2 := image_closure_subset_closure_image (f := fun θ : ℝ => θ - π) (by fun_prop) (mem_image_of_mem _ (Alph.dense (A := A) h1))
  have h3 : (fun θ => θ - π) '' A ⊆ angA A := by rintro _ ⟨θ, hθ, rfl⟩; show θ - π + π ∈ A; rwa [sub_add_cancel]
  simpa using closure_mono h3 h2

theorem prg_pool (l : List (angA A × ℕ)) (ψ : angA A) : prg l ψ ∈ Pool A := by
  refine ⟨⟨by rw [prg_letters]; simp, fun x hx => ?_⟩, rfl⟩
  rw [prg_letters] at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact a.1.2
  · rw [List.mem_singleton.1 hx]; exact ψ.2

/-- The path contains all its stages. -/
theorem sg_way (hK : 4 < K) (hF : Chart F) {q : HitProgram} {h : HField} (hP : Prg K (planOf q D F) (centeredOut (dual K) h)) (m : ℕ) :
    (sg K (planOf q D F) (centeredOut (dual K) h) m).state.past.trace ⊆ (wayG D K F q h).trace := by
  obtain ⟨N, h1, h2, -⟩ := run_at hK hF hP
  unfold wayG
  rw [h1]
  rcases le_total m N with h3 | h3
  · exact sg_mono hK hP h3
  · rw [show sg K (planOf q D F) (centeredOut (dual K) h) m = sg K (planOf q D F) (centeredOut (dual K) h) N from atStage_ended h3 h2]

theorem ae_wall [Alph A] (hK : 4 < K) (hF : ContinuousOn F half) : ∀ᵐ G ∂(wallB K).law, ∀ (l : List (angA A × ℕ)) (ψ : angA A),
    Path (dual K) (wallB K) (PL l ψ D F []) G := by
  have : Countable (angA A) := ang_count.to_subtype
  refine ae_all_iff.2 fun l => ae_all_iff.2 fun ψ => ?_
  have hp := prg_pool l ψ
  show ∀ᵐ G ∂_, Path _ _ (N47_3Fin.after (planOf (prg l ψ) D F) []) G
  rw [after_nil]
  exact ae_path (hK_dual hK) N42_3Fin.outer_valid (pool_valid hF hp) (two_permits hK (wallB_two hK) (plan_abs hp))

/-- The data of the wall permit the whole window. -/
theorem wall_per (hK : 4 < K) : N69_3Fin.PerA (dual K) (wallB K) := by
  intro U hU i hi s x hx _
  have hk := hK_dual hK
  set k := dual K
  have hl : 0 < lam k := lam_pos hk.1
  have hc : 0 < chi k := N27_5Fin.chi_pos hk
  have e2 : π * chi k = (2 - k / 2) * lam k := N16_1Fin.pi_chi hk.1
  have e4 : lp k = lam k * k / 4 := N7_4Fin.lp_eq hk.1
  obtain ⟨a1, a2⟩ := abs_le.1 (hU i hi)
  have ha : avoid k < 0 := by unfold avoid; linarith [hk.2]
  show avoid k - 2 < -1 + s.sign * ((wallB K).value x + i.θ * chi k) / lam k
  rw [wallB_two hK x (N7_2Fin.ray_ne hx)]
  cases s
  · have hy' : x < 0 := N29_7Fin.mem_ray.2.1 hx
    rw [ite_eq_left hy']
    show avoid k - 2 < -1 + (-1 : ℝ) * (lp k + i.θ * chi k) / lam k
    have h11 : i.θ * chi k ≤ π / 2 * chi k := mul_le_mul_of_nonneg_right a2 hc.le
    have h12 : (lp k + i.θ * chi k) / lam k ≤ 1 := by rw [div_le_one hl]; nlinarith
    rw [neg_one_mul, neg_div]; linarith
  · have hy' : 0 < x := N29_7Fin.mem_ray.1.1 hx
    rw [ite_eq_right (not_lt.2 hy'.le)]
    show avoid k - 2 < -1 + (1 : ℝ) * (-lp k + i.θ * chi k) / lam k
    have h11 : -(π / 2) * chi k ≤ i.θ * chi k := mul_le_mul_of_nonneg_right a1 hc.le
    have h12 : -1 ≤ (-lp k + i.θ * chi k) / lam k := by rw [le_div_iff₀ hl]; nlinarith
    rw [one_mul]; linarith

/-- The programs of the small dictionary are fresh. -/
theorem prg_fresh (hl : ∀ i ∈ l, i.2 ∈ ins D F) : prg l ψ ∈ Fresh A D F := by
  have hp := prg_pool l ψ
  have h1 : ∀ i r, (prg l ψ).tests = i::r → pt '' D.tests i.2 ⊆ F '' half \ {pt 0} := fun i r h => by
    rcases l with _ | ⟨j, l⟩
    · exact absurd h (by simp [prg])
    · have h2 : ((j.1 : ℝ) + π, nm j.2) = i := (List.cons.inj h).1
      rw [← h2]; exact hl j List.mem_cons_self
  exact ⟨⟨hp.1, hp.2, fun i r h h2 => (h1 i r h h2).2 rfl⟩, fun i r h x hx => (h1 i r h hx).1⟩

/-- The start of a chart is off its image. -/
theorem start_off (hF : Chart F) : F (pt 0) ∉ F '' half := hF.off (pt 0) ⟨N7_3Fin.realPt_zero ▸ N9_8.realPt_mem_closure_half 0, fun h => N57_2Fin.half_ne h rfl⟩

/-- **The programs that reach their tests exhaust the chord.** -/
theorem dense_ae [Alph A] (hK : narrow K) (hF : Chart F) : ∀ᵐ h ∂(criticalPair K).field K,
    (chordG K h).trace ⊆ closure (⋃ q ∈ Fresh A D F, ⋃ (_ : reached D ((wayG D K F q h).map F) q.tests), (wayG D K F q h).trace) := by
  have hK4 : 4 < K := hK.1
  have hF' : ContinuousOn F half := hF.cont.mono subset_closure
  obtain ⟨θ₀, hθ₀⟩ := Alph.exists_mem A
  have h3 : θ₀ - π ∈ angA A := by show θ₀ - π + π ∈ A; rwa [sub_add_cancel]
  have hr : (((criticalPair K).outerSteps K).word (dual K) 0 (θ₀ - π)).ready := by
    rw [N42_4Fin.outer_word hK4]
    exact N5_2.ready_of_legal (N40_4Fin.gap_legal (hK_dual hK4) (Alph.strict hθ₀))
  have key := (N42_3Fin.n42_3 K (criticalPair K) (angA A) (θ₀ - π) (dicG D F) hK4 (N42_4Fin.crit_legal hK4) ang_count ang_sub
    ang_dense h3 hr (dicG_valid hF') ((ae_wall (D := D) hK4 hF').mono fun G h => dicG_dense hF h)).1
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded (hK_dual hK4).1
  have hwp : N69_3Fin.PerA (dual K) (wallB K) := wall_per hK4
  have a0 : ∀ᵐ G ∂(wallB K).law, ∀ q ∈ Pool A, N47_3Fin.Prg (dual K) C (N59_1Fin.clean (wallB K)) 0 (planOf q D F) (rt (dual K) (wallB K) G) G :=
    (ae_ball_iff countable_pool).2 fun q hq => N69_3Fin.root_prg hK4 hC N42_3Fin.outer_valid hwp (pool_valid hF' hq) fun i hi => (plan_abs hq i hi).le
  filter_upwards [ae_out (K := K) key, ae_out (ae_prg (A := A) (D := D) hK4 hF'), chord_same hK, ae_out (ae_wall (A := A) (D := D) hK4 hF'), ae_out a0] with
    h a1 a2 ⟨b1, _, _⟩ a4 a5
  have a3 : ordinaryRanges (s0 (dual K) (wallB K) (centeredOut (dual K) h)) (dual K) (fixedStart (dicG D F) (angA A) (θ₀ - π)) =
    (chord K (criticalPair K) (centeredOut (dual K) h)).trace := a1.1
  rw [b1, ← a3]
  refine closure_mono ?_
  rintro z ⟨_, ⟨⟨u, hu, θ, hθ, rfl⟩, -⟩, hi, hz⟩
  obtain ⟨l₀, rfl⟩ := list_ds hu
  obtain ⟨l', ψ', c1, c2⟩ := reduce_prog l₀ [] ⟨θ, hθ⟩ trivial hi hz
  rw [ds_enl] at c1 c2
  obtain ⟨m, hm⟩ := last_run (ψ := ψ') c1
  rw [hm, sg_wall hK4, pl_plan] at c2
  have hin : ∀ i ∈ enl D F l', i.2 ∈ ins D F := fun i hi => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    rw [en_range]; exact ⟨_, rfl⟩
  have hq := prg_pool (enl D F l') ψ'
  have hP := a2 _ hq
  refine mem_iUnion₂.2 ⟨_, prg_fresh (ψ := ψ') hin, mem_iUnion.2 ⟨?_, sg_way hK4 hF hP m c2⟩⟩
  obtain ⟨N, e1, e2, -⟩ := run_at hK4 hF hP
  have hst := (hP.path.st N).tame.sub
  have hw : wayG D K F (prg (enl D F l') ψ') h = (sg K (planOf (prg (enl D F l') ψ') D F) (centeredOut (dual K) h) N).state.past := by unfold wayG; rw [e1]
  have h6 := prog_reached (b := wallB K) hK4 N42_3Fin.outer_valid hF (by have := a4 (enl D F l') ψ'; rwa [pl_plan] at this) (a5 _ hq) c1
    (fun hl h5 => start_off hF (hin _ (List.getElem_mem hl) h5).1) N (by rw [sg_wall hK4]; exact e2)
  rw [sg_wall hK4, ← hw] at h6
  rw [show (wayG D K F (prg (enl D F l') ψ') h).map F = N69_1Fin.arcF (F ∘ (wayG D K F (prg (enl D F l') ψ') h).run) 0 1 from N69_1Fin.arc_whole _]
  refine N69_4Use.reached_arc _ zero_le_one ?_ h6
  refine hF.cont.comp (N60_4Fin.run_cont _).continuousOn fun t ht => ?_
  rw [hw]; exact hst ⟨t, ht, rfl⟩

end IGBlueprint.Lib.N69_1Rch
