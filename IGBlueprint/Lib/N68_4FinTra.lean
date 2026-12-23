import IGBlueprint.Lib.N68_4FinFwf
import IGBlueprint.Lib.N68_4FinClk
import IGBlueprint.Lib.N68_4FinBlk

/-!
# Node 68.4: the blocks of the filling

`Rtd B`: what is used of a rooted filling. `Cd A z C f B`: what is used of the fused cells; `C i` is the cell of the seed `i`, with the chart `f i` and the rooted filling `B i`.
From these data: each seed time has its block (`mem`), blocks are equal or disjoint (`dis`), the cell is a closed Jordan domain which the path fills in the block (`cell`), the
path is at the root of the cell at both ends (`root`), and the winding is the same for all pairs in one block (`con`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)

/-- What is used of a rooted filling. -/
structure Rtd (B : Curve) : Prop where
  start : B.start = pole
  fin : B.finish = pole
  tr : B.trace = closure half
  once : unitInterval ⊆ closure (one B)
  ends : ∀ t ∈ unitInterval, B.run t = pole → t = 0 ∨ t = 1
  nin : Nin (crv B)

/-- What is used of the fused cells. -/
structure Cd (A : Curve) (z : SeedList) (C : ℕ → Region) (f : ℕ → SphereMap) (B : ℕ → Curve) : Prop where
  shape : N36_2Fin.Shape A
  dense : A.denseVisits z
  inH : ∀ i, z i ∈ H
  inj : Function.Injective z
  ext : ∀ i, Extended (f i) half (C i)
  sub : ∀ i, C i ⊆ half
  op : ∀ i, IsOpen (C i)
  fi : ∀ i, InjOn (f i) (closure half)
  rt : ∀ i, Rtd (B i)
  sb : ∀ i, A.singleBlock (C i)
  ib : ∀ i, A.inBlock (C i) = (B i).map (f i)
  rh : ∀ i, f i pole ∈ half
  mem : ∀ i, pt (z i) ∈ C i
  dis : ∀ i j, C i = C j ∨ A.lastIn (C i) < A.firstIn (C j) ∨ A.lastIn (C j) < A.firstIn (C i)
  seed : ∀ i j, pt (z i) ∈ C j → C i = C j

namespace Cd

variable {A : Curve} {z : SeedList} {C : ℕ → Region} {f : ℕ → SphereMap} {B : ℕ → Curve} (D : Cd A z C f B)
include D

theorem tr : A.trace ⊆ closure half := D.shape.2.2.2.1.le
theorem reg (i : ℕ) : Reg (crv A) (tm A z i) := seed_reg D.tr D.dense i
theorem at_seed (i : ℕ) : A.run (tm A z i) = pt (z i) := N44_1Fin.Cod.visit_run D.dense i

theorem once : unitInterval ⊆ closure (one A) := by
  refine D.dense.2.trans (closure_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨z i, D.inH i, N36_2Fin.times_of_once (D.dense.1 i)⟩

theorem tm_inj {i j : ℕ} (h : tm A z i = tm A z j) : i = j := by
  have h1 := D.at_seed i
  rw [h, D.at_seed j] at h1
  exact D.inj (OnePoint.coe_injective h1.symm)

/-- **The clock of a block.** -/
theorem clock (i : ℕ) : 0 ≤ A.firstIn (C i) ∧ A.firstIn (C i) < A.lastIn (C i) ∧ A.lastIn (C i) ≤ 1 ∧ ∃ Θ : ℝ → ℝ, Continuous Θ ∧
    StrictMonoOn Θ (Icc (A.firstIn (C i)) (A.lastIn (C i))) ∧ (∀ t, Θ t ∈ unitInterval) ∧ Θ (A.firstIn (C i)) = 0 ∧ Θ (A.lastIn (C i)) = 1 ∧
      ∀ t ∈ Icc (A.firstIn (C i)) (A.lastIn (C i)), A.run t = f i ((B i).run (Θ t)) :=
  clock_of (D.ext i) (D.sub i) D.once (D.rt i).tr.le (D.rt i).once (D.sb i) (D.ib i)

theorem tm_in (i : ℕ) : tm A z i ∈ A.inRegion (C i) := ⟨(D.reg i).1, by rw [D.at_seed]; exact D.mem i⟩

omit D in
theorem in_block {i : ℕ} {t : ℝ} (ht : t ∈ A.inRegion (C i)) : t ∈ Icc (A.firstIn (C i)) (A.lastIn (C i)) :=
  ⟨csInf_le ⟨0, fun _ h => h.1.1⟩ ht, le_csSup ⟨1, fun _ h => h.1.2⟩ ht⟩

theorem ends (i : ℕ) : A.run (A.firstIn (C i)) = f i pole ∧ A.run (A.lastIn (C i)) = f i pole := by
  obtain ⟨-, h2, -, Θ, -, -, -, h3, h4, h5⟩ := D.clock i
  refine ⟨?_, ?_⟩
  · rw [h5 _ ⟨le_rfl, h2.le⟩, h3]; exact congrArg (f i) (D.rt i).start
  · rw [h5 _ ⟨h2.le, le_rfl⟩, h4]; exact congrArg (f i) (D.rt i).fin

/-- A visit of the root in the block is at one of its ends. -/
theorem root_only {i : ℕ} {t : ℝ} (ht : t ∈ Ioo (A.firstIn (C i)) (A.lastIn (C i))) : A.run t ≠ f i pole := fun e => by
  obtain ⟨-, h2, -, Θ, -, hm, hI, h3, h4, h5⟩ := D.clock i
  have ht' : t ∈ Icc (A.firstIn (C i)) (A.lastIn (C i)) := ⟨ht.1.le, ht.2.le⟩
  rw [h5 t ht'] at e
  have h6 := D.fi i (run_cl (D.rt i).tr.le (hI t)) N1_1.pole_mem_closure_half e
  have h7 := hm ⟨le_rfl, h2.le⟩ ht' ht.1
  have h8 := hm ht' ⟨h2.le, le_rfl⟩ ht.2
  rw [h3] at h7; rw [h4] at h8
  rcases (D.rt i).ends _ (hI t) h6 with h | h <;> linarith

theorem mem_block (i : ℕ) : A.firstIn (C i) < tm A z i ∧ tm A z i < A.lastIn (C i) := by
  have h := in_block (D.tm_in i)
  have hne : A.run (tm A z i) ≠ f i pole := fun e => by
    -- the root is not in the cell
    have h1 := D.mem i
    rw [← D.at_seed i, e] at h1
    obtain ⟨p, hp, e'⟩ := (D.ext i).1.2.2.1.surjOn h1
    have := D.fi i (subset_closure hp) N1_1.pole_mem_closure_half e'
    rw [this] at hp
    obtain ⟨v, -, hv⟩ := hp
    exact OnePoint.coe_ne_infty v hv
  exact ⟨h.1.lt_of_ne fun e => hne (by rw [← e]; exact (D.ends i).1), h.2.lt_of_ne fun e => hne (by rw [e]; exact (D.ends i).2)⟩

/-- The chart in the coordinate of the disc. -/
def ch (f : ℕ → SphereMap) (i : ℕ) (w : ℂ) : ℂ := toRound (f i (ofRound w))

theorem map_cl (i : ℕ) : MapsTo (f i) (closure half) (closure half) := (cnf_facts (D.ext i) (D.sub i)).2.2.2

theorem mem_ball {i : ℕ} {p : Sph} (hp : p ∈ C i) : toRound p ∈ ch f i '' ball 0 1 := by
  obtain ⟨x, hx, rfl⟩ := (D.ext i).1.2.2.1.surjOn hp
  refine ⟨toRound x, N5_3Fin.toRound_mem_ball hx, ?_⟩
  unfold ch; rw [N5_3Fin.ofRound_toRound (subset_closure hx)]

/-- **The cell of a seed.** -/
theorem cell (i : ℕ) : Cell (crv A) (ch f i) (A.firstIn (C i)) (A.lastIn (C i)) := by
  obtain ⟨h1, h2, h3, -⟩ := D.clock i
  have mD : ∀ w ∈ closedBall (0 : ℂ) 1, ofRound w ∈ closure half := fun w hw => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hw)
  refine ⟨(cnf_facts (D.ext i) (D.sub i)).2.2.1, fun w hw w' hw' e => ?_, h1, h3, h2.le, ?_, fun t ht hn w hw e => ?_⟩
  · have e1 := D.fi i (mD w hw) (mD w' hw') (N5_3Fin.injOn_toRound (D.map_cl i (mD w hw)) (D.map_cl i (mD w' hw')) e)
    have := congrArg toRound e1
    rwa [N5_3Fin.toRound_ofRound, N5_3Fin.toRound_ofRound] at this
  · have e1 : A.run '' Icc (A.firstIn (C i)) (A.lastIn (C i)) = f i '' closure half := by
      have h4 := congrArg Curve.trace (D.ib i)
      unfold Curve.inBlock at h4
      rw [N15_1.trace_part A h1 h2.le h3, N67_1Fin.trace_map' ((D.ext i).2.mono (D.rt i).tr.le), (D.rt i).tr] at h4
      exact h4
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, e⟩ := e1.subset ⟨t, ht, rfl⟩
      refine ⟨toRound x, mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound hx), ?_⟩
      show toRound (f i (ofRound (toRound x))) = toRound (A.run t)
      rw [N5_3Fin.ofRound_toRound hx, e]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht, e⟩ := e1.superset ⟨_, mD w hw, rfl⟩
      exact ⟨t, ht, congrArg toRound e⟩
  · have h4 : ofRound w ∈ half := N5_3Fin.ofRound_mem_half hw
    have h5 := N5_3Fin.injOn_toRound (run_cl D.tr ht) (D.map_cl i (subset_closure h4)) e
    exact hn (in_block ⟨ht, by rw [h5]; exact (D.ext i).1.2.2.1.mapsTo h4⟩)

/-- **The winding is the same for all pairs in one block.** -/
theorem con (i : ℕ) {b c b' c' : ℝ} (mb : b ∈ range (tm A z)) (mc : c ∈ range (tm A z)) (mb' : b' ∈ range (tm A z)) (mc' : c' ∈ range (tm A z))
    (hb : A.firstIn (C i) < b) (hbc : b < c) (hc : c < A.lastIn (C i)) (hb' : A.firstIn (C i) < b') (hbc' : b' < c') (hc' : c' < A.lastIn (C i)) :
    Mq (crv A) b c = Mq (crv A) b' c' := by
  have F := D.cell i
  have hp := shape_pth D.shape
  obtain ⟨Q, Qc, Q1, Q2⟩ := F.lift hp.cont
  obtain ⟨h1, h2, h3, Θ, Θc, hm, hI, k3, k4, k5⟩ := D.clock i
  have hr : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have g1 : ch f i 1 = toRound (f i pole) := by unfold ch; rw [← N5_3Fin.toRound_pole, N5_3Fin.ofRound_toRound N1_1.pole_mem_closure_half]
  have es : Q (A.firstIn (C i)) = 1 := Q2 _ ⟨le_rfl, h2.le⟩ 1 hr (by rw [g1]; exact congrArg toRound (D.ends i).1.symm)
  have el : Q (A.lastIn (C i)) = 1 := Q2 _ ⟨h2.le, le_rfl⟩ 1 hr (by rw [g1]; exact congrArg toRound (D.ends i).2.symm)
  have hroot : ∀ t ∈ Ioo (A.firstIn (C i)) (A.lastIn (C i)), Q t ≠ 1 := fun t ht e => by
    have e1 := (Q1 t ⟨ht.1.le, ht.2.le⟩).2
    rw [e, g1] at e1
    exact D.root_only ht (N5_3Fin.injOn_toRound (D.map_cl i N1_1.pole_mem_closure_half) (run_cl D.tr (F.sub01 ⟨ht.1.le, ht.2.le⟩)) e1).symm
  have Bk : Blk (crv A) (ch f i) Q (A.firstIn (C i)) (A.lastIn (C i)) := {
    pth := hp
    s0 := h1
    l1 := h3
    gc := F.gc
    inj := F.gi.mono ball_subset_closedBall
    sep := fun w hw h => by
      obtain ⟨w', hw', e⟩ := h
      rw [← F.gi (ball_subset_closedBall hw') hw e]; exact hw'
    one := fun w hw => N5_3Fin.norm_toRound (D.map_cl i (N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hw)))
    Qc := Qc
    Q1 := fun t ht => mem_closedBall_zero_iff.1 (Q1 t ht).1
    lift := fun t ht => (Q1 t ht).2.symm
    off := fun t ht h => by
      by_contra hn
      obtain ⟨w, hw, e⟩ := h
      exact F.off t ht hn w hw e.symm
    ns := by rw [es, norm_one]
    nl := by rw [el, norm_one]
    rs := fun t ht => by rw [es]; exact hroot t ht
    rl := fun t ht => by rw [el]; exact hroot t ht }
  refine Bk.const (S := range (tm A z)) (fun t ht => D.dense.2 (F.sub01 ⟨ht.1.le, ht.2.le⟩)) ?_ ?_ mb mc mb' mc' hb hbc hc hb' hbc' hc'
  · rintro _ ⟨j, rfl⟩ ht
    refine ⟨D.reg j, ?_⟩
    have hj : C i = C j := by
      have h6 := D.mem_block j
      rcases D.dis i j with h | h | h
      · exact h
      · linarith [ht.1, ht.2]
      · linarith [ht.1, ht.2]
    obtain ⟨w, hw, e⟩ := D.mem_ball (i := i) (p := pt (z j)) (by rw [hj]; exact D.mem j)
    rw [Q2 _ ⟨ht.1.le, ht.2.le⟩ w (ball_subset_closedBall hw) (by rw [e, ← D.at_seed j]; rfl)]
    exact mem_ball_zero_iff.1 hw
  · intro x y x' y' hx hyx hy g
    have a1 : Icc x y ⊆ Ioo (A.firstIn (C i)) (A.lastIn (C i)) := fun t ht => ⟨hx.trans_le ht.1, by linarith [ht.2, g.hcd]⟩
    have a2 : Icc x' y' ⊆ Ioo (A.firstIn (C i)) (A.lastIn (C i)) := fun t ht => ⟨by linarith [ht.1, g.hab], ht.2.trans_lt hy⟩
    have b1 : ∀ t ∈ Icc x y, t ∈ Icc (A.firstIn (C i)) (A.lastIn (C i)) := fun t ht => Ioo_subset_Icc_self (a1 ht)
    have b2 : ∀ t ∈ Icc x' y', t ∈ Icc (A.firstIn (C i)) (A.lastIn (C i)) := fun t ht => Ioo_subset_Icc_self (a2 ht)
    have key : ∀ t ∈ Icc (A.firstIn (C i)) (A.lastIn (C i)), qx (crv A) t = ch f i (crv (B i) (Θ t)) := fun t ht => by
      rw [qx_mid (F.sub01 ht)]
      show toRound (A.run t) = toRound (f i (ofRound (toRound ((B i).run (Θ t)))))
      rw [N5_3Fin.ofRound_toRound (run_cl (D.rt i).tr.le (hI t)), k5 t ht]
    obtain ⟨g', e'⟩ := gd_congr g (P' := ch f i ∘ fun t => crv (B i) (Θ t)) (Q' := ch f i ∘ fun t => crv (B i) (Θ t))
      (fun t ht => (key t (b1 t ht)).symm) fun t ht => (key t (b2 t ht)).symm
    have mB : ∀ t, crv (B i) (Θ t) ∈ closedBall (0 : ℂ) 1 := fun t => mem_closedBall_zero_iff.2 (crv_disc (D.rt i).tr.le (hI t))
    have cB : Continuous fun t => crv (B i) (Θ t) := (crv_cont (D.rt i).tr.le).comp_continuous Θc hI
    have back : ∀ {u v : ℝ}, crv (B i) (Θ u) = crv (B i) (Θ v) → (ch f i ∘ fun t => crv (B i) (Θ t)) u = (ch f i ∘ fun t => crv (B i) (Θ t)) v :=
      fun e => congrArg (ch f i) e
    have g2 : Gd (fun t => crv (B i) (Θ t)) x y (fun t => crv (B i) (Θ t)) x' y' := ⟨g.hab, g.hcd, cB.continuousOn, cB.continuousOn,
      fun t ht e => g'.p0 t ht (back e), fun t ht e => g'.p1 t ht (back e), fun t ht e => g'.q0 t ht (back e), fun t ht e => g'.q1 t ht (back e)⟩
    obtain ⟨k, -, hk⟩ := pair_odd (convex_closedBall (0 : ℂ) 1) (c := 0) (δ := 1) subset_rfl one_pos F.gc F.gi
    rw [← e', hk _ _ _ _ _ _ g2 (fun t _ => mB t) fun t _ => mB t]
    have hmc : MonotoneOn Θ (Icc (A.firstIn (C i)) (A.lastIn (C i))) := hm.monotoneOn
    have g3 : Gd (crv (B i)) (Θ x) (Θ y) (crv (B i)) (Θ x') (Θ y') := by
      have cr := crv_cont (D.rt i).tr.le
      have lft : ∀ {u v : ℝ}, u ≤ v → ∀ r ∈ Icc (Θ u) (Θ v), ∃ t ∈ Icc u v, Θ t = r := fun huv r hr => by
        obtain ⟨t, ht, e⟩ := intermediate_value_Icc huv Θc.continuousOn hr; exact ⟨t, ht, e⟩
      have mx := b1 x (left_mem_Icc.2 g.hab)
      have my := b1 y (right_mem_Icc.2 g.hab)
      have mx' := b2 x' (left_mem_Icc.2 g.hcd)
      have my' := b2 y' (right_mem_Icc.2 g.hcd)
      refine ⟨hmc mx my g.hab, hmc mx' my' g.hcd, cr.mono (Icc_subset_Icc (hI x).1 (hI y).2), cr.mono (Icc_subset_Icc (hI x').1 (hI y').2),
        fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := lft g.hcd r hr; exact g2.p0 t ht
      · obtain ⟨t, ht, rfl⟩ := lft g.hcd r hr; exact g2.p1 t ht
      · obtain ⟨t, ht, rfl⟩ := lft g.hab r hr; exact g2.q0 t ht
      · obtain ⟨t, ht, rfl⟩ := lft g.hab r hr; exact g2.q1 t ht
    have e2 := (box_mono (S := Icc (A.firstIn (C i)) (A.lastIn (C i))) Θc.continuousOn hmc g.hab g.hcd b1 b2 g3).2
    have h7 := hm ⟨le_rfl, h2.le⟩ (b1 x (left_mem_Icc.2 g.hab)) (a1 (left_mem_Icc.2 g.hab)).1
    have h8 := hm (b2 y' (right_mem_Icc.2 g.hcd)) ⟨h2.le, le_rfl⟩ (a2 (right_mem_Icc.2 g.hcd)).2
    rw [k3] at h7; rw [k4] at h8
    have e3 := (D.rt i).nin _ _ _ _ h7 (hmc (b1 y (right_mem_Icc.2 g.hab)) (b2 x' (left_mem_Icc.2 g.hcd)) hyx) h8 g3
    rw [e2, e3]; simp

end Cd
end IGBlueprint.Lib.N68_4Fin
