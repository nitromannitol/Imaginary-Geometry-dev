import IGBlueprint.Lib.N57_2FinIs
import IGBlueprint.Lib.N57_2FinUni

/-!
# Node 57.2: the banks of the lifted path

`Stp r T r' v' Z'`: the path `r'` is the path `r` after the time `T`, with the target `v'`, and `Z'` are its banks. `Stp.bk`: they give the banks of `r`
after each separating time which is later than `T`. `band`: if there are such times `T` and separating times arbitrarily close to zero, then the
lift of `r` has banks. `Stp.same`: after a separating time they are the images of the banks `Z'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N23_1Fin

local notation "I" => unitInterval

/-- A path after a time, with its banks. -/
structure Stp (r : Radial) (T : ℝ≥0) (r' : Radial) (v' : ℂ) (Z' : BankPair) : Prop where
  later : Later r r' T
  whole : Whole r'
  gen : AllGen r'.W
  start : r'.W 0 = 2 * v'.arg
  mem : v' ∈ H
  occ : Z'.occupiedAt v' (liftC r')

/-- The banks after the time `κ' t` in the chart of the time `T`. -/
def Bk (r : Radial) (T : ℝ≥0) (r' : Radial) (Z' : BankPair) (a : ℝ) : BankPair := (Tb Z' (liftC r') a).projected (Ph r.W T)

variable {r r' : Radial} {T t : ℝ≥0} {v' : ℂ} {Z' Z : BankPair} {κ κ' : ℝ≥0 → ℝ}

theorem Stp.is (S : Stp r T r' v' Z') : Is Z' (liftC r') := ⟨S.occ.1.1, S.occ.1.2.2.1, S.occ.1.2.2.2⟩

/-- **The banks after a separating time.** -/
theorem Stp.bk (hA : AllGen r.W) (S : Stp r T r' v' Z') (k : Kap r κ) (k' : Kap r' κ') (ht : 0 < t) (hc : Rcut r (T + t)) :
    let B := Tb Z' (liftC r') (κ' t)
    Is (Bk r T r' Z' (κ' t)) ((liftC r).part (κ (T + t)) 1) ∧ (Bk r T r' Z' (κ' t)).disks = (fun C => C.image (Ph r.W T)) '' B.disks ∧
      (Bk r T r' Z' (κ' t)).closed = Ph r.W T '' B.closed ∧ Emb (Ph r.W T) B B.disks := by
  intro B
  have hcut := k'.cut_later hA S.gen S.later S.whole ht hc
  have h1 := (S.is.tb hcut).1
  rw [k.shift hA S.gen S.later k' S.whole t]
  refine h1.map hA ?_ fun w hw hw0 => k'.free hA S.gen S.later S.whole ht hc hw hw0
  rw [N1_1J.part_finish]; exact lift_end S.gen S.whole

/-- A cut in the clock of a part. -/
theorem cut_part {X d : Curve} {a a' : ℝ} {τ : ℝ → ℝ} (hc : Cut X.run a) (hτ : Rest X d a' 1 τ) (hlt : a' < a) :
    Cut d.run (τ a) ∧ d.part (τ a) 1 = X.part a 1 ∧ d.run (τ a) = X.run a := by
  have ha : a ∈ Icc a' 1 := ⟨hlt.le, hc.1.2.le⟩
  refine ⟨⟨⟨?_, ?_⟩, fun x hx y hy e => ?_⟩, ?_, hτ.run a ha⟩
  · rw [← hτ.zero]; exact hτ.mono hτ.memA ha hlt
  · rw [← hτ.one]; exact hτ.mono ha hτ.memB hc.1.2
  · obtain ⟨u, hu, rfl⟩ := hτ.surj ⟨hx.1, hx.2.trans (hτ.mem ha).2⟩
    obtain ⟨v, hv, rfl⟩ := hτ.surj ⟨(hτ.mem ha).1.trans hy.1, hy.2⟩
    rw [hτ.run u hu, hτ.run v hv] at e
    obtain ⟨e1, e2⟩ := hc.2 u ⟨(hτ.sub hu).1, (hτ.le_iff hu ha).1 hx.2⟩ v ⟨(hτ.le_iff ha hv).1 hy.1, hv.2⟩ e
    exact ⟨by rw [e1], by rw [e2]⟩
  · have h2 := hτ.part ha hτ.memB ha.2
    rwa [hτ.one] at h2

/-- **The banks after two cuts.** -/
theorem two_cuts {X : Curve} {B B' : BankPair} {a a' : ℝ} (hc : Cut X.run a) (hc' : Cut X.run a') (hlt : a' < a)
    (h : Is B (X.part a 1)) (h' : Is B' (X.part a' 1)) :
    (∀ s, ∃ b ∈ Ioo (0:ℝ) 1, B s = (B' s).part 0 b) ∧ ∀ s, ∀ w ∈ (B' s).trace, w ∉ (B s).trace → w ∈ X.run '' Icc 0 a := by
  obtain ⟨τ, hτ⟩ := exists_rest (cut_move hc') (cutI hc') ⟨zero_le_one, le_rfl⟩ hc'.1.2
  obtain ⟨h1, h2, h3⟩ := cut_part hc hτ hlt
  have ha : a ∈ Icc a' 1 := ⟨hlt.le, hc.1.2.le⟩
  have h4 := (h'.tb h1).1
  rw [h2] at h4
  have e := h.uniq h4
  have hP := pre_of_ordered h'.ord
  have hm := bank_through hP h1
  have hE := ends_of h'.ord
  have tr := trunc_tb hE h1 hm
  refine ⟨fun s => ⟨(B' s).firstTime {(X.part a' 1).run (τ a)}, ⟨(fmem _ _).1.lt_of_ne fun e1 => ?_, (fmem _ _).2.lt_of_ne fun e1 => ?_⟩, by rw [e]; rfl⟩, fun s w hw hn => ?_⟩
  · have h5 := first_run (hm s)
    rw [← e1] at h5
    have h6 : (X.part a' 1).run 1 = (X.part a' 1).run (τ a) := (hP.walk s).2.1.symm.trans h5
    exact h1.1.2.ne' (h1.2 _ ⟨h1.1.1.le, le_rfl⟩ 1 ⟨h1.1.2.le, le_rfl⟩ h6.symm).2
  · have h5 := first_run (hm s)
    rw [e1] at h5
    have h6 : (X.part a' 1).run 0 = (X.part a' 1).run (τ a) := (hP.walk s).2.2.symm.trans h5
    exact h1.1.1.ne (h1.2 0 ⟨le_rfl, h1.1.1.le⟩ _ ⟨le_rfl, h1.1.2.le⟩ h6).1
  · rw [e, trunc_iff hP tr hw] at hn
    have hwX := (hP.back s).1 hw
    have h5 := first_run hwX
    obtain ⟨u, hu, e2⟩ := hτ.surj (fmem (X.part a' 1) w)
    rw [← e2, hτ.run u hu] at h5
    refine ⟨u, ⟨(hτ.sub hu).1, ?_⟩, h5⟩
    rw [← e2] at hn
    exact ((hτ.le_iff hu ha).1 (not_le.1 hn).le)

/-- **The banks exist**, if they exist after arbitrarily early cuts. -/
theorem union_band {X : Curve} (hX : X.start = pole) (hl : X.times X.start = {0}) {a : ℕ → ℝ} (ha : StrictAnti a) (h0 : Tendsto a atTop (𝓝 0))
    (hc : ∀ k, Cut X.run (a k)) (hB : ∀ k, ∃ B, Is B (X.part (a k) 1)) : ∃ Z, Is Z X := by
  choose B hB using hB
  have step := fun k => two_cuts (hc k) (hc (k+1)) (ha (Nat.lt_succ_self k)) (hB k) (hB (k+1))
  have hsub : ∀ k s, (B k s).trace ⊆ X.run '' Icc (a k) 1 := fun k s w hw => by
    have h1 := ((pre_of_ordered (hB k).ord).back s).1 hw
    rwa [N15_1.trace_part X (hc k).1.1.le (hc k).1.2.le le_rfl] at h1
  have hun : ∀ s, ∃ Y : Curve, Y.Simple ∧ Y.start = (B 0 s).start ∧ Y.finish = pole ∧
      ∀ k, ∃ τ ∈ Ioo (0:ℝ) 1, Y.part 0 τ = B k s ∧ Y.run τ = (B k s).finish := fun s => by
    choose b hb hb' using fun k => (step k).1 s
    refine union_curve (B := fun k => B k s) (b := b) (fun k => ((hB k).ord.1 s).1) hb hb' (fun k hp => ?_) fun O hO => ?_
    · obtain ⟨u, hu, e⟩ := hsub k s hp
      have h1 : u ∈ X.times X.start := ⟨⟨(hc k).1.1.le.trans hu.1, hu.2⟩, e.trans hX.symm⟩
      rw [hl] at h1
      rw [mem_singleton_iff.1 h1] at hu
      exact absurd hu.1 (not_le.2 (hc k).1.1)
    · have h1 : X.run ⁻¹' O ∈ 𝓝 (0:ℝ) := (N17_2Window.continuous_run X).continuousAt (by rw [show X.run 0 = pole from hX]; exact hO)
      obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
      obtain ⟨K, hK⟩ := (h0.eventually_lt_const hδ).exists
      refine ⟨K, fun k hk w hw hn => ?_⟩
      rcases hk.eq_or_lt with rfl | hlt
      · exact absurd hw hn
      obtain ⟨u, hu, rfl⟩ := (two_cuts (hc K) (hc k) (ha hlt) (hB K) (hB k)).2 s w hw hn
      exact hb (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans_lt hK)
  choose Z hZ1 hZ2 hZ3 hZ4 using hun
  have hfin : ∀ k, (X.part (a k) 1).finish = X.finish ∧ (X.part (a k) 1).start = X.run (a k) := fun k => by
    obtain ⟨τ, hτ⟩ := exists_rest (cut_move (hc k)) (cutI (hc k)) ⟨zero_le_one, le_rfl⟩ (hc k).1.2
    exact ⟨hτ.finish, hτ.start⟩
  have hE : Ends Z X := ⟨fun s => ⟨hZ1 s, by rw [hZ2, ((hB 0).ord.1 s).2.1, (hfin 0).1], by rw [hZ3, hX]⟩, hl⟩
  have hTb : ∀ k, Tb Z X (a k) = B k ∧ ∀ s, X.run (a k) ∈ (Z s).trace := fun k => by
    have key : ∀ s, X.run (a k) ∈ (Z s).trace ∧ (Z s).part 0 ((Z s).firstTime {X.run (a k)}) = B k s := fun s => by
      obtain ⟨τ, hτ, e1, e2⟩ := hZ4 s k
      have e3 : (Z s).run τ = X.run (a k) := by rw [e2, ((hB k).ord.1 s).2.2, (hfin k).2]
      have hτ' : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
      exact ⟨⟨τ, hτ', e3⟩, by rw [← e3, N15_1.firstTime_run (hZ1 s) hτ', e1]⟩
    exact ⟨funext fun s => (key s).2, fun s => (key s).1⟩
  have hF : ∀ k, Fine Z X (a k) := fun k => by
    obtain ⟨e, hm⟩ := hTb k
    refine ⟨⟨hc k, hm, ?_⟩, ?_, ?_, ?_⟩ <;> rw [e]
    exacts [pre_of_ordered (hB k).ord, (hB k).ord, (hB k).sub, (hB k).disk]
  obtain ⟨h1, h2, -, h3⟩ := glue_ordered hE hX fun ε hε => by
    obtain ⟨k, hk⟩ := (h0.eventually_lt_const hε).exists
    exact ⟨a k, hk, hF k⟩
  exact ⟨Z, h1, h2, h3⟩

/-- **The banks of the lifted path.** -/
theorem band (hw : Whole r) (hA : AllGen r.W) (hc : ∀ ε > 0, ∃ t < ε, Rcut r t)
    (hS : ∀ ε > 0, ∃ T < ε, ∃ r' v' Z', Stp r T r' v' Z') : ∃ Z, Is Z (liftC r) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  -- a decreasing sequence of separating times
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t : ℕ → ℝ≥0, StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧ ∀ n, Rcut r (t n) := by
    have hg : IsGLB {t | Rcut r t} 0 := ⟨fun t ht => bot_le, fun b hb => by
      by_contra hn
      obtain ⟨t, h1, h2⟩ := hc b (not_le.1 hn)
      exact absurd (hb h2) (not_le.2 h1)⟩
    obtain ⟨t₀, -, h0⟩ := hc 1 one_pos
    obtain ⟨u, h1, -, h2, h3⟩ := hg.exists_seq_strictAnti_tendsto_of_notMem (fun h => lt_irrefl _ h.1) ⟨t₀, h0⟩
    exact ⟨u, h1, h2, h3⟩
  have hstart : (liftC r).start = pole := by
    have h1 := k.run 0
    rw [k.zero, lc_zero hA, wp_zero] at h1; exact h1
  refine union_band hstart (k.leave hA hw hc) (a := fun n => κ (t n)) (fun m n h => k.mono (ht1 h)) ?_ (fun n => k.cut hA hw (ht3 n)) fun n => ?_
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, hu⟩ := k.surj (min ε (1/2)) ⟨(lt_min hε (by norm_num)).le, (min_le_right _ _).trans_lt (by norm_num)⟩
    have hu0 : 0 < u := by
      rw [← k.mono.lt_iff_lt, k.zero, hu]; exact lt_min hε (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht2.eventually_lt_const hu0)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : κ (t n) < min ε (1/2) := hu ▸ k.mono (hN n hn)
    have h2 : 0 ≤ κ (t n) := by rw [← k.zero]; exact k.mono.monotone bot_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; exact h1.trans_le (min_le_left _ _)
  · obtain ⟨T, hT, r', v', Z', S⟩ := hS (t n) (ht3 n).1
    obtain ⟨κ', k'⟩ := exists_kap S.whole S.gen
    have e : T + (t n - T) = t n := add_tsub_cancel_of_le hT.le
    have h1 := (S.bk hA k k' (t := t n - T) (tsub_pos_of_lt hT) (by rw [e]; exact ht3 n)).1
    rw [e] at h1
    exact ⟨_, h1⟩

/-- **After a separating time the banks are the images of the later banks.** -/
theorem Stp.same (hw : Whole r) (hA : AllGen r.W) (S : Stp r T r' v' Z') (hZ : Is Z (liftC r)) (k : Kap r κ) (k' : Kap r' κ') (ht : 0 < t)
    (hc : Rcut r (T + t)) : Tb Z (liftC r) (κ (T + t)) = Bk r T r' Z' (κ' t) :=
  (hZ.tb (k.cut hA hw hc)).1.uniq (S.bk hA k k' ht hc).1

end IGBlueprint.Lib.N57_2Fin
