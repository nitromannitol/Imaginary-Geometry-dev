import IGBlueprint.Lib.N47_2FinWalHer

/-!
# Node 47.2, the two walks: from one even instruction to the next

`Here.leap`: if the next piece of the first paper agrees with the next strand of the outward walk, the two walks agree at
the next even instruction, or both have ended with the same set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE
open InteractingSLE.Exist InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW1WalkExit InteractingSLE.Theorem14.GW1WalkFinish
  InteractingSLE.Theorem14.GW1Bookkeep InteractingSLE.Theorem14.GW1WalkChain
open IGBlueprint.Lib.N47_2FinTip (Cht Agree DrivesQ)

variable {k : ℝ} {b : Steps} {s : Side} {θ : ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} {h : HField} {o j n : ℕ}

theorem ow_succ (n : ℕ) : ow k b s θ h (n + 1) = (ow k b s θ h n).step k [foreverTurn θ s] := atStage_succ n

/-- A piece of zero duration has only the current point. -/
theorem pts_zero {c : Outward} {ch : Chart} {A : Set ℂ} {p : ℝ} {e : (ℝ≥0 → ℝ) × ℝ≥0∞} (hc : At k b s h c ch A p)
    (hg : Geo c.state.chart c.state.past) (hr : GW1P.PieceRegular e.1 (min ⊤ e.2)) (he : e.2 = 0) : ptsW ch e ⊆ A := by
  rintro z ⟨t, ht, hl⟩
  have h0 : t = 0 := by
    rw [he, min_eq_right le_top] at ht
    simpa using ht
  subst h0
  obtain ⟨hU, hU0⟩ := hr.continuous_stoppedReal
  have hU0' : stopDrv ⊤ e 0 = 0 := hU0
  have hH : ∀ᶠ y : ℝ in 𝓝[>] 0, (y : ℂ) * Complex.I ∈ IGBlueprint.H := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  have h1 : Tendsto (fun y : ℝ => pt ((y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝[closure half] (pt 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp ?_, ?_⟩
    · have h2 : Continuous fun y : ℝ => ((y : ℂ) * Complex.I) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [hH] with y hy
      exact subset_closure ⟨_, hy, rfl⟩
  have h3 := (hg.cont (pt 0) (N14_1.mem_closure_half_of_im (by simp))).tendsto.comp h1
  have h4 : pt z = c.state.chart (pt 0) := by
    refine tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto z).comp hl) (h3.congr' ?_)
    filter_upwards [hH] with y hy
    have h5 := QuantumZipper.Thm18Asm.G1Pkg.fwdMapInv_zero_time (W := stopDrv ⊤ e) hU hy
    show c.state.chart (pt _) = pt (ch.2.1 (QuantumZipper.fwdMapInv (stopDrv ⊤ e) ((0 : ℝ≥0) : ℝ) _))
    rw [NNReal.coe_zero, h5, hU0', hc.cht.map _ hy]
    simp
  rw [← hc.set]
  show pt z ∈ c.state.past.trace
  rw [h4, hg.tip]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The driver of a strand up to its lifetime. -/
theorem whole_of {e : (ℝ≥0 → ℝ) × ℝ≥0∞} {a : Stage} {w : Word} (hq : DrivesQ e a) (hr : Reg w a) (hl : 0 < a.life)
    (hp : GW1P.PieceRegular e.1 (min ⊤ e.2)) : Whole e a := by
  refine ⟨hq.1, fun t ht => hq.drives hr.fr.1 hl ht (hp.2.1.mono fun r hr => ?_), hp⟩
  show (r : ℝ≥0∞) ≤ min ⊤ e.2
  rw [min_eq_right le_top, hq.1]
  exact (ENNReal.coe_le_coe.2 hr).trans ht

/-- The record of a whole piece. -/
theorem datum_whole {e : (ℝ≥0 → ℝ) × ℝ≥0∞} {a : Stage} (hd : Whole e a) :
    readRec (retOf ⊤ e) = datum (cutStage a a.life, a.life) := by
  unfold datum retOf
  congr 1
  refine Prod.ext (funext fun r => ?_) (Prod.ext ?_ ?_)
  · show e.1 (min (r : ℝ≥0∞) (min ⊤ e.2)).toNNReal = (cutStage a a.life).W (min (r : ℝ≥0∞) a.life).toNNReal
    rw [min_eq_right le_top, hd.life]
    have h1 : (((min (r : ℝ≥0∞) a.life).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact min_le_right _ _
    rw [hd.eq _ h1]
    unfold cutStage
    split_ifs with h2
    · rfl
    · show _ = a.W (min a.life.toNNReal _)
      have h3 : (min (r : ℝ≥0∞) a.life).toNNReal ≤ a.life.toNNReal :=
        ENNReal.coe_le_coe.1 (by rw [ENNReal.coe_toNNReal h2]; exact h1)
      exact congrArg a.W (min_eq_right h3).symm
  · show min ⊤ e.2 = a.life
    rw [min_eq_right le_top, hd.life]
  · show decide (e.2 ≤ ⊤) = true
    exact decide_eq_true le_top

/-- The records of the instructions `2j` and `2j+1`. -/
theorem ret_succ {l l' : List (Stage × ℝ≥0∞)}
    (hret : ∀ i < 2 * j, readRec ((St1 k b s θ D (2 * j)).2.2.1 i) = dec o l i)
    (h1 : ∀ i < 2 * j, dec o l' i = dec o l i) (h2 : readRec ((St1 k b s θ D (2 * j + 1)).2.2.1 (2 * j)) = dec o l' (2 * j)) :
    ∀ i < 2 * (j + 1), readRec ((St1 k b s θ D (2 * (j + 1))).2.2.1 i) = dec o l' i := by
  intro i hi
  have e1 : (St1 k b s θ D (2 * (j + 1))).2.2.1 i = (St1 k b s θ D (i + 1)).2.2.1 i := retained_run_of_lt _ D hi
  rw [e1]
  rcases lt_trichotomy i (2 * j) with h3 | h3 | h3
  · rw [h1 i h3, ← hret i h3]
    exact congrArg readRec (retained_run_of_lt _ D h3).symm
  · rw [h3]; exact h2
  · have h4 : i = 2 * j + 1 := by omega
    subst h4
    rw [dec_odd]
    have h5 : (St1 k b s θ D (2 * j + 1 + 1)).2.2.2.1 (2 * j + 1) = none := by
      by_contra hn
      have := (GW1W.even_of_launches_walk hn).1
      omega
    exact congrArg readRec ((retained_run_succ_self _ D (2 * j + 1)).trans (ite_eq_left h5))

/-- **The continuation.** -/
theorem merge (hk : flowing k) (hb : b.valid) (hD : Data k b s θ D) (hp : Path k b [foreverTurn θ s] h) (hj : j ≤ J b)
    (hl : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j))) (hf : (D (2 * j)).2 ≠ ⊤) {m : ℕ}
    (hat : At k b s h (ow k b s θ h m) (stChart (St1 k b s θ D (2 * j + 1)))
      (statePhysicalSet 0 (St1 k b s θ D (2 * j + 1))) (stPt (St1 k b s θ D (2 * j + 1))))
    (hlen : (acts (ow k b s θ h m).log).length = j + 1 - o)
    (hret : ∀ i < 2 * (j + 1), readRec ((St1 k b s θ D (2 * (j + 1))).2.2.1 i) = dec o (acts (ow k b s θ h m).log) i)
    (hnum : m = cnt b s (St1 k b s θ D) j + if ((St1 k b s θ D (2 * j + 1)).2.2.1 (2 * j)).2.1 = 0 then 0 else 1) :
    (∃ n, Here k b s θ D h o (j + 1) n) ∨ Over k b s θ D h o (j + 1) := by
  obtain ⟨-, -, hnd, hO, hbad⟩ := hD.fin hk.1 hb hj hl hf
  have hA : stAngle (St1 k b s θ D (2 * j + 1)) = θ := by rw [(Data.launch hj hl).1]; exact angle_launch _ _ _ _
  have hC := cont_cases hk.1 hO hA
  rw [← Data.cont hj] at hC
  have hR := At.round hk hb hp _ m _ _ _ rfl hat hbad
  rcases hC with ⟨a1, a2, a3⟩ | ⟨q, a1, a2, a3, a4, a5, a6, a7, a8⟩ <;>
    rcases hR with ⟨c1, n, c2, c3, c4⟩ | ⟨r, c1, c2, c3, c4, c5, c6, c7⟩
  · right
    refine ⟨a2, n, c2, c3.trans a3.symm, ?_⟩
    have c4' : acts (ow k b s θ h n).log = acts (ow k b s θ h m).log := c4
    rw [c4', hlen]
  · exact absurd (a1 r c1 c2) (not_le.2 c3)
  · exact absurd (c1 q a1 a2) (not_le.2 a3)
  · left
    have hqr : r = q := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h3 => hne (mul_left_cancel₀ (N7_3Fin.sign_ne s) h3) : s.sign * r ≠ s.sign * q) with h3 | h3
      · exact absurd (a4 r c1 c2 h3) (not_le.2 c3)
      · exact absurd (c4 q a1 a2 h3) (not_le.2 a3)
    subst hqr
    have c7' : acts (ow k b s θ h (m + jumps b s (stPt (St1 k b s θ D (2 * j + 1))) r)).log =
      acts (ow k b s θ h m).log := c7
    refine ⟨m + jumps b s (stPt (St1 k b s θ D (2 * j + 1))) r, ?_, ?_, ?_, fun _ => c6, ?_, ?_⟩
    · rcases hD.even hk.1 hb (j := j + 1) (by omega) with h3 | h3
      · exfalso
        exact a8 h3
      · exact h3.1
    · rw [a5, a6, a7]
      exact c5
    · rw [c7', hlen]
    · rw [c7']; exact hret
    · show _ = cnt b s (St1 k b s θ D) j + _ + _
      rw [a5, ← hnum]

/-- **From one even instruction to the next.** -/
theorem Here.leap (hk : flowing k) (hb : b.valid) (hD : Data k b s θ D) (hp : Path k b [foreverTurn θ s] h)
    (hj : j ≤ J b) (hH : Here k b s θ D h o j n)
    (ho : (o = 0 ∧ ((ow k b s θ h 0).state.turn k θ).ready) ∨ (o = 1 ∧ ¬ ((ow k b s θ h 0).state.turn k θ).ready))
    (hag : Agree k (D (2 * j)) ((ow k b s θ h n).state.turn k θ) (shift (ow k b s θ h n).state.h (θ * chi k))) :
    (∃ n, Here k b s θ D h o (j + 1) n) ∨ Over k b s θ D h o (j + 1) := by
  have hreg := hD.regular hj hH.rdy
  have hret := Data.ret hj hH.rdy
  have h21 : ((St1 k b s θ D (2 * j + 1)).2.2.1 (2 * j)).2.1 = (D (2 * j)).2 := by
    rw [hret]
    exact min_eq_right le_top
  have hidx : [foreverTurn θ s][(ow k b s θ h n).index]? = some (foreverTurn θ s) := by rw [hH.pos.idx]; rfl
  by_cases hv : ((ow k b s θ h n).state.turn k θ).ready
  · have hoj : o ≤ j := by
      rcases ho with ⟨h1, -⟩ | ⟨h1, h2⟩
      · omega
      · rcases Nat.eq_zero_or_pos j with h3 | h3
        · exfalso
          have h4 := hH.num
          rw [h3] at h4
          rw [h4] at hv
          exact h2 hv
        · omega
    have hg : Good k ((ow k b s θ h n).state.turn k θ) ((ow k b s θ h n).state.strand k θ) :=
      hp.launch n _ hidx ⟨hH.pos.live, hv⟩
    have hW : Whole (D (2 * j)) ((ow k b s θ h n).state.strand k θ) := whole_of (hag.1 hv).1 hg.ok.reg hg.ok.pos hreg
    have hne : ((St1 k b s θ D (2 * j + 1)).2.2.1 (2 * j)).2.1 ≠ 0 := by
      rw [h21, hW.life]; exact hg.ok.pos.ne'
    rcases eq_or_ne ((ow k b s θ h n).state.strand k θ).life ⊤ with ht | ht
    · right
      obtain ⟨c1, c2, c3⟩ := hH.pos.flow_top hk (hp.st n) hv hg hW ht
      rw [← ow_succ] at c1 c2 c3
      have h3 := Data.top hj hH.rdy (hW.life.trans ht)
      have h4 : St1 k b s θ D (2 * (j + 1)) = St1 k b s θ D (2 * j + 1) := done_run_succ _ D h3
      refine ⟨by rw [h4]; exact h3, n + 1, c1, ?_, ?_⟩
      · rw [h4, Data.set hj hH.rdy]
        exact c2
      · rw [c3, List.length_append, hH.len]
        simp only [List.length_singleton]
        omega
    · have hT : ((ow k b s θ h n).state.strand k θ).life = ((ow k b s θ h n).state.strand k θ).life.toNNReal :=
        (ENNReal.coe_toNNReal ht).symm
      have hf : (D (2 * j)).2 ≠ ⊤ := by rw [hW.life]; exact ht
      obtain ⟨hF, hch, -, -, -⟩ := hD.fin hk.1 hb hj hH.rdy hf
      rw [hch, Data.set hj hH.rdy] at hF
      obtain ⟨c1, c2⟩ := hH.pos.flow_fin hk (hp.st n) (by rw [← ow_succ]; exact hp.st (n + 1)) hv hg hW hT hF
      rw [← ow_succ] at c1 c2
      rw [← hch, ← Data.set hj hH.rdy] at c1
      refine merge hk hb hD hp hj hH.rdy hf c1 ?_ ?_ ?_
      · rw [c2, List.length_append, hH.len]
        simp only [List.length_singleton]
        omega
      · refine ret_succ hH.ret (fun i hi => ?_) ?_
        · rw [c2]; exact dec_append hH.len hi
        · rw [c2, dec_last hH.len hoj, hret, datum_whole hW, ← hT]
      · rw [ite_eq_right hne, hH.num]
  · have hj0 : j = 0 := by
      by_contra h1
      exact hv (hH.turn (Nat.pos_of_ne_zero h1))
    subst hj0
    have ho1 : o = 1 := by
      rcases ho with ⟨-, h1⟩ | ⟨h1, -⟩
      · exfalso
        rw [hH.num] at hv
        exact hv h1
      · exact h1
    have h0 : (D (2 * 0)).2 = 0 := hag.2 hv
    have hf : (D (2 * 0)).2 ≠ ⊤ := by rw [h0]; exact ENNReal.zero_ne_top
    obtain ⟨hF, hch, -, -, -⟩ := hD.fin hk.1 hb hj hH.rdy hf
    obtain ⟨hfit, -⟩ := (hp.st n).live hH.pos.live
    have hset : statePhysicalSet 0 (St1 k b s θ D (2 * 0 + 1)) = statePhysicalSet 0 (St1 k b s θ D (2 * 0)) := by
      rw [Data.set hj hH.rdy, union_eq_left]
      exact pts_zero hH.pos hfit.geo hreg h0
    have hl0 : acts (ow k b s θ h n).log = [] := List.eq_nil_of_length_eq_zero (by rw [hH.len]; exact Nat.zero_sub o)
    refine merge (m := n) hk hb hD hp hj hH.rdy hf ?_ ?_ ?_ ?_
    · refine at_front hfit.geo hH.pos.live hH.pos.idx ?_ ?_ hF fun y hy x hx _ => hH.pos.mks y hy x hx
      · rw [hch]; exact cht_zero hH.pos.cht hreg h0
      · rw [hset]; exact hH.pos.set
    · rw [hl0, ho1]; rfl
    · refine ret_succ hH.ret (fun i hi => rfl) ?_
      rw [hret, hl0, ho1]
      unfold dec retOf
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), h0]
      congr 1
      refine Prod.ext (funext fun r => ?_) (Prod.ext ?_ ?_)
      · show (D (2 * 0)).1 (min (r : ℝ≥0∞) (min ⊤ 0)).toNNReal = 0
        simpa using hreg.1
      · exact min_eq_right le_top
      · show decide ((0 : ℝ≥0∞) ≤ ⊤) = true
        exact decide_eq_true le_top
    · rw [ite_eq_left (by rw [h21]; exact h0), hH.num]
      rfl

end IGBlueprint.Lib.N47_2Fin.Wal
