import IGBlueprint.Lib.N46_3FinJnt
import IGBlueprint.Lib.N46_3FinVis
import IGBlueprint.Lib.N46_3FinGdXScl
import IGBlueprint.Lib.N46_2FinMeaF
import IGBlueprint.Lib.N46_2FinSiD
import IGBlueprint.Lib.N40_2RepDefs

/-!
# Node 46.3, `GoodStep`: the time, the domain and the pair of a visit are measurable

`Mz`: measurable versions of the event, the time, the lift, the domain and the pair of the visit to one label; `exists_mz`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i j : ℕ}

/-- The time is at most `q`, read at rational times. -/
def Lq (G : WPField p.r × ℝ → ℂ) (w : ℂ) (q : ℝ) (g : WPField p.r) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, ∃ r : ℚ, -(N : ℝ) ≤ r ∧ (r : ℝ) ≤ q + 1 / ((m : ℝ) + 1) ∧ dist (Complex.exp (G (g, r))) w < 1 / ((m : ℝ) + 1)

theorem lq_meas {G : WPField p.r × ℝ → ℂ} (hG : Measurable G) (w : ℂ) (q : ℝ) : MeasurableSet {g | Lq G w q g} := by
  have e : {g | Lq G w q g} = ⋃ N : ℕ, ⋂ m : ℕ, ⋃ r : ℚ, {g | -(N : ℝ) ≤ r ∧ (r : ℝ) ≤ q + 1 / ((m : ℝ) + 1) ∧ dist (Complex.exp (G (g, r))) w < 1 / ((m : ℝ) + 1)} := by
    ext g; simp only [mem_iUnion, mem_iInter]; rfl
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun r => ?_
  have h1 : Measurable fun g : WPField p.r => dist (Complex.exp (G (g, r))) w :=
    (Complex.measurable_exp.comp (hG.comp (measurable_id.prodMk measurable_const))).dist measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (h1 measurableSet_Iio))

theorem lq_iff {g : WPField p.r} (h : Geo K p z g) {G : WPField p.r × ℝ → ℂ} (hG : ∀ t, (strp K p g).liftAt t = G (g, t)) (q : ℝ) :
    Lq G (z i) q g ↔ g ∈ act K p z i ∧ tm K p z i g ≤ q := by
  have he : ∀ t, Complex.exp (G (g, t)) = eta K p g t := fun t => by rw [← hG, h.eta_exp]
  constructor
  · rintro ⟨N, hN⟩
    choose r h1 h2 h3 using hN
    have hb : ∀ m, (r m : ℝ) ∈ Icc (-(N : ℝ)) (q + 1) := fun m => ⟨h1 m, (h2 m).trans (by
      have : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith)⟩
    obtain ⟨s, -, φ, hφ, hs⟩ := isCompact_Icc.tendsto_subseq hb
    have h0 : Tendsto (fun m : ℕ => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h4 : eta K p g s = z i := by
      have h5 : Tendsto (fun m => eta K p g (r (φ m))) atTop (𝓝 (eta K p g s)) := (h.eta_cont.tendsto s).comp hs
      have h6 : Tendsto (fun m => eta K p g (r (φ m))) atTop (𝓝 (z i)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [← he]; exact (h3 (φ m)).le) h0
      exact tendsto_nhds_unique h5 h6
    have h7 : s ≤ q := by
      have := le_of_tendsto_of_tendsto' hs (h0.const_add q) fun m => h2 (φ m)
      rwa [add_zero] at this
    exact ⟨h.least h4, (tm_le (h.least h4) h4).trans h7⟩
  · rintro ⟨ha, hq⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (-tm K p z i g)
    refine ⟨N, fun m => ?_⟩
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (h.eta_cont.continuousAt (x := tm K p z i g)) _ hm
    obtain ⟨r, h2, h3⟩ := exists_rat_btwn (show tm K p z i g < tm K p z i g + min δ (1 / ((m : ℝ) + 1)) by linarith [lt_min hδ hm])
    have h4 := min_le_left δ (1 / ((m : ℝ) + 1))
    have h5 := min_le_right δ (1 / ((m : ℝ) + 1))
    refine ⟨r, by linarith, by linarith, ?_⟩
    have h6 := h1 (x := (r : ℝ)) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [he]; rwa [show eta K p g (tm K p z i g) = z i from hit ha] at h6

theorem act_iff {g : WPField p.r} {G : WPField p.r × ℝ → ℂ} (h : ∀ q, Lq G (z i) q g ↔ g ∈ act K p z i ∧ tm K p z i g ≤ q) :
    g ∈ act K p z i ↔ ∃ n : ℕ, Lq G (z i) n g := by
  refine ⟨fun ha => ?_, fun ⟨n, hn⟩ => ((h n).1 hn).1⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (tm K p z i g)
  exact ⟨n, (h n).2 ⟨ha, hn⟩⟩

/-- Measurable versions at the visit to one label. -/
structure Mz (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) where
  A : Set (WPField p.r)
  T : WPField p.r → ℝ
  L : WPField p.r → ℂ
  U : WPField p.r → Window
  P : WPField p.r → RegularPair
  mA : MeasurableSet A
  mT : Measurable T
  mL : Measurable L
  mU : Measurable U
  mP : Measurable P
  eA : ∀ᵐ g ∂wpField p.r, g ∈ act K p z i ↔ g ∈ A
  eq : ∀ᵐ g ∂wpField p.r, g ∈ act K p z i → tm K p z i g = T g ∧ (strp K p g).liftAt (tm K p z i g) = L g ∧ dom K p z i g = U g ∧ pr K p z i g = P g

theorem act_null (M : Mz K p z i) : NullMeasurableSet (act K p z i) (wpField p.r) :=
  M.mA.nullMeasurableSet.congr (M.eA.mono fun _ h => (propext h).symm)

theorem exists_mz (hp : p.good) (hq : p.q < 4) (hg : ∀ᵐ g ∂wpField p.r, Geo K p z g) (M : Mbl K p) (i : ℕ) : Nonempty (Mz K p z i) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨G, mG, hG⟩ := joint_cont M.lift (hg.mono fun g h => h.lift_cont)
  obtain ⟨W, mW, hW⟩ := joint_win M.U (hg.mono fun g h => region_right h.valid h.clk)
  let A : Set (WPField p.r) := {g | ∃ n : ℕ, Lq G (z i) n g}
  have mA : MeasurableSet A := by
    have e : A = ⋃ n : ℕ, {g | Lq G (z i) n g} := by ext g; simp only [mem_iUnion]; rfl
    rw [e]; exact MeasurableSet.iUnion fun n => lq_meas mG _ _
  let T : WPField p.r → EReal := fun g => ⨅ q : ℚ, if Lq G (z i) q g then ((q : ℝ) : EReal) else ⊤
  have mT : Measurable T := Measurable.iInf fun q => Measurable.ite (lq_meas mG _ _) measurable_const measurable_const
  have eT : ∀ g, (∀ q, Lq G (z i) q g ↔ g ∈ act K p z i ∧ tm K p z i g ≤ q) → g ∈ act K p z i → T g = (tm K p z i g : EReal) := fun g h ha => by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt fun c hc => ?_
      obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
      refine (iInf_le _ q).trans_lt ?_
      rw [ite_eq_left ((h q).2 ⟨ha, (EReal.coe_lt_coe_iff.1 h1).le⟩)]; exact h2
    · split_ifs with h1
      · exact EReal.coe_le_coe_iff.2 ((h q).1 h1).2
      · exact le_top
  let t : WPField p.r → ℝ := fun g => (T g).toReal
  have mt : Measurable t := measurable_ereal_toReal.comp mT
  let L : WPField p.r → ℂ := fun g => G (g, t g)
  have mL : Measurable L := mG.comp (measurable_id.prodMk mt)
  let s : WPField p.r → ℤ := fun g => ⌊((Complex.log (z i) - L g).im / fullTurn + 1/2 : ℝ)⌋
  have ms : Measurable s := (((Complex.measurable_im.comp (measurable_const.sub mL)).div_const _).add_const _).floor
  have hP := fun n : ℤ => (measStep p hp hq (Complex.log (z i)) n).1
  refine ⟨⟨A, t, L, fun g => W (g, t g), fun g => (hP (s g)).mk _ g, mA, mt, mL, mW.comp (measurable_id.prodMk mt),
    meas_at (fun n => (hP n).measurable_mk) ms, ?_, ?_⟩⟩
  · filter_upwards [hg, hG] with g h1 h2 using act_iff (lq_iff h1 h2)
  · filter_upwards [hg, hG, hW, ae_all_iff.2 fun n => (hP n).ae_eq_mk] with g h1 h2 h3 h4 ha
    have e1 : tm K p z i g = t g := by show _ = (T g).toReal; rw [eT g (lq_iff h1 h2) ha, EReal.toReal_coe]
    have e2 : (strp K p g).liftAt (tm K p z i g) = L g := by rw [h2, e1]
    refine ⟨e1, e2, by show (chn K p g).U _ = _; rw [e1]; exact h3 _, ?_⟩
    have e3 : sec K p z i g = s g := by unfold sec; rw [e2]
    unfold pr
    rw [e3]; exact h4 (s g)

end IGBlueprint.Lib.N46_3Fin
