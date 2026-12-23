import IGBlueprint.Lib.N72_4FinUseEst
import IGBlueprint.Lib.N72_4FinUseRst
import IGBlueprint.Lib.N59_1FinTrkFre
import InteractingSLE.Spec.Sec5.Aux61CptJump

/-!
# Node 72.4, the restarts: the start, and the restarts at the landings
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Carrier Sample later)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N63_6Fin (hd)

/-- What is used of the stage of a sample. -/
structure Dat (k h h' : ℝ) (U S : Set Sample) (X : Stage) (G : HField) (θ : ℝ≥0 → ℝ) : Prop where
  mark : N65_1Fin.MarkSet k U
  sub : S ⊆ U
  cln : ∀ p ∈ S, p.1.legal → Cln p.1 p.2.1
  hh : -2 < h
  hh' : -2 < h'
  good : Good k h h' S X G
  life : X.life = ⊤
  clk : Th X θ

namespace Dat

variable {k h h' : ℝ} {U S : Set Sample} {X : Stage} {G : HField} {θ : ℝ≥0 → ℝ} (D : Dat k h h' U S X G θ)
include D

theorem reg : Reg (.adjacent h h') X := (N62_8Fin.core_facts D.good.core).2.1

theorem lt (s : ℝ≥0) : (s : ℝ≥0∞) < X.life := by rw [D.life]; exact ENNReal.coe_lt_top

theorem small {t κ : ℝ} (ht : t < 1) {T : ℝ≥0} (hT : θ T = t) (hs : (X.path.part 0 t).trace ⊆ pt '' ball 0 κ) : ∀ s ≤ T, ‖X.η s‖ ≤ κ := by
  intro s hs'
  have h1 : pt (X.η s) ∈ (X.path.part 0 t).trace := by
    rw [N15_1.trace_part _ le_rfl (hT ▸ D.clk.nonneg T) ht.le, ← hT, D.clk.run_image]
    exact ⟨s, ⟨zero_le, hs'⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := hs h1
  rw [← OnePoint.coe_injective e]; exact (mem_ball_zero_iff.1 hy).le

/-! ### The start -/

theorem start {z Q : ℝ} {f : Fld (hb z Q)} (hQ : 0 < Q)
    (hf : restrictField (N6_3Nest.semiCap Q).inside G = coordField (N6_3Nest.semiCap Q).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : (X.path.part 0 t).trace ⊆ pt '' ball 0 (Q/1000)) :
    Rg k S f (.adjacent h h') ((X.path.part 0 t).map (translate (z : ℂ))) fun _ _ _ _ => True := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show Q/2 < Q by linarith)
  have hr : (0:ℝ) < r := by linarith
  have H := piece (z := z) D.mark D.sub (fun p hp hl => (D.cln p hp hl).1) D.hh D.hh' le_rfl le_rfl hr (past_id k G) (D.sub D.good.zero.1) (D.good.zero.2 r hr)
    (fun y _ hy => hy.trans hr2) hf ht (by
      rw [← N15_1.trace_part _ le_rfl ht.1.le ht.2.le]
      exact hs.trans (image_mono (ball_subset_ball (by linarith))))
  rw [nw_zero hr] at H
  have e : (X.path.part 0 t).map id = X.path.part 0 t := N62_7Fin.ofFun_run _
  rw [e] at H
  exact H.mono le_rfl fun _ _ _ _ _ => trivial

/-! ### Landings -/

theorem land_facts {s : ℝ≥0} (hb : LandsNeg X.path (θ s)) : 0 < s ∧ NewRecord X .left s ∧ (X.η s).re < 0 ∧ X.η s = ((X.η s).re : ℂ) ∧
    ∃ u, u < s ∧ ∀ r ∈ Ioo u s, X.η r ∈ H := by
  obtain ⟨⟨y, hy, e⟩, a, ha, hup⟩ := hb
  rw [D.clk.run] at e
  have e' : X.η s = (y : ℂ) := OnePoint.coe_injective e
  have hre : (X.η s).re = y := by rw [e', Complex.ofReal_re]
  obtain ⟨u, rfl⟩ := D.clk.surj a ⟨ha.1, ha.2.trans (D.clk.lt s)⟩
  have hus := D.clk.mono.lt_iff_lt.1 ha.2
  refine ⟨zero_le.trans_lt hus, N59_1Fin.new_record D.reg (D.lt s).le (x := y) (by simpa [Side.ray, Side.sign] using hy) e', by rw [hre]; exact hy, by rw [hre]; exact e', u, hus, fun r hr => ?_⟩
  have h1 := hup (θ r) ⟨D.clk.mono hr.1, D.clk.mono hr.2⟩
  rw [D.clk.run] at h1
  exact N59_2Fin.mem_half.1 h1

theorem land_end {s : ℝ≥0} (hb : LandsNeg X.path (θ s)) : ∃ v, X.landingEnd (.adjacent h h') .left v s := by
  obtain ⟨h0, h1, h2, h3, u, hu, h4⟩ := D.land_facts hb
  refine ⟨_, D.lt s, h1, ?_, rfl, u, hu, fun r hr => (h4 r hr).ne'⟩
  rw [← tw_zero, tw_marks]
  rintro (h | h | h) <;> exact h2.ne h

theorem land_gen {s : ℝ≥0} {v : ℝ} (ht : X.landingEnd (.adjacent h h') .left v s) : N62_4.futureStage X s ∈ N4_6Gen.Gen := by
  obtain ⟨t0, tl, j, hj⟩ := N4_6BoundaryFamily.exists_landing_stop_index D.reg.gen ht
  have hc : N62_4.landingCode (j.1:ℝ).toNNReal j.2 X = s := (N62_4.landingCode_eq D.reg.cont _ _).trans hj
  have := D.good.land.2 j
  simp only [hc] at this
  exact (this t0 tl).1

theorem left_zero {s : ℝ≥0} (h1 : NewRecord X .left s) (h2 : (X.η s).re < 0) : X.V .left 0 s = X.W s :=
  tip_left D.reg (D.lt s) h1 ⟨0, by simp [Word.adjacent]⟩ h2.le

/-- The distance of the tip and the mark on the right. -/
theorem right_pos {s : ℝ≥0} (h2 : (X.η s).re < 0) : 0 < X.V .right 0 s - X.W s := by
  have h1 : X.W s ≤ X.V .right 0 s := by
    have e := (N62_8Fin.force_real D.reg.fr.1 D.reg.tr (D.lt s)).1 ⟨0, by simp [Word.adjacent]⟩
    have e' : X.V .right 0 s = _ := e
    rw [e']
    have := InteractingSLE.Sec5.Aux61Cpt.le_rightImg_zero (w := X.toDrive.realDriver) (drv_c D.reg) s.coe_nonneg
    rwa [N4_1Chain.realDriver_coe] at this
  refine sub_pos.2 (lt_of_le_of_ne h1 fun e => ?_)
  have := ((tip_marks D.reg (D.lt s)).2 ⟨0, by simp [Word.adjacent]⟩ e.symm).2
  exact absurd h2 (not_lt.2 this)

theorem cont_v (i : Side) : Continuous fun s => X.V i 0 s - X.W s := (D.reg.fr.2.1 i 0).sub D.reg.fr.1

/-- **The restarts near a contact.** -/
theorem land {z Q : ℝ} {f : Fld (hb z Q)} (hQ : 0 < Q)
    (hf : restrictField (N6_3Nest.semiCap Q).inside G = coordField (N6_3Nest.semiCap Q).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hc : ∃ y < (0:ℝ), X.path.run t = realPt y) (hs : (X.path.part 0 t).trace ⊆ pt '' ball 0 (Q/1000)) :
    ∃ η > 0, t + η < 1 ∧ ∀ b ∈ Ioc (t-η) t, LandsNeg X.path b →
      Rg k S f (.adjacent h 0) ((X.path.part b (t+η)).map (translate (z : ℂ))) fun _ _ _ _ => True := by
  obtain ⟨T, rfl⟩ := D.clk.surj t ⟨ht.1.le, ht.2⟩
  have hsm := D.small ht.2 rfl hs
  obtain ⟨y, hy, e⟩ := hc
  rw [D.clk.run] at e
  have e' : X.η T = (y : ℂ) := OnePoint.coe_injective e
  have hβ := D.right_pos (s := T) (by rw [e', Complex.ofReal_re]; exact hy)
  set β : ℝ≥0 → ℝ := fun s => X.V .right 0 s - X.W s with hβd
  obtain ⟨r, hr, hr1⟩ := exists_rat_btwn (show (0:ℝ) < min (Q/2) (β T) from lt_min (by linarith) hβ)
  have hrQ := hr1.trans_le (min_le_left _ _)
  have hrβ := hr1.trans_le (min_le_right _ _)
  set m : ℝ := r/40 with hm
  have hm0 : 0 < m := by positivity
  have T0 : 0 < T := by rw [← D.clk.mono.lt_iff_lt, D.clk.zero]; exact ht.1
  have hev : ∀ᶠ s in 𝓝 T, (r : ℝ) < β s ∧ |X.W s - X.W T| < m ∧ |(s:ℝ) - T| < m^2 := by
    refine ((D.cont_v .right).tendsto T |>.eventually (lt_mem_nhds hrβ)).and ((D.reg.fr.1.tendsto T |>.eventually (ball_mem_nhds _ hm0)).and ?_)
    exact NNReal.continuous_coe.tendsto T |>.eventually (ball_mem_nhds _ (by positivity))
  obtain ⟨l, hl, hl1⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, T0⟩
  obtain ⟨u, hu, hu1⟩ := exists_Ico_subset_of_mem_nhds hev ⟨T + 1, lt_add_one T⟩
  obtain ⟨u', hu', hu''⟩ := exists_between hu
  have near : ∀ s, l < s → s ≤ u' → (r : ℝ) < β s ∧ |X.W s - X.W T| < m ∧ |(s:ℝ) - T| < m^2 := fun s a b => by
    rcases le_total s T with c | c
    · exact hl1 ⟨a, c⟩
    · exact hu1 ⟨c, b.trans_lt hu''⟩
  refine ⟨min (θ T - θ l) (θ u' - θ T), lt_min (sub_pos.2 (D.clk.mono hl)) (sub_pos.2 (D.clk.mono hu')), ?_, fun b hb hld => ?_⟩
  · have := min_le_right (θ T - θ l) (θ u' - θ T); linarith [D.clk.lt u']
  have η0 : 0 < min (θ T - θ l) (θ u' - θ T) := lt_min (sub_pos.2 (D.clk.mono hl)) (sub_pos.2 (D.clk.mono hu'))
  have η1 := min_le_left (θ T - θ l) (θ u' - θ T)
  have η2 := min_le_right (θ T - θ l) (θ u' - θ T)
  set η := min (θ T - θ l) (θ u' - θ T)
  have b0 : 0 ≤ b := by obtain ⟨-, a, ha, -⟩ := hld; exact ha.1.trans ha.2.le
  obtain ⟨s, rfl⟩ := D.clk.surj b ⟨b0, hb.2.trans_lt ht.2⟩
  obtain ⟨T', hT'⟩ := D.clk.surj (θ T + η) ⟨by linarith [ht.1], by linarith [D.clk.lt u']⟩
  have ls : l < s := D.clk.mono.lt_iff_lt.1 (by linarith [hb.1])
  have sT : s ≤ T := D.clk.mono.le_iff_le.1 hb.2
  have TT : T < T' := D.clk.mono.lt_iff_lt.1 (by rw [hT']; linarith)
  have Tu : T' ≤ u' := D.clk.mono.le_iff_le.1 (by rw [hT']; linarith)
  have su : s ≤ u' := sT.trans hu'.le
  obtain ⟨s0, n1, n2, -, -⟩ := D.land_facts hld
  obtain ⟨v, hv⟩ := D.land_end hld
  have hmem := N62_4.restartCarrier_landing D.good.land hv
  have hrd := D.mark.car.2.1 _ (D.sub hmem)
  obtain ⟨R, hbr⟩ := later_ok D.reg (D.land_gen hv) hrd.1 s0 (D.lt s)
  have e1 : X.reword (.adjacent h h') s = tw h h' 0 (β s) := by rw [reword_tw, D.left_zero n1 n2, sub_self]
  have hL := D.good.landL _ _ _ hv r hr _ _ e1 (by linarith)
  have hβs := (near s ls su).1
  have e2 : s + (T' - s) = T' := add_tsub_cancel_of_le (sT.trans TT.le)
  have H := go (z := z) D.mark D.sub D.cln D.hh D.hh' D.reg D.life D.clk R hbr hmem le_rfl (hr.trans hβs).le hr hL
    (fun y hy hy1 => by
      have := unzip_le D.reg (D.lt T) (by positivity : 0 < Q/1000) hsm sT hy
      linarith) hf (u := T' - s) (tsub_pos_of_lt (sT.trans_lt TT)) (fun p hp => by
      have h3 := later_small R (m := 2*m) (u := T' - s) (D.lt _) (fun p hp => ?_) ?_ hp
      · refine h3.trans_lt ?_; rw [hm]; linarith
      · have h4 := (near (s + p) (ls.trans_le le_self_add) ((add_le_add_right hp s).trans (e2.le.trans Tu))).2.1
        have h5 := (near s ls su).2.1
        rw [abs_lt] at h4 h5
        exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
      · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [NNReal.coe_sub (sT.trans TT.le)]
        have h4 := abs_lt.1 (near T' (hl.trans TT) Tu).2.2
        have h5 := abs_lt.1 (near s ls su).2.2
        nlinarith [h4.2, h5.1])
  rw [nw_left hβs.le, e2, hT'] at H
  exact H.mono le_rfl fun _ _ _ _ _ => trivial

end Dat

end IGBlueprint.Lib.N72_4Fin.Use
