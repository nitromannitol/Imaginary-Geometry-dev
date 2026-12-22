import IGBlueprint.Lib.N7_4FinBC
import IGBlueprint.Lib.N7_4FinBD
import IGBlueprint.Lib.N37_3Kill
import IGBlueprint.Lib.N42_1FinSkel

/-!
# Node 7.4: a stage before its end, on the real line

`Slt d w a T`: the stage `a` of the word `w` at a time `T` before its end, if the piece up to `T` misses the
ray `d`. `Slt.val`: the image of the launch point. `Slt.cases`: a real point is sent to the piece, or it is the
image of a real point that is still visible. `Slt.hts`: the heights of the moved word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_4Fin (Al img)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Drv loc sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj)

variable {d : Side} {w : Word} {a : Stage} {T : ℝ≥0}

/-! ### A stage stopped before its end -/

/-- The stage stopped at `T`. -/
theorem stop_reg (hF : N7_3Fin.Facts w a) (hp : N8_2Fin.Pre a) (hT : (T : ℝ≥0∞) < a.life) :
    N42_1Fin.Reg w (RootData.stopped a T) := by
  refine ⟨N37_3Kl.frozen_stopped hF.frozen T, N37_3Kl.generated_stopped hF.gen hp.cont hT.le, ?_, ?_, ?_⟩
  · show a.W (min T 0) = 0
    rw [min_eq_right zero_le]; exact hF.zero
  · intro t ht
    have ht' : t < T := ENNReal.coe_lt_coe.1 ht
    obtain ⟨h1, h2⟩ := hF.trans t ((ENNReal.coe_lt_coe.2 ht').trans hT)
    have h3 : (RootData.stopped a T).toDrive.stopW t = a.toDrive.stopW t := by
      funext u
      show a.W (min T (min t u)) = a.W (min t u)
      rw [min_eq_right ((min_le_left _ _).trans ht'.le)]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨v, hv, he⟩ := h1 i
      refine ⟨v, by rw [h3]; exact hv, fun u hu => ?_⟩
      rw [← he hu]
      show a.V .left i (min T u) = a.V .left i u
      rw [min_eq_right (hu.2.trans ht'.le)]
    · obtain ⟨v, hv, he⟩ := h2 i
      refine ⟨v, by rw [h3]; exact hv, fun u hu => ?_⟩
      rw [← he hu]
      show a.V .right i (min T u) = a.V .right i u
      rw [min_eq_right (hu.2.trans ht'.le)]
  · intro u hu v hv h
    have hu' : u ≤ T := ENNReal.coe_le_coe.1 hu
    have hv' : v ≤ T := ENNReal.coe_le_coe.1 hv
    have h1 : a.η (min T u) = a.η (min T v) := h
    rw [min_eq_right hu', min_eq_right hv'] at h1
    exact hp.inj ((ENNReal.coe_le_coe.2 hu').trans_lt hT) ((ENNReal.coe_le_coe.2 hv').trans_lt hT) h1

theorem stop_drive (a : Stage) (T : ℝ≥0) :
    EqOn (RootData.stopped a T).toDrive.realDriver a.toDrive.realDriver (Icc (0 : ℝ) T) := fun r hr => by
  show a.W (min T r.toNNReal) = a.W r.toNNReal
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]

theorem stop_zip (hp : N8_2Fin.Pre a) (T : ℝ≥0) : (RootData.stopped a T).zipChart T = a.zipChart T := by
  refine N8_2Fin.zip_congr' ?_ hp.cont fun s hs => ?_
  · exact hp.cont.comp (continuous_const.min continuous_id)
  · show a.W (min T s) = a.W s
    rw [min_eq_right hs]

theorem al_congr {W W' : ℝ → ℝ} {t : ℝ} (h : EqOn W W' (Icc 0 t)) (x : ℝ) : Al W t x ↔ Al W' t x :=
  exists_congr fun u => InteractingSLE.Ito.isForwardSol_iff_of_eqOn h u

theorem img_congr {W W' : ℝ → ℝ} {t : ℝ} (h : EqOn W W' (Icc 0 t)) (x : ℝ) : img W t x = img W' t x := by
  unfold img
  rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn h]

/-- A stage at a time before its end, whose piece misses the ray `d`. -/
structure Slt (d : Side) (w : Word) (a : Stage) (T : ℝ≥0) : Prop where
  facts : N7_3Fin.Facts w a
  pre : N8_2Fin.Pre a
  ord : w.ordered
  pos : 0 < T
  lt : (T : ℝ≥0∞) < a.life
  off : Disjoint (a.segment T).trace d.physicalRay

theorem mem_ray {d : Side} {x : ℝ} : x ∈ d.ray ↔ 0 < d.sign * x := Iff.rfl

theorem ray_smul (d : Side) {x : ℝ} (hx : 0 < x) : d.sign * x ∈ d.ray := by
  rw [mem_ray, ← mul_assoc, sign_sq, one_mul]; exact hx

theorem ray_or_opp {x : ℝ} (hx : x ≠ 0) (d : Side) : 0 < d.sign * x ∨ 0 < d.opp.sign * x := by
  rw [sign_opp]
  rcases lt_trichotomy 0 (d.sign * x) with h | h | h
  · exact Or.inl h
  · exact absurd ((mul_eq_zero.1 h.symm).resolve_left (sign_ne d)) hx
  · right; linarith

namespace Slt

theorem reg (h : Slt d w a T) : N42_1Fin.Reg w (RootData.stopped a T) := stop_reg h.facts h.pre h.lt

theorem geo (h : Slt d w a T) : N42_1Fin.Geo (a.zipChart T) (a.segment T) := by
  have h1 := h.reg.geo h.pos (le_refl (T : ℝ≥0∞))
  rwa [stop_zip h.pre, N42_1Fin.segment_stopped] at h1

theorem gst (h : Slt d w a T) : a ∈ N10_6Fin.GSt := ⟨h.facts.gen, h.pre.cont, h.facts.zero⟩

theorem chart (h : Slt d w a T) : N7_3Fin.Pre (a.zipChart T) := by
  obtain ⟨h1, -, h2, -⟩ := N10_7Fin.zp_stage h.gst h.pos h.lt
  exact ⟨h1.cont, h1.injh, h2, h1.up, h1.diff⟩

theorem drv (h : Slt d w a T) : Drv a.toDrive.realDriver T :=
  ⟨h.pre.cont.comp continuous_real_toNNReal, by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact h.facts.zero, NNReal.coe_pos.2 h.pos⟩

theorem word (h : Slt d w a T) : a.reword w T = N7_3Fin.pushed w a.toDrive.realDriver T :=
  N8_2Fin.reword_lt h.facts h.lt

theorem hit (h : Slt d w a T) (y : ℝ) (hy : Al a.toDrive.realDriver T y) :
    a.zipChart T (realPt (img a.toDrive.realDriver T y)) = realPt y ∧ realPt y ∉ (a.segment T).trace := by
  obtain ⟨W, rfl, -, -, h2, h3, -⟩ := h.reg.alive h.pos (le_refl (T : ℝ≥0∞))
  have e := stop_drive a T
  rw [stop_zip h.pre, N42_1Fin.segment_stopped] at *
  have h4 := (al_congr e y).2 hy
  exact ⟨by rw [← img_congr e]; exact h3 y h4, h2 y h4⟩

/-- **The image of a real point.** -/
theorem cases (h : Slt d w a T) {σ : Side} {y : ℝ} (hy : 0 < σ.sign * y) :
    a.zipChart T (realPt y) ∈ (a.segment T).trace ∨ ∃ z, 0 < σ.sign * z ∧
      a.zipChart T (realPt y) = realPt z ∧ Al a.toDrive.realDriver T z ∧ img a.toDrive.realDriver T z = y ∧
        realPt z ∉ (a.segment T).trace := by
  obtain ⟨W, rfl, -, h1, h2, -, -⟩ := h.reg.alive h.pos (le_refl (T : ℝ≥0∞))
  have e := stop_drive a T
  rw [stop_zip h.pre, N42_1Fin.segment_stopped] at *
  rcases h1 σ y hy with h3 | ⟨z, hz, h3, h4, h5⟩
  · exact Or.inl h3
  · exact Or.inr ⟨z, hz, h3, (al_congr e z).1 h4, by rw [← img_congr e]; exact h5, h2 z h4⟩

/-- The ray `d` stays visible. -/
theorem al (h : Slt d w a T) {z : ℝ} (hz : 0 < d.sign * z) : Al a.toDrive.realDriver T z := by
  obtain ⟨b, hb, hbW, -, -, hbs, -⟩ := h.reg.exists_fine h.pos (le_refl (T : ℝ≥0∞))
  have h1 := N10_7Fin.alive_beyond hb.good (t := T) d (y := d.sign * z) hz (fun u hu x hx e => by
    refine disjoint_left.1 h.off (?_ : realPt (d.sign * x) ∈ _) ⟨_, ray_smul d (hz.trans_le hx), rfl⟩
    rw [← N42_1Fin.segment_stopped, ← hbs]
    exact (N10_7Fin.mem_seg hb.good.1).2 ⟨u, hu, congrArg pt e⟩)
  rw [← mul_assoc, sign_sq, one_mul] at h1
  have h2 : b.toDrive.realDriver = (RootData.stopped a T).toDrive.realDriver := by
    show (fun r : ℝ => b.W r.toNNReal) = fun r : ℝ => (RootData.stopped a T).W r.toNNReal
    rw [hbW]
  rw [h2] at h1
  exact (al_congr (stop_drive a T) z).1 h1

theorem tip_ne (h : Slt d w a T) : (a.segment T).finish ≠ pt 0 := by
  intro e
  rw [h.geo.tip.symm, ← h.facts.gen.1.1] at e
  have h1 : a.zipChart T (pt (a.η 0)) = pt (a.η T) := by
    rw [h.facts.gen.1.1]
    exact (N10_7Fin.zp_stage (a := a) ⟨h.facts.gen, h.pre.cont, h.facts.zero⟩ h.pos h.lt).2.1
  rw [h1] at e
  have h2 := h.pre.inj h.lt (zero_le.trans_lt h.lt : ((0 : ℝ≥0) : ℝ≥0∞) < a.life) (LiftedFuture.pt_injective e)
  exact h.pos.ne' h2

/-- **The image of the launch point.** -/
theorem val (h : Slt d w a T) {e : ℝ} (he : 0 ≤ d.sign * e) :
    a.zipChart T (realPt (mE d e a T)) = realPt e := by
  rcases he.lt_or_eq with h0 | h0
  · rw [mE, h.drv.loc_self h0 (h.al h0)]
    exact (h.hit e (h.al h0)).1
  · obtain rfl : e = 0 := (mul_eq_zero.1 h0.symm).resolve_left (sign_ne d)
    set E := mE d 0 a T with hE
    have h1 : ∀ n : ℕ, ∃ z, d.sign * 0 < d.sign * z ∧ Al a.toDrive.realDriver T z ∧
        img a.toDrive.realDriver T z = E + d.sign * (1 / ((n : ℝ) + 1)) := fun n => by
      refine h.drv.surj (by rw [mul_zero]) ?_
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [mul_add, ← mul_assoc, sign_sq, one_mul]
      exact lt_add_of_pos_right _ h2
    choose z hz1 hz2 hz3 using h1
    simp only [mul_zero] at hz1
    have ht : Tendsto (fun n : ℕ => E + d.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 E) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d.sign |>.const_add E
      rwa [mul_zero, add_zero] at this
    have h2 : Tendsto (fun n : ℕ => a.zipChart T (realPt (E + d.sign * (1 / ((n : ℝ) + 1))))) atTop
        (𝓝 (a.zipChart T (realPt E))) := by
      refine (h.chart.cont _ (realPt_mem E)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall fun n => realPt_mem _⟩)
      exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto E).comp ht
    have h3 : Tendsto z atTop (𝓝 0) := by
      have h4 : Tendsto (fun n => d.sign * z n) atTop (𝓝 0) := by
        refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n => hc.trans (hz1 n), fun c hc => ?_⟩
        have h5 : 0 < d.sign * (d.sign * c) := ray_smul d hc
        have h6 : d.sign * E < d.sign * img a.toDrive.realDriver T (d.sign * c) := by
          obtain ⟨y, hy1, hy2⟩ := exists_between (show (0 : ℝ) < d.sign * (d.sign * c) from h5)
          have hy0 : 0 < d.sign * (d.sign * y) := ray_smul d hy1
          refine lt_of_le_of_lt ((h.drv.order hy0 (h.al hy0) (m := 0) (fun e => ?_)).2 (by rw [mul_zero]; exact hy0))
            (h.drv.mono hy0 ?_ (h.al hy0) (h.al h5))
          · rw [← e, mul_zero] at hy0; exact lt_irrefl _ hy0
          · rw [← mul_assoc, sign_sq, one_mul]; exact hy2
        have h7 := (ht.const_mul d.sign).eventually (eventually_lt_nhds h6)
        filter_upwards [h7] with n hn
        rw [← hz3 n] at hn
        by_contra hc'
        rcases (not_lt.1 hc').lt_or_eq with h8 | h8
        · have := h.drv.mono h5 (by rw [← mul_assoc, sign_sq, one_mul]; exact h8) (h.al h5) (hz2 n)
          linarith
        · have : z n = d.sign * c := by rw [h8, ← mul_assoc, sign_sq, one_mul]
          rw [this] at hn
          exact lt_irrefl _ hn
      have := h4.const_mul d.sign
      simp only [← mul_assoc, sign_sq, one_mul, mul_zero] at this
      exact this
    refine tendsto_nhds_unique h2 ?_
    have h8 : (fun n : ℕ => a.zipChart T (realPt (E + d.sign * (1 / ((n : ℝ) + 1))))) = fun n => realPt (z n) :=
      funext fun n => by rw [← hz3 n]; exact (h.hit _ (hz2 n)).1
    rw [h8]
    exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0).comp h3

/-- The image of the launch point is on the ray. -/
theorem mE_pos (h : Slt d w a T) {e : ℝ} (he : 0 ≤ d.sign * e) : 0 < d.sign * mE d e a T := by
  have h0 : 0 < d.sign * mE d 0 a T := by
    have h1 : 0 ≤ d.sign * mE d 0 a T := by
      by_contra hc
      push Not at hc
      obtain ⟨z, h2, h3, h4⟩ := h.drv.surj (s := d) (m := 0) (y := 0) (by rw [mul_zero]) (by rw [mul_zero]; exact hc)
      have h5 := (h.hit z h3)
      rw [h4, realPt_zero, h.geo.tip] at h5
      exact h5.2 (h5.1 ▸ N7_3Fin.finish_mem _)
    refine lt_of_le_of_ne h1 fun e => h.tip_ne ?_
    have h2 := h.val (e := 0) (by rw [mul_zero])
    rw [(mul_eq_zero.1 e.symm).resolve_left (sign_ne d), realPt_zero, h.geo.tip] at h2
    exact h2
  rcases he.lt_or_eq with h1 | h1
  · refine h0.trans_le ?_
    have h2 := (h.drv.order h1 (h.al h1) (m := 0) fun e => by rw [← e, mul_zero] at h1; exact lt_irrefl _ h1).2
      (by rw [mul_zero]; exact h1)
    rw [← h.drv.loc_self h1 (h.al h1)] at h2
    exact h2
  · obtain rfl : e = 0 := (mul_eq_zero.1 h1.symm).resolve_left (sign_ne d)
    exact h0

/-- **Visible points keep their order with the launch point.** -/
theorem ord_iff (h : Slt d w a T) {e z : ℝ} (hz : 0 < d.sign * z)
    (hne : e ≠ z) : d.sign * mE d e a T ≤ d.sign * img a.toDrive.realDriver T z ↔ d.sign * e < d.sign * z :=
  h.drv.order hz (h.al hz) hne

/-- **The heights of the moved word.** -/
theorem hts (h : Slt d w a T) (k : ℝ) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, ∀ σ : Side, 0 < σ.sign * y →
    (a.zipChart T (realPt y) ∈ (a.segment T).trace → (a.reword w T).heights k y = σ.sign * lam k) ∧
    ∀ z, 0 < σ.sign * z → img a.toDrive.realDriver T z = y → Al a.toDrive.realDriver T z →
      (a.reword w T).heights k y = w.heights k z := by
  set W := a.toDrive.realDriver with hW
  have hr : a.reword w T = N7_3Fin.pushed w W T := h.word
  have hf : ∀ σ : Side, {x | ∃ m ∈ w.atSide σ, m.1 = x}.Finite := fun σ =>
    (w.atSide σ).finite_toSet.image Prod.fst
  let M : Set ℝ := {x | ∃ m ∈ w.atSide .left, m.1 = x} ∪ {x | ∃ m ∈ w.atSide .right, m.1 = x}
  have hM : M.Finite := (hf .left).union (hf .right)
  refine ⟨↑(N7_3Fin.locs w W T) ∪ img W T '' M, (Finset.finite_toSet _).union (hM.image _), fun y hy σ hσ => ?_⟩
  rw [mem_union, not_or] at hy
  refine ⟨fun hq => ?_, fun z hz he ha => ?_⟩
  · rw [hr]
    refine h.drv.heights_flank k σ w hσ (by simpa using hy.1) (fun m hm => N42_1Fin.ordered_side h.ord hm) ?_
    intro z _ ha he
    have h1 := h.hit z ha
    rw [← hW, he] at h1
    exact h1.2 (h1.1 ▸ hq)
  · rw [hr]
    refine h.drv.heights_alive k σ w hz ha he hσ (by simpa using hy.1) fun m hm e => hy.2 ⟨z, ?_, he⟩
    cases σ
    · exact Or.inl ⟨m, hm, e⟩
    · exact Or.inr ⟨m, hm, e⟩

end Slt

/-- Almost every stage which is clean at the visit of `F` satisfies `Slt`. -/
theorem ae_slt {k : ℝ} (hk : ordinary k) (hw : w.ready) {F : Set Sph} (hF : IsClosed F) (h0 : pt 0 ∉ F)
    (hc : ∀ᵐ a ∂stageLaw k w, Cl F d a) : ∀ᵐ a ∂stageLaw k w, Slt d w a (cT F a) := by
  filter_upwards [hc, N8_2Fin.ae_stage hk hw] with a h1 h2
  obtain ⟨h4, h5, h6, -⟩ := N10_6Fin.ES_spec (N4_6ClosedHit.closedHit_valid hF) h1.1
  refine ⟨h2, N8_2Fin.Pre.of_facts h2, hw.1, ?_, h4, h1.2⟩
  refine pos_iff_ne_zero.2 fun e => h0 ?_
  have h7 : (a.segment (cT F a)).finish ∈ F := by
    have h8 : a.segment (cT F a) = a.path.through F := h6
    rw [h8, Curve.through, N1_1J.part_finish]
    exact N4_6ClosedHit.first_hits hF h5
  obtain ⟨u, hu, e2⟩ := (N10_7Fin.mem_seg h2.gen).1 (N7_3Fin.finish_mem (a.segment (cT F a)))
  rw [e] at hu
  rw [← e2, le_antisymm hu zero_le, h2.gen.1.1] at h7
  exact h7

end IGBlueprint.Lib.N7_4Fin
