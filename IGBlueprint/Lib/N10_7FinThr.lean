import IGBlueprint.Lib.N10_7FinDie
import IGBlueprint.Lib.N10_5Close
import IGBlueprint.Lib.N10_6FinTv

/-!
# Node 10.7: a total weight of at most `-2` ends the chord

`ends_ae`: a chord with total weight at most `-2` on one side and a protected other side almost surely ends
before the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N10_5
open IGBlueprint.Lib.N2_6
open IGBlueprint.Lib.N9_3Fin (prob_chordal)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **The width for a killing right total**, whatever the lifetime. The argument of node 10.5. -/
theorem width_all {k : ℝ} {l r : List ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hr : r.sum ≤ -2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
    ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      e.law {ω | ∃ t : ℝ, 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) b t up ∧
          N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) (-b) t um ∧
          R * b / 2 < up t - um t} ≤ ENNReal.ofReal (C * R ^ (-c)) := by
  set A := (r.map abs).sum with hA
  have hA0 : 0 ≤ A := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  set c := k / (16 * (2 + A)) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨(2 + A) * 4 ^ c + 8 ^ c, c, by positivity, hc,
    fun w hwl hrd hp b R hb hsite hR2 e X hX => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨-, ⟨F, B, hPm, hE⟩, -⟩ := hX
  have := hPm
  by_cases hR8 : R < 8
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (8 : ℝ) ^ (-c) ≤ R ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos hR0 hR8.le (by linarith)
    have h2 : (8 : ℝ) ^ c * 8 ^ (-c) = 1 := by
      rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
    have h3 : 0 ≤ (2 + A) * 4 ^ c * R ^ (-c) := by positivity
    have h4 : 0 < (8 : ℝ) ^ c := by positivity
    nlinarith
  push Not at hR8
  have hc' : ∑ i, w.ρR i ≤ -2 := by rw [sum_ρR hwl]; exact hr
  have hnR : 0 < w.right.length := by
    by_contra h0
    have hs : ∑ i, w.ρR i = 0 := Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    linarith
  set iP : Fin w.right.length := ⟨w.right.length - 1, by omega⟩ with hiPdef
  have hiP : ∀ j : Fin w.right.length, j ≤ iP := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt j.isLt)
  have hxb : w.xR iP ≤ b := hsite _ ⟨w.ρR iP, List.mem_iff_get.2 ⟨iP, rfl⟩⟩
  have hN0 : 0 < w.xR iP := by
    refine lt_of_le_of_ne (hrd.1.2.2.2 iP) fun h0 => hrd.2 (Or.inr ?_)
    have hall : ∀ i, w.xR i = 0 := fun i =>
      le_antisymm ((hrd.1.2.2.1 (hiP i)).trans h0.symm.le) (hrd.1.2.2.2 i)
    beta_reduce
    rw [Finset.filter_true_of_mem fun i _ => hall i]
    exact hc'
  have hsumA : ∑ i, |w.ρR i| = A := sum_abs_ρR hwl
  have hq4 : k / 2 - 2 ≤ 0 := by linarith
  have hfin : ENNReal.ofReal ((2 + ∑ i, |w.ρR i|) * (4 / R) ^ ewF k w.ρR) ≤
      ENNReal.ofReal (((2 + A) * 4 ^ c + 8 ^ c) * R ^ (-c)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have he : ewF k w.ρR = c := by rw [ewF, hsumA]
    rw [hsumA, he, Real.div_rpow (by norm_num) hR0.le, Real.rpow_neg hR0.le, div_eq_mul_inv]
    have h1 : 0 ≤ (8 : ℝ) ^ c * (R ^ c)⁻¹ := by positivity
    have e : ((2 + A) * 4 ^ c + 8 ^ c) * (R ^ c)⁻¹ =
        (2 + A) * (4 ^ c * (R ^ c)⁻¹) + 8 ^ c * (R ^ c)⁻¹ := by ring
    rw [e]
    linarith
  by_cases hneg : ∀ j, w.xL j < 0
  · obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hE.2.2.2.2
    have := OnGood.isProbabilityMeasure_onG hG hPG
    have hEG := OnGood.evolution_onG hG hPG hE
    obtain ⟨V, hE'⟩ := N2_5.seedLeftEvery N2_5.seedNoDefect k hk w.xL w.xR w.ρL w.ρR hrd.1 hneg
      (OnGood.onG e.law G) (OnGood.filt F G) _ _ _ _ _ hEG (fun y => hGp y.1 y.2)
    set S := seedProc k w (fun y : G => X y.1) (fun t y => B t y.1) V with hS
    have hE2 : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR
        (OnGood.onG e.law G) (OnGood.filt F G) S.W S.VL S.VR S.B S.ζ := hE'
    have exL : S.xL = (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) := rfl
    have eρL : S.ρL = (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) := rfl
    have hxL0 : ∀ j, S.xL j ≤ 0 := fun j => by
      rw [exL]
      induction j using Fin.cases with
      | zero => simp
      | succ j => simpa using hrd.1.2.1 j
    have hord' : InteractingSLE.IsOrderedForceWord S.xL S.xR := by
      refine ⟨fun a b hab => ?_, hxL0, hrd.1.2.2.1, hrd.1.2.2.2⟩
      induction b using Fin.cases with
      | zero =>
        have : a = 0 := le_antisymm hab (Fin.zero_le _)
        rw [this]
      | succ j =>
        induction a using Fin.cases with
        | zero => rw [exL]; simpa using hrd.1.2.1 j
        | succ i => rw [exL]; simpa using hrd.1.1 (Fin.succ_le_succ_iff.1 hab)
    have hthr' : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR := by
      rintro (h | h)
      · have hs : ∑ j ∈ Finset.univ.filter (fun j => S.xL j = 0), S.ρL j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter, exL] at hj
          rw [eρL]
          induction j using Fin.cases with
          | zero => simp
          | succ j =>
            simp only [Fin.cons_succ] at hj
            linarith [hneg j, hj.2]
        linarith
      · exact hrd.2 (Or.inr h)
    have hEL : EffLeft S 0 := effLeft_of hord' (fun j => Fin.zero_le j) hq4 fun j => by
      have hc0 := hxL0 j
      rw [exL] at hc0 ⊢
      rw [eρL, sum_filter_cons _ _ hc0]
      exact protects_sum hrd.1 hp hc0
    have hT := tail_width S hE2 hord' hthr' hk hc' iP hiP 0 (fun j => Fin.zero_le j) rfl hN0
      hEL hb hxb hR8
    set Sset : Set e.space := {ω | ∃ t : ℝ, 0 ≤ t ∧
        ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) b t up ∧
          N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) (-b) t um ∧
          R * b / 2 < up t - um t} with hSset
    have hdiff : e.law (Sset \ G) = 0 :=
      measure_mono_null (fun ω hω => hω.2) (ae_iff.1 hPG)
    have hinter : e.law (Sset ∩ G) = OnGood.onG e.law G (Subtype.val ⁻¹' Sset) := by
      rw [OnGood.onG, (MeasurableEmbedding.subtype_coe hG).comap_apply,
        Subtype.image_preimage_coe, inter_comm]
    calc e.law Sset ≤ e.law (Sset ∩ G) + e.law (Sset \ G) := measure_le_inter_add_sdiff _ _ _
      _ = OnGood.onG e.law G (Subtype.val ⁻¹' Sset) := by rw [hdiff, add_zero, hinter]
      _ ≤ _ := measure_mono fun y hy => hy
      _ ≤ _ := hT
      _ ≤ _ := hfin
  · push Not at hneg
    obtain ⟨j0, hj0⟩ := hneg
    have hnL : 0 < w.left.length := Fin.pos j0
    set jM : Fin w.left.length := ⟨0, hnL⟩ with hjMdef
    have hjM : ∀ j, jM ≤ j := fun j => Fin.le_iff_val_le_val.2 (Nat.zero_le _)
    have hxM : w.xL jM = 0 := le_antisymm (hrd.1.2.1 jM) (hj0.trans (hrd.1.1 (hjM j0)))
    set S := runProc k w X B with hS
    have hE2 : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR e.law F S.W S.VL
        S.VR S.B S.ζ := hE
    have hEL : EffLeft S jM := effLeft_of (S := S) hrd.1 hjM hq4 fun j =>
      protects_sum hrd.1 hp (hrd.1.2.1 j)
    have hT := tail_width S hE2 hrd.1 hrd.2 hk hc' iP hiP jM hjM hxM hN0 hEL hb hxb hR8
    exact hT.trans hfin

theorem rpow_small {C c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 2 ≤ R ∧ C * R ^ (-c) ≤ ε := by
  have h1 : Tendsto (fun R : ℝ => C * R ^ (-c)) atTop (𝓝 (C * 0)) :=
    (tendsto_rpow_neg_atTop hc).const_mul C
  rw [mul_zero] at h1
  obtain ⟨R, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 2)).exists
  exact ⟨R, h3, h2⟩

theorem ends_right {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (hp : w.protects k .left)
    (hr : w.total .right ≤ -2) : ∀ᵐ a ∂stageLaw k w, a.life < ⊤ := by
  have hwl : w.hasWeights (w.left.map Prod.snd) (w.right.map Prod.snd) := ⟨rfl, rfl⟩
  have hr' : (w.right.map Prod.snd).sum ≤ -2 := by rwa [N10_6Fin.total_right hwl] at hr
  obtain ⟨C, c, hC, hc, h⟩ := width_all hk.1 hk.2 (l := w.left.map Prod.snd) hr'
  obtain ⟨e, X, hR, hXa, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have e1 : stageLaw k w = e.law.map X := hmap.symm
  have hXm : Measurable X := hR.1
  obtain ⟨b, hb, hsite⟩ : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ w.sites .right, x ≤ b := by
    have : ∀ l : Marks, ∃ b : ℝ, 0 < b ∧ ∀ m ∈ l, m.1 ≤ b := by
      intro l
      induction l with
      | nil => exact ⟨1, one_pos, by simp⟩
      | cons a l ih =>
        obtain ⟨b, h1, h2⟩ := ih
        refine ⟨max b a.1, lt_max_of_lt_left h1, fun m hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact le_max_right _ _
        · exact (h2 m hm).trans (le_max_left _ _)
    obtain ⟨b, h1, h2⟩ := this (w.atSide .right)
    exact ⟨b, h1, fun x ⟨q, hq⟩ => h2 _ hq⟩
  rw [e1]
  have hS : MeasurableSet {a : Stage | a.life < ⊤} := measurableSet_lt PathMeasurable.measurable_life measurable_const
  rw [ae_map_iff hXm.aemeasurable hS, ae_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases ht : ε = ⊤
    · exact ⟨1, one_pos, by rw [ht]; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
  obtain ⟨R, hR2, hRe⟩ := rpow_small (C := C) hc hδ
  refine le_trans (measure_mono_ae ?_) ((h w hwl hw hp b R hb hsite hR2 e X hR).trans
    ((ENNReal.ofReal_le_ofReal hRe).trans hδε))
  filter_upwards [expoRight hr' w hwl hw hp b hb hsite e X hR,
    expoLeft hk.1 w hwl hw hp b hb hsite e X hR, N9_2Flow.ae_driver hR] with ω hωr hωl hdr hω
  obtain ⟨-, hWc, hW0⟩ := hdr
  have hl : (X ω).life = ⊤ := not_lt_top_iff.1 hω
  set W : ℝ → ℝ := fun s => (X ω).W s.toNNReal with hWdef
  have hWc' : Continuous W := hWc.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simp [hWdef, hW0]
  set t : ℝ := (R * b) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have htl : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨up, hup⟩ := hωr t ht0 htl
  obtain ⟨um, hum⟩ := hωl t ht0 htl
  refine ⟨t, ht0, htl, up, um, hup, hum, ?_⟩
  have hF := flow_of_fwdSol hWc'.continuousOn hW0' ht0 hb (by linarith) hup hum
  have h1 := sq_width_ge hF ⟨ht0, le_rfl⟩
  have h2 : 0 < (up t + W t) - (um t + W t) := by
    obtain ⟨h1, h2⟩ := hF.2.2.2.1 t ⟨ht0, le_rfl⟩
    have h1' : um t + W t < W t := h1
    have h2' : W t < up t + W t := h2
    linarith
  have h3 : (up t + W t) - (um t + W t) = up t - um t := by ring
  change _ ≤ ((up t + W t) - (um t + W t)) ^ 2 at h1
  rw [h3] at h1 h2
  have hRb : 0 < R * b := by positivity
  have h4 : (R * b / 2) ^ 2 < (up t - um t) ^ 2 := by
    have h5 : 0 ≤ ((up 0 + W 0) - (um 0 + W 0)) ^ 2 := sq_nonneg _
    have h6 : (R * b) ^ 2 * 16 ≤ (up t - um t) ^ 2 := by
      have h7 : ((up 0 + W 0) - (um 0 + W 0)) ^ 2 + 16 * t ≤ (up t - um t) ^ 2 := h1
      rw [ht] at h7; linarith
    nlinarith [sq_pos_of_pos hRb]
  exact lt_of_pow_lt_pow_left₀ 2 h2.le h4

/-- **A chord with a killing total ends.** -/
theorem ends_ae {k : ℝ} (hk : ordinary k) {w : Word} {s : Side} (hw : w.ready)
    (hp : ∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) (hr : w.total s ≤ -2) :
    ∀ᵐ c ∂chordal k w, c.finish ≠ pole := by
  have hms : MeasurableSet {c : Curve | c.finish ≠ pole} :=
    ((measurableSet_singleton pole).preimage N17_2Ends.continuous_finish.measurable).compl
  have key : ∀ v : Word, v.ready → v.protects k .left → v.total .right ≤ -2 →
      ∀ᵐ c ∂chordal k v, c.finish ≠ pole := by
    intro v hv h1 h2
    unfold chordal
    rw [ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hv.1) hms]
    filter_upwards [N8_2Fin.ae_stage hk hv, ends_right hk hv h1 h2] with a hF hl
    rw [N7_3Fin.finish_eq hF.gen, ite_eq_right hl.ne]
    exact OnePoint.coe_ne_infty _
  cases s
  · have h1 := key w.swap (N5_4.swap_ready w hw) (fun z hz => by rw [N5_4.cum_swap_left]; exact hp z hz) (by
      have h2 := N10_6Fin.total_right (w := w.swap) (l := w.swap.left.map Prod.snd) ⟨rfl, rfl⟩
      have h3 := N10_6Fin.total_left (w := w) (r := w.right.map Prod.snd) ⟨rfl, rfl⟩
      rw [h2]
      rw [h3] at hr
      show ((w.left.map fun p => (-p.1, p.2)).map Prod.snd).sum ≤ -2
      rw [List.map_map]; exact hr)
    rw [N15_3.chordal_swap hk.1 hw.1, ae_map_iff (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable hms] at h1
    filter_upwards [h1] with c hc h
    refine hc ?_
    show (N1_1.cmap N1_1.iso_mirror c).run 1 = pole
    rw [N1_3.run_cmap]
    show mirror c.finish = pole
    rw [h, N1_1.mirror_pole]
  · exact key w hw hp hr

end IGBlueprint.Lib.N10_7Fin
