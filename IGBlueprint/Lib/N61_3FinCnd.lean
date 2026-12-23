import IGBlueprint.Lib.N61_3FinTra
import IGBlueprint.Lib.N61_3FinDefs

/-!
# Node 61.3: the law of the comparison field given the past

`cond_of_ae`: a statement on the conditional law may be checked along the sample. `fib_equiv`: the law of the comparison field under the kernel is
equivalent to the law of the bare word. `cond_clause`: the first clause of `lateComparison`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Pst)
open IGBlueprint.Lib.N49_2Fin (rK)

section Gen

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X}
  {G : Ω → Y} {κ : X → Measure Y} {S : Set X}

theorem given_on (h : Given P F G κ) (hS : MeasurableSet S) : Given (P.restrict (F ⁻¹' S)) F G κ := by
  have hE : NullMeasurableSet (F ⁻¹' S) P := h.1.nullMeasurable hS
  have hac : P.restrict (F ⁻¹' S) ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hmap : (P.restrict (F ⁻¹' S)).map F ≪ P.map F := by
    rw [← Measure.restrict_map_of_aemeasurable h.1 hS]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  refine ⟨h.1.mono_ac hac, h.2.1.mono_ac hac, h.2.2.1.mono_ac hmap, hmap.ae_le h.2.2.2.1, fun A B hA hB => ?_⟩
  rw [Measure.restrict_apply₀' hE, Measure.restrict_restrict₀' hE, ← preimage_inter]
  have := h.2.2.2.2 (A ∩ S) B (hA.inter hS) hB
  rw [← this]
  congr 1
  ext y
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- **The conditional law along the sample.** -/
theorem cond_of_ae [MeasurableSpace.CountablyGenerated Y] {ν : Measure Y} [IsProbabilityMeasure ν] (h : Given P F G κ)
    (hS : ∀ᵐ ω ∂P, Equivalent (κ (F ω)) ν) : Conditional P F G (fun _ J => Equivalent J ν) := by
  refine ⟨κ, h, ?_⟩
  obtain ⟨hF, -, hκ, hp, -⟩ := h
  have hms : MeasurableSet {x | IsProbabilityMeasure (hκ.mk κ x)} := by
    have e : {x | IsProbabilityMeasure (hκ.mk κ x)} = (fun x => hκ.mk κ x univ) ⁻¹' {1} := by
      ext x; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hκ.measurable_mk) (measurableSet_singleton _)
  let k : Kernel X Y := ⟨fun x => if IsProbabilityMeasure (hκ.mk κ x) then hκ.mk κ x else ν, Measurable.ite hms hκ.measurable_mk measurable_const⟩
  have hkp : IsMarkovKernel k := ⟨fun x => by
    show IsProbabilityMeasure (if IsProbabilityMeasure (hκ.mk κ x) then hκ.mk κ x else ν)
    split_ifs with h1
    · exact h1
    · infer_instance⟩
  have he : ∀ᵐ x ∂P.map F, κ x = k x := by
    filter_upwards [hκ.ae_eq_mk, hp] with x h1 h2
    show _ = if IsProbabilityMeasure (hκ.mk κ x) then hκ.mk κ x else ν
    rw [← h1, ite_eq_left h2]
  have hE : MeasurableSet {x | Equivalent (k x) ν} := by
    have h1 := Kernel.measurableSet_absolutelyContinuous k (Kernel.const X ν)
    have h2 := Kernel.measurableSet_absolutelyContinuous (Kernel.const X ν) k
    simp only [Kernel.const_apply] at h1 h2
    exact h1.inter h2
  have h3 : ∀ᵐ x ∂P.map F, Equivalent (k x) ν := by
    refine (ae_map_iff hF hE).2 ?_
    filter_upwards [hS, ae_of_ae_map hF he] with ω h1 h2
    rwa [← h2]
  filter_upwards [he, h3] with x h1 h2
  rwa [h1]

end Gen

variable {K : ℝ} {w : Word} {u : ℂ} {a : CircleWord} {t : ℝ≥0} {p : Pst} {Y : Pst → ℝ}

/-- The middle of the old arc. -/
def Ym (a : CircleWord) (t : ℝ≥0) (p : Pst) : ℝ := (gp t p 0 + gp t p (lst a)) / 2

theorem meas_ym : Measurable (Ym a t) := ((meas_gp t 0).add (meas_gp t (lst a))).div_const 2

/-- A word with all marks at one point. -/
theorem harm_one {b : CircleWord} {W y : ℝ} (hb : Wd K b) (hW : b.w = W) (h : ∀ i, b.gap i = y) (z : ℂ) :
    b.harmonic K 0 z = (pW K W y).harmonic K 0 z := by
  have hv : ∀ i, b.v i = W + y := fun i => by
    have h1 := h i
    unfold CircleWord.gap at h1
    rw [hb.off, hW] at h1; linarith
  have h0 : ∑ i, b.ρ i = K - 6 := hb.tot
  have hs : ∀ f : (pW K W y).Idx → ℝ, ∑ i, f i = f ⟨0, Nat.one_pos⟩ := fun f => Fin.sum_univ_one (f : Fin 1 → ℝ)
  unfold CircleWord.harmonic
  rw [hs, hs]
  simp only [hv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, h0, hW]
  rfl

theorem mg_eq (hK0 : 0 < K) {b b' : CircleWord} (hb : b.ordered) (hb' : b'.ordered) (h : ∀ z, b.harmonic K 0 z = b'.harmonic K 0 z) :
    mg K b = mg K b' := by
  have h1 := ((N35_2Fin.diskK_spec K 0 (rK K) hK0).2 b hb).1.2
  have h2 := ((N35_2Fin.diskK_spec K 0 (rK K) hK0).2 b' hb').1.2
  have e : b.harmonic K (rK K) = b'.harmonic K (rK K) := funext fun z => by
    have h3 : ∀ c : CircleWord, c.harmonic K (rK K) z = rK K + c.harmonic K 0 z := fun c => by unfold CircleWord.harmonic; ring
    rw [h3, h3, h]
  unfold mg
  rw [h1, h2, e]

/-- The choice is good whenever there is a good one. -/
def Sel (a : CircleWord) (t : ℝ≥0) (ch : Pst → Chc) : Prop :=
  ∀ p ∈ Clr a t, gp t p 0 < gp t p (lst a) → p ∈ SS a t (Ym a t) (ch p)

/-- The comparison field as an image of the field of the cut. -/
theorem hh_map (hY : Y p ∈ Ioo 0 (2 * π)) (ch : Pst → Chc) :
    (diskK K 0 (rK K) (bw a t p)).map (fun x => HH K a t Y ch (p, x)) =
      ((mg K (bw a t p)).map fun y => y - corr K a t Y (ch p) p).map (Uq K (vY (Y p)) (tY t Y p)) := by
  have hU := meas_uq (K := K) (vY_mem hY).1 (tY t Y p)
  have hsm : Measurable fun y : DiskField => y - corr K a t Y (ch p) p := N25_2.measurable_sub_fld (W := dWin) _
  unfold mg
  rw [Measure.map_map hsm measurable_snd, Measure.map_map hU (hsm.comp measurable_snd)]
  congr 1; funext x; exact HH_eq hY x

/-- **The law under the kernel, for a good choice.** -/
theorem fib_good (h35 : Open35_3) (hK : narrow K) (hoff : ∀ i, a.offset i = 0) (htot : a.total = K - 6) (hn : a.data ≠ []) (hG : Gp a t p)
    {ch : Pst → Chc} (hS : p ∈ SS a t Y (ch p)) :
    Equivalent ((diskK K 0 (rK K) (bw a t p)).map fun x => HH K a t Y ch (p, x)) (Word.bare.field K) := by
  have hC := hS.1
  obtain ⟨hb, hbw, he, hbg⟩ := wd_past (K := K) hoff htot hn hG hC
  have hpos := List.length_pos_of_ne_nil hn
  have hm := (hC 0 hpos).1
  have hM := (hC (lst a) (by unfold lst; omega)).2
  have hcor : corr K a t Y (ch p) p = regular dWin (dlt K (ch p).1 (bw a t p) (pw K t Y p) (ch p).2) := ite_eq_left hS
  have hq := SS_ok hS
  obtain ⟨-, hS1, hS2, hS3, hS4, hS5, -⟩ := hS
  have hY : Y p ∈ Ioo 0 (2 * π) := ⟨hm.trans_le hS4.1, hS4.2.trans_lt hM⟩
  have hb' : Wd K (pw K t Y p) := wd_pole hK hY
  rw [hh_map hY ch, ← (bar_law h35 hK (p.1 t) hY).1, hcor]
  exact N25_2.equivalent_map (meas_uq (vY_mem hY).1 _) (cmp_equiv h35 hK hb hb' hbw.symm ⟨hS1, hS2⟩ hm hM he.mem
    (fun i => by rw [pw_gap]; exact hS4) (fun i => by obtain ⟨k, h1, h2⟩ := hbg i; rw [h2]; exact hS3 k h1) (fun i => by rw [pw_gap]; exact hS5) hq)

/-- **The law under the kernel.** -/
theorem fib_equiv (h35 : Open35_3) (hK : narrow K) (hoff : ∀ i, a.offset i = 0) (htot : a.total = K - 6) (hn : a.data ≠ []) (hG : Gp a t p)
    (hC : p ∈ Clr a t) {ch : Pst → Chc} (hch : Sel a t ch) :
    Equivalent ((diskK K 0 (rK K) (bw a t p)).map fun x => HH K a t (Ym a t) ch (p, x)) (Word.bare.field K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hb, hbw, he, hbg⟩ := wd_past (K := K) hoff htot hn hG hC
  have hle : gp t p 0 ≤ gp t p (lst a) := by obtain ⟨i, hi⟩ := he.fst; rw [← hi]; exact (he.mem i).2
  rcases hle.lt_or_eq with h1 | h1
  · exact fib_good h35 hK hoff htot hn hG (hch p hC h1)
  have hpos := List.length_pos_of_ne_nil hn
  have hYe : Ym a t p = gp t p 0 := by unfold Ym; linarith
  have hY : Ym a t p ∈ Ioo 0 (2 * π) := by rw [hYe]; exact hC 0 hpos
  have hcor : corr K a t (Ym a t) (ch p) p = 0 := ite_eq_right fun hS => absurd (hS.2.1.trans hS.2.2.1) (by rw [h1]; exact lt_irrefl _)
  have hgap : ∀ i, (bw a t p).gap i = Ym a t p := fun i => by
    have h2 : gp t p 0 ≤ (bw a t p).gap i ∧ (bw a t p).gap i ≤ gp t p (lst a) := he.mem i
    linarith [h2.1, h2.2]
  rw [hh_map hY ch, ← (bar_law h35 hK (p.1 t) hY).1, hcor]
  simp only [sub_zero, Measure.map_id']
  rw [mg_eq hK0 hb.legal.1 (wd_pole hK hY).legal.1 (harm_one hb hbw hgap)]
  exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

/-- **The first clause of `lateComparison`.** -/
theorem cond_clause (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) {ch : Pst → Chc} (hcm : Measurable ch)
    (hch : Sel (w.circular K u) t ch) :
    Conditional ((w.field K).restrict {g | clearCut (fusedAt K w g u) t}) (fun g => (radialTarget K w u g).past t)
      (fun g => HH K (w.circular K u) t (Ym (w.circular K u) t) ch ((radialTarget K w u g).past t, rst K w u t g))
      (fun _ J => Equivalent J (Word.bare.field K)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K .bare
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨hGiv, hGp⟩ := given_past h35 hK hw hu t
  have hF : Measurable fun g => (radialTarget K w u g).past t := (N20_1Z.measurable_past t).comp (meas_rt hK0 w hu)
  have h1 := N14_1.given_dependent_output hF hGiv (meas_HH (K := K) (a := w.circular K u) (t := t) (Y := Ym (w.circular K u) t) meas_ym hn hcm)
  obtain ⟨hma, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hw hu
  have hst := N51_1Fin.stop_full ((N49_3Fin.ae_run hK hw hu).mono fun r hr => ⟨hr.cont, hr.fused.imp fun _ => Or.inl⟩)
  obtain ⟨B, ⟨B', hB', rfl⟩, hB⟩ := hst.2 t
  rw [← hL] at hB
  have hB := ae_of_ae_map hma hB
  set S : Set Pst := {p | 0 < t ∧ p ∈ B'ᶜ ∩ Clr (w.circular K u) t} with hSd
  have hS : MeasurableSet S := (MeasurableSet.const _).inter (hB'.compl.inter (meas_clr _ t))
  have hae : ({g | clearCut (fusedAt K w g u) t} : Set HField) =ᵐ[w.field K] (fun g => (radialTarget K w u g).past t) ⁻¹' S := by
    filter_upwards [hB] with g hg
    refine propext ?_
    have h2 : (radialTarget K w u g).firstFull (w.circular K u) ≤ t ↔ (radialTarget K w u g).past t ∈ B' := hg
    have h3 : (radialTarget K w u g).past t ∈ Clr (w.circular K u) t ↔ ∀ i, (radialTarget K w u g).gap (w.circular K u) i t ∈ Ioo 0 fullTurn := by
      have h4 : ∀ i : (w.circular K u).Idx, (radialTarget K w u g).gap (w.circular K u) i t = gp t ((radialTarget K w u g).past t) i.val := fun i => by
        rw [gp_past]; show _ + _ - _ = _; rw [hoff, add_zero]
      exact ⟨fun h i => h4 i ▸ h i.val i.2, fun h i hi => h4 ⟨i, hi⟩ ▸ h ⟨i, hi⟩⟩
    show (0 < t ∧ t < (radialTarget K w u g).firstFull (w.circular K u) ∧ ∀ i, (radialTarget K w u g).gap (w.circular K u) i t ∈ Ioo 0 fullTurn) ↔
      (0 < t ∧ (radialTarget K w u g).past t ∉ B' ∧ (radialTarget K w u g).past t ∈ Clr (w.circular K u) t)
    rw [h3, ← h2, not_le]
  rw [Measure.restrict_congr_set hae]
  refine cond_of_ae (given_on h1 hS) ?_
  rw [ae_restrict_iff' (hF hS)]
  filter_upwards [hGp] with g hg hgS
  exact fib_equiv h35 hK hoff htot hn hg hgS.2.2 hch

end IGBlueprint.Lib.N61_3Fin
