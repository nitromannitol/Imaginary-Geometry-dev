import IGBlueprint.Lib.N14_4FinStkOrd
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N9_4FinJnt
import IGBlueprint.Lib.N4_5ConditionalAll

/-!
# Node 14.4, step 5: given one line, the lines on its two sides are independent

Given the line `z = c`, the fields in the pockets of `c` are independent (node 4.5, C2). The lines on one side are functions of the field
in the pocket of `c` on this side (node 5.3, `Recovers`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint IGBlueprint.Lib.N14_4

variable {k : ℝ} {w : Word} {n : ℕ}

theorem inPocket_meas {c : Curve} {q : Pocket} (hq : q.ofChord c) : Measurable (q.inPocket k) := by
  rw [N5_3Fin.inPocket_transport hq]
  exact InteractingSLE.Chart.measurable_chartTransport _ 1 0 (-chi k)

/-- The fields in the pockets of the line `z`. -/
theorem fib_pockets (hk : ordinary k) (hw : w.legal) (z : Fin n) : ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z),
    PocketFields k (w.stack z) c ((fib k w n z c).map fun h => fs k h z) := by
  have hl := stack_legal hw z
  have hp : PathOf k (w.stack z) (fld k w n) (fun h => fs k h z) (fun h => stk k w n h z) := N14_4.pathOf_stack hk.1 hw.1 z
  obtain ⟨K, hK, hR⟩ := N4_5ConditionalAll.C2 hk (N5_2.ready_of_legal hl)
  have hm : Measurable fun h => (stk k w n h z, fs k h z) := (stk_meas hk.1 hw.1 n z).prodMk (fs_meas k z)
  rw [← hp.2] at hK hR
  have hK' := (N9_4Fin.given_map hm measurable_fst measurable_snd).1 hK
  rw [Measure.map_map measurable_fst hm] at hR
  filter_upwards [fib_map (stk_meas hk.1 hw.1 n z) (fs_meas k z) hK', hR] with c h1 h2
  change (fib k w n z c).map _ = K c at h1
  rw [h1]; exact h2

/-- The lines `m` of one side are functions of the field in the pocket `q`. -/
theorem side_fun (hk : ordinary k) (hw : w.legal) {s : Side} {z m : Fin n} {b : ℝ} (hb : -2 < b) {c : Curve} (h : Reads k w s z m b c)
    (hc : N4_5I.Good c) (hav : Disjoint c.realTrace s.ray) {q : Pocket} (hq : q.ofChord c) (hs : q.side = s) :
    ∃ g : HField → Curve, Measurable g ∧ ∀ᵐ h ∂fib k w n z c, stk k w n h m = g (q.inPocket k (fs k h z)) := by
  obtain ⟨v, -, -, -, ⟨-, g, hg, e⟩, -, r⟩ := branch_facts hk hw hb h hc hav hq hs
  have hcont : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  refine ⟨fun H => mapOnTrace (closure half) q.chart (g (shift H (-(2 * ((m : ℝ) - z) * lam k)))),
    (measurable_mapOnTrace isClosed_closure.isCompact hcont).comp (hg.comp (N14_1.measurable_shift_c _)), ?_⟩
  filter_upwards [e, r] with ω h1 h2
  show _ = mapOnTrace _ _ (g _)
  rw [← N14_1.inPocket_shift hq, ← fs_shift, h1, mapOnTrace_apply h2.1.2.2.2.1, h2.2]

theorem part_fun {s : Set (Fin n)} {ν : Measure HField} {φ : HField → HField}
    (h : ∀ m ∈ s, ∃ g : HField → Curve, Measurable g ∧ ∀ᵐ h ∂ν, stk k w n h m = g (φ h)) :
    ∃ g : HField → Fin n → Curve, Measurable g ∧ ∀ᵐ h ∂ν, part s (stk k w n h) = g (φ h) := by
  classical
  choose! g hg e using h
  refine ⟨fun H m => if m ∈ s then g m H else Curve.const (pt 0), measurable_pi_iff.2 fun m => ?_, ?_⟩
  · by_cases hm : m ∈ s
    · simp only [hm, ite_true]; exact hg m hm
    · simp only [hm, ite_false]; exact measurable_const
  · have : ∀ᵐ h ∂ν, ∀ m, m ∈ s → stk k w n h m = g m (φ h) := ae_all_iff.2 fun m => by
      by_cases hm : m ∈ s
      · exact (e m hm).mono fun h a _ => a
      · exact ae_of_all _ fun h a => absurd a hm
    filter_upwards [this] with h a
    funext m
    by_cases hm : m ∈ s
    · simp only [part, hm, ite_true]; exact a m hm
    · simp only [part, hm, ite_false]

/-- **The two sides are independent.** -/
theorem sides (hk : ordinary k) (h4 : k < 4) : Sides k := by
  intro w hw n z
  have hp := isProb k w n
  have hfib : ∀ c, IsProbabilityMeasure (fib k w n z c) := fun c => by unfold fib; infer_instance
  have aL : ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z), ∀ m : Fin n, m < z → Reads k w .left z m (2 * ((z : ℝ) - m) - 2) c :=
    ae_all_iff.2 fun m => by
      by_cases hm : m < z
      · exact (reads_left hk h4 hw hm).mono fun c h _ => h
      · exact ae_of_all _ fun c h => absurd h hm
  have aR : ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z), ∀ m : Fin n, z < m → Reads k w .right z m (2 * ((m : ℝ) - z) - 2) c :=
    ae_all_iff.2 fun m => by
      by_cases hm : z < m
      · exact (reads_right hk h4 hw hm).mono fun c h _ => h
      · exact ae_of_all _ fun c h => absurd h hm
  filter_upwards [aL, aR, fib_pockets hk hw z, line_facts hk hw z] with c rL rR hF hc
  have hν := hfib c
  by_cases h0 : z.val = 0
  · have e : (fun h => part {m | m < z} (stk k w n h)) = fun _ _ => Curve.const (pt 0) := by
      funext h m
      have : ¬ m < z := by rw [Fin.lt_def]; omega
      simp [part, this]
    rw [e]; exact indepFun_const_left _ _
  by_cases h1 : z.val + 1 = n
  · have e : (fun h => part {m | z < m} (stk k w n h)) = fun _ _ => Curve.const (pt 0) := by
      funext h m
      have : ¬ z < m := by rw [Fin.lt_def]; have := m.2; omega
      simp [part, this]
    rw [e]; exact indepFun_const_right _ _
  have avL := hc.2.1 (Nat.pos_of_ne_zero h0)
  have avR := hc.2.2 (by have := z.2; omega)
  obtain ⟨p, hp', ps, -⟩ := N14_1.exists_side_pocket hc.1.1 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2.1 .left avL
  obtain ⟨q, hq, qs, -⟩ := N14_1.exists_side_pocket hc.1.1 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2.1 .right avR
  obtain ⟨g1, m1, e1⟩ := part_fun (s := {m | m < z}) (φ := fun h => p.inPocket k (fs k h z)) fun m (hm : m < z) => by
    have : (m : ℝ) + 1 ≤ z := by exact_mod_cast hm
    exact side_fun hk hw (by linarith) (rL m hm) hc.1 avL hp' ps
  obtain ⟨g2, m2, e2⟩ := part_fun (s := {m | z < m}) (φ := fun h => q.inPocket k (fs k h z)) fun m (hm : z < m) => by
    have : (z : ℝ) + 1 ≤ m := by exact_mod_cast hm
    exact side_fun hk hw (by linarith) (rR m hm) hc.1 avR hq qs
  have hl := stack_legal hw z
  have hi := hF.2 2 ![p, q] (fun i => by fin_cases i; exacts [⟨hp', .inr (.inl hl)⟩, ⟨hq, .inr (.inl hl)⟩]) (by
    have hne : p.dom ≠ q.dom := fun e => by
      have := N5_3Fin.side_of_near hp' hq e
      rw [ps, qs] at this; cases this
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm])
  have hi2 : IndepFun (p.inPocket k) (q.inPocket k) ((fib k w n z c).map fun h => fs k h z) := hi.indepFun (i := 0) (j := 1) (by decide)
  have mf := fs_meas k (z : ℕ)
  have mp := inPocket_meas (k := k) hp'
  have mq := inPocket_meas (k := k) hq
  have hi3 : IndepFun (fun h => p.inPocket k (fs k h z)) (fun h => q.inPocket k (fs k h z)) (fib k w n z c) := by
    refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => ?_
    have := indepFun_iff_measure_inter_preimage_eq_mul.1 hi2 s t hs ht
    rwa [Measure.map_apply mf ((mp hs).inter (mq ht)), Measure.map_apply mf (mp hs), Measure.map_apply mf (mq ht)] at this
  exact (hi3.comp m1 m2).congr (e1.mono fun h a => a.symm) (e2.mono fun h a => a.symm)

end IGBlueprint.Lib.N14_4FinStk
