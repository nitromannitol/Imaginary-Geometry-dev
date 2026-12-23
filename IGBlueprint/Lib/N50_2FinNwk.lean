import IGBlueprint.Lib.N50_2FinGbf
import IGBlueprint.Lib.N47_2FinLawRou

/-!
# Node 50.2, `InnerStep`: the walks

`exists_sh`: the clock of an arc whose image is the last part of another arc. `br_sh`: the argument along the longer walk is the argument along the
shorter one plus the lift of the common disk. `rel_pin`: the pin of a code of 47.2 is the argument along the walk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H Rel Cod path01_of)

/-- The clock of an arc `B` whose image is in the arc `Y`. -/
structure Sh (B Y : Curve) (Φ : SphereMap) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc 0 1)
  mono : StrictMonoOn σ (Icc 0 1)
  mem : ∀ t ∈ Icc (0:ℝ) 1, σ t ∈ Icc (0:ℝ) 1
  run : ∀ t ∈ Icc (0:ℝ) 1, Y.run (σ t) = Φ (B.run t)

theorem exists_sh {B Y : Curve} {Φ : SphereMap} (hB : B.Simple) (hY : Y.Simple) (hc : ContinuousOn Φ B.trace) (hi : InjOn Φ B.trace)
    (hs : ∀ x ∈ B.trace, Φ x ∈ Y.trace) (he : Φ (B.run 1) = Y.run 1) : ∃ σ, Sh B Y Φ σ := by
  have hm : ∀ u ∈ Icc (0:ℝ) 1, B.run u ∈ B.trace := fun u hu => ⟨u, hu, rfl⟩
  have hq : ContinuousOn (fun u => Φ (B.run u)) (Icc 0 1) := hc.comp (N17_2Window.continuous_run B).continuousOn hm
  have hqi : InjOn (fun u => Φ (B.run u)) (Icc 0 1) := fun u hu v hv e => hB hu hv (hi (hm u hu) (hm v hv) e)
  set ψ : ℝ → ℝ := fun t => Y.firstTime {Φ (B.run t)} with hψ
  have hmm : MapsTo ψ (Icc 0 1) unitInterval := fun t _ => N4_1.firstTime_mem Y _
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, Y.run (ψ t) = Φ (B.run t) := fun t ht => N47_2Fin.first_run (hs _ (hm t ht))
  have h1 : ψ 1 = 1 := hY (hmm ⟨zero_le_one, le_rfl⟩) ⟨zero_le_one, le_rfl⟩ ((hr 1 ⟨zero_le_one, le_rfl⟩).trans he)
  refine ⟨ψ, ?_, N47_2FinLaw.times_mono hY hq hqi (fun u hu => hs _ (hm u hu)) ⟨hs _ (hm 0 ⟨le_rfl, zero_le_one⟩), hs _ (hm 1 ⟨zero_le_one, le_rfl⟩), ?_⟩, hmm, hr⟩
  · have hl : Function.Injective Y.rep := N7_1C.injective_rep hY
    rw [continuousOn_iff_continuous_domRestrict]
    let F : Icc (0 : ℝ) 1 → unitInterval := fun t => ⟨ψ t, hmm t.2⟩
    have hF : Continuous F := by
      rw [(Y.rep.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff]
      refine (continuousOn_iff_continuous_domRestrict.1 hq).congr fun t => ?_
      show Φ (B.run t) = Y.rep (F t)
      rw [← N17_2Chart.run_coe]; exact (hr t t.2).symm
    exact continuous_subtype_val.comp hF
  · show ψ 0 ≤ ψ 1
    rw [h1]; exact (hmm ⟨le_rfl, zero_le_one⟩).2

/-- **The argument along the longer walk.** -/
theorem br_sh {Ws : Side → ℝ → ℂ} {t : Side → ℝ} {R : ℂ → ℂ} {ρ : ℂ → ℂ → ℝ} (C : Ctr Ws t R) (hρ : Crd Ws t R ρ) (s : Side) {V : ℝ → ℂ}
    (hV : Path01 V) (hV0 : V 0 = 0) {σ : ℝ → ℝ} (hc : ContinuousOn σ (Ico 0 1)) (hm : StrictMonoOn σ (Ico 0 1)) (hI : MapsTo σ (Ico 0 1) (Ico 0 1))
    (h0 : σ 0 = t s) (hr : ∀ r ∈ Ico (0:ℝ) 1, Ws s (σ r) = R (V r)) {r r' : ℝ} (h1 : 0 ≤ r) (h2 : r < r') (h3 : r' < 1) :
    br (Ws s) (σ r) (Ws s (σ r')) = br V r (V r') + ρ (V r) (V r') := by
  have hr' : r' ∈ Ico (0:ℝ) 1 := ⟨h1.trans h2.le, h3⟩
  have hrI : r ∈ Ico (0:ℝ) 1 := ⟨h1, h2.trans h3⟩
  have hIcc : ∀ q ∈ Icc 0 r, q ∈ Ico (0:ℝ) 1 := fun q hq => ⟨hq.1, hq.2.trans_lt hrI.2⟩
  have W := C.path s
  have hcl : ∀ q ∈ Ico (0:ℝ) 1, V q ∈ closure H := fun q hq => cl_iff.2 (hV.up q hq)
  have hne : ∀ q ∈ Icc 0 r, V q ≠ V r' := hV.ne h2 h3 h1
  have hW : ∀ q ∈ Icc 0 r, ∀ v ∈ Icc 0 (σ q), Ws s v ≠ Ws s (σ r') := fun q hq =>
    W.ne (hm (hIcc q hq) hr' (hq.2.trans_lt h2)) (hI hr').2 (hI (hIcc q hq)).1
  have key := N29_1.connected_turn_constant (U := Icc 0 r) isPreconnected_Icc
    (d := fun q => br (Ws s) (σ q) (Ws s (σ r')) - (br V q (V r') + ρ (V q) (V r'))) ?_ (fun q hq => ?_) (x := r) (y := 0) ⟨h1, le_rfl⟩ ⟨le_rfl, h1⟩
  · have e0 : br (Ws s) (σ 0) (Ws s (σ r')) = ar0 (V r') + ρ 0 (V r') := by
      rw [h0, hr r' hr']
      refine hρ.arg s (V r') (hcl r' hr') (fun e => hne 0 ⟨le_rfl, h1⟩ (hV0.trans e.symm)) fun q hq => ?_
      rw [← hr r' hr', ← h0] at *
      exact hW 0 ⟨le_rfl, h1⟩ q hq
    have e1 : br V 0 (V r') = ar0 (V r') := by rw [N47_2FinLaw.br_zero, hV0, sub_zero]
    simp only [e0, e1, hV0, sub_self] at key
    linarith
  · refine ContinuousOn.sub ?_ (ContinuousOn.add ?_ ?_)
    · refine (N47_2FinLaw.br_time (hI hrI).1 (W.seg (hI hrI).2) (z := Ws s (σ r')) (hW r ⟨h1, le_rfl⟩)).comp (hc.mono hIcc) fun q hq =>
        ⟨(hI (hIcc q hq)).1, hm.monotoneOn (hIcc q hq) hrI hq.2⟩
    · exact N47_2FinLaw.br_time h1 (hV.seg hrI.2) hne
    · exact hρ.pair.1.comp (f := fun q : ℝ => (V q, V r')) ((hV.seg hrI.2).prodMk continuousOn_const) fun q hq =>
        ⟨hcl q (hIcc q hq), hcl r' hr', hne q hq⟩
  · have k1 := N47_2FinLaw.br_argOf (hI (hIcc q hq)).1 (W.seg (hI (hIcc q hq)).2) (hW q hq)
    have k2 := N47_2FinLaw.br_argOf hq.1 (hV.seg (hIcc q hq).2) (fun v hv => hne v ⟨hv.1, hv.2.trans hq.2⟩)
    have k3 := (hρ.pair.2 (V q) (hcl q (hIcc q hq)) (V r') (hcl r' hr') (hne q hq)).1
    have k4 := N47_2FinLaw.argMul k2 k3
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hne q hq).symm), ← hr r' hr', ← hr q (hIcc q hq)] at k4
    exact N27_1Fin.argOf_diff k1 k4

/-- **The pin of a code is the argument along the walk.** -/
theorem rel_pin {Z : BankPair} (hZ : ∀ s, (Z s).Simple ∧ halfChord (Z s)) {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} (h : Rel K p (Z .left) (Z .right) n c) :
    ∃ (s : Side) (t t' x y : ℝ), 0 ≤ t ∧ t < t' ∧ t' < 1 ∧ x ∈ s.ray ∧ y ∈ s.ray ∧ wk Z s t = c.f x ∧ wk Z s t' = c.f y ∧
      br (wk Z s) t (wk Z s t') = c.tn x y + s.select π 0 := by
  obtain ⟨s, h0, htt, ht1, hx, hy, -, ex, ey, hth, hlim, hpin⟩ := h.pin
  have hZs : s.select (Z .left) (Z .right) = Z s := by cases s <;> rfl
  rw [hZs] at ex ey hth
  obtain ⟨p1, p2, p3, -⟩ := path01_of (hZ s).1 (hZ s).2
  have p1 : Path01 (wk Z s) := p1
  have p2 : wk Z s 0 = 0 := p2
  have p3 : Tendsto (wk Z s) (𝓝[<] (1 : ℝ)) (cobounded ℂ) := p3
  have ht : c.t ∈ Ico (0 : ℝ) 1 := ⟨h0, htt.trans ht1⟩
  refine ⟨s, c.t, c.t', c.x, c.y, h0, htt, ht1, hx, hy, by show value ((Z s).run c.t) = _; rw [ex]; rfl, by show value ((Z s).run c.t') = _; rw [ey]; rfl, ?_⟩
  rw [← hpin]
  have hsub : ∀ r ∈ Ico c.t' 1, r ∈ Ico (0:ℝ) 1 := fun r hr => ⟨h0.trans (htt.le.trans hr.1), hr.2⟩
  have hne : ∀ r ∈ Ico c.t' 1, ∀ q ∈ Icc 0 c.t, wk Z s q ≠ wk Z s r := fun r hr => p1.ne (htt.trans_le hr.1) hr.2 h0
  have hthc : ContinuousOn c.th (Ico 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine c.2.2.2.1.continuous.congr fun r => ?_
    show c.2.2.2.1 r = c.th r
    rw [Cod.th, dite_eq_left r.2]
  have hint : ∀ r ∈ Ico c.t' 1, ∃ j : ℤ, br (wk Z s) c.t (wk Z s r) - c.th r = j * fullTurn := fun r hr =>
    N27_1Fin.argOf_diff (N47_2FinLaw.br_argOf h0 (p1.seg ht.2) (hne r hr)) (hth r hr)
  have hcont : ContinuousOn (fun r => br (wk Z s) c.t (wk Z s r) - c.th r) (Ico c.t' 1) := by
    refine ContinuousOn.sub (fun r hr => ?_) (hthc.mono hsub)
    exact ContinuousAt.comp_continuousWithinAt (g := br (wk Z s) c.t) (N47_2FinLaw.br_cont h0 (p1.seg ht.2) p1.zero (p1.up r (hsub r hr)) (hne r hr))
      ((p1.cont r (hsub r hr)).mono hsub)
  have hpi := Real.pi_gt_three
  obtain ⟨r, ⟨k1, k2⟩, k3⟩ := (((hlim 1 one_pos).and (p3.eventually (N47_2FinLaw.br_far h0 (p1.seg ht.2) one_pos))).and (Ioo_mem_nhdsLT ht1)).exists
  have hrI : r ∈ Ico c.t' 1 := ⟨k3.1.le, k3.2⟩
  obtain ⟨j, hj⟩ := hint r hrI
  have m := N47_2FinLaw.ar0_mem (w := wk Z s r - wk Z s 0) (by rw [p2, sub_zero]; exact p1.up r (hsub r hrI))
  have hj0 : j = 0 := by
    unfold fullTurn at hj
    rw [abs_lt] at k2
    have a1 : (-1 : ℝ) < j := by by_contra h; nlinarith [not_lt.1 h, k1.1, k1.2, k2.1, k2.2, m.1, m.2]
    have a2 : (j : ℝ) < 1 := by by_contra h; nlinarith [not_lt.1 h, k1.1, k1.2, k2.1, k2.2, m.1, m.2]
    have a3 : -1 < j := by exact_mod_cast a1
    have a4 : j < 1 := by exact_mod_cast a2
    omega
  have := N29_1.connected_turn_constant isPreconnected_Ico hcont hint ⟨le_rfl, ht1⟩ hrI
  rw [hj, hj0, Int.cast_zero, zero_mul] at this
  exact sub_eq_zero.1 this

end IGBlueprint.Lib.N50_2Fin
