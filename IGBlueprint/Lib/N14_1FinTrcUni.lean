import IGBlueprint.Lib.N14_1FinTrcStk
import IGBlueprint.Lib.N11_3Wid

/-! # Node 11.3 for wider gates: the constants do not depend on the box data

`arrivals_uni`, `departures_uni`: the statements of `N11_3Wid.arrivals` and `N11_3Wid.departures` with the constants chosen before the box data.
The proofs are the same. So a compact family `F.K` of crossings can be enlarged without a change of the constants. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N14_1FinTrc

open IGBlueprint IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_3Wid
open IGBlueprint.Lib.N11_1Wid

variable {A' : Comparison 1} {D : BoxData} {N : ℕ} {H k δ B C p : ℝ} {a : ChordData} {r : Side → ℝ}

theorem arrivals_uni (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (N : ℕ) (r : Side → ℝ)
    (hr : ∀ s, -2 < r s) : ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      ∀ F : BoxData, F.valid N H → arrivals' F k r N B δ H p M := by
  obtain ⟨p, hp, h2⟩ := N11_2Fin.n11_2 k δ B hk hd hB N r hr
  obtain ⟨M, hM, hbd⟩ := arc_bounded' k δ B hk hd hB 2 N
  refine ⟨p, M, hp, hM, fun F hf => ?_⟩
  have hT : F.outer.valid := hf.2.2.1
  have hn : F.outer.n ≤ N := hf.2.2.2.1
  have hΦ := arA_arcs hT F.point
  have eqn : ∀ A, arrival' F A r N B δ H → ∀ t, F.outer.complete (A.A t).d k = arcs k (A.A t).d {F.point} (ArA F.outer F.point) := by
    intro A hA t
    refine complete_arcs hk (hA.1.2.2.2.1 t).1 hT ?_ (hA.2.2.2.2.2.2.1 t)
    cases t
    · exact hA.2.2.2.1
    · exact hA.2.2.2.2.1
  have shl : ∀ A, arrival' F A r N B δ H → A.shieldsAll (· ∈ ArA F.outer F.point) := fun A hA t c a1 a2 a3 a4 =>
    hA.2.2.1 t c a1 a2 a3 ⟨a4.2.1, a4.2.2.1⟩
  have nr : ∀ A, arrival' F A r N B δ H → Near M (F.outer.complete A.before.d k) (F.outer.complete A.alt.d k) := fun A hA => by
    have h1 := (hbd A _ _ hA.1 hΦ (shl A hA)).symm
    have e1 := eqn A hA false
    have e2 := eqn A hA true
    rw [show F.outer.complete A.before.d k = _ from e1, show F.outer.complete A.alt.d k = _ from e2]
    exact h1
  have fin : ∀ A, arrival' F A r N B δ H → IsFiniteMeasure (F.outer.complete A.alt.d k) := fun A hA =>
    ⟨(complete_le hk (hA.1.2.2.2.1 true).1 _).trans_lt ENNReal.one_lt_top⟩
  refine ⟨fun A => lg (F.outer.complete A.before.d k) (F.outer.complete A.alt.d k),
    fun A => good (F.outer.complete A.before.d k) (F.outer.complete A.alt.d k), fun A hA => ?_, fun ε hε => ?_⟩
  · have := fin A hA
    have hv := hA.1.2.2.2.1 true
    exact ⟨complete_le hk hv.1 _, fun h => h2 _ _ hv.1 hv.2.1 hT hn h, lg_spec (nr A hA)⟩
  · obtain ⟨R, hR, htt⟩ := arc_tight' k δ B hk hd hB 2 N (by norm_num) (half_pos hε)
    refine ⟨R, hR, fun A D hA hD hAD hag c hc => ?_⟩
    have := fin A hA
    have h1 := htt A D _ _ hA.1 hD.1 hAD hag hΦ (shl A hA) (shl D hD)
    have e1 := eqn A hA false
    have e2 := eqn D hD false
    have h3 : Near (ε / 2) (F.outer.complete A.before.d k) (F.outer.complete D.before.d k) := by
      rw [show F.outer.complete A.before.d k = _ from e1, show F.outer.complete D.before.d k = _ from e2]
      exact h1
    have h4 := nr D hD
    rw [← hAD] at h4
    beta_reduce at hc ⊢
    rw [← hAD] at hc ⊢
    refine (lg_close h4 h3 c hc).trans_lt ?_
    linarith

/-- **The departures, with constants which do not depend on the box data** (in particular not on the family `F.K`).
The proof is the one of `N11_3Wid.departures`. -/
theorem departures_uni (hMk : Markov) (hRv : Reverse) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (N : ℕ)
    (r : Side → ℝ) (hr : ∀ s, -2 < r s) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ ∀ F : BoxData, F.valid N H → F.fixed.launch ∉ F.box.w → departures' F k r N B δ H p M := by
  obtain ⟨p₁, hp₁, m1⟩ := hMk k δ B hk hd hB N (fun _ => 0) fun _ => by norm_num
  obtain ⟨p₂, hp₂, m2⟩ := hMk k δ B hk hd hB N (r ∘ Side.opp) fun s => hr s.opp
  obtain ⟨M₁, hM₁, rv⟩ := hRv k δ hk hd r hr
  obtain ⟨M₂, hM₂, bd⟩ := arc_bounded' k δ B hk hd hB 1 N
  set C := M₁ + M₂ with hC
  have hC0 : 0 < C := by positivity
  set M := M₂ + (|Real.log p₁| + C) with hM
  have hM0 : 0 < M := by have := abs_nonneg (Real.log p₁); linarith
  refine ⟨Real.exp (-C) * Real.exp (-C) * p₂, M, by positivity, hM0, fun F hf hq => ?_⟩
  have hΦ := front_arcs hf
  have hΨ := rear_arcs hf
  have hfo := meas_frontOf
  set NN : Comparison 1 → Measure BoxRecord := fun A => Nu C k F A.alt.d (arcs k A.before.d F.box.w {c | F.front c}) with hNN
  -- the facts on one input
  have legal : ∀ A, departure' F A r N B δ H → A.alt.d.w.legal := fun A hA => by
    obtain ⟨b, hb, -⟩ := hA.2.2.2.2.1.2
    exact legal_of hr (hA.1.2.2.2.1 true).1.1.1 fun s => (hb s).2
  have ker : ∀ A, departure' F A r N B δ H → ∃ κ, KerOK C p₂ k δ r F A.alt.d κ := fun A hA => by
    have hg : A.alt.d.good := (hA.1.2.2.2.1 true).1
    obtain ⟨b, hb, hG⟩ := hA.2.2.2.2.1.2
    obtain ⟨E, e1, -, e3, e4, e5⟩ := hA.2.2.2.2.2.2
    have n1 : Near M₁ ((A.alt.d.law k).restrict (N11_3Fin.Fwd F)) (((A.alt.d.reverse.law k).map Curve.rev).restrict (N11_3Fin.Fwd F)) :=
      rv A.alt.d b hg hb (N11_3Fin.Fwd F) (meas_Fwd hf) fun c c1 c2 c3 => hG c c1 c2 c3.1 c3.2
    have n2 := bd E F.box.v {c | F.rear c} e1 hΨ e5
    rw [e3, e4] at n2
    have v1 := e1.2.2.2.1 false
    have g1 : A.alt.d.reverse.good := e3 ▸ v1.1
    have g2 : A.alt.d.reverse.bounded N B := e3 ▸ v1.2.1
    obtain ⟨q, q1, q2, q3⟩ := m2 A.alt.d.reverse F.outer F.box.v g1 g2 (N7_1K.legal_check (legal A hA)) hf.2.2.1 hf.2.2.2.1 hΨ.closed
      (fun h => by
        have e : A.alt.d.reverse.goal = A.alt.d.launch := congrArg A.alt.d.f N17_2Ends.exchange_pole
        rw [e, N11_3Fin.alt_launch hA] at h
        exact point_not F (hf.1.2.2 (image_mono (fun _ hz => hz.1) h)))
    exact ker_exists hk hf hg n1 n2 q1 q2 q3
  have near : ∀ A, departure' F A r N B δ H → Near M (arcs k A.before.d F.box.w {c | F.front c})
      ((Tf C k F A.alt.d).map BoxData.frontOf) := fun A hA => by
    have v1 := hA.1.2.2.2.1 true
    obtain ⟨q, q1, q2, q3⟩ := m1 A.alt.d F.small F.box.w v1.1 v1.2.1 (legal A hA) hf.2.2.2.2.1 hf.2.2.2.2.2.1 hΦ.closed
      (by rw [hA.2.2.2.2.1.1]; exact hq)
    have n1 := marg_front hp₁ hk hf v1.1 (legal A hA) q2 q3 hA.2.2.2.2.2.1
    have n2 := bd A F.box.w {c | F.front c} hA.1 hΦ hA.2.2.1
    have n3 : Near C ((Th k F A.alt.d).map BoxData.frontOf) ((Tf C k F A.alt.d).map BoxData.frontOf) := by
      have e : Tf C k F A.alt.d = _ := Tf_eq hk hf v1.1
      rw [e, Measure.map_smul (hf := hfo.aemeasurable)]
      exact Near.scale hC0.le _
    exact n2.symm.trans (n1.symm.trans n3)
  have nearN : ∀ A, departure' F A r N B δ H → Near M (NN A) (Tf C k F A.alt.d) := fun A hA => by
    have h1 := lift_near (Θ := Tf C k F A.alt.d) (f := BoxData.frontOf) (near A hA)
    rwa [lift_self hfo] at h1
  refine ⟨base_finite hk hf,
    chosen C p₂ k δ r F,
    fun A => lg (NN A) (Tf C k F A.alt.d), fun A => good (NN A) (Tf C k F A.alt.d), fun A hA => ?_, fun ε hε => ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := chosen_ok (ker A hA)
    beta_reduce
    unfold BoxData.ambient
    obtain ⟨l1, l2, l3⟩ := lg_spec (nearN A hA)
    have hg : A.alt.d.good := (hA.1.2.2.2.1 true).1
    refine ⟨k1, measurable_lg _ _, ?_, ?_, l3, ?_⟩
    · filter_upwards [k4] with c hc
      refine ⟨k2 c, fun ho => ?_⟩
      exact (ENNReal.ofReal_le_iff_le_toReal ((k2 c).trans_lt ENNReal.one_lt_top).ne).1 (hc ho)
    · rw [k3]
      refine l2.and ?_
      rw [Tf_eq hk hf hg]
      exact Measure.ae_smul_measure (th_admitted hk hf hg (legal A hA) hA.2.2.2.2.1.1) _
    · rw [k3, ← l1.2.2]
      exact restores_of hk hf A (hA.1.2.2.2.1 false).1 (lift_map hfo (near A hA).ac)
  · obtain ⟨R, hR, ht⟩ := arc_tight' k δ B hk hd hB 1 N one_pos (half_pos hε)
    refine ⟨R, hR, fun A D hA hD hAD hag x hx => ?_⟩
    have h1 := ht A D _ _ hA.1 hD.1 hAD hag hΦ hA.2.2.1 hD.2.2.1
    have h2 : Near (ε / 2) (NN A) (NN D) := by
      show Near (ε / 2) (Nu C k F A.alt.d _) (Nu C k F D.alt.d _)
      rw [← hAD]
      exact lift_near h1
    have h3 := nearN D hD
    beta_reduce at hx ⊢
    rw [← hAD] at h3 hx ⊢
    refine (lg_close h3 h2 x hx).trans_lt ?_
    linarith

end IGBlueprint.Lib.N14_1FinTrc
