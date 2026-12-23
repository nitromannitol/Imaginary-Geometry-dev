import IGBlueprint.Lib.N11_3FinDep
import IGBlueprint.Lib.N11_3WidTrn

/-! # Node 11.3 for wider gates: departures

A copy of the proof in `N11_3FinDep` with the arcs of `N11_3WidTrn`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_3Wid

open IGBlueprint IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N11_1Wid

variable {A' : Comparison 1} {D : BoxData} {N : ℕ} {H k δ B C p : ℝ} {a : ChordData} {r : Side → ℝ}

/-- The chord of the second partition starts at the end point too. -/
theorem alt_launch (hA : departure' D A' r N B δ H) : A'.alt.d.launch = D.point := by
  obtain ⟨h1, -, -, h4, -⟩ := hA
  have e := h1.2.2.1.1 (show pt 0 ∈ closure half by simpa [realPt] using N9_8.realPt_mem_closure_half 0)
  have c1 : A'.before.core (pt 0) = pt 0 := (h1.2.2.2.1 false).2.2.2.2.1.1.2.1
  have c2 : A'.alt.core (pt 0) = pt 0 := (h1.2.2.2.1 true).2.2.2.2.1.1.2.1
  have e' : A'.before.d.f (A'.before.core (pt 0)) = A'.alt.d.f (A'.alt.core (pt 0)) := e
  rw [c1, c2] at e'
  exact e'.symm.trans h4

/-- **The departures.** The auxiliary point must not lie on `w`. -/
theorem departures (hMk : Markov) (hRv : Reverse) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (N : ℕ)
    (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) (hq : F.fixed.launch ∉ F.box.w) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ departures' F k r N B δ H p M := by
  obtain ⟨p₁, hp₁, m1⟩ := hMk k δ B hk hd hB N (fun _ => 0) fun _ => by norm_num
  obtain ⟨p₂, hp₂, m2⟩ := hMk k δ B hk hd hB N (r ∘ Side.opp) fun s => hr s.opp
  obtain ⟨M₁, hM₁, rv⟩ := hRv k δ hk hd r hr
  obtain ⟨M₂, hM₂, bd⟩ := arc_bounded' k δ B hk hd hB 1 N
  set C := M₁ + M₂ with hC
  have hC0 : 0 < C := by positivity
  set M := M₂ + (|Real.log p₁| + C) with hM
  have hM0 : 0 < M := by have := abs_nonneg (Real.log p₁); linarith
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
    have n1 : Near M₁ ((A.alt.d.law k).restrict (Fwd F)) (((A.alt.d.reverse.law k).map Curve.rev).restrict (Fwd F)) :=
      rv A.alt.d b hg hb (Fwd F) (meas_Fwd hf) fun c c1 c2 c3 => hG c c1 c2 c3.1 c3.2
    have n2 := bd E F.box.v {c | F.rear c} e1 hΨ e5
    rw [e3, e4] at n2
    have v1 := e1.2.2.2.1 false
    have g1 : A.alt.d.reverse.good := e3 ▸ v1.1
    have g2 : A.alt.d.reverse.bounded N B := e3 ▸ v1.2.1
    obtain ⟨q, q1, q2, q3⟩ := m2 A.alt.d.reverse F.outer F.box.v g1 g2 (N7_1K.legal_check (legal A hA)) hf.2.2.1 hf.2.2.2.1 hΨ.closed
      (fun h => by
        have e : A.alt.d.reverse.goal = A.alt.d.launch := congrArg A.alt.d.f N17_2Ends.exchange_pole
        rw [e, alt_launch hA] at h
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
  refine ⟨Real.exp (-C) * Real.exp (-C) * p₂, M, by positivity, hM0, base_finite hk hf,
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

end IGBlueprint.Lib.N11_3Wid
