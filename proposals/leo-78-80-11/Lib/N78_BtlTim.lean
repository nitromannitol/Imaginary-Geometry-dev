import IGBlueprint.Lib.N78_BtlGap
import IGBlueprint.Lib.N78_BdsFin

/-!
# Node 78.1, `TailReads`: from the time of a lift to the time of the observed line

`tail_time`: the clock from the tail of a path to the line. `reads_of_mono`: a monotone time is strictly monotone, as no arc of angles is
mapped to one point. `reads_of_seen`: the edge read on a translate of a lift is read on the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N78_Btl

open IGBlueprint IGBlueprint.E3 N78_Bds

/-- `E` is read on the line `k` over `S`. -/
def Seen (k : ℝ → ℂ) (E : ℝ → Sph) (S : Set ℝ) : Prop :=
  ∃ σ : ℝ → ℝ, ContinuousOn σ S ∧ InjOn σ S ∧ ∀ s ∈ S, σ s ∈ Ioo (0 : ℝ) 1 ∧ E s = pt (Complex.exp (k (N29_5Fin.lt (σ s))))

theorem tail_time {A B : Curve} {a : ℝ} (h1 : a < 1) (hf : B.finish = A.run a) :
    ∃ ψ : ℝ → ℝ, MonotoneOn ψ (Icc a 1) ∧ ContinuousOn ψ (Icc a 1) ∧ MapsTo ψ (Icc a 1) (Icc 0 1) ∧
      ∀ t ∈ Icc a 1, (B.join (A.part a 1)).run (ψ t) = A.run t := by
  have hpos : 0 < 1 - a := sub_pos.2 h1
  have hst : B.finish = (A.part a 1).start := hf.trans (N1_1J.part_start A a 1).symm
  obtain ⟨χ, c1, c2, c3, -, -, -, c7⟩ := N11_1FinFin.clock_exists (F := fun s => A.run (a + (1 - a) * s))
    ((N17_2Window.continuous_run A).comp (by fun_prop)).continuousOn
  obtain ⟨ω, w1, w2, w3, -, -, -, w7⟩ := N11_1FinFin.clock_exists (F := N1_1J.joinF B (A.part a 1)) (N1_1J.continuous_joinF hst).continuousOn
  have m1 : MapsTo (fun t : ℝ => (t - a) / (1 - a)) (Icc a 1) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg (sub_nonneg.2 ht.1) hpos.le, (div_le_one hpos).2 (by linarith [ht.2])⟩
  have m2 : MapsTo (fun v : ℝ => (v + 1) / 2) (Icc 0 1) (Icc 0 1) := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hj : ∀ v ∈ Icc (0 : ℝ) 1, N1_1J.joinF B (A.part a 1) ((v + 1) / 2) = (A.part a 1).run v := by
    intro v hv
    unfold N1_1J.joinF
    rcases hv.1.eq_or_lt with h | h
    · subst h
      have : B.run 1 = (A.part a 1).run 0 := hst
      norm_num [this]
    · rw [ite_eq_right (by linarith)]
      congr 1; ring
  refine ⟨fun t => ω ((χ ((t - a) / (1 - a)) + 1) / 2), fun s hs t ht hst' => ?_, ?_, fun t ht => w3 (m2 (c3 (m1 ht))), fun t ht => ?_⟩
  · refine w1 (m2 (c3 (m1 hs))) (m2 (c3 (m1 ht))) ?_
    have := c1 (m1 hs) (m1 ht) (div_le_div_of_nonneg_right (by linarith) hpos.le)
    linarith
  · have k1 : ContinuousOn (fun t : ℝ => χ ((t - a) / (1 - a))) (Icc a 1) := c2.comp (by fun_prop) m1
    exact w2.comp ((k1.add continuousOn_const).div_const 2) fun t ht => m2 (c3 (m1 ht))
  · have e : B.join (A.part a 1) = Curve.ofFun (N1_1J.joinF B (A.part a 1)) := rfl
    have e' : A.part a 1 = Curve.ofFun fun s => A.run (a + (1 - a) * s) := rfl
    show (B.join (A.part a 1)).run (ω _) = _
    rw [e, w7 _ (m2 (c3 (m1 ht))), hj _ (c3 (m1 ht))]
    conv_lhs => rw [e']
    rw [c7 _ (m1 ht)]
    congr 1; field_simp; ring

variable {e : Exp} {m : Curve × Curve}

theorem reads_of_mono (h : N78_Dec.Fine e m) {a b : ℝ} (j : Bool) {τ : ℝ → ℝ} (hc : ContinuousOn τ (Ioo a b))
    (hm : MonotoneOn τ (Ioo a b) ∨ AntitoneOn τ (Ioo a b))
    (hr : ∀ y ∈ Ioo a b, τ y ∈ Ico (0 : ℝ) 1 ∧ (Datum.lineOf m j).run (τ y) = Datum.edge e m y) : Reads e m (Ioo a b) := by
  have hne : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u < v → τ u ≠ τ v := by
    intro u hu v hv huv he
    refine edge_not_const h (x := (u + v) / 2) (r := (v - u) / 2) (by linarith) (h.ne_pole j (hr u hu).1) fun s hs => ?_
    have hs' : s ∈ Ioo a b := ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hv.2]⟩
    have h1 : τ s = τ u := by
      rcases hm with hm | hm
      · exact le_antisymm (he ▸ hm hs' hv (by linarith [hs.2])) (hm hu hs' (by linarith [hs.1]))
      · exact le_antisymm (hm hu hs' (by linarith [hs.1])) (he ▸ hm hs' hv (by linarith [hs.2]))
    rw [← (hr s hs').2, h1]
  exact ⟨j, τ, hc, hm.imp (fun q u hu v hv huv => lt_of_le_of_ne (q hu hv huv.le) (hne u hu v hv huv))
    fun q u hu v hv huv => lt_of_le_of_ne (q hu hv huv.le) (hne u hu v hv huv).symm, hr⟩

theorem line_of (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Datum.lineOf (two e x γ) j = line e x γ j := by
  cases j <;> rfl

theorem reads_of_seen {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) {j : Bool} {c : Passage} (hl : c.lifts (pr x j)) (n : ℤ)
    {a b : ℝ} (hs : Seen (deck n ∘ c.pos) (Datum.edge e (two e x γ)) (Ioo a b)) : Reads e (two e x γ) (Ioo a b) := by
  have hF : N78_Dec.Fine e (two e x γ) := N78_Dec.fine_of_base (q := (x, γ)) hB
  obtain ⟨σ, s1, s2, s3⟩ := hs
  obtain ⟨κ, k1, k2, k3⟩ := lift_time hl
  have hb := hB
  obtain ⟨p1, p2, -, -, -, -, hc, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, -, hfin, -, -, -, hU, ⟨t', ht', hte⟩, -⟩ := hc j
  obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec hfin
  have hend : (pr x j).run 1 = pole := by cases j; exacts [p1.2.1, p2.2.1]
  have a3 : arrive e x γ j < 1 := by
    refine lt_of_le_of_ne a1.2 fun q => ?_
    have h1 := hF.ne_pole j (Ioo_subset_Ico_self (hF.arc j ht'))
    rw [line_of, hte, ← a2] at h1
    exact h1 (by show (pr x j).run (arrive e x γ j) = pole; rw [q, hend])
  obtain ⟨ψ, q1, q2, q3, q4⟩ := tail_time (A := pr x j) (B := aux e x γ j) a3 a2.symm
  have hv : ∀ y ∈ Ioo a b, (pr x j).run (κ (σ y)) = Datum.edge e (two e x γ) y := fun y hy => by
    rw [(k3 _ (s3 y hy).1).2, (s3 y hy).2, Function.comp_apply, N29_5Fin.exp_deck]
  have hm : MapsTo (fun y => κ (σ y)) (Ioo a b) (Icc (arrive e x γ j) 1) := fun y hy => by
    refine ⟨?_, (k3 _ (s3 y hy).1).1.2⟩
    by_contra hcon
    exact edge_off hF y (hv y hy ▸ hU (mem_image_of_mem _ ⟨(k3 _ (s3 y hy).1).1.1, not_le.1 hcon⟩))
  have hσ : StrictMonoOn σ (Ioo a b) ∨ StrictAntiOn σ (Ioo a b) := by
    rcases lt_or_ge a b with hab | hab
    · exact ContinuousOn.strictMonoOn_of_injOn_Ioo hab s1 s2
    · exact Or.inl fun u hu => absurd (hu.1.trans hu.2) (not_lt.2 hab)
  refine reads_of_mono hF j (τ := fun y => ψ (κ (σ y))) (q2.comp (k2.comp s1 fun y hy => (s3 y hy).1) hm) ?_ fun y hy => ?_
  · refine hσ.imp (fun q u hu v hv huv => ?_) fun q u hu v hv huv => ?_
    · exact q1 (hm hu) (hm hv) (k1 (s3 u hu).1 (s3 v hv).1 (q.monotoneOn hu hv huv))
    · exact q1 (hm hv) (hm hu) (k1 (s3 v hv).1 (s3 u hu).1 (q.antitoneOn hu hv huv))
  · have h1 : (line e x γ j).run (ψ (κ (σ y))) = Datum.edge e (two e x γ) y := (q4 _ (hm hy)).trans (hv y hy)
    have h2 := q3 (hm hy)
    refine ⟨⟨h2.1, lt_of_le_of_ne h2.2 fun q => ?_⟩, by rw [line_of]; exact h1⟩
    rw [q, ← line_of] at h1
    have h3 : (Datum.lineOf (two e x γ) j).run 1 = pole := hF.fin j
    rw [h3, (s3 y hy).2] at h1
    exact OnePoint.infty_ne_coe _ h1

end IGBlueprint.Lib.N78_Btl
