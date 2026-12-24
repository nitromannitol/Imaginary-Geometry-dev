import IGBlueprint.Lib.N11_3Wid

/-!
# Node 11.3 with another clause for the room after a rear segment: departures

`departures'` of `N11_3WidDefs` and its proof (`N11_3FinDep`, `N11_3WidDep`) with a relation `Rt` in place of `Tube.beyond` in
`BoxData.openRoute`. The first fact on chords is then needed for `Rt` too (`MarkovR Rt`), at the rear segments only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_3Rmu

open IGBlueprint IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_3Wid
open IGBlueprint.Lib.N11_1Wid

variable (Rt : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop)

/-- `N11_3Fin.Markov` with `Rt` in place of `Tube.beyond`. -/
def MarkovR : Prop := ∀ (k δ B : ℝ), ordinary k → 0 < δ → 0 < B → ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) →
  ∃ p : ℝ, 0 < p ∧ ∀ (d : ChordData) (T : Tube) (Z : Set Sph), d.good → d.bounded N B → d.w.legal → T.valid → T.n ≤ N →
    IsClosed Z → d.goal ∉ Z → ∃ q : Curve → ℝ≥0∞, Measurable q ∧
      (∀ S, MeasurableSet S → ∫⁻ y in S, q y ∂((d.law k).map fun c => c.through Z) ≤
        d.law k {z | z.through Z ∈ S ∧ T.follows (z.after (z.through Z))}) ∧
      ∀ᵐ y ∂((d.law k).map fun c => c.through Z), y.finish ∈ Z → y.start ∉ Z → Rt T d r δ y → ENNReal.ofReal p ≤ q y

/-- `N11_3Wid.departures'` with `Rt` in place of `Tube.beyond` in `BoxData.openRoute`. -/
def departuresR (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  IsFiniteMeasure (F.base k) ∧
  ∃ (E : ChordData → Curve → Measure OutsideAux)
    (g : Comparison 1 → BoxRecord → ℝ) (ok : Comparison 1 → Set BoxRecord),
    (∀ A, departure' F A r N B δ H →
      Measurable (E A.alt.d) ∧ Measurable (g A) ∧
      (∀ᵐ c ∂F.base k, E A.alt.d c univ ≤ 1 ∧
        ((∀ u, F.rear u → F.segment u = c → Rt F.outer A.alt.d.reverse (r ∘ Side.opp) δ u) →
          p ≤ (E A.alt.d c).real univ)) ∧
      (∀ᵐ x ∂F.ambient k A E, x ∈ ok A ∧ F.admitted x) ∧
      (∀ x ∈ ok A, |g A x| ≤ M) ∧
      F.restores k A (weight (F.ambient k A E) (Real.exp ∘ g A))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, departure' F A r N B δ H → departure' F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ x ∈ ok A ∩ ok D, |g A x - g D x| < ε

variable {D : BoxData} {N : ℕ} {H k δ C p : ℝ} {a : ChordData} {r : Side → ℝ}

/-- What the kernel of the auxiliary chord has to satisfy. -/
def KerOKR (C p k δ : ℝ) (r : Side → ℝ) (D : BoxData) (a : ChordData) (κ : Curve → Measure OutsideAux) : Prop :=
  Measurable κ ∧ (∀ x, κ x univ ≤ 1) ∧ joint (D.base k) κ = Tf C k D a ∧
    ∀ᵐ c ∂D.base k, (∀ u, D.rear u → D.segment u = c → Rt D.outer a.reverse (r ∘ Side.opp) δ u) →
      ENNReal.ofReal (Real.exp (-C) * Real.exp (-C) * p) ≤ κ c univ

theorem ker_existsR {M₁ M₂ : ℝ} (hk : ordinary k) (hD : D.valid N H) (ha : a.good)
    (h1 : Near M₁ ((a.law k).restrict (Fwd D)) (((a.reverse.law k).map Curve.rev).restrict (Fwd D)))
    (h2 : Near M₂ (arcs k D.fixed D.box.v {c | D.rear c}) (arcs k a.reverse D.box.v {c | D.rear c}))
    {q : Curve → ℝ≥0∞} (hqm : Measurable q)
    (hq : ∀ S, MeasurableSet S → ∫⁻ y in S, q y ∂((a.reverse.law k).map fun c => c.through D.box.v) ≤
        a.reverse.law k {z | z.through D.box.v ∈ S ∧ D.outer.follows (z.after (z.through D.box.v))})
    (hlow : ∀ᵐ y ∂((a.reverse.law k).map fun c => c.through D.box.v), y.finish ∈ D.box.v → y.start ∉ D.box.v →
      Rt D.outer a.reverse (r ∘ Side.opp) δ y → ENNReal.ofReal p ≤ q y) :
    ∃ κ, KerOKR Rt (M₁ + M₂) p k δ r D a κ := by
  have hf := base_finite hk hD
  obtain ⟨b1, b2⟩ := marg_base hk hD h1 h2
  set C := M₁ + M₂ with hC
  set c₀ := ENNReal.ofReal (Real.exp (-C)) with hc₀
  have hΨ := rear_arcs hD
  have eT := Tf_eq (C := C) hk hD ha
  have hle : (Tf C k D a).map Prod.fst ≤ D.base k := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [eT, Measure.map_smul (hf := measurable_fst.aemeasurable), Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul_right (Measure.le_iff'.1 b1 S) _).trans ?_
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm c₀, hc₀, ex_mul_neg, one_mul]
  obtain ⟨κ, k1, k2, k3, k4⟩ := dominated hle
  refine ⟨κ, k1, k2, k3, ?_⟩
  have hη : IsFiniteMeasure (arcs k D.fixed D.box.v {c | D.rear c}) := by
    have := law_prob hk hD.2.2.2.2.2.2.2.2.1
    unfold arcs; infer_instance
  have hm : Measurable fun c => κ c univ := (Measure.measurable_coe MeasurableSet.univ).comp k1
  have key := fibre_low (η := arcs k D.fixed D.box.v {c | D.rear c}) (f := D.segment) (meas_segment hD) hqm hm (c := c₀ * c₀)
    (p := ENNReal.ofReal p) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (fun S hS => ?_)
    (Q := fun u => Rt D.outer a.reverse (r ∘ Side.opp) δ u) (R := fun u => D.rear u)
    (O := fun c => ∀ u, D.rear u → D.segment u = c → Rt D.outer a.reverse (r ∘ Side.opp) δ u) ?_
    (ae_restrict_mem hΨ.meas) (fun x hx u hu e => hx u hu e)
  · have e : ENNReal.ofReal (Real.exp (-C) * Real.exp (-C) * p) = c₀ * c₀ * ENNReal.ofReal p := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [e]; exact key
  · have e1 : ∫⁻ x in S, κ x univ ∂((arcs k D.fixed D.box.v {c | D.rear c}).map D.segment) = (Tf C k D a).map Prod.fst S := k4 S hS
    rw [e1, eT, Measure.map_smul (hf := measurable_fst.aemeasurable), Measure.smul_apply, smul_eq_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul_right (b2 q hqm hq S hS) _).trans ?_
    rw [← mul_assoc, mul_comm c₀, hc₀, ex_mul_neg, one_mul]
  · have h3 : ∀ᵐ u ∂arcs k a.reverse D.box.v {c | D.rear c}, Rt D.outer a.reverse (r ∘ Side.opp) δ u → ENNReal.ofReal p ≤ q u := by
      filter_upwards [ae_restrict_mem hΨ.meas, ae_restrict_of_ae hlow] with u hu h3
      exact h3 (hΨ.fin _ hu) (hΨ.st _ hu)
    exact h2.ac.ae_le h3

/-- The chosen kernel of the auxiliary chord. -/
def chosenR (C p k δ : ℝ) (r : Side → ℝ) (D : BoxData) (a : ChordData) : Curve → Measure OutsideAux :=
  if h : ∃ κ, KerOKR Rt C p k δ r D a κ then h.choose else fun _ => 0

theorem chosen_okR (h : ∃ κ, KerOKR Rt C p k δ r D a κ) : KerOKR Rt C p k δ r D a (chosenR Rt C p k δ r D a) := by
  have e : chosenR Rt C p k δ r D a = h.choose := dite_eq_left h
  rw [e]; exact h.choose_spec

/-- **The departures.** The auxiliary point must not lie on `w`. -/
theorem departuresR_of (hMk : Markov) (hMkR : MarkovR Rt) (hRv : Reverse) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (N : ℕ)
    (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) (hq : F.fixed.launch ∉ F.box.w) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ departuresR Rt F k r N B δ H p M := by
  obtain ⟨p₁, hp₁, m1⟩ := hMk k δ B hk hd hB N (fun _ => 0) fun _ => by norm_num
  obtain ⟨p₂, hp₂, m2⟩ := hMkR k δ B hk hd hB N (r ∘ Side.opp) fun s => hr s.opp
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
  have ker : ∀ A, departure' F A r N B δ H → ∃ κ, KerOKR Rt C p₂ k δ r F A.alt.d κ := fun A hA => by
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
        rw [e, N11_3Wid.alt_launch hA] at h
        exact point_not F (hf.1.2.2 (image_mono (fun _ hz => hz.1) h)))
    exact ker_existsR Rt hk hf hg n1 n2 q1 q2 q3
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
    chosenR Rt C p₂ k δ r F,
    fun A => lg (NN A) (Tf C k F A.alt.d), fun A => good (NN A) (Tf C k F A.alt.d), fun A hA => ?_, fun ε hε => ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := chosen_okR Rt (ker A hA)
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

end IGBlueprint.Lib.N11_3Rmu
