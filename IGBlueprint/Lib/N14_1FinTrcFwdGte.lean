import IGBlueprint.Lib.N14_1FinTrcFwdSid
import IGBlueprint.Lib.N7_4FinYCH

/-!
# The gate lemma: proof

`cutLU : ordinary k → CutLU k`, `cutL : ordinary k → CutL k`. The two regions with one gate next to the cut are a valid comparison of node 11.1 (`cmp_valid`), and the event is the
kept event (`side`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)
open IGBlueprint.Lib.N14_4 (mapOnTrace measurable_mapOnTrace)
open IGBlueprint.Lib.N11_1Wid (Comparison.valid' Wide n11_1_wide conf_ae)
open IGBlueprint.Lib.Wid (Hh Tall)

attribute [-instance] curveTopology

variable {d d' : ChordData} {h e e' : SphereMap} {a E k B B₁ ρ σ : ℝ} {u v : ℂ → ℝ} {U : Sph → ℝ} {N : ℕ} {V : Set Sph} {A : Set Curve}

theorem reading_symm {p q : Sph} (h1 : d.sameReading d' p q) : d'.sameReading d q p := by
  rcases h1 with h1 | h1 | ⟨s, x, hx, y, hy, h1, h2, h3⟩
  · exact .inl ⟨h1.2, h1.1⟩
  · exact .inr (.inl ⟨h1.2, h1.1⟩)
  · exact .inr (.inr ⟨s, y, hy, x, hx, h2, h1, h3.symm⟩)

/-- The comparison: `d'` first, then `d`. -/
def cmp (d d' : ChordData) (h e e' : SphereMap) (a : ℝ) (V : Set Sph) (A : Set Curve) : Comparison 1 :=
  ⟨fun t => cond t (part d e a) (part d' e' a), setStop (Vs h a V), kp h a V A⟩

theorem psi_cont (hb : Beyond d h e) (ha : 0 < a) : ContinuousOn (Psi h a) (closure half) :=
  (hb.semh.cont.comp (shS_cht (tw_pos ha)).cont (shS_cht (tw_pos ha)).maps).comp N9_3Fin.cht_exchange.cont N9_3Fin.cht_exchange.maps

theorem Vs_closed (hb : Beyond d h e) (ha : 0 < a) (hV : IsClosed V) : IsClosed (Vs h a V) :=
  (psi_cont hb ha).preimage_isClosed_of_isClosed isClosed_closure hV

theorem kp_meas (hb : Beyond d h e) (ha : 0 < a) (hV : IsClosed V) (hA : MeasurableSet A) : MeasurableSet (kp h a V A) := by
  have h1 := setStop_valid (Vs_closed hb ha hV)
  exact h1.1.inter ((N11_3Fin.meas_first (Vs_closed hb ha hV)).inter (N7_4Fin.meas_sub.inter
    (measurable_mapOnTrace isClosed_closure.isCompact (psi_cont hb ha) hA)))

/-- The points which are joined to the start are far from the cut. -/
theorem JoinedU.far (hb : Beyond d h e) (hu : Tfn u E) (hU : Rdg h u U) (h1 : ∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1) {x q : ℝ}
    (hj : JoinedU U (realPt x)) (hq : |q| ≤ 1) : rad E ≤ |x - q| := by
  obtain ⟨K, h2, h3, h4, h5, h6⟩ := hj
  have := far_offU hb.semh hu hU h2 h3 h4 h6 h1 h5 hq
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this

/-- One side of the comparison. -/
theorem one_valid {δ : ℝ} (hb : Beyond d h e) (hi : InjOn e (closure half)) (hN : d.bounded N B) (hu : Tfn u E) (hU : Rdg h u U)
    (h1 : ∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : min δ 1 ≤ a) (hr : Real.exp (2 * tw a) - 1 ≤ rad E)
    (hm : ∀ x : ℝ, 1 ≤ |x| → (e (realPt x) = pole ∨ ∃ m ∈ d.w.marks, e (realPt x) = realPt m) → JoinedU U (realPt x))
    (hc : δ ≤ ‖deriv (localCoord h ∘ Th a) mid‖ / ‖(localCoord h ∘ Th a) mid‖) : N11_1Wid.Partition.valid' (part d e a) N B δ := by
  refine part_valid hb hi hN ha ha1 hδ hr (fun x q hx hq hxq => ?_) hc
  by_contra hn
  have h2 : e (realPt x) = pole ∨ ∃ m ∈ d.w.marks, e (realPt x) = realPt m := by
    by_contra h3
    push Not at h3
    exact hn ⟨h3.1, h3.2⟩
  exact absurd ((hm x hx h2).far hb hu hU h1 hq) (not_le.2 hxq)

/-- **The comparison is valid.** -/
theorem cmp_valid {δ : ℝ} (hC : CutU N B E B₁ ρ d d' h e e' u U v σ) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : min δ 1 ≤ a)
    (hr : Real.exp (2 * tw a) - 1 ≤ rad E) (hc : δ ≤ ‖deriv (localCoord h ∘ Th a) mid‖ / ‖(localCoord h ∘ Th a) mid‖)
    (hV : IsClosed V) (hA : MeasurableSet A) : Comparison.valid' (cmp d d' h e e' a V A) N B δ := by
  have i1 := hC.fst.inj
  have i2 := hC.snd.inj
  have hT := tw_pos ha
  refine ⟨setStop_valid (Vs_closed hC.fst ha hV), kp_meas hC.fst ha hV hA, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun p hp => (psi_eq hC.snd ha hp).trans (psi_eq hC.fst ha hp).symm
  · intro p hp hw
    have hq := N9_3Fin.cht_exchange.maps hp.1
    show d'.sameReading d (e' (shS (tw a) (exchange p))) (e (shS (tw a) (exchange p)))
    rcases half_cases hq with h1 | h1 | ⟨x, h1⟩
    · refine absurd (N17_2Raw.mapsTo_exchange_half h1) ?_
      rw [N3_2.exchange_exchange]; exact hp.2
    · rw [h1]; exact .inr (.inl ⟨hC.snd.top, hC.fst.top⟩)
    · have h2 : 1 ≤ |x| := by
        by_contra h3
        refine hw ?_
        show e' (shS (tw a) (exchange p)) ∈ (part d' e' a).wall
        rw [part_wall ha, h1]
        exact ⟨_, ⟨x, abs_le.1 (not_le.1 h3).le, rfl⟩, rfl⟩
      obtain ⟨y, hy, h3⟩ := Sh_bank hT.le h2
      rw [h1, show shS (tw a) (realPt x) = realPt y from congrArg pt h3]
      exact reading_symm (hC.read y hy)
  · rcases hC.goal with ⟨p, hp, g1, g2⟩ | ⟨g1, g2⟩
    · left
      have h1 : ∃ x : ℝ, 1 ≤ |x| ∧ p = realPt x := by
        rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
        · exact absurd (g1 ▸ hC.fst.sem.up h1) pole_not
        · exact absurd (g1.symm.trans hC.fst.top) (OnePoint.coe_ne_infty _).symm
        · exact ⟨x, by by_contra h1; exact pole_not (g1 ▸ hC.fst.cut x (not_le.1 h1)), rfl⟩
      obtain ⟨x, hx, rfl⟩ := h1
      have h2 : Real.exp (tw a) ≤ ‖R x‖ := by
        by_contra h2
        have hm := R_mem (z := (x : ℂ)) (by simp)
        obtain ⟨q, hq, h3⟩ := J_near hm
        rw [J_R, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
        have h4 := (hC.mark x hx (.inl g1)).far hC.fst hC.tu hC.rdg hC.one hq
        have h5 : Real.exp (tw a) ≤ Real.exp (2 * tw a) := Real.exp_le_exp.2 (by linarith)
        linarith
      obtain ⟨r, hr1, hr2⟩ := (shS_image hT.le (z := (x : ℂ)) (by simp)).2 h2
      refine ⟨exchange r, N9_3Fin.cht_exchange.maps hr1, ?_, ?_⟩
      · show e' (shS (tw a) (exchange (exchange r))) = pole
        rw [N3_2.exchange_exchange, hr2]; exact g2
      · show e (shS (tw a) (exchange (exchange r))) = pole
        rw [N3_2.exchange_exchange, hr2]; exact g1
    · exact .inr ⟨0, in_cap hC.snd i2 ha g2, in_cap hC.fst i1 ha g1⟩
  · rintro (_ | _)
    · exact one_valid hC.snd i2 hC.bdd' hC.tu hC.rdg hC.one ha ha1 hδ hr hC.mark' hc
    · exact one_valid hC.fst i1 hC.bdd hC.tu hC.rdg hC.one ha ha1 hδ hr hC.mark hc
  · exact fun _ z hz => (hC.snd.eq _ (gate_mem ha hz)).trans (hC.fst.eq _ (gate_mem ha hz)).symm
  · rintro _ z ⟨hz, hz'⟩
    obtain ⟨x, hx, h1⟩ := wd_rail ha hz hz'
    show d'.sameReading d (e' (pt (J (wd a z)))) (e (pt (J (wd a z))))
    rw [h1]; exact reading_symm (hC.read x hx)

/-! ### The laws -/

theorem cht_id : Cht id := ⟨continuousOn_id, injOn_id _, mapsTo_id _, fun _ _ => differentiableWithinAt_id⟩

/-- Almost surely the path is in the closed half plane and starts at `0`. -/
theorem ae_path (hk : ordinary k) {w : Word} (hw : w.ready) (hl : w.legal) : ∀ᵐ c ∂chordal k w, c.trace ⊆ closure half ∧ c.start = pt 0 := by
  have hg : (⟨w, id⟩ : ChordData).good := ⟨hw, cht_ext cht_id, by rintro _ ⟨p, hp, rfl⟩; exact hp⟩
  have h1 := N11_3Fin.ae_ends hk hg hl
  have e : (⟨w, id⟩ : ChordData).law k = chordal k w := by
    show (chordal k w).map (fun c => c.map id) = _
    simp only [N1_1.map_id]; exact Measure.map_id
  rw [e] at h1
  filter_upwards [N11_3Fin.ae_trace_half hk hw, h1] with c h2 h3 using ⟨h2, h3.1⟩

/-- The law of the event is the kept mass. -/
theorem law_kept (hk : ordinary k) (hb : Beyond d h e) (hi : InjOn e (closure half)) (ha : 0 < a) (hu : Tfn u E) (hU : Rdg h u U)
    (h1 : ∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1) (hr : Real.exp (2 * tw a) - 1 ≤ rad E) (hV : IsClosed V) (hAm : MeasurableSet A)
    (hA : ∀ c ∈ A, c.finish ∈ V ∧ ∀ p ∈ c.trace, ext u p = 0)
    (hm : AEMeasurable ((part d e a).read (setStop (Vs h a V))) (chordal k d.w)) :
    d.law k {c | c.through V ∈ A} = (((part d e a).records k (setStop (Vs h a V))).restrict (kp h a V A)) univ := by
  have hK := kp_meas hb ha hV hAm
  have hf : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hb.good.2.1.2 (N11_3Fin.ae_trace_half hk hb.good.1)
  have hS : MeasurableSet {c : Curve | c.through V ∈ A} := N37_3.measurable_through hV hAm
  show (chordal k d.w).map (fun c => c.map d.f) _ = (((chordal k d.w).restrict {c | (part d e a).confined (setStop (Vs h a V)) c}).map
    ((part d e a).read (setStop (Vs h a V)))).restrict (kp h a V A) univ
  have hm' := hm.mono_measure (Measure.restrict_le_self (s := {c | (part d e a).confined (setStop (Vs h a V)) c}))
  rw [Measure.map_apply_of_aemeasurable hf hS, Measure.restrict_apply_univ, Measure.map_apply_of_aemeasurable hm' hK,
    Measure.restrict_apply₀ (hm'.nullMeasurable hK)]
  refine measure_congr ?_
  filter_upwards [ae_path hk hb.good.1 hb.legal] with c hc
  exact propext ((side hb hi ha hu hU h1 hr hV hA hc.1 hc.2).trans and_comm)

/-- **The gate lemma.** -/
theorem cutLU (hk : ordinary k) : CutLU k := by
  intro N B E B₁ ρ hB
  have hπ := Real.pi_pos
  by_cases hE : 0 ≤ E
  swap
  · exact ⟨1, ENNReal.one_ne_top, fun d d' h e e' u U v σ hC => absurd hC.tu.nonneg hE⟩
  -- the size of the gate
  set τ := Real.log (1 + rad E) with hτ
  have hr0 := rad_pos E
  have hτ0 : 0 < τ := Real.log_pos (by linarith)
  have hτe : Real.exp τ = 1 + rad E := Real.exp_log (by linarith)
  set a := min 1 (τ / (8 * π)) with ha
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have hr : Real.exp (2 * tw a) - 1 ≤ rad E := by
    have h1 : 2 * tw a ≤ τ := by
      have h2 : a ≤ τ / (8 * π) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      unfold tw; linarith
    have := Real.exp_le_exp.2 h1
    linarith
  obtain ⟨c, hc0, hc⟩ := centre (E := E) (B := max B₁ 1) (ρ := max ρ 0) (τ := τ) (a := a) hE (by positivity) (le_max_right _ _) hτ0 ha0
  set δ := min c a with hδ
  have hδ0 : 0 < δ := lt_min hc0 ha0
  obtain ⟨M, g, ok, m, hM, hW, -⟩ := n11_1_wide k δ B hk hδ0 hB 1 N
  refine ⟨ENNReal.ofReal (Real.exp M), ENNReal.ofReal_ne_top, fun d d' h e e' u U v σ hC V hV A hAm hA => ?_⟩
  -- the derivative at the centre
  have hrail : ∀ x ∈ Ioo 1 (Real.exp τ), ∀ s : ℝ, |s| ≤ 1 → |s| * x = |s * x| → |s * x - s| ≤ |x - 1| → ¬ JoinedU U (realPt (s * x)) := by
    intro x hx s hs _ h2 hj
    have h3 := hj.far hC.fst hC.tu hC.rdg hC.one hs
    rw [abs_of_pos (by linarith [hx.1] : 0 < x - 1)] at h2
    linarith [hx.2]
  have hs1 : |σ| = 1 := by rcases hC.sgn with h1 | h1 <;> rw [h1] <;> simp
  have hs2 : ∀ x : ℝ, |σ * x - σ| = |x - 1| := fun x => by rw [show σ * x - σ = σ * (x - 1) by ring, abs_mul, hs1, one_mul]
  have hcen := hc h v σ hC.fst.semh hC.tv (fun z => (hC.grad z).trans (le_max_left _ _)) (fun z hz => (hC.supp z hz).trans (le_max_left _ _)) hC.sgn
    (fun x hx => (hC.low x hx.1).resolve_right (hrail x hx σ hs1.le (by rw [abs_mul, abs_of_pos (by linarith [hx.1] : 0 < x)]) (hs2 x).le))
    (fun x hx => (hC.high x hx.1).resolve_right (by
      have := hrail x hx (-σ) (by rw [abs_neg]; exact hs1.le) (by rw [abs_mul, abs_of_pos (by linarith [hx.1] : 0 < x)])
        (by rw [show -σ * x - -σ = -(σ * x - σ) by ring, abs_neg]; exact (hs2 x).le)
      rwa [show -σ * x = -(σ * x) by ring] at this))
  -- node 11.1
  have hδa : min δ 1 ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hval := cmp_valid hC ha0 (min_le_left _ _) hδa hr ((min_le_left _ _).trans hcen) hV hAm
  obtain ⟨hden, -, -, hok, hbd⟩ := hW _ hval
  have hmeas : ∀ t, AEMeasurable (((cmp d d' h e e' a V A).A t).read (setStop (Vs h a V))) (chordal k ((cmp d d' h e e' a V A).A t).d.w) := fun t => by
    have h0 : 0 < min δ 1 := lt_min hδ0 one_pos
    let _ : Tall := ⟨1 / min δ 1, (one_le_div h0).2 (min_le_right _ _)⟩
    have hH : Hh * min δ 1 = 1 := one_div_mul_cancel h0.ne'
    exact (conf_ae hH hδ0 hval hk t).1
  have e1 := law_kept hk hC.fst hC.fst.inj ha0 hC.tu hC.rdg hC.one hr hV hAm hA (hmeas true)
  have e2 := law_kept hk hC.snd hC.snd.inj ha0 hC.tu hC.rdg hC.one hr hV hAm hA (hmeas false)
  rw [e1, e2]
  show ((cmp d d' h e e' a V A).law k true) univ ≤ _ * ((cmp d d' h e e' a V A).law k false) univ
  rw [hden.2.2]
  unfold weight
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_const]
  refine lintegral_mono_ae (hok.mono fun c hc' => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  exact (le_abs_self _).trans (hbd c hc')

/-- **The gate lemma** with a function on the plane. -/
theorem cutL (hk : ordinary k) : CutL k := by
  intro N B E B₁ ρ hB
  obtain ⟨M, hM, h⟩ := cutLU hk N B E B₁ ρ hB
  exact ⟨M, hM, fun d d' h' e e' u v σ hC V hV _ A => h d d' h' e e' u (fun p => ext u (h' p)) v σ
    ⟨hC.fst, hC.snd, hC.bdd, hC.bdd', hC.tu, .self hC.fst.semh hC.tu, hC.one, hC.tv, hC.grad, hC.supp, hC.sgn, hC.low, hC.high, hC.mark, hC.mark',
      hC.read, hC.goal⟩ V hV A⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
