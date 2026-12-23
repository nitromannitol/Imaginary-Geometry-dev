import IGBlueprint.Lib.N11_1RepAsmC
import IGBlueprint.Lib.N11_1WidRAsmB
import IGBlueprint.Lib.N11_1WidRBank

/-! # Node 11.1 for wider gates with bank means: the statement from the nine remaining ones -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Wid.N11_1Rep

open IGBlueprint.Lib.N11_1Rep

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.N11_1FinDefs (log_near af_triangle agrees_mono)
open IGBlueprint.Lib.Wid.N11_1FinDefs (obs initial measurable_obs nearby_congr)

variable {n N : ℕ} {k δ B : ℝ}

theorem Law.prob' {P : Partition n} (hP : P.valid N B δ) {e : Curve} {K : Measure HField} {m : ℂ → ℝ}
    (h : Law k P e K m) : IsProbabilityMeasure (K.map (obs k P)) :=
  haveI := h.prob
  (Measure.isProbabilityMeasure_map_iff (measurable_obs hP).aemeasurable).2 inferInstance

theorem agrees_refl {P : Partition n} (h : P.valid N B δ) (Z : Region) : P.d.agrees P.d Z := by
  have key : ∀ u ∈ closure half \ half, P.d.f u ∈ Z → P.d.matchesAt P.d u := fun u hu _ => by
    refine ⟨u, hu, rfl, ?_, ?_⟩
    · rcases closure_pt subset_rfl hu.1 hu.2 with e | ⟨x, e⟩
      · exact Or.inl ⟨e, e⟩
      · refine Or.inr ?_
        rcases lt_trichotomy x 0 with hx | hx | hx
        · exact Or.inr ⟨.left, x, by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith, x,
            by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith, e, e, rfl⟩
        · refine Or.inl ?_
          rw [hx] at e
          exact ⟨by simpa using e, by simpa using e⟩
        · exact Or.inr ⟨.right, x, by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith, x,
            by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith, e, e, rfl⟩
    · refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨a, b⟩ := f_nc h (mem_image_of_mem P.d.f hz)
      exact (h.1.2.1.1.2.2.1.injOn a hz b).symm
  exact ⟨rfl, key, key⟩

/-- **The statement from the nine remaining ones.** -/
theorem n11_1_from (H : All) (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (n N : ℕ) :
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve)
      (m : Comparison n → Bool → Curve → ℂ → ℝ),
    0 < M ∧
    (∀ C : Comparison n, C.valid N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      bankMeans C k (ok C) (m C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, E.valid N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
        (∀ t, bankMatch k (C.before.nearby R) (C.A t) (E.A t) c e (m C t c) (m E t e)) →
          |g C c - g E e| < ε := by
  obtain ⟨c, hc, hcu⟩ := H.unif H.start k δ B n N hk hd hB
  choose! g ok K m h1 h2 h3 h4 h5 using
    fun (C : Comparison n) (hC : C.valid N B δ) => exists_ratio H hk hd hC
  -- the initial laws
  have hZ : ∀ P : Partition n, P.valid N B δ →
      Law k P (Curve.const (pt 0)) (P.d.w.field k) (P.d.w.mean k) := fun P hP =>
    (H.read H.conv k δ B n N hk hd P never hP never_valid).2.2.1
  have low : ∀ (C : Comparison n) (hC : C.valid N B δ), ∀ e ∈ ok C,
      c ≤ af (initial k (C.A false)) ((K C true e).map (obs k (C.A true))) ∧
      c ≤ af (initial k (C.A true)) ((K C false e).map (obs k (C.A false))) := fun C hC e he => by
    have hv := hC.2.2.2.1
    refine ⟨hcu C hC _ _ _ _ _ _ (hZ _ (hv false)) ((h5 C hC e he).1 true), ?_⟩
    rw [af_comm]
    exact hcu C hC _ _ _ _ _ _ ((h5 C hC e he).1 false) (hZ _ (hv true))
  refine ⟨4 * (1 / c), g, ok, m, by positivity, fun C hC => ⟨h1 C hC, h2 C hC, h3 C hC, h4 C hC,
    fun e he => ?_⟩, fun ε hε => ?_⟩
  · have hv := hC.2.2.2.1
    obtain ⟨l0, l1⟩ := low C hC e he
    have p := fun t => ((h5 C hC e he).1 t).prob' (hv t)
    have z : ∀ t, IsProbabilityMeasure (initial k (C.A t)) := fun t => (hZ _ (hv t)).prob' (hv t)
    have pt := p true; have pf := p false; have zt := z true; have zf := z false
    have u0 := af_le_one (initial k (C.A false)) ((K C true e).map (obs k (C.A true)))
    have u1 := af_le_one (initial k (C.A true)) ((K C false e).map (obs k (C.A false)))
    have := log_close (s := 1) (x' := 0) (a0' := 1) (a1' := 1) hc l0 l1 (l0.trans u0) (l0.trans u0)
      (h5 C hC e he).2 (by simp) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [sub_zero] at this
  obtain ⟨η, hη, hηs⟩ : ∃ η : ℝ, 0 < η ∧ 4 * (2 * √(2 * η) / c) < ε := by
    refine ⟨(ε * c / 16) ^ 2 / 2, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.sqrt_sq (by positivity)]
    rw [show 4 * (2 * (ε * c / 16) / c) = ε / 2 by field_simp; norm_num]
    linarith
  obtain ⟨R, hR, hnear⟩ := H.near k δ B n N hk hd hB η hη
  refine ⟨R, hR, fun C hC e he => ⟨fun hdis => ?_, fun E hE hag e' he' _ hb => ?_⟩⟩
  · have hv := hC.2.2.2.1
    obtain ⟨l0, l1⟩ := low C hC e he
    have p := fun t => ((h5 C hC e he).1 t).prob' (hv t)
    have z : ∀ t, IsProbabilityMeasure (initial k (C.A t)) := fun t => (hZ _ (hv t)).prob' (hv t)
    have pt := p true; have pf := p false; have zt := z true; have zf := z false
    have hph : ∀ t, (C.A t).physical e = (C.A false).physical e ∧
        (C.A t).nearby R = (C.A false).nearby R := fun t => by
      cases t
      · exact ⟨rfl, rfl⟩
      · exact ⟨(CurveMapCongr.map_congr (hC.2.2.1.1.mono ((h5 C hC e he).1 false).half)).symm,
          (nearby_congr hC.2.2.2.2.1 R).symm⟩
    have q : ∀ t, 1 - η ≤ af ((K C t e).map (obs k (C.A t))) (initial k (C.A t)) := fun t => by
      have hL := (h5 C hC e he).1 t
      obtain ⟨a, T, -, -, ha, hM, -⟩ := hL.run
      refine hnear _ _ (hv t) (hv t) (fun i => eqOn_refl _ _) ?_ _ _ _ _ _ _ hL (hZ _ (hv t)) ?_
      · exact agrees_refl (hv t) _
      · exact bank_quiet (hv t) hL.half ha hM (by rw [(hph t).1, (hph t).2]; exact hdis)
    have hs := log_close (s := 2 * √(2 * η)) (x' := 0)
      (a0' := af (initial k (C.A false)) (initial k (C.A true)))
      (a1' := af (initial k (C.A false)) (initial k (C.A true))) hc l0 l1
      (hcu C hC _ _ _ _ _ _ (hZ _ (hv false)) (hZ _ (hv true)))
      (hcu C hC _ _ _ _ _ _ (hZ _ (hv false)) (hZ _ (hv true)))
      (h5 C hC e he).2 (by simp) ?_ ?_
    · rw [sub_zero] at hs
      exact hs.trans_lt hηs
    · refine af_triangle ?_ (q true)
      rw [af_self]; linarith
    · rw [af_comm (initial k (C.A false))]
      refine af_triangle ?_ (q false)
      rw [af_self]; linarith
  · have hv := hC.2.2.2.1
    have hv' := hE.2.2.2.1
    obtain ⟨l0, l1⟩ := low C hC e he
    obtain ⟨l0', l1'⟩ := low E hE e' he'
    have p := fun t => ((h5 C hC e he).1 t).prob' (hv t)
    have z : ∀ t, IsProbabilityMeasure (initial k (C.A t)) := fun t => (hZ _ (hv t)).prob' (hv t)
    have p' := fun t => ((h5 E hE e' he').1 t).prob' (hv' t)
    have z' : ∀ t, IsProbabilityMeasure (initial k (E.A t)) := fun t => (hZ _ (hv' t)).prob' (hv' t)
    have p1 := p true; have p2 := p false; have p3 := z true; have p4 := z false
    have p5 := p' true; have p6 := p' false; have p7 := z' true; have p8 := z' false
    have hnb : ∀ t, C.before.nearby R = (C.A t).nearby R := fun t => by
      cases t
      · rfl
      · exact nearby_congr hC.2.2.2.2.1 R
    have hpl : ∀ t i, EqOn ((C.A t).place i) ((E.A t).place i) withRails := fun t i z hz => by
      cases t
      · exact hag.1 i hz
      · exact ((hC.2.2.2.2.1 i hz).symm.trans (hag.1 i hz)).trans (hE.2.2.2.2.1 i hz)
    have ha : ∀ t, (C.A t).d.agrees (E.A t).d ((C.A t).nearby R) := fun t => hnb t ▸ hag.2 t
    have q1 : ∀ t, 1 - η ≤ af ((K C t e).map (obs k (C.A t))) ((K E t e').map (obs k (E.A t))) :=
      fun t => hnear _ _ (hv t) (hv' t) (hpl t) (ha t) _ _ _ _ _ _ ((h5 C hC e he).1 t)
        ((h5 E hE e' he').1 t) (hnb t ▸ (hb t).bank)
    have q0 : ∀ t, 1 - η ≤ af (initial k (C.A t)) (initial k (E.A t)) := fun t =>
      hnear _ _ (hv t) (hv' t) (hpl t) (ha t) _ _ _ _ _ _ (hZ _ (hv t)) (hZ _ (hv' t))
        (hnb t ▸ (hb t).zero (hv t) (hv' t) (hag.2 t).1)
    exact (log_close hc l0 l1 l0' l1' (h5 C hC e he).2 (h5 E hE e' he').2
      (af_triangle (q0 false) (q1 true)) (af_triangle (q0 true) (q1 false))).trans_lt hηs

end IGBlueprint.Lib.Wid.N11_1Rep
