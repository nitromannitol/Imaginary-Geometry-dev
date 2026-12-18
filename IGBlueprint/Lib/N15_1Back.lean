import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N1_1Lift

/-!
# Node 15.1 (C): the counterflow visits the walks backwards

* `firstTime_ofRaw`: the first time of a point on `ofRaw p` is `Phi p` of its first raw time.
* `cfRaw`, `cf_eq`: the counterflow path `a.path.map exchange` is `ofRaw` of `exchange ∘ fromTime`.
* `cf_ft_pole`, `cf_ft_zero`, `cf_ft_pt`: its first times at `pole`, at `pt 0`, and at a point first
  reached at the trace time `t₀`.
* `firstVisit_eq`: a finite `GB11.firstVisit` is attained.
* `backwards_of`, `chord_backwards`: `BackwardsOn c (chordOf hα)` from Leo's strict reverse first
  visits of the walk `α` by the generating trace.
* `wallOrder_closed`: Leo's `GW4BarrierSelf.CounterflowWallOrderRegStatement`, closed.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

/-! ### First times of `ofRaw p` -/

theorem clock_pos_of {p : RawCurve} (h : p 0 ≠ p 1) : 0 < Curve.clock p 1 := by
  rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (N4_3Rep.eq_of_clock_eq p (a := 0) (b := 1) unitInterval.nonneg'
      (by rw [N4_3Rep.clock_zero]; exact h')) h

theorem run_ofRaw_Phi {p : RawCurve} (hL : 0 < Curve.clock p 1) (t : unitInterval) :
    (Curve.ofRaw p).run (N4_3Rep.Phi p t) = p t := by
  rw [N1_2.run_eq_rep]; exact N1_1.rep_ofRaw_Phi hL t

theorem firstTime_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) {t₀ : unitInterval} {x : Sph}
    (hx : p t₀ = x) (hmin : ∀ t : unitInterval, p t = x → t₀ ≤ t) :
    (Curve.ofRaw p).firstTime {x} = N4_3Rep.Phi p t₀ := by
  unfold Curve.firstTime
  have hmem : (N4_3Rep.Phi p t₀ : ℝ) ∈
      insert (1 : ℝ) {y ∈ unitInterval | (Curve.ofRaw p).run y ∈ ({x} : Set Sph)} :=
    Or.inr ⟨(N4_3Rep.Phi p t₀).2, by rw [run_ofRaw_Phi hL]; exact hx⟩
  have hlb : BddBelow (insert (1 : ℝ) {y ∈ unitInterval | (Curve.ofRaw p).run y ∈ ({x} : Set Sph)}) := by
    refine ⟨0, ?_⟩
    rintro y (rfl | ⟨hy, -⟩)
    · exact zero_le_one
    · exact hy.1
  apply le_antisymm (csInf_le hlb hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro y (rfl | ⟨hy, hyx⟩)
  · exact (N4_3Rep.Phi p t₀).2.2
  · obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj p hL ⟨y, hy⟩
    have hpw : p w = x := by rw [← run_ofRaw_Phi hL, hw]; exact hyx
    have h := N4_3Rep.Phi_mono p (hmin w hpw)
    rw [hw] at h
    exact h

theorem Phi_lt_of {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : unitInterval} (hab : a ≤ b)
    (hne : p a ≠ p b) : (N4_3Rep.Phi p a : ℝ) < N4_3Rep.Phi p b :=
  lt_of_le_of_ne (N4_3Rep.Phi_mono p hab) fun h => hne (N4_3Rep.eq_of_Phi_eq p hL (Subtype.ext h))

/-! ### The counterflow path -/

section Counterflow

variable {a : Stage} (hg : a.generated) (hl : a.life = ⊤)

include hg hl in
theorem cf_continuousOn : ContinuousOn (fun u => exchange (a.fromTime u)) unitInterval := by
  have hgen : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hη : Continuous a.η := by
    have := hgen.2.1
    simp only [le_top, setOf_true] at this
    exact continuousOn_univ.1 this
  have hend0 : a.endPoint = pole := by simp [Stage.endPoint, hl]
  have hend : Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint) := by
    rw [hend0]; exact hg.2.2.2 hl
  exact N17_2Rev.continuous_exchange.comp_continuousOn
    (PathMeasurable.fromTime_continuousOn_of hη hend)

/-- The raw counterflow curve `exchange ∘ fromTime`. -/
def cfRaw : RawCurve :=
  ⟨fun u => exchange (a.fromTime u), (cf_continuousOn hg hl).comp_continuous continuous_subtype_val
    Subtype.prop⟩

theorem cf_eq : a.path.map exchange = Curve.ofRaw (cfRaw hg hl) := by
  unfold Stage.path
  have hgen : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hη : Continuous a.η := by
    have := hgen.2.1
    simp only [le_top, setOf_true] at this
    exact continuousOn_univ.1 this
  have hend0 : a.endPoint = pole := by simp [Stage.endPoint, hl]
  have hend : Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint) := by
    rw [hend0]; exact hg.2.2.2 hl
  rw [N5_2.map_ofFun (PathMeasurable.fromTime_continuousOn_of hη hend) N17_2Rev.continuous_exchange]
  exact N17_2Chart.ofFun_eq fun u => rfl

theorem cfRaw_tau (t : ℝ≥0) : cfRaw hg hl (tauI t) = exchange (pt (a.η t)) := by
  have hr : (tauI t : ℝ) / (1 - tauI t) = t := by
    have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
    show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
    field_simp; ring
  show exchange (a.fromTime (tauI t)) = _
  simp only [Stage.fromTime, tau_lt_one, ite_true, hr, Real.toNNReal_coe]

theorem cfRaw_zero : cfRaw hg hl 0 = pole := by
  have h := cfRaw_tau hg hl 0
  have h0 : tauI 0 = 0 := Subtype.ext (by simp [tauI])
  rw [h0, (hl ▸ hg.1 : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η).1, N6_3.exchange_zero] at h
  exact h

theorem cfRaw_one : cfRaw hg hl 1 = pt 0 := by
  show exchange (a.fromTime 1) = pt 0
  simp [Stage.fromTime, Stage.endPoint, hl, N6_3.exchange_pole]

theorem cfRaw_lt_one {u : unitInterval} (hu : (u : ℝ) < 1) : ∃ t, u = tauI t := by
  obtain ⟨t, ht⟩ := tau_surj u.2.1 hu
  exact ⟨t, Subtype.ext ht.symm⟩

theorem cfRaw_ne_zero (u : unitInterval) (hu : (u : ℝ) < 1) : cfRaw hg hl u ≠ pt 0 := by
  obtain ⟨t, rfl⟩ := cfRaw_lt_one hu
  rw [cfRaw_tau]
  by_cases h : a.η t = 0
  · rw [h, N6_3.exchange_zero]; exact OnePoint.infty_ne_coe 0
  · rw [N6_3.exchange_pt h]
    exact fun he => neg_ne_zero.2 (inv_ne_zero h) (OnePoint.coe_injective he)

theorem cf_clock : 0 < Curve.clock (cfRaw hg hl) 1 :=
  clock_pos_of (by rw [cfRaw_zero, cfRaw_one]; exact OnePoint.infty_ne_coe 0)

include hg hl in
theorem cf_ft_pole : (a.path.map exchange).firstTime {pole} = 0 := by
  rw [cf_eq hg hl, firstTime_ofRaw (cf_clock hg hl) (cfRaw_zero hg hl) fun t _ => t.2.1,
    N4_3Rep.Phi_zero _ (cf_clock hg hl)]
  rfl

include hg hl in
theorem cf_ft_zero : (a.path.map exchange).firstTime {pt 0} = 1 := by
  rw [cf_eq hg hl, firstTime_ofRaw (cf_clock hg hl) (cfRaw_one hg hl), N4_3Rep.Phi_one _ (cf_clock hg hl)]
  · rfl
  · intro t ht
    by_contra h
    exact cfRaw_ne_zero hg hl t (lt_of_not_ge fun h' => h (Subtype.coe_le_coe.1 h')) ht

/-- The first time of `c` at a point first reached by the trace at `t₀`. -/
theorem cf_ft_pt {z : ℂ} {t₀ : ℝ≥0} (h0 : a.η t₀ ≠ 0) (hz : -(a.η t₀)⁻¹ = z)
    (hmin : ∀ t, a.η t ≠ 0 → -(a.η t)⁻¹ = z → t₀ ≤ t) :
    (a.path.map exchange).firstTime {pt z} = N4_3Rep.Phi (cfRaw hg hl) (tauI t₀) := by
  rw [cf_eq hg hl]
  refine firstTime_ofRaw (cf_clock hg hl) (by rw [cfRaw_tau, N6_3.exchange_pt h0, hz]) ?_
  intro u hu
  rcases u.2.2.lt_or_eq with h1 | h1
  · obtain ⟨t, rfl⟩ := cfRaw_lt_one h1
    rw [cfRaw_tau] at hu
    by_cases ht : a.η t = 0
    · rw [ht, N6_3.exchange_zero] at hu; exact absurd hu (OnePoint.infty_ne_coe z)
    · rw [N6_3.exchange_pt ht] at hu
      exact tau_strictMono.monotone (hmin t ht (OnePoint.coe_injective hu))
  · exact Subtype.coe_le_coe.1 (h1 ▸ (tauI t₀).2.2)

end Counterflow

/-! ### Leo's first visits -/

/-- A finite first visit of `z ≠ 0` by a continuous trace is attained. -/
theorem firstVisit_eq {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) {z : ℂ} (hz : z ≠ 0)
    (hlt : InteractingSLE.Theorem14.GB11.firstVisit γ z < ⊤) :
    ∃ t₀ : ℝ≥0, γ t₀ ≠ 0 ∧ -(γ t₀)⁻¹ = z ∧ (∀ t, γ t ≠ 0 → -(γ t)⁻¹ = z → t₀ ≤ t) ∧
      InteractingSLE.Theorem14.GB11.firstVisit γ z = t₀ := by
  set S : Set ℝ≥0 := {t | γ t ≠ 0 ∧ -(γ t)⁻¹ = z} with hSdef
  have hSeq : S = γ ⁻¹' {-z⁻¹} := by
    ext t
    simp only [hSdef, mem_setOf_eq, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩; rw [← h, inv_neg, inv_inv, neg_neg]
    · intro h; rw [h]
      exact ⟨neg_ne_zero.2 (inv_ne_zero hz), by rw [inv_neg, inv_inv, neg_neg]⟩
  have hSc : IsClosed S := hSeq ▸ isClosed_singleton.preimage hγ
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := iInf_lt_iff.1 hlt
    by_contra hS
    have hP : ¬ (γ t ≠ 0 ∧ -(γ t)⁻¹ = z) := fun h => hS ⟨t, h⟩
    simp only [hP, iInf_false, lt_self_iff_false] at ht
  have ht₀ : sInf S ∈ S := hSc.csInf_mem hne (OrderBot.bddBelow S)
  refine ⟨sInf S, ht₀.1, ht₀.2, fun t h1 h2 => csInf_le (OrderBot.bddBelow S) ⟨h1, h2⟩, ?_⟩
  apply le_antisymm (iInf₂_le (sInf S) ht₀)
  exact le_iInf₂ fun t ht => ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) ht)

/-! ### Backwards visits -/

theorem backwards_of {A c : Curve} (hsub : A.trace ⊆ c.trace)
    (hinj : ∀ x ∈ A.trace, ∀ y ∈ A.trace, A.firstTime {x} = A.firstTime {y} → x = y)
    (hanti : ∀ x ∈ A.trace, ∀ y ∈ A.trace, A.firstTime {x} < A.firstTime {y} →
      c.firstTime {y} < c.firstTime {x}) :
    BackwardsOn c A := by
  refine ⟨hsub, fun x hx y hy => ⟨fun ⟨_, _, h⟩ => ⟨hsub hy, hsub hx, ?_⟩,
    fun ⟨_, _, h⟩ => ⟨hx, hy, not_lt.1 fun h' => absurd (hanti y hy x hx h') (not_lt.2 h)⟩⟩⟩
  rcases h.lt_or_eq with h | h
  · exact (hanti x hx y hy h).le
  · rw [hinj x hx y hy h]

/-- **The counterflow visits a walk backwards**: `BackwardsOn c (chordOf hα)` from Leo's strict reverse
first visits of the walk by the generating trace. -/
theorem chord_backwards {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {α : ℝ≥0 → ℂ}
    (hα : InteractingSLE.Supp9B.IsProperCurve α) (hα0 : α 0 = 0)
    (hsub : range α ⊆ (a.path.map exchange).finiteTrace)
    (hV : ∀ s s' : ℝ≥0, 0 < s → s < s' →
      InteractingSLE.Theorem14.GB11.firstVisit a.η (α s') <
        InteractingSLE.Theorem14.GB11.firstVisit a.η (α s)) :
    BackwardsOn (a.path.map exchange) (chordOf hα) := by
  have hgen : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hη : Continuous a.η := by
    have := hgen.2.1
    simp only [le_top, setOf_true] at this
    exact continuousOn_univ.1 this
  set c := a.path.map exchange with hc
  set p := cfRaw hg hl
  have hL := cf_clock hg hl
  have hαne : ∀ s, 0 < s → α s ≠ 0 := fun s hs h => hs.ne' (hα.2.1 (h.trans hα0.symm))
  -- the first time of `c` at a walk point
  have hpt : ∀ s, 0 < s → ∃ t₀ : ℝ≥0, p (tauI t₀) = pt (α s) ∧
      c.firstTime {pt (α s)} = N4_3Rep.Phi p (tauI t₀) ∧
      InteractingSLE.Theorem14.GB11.firstVisit a.η (α s) = t₀ := by
    intro s hs
    have hlt : InteractingSLE.Theorem14.GB11.firstVisit a.η (α s) < ⊤ :=
      (hV (s / 2) s (half_pos hs) (half_lt_self hs)).trans_le le_top
    obtain ⟨t₀, h0, hz, hmin, hfv⟩ := firstVisit_eq hη (hαne s hs) hlt
    exact ⟨t₀, by rw [cfRaw_tau, N6_3.exchange_pt h0, hz], cf_ft_pt hg hl h0 hz hmin, hfv⟩
  have hpos : ∀ s, 0 < c.firstTime {pt (α s)} := by
    intro s
    rcases eq_zero_or_pos s with rfl | hs
    · rw [hα0, cf_ft_zero hg hl]; exact one_pos
    obtain ⟨t₀, hp, hft, -⟩ := hpt s hs
    rw [hft]
    have h := Phi_lt_of hL (show (0 : unitInterval) ≤ tauI t₀ from (tauI t₀).2.1)
      (by rw [cfRaw_zero, hp]; exact OnePoint.infty_ne_coe _)
    rwa [N4_3Rep.Phi_zero _ hL] at h
  have hlt1 : ∀ s, 0 < s → c.firstTime {pt (α s)} < 1 := by
    intro s hs
    obtain ⟨t₀, hp, hft, -⟩ := hpt s hs
    rw [hft]
    have h := Phi_lt_of hL (show tauI t₀ ≤ 1 from (tauI t₀).2.2)
      (by rw [cfRaw_one, hp]; exact fun h => hαne s hs (OnePoint.coe_injective h))
    rwa [N4_3Rep.Phi_one _ hL] at h
  have hstrict : ∀ s s', 0 < s → s < s' → c.firstTime {pt (α s')} < c.firstTime {pt (α s)} := by
    intro s s' hs hss
    obtain ⟨t₀, hp, hft, hfv⟩ := hpt s hs
    obtain ⟨t₁, hp', hft', hfv'⟩ := hpt s' (hs.trans hss)
    have h := hV s s' hs hss
    rw [hfv, hfv'] at h
    rw [hft, hft']
    exact Phi_lt_of hL (tau_strictMono (ENNReal.coe_lt_coe.1 h)).le
      (by rw [hp, hp']; exact fun h => hss.ne' (hα.2.1 (OnePoint.coe_injective h)))
  refine backwards_of ?_ ?_ ?_
  · intro x hx
    rcases chord_cases hα hx with rfl | ⟨s, rfl⟩
    · rw [hc, cf_eq hg hl]
      exact ⟨_, (N4_3Rep.Phi p 0).2, (run_ofRaw_Phi hL 0).trans (cfRaw_zero hg hl)⟩
    · exact hsub ⟨s, rfl⟩
  · intro x hx y hy h
    rw [← (chord_run_ft hα hx).1, h, (chord_run_ft hα hy).1]
  · intro x hx y hy h
    rcases chord_cases hα hx with rfl | ⟨s, rfl⟩
    · exact absurd ((chord_run_ft hα hy).2.2) (by rw [chord_ft_pole] at h; exact not_le.2 h)
    rcases chord_cases hα hy with rfl | ⟨s', rfl⟩
    · rw [cf_ft_pole hg hl]; exact hpos s
    rw [ft_T, ft_T] at h
    have hss : s < s' := (T_strictMono hα).lt_iff_lt.1 h
    rcases eq_zero_or_pos s with rfl | hs
    · rw [hα0, cf_ft_zero hg hl]; exact hlt1 s' hss
    · exact hstrict s s' hs hss

section Closed

open InteractingSLE InteractingSLE.Theorem14 InteractingSLE.Wire

universe u

/-- **The counterflow visits both walks in strict reverse first-visit order**, closed: Leo's wiring of
`LateReg.counterflowWallOrderRegStatement_of_inputs_lateReg` with the proved Theorems 1.2-1.3. -/
theorem wallOrder_closed : GW4BarrierSelf.CounterflowWallOrderRegStatement.{u} := by
  have h12 : Exist.Theorem12Statement.{u} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : Exist.Theorem13Statement.{u} := InteractingSLE.Wire.T14Asm7.h13
  have h12₀ : Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12₀
  have h13₀ : Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13₀
  have hBR4a := BR4aIn.br4aStatement_of_thm12_thm13 h12 h13 h12₀ h13₀
  have hD := Supp8.GB6LMean.gb6HullDetStatement_of_thm12_thm13 h12 h13
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have h12p₀ := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12₀ h13₀
  have hBW1 := BW1LMean.bw1Statement_of_thm12_thm13 h12p h12 h13 h13₀
    (Restart.canonicalDriverCodeStatement_of_param h12p₀ h13₀)
  have hA := GW2aStep.gw2aContainmentRegStatement_of_bw1 hD h12 h13 h12₀ h13₀ hBW1
    (GW2aForce.flowFixedTimeInteriorStatement_of_thm13 h13)
    (GW2aConn.gw2aConnectorForcingStatement_of_theorem13 h13 h13₀) hBR4a
  have hGB6 := gb6RestartStatement_of_hullDet_now h12₀ h13₀ hD
  have hClock := GW1Laws.walkLaunchClockStatement_of_paths hGB6 h12p h13 h13₀
    (BW1Det.terminalPathStatement_of_bw1_graph hBW1 h12p h13 h13₀)
    (GW1Det.retargetPathStatement hBR4a h12p h13 h13₀)
  exact LateReg.counterflowWallOrderRegStatement_of_inputs_lateReg hGB6 h13 h13₀ hClock hA

end Closed

/-! ### The walks -/

end IGBlueprint.Lib.N15_1
