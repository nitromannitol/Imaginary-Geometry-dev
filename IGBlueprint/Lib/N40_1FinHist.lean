import IGBlueprint.Lib.N40_1FinPair

/-!
# Node 40.1: the history of a stage at a fixed time

`hist t a` is the driver and the trace stopped at `t`; `Alv t E` is the set of stages alive at `t`
whose history is in `E`. For the two samples of `Pair` the traces enter the boxes at the same time,
and before this time they have the same lifetime and the same history (`Pair.hist_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint InteractingSLE InteractingSLE.Sec2 IGBlueprint.Lib.N6_1

/-- Histories. -/
abbrev Hst := (ℝ≥0 → ℝ) × (ℝ≥0 → ℂ)

def hist (t : ℝ≥0) (a : Stage) : Hst := (fun s => a.W (min t s), fun s => a.η (min t s))

/-- The stages alive at `t` with history in `E`. -/
def Alv (t : ℝ≥0) (E : Set Hst) : Set Stage := {a | (t : ℝ≥0∞) < a.life ∧ hist t a ∈ E}

theorem measurable_W (s : ℝ≥0) : Measurable fun a : Stage => a.W s :=
  (measurable_pi_apply s).comp (measurable_fst.comp ((comap_measurable _).comp
    (measurable_fst.comp (comap_measurable _))))

theorem measurable_η (s : ℝ≥0) : Measurable fun a : Stage => a.η s :=
  (measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp (comap_measurable _)))

theorem measurable_life : Measurable fun a : Stage => a.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ((comap_measurable _).comp
    (measurable_fst.comp (comap_measurable _)))))

theorem measurable_V (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun a : Stage => a.V s i t :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp
    (measurable_fst.comp (measurable_snd.comp ((comap_measurable _).comp
      (measurable_fst.comp (comap_measurable _)))))))

theorem measurable_hist (t : ℝ≥0) : Measurable (hist t) :=
  (Measurable.of_eval fun s => measurable_W (min t s)).prodMk
    (Measurable.of_eval fun s => measurable_η (min t s))

theorem measurableSet_Alv (t : ℝ≥0) {E : Set Hst} (hE : MeasurableSet E) :
    MeasurableSet (Alv t E) :=
  (measurableSet_lt measurable_const measurable_life).inter (measurable_hist t hE)

/-- The histories whose trace avoids `U`. -/
def Avd (U : Set ℂ) : Set Hst := {f | ∀ s : ℚ, 0 ≤ s → f.2 (s : ℝ).toNNReal ∉ U}

theorem measurableSet_Avd {U : Set ℂ} (hU : IsOpen U) : MeasurableSet (Avd U) := by
  have e : Avd U = ⋂ (s : ℚ) (_ : 0 ≤ s), {f : Hst | f.2 (s : ℝ).toNNReal ∈ Uᶜ} := by
    ext f; simp [Avd]
  rw [e]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply _).comp measurable_snd) hU.measurableSet.compl

theorem dense_ratNN : DenseRange fun s : {s : ℚ // 0 ≤ s} => ((s.1 : ℝ)).toNNReal := by
  rw [denseRange_iff_closure_range]
  refine eq_univ_of_forall fun x => mem_closure_iff_nhds_basis (Metric.nhds_basis_ball) |>.2 ?_
  intro ε hε
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show (x : ℝ) < x + ε by linarith)
  have h0 : (0 : ℝ) < r := lt_of_le_of_lt x.coe_nonneg h1
  refine ⟨_, ⟨⟨r, by exact_mod_cast h0.le⟩, rfl⟩, ?_⟩
  rw [mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ h0.le, abs_of_pos (by linarith)]
  linarith

theorem mem_Avd {U : Set ℂ} (hU : IsOpen U) {a : Stage} (hη : Continuous a.η) {t : ℝ≥0} :
    hist t a ∈ Avd U ↔ ∀ s ≤ t, a.η s ∉ U := by
  constructor
  · intro h s hs
    have hc : IsClosed {r : ℝ≥0 | a.η (min t r) ∉ U} :=
      hU.isClosed_compl.preimage (hη.comp (continuous_const.min continuous_id))
    have h1 : closure (range fun s : {s : ℚ // 0 ≤ s} => ((s.1 : ℝ)).toNNReal) ⊆
        {r : ℝ≥0 | a.η (min t r) ∉ U} := by
      refine closure_minimal ?_ hc
      rintro _ ⟨r, rfl⟩
      exact h r.1 r.2
    have h2 := h1 (dense_ratNN s)
    simpa only [mem_ofPred_eq, min_eq_right hs] using h2
  · intro h s hs
    exact h _ (min_le_left _ _)

/-! ### The two samples -/

section Pair

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ} {a a' : Stage} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0}

/-- Alive without entry on one side gives alive on the other side. -/
theorem life_right (hq : 0 < q) (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hU : ∀ s ≤ t, pt (a.η s) ∉ L.union) :
    (t : ℝ≥0∞) < a'.life := by
  by_contra hle
  have hle : a'.life ≤ t := not_lt.1 hle
  have hfin : a'.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  set T₀ := a'.life.toNNReal with hT₀
  have hT₀e : (T₀ : ℝ≥0∞) = a'.life := ENNReal.coe_toNNReal hfin
  have hTt : T₀ ≤ t := by rw [← ENNReal.coe_le_coe, hT₀e]; exact hle
  have hT0 : 0 < T₀ := by
    have := Pair.life_pos' h hP
    rw [← hT₀e] at this
    exact_mod_cast this
  have hT₀a : (T₀ : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hTt) ht
  have hbef : ∀ t < T₀, (t : ℝ≥0∞) < a.life ∧ (t : ℝ≥0∞) < a'.life := fun t ht =>
    ⟨lt_trans (by exact_mod_cast ht) hT₀a, by rw [← hT₀e]; exact_mod_cast ht⟩
  have hU' : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ L.union := fun s hs => hU s (hs.le.trans hTt)
  have hag : ∀ t < T₀, a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t := fun t ht =>
    hP.agree hq h (hbef t ht).1 (hbef t ht).2 fun s hs => hU' s (lt_of_le_of_lt hs ht)
  have hthv := hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _
    (hP.tendsto_v hag)
  have hthw := (hP.thr_geom h hT0 hT₀a.le hU').1 hthv
  apply hP.not_thr hT₀a
  have e1 : (fun i => a.toDrive.left w i T₀) = fun i => imgL w a.realDriver i T₀ :=
    funext fun i => path_imgL hP.pw_upTo hP.hW hT₀a i
  have e2 : (fun j => a.toDrive.right w j T₀) = fun j => imgR w a.realDriver j T₀ :=
    funext fun j => path_imgR hP.pw_upTo hP.hW hT₀a j
  rw [e1, e2]
  exact hthw

theorem hist_right (hq : 0 < q) (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hU : ∀ s ≤ t, pt (a.η s) ∉ L.union) :
    ∀ s ≤ t, a'.W s = a.W s ∧ a'.η s = a.η s := by
  have ht' := life_right hq h hP ht hU
  have hW : ∀ s ≤ t, a'.W s = a.W s := fun s hs =>
    (hP.agree hq h (lt_of_le_of_lt (by exact_mod_cast hs) ht)
      (lt_of_le_of_lt (by exact_mod_cast hs) ht') fun r hr => hU r (hr.trans hs)).1
  intro s hs
  refine ⟨hW s hs, ?_⟩
  have h1 : (s : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hs) ht
  have h2 : (s : ℝ≥0∞) < a'.life := lt_of_le_of_lt (by exact_mod_cast hs) ht'
  rw [← LP.traceAt_eq_of_isGeneratingTrace hP.hg'.1 hP.hW'.continuousOn hP.pv.1 h2,
    ← LP.traceAt_eq_of_isGeneratingTrace hP.hg.1 hP.hW.continuousOn hP.hW0 h1]
  exact LP.traceAt_congr fun u hu => hW u (hu.trans hs)

/-- Before the entry of `a'`, the stage `a` has not entered and is alive. -/
theorem left_of_right (hq : 0 < q) (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a'.life) (hU : ∀ s ≤ t, pt (a'.η s) ∉ L.union) :
    (t : ℝ≥0∞) < a.life ∧ ∀ s ≤ t, pt (a.η s) ∉ L.union := by
  -- first: no entry of `a` while both are alive
  have key : ∀ r ≤ t, (r : ℝ≥0∞) < a.life → ∀ s ≤ r, pt (a.η s) ∉ L.union := by
    intro r hr hra
    by_contra hne
    push Not at hne
    obtain ⟨s, hs, hsE⟩ := hne
    set E : Set ℝ≥0 := {s | pt (a.η s) ∈ L.union} with hE
    have hEc : IsClosed E := (N6_1.isClosed_union L).preimage (OnePoint.continuous_coe.comp hP.hη)
    have hne : E.Nonempty := ⟨s, hsE⟩
    set s0 := sInf E with hs0
    have hs0E : s0 ∈ E := hEc.csInf_mem hne (OrderBot.bddBelow E)
    have hs0s : s0 ≤ s := csInf_le (OrderBot.bddBelow E) hsE
    have hbef : ∀ r < s0, pt (a.η r) ∉ L.union := fun r hr hrE =>
      not_le.2 hr (csInf_le (OrderBot.bddBelow E) hrE)
    have hs0a : (s0 : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hs0s.trans hs) hra
    have hηlt : ∀ r < s0, a'.η r = a.η r := fun r hr =>
      (hist_right hq h hP (lt_trans (by exact_mod_cast hr) hs0a)
        (fun u hu => hbef u (lt_of_le_of_lt hu hr)) r le_rfl).2
    have hpos : 0 < s0 := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      exact hP.TU 0 zero_le (h0 ▸ hs0E)
    have he : a'.η s0 = a.η s0 := by
      have h1 : Tendsto a'.η (𝓝[Iio s0] s0) (𝓝 (a'.η s0)) := hP.hη'.continuousAt.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto a.η (𝓝[Iio s0] s0) (𝓝 (a.η s0)) := hP.hη.continuousAt.mono_left nhdsWithin_le_nhds
      have : (𝓝[Iio s0] s0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall (s := Iio s0)
        fun r hr => hηlt r hr)) h2
    refine hU s0 (hs0s.trans (hs.trans hr)) ?_
    rw [he]; exact hs0E
  have hlife : (t : ℝ≥0∞) < a.life := by
    by_contra hle
    have hle : a.life ≤ t := not_lt.1 hle
    have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    set T₀ := a.life.toNNReal with hT₀
    have hT₀e : (T₀ : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
    have hTt : T₀ ≤ t := by rw [← ENNReal.coe_le_coe, hT₀e]; exact hle
    have hT0 : 0 < T₀ := by
      have : (T : ℝ≥0∞) < T₀ := by rw [hT₀e]; exact hP.Tl
      exact lt_of_le_of_lt bot_le (by exact_mod_cast this)
    have hT₀' : (T₀ : ℝ≥0∞) < a'.life := lt_of_le_of_lt (by exact_mod_cast hTt) ht
    have hbef : ∀ t < T₀, (t : ℝ≥0∞) < a.life ∧ (t : ℝ≥0∞) < a'.life := fun t ht =>
      ⟨by rw [← hT₀e]; exact_mod_cast ht, lt_trans (by exact_mod_cast ht) hT₀'⟩
    have hU' : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ L.union := fun s hs =>
      key s (hs.le.trans hTt) (hbef s hs).1 s le_rfl
    have hthw := hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _
      (hP.tendsto_w hT₀e.le)
    have hthv := (hP.thr_geom h hT0 hT₀e.le hU').2 hthw
    obtain ⟨e0, eL, eR⟩ := hP.agree_at hT0 hT₀' fun t ht =>
      hP.agree hq h (hbef t ht).1 (hbef t ht).2 fun s hs => hU' s (lt_of_le_of_lt hs ht)
    apply hP.not_thr' hT₀'
    have e1 : (fun i => a'.toDrive.left v i T₀) = fun i => imgL v a.realDriver i T₀ := funext eL
    have e2 : (fun j => a'.toDrive.right v j T₀) = fun j => imgR v a.realDriver j T₀ := funext eR
    rw [e0, e1, e2]
    exact hthv
  exact ⟨hlife, key t le_rfl hlife⟩

/-- **The two samples have the same history as long as the boxes are not entered.** -/
theorem hist_iff (hq : 0 < q) (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T)
    {t : ℝ≥0} {E : Set Hst} (hE : ∀ c : Stage, Continuous c.η → c.generated → hist t c ∈ E →
      ∀ s ≤ t, pt (c.η s) ∉ L.union) : a' ∈ Alv t E ↔ a ∈ Alv t E := by
  have hh : (t : ℝ≥0∞) < a.life → (∀ s ≤ t, pt (a.η s) ∉ L.union) → hist t a' = hist t a :=
    fun h1 h2 => by
      have h3 := hist_right hq h hP h1 h2
      unfold hist
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
      · exact (h3 _ (min_le_left _ _)).1
      · exact (h3 _ (min_le_left _ _)).2
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := left_of_right hq h hP h1 (hE a' hP.hη' hP.hg' h2)
    exact ⟨h3, by rw [← hh h3 h4]; exact h2⟩
  · rintro ⟨h1, h2⟩
    have h4 := hE a hP.hη hP.hg h2
    exact ⟨life_right hq h hP h1 h4, by rw [hh h1 h4]; exact h2⟩

end Pair

end IGBlueprint.Lib.N40_1Fin
