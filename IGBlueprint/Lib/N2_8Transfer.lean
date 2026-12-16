import IGBlueprint.Lib.N2_8Four
import InteractingSLE.Spec.Sec7.ContinuityProb3Coding

/-!
# Node 2.8: the transfer of simplicity to the stage law

A measurable set `G8` of stages, contained in `SimpleStage`, that contains almost every run:

* the continuity flags of the driver and of the trace, and `W 0 = 0`;
* `(W, life)` lies in Leo's Borel trace set (`InteractingSLE.Sec7.RandRestart.traceSet`): some
  continuous trace generates the chain driven by `W` up to the lifetime;
* the trace of the stage is the measurable tip evaluation `InteractingSLE.LP.traceAt` at every
  dyadic time before the lifetime, and starts at `0`; with continuity it then agrees with that
  generating trace before the lifetime, hence generates the chain itself;
* `InjCond`: a countable form of injectivity up to the lifetime (separated dyadic blocks have
  images at positive distance).

On `G8` the deterministic core `IGBlueprint.Lib.N2_8.simpleStage_of` applies; a run lies in `G8`
almost surely (`generated`, `frozen`, and injectivity from `ae_inj_of_runs` / `injAtFour`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_8Transfer

open IGBlueprint InteractingSLE InteractingSLE.Sec2.Assembly

/-! ### Measurable readings of a stage -/

theorem measurable_driveObs : Measurable (fun a : Drive =>
    (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))) :=
  fun _ hs => ⟨_, hs, rfl⟩

theorem measurable_stageObs : Measurable (fun a : Stage =>
    (a.toDrive, a.η, decide (Continuous a.η))) :=
  fun _ hs => ⟨_, hs, rfl⟩

theorem measurable_toDrive : Measurable fun a : Stage => a.toDrive :=
  measurable_fst.comp measurable_stageObs

theorem measurable_W : Measurable fun a : Stage => a.W :=
  measurable_fst.comp (measurable_driveObs.comp measurable_toDrive)

theorem measurable_life : Measurable fun a : Stage => a.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_driveObs.comp measurable_toDrive)))

theorem measurable_flag : Measurable fun a : Stage =>
    decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_driveObs.comp measurable_toDrive)))

theorem measurable_eta_at (t : ℝ≥0) : Measurable fun a : Stage => a.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_stageObs))

theorem measurable_etaFlag : Measurable fun a : Stage => decide (Continuous a.η) :=
  measurable_snd.comp (measurable_snd.comp measurable_stageObs)

/-! ### Countable injectivity -/

/-- Separated dyadic blocks `[0, b]` and `[c, d] ∩ [0, life]` have images at positive distance
(read on dyadic times). -/
def InjCond (a : Stage) : Prop :=
  ∀ n₁ k₁ n₂ k₂ n₃ k₃ : ℕ, dyad n₁ k₁ < dyad n₂ k₂ → ∃ m : ℕ, ∀ p i q j : ℕ,
    dyad p i ≤ dyad n₁ k₁ → dyad n₂ k₂ ≤ dyad q j → dyad q j ≤ dyad n₃ k₃ →
      ((dyad q j : ℝ≥0) : ℝ≥0∞) ≤ a.life →
        1 / ((m : ℝ) + 1) ≤ dist (a.η (dyad p i)) (a.η (dyad q j))

theorem measurable_injCond : Measurable fun a : Stage => InjCond a := by
  refine Measurable.forall fun n₁ => Measurable.forall fun k₁ => Measurable.forall fun n₂ =>
    Measurable.forall fun k₂ => Measurable.forall fun n₃ => Measurable.forall fun k₃ =>
      measurable_const.imp (Measurable.exists fun m => Measurable.forall fun p =>
        Measurable.forall fun i => Measurable.forall fun q => Measurable.forall fun j =>
          measurable_const.imp (measurable_const.imp (measurable_const.imp ?_)))
  refine Measurable.imp (measurableSet_setOfPred.1 (measurableSet_le measurable_const
    measurable_life)) ?_
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
    ((measurable_eta_at _).dist (measurable_eta_at _)))

theorem ne_of_injCond {a : Stage} (hc : Continuous a.η) (hI : InjCond a) {s t : ℝ≥0}
    (hst : s < t) (ht : (t : ℝ≥0∞) ≤ a.life) : a.η s ≠ a.η t := by
  obtain ⟨n₁, k₁, h1, h2⟩ := exists_dyad_btwn (ζ := (t : ℝ≥0∞)) (ENNReal.coe_lt_coe.2 hst)
  obtain ⟨n₂, k₂, h3, h4⟩ := exists_dyad_btwn (ζ := (t : ℝ≥0∞)) h2
  obtain ⟨n₃, k₃, h5, -⟩ := exists_dyad_btwn (t := t) (ζ := ⊤) ENNReal.coe_lt_top
  have h4' : dyad n₂ k₂ < t := ENNReal.coe_lt_coe.1 h4
  obtain ⟨m, hm⟩ := hI n₁ k₁ n₂ k₂ n₃ k₃ h3
  intro heq
  have hs' := tendsto_dyad_flr s
  have ht' := tendsto_dyad_flr t
  have hlim : Tendsto (fun p => dist (a.η (dyad p (flr p s))) (a.η (dyad p (flr p t)))) atTop
      (𝓝 (dist (a.η s) (a.η t))) :=
    ((hc.tendsto s).comp hs').dist ((hc.tendsto t).comp ht')
  have hev : ∀ᶠ p in atTop, 1 / ((m : ℝ) + 1) ≤
      dist (a.η (dyad p (flr p s))) (a.η (dyad p (flr p t))) := by
    filter_upwards [(tendsto_order.1 ht').1 _ h4'] with p hp
    exact hm p (flr p s) p (flr p t) ((dyad_flr_le p s).trans h1.le) hp.le
      ((dyad_flr_le p t).trans h5.le) ((ENNReal.coe_le_coe.2 (dyad_flr_le p t)).trans ht)
  have hge := ge_of_tendsto hlim hev
  rw [heq, dist_self] at hge
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

theorem injOn_of_injCond {a : Stage} (hc : Continuous a.η) (hI : InjCond a) :
    InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := by
  intro s hs t ht h
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd h (ne_of_injCond hc hI hlt ht)
  · exact heq
  · exact absurd h.symm (ne_of_injCond hc hI hgt hs)

theorem injCond_of_injOn {a : Stage} (hc : Continuous a.η)
    (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) : InjCond a := by
  intro n₁ k₁ n₂ k₂ n₃ k₃ hbc
  set K : Set (ℝ≥0 × ℝ≥0) := Icc 0 (dyad n₁ k₁) ×ˢ
    (Icc (dyad n₂ k₂) (dyad n₃ k₃) ∩ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) with hKdef
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.inter_right
    (isClosed_le ENNReal.continuous_coe continuous_const))
  by_cases hne : K.Nonempty
  · have hf : ContinuousOn (fun x : ℝ≥0 × ℝ≥0 => dist (a.η x.1) (a.η x.2)) K :=
      ((hc.comp continuous_fst).dist (hc.comp continuous_snd)).continuousOn
    obtain ⟨x₀, hx₀K, hmin⟩ := hKc.exists_isMinOn hne hf
    have hpos : 0 < dist (a.η x₀.1) (a.η x₀.2) := by
      rw [dist_pos]
      intro h
      have h1 : x₀.1 ≤ dyad n₁ k₁ := hx₀K.1.2
      have h2 : dyad n₂ k₂ ≤ x₀.2 := hx₀K.2.1.1
      have hl2 : (x₀.2 : ℝ≥0∞) ≤ a.life := hx₀K.2.2
      have hl1 : (x₀.1 : ℝ≥0∞) ≤ a.life :=
        (ENNReal.coe_le_coe.2 (h1.trans (hbc.le.trans h2))).trans hl2
      have he := hi hl1 hl2 h
      rw [he] at h1
      exact absurd (hbc.trans_le h2) (not_lt.2 h1)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    refine ⟨m, fun p i q j h1 h2 h3 h4 => ?_⟩
    have hmem : (dyad p i, dyad q j) ∈ K := ⟨⟨zero_le, h1⟩, ⟨h2, h3⟩, h4⟩
    exact hm.le.trans (isMinOn_iff.1 hmin _ hmem)
  · exact ⟨0, fun p i q j h1 h2 h3 h4 =>
      absurd ⟨(dyad p i, dyad q j), ⟨⟨zero_le, h1⟩, ⟨h2, h3⟩, h4⟩⟩ hne⟩

/-! ### Dyadic agreement and continuity -/

theorem eq_of_dyad {f g : ℝ≥0 → ℂ} {T : ℝ≥0∞}
    (hf : ContinuousOn f {u : ℝ≥0 | (u : ℝ≥0∞) ≤ T}) (hg : ContinuousOn g {u : ℝ≥0 | (u : ℝ≥0∞) ≤ T})
    (h : ∀ m j : ℕ, ((dyad m j : ℝ≥0) : ℝ≥0∞) < T → f (dyad m j) = g (dyad m j))
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < T) : f s = g s := by
  have hu : Tendsto (fun m => dyad m (flr m s)) atTop (𝓝[{u : ℝ≥0 | (u : ℝ≥0∞) ≤ T}] s) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr s, Eventually.of_forall fun m =>
      (ENNReal.coe_le_coe.2 (dyad_flr_le m s)).trans hs.le⟩
  have hs' : s ∈ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ T} := hs.le
  refine tendsto_nhds_unique ((hf s hs').tendsto.comp hu)
    (((hg s hs').tendsto.comp hu).congr fun m => ?_)
  exact (h m (flr m s) ((ENNReal.coe_le_coe.2 (dyad_flr_le m s)).trans_lt hs)).symm

theorem continuous_eta {a : Stage} (hg : a.generated) : Continuous a.η := by
  by_cases hL : a.life = ⊤
  · exact continuousOn_univ.1 (hg.1.2.1.mono fun t _ =>
      show (t : ℝ≥0∞) ≤ a.life by rw [hL]; exact le_top)
  · have hLc : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hL
    have e : a.η = fun t => a.η (min t a.life.toNNReal) := by
      funext t
      rcases le_total t a.life.toNNReal with htL | hLt
      · rw [min_eq_left htL]
      · rw [min_eq_right hLt]
        exact hg.2.2.1 t (by rw [← hLc]; exact ENNReal.coe_le_coe.2 hLt)
    rw [e]
    exact hg.1.2.1.comp_continuous (continuous_id.min continuous_const) fun t =>
      show ((min t a.life.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life by
        rw [← hLc]; exact ENNReal.coe_le_coe.2 (min_le_right _ _)

theorem tendsto_norm_of_pole {f : ℝ≥0 → ℂ} (h : Tendsto (pt ∘ f) atTop (𝓝 pole)) :
    Tendsto (fun t => ‖f t‖) atTop atTop := by
  have h1 : Tendsto f atTop (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  exact tendsto_norm_cocompact_atTop.comp h1

/-! ### The good set -/

def G8 : Set Stage :=
  {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧ a.W 0 = 0 ∧
    decide (Continuous a.η) = true ∧ (a.W, a.life) ∈ Sec7.RandRestart.traceSet ∧
    (∀ n k : ℕ, ((dyad n k : ℝ≥0) : ℝ≥0∞) < a.life →
      a.η (dyad n k) = LP.traceAt (dyad n k) a.W) ∧
    a.η 0 = 0 ∧ InjCond a}

theorem measurableSet_G8 : MeasurableSet G8 := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ measurable_injCond))))))
  · exact measurableSet_setOfPred.1 (measurable_flag (measurableSet_singleton true))
  · exact measurableSet_setOfPred.1
      (((measurable_pi_apply 0).comp measurable_W) (measurableSet_singleton 0))
  · exact measurableSet_setOfPred.1 (measurable_etaFlag (measurableSet_singleton true))
  · exact measurableSet_setOfPred.1
      ((measurable_W.prodMk measurable_life) Sec7.RandRestart.measurableSet_traceSet)
  · refine Measurable.forall fun n => Measurable.forall fun k => Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_life)) ?_
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_eta_at _)
      ((LP.measurable_traceAt _).comp measurable_W))
  · exact measurableSet_setOfPred.1 ((measurable_eta_at 0) (measurableSet_singleton 0))

theorem isGeneratingTrace_of_mem {a : Stage} (ha : a ∈ G8) :
    IsGeneratingTrace a.W a.life a.η := by
  obtain ⟨hf, h0, hcη, hT, hagree, hη0, -⟩ := ha
  have hc : Continuous a.W := (of_decide_eq_true hf).1
  have hcη' : Continuous a.η := of_decide_eq_true hcη
  have hlim : 0 < a.life → a.life < ⊤ →
      ∃ w₀ : ℝ, Tendsto a.W (𝓝[<] a.life.toNNReal) (𝓝 w₀) :=
    fun _ _ => ⟨_, hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  obtain ⟨η', hη', -⟩ := (Sec7.RandRestart.mem_traceSet_iff hc.continuousOn h0 hlim).1 hT
  have heq : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → a.η s = η' s := fun s hs =>
    eq_of_dyad hcη'.continuousOn hη'.2.1 (fun m j hmj => by
      rw [hagree m j hmj]
      exact LP.traceAt_eq_of_isGeneratingTrace hη' hc.continuousOn h0 hmj) hs
  refine ⟨hη0, hcη'.continuousOn, fun t ht => ?_⟩
  have himg : a.η '' Icc 0 t = η' '' Icc 0 t :=
    image_congr fun s hs => heq s (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs.2) ht)
  rw [himg]
  exact hη'.2.2 t ht

theorem simpleStage_of_mem {a : Stage} (ha : a ∈ G8) : N2_8.SimpleStage a :=
  N2_8.simpleStage_of (isGeneratingTrace_of_mem ha) (of_decide_eq_true ha.1).1 ha.2.1
    (injOn_of_injCond (of_decide_eq_true ha.2.2.1) ha.2.2.2.2.2.2)

theorem mem_G8 {a : Stage} {w : Word} (hfz : a.toDrive.frozen w) (hg : a.generated)
    (h0 : a.W 0 = 0) (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) : a ∈ G8 := by
  have hc : Continuous a.W := hfz.1
  have hcη := continuous_eta hg
  have hlim : 0 < a.life → a.life < ⊤ →
      ∃ w₀ : ℝ, Tendsto a.W (𝓝[<] a.life.toNNReal) (𝓝 w₀) :=
    fun _ _ => ⟨_, hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  refine ⟨decide_eq_true ⟨hfz.1, hfz.2.1⟩, h0, decide_eq_true hcη, ?_, fun n k hd => ?_, hg.1.1,
    injCond_of_injOn hcη hi⟩
  · exact (Sec7.RandRestart.mem_traceSet_iff hc.continuousOn h0 hlim).2
      ⟨a.η, hg.1, fun hL => tendsto_norm_of_pole (hg.2.2.2 hL)⟩
  · exact (LP.traceAt_eq_of_isGeneratingTrace hg.1 hc.continuousOn h0 hd).symm

/-! ### The transfer -/

theorem simpleTransfer {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    N2_8.SimpleTransfer k w := by
  intro e X hR _
  have hinj : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
    rcases lt_or_eq_of_le hk.2 with hlt | heq
    · exact N2_8.ae_inj_of_runs hk.1 hlt hw.1 hR
    · subst heq
      exact N2_8Four.injAtFour w e X hR
  have hXm : Measurable X := hR.1
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ G8 := by
    filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
    exact mem_G8 hω.1 hω.2 hp.1 hi
  have hmap : ∀ᵐ a ∂e.law.map X, a ∈ G8 :=
    (ae_map_iff hXm.aemeasurable measurableSet_G8).2 hgood
  filter_upwards [hmap] with a ha
  exact simpleStage_of_mem ha


end IGBlueprint.Lib.N2_8Transfer
