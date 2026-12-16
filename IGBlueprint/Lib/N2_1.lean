import IGBlueprint.Lib.StageLaw
import InteractingSLE.Spec.Coupling.LawUniqueHistory
import InteractingSLE.Spec.Coupling.Assembly11
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_measure_killedState_eq
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Sec2.T2426Cert

/-!
# Node 2.1: the driving law, reciprocal gaps and force-point transport

* The killed drive is a measurable function `Ψ` of Leo's killed driving history
  (`LawUnique.killedHistory`), almost surely. Hence it is almost surely measurable, and its law
  is the image of the law of the history, which is unique by IG I Theorem 2.2
  (`LawUnique.map_killedHistory_eq`).
* Reciprocal gaps are integrable by the definition of an integrated path.
* Force points are transported by Leo's identification of the force coordinates with the images
  under the frozen driver (`SideHeight.vR_eq_rightImg_frozenDrive`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_1

open IGBlueprint
open InteractingSLE.LawUnique (HistorySpace DrivingValue killedHistory upperDyadic dyadicTime)

/-! ### Continuity of a killed path -/

/-- The killing condition: the lifetime is `0` or `∞`, or the left limit at the lifetime is `0`. -/
def KC (T : ℝ≥0∞) (f : ℝ≥0 → ℝ) : Prop := T = 0 ∨ T = ⊤ ∨ StageLaw.endVal T f = 0

theorem endVal_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) {x : ℝ≥0} (hx : 0 < x) :
    StageLaw.endVal (x : ℝ≥0∞) f = f x := by
  unfold StageLaw.endVal
  rw [ENNReal.toNNReal_coe]
  exact ((hf.tendsto x).comp ((StageLaw.tendsto_dB hx).mono_right nhdsWithin_le_nhds)).limUnder_eq

theorem cont_kill_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0∞) :
    Continuous (fun t : ℝ≥0 => if (t : ℝ≥0∞) < T then f t else 0) ↔ KC T f := by
  rcases eq_or_ne T 0 with h0 | h0
  · subst h0
    have e : (fun t : ℝ≥0 => if (t : ℝ≥0∞) < 0 then f t else 0) = fun _ => 0 :=
      funext fun t => if_neg (not_lt.2 zero_le)
    rw [e]
    exact ⟨fun _ => Or.inl rfl, fun _ => continuous_const⟩
  rcases eq_or_ne T ⊤ with ht | ht
  · subst ht
    have e : (fun t : ℝ≥0 => if (t : ℝ≥0∞) < ⊤ then f t else 0) = f :=
      funext fun t => if_pos ENNReal.coe_lt_top
    rw [e]
    exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hf⟩
  obtain ⟨x, rfl⟩ : ∃ x : ℝ≥0, (x : ℝ≥0∞) = T := ⟨T.toNNReal, ENNReal.coe_toNNReal ht⟩
  have hx : 0 < x := by
    rw [pos_iff_ne_zero]; rintro rfl; exact h0 ENNReal.coe_zero
  have hKC : KC (x : ℝ≥0∞) f ↔ f x = 0 :=
    ⟨fun h => h.elim (fun h' => absurd h' h0) fun h' => h'.elim (fun h'' => absurd h'' ht)
      fun e => (endVal_eq hf hx).symm.trans e, fun h => Or.inr (Or.inr ((endVal_eq hf hx).trans h))⟩
  rw [hKC]
  have hdB := (StageLaw.tendsto_dB hx).mono_right nhdsWithin_le_nhds
  constructor
  · intro hc
    have h1 : Tendsto (fun n => f (StageLaw.dB n x)) atTop (𝓝 (f x)) := (hf.tendsto x).comp hdB
    have h3 : (fun n => f (StageLaw.dB n x)) =
        (fun t : ℝ≥0 => if (t : ℝ≥0∞) < x then f t else 0) ∘ fun n => StageLaw.dB n x :=
      funext fun n => by
        simp only [Function.comp_apply, if_pos (ENNReal.coe_lt_coe.2 (StageLaw.dB_lt hx n))]
    have h2 : Tendsto (fun n => f (StageLaw.dB n x)) atTop (𝓝 0) := by
      have h := (hc.tendsto x).comp hdB
      rw [← h3] at h
      convert h using 2
      exact (if_neg (lt_irrefl _)).symm
    exact tendsto_nhds_unique h1 h2
  · intro hfx
    have e : (fun t : ℝ≥0 => if (t : ℝ≥0∞) < x then f t else 0) = fun t => f (min t x) := by
      funext t
      rcases lt_or_ge t x with h | h
      · rw [if_pos (ENNReal.coe_lt_coe.2 h), min_eq_left h.le]
      · rw [if_neg (not_lt.2 (ENNReal.coe_le_coe.2 h)), min_eq_right h, hfx]
    rw [e]
    exact hf.comp (continuous_id.min continuous_const)

theorem cont_killed_iff {a : Drive} {w : Word} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) :
    (Continuous (a.killed w).W ∧ ∀ s i, Continuous ((a.killed w).V s i)) ↔
      KC a.life a.W ∧ (∀ i, i < w.left.length → KC a.life (a.V .left i)) ∧
        ∀ i, i < w.right.length → KC a.life (a.V .right i) := by
  have hk : ∀ s i, i < (w.atSide s).length → (a.killed w).V s i =
      fun t : ℝ≥0 => if (t : ℝ≥0∞) < a.life then a.V s i t else 0 :=
    fun s i hi => funext fun t => by simp only [Drive.killed, hi, true_and]
  have hk' : ∀ s i, ¬ i < (w.atSide s).length → (a.killed w).V s i = fun _ => 0 :=
    fun s i hi => funext fun t => if_neg fun h => hi h.1
  rw [show (a.killed w).W = fun t : ℝ≥0 => if (t : ℝ≥0∞) < a.life then a.W t else 0 from rfl,
    cont_kill_iff hW]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h s i => ?_⟩
  · have hi' : i < (w.atSide .left).length := by simpa [Word.atSide, Side.select] using hi
    have := h .left i
    rw [hk _ _ hi'] at this
    exact (cont_kill_iff (hV _ _) _).1 this
  · have hi' : i < (w.atSide .right).length := by simpa [Word.atSide, Side.select] using hi
    have := h .right i
    rw [hk _ _ hi'] at this
    exact (cont_kill_iff (hV _ _) _).1 this
  · by_cases hi : i < (w.atSide s).length
    · rw [hk s i hi]
      refine (cont_kill_iff (hV s i) _).2 ?_
      cases s
      · exact h.1 i (by simpa [Word.atSide, Side.select] using hi)
      · exact h.2 i (by simpa [Word.atSide, Side.select] using hi)
    · rw [hk' s i hi]; exact continuous_const

/-- **Killing a measurable drive with continuous paths is measurable.** -/
theorem measurable_killed {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Drive} (w : Word)
    (hY : Measurable Y) (hc : ∀ ω, Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i)) :
    Measurable fun ω => (Y ω).killed w := by
  have hF : Measurable fun ω => ((Y ω).W, (Y ω).V, (Y ω).life,
      decide (Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i))) :=
    (comap_measurable (m := inferInstance) fun a : Drive => (a.W, a.V, a.life,
      decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))).comp hY
  have hW : Measurable fun ω => (Y ω).W := measurable_fst.comp hF
  have hV : Measurable fun ω => (Y ω).V := measurable_fst.comp (measurable_snd.comp hF)
  have hl : Measurable fun ω => (Y ω).life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hF))
  have hVsi : ∀ s i, Measurable fun ω => (Y ω).V s i := fun s i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply s).comp hV)
  have hlt : ∀ t : ℝ≥0, MeasurableSet {ω | (t : ℝ≥0∞) < (Y ω).life} := fun t =>
    measurableSet_lt measurable_const hl
  have hKC : ∀ f : Ω → ℝ≥0 → ℝ, Measurable f → MeasurableSet {ω | KC (Y ω).life (f ω)} := by
    intro f hf
    have he : Measurable fun ω => StageLaw.endVal (Y ω).life (f ω) :=
      StageLaw.measurable_endVal.comp (hl.prodMk hf)
    have e : {ω | KC (Y ω).life (f ω)} = (fun ω => (Y ω).life) ⁻¹' {0} ∪
        ((fun ω => (Y ω).life) ⁻¹' {⊤} ∪ (fun ω => StageLaw.endVal (Y ω).life (f ω)) ⁻¹' {0}) := by
      ext ω; simp [KC]
    rw [e]
    exact (hl (measurableSet_singleton 0)).union
      ((hl (measurableSet_singleton ⊤)).union (he (measurableSet_singleton 0)))
  have hS : MeasurableSet {ω | Continuous ((Y ω).killed w).W ∧
      ∀ s i, Continuous (((Y ω).killed w).V s i)} := by
    have e : {ω | Continuous ((Y ω).killed w).W ∧ ∀ s i, Continuous (((Y ω).killed w).V s i)} =
        {ω | KC (Y ω).life (Y ω).W ∧ (∀ i, i < w.left.length → KC (Y ω).life ((Y ω).V .left i)) ∧
          ∀ i, i < w.right.length → KC (Y ω).life ((Y ω).V .right i)} :=
      Set.ext fun ω => cont_killed_iff (hc ω).1 (hc ω).2
    rw [e]
    simp only [setOf_and, setOf_forall]
    exact (hKC _ hW).inter
      ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hKC _ (hVsi .left i)).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hKC _ (hVsi .right i)))
  refine StageLaw.measurable_of_comap ?_
  simp only [Function.comp_def]
  refine (measurable_pi_iff.2 fun t => ?_).prodMk ((measurable_pi_iff.2 fun s =>
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => ?_).prodMk (hl.prodMk ?_))
  · exact Measurable.ite (hlt t) ((measurable_pi_apply t).comp hW) measurable_const
  · exact Measurable.ite ((MeasurableSet.const _).inter (hlt t))
      ((measurable_pi_apply t).comp (hVsi s i)) measurable_const
  · exact measurable_to_bool (by convert hS using 1; ext ω; simp)

/-- Two drives with the same lifetime that agree before it have the same killed drive. -/
theorem killed_eq {a b : Drive} {w : Word} (hl : a.life = b.life)
    (hW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.W t = b.W t)
    (hV : ∀ s i, i < (w.atSide s).length → ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      a.V s i t = b.V s i t) :
    a.killed w = b.killed w := by
  obtain ⟨W₁, V₁, l₁⟩ := a
  obtain ⟨W₂, V₂, l₂⟩ := b
  simp only at hl hW hV
  subst hl
  simp only [Drive.killed, Drive.mk.injEq, and_true]
  refine ⟨funext fun t => ?_, funext fun s => funext fun i => funext fun t => ?_⟩
  · by_cases h : (t : ℝ≥0∞) < l₁
    · rw [if_pos h, if_pos h, hW t h]
    · rw [if_neg h, if_neg h]
  · by_cases h : i < (w.atSide s).length ∧ (t : ℝ≥0∞) < l₁
    · rw [if_pos h, if_pos h, hV s i h.1 t h.2]
    · rw [if_neg h, if_neg h]

/-- The frozen regularized path agrees before `T` with a path that agrees with a continuous path
having left limits at `T`. -/
theorem frz_agree {x₀ : ℝ} {T : ℝ≥0∞} {f g : ℝ≥0 → ℝ} (hc : ContinuousOn g {t | (t : ℝ≥0∞) < T})
    (hfg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → f t = g t) (h0 : 0 < T → g 0 = x₀)
    (hlim : ∀ x : ℝ≥0, 0 < x → (x : ℝ≥0∞) = T → ∃ L, Tendsto g (𝓝[<] x) (𝓝 L)) :
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → StageLaw.frzPath x₀ T f t = g t := by
  have hcf : ContinuousOn f {t | (t : ℝ≥0∞) < T} := hc.congr fun t ht => hfg t ht
  have h0f : 0 < T → f 0 = x₀ := fun h =>
    (hfg 0 (by rw [ENNReal.coe_zero]; exact h)).trans (h0 h)
  have hlf : ∀ x : ℝ≥0, 0 < x → (x : ℝ≥0∞) = T → ∃ L, Tendsto f (𝓝[<] x) (𝓝 L) := by
    intro x hx hT
    obtain ⟨L, hL⟩ := hlim x hx hT
    exact ⟨L, hL.congr' (eventually_nhdsWithin_of_forall fun s hs =>
      (hfg s (by rw [← hT]; exact ENNReal.coe_lt_coe.2 hs)).symm)⟩
  have s := StageLaw.frzVal_spec hcf h0f hlf
  intro t ht
  rw [StageLaw.frzPath_eq s.1, s.2.2.1 t ht, hfg t ht]

/-! ### The drive read off the killed history -/

theorem adapted_const {Ω : Type*} [m : MeasurableSpace Ω] {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hζ : Measurable ζ) (hX : ∀ t, Measurable (X t)) :
    InteractingSLE.AdaptedBefore (Filtration.const ℝ≥0 m le_rfl) ζ X :=
  fun t _ hA => (measurableSet_lt measurable_const hζ).inter (hX t hA)

/-- The state at `t`, read along the dyadic times above `t`. -/
def hval {nL nR : ℕ} (x : HistorySpace nL nR) (t : ℝ≥0) : DrivingValue nL nR :=
  limUnder atTop fun n => x.2 (upperDyadic t n)

abbrev HS (w : Word) := HistorySpace w.left.length w.right.length

/-- **The killed drive of a history.** -/
def Ψ (w : Word) (x : HS w) : Drive :=
  (StageLaw.driveOf w (fun t x => (hval x t).1) (fun i t x => (hval x t).2.1 i)
    (fun j t x => (hval x t).2.2 j) Prod.fst x).killed w

/-- The killed history of a random drive. -/
abbrev kh (w : Word) {Ω : Type} (X : Ω → Drive) : Ω → HS w :=
  killedHistory (fun t ω => (X ω).W t) (fun i t ω => (X ω).left w i t)
    (fun j t ω => (X ω).right w j t) (Drive.life ∘ X)

theorem measurable_Ψ (w : Word) : Measurable (Ψ w) := by
  have hm : ∀ t, Measurable fun x : HS w => hval x t := fun t => by
    show Measurable fun x : HS w => limUnder atTop fun n => x.2 (upperDyadic t n)
    exact (StronglyMeasurable.limUnder fun n =>
      ((measurable_pi_apply (upperDyadic t n)).comp measurable_snd).stronglyMeasurable).measurable
  have hζ : Measurable (Prod.fst : HS w → ℝ≥0∞) := measurable_fst
  exact measurable_killed w (StageLaw.measurable_driveOf
      (adapted_const hζ fun t => measurable_fst.comp (hm t))
      (fun i => adapted_const hζ fun t =>
        (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (hm t))))
      (fun j => adapted_const hζ fun t =>
        (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (hm t)))))
    StageLaw.continuous_driveOf

section Evolution

variable {q : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ}

/-- **Almost surely the killed drive is read off the killed history.** -/
theorem ae_killed_eq (hq : 0 < q) (hE : Evolves q w P F X B) :
    ∀ᵐ ω ∂P, (X ω).killed w = Ψ w (kh w X ω) := by
  haveI := hE.1
  filter_upwards [hE.2.2.2.2.2,
    InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE.2 hq] with ω hp hl
  have hv : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → hval (kh w X ω) t =
      ((X ω).W t, fun i => (X ω).left w i t, fun j => (X ω).right w j t) := by
    intro t ht
    have hU : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < (X ω).life} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    have hc : ContinuousAt (fun s : ℝ≥0 =>
        ((X ω).W s, fun i => (X ω).left w i s, fun j => (X ω).right w j s)) t :=
      (hp.2.2.2.1.prodMk ((continuousOn_pi.2 hp.2.2.2.2.1).prodMk
        (continuousOn_pi.2 hp.2.2.2.2.2.1))).continuousAt (hU.mem_nhds ht)
    have hd := InteractingSLE.LawUnique.tendsto_dyadicTime_upperDyadic t
    have hev : ∀ᶠ n in atTop, (dyadicTime (upperDyadic t n) : ℝ≥0∞) < (X ω).life :=
      (tendsto_order.1 ((ENNReal.continuous_coe.tendsto t).comp hd)).2 _ ht
    unfold hval
    refine Tendsto.limUnder_eq ((hc.tendsto.comp hd).congr' (hev.mono fun n hn => ?_))
    show _ = (if (dyadicTime (upperDyadic t n) : ℝ≥0∞) < (X ω).life then _ else 0)
    rw [if_pos hn]
    rfl
  have hlim : ∀ y : ℝ≥0, 0 < y → (y : ℝ≥0∞) = (X ω).life →
      ∃ (w₀ : ℝ) (vL₀ : Fin w.left.length → ℝ) (vR₀ : Fin w.right.length → ℝ),
        Tendsto (fun t => ((X ω).W t, fun i => (X ω).left w i t, fun j => (X ω).right w j t))
          (𝓝[<] y) (𝓝 (w₀, vL₀, vR₀)) := fun y hy hT => by
    obtain ⟨a, b, c, h, -⟩ := hl y hy hT
    exact ⟨a, b, c, h⟩
  show (X ω).killed w = (StageLaw.driveOf w (fun t x => (hval x t).1)
    (fun i t x => (hval x t).2.1 i) (fun j t x => (hval x t).2.2 j) Prod.fst (kh w X ω)).killed w
  refine killed_eq rfl ?_ ?_
  · intro t ht
    refine (frz_agree hp.2.2.2.1 (fun t ht => congrArg Prod.fst (hv t ht)) (fun _ => hp.1)
      (fun y hy hT => ?_) t ht).symm
    obtain ⟨a, _, _, h⟩ := hlim y hy hT
    exact ⟨a, (continuous_fst.tendsto _).comp h⟩
  · rintro (_ | _) i hi t ht
    · have hi' : i < w.left.length := by simpa [Word.atSide, Side.select] using hi
      simp only [StageLaw.driveOf, StageLaw.mkDrive, StageLaw.mkV, dif_pos hi']
      refine (frz_agree (hp.2.2.2.2.1 ⟨i, hi'⟩) (fun t ht => ?_) (fun _ => hp.2.1 ⟨i, hi'⟩)
        (fun y hy hT => ?_) t ht).symm
      · exact congrFun (congrArg (fun p => p.2.1) (hv t ht)) ⟨i, hi'⟩
      · obtain ⟨_, a, _, h⟩ := hlim y hy hT
        exact ⟨a ⟨i, hi'⟩, ((continuous_apply _).tendsto _).comp
          ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp h))⟩
    · have hi' : i < w.right.length := by simpa [Word.atSide, Side.select] using hi
      simp only [StageLaw.driveOf, StageLaw.mkDrive, StageLaw.mkV, dif_pos hi']
      refine (frz_agree (hp.2.2.2.2.2.1 ⟨i, hi'⟩) (fun t ht => ?_) (fun _ => hp.2.2.1 ⟨i, hi'⟩)
        (fun y hy hT => ?_) t ht).symm
      · exact congrFun (congrArg (fun p => p.2.2) (hv t ht)) ⟨i, hi'⟩
      · obtain ⟨_, _, a, h⟩ := hlim y hy hT
        exact ⟨a ⟨i, hi'⟩, ((continuous_apply _).tendsto _).comp
          ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp h))⟩

theorem measurable_kh (hE : Evolves q w P F X B) : Measurable (kh w X) :=
  InteractingSLE.LawUnique.measurable_killedHistory
    (InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE.2)

theorem aemeasurable_killed (hq : 0 < q) (hE : Evolves q w P F X B) :
    AEMeasurable (fun ω => (X ω).killed w) P :=
  ⟨_, (measurable_Ψ w).comp (measurable_kh hE), ae_killed_eq hq hE⟩

theorem map_killed (hq : 0 < q) (hE : Evolves q w P F X B) :
    P.map (fun ω => (X ω).killed w) = (P.map (kh w X)).map (Ψ w) := by
  rw [Measure.map_map (measurable_Ψ w) (measurable_kh hE)]
  exact Measure.map_congr (ae_killed_eq hq hE)

/-- **Reciprocal gaps and force-point transport.** -/
theorem ae_reciprocal_transports (hE : Evolves q w P F X B) :
    ∀ᵐ ω ∂P, (X ω).reciprocal w ∧ (X ω).transports w := by
  filter_upwards [hE.2.2.2.2.2] with ω hp
  obtain ⟨hw0, hvL0, hvR0, hwc, -, -, -, hvLw, hwvR, -, hgL, hgR, -⟩ := id hp
  refine ⟨?_, fun t ht => ?_⟩
  · rintro t ht (_ | _) i hi
    · exact hgL t ht ⟨i, by simpa [Word.atSide, Side.select] using hi⟩
    · exact hgR t ht ⟨i, by simpa [Word.atSide, Side.select] using hi⟩
  have hcont : Continuous ((X ω).stopW t) :=
    hwc.comp_continuous (continuous_const.min continuous_id) fun u =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left t u)) ht
  have hs0 : (X ω).stopW t 0 = 0 := by
    show (X ω).W (min t 0) = 0
    rw [min_eq_right zero_le]
    exact hw0
  have hlife0 : ((0 : ℝ≥0) : ℝ≥0∞) < (Drive.life ∘ X) ω :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 zero_le) ht
  have ht' : ENNReal.ofReal (t : ℝ) < (Drive.life ∘ X) ω := by
    rw [ENNReal.ofReal_coe_nnreal]; exact ht
  have hfr : ∀ r : ℝ, InteractingSLE.frozenDrive (fun s => (X ω).W s) (t : ℝ) r =
      (X ω).stopW t r.toNNReal := by
    intro r
    show (X ω).W (min r (t : ℝ)).toNNReal = (X ω).W (min t r.toNNReal)
    congr 1
    rcases le_total r t with h | h
    · rw [min_eq_left h, min_eq_right (Real.toNNReal_le_iff_le_coe.2 h)]
    · rw [min_eq_right h, Real.toNNReal_coe, min_eq_left (by simpa using Real.toNNReal_le_toNNReal h)]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hx : w.xL i ≤ 0 := by linarith [hvLw 0 hlife0 i, hvL0 i, hw0]
    refine ⟨_, InteractingSLE.Certify2426.isLeftForceImage_iff.2 ⟨hcont, hs0, hx, fun s => rfl⟩,
      fun s hs => ?_⟩
    exact (InteractingSLE.Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp ht'
      (NNReal.coe_le_coe.2 hs.2) i).trans (by simp only [hfr])
  · have hx : 0 ≤ w.xR j := by linarith [hwvR 0 hlife0 j, hvR0 j, hw0]
    refine ⟨_, InteractingSLE.Certify2426.isRightForceImage_iff.2 ⟨hcont, hs0, hx, fun s => rfl⟩,
      fun s hs => ?_⟩
    exact (InteractingSLE.Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp ht'
      (NNReal.coe_le_coe.2 hs.2) j).trans
      (congrArg (fun f => InteractingSLE.MartChar.RealFlow.rightImg f (w.xR j) (s : ℝ))
        (funext hfr))

end Evolution

/-! ### Uniqueness of the driving law -/

theorem killedStateLawUnique {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    InteractingSLE.LawUnique.KilledStateLawUnique q w.xL w.xR w.ρL w.ρR :=
  fun h₁ _ _ _ _ _ _ _ _ _ _ h₂ n ts A hA =>
    InteractingSLE.IsIntegratedSLEEvolution.measure_killedState_eq hq hw h₁ h₂ n ts A hA

/-- **The law of the killed drive does not depend on the evolution.** -/
theorem law_eq {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered)
    {Ω₁ : Type} [m₁ : MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {F₁ : Filtration ℝ≥0 m₁}
    {X₁ : Ω₁ → Drive} {B₁ : ℝ≥0 → Ω₁ → ℝ} (h₁ : Evolves q w P₁ F₁ X₁ B₁)
    {Ω₂ : Type} [m₂ : MeasurableSpace Ω₂] {P₂ : Measure Ω₂} {F₂ : Filtration ℝ≥0 m₂}
    {X₂ : Ω₂ → Drive} {B₂ : ℝ≥0 → Ω₂ → ℝ} (h₂ : Evolves q w P₂ F₂ X₂ B₂) :
    P₁.map (fun ω => (X₁ ω).killed w) = P₂.map (fun ω => (X₂ ω).killed w) := by
  have := h₁.1
  have := h₂.1
  rw [map_killed hq h₁, map_killed hq h₂]
  exact congrArg (fun μ => μ.map (Ψ w)) (InteractingSLE.LawUnique.map_killedHistory_eq
    (killedStateLawUnique hq hw) h₁.2
    (InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving h₁.2) h₂.2
    (InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving h₂.2))

end IGBlueprint.Lib.N2_1
