import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N78_TrlFinObs

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 8773 to 9305, with text and names unchanged,
over the common words `N78_1FinWrd`. The auxiliary of the trial is measurable. -/

section
/-! The part `AuxTrialMeas` of the root of clause 1 of `trial_measurable` is proved from `AuxMeas` and `BaseMeas`:
the auxiliary of the trial (the first admissible list of rational vertices, then the simple end of the ray) is a.e.
measurable in the paths and the auxiliary curve. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib

namespace IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

local instance sphBorel_aux : BorelSpace Sph := ⟨rfl⟩

/-! ### General tools -/

theorem um_preimage {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {S : Set β} (hS : UM S) {f : α → β}
    {ν : Measure α} [IsFiniteMeasure ν] (hf : AEMeasurable f ν) : NullMeasurableSet (f ⁻¹' S) ν := by
  have hq : Measure.QuasiMeasurePreserving (hf.mk f) ν (ν.map f) :=
    ⟨hf.measurable_mk, by rw [← Measure.map_congr hf.ae_eq_mk]⟩
  refine ((hS (ν.map f)).preimage hq).congr ?_
  filter_upwards [hf.ae_eq_mk] with a h
  show (hf.mk f a ∈ S) = (f a ∈ S)
  rw [← h]

/-- A function defined by the first index at which something holds. -/
theorem aem_find {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} (A : ℕ → Set α)
    (hA : ∀ n, NullMeasurableSet (A n) ν) (f : ℕ → α → β) (hf : ∀ n, AEMeasurable (f n) (ν.restrict (A n)))
    (g : α → β) (hg : AEMeasurable g ν) (F : α → β)
    (h1 : ∀ w (h : ∃ n, w ∈ A n), F w = f (Nat.find h) w) (h2 : ∀ w, ¬(∃ n, w ∈ A n) → F w = g w) :
    AEMeasurable F ν := by
  set B : ℕ → Set α := fun n => A n ∩ ⋂ j : Fin n, (A j)ᶜ with hB
  set Z : Option ℕ → Set α := fun i => i.elim (⋃ n, A n)ᶜ B with hZ
  have hZn : ∀ i, NullMeasurableSet (Z i) ν := by
    rintro (_ | n)
    · exact (NullMeasurableSet.iUnion hA).compl
    · exact (hA n).inter (NullMeasurableSet.iInter fun j => (hA j).compl)
  have hcover : (⋃ i, Z i) = univ := by
    refine eq_univ_of_forall fun w => mem_iUnion.2 ?_
    by_cases h : ∃ n, w ∈ A n
    · exact ⟨some (Nat.find h), Nat.find_spec h, mem_iInter.2 fun j => Nat.find_min h j.2⟩
    · exact ⟨none, fun h' => h (mem_iUnion.1 h')⟩
  have key : AEMeasurable F (ν.restrict (⋃ i, Z i)) := by
    refine aemeasurable_iUnion_iff.2 fun i => ?_
    cases i with
    | none =>
      refine (hg.restrict (s := Z none)).congr ?_
      filter_upwards [ae_restrict_mem₀ (hZn none)] with w hw
      exact (h2 w fun ⟨n, hn⟩ => hw (mem_iUnion.2 ⟨n, hn⟩)).symm
    | some n =>
      have hsub : Z (some n) ⊆ A n := fun w hw => hw.1
      refine ((hf n).mono_measure (Measure.restrict_mono hsub le_rfl)).congr ?_
      filter_upwards [ae_restrict_mem₀ (hZn (some n))] with w hw
      have h : ∃ n, w ∈ A n := ⟨n, hw.1⟩
      have e : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨hw.1, fun j hj => mem_iInter.1 hw.2 ⟨j, hj⟩⟩
      rw [h1 w h, e]
  rwa [hcover, Measure.restrict_univ] at key

/-- A raw curve read at a real time. -/
def extR (c : RawCurve) (t : ℝ) : Sph := c (projIcc 0 1 zero_le_one t)

theorem extR_mem (c : RawCurve) {t : ℝ} (ht : t ∈ unitInterval) : extR c t = c ⟨t, ht⟩ := by
  unfold extR
  rw [projIcc_of_mem]

theorem continuous_extR (c : RawCurve) : Continuous (extR c) := c.continuous.comp continuous_projIcc

theorem meas_extR : Measurable fun q : RawCurve × ℝ => extR q.1 q.2 := by
  have h : Continuous fun q : RawCurve × ℝ => extR q.1 q.2 := by
    have hp : Continuous (projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
    unfold extR
    exact continuous_eval.comp (continuous_fst.prodMk (hp.comp continuous_snd))
  exact h.measurable

/-- Paths which are continuous a.e. and have a.e. measurable values are measurable raw curves. -/
theorem aem_raw {α : Type} [MeasurableSpace α] {ν : Measure α} (f : α → ℝ → Sph)
    (hc : ∀ᵐ w ∂ν, ContinuousOn (f w) unitInterval)
    (hm : ∀ t : unitInterval, AEMeasurable (fun w => f w t) ν) :
    ∃ R : α → RawCurve, AEMeasurable R ν ∧ ∀ᵐ w ∂ν, ∀ t ∈ unitInterval, f w t = extR (R w) t := by
  set X : α → RawCurve := fun w => if h : Continuous fun u : unitInterval => f w u then ⟨_, h⟩ else
    ContinuousMap.const _ pole with hX
  have h4 : ∀ w, (Continuous fun u : unitInterval => f w u) → ∀ u, X w u = f w u := fun w hw u => by
    simp only [hX, dite_eq_left hw]
    rfl
  have hc' : ∀ᵐ w ∂ν, Continuous fun u : unitInterval => f w u :=
    hc.mono fun w hw => continuousOn_iff_continuous_domRestrict.1 hw
  have h5 : AEMeasurable X ν := by
    refine NullMeasurable.aemeasurable ?_
    refine (ContinuousMap.measurable_iff_eval (X := unitInterval) (Y := Sph)
      (Z := NullMeasurableSpace α ν) (g := X)).2 fun u => ?_
    exact ((hm u).congr (hc'.mono fun w hw => (h4 w hw u).symm)).nullMeasurable
  refine ⟨X, h5, ?_⟩
  filter_upwards [hc'] with w hw t ht
  rw [extR_mem _ ht, h4 w hw]

theorem meet_mem {c F : ℝ → Sph} (hc : ContinuousOn c unitInterval) (hF : ContinuousOn F unitInterval)
    (hm : ∃ t ∈ unitInterval, c t ∈ F '' unitInterval) :
    meetTime c F ∈ unitInterval ∧ c (meetTime c F) ∈ F '' unitInterval := by
  have hS : IsClosed (unitInterval ∩ c ⁻¹' (F '' unitInterval)) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn hF).isClosed
  obtain ⟨t, ht, h⟩ := hm
  exact hS.csInf_mem ⟨t, ht, h⟩ ⟨0, fun s hs => hs.1.1⟩

/-- `splice` reads its two paths on the unit interval only. -/
theorem splice_congr {c c' F F' : ℝ → Sph} (hc : ∀ t ∈ unitInterval, c t = c' t)
    (hF : ∀ t ∈ unitInterval, F t = F' t)
    (hm : meetTime c F ∈ unitInterval ∧ c (meetTime c F) ∈ F '' unitInterval) {s : ℝ} (hs : s ∈ unitInterval) :
    splice c F s = splice c' F' s := by
  have h1 : meetTime c F = meetTime c' F' := by
    unfold meetTime
    congr 1
    ext t
    simp only [mem_inter_iff, mem_preimage]
    refine and_congr_right fun ht => ?_
    rw [hc t ht, image_congr hF]
  have h2 : meetPar c F = meetPar c' F' := by
    unfold meetPar
    rw [← h1, ← hc _ hm.1]
    have key : ∀ (p q : ℝ → Prop), p = q → ∀ (k : ℝ),
        (if h : ∃ a, p a then h.choose else k) = (if h : ∃ a, q a then h.choose else k) := by
      rintro p q rfl k
      rfl
    unfold Function.invFunOn
    refine key _ _ (funext fun a => propext (and_congr_right fun ha => ?_)) _
    rw [hF a ha]
  have hb : meetPar c F ∈ unitInterval := Function.invFunOn_mem hm.2
  have ha := hm.1
  unfold splice
  rw [← h1, ← h2]
  set a := meetTime c F
  set b := meetPar c F
  have hL : 0 ≤ a + (1 - b) := add_nonneg ha.1 (sub_nonneg.2 hb.2)
  have h0 : 0 ≤ s * (a + (1 - b)) := mul_nonneg hs.1 hL
  have h3 : s * (a + (1 - b)) ≤ a + (1 - b) := mul_le_of_le_one_left hL hs.2
  split_ifs with h
  · exact hc _ ⟨h0, h.trans ha.2⟩
  · have h' := (not_le.1 h).le
    refine hF _ ⟨?_, ?_⟩
    · linarith [hb.1]
    · linarith

/-! ### The splice of two measurable raw curves -/

theorem um_meet (x : ℝ) : UM {v : RawCurve × RawCurve | meetTime (extR v.1) (extR v.2) < x} := by
  haveI : CompleteSpace Sph := inferInstance
  haveI : StandardBorelSpace RawCurve := inferInstance
  have hex : ∀ y : ℝ, MeasurableSet {z : (RawCurve × RawCurve) × (ℝ × ℝ) |
      z.2.1 ∈ unitInterval ∧ z.2.2 ∈ unitInterval ∧ extR z.1.1 z.2.1 = extR z.1.2 z.2.2 ∧ z.2.1 < y} := by
    intro y
    refine ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun
        (meas_extR.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
        (meas_extR.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const)))
  have h : UM {v : RawCurve × RawCurve |
      (∃ q : ℝ × ℝ, q.1 ∈ unitInterval ∧ q.2 ∈ unitInterval ∧ extR v.1 q.1 = extR v.2 q.2 ∧ q.1 < x) ∨
      ((¬∃ q : ℝ × ℝ, q.1 ∈ unitInterval ∧ q.2 ∈ unitInterval ∧ extR v.1 q.1 = extR v.2 q.2 ∧ q.1 < 2) ∧
        0 < x)} :=
    UM.or (um_ex (hex x)) (UM.and (um_nex (hex 2)) (UM.const _))
  refine h.congr fun v => ?_
  set S := unitInterval ∩ extR v.1 ⁻¹' (extR v.2 '' unitInterval) with hSd
  have hex' : ∀ y : ℝ, (∃ q : ℝ × ℝ, q.1 ∈ unitInterval ∧ q.2 ∈ unitInterval ∧ extR v.1 q.1 = extR v.2 q.2 ∧
      q.1 < y) ↔ ∃ t ∈ S, t < y := by
    intro y
    constructor
    · rintro ⟨⟨t, u⟩, ht, hu, h, hy⟩
      exact ⟨t, ⟨ht, u, hu, h.symm⟩, hy⟩
    · rintro ⟨t, ⟨ht, u, hu, h⟩, hy⟩
      exact ⟨(t, u), ht, hu, h.symm, hy⟩
  have h2 : (∃ t ∈ S, t < (2:ℝ)) ↔ S.Nonempty :=
    ⟨fun ⟨t, ht, _⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨t, ht, ht.1.2.trans_lt one_lt_two⟩⟩
  show meetTime (extR v.1) (extR v.2) < x ↔ _
  rw [hex' x, hex' 2, h2]
  unfold meetTime
  rw [← hSd]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · rw [csInf_lt_iff ⟨0, fun s hs => hs.1.1⟩ hS]
    exact ⟨Or.inl, fun h => h.resolve_right fun h' => h'.1 hS⟩

theorem um_meas {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} [IsFiniteMeasure ν]
    (F : β → ℝ) (h : ∀ x : ℝ, UM {v | F v < x}) {g : α → β} (hg : AEMeasurable g ν) :
    AEMeasurable (fun w => F (g w)) ν := by
  have H : ∀ x : ℝ, NullMeasurableSet ((fun w => F (g w)) ⁻¹' Iio x) ν := fun x => um_preimage (h x) hg
  refine NullMeasurable.aemeasurable ?_
  exact measurable_of_Iio (δ := NullMeasurableSpace α ν) H

attribute [local irreducible] extR meetTime

theorem aem_splice {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] (C G : α → RawCurve)
    (hC : AEMeasurable C ν) (hG : AEMeasurable G ν) (hinj : ∀ᵐ w ∂ν, InjOn (extR (G w)) unitInterval) (s : ℝ) :
    AEMeasurable (fun w => splice (extR (C w)) (extR (G w)) s) ν := by
  haveI : CompleteSpace Sph := inferInstance
  haveI : StandardBorelSpace RawCurve := inferInstance
  have ha : AEMeasurable (fun w => meetTime (extR (C w)) (extR (G w))) ν :=
    um_meas (fun v : RawCurve × RawCurve => meetTime (extR v.1) (extR v.2)) um_meet (hC.prodMk hG)
  have hy : AEMeasurable (fun w => extR (C w) (meetTime (extR (C w)) (extR (G w)))) ν :=
    meas_extR.comp_aemeasurable (hC.prodMk ha)
  have hb : AEMeasurable (fun w => meetPar (extR (C w)) (extR (G w))) ν := by
    refine NullMeasurable.aemeasurable fun B hB => ?_
    set k : ℝ := Classical.choice (inferInstance : Nonempty ℝ) with hk
    have hex : ∀ B' : Set ℝ, MeasurableSet B' → MeasurableSet {z : (RawCurve × Sph) × ℝ |
        z.2 ∈ unitInterval ∧ extR z.1.1 z.2 = z.1.2 ∧ z.2 ∈ B'} := fun B' hB' =>
      (measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
        ((measurableSet_eq_fun (meas_extR.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
          (measurable_snd.comp measurable_fst)).inter (measurable_snd hB'))
    have hE : UM {v : RawCurve × Sph | (∃ u : ℝ, u ∈ unitInterval ∧ extR v.1 u = v.2 ∧ u ∈ B) ∨
        ((¬∃ u : ℝ, u ∈ unitInterval ∧ extR v.1 u = v.2 ∧ u ∈ univ) ∧ k ∈ B)} :=
      UM.or (um_ex (hex B hB)) (UM.and (um_nex (hex univ MeasurableSet.univ)) (UM.const _))
    refine (um_preimage hE (hG.prodMk hy)).congr ?_
    filter_upwards [hinj] with w hw
    refine propext ?_
    set y := extR (C w) (meetTime (extR (C w)) (extR (G w))) with hyd
    show ((∃ u : ℝ, u ∈ unitInterval ∧ extR (G w) u = y ∧ u ∈ B) ∨
        ((¬∃ u : ℝ, u ∈ unitInterval ∧ extR (G w) u = y ∧ u ∈ univ) ∧ k ∈ B)) ↔
      Function.invFunOn (extR (G w)) unitInterval y ∈ B
    by_cases h : ∃ u ∈ unitInterval, extR (G w) u = y
    · have h1 := Function.invFunOn_mem h
      have h2 := Function.invFunOn_eq h
      constructor
      · rintro (⟨u, hu, he, huB⟩ | ⟨hn, -⟩)
        · rwa [hw h1 hu (h2.trans he.symm)]
        · obtain ⟨u, hu, he⟩ := h
          exact (hn ⟨u, hu, he, mem_univ _⟩).elim
      · intro hm
        exact Or.inl ⟨_, h1, h2, hm⟩
    · have h1 : Function.invFunOn (extR (G w)) unitInterval y = k := Function.invFunOn_neg h
      rw [h1]
      constructor
      · rintro (⟨u, hu, he, -⟩ | ⟨-, hm⟩)
        · exact (h ⟨u, hu, he⟩).elim
        · exact hm
      · intro hm
        exact Or.inr ⟨fun ⟨u, hu, he, _⟩ => h ⟨u, hu, he⟩, hm⟩
  have hΨ : Measurable fun q : (RawCurve × RawCurve) × (ℝ × ℝ) =>
      if s * (q.2.1 + (1 - q.2.2)) ≤ q.2.1 then extR q.1.1 (s * (q.2.1 + (1 - q.2.2)))
      else extR q.1.2 (q.2.2 + (s * (q.2.1 + (1 - q.2.2)) - q.2.1)) := by
    have ha' : Measurable fun q : (RawCurve × RawCurve) × (ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
    have hb' : Measurable fun q : (RawCurve × RawCurve) × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
    have hm : Measurable fun q : (RawCurve × RawCurve) × (ℝ × ℝ) => s * (q.2.1 + (1 - q.2.2)) :=
      (ha'.add (measurable_const.sub hb')).const_mul s
    refine Measurable.ite (measurableSet_le hm ha') ?_ ?_
    · exact meas_extR.comp ((measurable_fst.comp measurable_fst).prodMk hm)
    · exact meas_extR.comp ((measurable_snd.comp measurable_fst).prodMk (hb'.add (hm.sub ha')))
  have h := hΨ.comp_aemeasurable ((hC.prodMk hG).prodMk (ha.prodMk hb))
  exact h

/-! ### Segments and chains -/

theorem aem_seg {α : Type} [MeasurableSpace α] {ν : Measure α} {p q : α → ℂ} (hp : AEMeasurable p ν)
    (hq : AEMeasurable q ν) (t : ℝ) : AEMeasurable (fun w => seg (p w) (q w) t) ν := by
  have h : Measurable pt := (show Continuous pt from OnePoint.continuous_coe).measurable
  exact h.comp_aemeasurable (hp.add ((hq.sub hp).const_mul (t : ℂ)))

theorem aem_chain {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] (W : α → ℕ → ℂ)
    (hW : ∀ i, AEMeasurable (fun w => W w i) ν) (U : α → Set ℂ) (m : ℕ)
    (hne : ∀ᵐ w ∂ν, ∀ i ≤ m, W w (i + 1) ≠ W w 0)
    (hU : ∀ᵐ w ∂ν, ∀ i ≤ m, segment ℝ (W w i) (W w (i + 1)) ⊆ U w) :
    ∀ n ≤ m, ∀ t : unitInterval, AEMeasurable (fun w => chain (W w) n t) ν := by
  intro n
  induction n with
  | zero =>
    intro _ t
    exact aem_seg (hW 0) (hW 1) t
  | succ n ih =>
    intro hn t
    have hn' : n ≤ m := n.le_succ.trans hn
    have hcont : ∀ᵐ w ∂ν, ContinuousOn (chain (W w) n) unitInterval ∧ chain (W w) n 1 = pt (W w (n + 1)) := by
      filter_upwards [hne, hU] with w h1 h2
      have h := chain_spec (W w) (U w) n (fun i hi => h1 i (hi.trans hn')) (fun i hi => h2 i (hi.trans hn'))
      exact ⟨h.1, h.2.2.2.1⟩
    set q' : α → ℂ := fun w => if W w (n + 1) = W w (n + 2) then W w (n + 1) + 1 else W w (n + 2) with hq'
    have hsel : Measurable fun z : ℂ × ℂ => if z.1 = z.2 then z.1 + 1 else z.2 :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (measurable_fst.add_const 1)
        measurable_snd
    have hq'm : AEMeasurable q' ν := hsel.comp_aemeasurable ((hW (n + 1)).prodMk (hW (n + 2)))
    have hpq : ∀ w, W w (n + 1) ≠ q' w := by
      intro w
      simp only [hq']
      split_ifs with h
      · intro e
        exact one_ne_zero (left_eq_add.1 e)
      · exact h
    obtain ⟨R, hR, hRe⟩ := aem_raw (ν := ν) (fun w => chain (W w) n) (hcont.mono fun w h => h.1)
      (fun t => ih hn' t)
    obtain ⟨G, hG, hGe⟩ := aem_raw (ν := ν) (fun w => seg (W w (n + 1)) (q' w))
      (Eventually.of_forall fun w => (continuous_seg _ _).continuousOn) (fun t => aem_seg (hW (n + 1)) hq'm t)
    have hinj : ∀ᵐ w ∂ν, InjOn (extR (G w)) unitInterval := by
      filter_upwards [hGe] with w hw
      exact (injective_seg (hpq w)).injOn.congr hw
    have hsp := aem_splice R G hR hG hinj t
    have hite : Measurable fun z : (ℂ × ℂ) × (Sph × Sph) => if z.1.1 = z.1.2 then z.2.1 else z.2.2 :=
      Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)) (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)
    have h := hite.comp_aemeasurable (((hW (n + 1)).prodMk (hW (n + 2))).prodMk ((ih hn' t).prodMk hsp))
    refine h.congr ?_
    filter_upwards [hcont, hRe, hGe] with w hc hr hg
    show (if W w (n + 1) = W w (n + 2) then chain (W w) n t else splice (extR (R w)) (extR (G w)) t) =
      chain (W w) (n + 1) t
    by_cases he : W w (n + 1) = W w (n + 2)
    · rw [if_pos he]
      exact (congrFun (if_pos he : chain (W w) (n + 1) = chain (W w) n) _).symm
    · rw [if_neg he]
      have hq : q' w = W w (n + 2) := if_neg he
      have e1 : chain (W w) (n + 1) = splice (chain (W w) n) (seg (W w (n + 1)) (W w (n + 2))) := if_neg he
      rw [e1, ← hq]
      have hm : ∃ s ∈ unitInterval, chain (W w) n s ∈ seg (W w (n + 1)) (q' w) '' unitInterval :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [hc.2]; simp [seg]⟩
      exact (splice_congr hr hg (meet_mem hc.1 (continuous_seg _ _).continuousOn hm) t.2).symm

/-! ### The auxiliary of the trial -/

/-- `auxTrial` with the auxiliary as a free curve. -/
def auxTrialG (e : Exp) (j : Bool) (x : DirectedPair) (r : Curve) : Curve :=
  let z := value (r.run (endTime r))
  if h : ∃ n : ℕ, admissible e x j z (Denumerable.ofNat (List (ℚ × ℚ)) n) then
    let l := Denumerable.ofNat (List (ℚ × ℚ)) (Nat.find h)
    Curve.ofFun (splice (chain (vert (e.seed j) z l) l.length) (endPath r))
  else r

theorem auxTrial_eq (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) :
    auxTrial e x γ j = auxTrialG e j x (aux e x γ j) := rfl

theorem m_vert (e : Exp) (j : Bool) (l : List (ℚ × ℚ)) (i : ℕ) : Measurable fun z : ℂ => vert (e.seed j) z l i := by
  cases i with
  | zero => exact measurable_const
  | succ i =>
    show Measurable fun z : ℂ => (l[i]?).elim z fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I
    cases l[i]? with
    | none => exact measurable_id
    | some q => exact measurable_const

theorem um_admissible (e : Exp) (j : Bool) (l : List (ℚ × ℚ)) :
    UM {v : DirectedPair × ℂ | admissible e v.1 j v.2 l} := by
  have hv : ∀ i, Measurable fun v : DirectedPair × ℂ => vert (e.seed j) v.2 l i :=
    fun i => (m_vert e j l i).comp measurable_snd
  refine UM.and (UM.all fun i => ?_) (UM.all fun i => ?_)
  · by_cases hi : i ≤ l.length
    · have h : UM {v : DirectedPair × ℂ | vert (e.seed j) v.2 l (i + 1) ≠ e.seed j} :=
        UM.of (measurableSet_eq_fun (hv (i + 1)) measurable_const).compl
      exact h.congr fun v => ⟨fun h' => h' hi, fun h' _ => h'⟩
    · exact (UM.const True).congr fun v => ⟨fun _ => trivial, fun _ h => (hi h).elim⟩
  · by_cases hi : i ≤ l.length
    swap
    · exact (UM.const True).congr fun v => ⟨fun _ => trivial, fun _ h => (hi h).elim⟩
    set P : (DirectedPair × ℂ) × (ℝ × ℝ) → ℂ := fun z => vert (e.seed j) z.1.2 l i +
      (z.2.1 : ℂ) * (vert (e.seed j) z.1.2 l (i + 1) - vert (e.seed j) z.1.2 l i) with hP
    have hPm : Measurable P :=
      ((hv i).comp measurable_fst).add ((Complex.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).mul
        (((hv (i + 1)).comp measurable_fst).sub ((hv i).comp measurable_fst)))
    have hpt : Measurable pt := (show Continuous pt from OnePoint.continuous_coe).measurable
    have h : UM {v : DirectedPair × ℂ | ¬∃ q : ℝ × ℝ, q.1 ∈ Icc (0:ℝ) 1 ∧
        (P (v, q) ∉ Metric.ball (e.seed j) (e.radius j) ∨
          (q.2 ∈ unitInterval ∧ (pt (P (v, q)) = v.1.1.run q.2 ∨ pt (P (v, q)) = v.1.2.run q.2)))} := by
      refine um_nex ?_
      have hs : Measurable fun z : (DirectedPair × ℂ) × (ℝ × ℝ) => z.2.2 := measurable_snd.comp measurable_snd
      refine ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
        (((hPm measurableSet_ball).compl).union
          ((hs (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter ((measurableSet_eq_fun (hpt.comp hPm) ?_).union
            (measurableSet_eq_fun (hpt.comp hPm) ?_))))
      · exact meas_run.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk hs)
      · exact meas_run.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk hs)
    refine h.congr fun v => ?_
    have hseg : segment ℝ (vert (e.seed j) v.2 l i) (vert (e.seed j) v.2 l (i + 1)) =
        (fun t : ℝ => vert (e.seed j) v.2 l i +
          (t : ℂ) * (vert (e.seed j) v.2 l (i + 1) - vert (e.seed j) v.2 l i)) '' Icc (0:ℝ) 1 := by
      rw [segment_eq_image']
      exact image_congr fun t _ => by rw [Complex.real_smul]
    constructor
    · rintro hsub ⟨⟨t, s⟩, ht, hbad⟩
      have hm := hsub hi (hseg ▸ ⟨t, ht, rfl⟩ : P (v, (t, s)) ∈
        segment ℝ (vert (e.seed j) v.2 l i) (vert (e.seed j) v.2 l (i + 1)))
      rcases hbad with hb | ⟨hs, hb | hb⟩
      · exact hb hm.1
      · exact hm.2 (Or.inl ⟨s, hs, hb.symm⟩)
      · exact hm.2 (Or.inr ⟨s, hs, hb.symm⟩)
    · intro hn _ p hp
      rw [hseg] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      refine ⟨?_, ?_⟩
      · by_contra hb
        exact hn ⟨(t, 0), ht, Or.inl hb⟩
      · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
        · exact hn ⟨(t, s), ht, Or.inr ⟨hs, Or.inl he.symm⟩⟩
        · exact hn ⟨(t, s), ht, Or.inr ⟨hs, Or.inr he.symm⟩⟩

attribute [local irreducible] endTime splice chain

theorem aem_endTime {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (x : α → DirectedPair) (r : α → Curve) (hx : AEMeasurable x ν) (hr : AEMeasurable r ν) :
    AEMeasurable (fun w => endTime (r w)) ν := by
  -- the time from which the ray is used
  set A : ℕ → Set α := fun n => {w | simpleFrom (r w) ((Denumerable.ofNat ℚ n : ℚ) : ℝ)} with hAd
  have hAn : ∀ n, NullMeasurableSet (A n) ν := by
    intro n
    have hΦ : AEMeasurable (fun w => ((x w, fun _ => r w) : Pairs)) ν :=
      hx.prodMk (aemeasurable_pi_iff.2 fun _ => hr)
    exact um_preimage (um_simpleFrom true ((Denumerable.ofNat ℚ n : ℚ) : ℝ)) hΦ
  refine aem_find A hAn (fun n _ => ((Denumerable.ofNat ℚ n : ℚ) : ℝ)) (fun n => aemeasurable_const)
    (fun _ => 1 / 2) aemeasurable_const _ (fun w h => ?_) (fun w h => ?_)
  · have h' : ∃ n : ℕ, simpleFrom (r w) ((Denumerable.ofNat ℚ n : ℚ) : ℝ) := h
    unfold endTime
    rw [dif_pos h']
    try exact congrArg (fun n => ((Denumerable.ofNat ℚ n : ℚ) : ℝ)) (Nat.find_congr' Iff.rfl)
  · have h' : ¬∃ n : ℕ, simpleFrom (r w) ((Denumerable.ofNat ℚ n : ℚ) : ℝ) := h
    unfold endTime
    rw [dif_neg h']

/-- What `splice_spec` gives for the polygon of an admissible list and the simple end of the ray. -/
theorem splice_good (e : Exp) (j : Bool) (x : DirectedPair) (r : Curve) (z : ℂ) (hz : z = value (r.run (endTime r)))
    (l : List (ℚ × ℚ)) (W : ℕ → ℂ) (hWd : W = vert (e.seed j) z l) (h1 : ∀ i ≤ l.length, W (i + 1) ≠ W 0)
    (h2 : ∀ i ≤ l.length, segment ℝ (W i) (W (i + 1)) ⊆ auxRoom e x j)
    (h3 : simpleEnd r ∧ r.run (endTime r) ≠ pole ∧ r.run 1 ∈ x.1.trace ∪ x.2.trace) :
    ContinuousOn (chain W l.length) unitInterval ∧ InjOn (endPath r) unitInterval ∧
      (meetTime (chain W l.length) (endPath r) ∈ unitInterval ∧
        chain W l.length (meetTime (chain W l.length) (endPath r)) ∈ endPath r '' unitInterval) ∧
      ContinuousOn (splice (chain W l.length) (endPath r)) unitInterval := by
  have hend : ContinuousOn (endPath r) unitInterval :=
    ((N17_2Window.continuous_run r).comp (by fun_prop)).continuousOn
  obtain ⟨c1, c2, c3, c4, -⟩ := chain_spec W (auxRoom e x j) l.length h1 h2
  have hσ := endTime_spec h3.1
  have h1σ : 0 < 1 - endTime r := sub_pos.2 hσ.1.2
  have hmaps : MapsTo (fun t : ℝ => endTime r + (1 - endTime r) * t) unitInterval
      (Icc (endTime r) 1) := fun t ht =>
    ⟨le_add_of_nonneg_right (mul_nonneg h1σ.le ht.1), by
      nlinarith [mul_le_of_le_one_right h1σ.le ht.2]⟩
  have hinj : InjOn (endPath r) unitInterval :=
    hσ.2.1.comp (fun s _ t _ h => mul_left_cancel₀ h1σ.ne' (add_left_cancel h)) hmaps
  have hlast : W (l.length + 1) = z := by
    rw [hWd]
    show (l[l.length]?).elim z _ = z
    rw [List.getElem?_eq_none le_rfl]
    rfl
  have h0 : endPath r 0 = r.run (endTime r) := by simp [endPath]
  have h1' : endPath r 1 = r.run 1 := by
    unfold endPath
    rw [mul_one, add_sub_cancel]
  have hzpt : pt z = r.run (endTime r) := by
    have hp := h3.2.1
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hp
    simp only [hz, ← hu]
    rfl
  have hm : ∃ t ∈ unitInterval, chain W l.length t ∈ endPath r '' unitInterval :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [c4, hlast, hzpt, h0]⟩
  have hne' : chain W l.length 0 ≠ endPath r 1 := by
    rw [c3, h1']
    intro he
    have hroom : W 0 ∈ auxRoom e x j := h2 0 (Nat.zero_le _) (left_mem_segment ℝ _ _)
    exact hroom.2 (show pt (W 0) ∈ x.1.trace ∪ x.2.trace from he ▸ h3.2.2)
  exact ⟨c1, hinj, meet_mem c1 hend hm, (splice_spec c1 c2 hend hinj hm hne').1⟩

theorem aem_auxTrialG (e : Exp) (j : Bool) {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (x : α → DirectedPair) (r : α → Curve) (hx : AEMeasurable x ν) (hr : AEMeasurable r ν)
    (H : ∀ᵐ w ∂ν, simpleEnd (r w) ∧ (r w).run (endTime (r w)) ≠ pole ∧
      (r w).run 1 ∈ (x w).1.trace ∪ (x w).2.trace) :
    AEMeasurable (fun w => auxTrialG e j (x w) (r w)) ν := by
  have hT : AEMeasurable (fun w => endTime (r w)) ν := aem_endTime x r hx hr
  set z : α → ℂ := fun w => value ((r w).run (endTime (r w))) with hz
  have hzm : AEMeasurable z ν := N1_1.measurable_value.comp_aemeasurable (meas_run.comp_aemeasurable (hr.prodMk hT))
  -- the admissible lists
  set B : ℕ → Set α := fun n => {w | admissible e (x w) j (z w) (Denumerable.ofNat (List (ℚ × ℚ)) n)} with hBd
  have hBn : ∀ n, NullMeasurableSet (B n) ν := fun n =>
    um_preimage (um_admissible e j (Denumerable.ofNat (List (ℚ × ℚ)) n)) (hx.prodMk hzm)
  set f : ℕ → α → Curve := fun n w =>
    Curve.ofFun (splice (chain (vert (e.seed j) (z w) (Denumerable.ofNat (List (ℚ × ℚ)) n))
      (Denumerable.ofNat (List (ℚ × ℚ)) n).length) (endPath (r w))) with hfd
  have hf : ∀ n, AEMeasurable (f n) (ν.restrict (B n)) := by
    intro n
    set l := Denumerable.ofNat (List (ℚ × ℚ)) n with hl
    set ν' := ν.restrict (B n) with hν'
    have hr' : AEMeasurable r ν' := hr.restrict
    have hT' : AEMeasurable (fun w => endTime (r w)) ν' := hT.restrict
    set W : α → ℕ → ℂ := fun w => vert (e.seed j) (z w) l with hWd
    have hW : ∀ i, AEMeasurable (fun w => W w i) ν' := fun i => (m_vert e j l i).comp_aemeasurable hzm.restrict
    have hadm : ∀ᵐ w ∂ν', admissible e (x w) j (z w) l := ae_restrict_mem₀ (hBn n)
    have H' : ∀ᵐ w ∂ν', simpleEnd (r w) ∧ (r w).run (endTime (r w)) ≠ pole ∧
        (r w).run 1 ∈ (x w).1.trace ∪ (x w).2.trace := ae_restrict_of_ae H
    have hne : ∀ᵐ w ∂ν', ∀ i ≤ l.length, W w (i + 1) ≠ W w 0 := hadm.mono fun w h => h.1
    have hU : ∀ᵐ w ∂ν', ∀ i ≤ l.length, segment ℝ (W w i) (W w (i + 1)) ⊆ auxRoom e (x w) j :=
      hadm.mono fun w h => h.2
    have hend : ∀ w, ContinuousOn (endPath (r w)) unitInterval := fun w =>
      ((N17_2Window.continuous_run (r w)).comp (by fun_prop)).continuousOn
    have hendm : ∀ t : unitInterval, AEMeasurable (fun w => endPath (r w) t) ν' := fun t =>
      meas_run.comp_aemeasurable (hr'.prodMk (hT'.add ((aemeasurable_const.sub hT').mul_const (t : ℝ))))
    -- what `splice_spec` gives for almost every point
    have hgood : ∀ᵐ w ∂ν', ContinuousOn (chain (W w) l.length) unitInterval ∧
        InjOn (endPath (r w)) unitInterval ∧
        (meetTime (chain (W w) l.length) (endPath (r w)) ∈ unitInterval ∧
          chain (W w) l.length (meetTime (chain (W w) l.length) (endPath (r w))) ∈
            endPath (r w) '' unitInterval) ∧
        ContinuousOn (splice (chain (W w) l.length) (endPath (r w))) unitInterval := by
      filter_upwards [hne, hU, H'] with w h1 h2 h3
      exact splice_good e j (x w) (r w) (z w) rfl l (W w) rfl h1 h2 h3
    have hchain := aem_chain (ν := ν') W hW (fun w => auxRoom e (x w) j) l.length hne hU l.length le_rfl
    obtain ⟨R, hR, hRe⟩ := aem_raw (ν := ν') (fun w => chain (W w) l.length) (hgood.mono fun w h => h.1) hchain
    obtain ⟨G, hG, hGe⟩ := aem_raw (ν := ν') (fun w => endPath (r w)) (Eventually.of_forall hend) hendm
    have hinj : ∀ᵐ w ∂ν', InjOn (extR (G w)) unitInterval := by
      filter_upwards [hGe, hgood] with w hw hg
      exact hg.2.1.congr hw
    refine N25_6.aemeasurable_curve_ofFun (f := fun w => splice (chain (W w) l.length) (endPath (r w)))
      (hgood.mono fun w h => continuousOn_iff_continuous_domRestrict.1 h.2.2.2) (fun u => ?_)
    refine (aem_splice R G hR hG hinj u).congr ?_
    filter_upwards [hgood, hRe, hGe] with w hg h1 h2
    exact (splice_congr h1 h2 hg.2.2.1 u.2).symm
  refine aem_find B hBn f hf r hr _ (fun w h => ?_) (fun w h => ?_)
  · have h' : ∃ n : ℕ, admissible e (x w) j (value ((r w).run (endTime (r w))))
        (Denumerable.ofNat (List (ℚ × ℚ)) n) := h
    have e' : Nat.find h' = Nat.find h := Nat.find_congr' Iff.rfl
    unfold auxTrialG
    rw [dif_pos h', e']
  · have h' : ¬∃ n : ℕ, admissible e (x w) j (value ((r w).run (endTime (r w))))
        (Denumerable.ofNat (List (ℚ × ℚ)) n) := h
    unfold auxTrialG
    rw [dif_neg h']

/-! ### The part of the root -/

theorem auxTrialMeas_of (hA : AuxMeas) (hB : BaseMeas) : AuxTrialMeas := by
  intro p P e κ s j
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  set ν := (P ⊗ₘ κ).restrict {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} with hν
  have hr : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2 j) ν :=
    (hA p P e κ s j).mono_measure Measure.restrict_le_self
  have H : ∀ᵐ q ∂ν, simpleEnd (aux e q.1 q.2 j) ∧
      (aux e q.1 q.2 j).run (endTime (aux e q.1 q.2 j)) ≠ pole ∧
      (aux e q.1 q.2 j).run 1 ∈ q.1.1.trace ∪ q.1.2.trace := by
    filter_upwards [ae_restrict_mem₀ (hB p P e κ s)] with q hq
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hq
    obtain ⟨-, -, -, hs, -, ho, -, hfin, -⟩ := h j
    refine ⟨hs, ?_, ?_⟩
    · have hσ := (endTime_spec hs).1
      have hm := ho (mem_image_of_mem (aux e q.1 q.2 j).run hσ)
      intro hp
      rw [hp] at hm
      obtain ⟨z, -, hz⟩ := hm
      exact OnePoint.coe_ne_infty z hz
    · cases j
      · exact Or.inl hfin
      · exact Or.inr hfin
  have h := aem_auxTrialG e j (ν := ν) (fun q => q.1) (fun q => aux e q.1 q.2 j) measurable_fst.aemeasurable hr H
  exact h


end IGBlueprint.E3
end
