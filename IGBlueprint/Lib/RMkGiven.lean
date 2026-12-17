import IGBlueprint.Lib.RMkStop

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # The Markov property of the one-force radial law at a record stop

Let `τ` be a record stop of the radial law `P` of the one-force word. Given the record at `τ`, the
radial path restarted at `τ` has the radial law of the word read at `τ` (`markov_given`):
this is the second conjunct of `RadialMarkov`.

Proof. Realize `P` as the law of the radial process `R` built from a Brownian motion `B`
(`radial_eq_map`). Then `T = τ ∘ R` is a stopping time of the completed natural filtration of `B`
(`isStoppingTime_comp`), and the record `ξ` of `R` at `T` is measurable at `T`
(`measurable_record_comp`). By the strong Markov property of `B` (Leo's `StrongMarkov`), the
increments `B''` of `B` after `T` form a Brownian motion independent of `ξ`. On the good event,
the path `R` restarted at `T` is the radial process started from the driver and the gap at `T` and
driven by `B''` (`rest_eq`). Integrating over the law of `ξ` (Fubini) gives the kernel, which is the
radial law of the word at `T` by `radial_eq_map` for `B''`. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
  InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest IGBlueprint.Lib.GapEst
  IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou IGBlueprint.Lib.GapProps
  IGBlueprint.Lib.RadTransfer
open QuantumZipper.StrongMarkov (smShift smPath isBrownianReal_smShift indepFun_smPath
  measurable_smShift)
open QuantumZipper.RS (CPath canonBM toCPath measurable_canonBM continuous_canonBM
  measurable_toCPath)

/-- The record space. -/
abbrev Rec := ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord

/-- The driver and the gap of the word of a record. -/
def zeta (z : Rec) : ℝ × ℝ := (z.2.2.w, headV z.2.2 - z.2.2.w)

theorem measurable_zeta : Measurable zeta := by
  have h : Measurable fun z : Rec => z.2.2 := measurable_snd.comp measurable_snd
  exact (measurable_cw.comp h).prodMk ((measurable_headV.comp h).sub (measurable_cw.comp h))

/-! ### Measurable versions of the record and of the restarted path -/

open Classical in
def Wc (r : Radial) (t : ℝ≥0) : ℝ := if r ∈ Cont then r.W t else 0

open Classical in
def Vc (r : Radial) (i : ℕ) (t : ℝ≥0) : ℝ := if r ∈ Cont then r.V i t else 0

theorem continuous_Wc (r : Radial) : Continuous (Wc r) := by
  unfold Wc; split_ifs with h
  · exact h.1
  · exact continuous_const

theorem continuous_Vc (r : Radial) (i : ℕ) : Continuous (Vc r i) := by
  unfold Vc; split_ifs with h
  · exact h.2 i
  · exact continuous_const

theorem measurable_Wc2 : Measurable fun p : ℝ≥0 × Radial => Wc p.2 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t r => Wc r t)
    (fun r => continuous_Wc r)
    (fun t => by
      unfold Wc
      exact Measurable.ite measurableSet_cont (measurable_W t) measurable_const)

theorem measurable_Vc2 (i : ℕ) : Measurable fun p : ℝ≥0 × Radial => Vc p.2 i p.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t r => Vc r i t)
    (fun r => continuous_Vc r i)
    (fun t => by
      unfold Vc
      exact Measurable.ite measurableSet_cont (measurable_V i t) measurable_const)

/-- The record, measurably. -/
def Fm (ρ : ℝ) (τ : Radial → ℝ≥0) (r : Radial) : Rec :=
  (τ r, ((fun s => Wc r (min (τ r) s)), (fun i s => Vc r i (min (τ r) s)),
    if r.life ≤ (τ r : ℝ≥0∞) then r.life else ⊤),
    CircleWord.one (Wc r (τ r)) (Vc r 0 (τ r)) ρ)

theorem measurable_Fm (ρ : ℝ) {τ : Radial → ℝ≥0} (hτ : Measurable τ) : Measurable (Fm ρ τ) := by
  have hm : ∀ s : ℝ≥0, Measurable fun r : Radial => (min (τ r) s, r) := fun s =>
    (hτ.min measurable_const).prodMk measurable_id
  have hm' : Measurable fun r : Radial => (τ r, r) := hτ.prodMk measurable_id
  refine hτ.prodMk (Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) ?_)
  · exact Measurable.of_eval fun s => measurable_Wc2.comp (hm s)
  · exact Measurable.of_eval fun i => Measurable.of_eval fun s => (measurable_Vc2 i).comp (hm s)
  · exact Measurable.ite (measurableSet_le measurable_life
      (measurable_coe_nnreal_ennreal.comp hτ)) measurable_life measurable_const
  · exact (measurable_one ρ).comp ((measurable_Wc2.comp hm').prodMk ((measurable_Vc2 0).comp hm'))

theorem record_eq_Fm {r : Radial} (h : r ∈ Cont) (w v ρ : ℝ) (τ : Radial → ℝ≥0) :
    r.record (CircleWord.one w v ρ) (τ r) = Fm ρ τ r := by
  simp only [Radial.record, Radial.past, Fm, Wc, Vc, if_pos h, atCut_one]

/-- The restarted path, measurably. -/
def Gm (τ : Radial → ℝ≥0) (r : Radial) : Radial :=
  ⟨fun t => Wc r (τ r + t), fun i t => Vc r i (τ r + t), r.life - τ r⟩

open Classical in
theorem measurable_Gm {τ : Radial → ℝ≥0} (hτ : Measurable τ) : Measurable (Gm τ) := by
  have hm : ∀ t : ℝ≥0, Measurable fun r : Radial => (τ r + t, r) := fun t =>
    (hτ.add_const t).prodMk measurable_id
  refine measurable_comap_iff.2 ?_
  show Measurable fun r => ((Gm τ r).W, (Gm τ r).V, (Gm τ r).life,
    decide (Continuous (Gm τ r).W ∧ ∀ i, Continuous ((Gm τ r).V i)))
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · exact Measurable.of_eval fun t => measurable_Wc2.comp (hm t)
  · exact Measurable.of_eval fun i => Measurable.of_eval fun t => (measurable_Vc2 i).comp (hm t)
  · exact measurable_life.sub (measurable_coe_nnreal_ennreal.comp hτ)
  · have : (fun r => decide (Continuous (Gm τ r).W ∧ ∀ i, Continuous ((Gm τ r).V i))) =
        fun _ => true :=
      funext fun r => decide_eq_true ⟨(continuous_Wc r).comp (continuous_const.add continuous_id),
        fun i => (continuous_Vc r i).comp (continuous_const.add continuous_id)⟩
    rw [this]; exact measurable_const

theorem rest_eq_Gm {r : Radial} (h : r ∈ Cont) (τ : Radial → ℝ≥0) : r.rest (τ r) = Gm τ r := by
  simp only [Radial.rest, Gm, Wc, Vc, if_pos h]

/-! ### Changing a disintegration on null sets -/

theorem given_congr {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') : Given P F' G' K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hmap : P.map F = P.map F' := Measure.map_congr hF
  refine ⟨h1.congr hF, h2.congr hG, hmap ▸ h3, hmap ▸ h4, fun A C hA hC => ?_⟩
  have hs1 : {ω | F' ω ∈ A ∧ G' ω ∈ C} =ᵐ[P] {ω | F ω ∈ A ∧ G ω ∈ C} := by
    filter_upwards [hF, hG] with ω e1 e2
    show (F' ω ∈ A ∧ G' ω ∈ C) = (F ω ∈ A ∧ G ω ∈ C)
    rw [e1, e2]
  have hs2 : F' ⁻¹' A =ᵐ[P] F ⁻¹' A := by
    filter_upwards [hF] with ω e1
    show (F' ω ∈ A) = (F ω ∈ A)
    rw [e1]
  rw [measure_congr hs1, h5 A C hA hC, Measure.restrict_congr_set hs2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hF] with ω e1
  rw [e1]

/-! ### The restart on the driving space -/

section Main

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

/-- The construction reads the driving path only through its values. -/
theorem fin_congr' {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂} {x' : ℝ}
    (h : ∀ t, B₁ t ω₁ = B₂ t ω₂) : Fin q ρ μ x' B₁ ω₁ ↔ Fin q ρ μ x' B₂ ω₂ := by
  have e1 : Fin q ρ μ x' B₁ ω₁ = Fin q ρ μ x' (fun t (_ : Unit) => B₁ t ω₁) () := rfl
  have e2 : Fin q ρ μ x' B₂ ω₂ = Fin q ρ μ x' (fun t (_ : Unit) => B₂ t ω₂) () := rfl
  have e3 : (fun t (_ : Unit) => B₁ t ω₁) = fun t (_ : Unit) => B₂ t ω₂ :=
    funext fun t => funext fun _ => h t
  rw [e1, e2, e3]

theorem radProc_congr' {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂} {w' x' : ℝ}
    (h : ∀ t, B₁ t ω₁ = B₂ t ω₂) : radProc q ρ μ w' x' B₁ ω₁ = radProc q ρ μ w' x' B₂ ω₂ := by
  have e1 : radProc q ρ μ w' x' B₁ ω₁ = radProc q ρ μ w' x' (fun t (_ : Unit) => B₁ t ω₁) () :=
    rfl
  have e2 : radProc q ρ μ w' x' B₂ ω₂ = radProc q ρ μ w' x' (fun t (_ : Unit) => B₂ t ω₂) () :=
    rfl
  have e3 : (fun t (_ : Unit) => B₁ t ω₁) = fun t (_ : Unit) => B₂ t ω₂ :=
    funext fun t => funext fun _ => h t
  rw [e1, e2, e3]

theorem record_radProc (ω : Ω) (t : ℝ≥0) :
    (radProc q ρ μ w x B ω).record (CircleWord.one w (w + x) ρ) t =
      (t, (radProc q ρ μ w x B ω).past t, CircleWord.one ((radProc q ρ μ w x B ω).W t)
        ((radProc q ρ μ w x B ω).V 0 t) ρ) := by
  simp only [Radial.record, atCut_one]

theorem zeta_record {ω : Ω} (t : ℝ≥0) (hfin : Fin q ρ μ x B ω) :
    zeta ((radProc q ρ μ w x B ω).record (CircleWord.one w (w + x) ρ) t) =
      ((radProc q ρ μ w x B ω).W t, gapPath q ρ μ x B ω t) := by
  rw [record_radProc]
  refine Prod.ext rfl ?_
  show (radProc q ρ μ w x B ω).V 0 t - (radProc q ρ μ w x B ω).W t = gapPath q ρ μ x B ω t
  rw [radProc_V, radProc_W, if_pos hfin, if_pos hfin, if_pos rfl]
  ring

/-- **The path restarted at `T` is driven by the increments after `T`.** -/
theorem rest_eq (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) {T : Ω → ℝ≥0} {ω : Ω}
    (hfin : Fin q ρ μ x B ω)
    (hfin' : Fin q ρ μ (gapPath q ρ μ x B ω (T ω)) (smShift B T) ω) :
    (radProc q ρ μ w x B ω).rest (T ω) =
      radProc q ρ μ ((radProc q ρ μ w x B ω).W (T ω)) (gapPath q ρ μ x B ω (T ω))
        (smShift B T) ω := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hc : Continuous (gapPath q ρ μ x B ω) := continuous_gLim hBc ha hfin.1
  have hnc : ∀ t, noCollisionTime (gapPath q ρ μ x B ω) t := noCollisionTime_gLim hBc ha hfin
  have hR : radProc q ρ μ w x B ω = build w x (gapPath q ρ μ x B ω) := by
    simp only [radProc, if_pos hfin]
  have hR' : radProc q ρ μ ((radProc q ρ μ w x B ω).W (T ω)) (gapPath q ρ μ x B ω (T ω))
      (smShift B T) ω = build ((radProc q ρ μ w x B ω).W (T ω)) (gapPath q ρ μ x B ω (T ω))
        (gapPath q ρ μ (gapPath q ρ μ x B ω (T ω)) (smShift B T) ω) := by
    simp only [radProc, if_pos hfin']
  rw [hR', hR, rest_build w x hc hnc (T ω)]
  congr 1
  funext s
  exact (gLim_shift hBc ha hfin.1 T s).symm

variable [IsProbabilityMeasure P]

/-- **The Markov property on the driving space.** -/
theorem given_comp (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    {τ : Radial → ℝ≥0} (hτm : Measurable τ)
    (hτ : ∀ t, Known (P.map (radProc q ρ μ w x B)) (observed fun r : Radial => r.past t)
      {r | τ r ≤ t}) :
    Given (P.map (radProc q ρ μ w x B)) (fun r => r.record (CircleWord.one w (w + x) ρ) (τ r))
      (fun r => r.rest (τ r)) (fun z => radial q μ z.2.2) := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  set R := radProc q ρ μ w x B with hRdef
  have hR : Measurable R := measurable_radProc hBm hBc hρ
  have hRc : ∀ ω, R ω ∈ Cont := fun ω => continuous_radProc hBc hρ ω
  set T : Ω → ℝ≥0 := fun ω => τ (R ω) with hTdef
  have hT : IsStoppingTime (hullFilt (natFilt hBm) P) (fun ω => (T ω : WithTop ℝ≥0)) :=
    isStoppingTime_comp hB hBm hBc hρ hx hτm hτ
  have hTm : Measurable T := hτm.comp hR
  set ξ : Ω → Rec := fun ω => (R ω).record (CircleWord.one w (w + x) ρ) (T ω) with hξdef
  have hξT : Measurable[hT.measurableSpace] ξ := measurable_record_comp hB hBm hBc hρ hx hT
  have hξ : Measurable ξ := hξT.mono hT.measurableSpace_le le_rfl
  have hind := hind_natFilt hB hBm (P := P)
  set B'' := smShift B T with hB''def
  have hB''m : ∀ t, Measurable (B'' t) := measurable_smShift hBc hBm hTm
  have hB''c : ∀ ω, Continuous (B'' · ω) := continuous_smShift hBc T
  have hB''0 : ∀ ω, B'' 0 ω = 0 := fun ω => by simp [hB''def, smShift]
  have hB'' : IsBrownianReal B'' P :=
    isBrownianReal_smShift hB.toIsPreBrownianReal hBc hBm hind hT
  set f'' : Ω → CPath := toCPath B'' hB''c with hf''def
  have hf'' : Measurable f'' := measurable_toCPath hB''m hB''c
  have hI : IndepFun ξ f'' P := by
    have h0 := indepFun_smPath hB.toIsPreBrownianReal hBc hBm hind hT hξT
    rw [IndepFun_iff_Indep] at h0 ⊢
    refine indep_of_indep_of_le_right h0 ?_
    have hm : Measurable[MeasurableSpace.comap (smPath B T) MeasurableSpace.pi] f'' :=
      @measurable_toCPath Ω (MeasurableSpace.comap (smPath B T) MeasurableSpace.pi) B''
        (fun t => (measurable_pi_apply t).comp (comap_measurable (smPath B T))) hB''c
    exact hm.comap_le
  have hprod : P.map (fun ω => (ξ ω, f'' ω)) = (P.map ξ).prod (P.map f'') :=
    (indepFun_iff_map_prod_eq_prod_map_map hξ.aemeasurable hf''.aemeasurable).1 hI
  have hfub : ∀ E, MeasurableSet E → P ((fun ω => (ξ ω, f'' ω)) ⁻¹' E) =
      ∫⁻ z, (P.map f'') (Prod.mk z ⁻¹' E) ∂(P.map ξ) := by
    intro E hE
    rw [← Measure.map_apply (hξ.prodMk hf'') hE, hprod, Measure.prod_apply hE]
  have hΨ := measurable_radProc2 (μ := μ) (q := q) measurable_canonBM continuous_canonBM hq hρ
  have hker : ∀ (p : ℝ × ℝ) (C : Set Radial), MeasurableSet C →
      (P.map f'') ((fun g => radProc q ρ μ p.1 p.2 canonBM g) ⁻¹' C) = kern q ρ μ B'' P p C := by
    intro p C hC
    rw [Measure.map_apply hf'' ((measurable_radProc measurable_canonBM continuous_canonBM hρ) hC),
      kern, Measure.map_apply (measurable_radProc hB''m hB''c hρ) hC]
    congr 1
  -- the good events
  have hfinx : ∀ᵐ ω ∂P, Fin q ρ μ x B ω := measure_not_fin hB hBm hBc hρ hx
  have hzI : ∀ᵐ z ∂(P.map ξ), (zeta z).2 ∈ Icc 0 (2 * π) := by
    have hS : MeasurableSet {z : Rec | (zeta z).2 ∈ Icc 0 (2 * π)} :=
      (measurable_snd.comp measurable_zeta) measurableSet_Icc
    rw [ae_map_iff hξ.aemeasurable hS]
    filter_upwards [hfinx] with ω hω
    show (zeta ((radProc q ρ μ w x B ω).record (CircleWord.one w (w + x) ρ) (T ω))).2 ∈
      Icc 0 (2 * π)
    rw [zeta_record (T ω) hω]
    exact gLim_mem_Icc hBc ha hω (T ω)
  have hE0 : MeasurableSet {p : Rec × CPath | Fin q ρ μ (zeta p.1).2 canonBM p.2} :=
    ((measurable_snd.comp (measurable_zeta.comp measurable_fst)).prodMk measurable_snd)
      (measurableSet_fin2 (μ := μ) measurable_canonBM continuous_canonBM hq hρ)
  have hfin2 : ∀ᵐ ω ∂P, Fin q ρ μ (zeta (ξ ω)).2 canonBM (f'' ω) := by
    have h0 : P ((fun ω => (ξ ω, f'' ω)) ⁻¹'
        {p : Rec × CPath | Fin q ρ μ (zeta p.1).2 canonBM p.2}ᶜ) = 0 := by
      rw [hfub _ hE0.compl]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hzI] with z hz
      have e : Prod.mk z ⁻¹' {p : Rec × CPath | Fin q ρ μ (zeta p.1).2 canonBM p.2}ᶜ =
          {g | Fin q ρ μ (zeta z).2 canonBM g}ᶜ := rfl
      rw [e, Measure.map_apply hf'' (measurableSet_fin (μ := μ) (x := (zeta z).2)
        measurable_canonBM continuous_canonBM hρ).compl]
      have e2 : f'' ⁻¹' {g | Fin q ρ μ (zeta z).2 canonBM g}ᶜ = {ω | Fin q ρ μ (zeta z).2 B'' ω}ᶜ := by
        ext ω
        simp only [mem_preimage, mem_compl_iff, mem_setOf_eq]
        exact not_congr (fin_congr' (B₁ := canonBM) (ω₁ := f'' ω) (B₂ := B'') (ω₂ := ω)
          fun t => rfl)
      rw [e2]
      exact measure_not_fin hB'' hB''m hB''c hρ hz
    exact ae_iff.2 h0
  have hrest : ∀ᵐ ω ∂P, (R ω).rest (T ω) =
      radProc q ρ μ (zeta (ξ ω)).1 (zeta (ξ ω)).2 canonBM (f'' ω) := by
    filter_upwards [hfinx, hfin2] with ω h1 h2
    have hz := zeta_record (w := w) (T ω) h1
    change Fin q ρ μ (zeta ((radProc q ρ μ w x B ω).record (CircleWord.one w (w + x) ρ)
      (T ω))).2 canonBM (f'' ω) at h2
    rw [hz] at h2
    have h2' : Fin q ρ μ (gapPath q ρ μ x B ω (T ω)) (smShift B T) ω :=
      (fin_congr' (B₁ := canonBM) (ω₁ := f'' ω) (B₂ := smShift B T) (ω₂ := ω)
        fun t => rfl).1 h2
    show _ = radProc q ρ μ (zeta ((radProc q ρ μ w x B ω).record
      (CircleWord.one w (w + x) ρ) (T ω))).1 (zeta ((radProc q ρ μ w x B ω).record
      (CircleWord.one w (w + x) ρ) (T ω))).2 canonBM (f'' ω)
    rw [hz, radProc_congr' (B₁ := canonBM) (ω₁ := f'' ω) (B₂ := smShift B T) (ω₂ := ω)
      fun t => rfl]
    exact rest_eq hBc hρ h1 h2'
  -- the kernel
  set Zg : Set Rec := {z | z.2.2 ∈ oneSet ρ ∧ (zeta z).2 ∈ Icc 0 (2 * π)} with hZgdef
  have hZgm : MeasurableSet Zg :=
    ((measurable_snd.comp measurable_snd) (measurableSet_oneSet ρ)).inter
      ((measurable_snd.comp measurable_zeta) measurableSet_Icc)
  have hZ : ∀ᵐ z ∂(P.map ξ), z ∈ Zg := by
    have hone : ∀ᵐ z ∂(P.map ξ), z.2.2 ∈ oneSet ρ := by
      have hS : MeasurableSet {z : Rec | z.2.2 ∈ oneSet ρ} :=
        (measurable_snd.comp measurable_snd) (measurableSet_oneSet ρ)
      rw [ae_map_iff hξ.aemeasurable hS]
      refine ae_of_all _ fun ω => ?_
      show ((radProc q ρ μ w x B ω).record (CircleWord.one w (w + x) ρ) (T ω)).2.2 ∈ oneSet ρ
      rw [record_radProc]
      exact one_mem _ _ _
    filter_upwards [hone, hzI] with z h1 h2
    exact ⟨h1, h2⟩
  set Kt : Rec → Measure Radial := fun z => kern q ρ μ B'' P (zeta z) with hKtdef
  have hKtm : Measurable Kt := (measurable_kern hB''m hB''c hq hρ P).comp measurable_zeta
  have hKZ : ∀ z ∈ Zg, radial q μ z.2.2 = Kt z := by
    intro z hz
    have e : z.2.2 = CircleWord.one (zeta z).1 ((zeta z).1 + (zeta z).2) ρ := by
      rw [eq_one_of_mem hz.1]
      simp only [zeta, add_sub_cancel]
    rw [e, ← kern_eq hρ hz.2 hB'' hB''m hB''c hB''0 (zeta z).1]
  have hCont : ∀ᵐ r ∂(P.map R), r ∈ Cont := by
    have hS : MeasurableSet {r : Radial | r ∈ Cont} := measurableSet_cont
    exact (ae_map_iff hR.aemeasurable hS).2 (ae_of_all _ hRc)
  have hFm := measurable_Fm ρ hτm
  have hGm := measurable_Gm hτm
  have hFeq : (fun r : Radial => r.record (CircleWord.one w (w + x) ρ) (τ r)) =ᵐ[P.map R]
      Fm ρ τ := hCont.mono fun r h => record_eq_Fm h _ _ _ _
  have hGeq : (fun r : Radial => r.rest (τ r)) =ᵐ[P.map R] Gm τ :=
    hCont.mono fun r h => rest_eq_Gm h _
  have hmapFm : (P.map R).map (Fm ρ τ) = P.map ξ := by
    rw [Measure.map_map hFm hR]
    congr 1
    funext ω
    exact (record_eq_Fm (hRc ω) _ _ _ _).symm
  have hmapF : (P.map R).map (fun r : Radial => r.record (CircleWord.one w (w + x) ρ) (τ r)) =
      P.map ξ := by
    rw [Measure.map_congr hFeq, hmapFm]
  refine ⟨hFm.aemeasurable.congr hFeq.symm, hGm.aemeasurable.congr hGeq.symm, ?_, ?_, ?_⟩
  · rw [hmapF]
    exact ⟨Kt, hKtm, hZ.mono fun z hz => hKZ z hz⟩
  · rw [hmapF]
    filter_upwards [hZ] with z hz
    rw [hKZ z hz]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_radProc hB''m hB''c hρ).aemeasurable).2
      inferInstance
  · intro A C hA hC
    have hKC : Measurable fun z => Kt z C := (Measure.measurable_coe hC).comp hKtm
    -- the left side
    have hs : {r : Radial | r.record (CircleWord.one w (w + x) ρ) (τ r) ∈ A ∧ r.rest (τ r) ∈ C}
        =ᵐ[P.map R] {r | Fm ρ τ r ∈ A ∧ Gm τ r ∈ C} := by
      filter_upwards [hCont] with r h
      show (r.record (CircleWord.one w (w + x) ρ) (τ r) ∈ A ∧ r.rest (τ r) ∈ C) =
        (Fm ρ τ r ∈ A ∧ Gm τ r ∈ C)
      rw [record_eq_Fm h, rest_eq_Gm h]
    set E : Set (Rec × CPath) :=
      {p | p.1 ∈ A ∧ radProc q ρ μ (zeta p.1).1 (zeta p.1).2 canonBM p.2 ∈ C} with hEdef
    have hE : MeasurableSet E :=
      (measurable_fst hA).inter ((hΨ.comp ((measurable_zeta.comp measurable_fst).prodMk
        measurable_snd)) hC)
    have hL : (P.map R) {r : Radial | r.record (CircleWord.one w (w + x) ρ) (τ r) ∈ A ∧
        r.rest (τ r) ∈ C} = ∫⁻ z in A, Kt z C ∂(P.map ξ) := by
      have hSm : MeasurableSet {r | Fm ρ τ r ∈ A ∧ Gm τ r ∈ C} := (hFm hA).inter (hGm hC)
      rw [measure_congr hs, Measure.map_apply hR hSm]
      have hs2 : R ⁻¹' {r | Fm ρ τ r ∈ A ∧ Gm τ r ∈ C} =ᵐ[P]
          (fun ω => (ξ ω, f'' ω)) ⁻¹' E := by
        filter_upwards [hrest] with ω h
        show (Fm ρ τ (R ω) ∈ A ∧ Gm τ (R ω) ∈ C) =
          (ξ ω ∈ A ∧ radProc q ρ μ (zeta (ξ ω)).1 (zeta (ξ ω)).2 canonBM (f'' ω) ∈ C)
        rw [← h, ← rest_eq_Gm (hRc ω), ← record_eq_Fm (hRc ω)]
      rw [measure_congr hs2, hfub E hE, ← lintegral_indicator hA]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz, ← hker (zeta z) C hC]
        congr 1
        ext g
        simp [hEdef, hz]
      · rw [indicator_of_notMem hz]
        have : Prod.mk z ⁻¹' E = ∅ := by
          ext g
          simp [hEdef, hz]
        rw [this, measure_empty]
    -- the right side
    have hs3 : (fun r : Radial => r.record (CircleWord.one w (w + x) ρ) (τ r)) ⁻¹' A
        =ᵐ[P.map R] Fm ρ τ ⁻¹' A := by
      filter_upwards [hFeq] with r h
      show (r.record (CircleWord.one w (w + x) ρ) (τ r) ∈ A) = (Fm ρ τ r ∈ A)
      rw [h]
    have hZR : ∀ᵐ r ∂(P.map R), Fm ρ τ r ∈ Zg := by
      have h' : ∀ᵐ z ∂((P.map R).map (Fm ρ τ)), z ∈ Zg := by rw [hmapFm]; exact hZ
      exact (ae_map_iff hFm.aemeasurable hZgm).1 h'
    rw [hL, Measure.restrict_congr_set hs3]
    have hint : ∫⁻ r in Fm ρ τ ⁻¹' A, radial q μ
        (r.record (CircleWord.one w (w + x) ρ) (τ r)).2.2 C ∂(P.map R) =
        ∫⁻ r in Fm ρ τ ⁻¹' A, Kt (Fm ρ τ r) C ∂(P.map R) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hFeq, hZR] with r h1 h2
      rw [h1, hKZ _ h2]
    rw [hint, ← setLIntegral_map hA hKC hFm, hmapFm]

end Main

end IGBlueprint.Lib.RMk
