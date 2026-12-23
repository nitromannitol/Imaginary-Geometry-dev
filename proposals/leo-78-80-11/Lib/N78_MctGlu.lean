import IGBlueprint.Lib.N78_MctCov
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 78.1, the Markov step: a local record and a curve stopped at it

`stage_loc`: beside a local record `L` with the set `S`, the curve `X` stopped at the cover of `C ∪ S (L h)` of a fixed level is local
(`SepStep` for each of the countably many covers). `cut_loc`: the same for `X` stopped at `C ∪ S (L h)` itself (`LimitStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mct

open IGBlueprint IGBlueprint.E3

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable finsetTop

/-! ### Measurability -/

theorem setRec_trace : SetRec Curve.trace := by
  refine ⟨fun c => (N37_3.isCompact_trace c).isClosed, fun B hB => ?_⟩
  have e : {c : Curve | (c.trace ∩ B).Nonempty} = Curve.rep ⁻¹' {p : RawCurve | ∃ t : unitInterval, (t : ℝ) ≤ 1 ∧ p t ∈ B} := by
    ext c
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hB'⟩
      exact ⟨⟨t, ht⟩, ht.2, by rw [← CurveMeas.run_rep c ht]; exact hB'⟩
    · rintro ⟨t, -, ht⟩
      exact ⟨c.run t, ⟨t, t.2, rfl⟩, by rw [CurveMeas.run_rep c t.2]; exact ht⟩
  rw [e]
  exact CurveRepMeasurable.measurable_rep (N37_3.isClosed_meets hB 1).measurableSet

variable {K : Type} [MeasurableSpace K]

theorem SetRec.union {S T : K → Set Sph} (hS : SetRec S) (hT : SetRec T) : SetRec fun k => S k ∪ T k := by
  refine ⟨fun k => (hS.1 k).union (hT.1 k), fun B hB => ?_⟩
  have e : {k | ((S k ∪ T k) ∩ B).Nonempty} = {k | (S k ∩ B).Nonempty} ∪ {k | (T k ∩ B).Nonempty} := by
    ext k; simp only [mem_ofPred_eq, mem_union, union_inter_distrib_right, union_nonempty]
  rw [e]
  exact (hS.2 B hB).union (hT.2 B hB)

theorem setRec_const {C : Set Sph} (hC : IsClosed C) : SetRec fun _ : K => C := ⟨fun _ => hC, fun _ _ => MeasurableSet.const _⟩

theorem SetRec.comp {K' : Type} [MeasurableSpace K'] {S : K → Set Sph} (hS : SetRec S) {f : K' → K} (hf : Measurable f) :
    SetRec fun k => S (f k) := by
  refine ⟨fun k => hS.1 _, fun B hB => ?_⟩
  have h1 : MeasurableSet (f ⁻¹' {k | (S k ∩ B).Nonempty}) := hf (hS.2 B hB)
  exact h1

/-- A function read from a countable code and a second variable. -/
theorem meas_code {A Y Z W : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {f : A → Y → Z} (hf : ∀ a, Measurable (f a)) {u : W → A} (hu : Measurable u) {v : W → Y} (hv : Measurable v) :
    Measurable fun x => f (u x) (v x) := by
  have h1 : Measurable fun y : A × Y => f y.1 y.2 := measurable_from_prod_countable_right hf
  exact h1.comp (hu.prodMk hv)

/-- The codes of one level. -/
abbrev Cod (n : ℕ) : Type := Fin (n + 1) → Finset ℕ

/-- The time of the first visit of the cover of level `n`. -/
theorem measurable_time {D : K → Set Sph} (hD : SetRec D) (n : ℕ) :
    Measurable fun x : K × Curve => x.2.firstTime (nb (D x.1) n) :=
  meas_code (A := Cod n) (f := fun a (c : Curve) => c.firstTime (cov n a)) (u := fun x : K × Curve => codeOf (D x.1) n)
    (fun a => N37_3.measurable_firstTime (isClosed_cov n a)) ((measurable_code hD n).comp measurable_fst) measurable_snd

theorem measurable_cut {D : K → Set Sph} (hD : SetRec D) (n : ℕ) :
    Measurable fun x : K × Curve => x.2.through (nb (D x.1) n) :=
  CurveMeas.measurable_part.comp (measurable_snd.prodMk (measurable_const.prodMk (measurable_time hD n)))

theorem measurable_stop {D : K → Set Sph} (hD : SetRec D) : Measurable fun x : K × Curve => x.2.through (D x.1) := by
  have h1 : Measurable fun x : K × Curve => x.2.firstTime (D x.1) :=
    measurable_of_tendsto_metrizable (measurable_time hD) (tendsto_pi_nhds.2 fun x => time_lim x.2 (hD.1 x.1))
  exact CurveMeas.measurable_part.comp (measurable_snd.prodMk (measurable_const.prodMk h1))

/-! ### The stopped curve is apart from the set -/

theorem half_open : IsOpen half := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_im)

theorem apart_of {c : Curve} (h0 : c.start = pt 0) {D F : Set Sph} (hD : IsClosed D) (hDF : D ⊆ interior F) :
    Apart D (c.through F).trace := by
  have hT := N15_3G1Cut.firstTime_mem c F
  have h00 : pt 0 ∉ half := by
    rintro ⟨z, hz, h⟩
    have h1 : z = 0 := OnePoint.coe_injective h
    rw [h1] at hz
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  have key : (c.through F).trace ∩ half ⊆ (interior F)ᶜ := by
    rintro x ⟨hx, hxh⟩ hxF
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc 0 (c.firstTime F), c.run t = x := by
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨c.firstTime F * s, ⟨mul_nonneg hT.1 hs.1, mul_le_of_le_one_right hT.1 hs.2⟩, (N17_1Fin.part_run c hT hs).symm⟩
    rcases hT.1.eq_or_lt with h | h
    · rw [← h] at ht
      have h1 : t = 0 := le_antisymm ht.2 ht.1
      rw [h1] at hxh
      exact h00 (h0 ▸ hxh)
    · have h1 : c.run t ∈ closure Fᶜ := by
        have h2 : MapsTo c.run (Ico 0 (c.firstTime F)) Fᶜ := fun s hs hsF =>
          absurd (N15_3G1Cut.firstTime_le ⟨hs.1, hs.2.le.trans hT.2⟩ hsF) (not_le.2 hs.2)
        have h3 := h2.closure (N17_2Window.continuous_run c)
        rw [closure_Ico h.ne] at h3
        exact h3 ht
      rw [closure_compl] at h1
      exact h1 hxF
  exact Disjoint.mono ((closure_minimal inter_subset_left hD).trans hDF) (closure_minimal key isOpen_interior.isClosed_compl)
    disjoint_compl_right

/-! ### One level -/

variable {m : ℂ → ℝ} {L : HField → K} {S : K → Set Sph} {X : HField → Curve} {C : Set Sph}

theorem pre_inter {Ω β : Type} [MeasurableSpace β] {U V : Ω → β} {s : Set Ω} (h : ∀ ω ∈ s, U ω = V ω)
    (hs : MeasurableSet[MeasurableSpace.comap V inferInstance] s) {t : Set Ω}
    (ht : MeasurableSet[MeasurableSpace.comap U inferInstance] (s ∩ t)) : MeasurableSet[MeasurableSpace.comap V inferInstance] (s ∩ t) := by
  obtain ⟨B, hB, e⟩ := ht
  have h1 : s ∩ t = s ∩ V ⁻¹' B := by
    ext ω
    constructor
    · intro hω
      have h2 : ω ∈ U ⁻¹' B := by rw [e]; exact hω
      exact ⟨hω.1, by rw [mem_preimage, ← h ω hω.1]; exact h2⟩
    · rintro ⟨hω, h2⟩
      have h3 : ω ∈ U ⁻¹' B := by rw [mem_preimage, h ω hω]; exact h2
      rwa [e] at h3
  rw [h1]
  exact hs.inter ⟨B, hB, rfl⟩

/-- **Gluing** over the countably many values of a code of the record. -/
theorem glue_loc {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] {a : K → A} (ham : Measurable a)
    {Z : A → HField → Curve} (hZ : ∀ c, Measurable (Z c)) (hLm : Measurable L) (hZL : Measurable fun h => Z (a (L h)) h) {E : A → Set HField}
    (h1 : ∀ c, LocOn m (E c) (fun h => (L h, Z c h)) (fun k : K × Curve => S k.1 ∪ k.2.trace))
    (hP : IsProbabilityMeasure (gffLaw hWin m)) (hap : ∀ᵐ h ∂gffLaw hWin m, h ∈ E (a (L h))) :
    Loc m (fun h => (L h, Z (a (L h)) h)) (fun k : K × Curve => S k.1 ∪ k.2.trace) := by
  unfold LocOn at h1
  choose g hg1 hg2' hg3 using h1
  choose M hM hg2 using hg2'
  set Q := gffLaw hWin m with hQ
  set R : HField → K × Curve := fun h => (L h, Z (a (L h)) h) with hR
  have hRm : Measurable R := hLm.prodMk hZL
  have hReq : ∀ c h, a (L h) = c → R h = (L h, Z c h) := by
    rintro c h rfl; rfl
  set G : K × Curve → ℂ → ℝ := fun k => g (a k.1) k with hG
  set N : K × Curve → HField := fun k => M (a k.1) k with hN
  have hNm : Measurable N := meas_code hM (ham.comp measurable_fst) measurable_id
  have hGN : ∀ᵐ h ∂Q, regular hWin (G (R h)) = N (R h) := by
    filter_upwards [hap, ae_all_iff.2 hg2] with h h2 h3
    exact h3 _ h2
  refine ⟨G, ?_, R, hRm, EventuallyEq.rfl, (hNm.comp hRm).aemeasurable.congr (hGN.mono fun _ h => h.symm), fun B hB => ?_,
    fun φ => ?_⟩
  · filter_upwards [hap, ae_all_iff.2 hg1] with h h2 h3
    exact h3 _ h2
  · refine ⟨R ⁻¹' (N ⁻¹' B), ⟨_, hNm hB, rfl⟩, hGN.mono fun h h2 => ?_⟩
    show regular hWin (G (R h)) ∈ B ↔ N (R h) ∈ B
    rw [h2]
  · have hc : ∀ c, ∀ᵐ h ∂Q, a (L h) = c → condExp (MeasurableSpace.comap R inferInstance) Q (fun h => cis (h φ)) h =
        condExp (MeasurableSpace.comap (fun h => (L h, Z c h)) inferInstance) Q (fun h => cis (h φ)) h := by
      intro c
      have hs : MeasurableSet {k : K × Curve | a k.1 = c} := ham.comp measurable_fst (measurableSet_singleton c)
      set s : Set HField := {h | a (L h) = c} with hsd
      have hV : Measurable fun h => (L h, Z c h) := hLm.prodMk (hZ c)
      have s1 : MeasurableSet[MeasurableSpace.comap R inferInstance] s := ⟨_, hs, rfl⟩
      have s2 : MeasurableSet[MeasurableSpace.comap (fun h => (L h, Z c h)) inferInstance] s := ⟨_, hs, rfl⟩
      have h2 := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := Q) (f := fun h : HField => cis (h φ)) hRm.comap_le hV.comap_le s1
        fun t => ⟨pre_inter (fun h hh => hReq c h hh) s2, pre_inter (fun h hh => (hReq c h hh).symm) s1⟩
      exact (ae_restrict_iff' (hRm.comap_le _ s1)).1 h2
    filter_upwards [hap, ae_all_iff.2 hc, ae_all_iff.2 fun c => hg3 c φ] with h h2 h3 h4
    exact (h3 _ rfl).trans (h4 _ h2)

theorem nb_eq (D : Set Sph) (n : ℕ) : nb D n = cov n (codeOf D n) := rfl

theorem fix_meas (hXm : Measurable X) {F : Set Sph} (hF : IsClosed F) : Measurable fun h => (X h).through F :=
  (N37_3.measurable_through hF).comp hXm

section
variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] {F : A → Set Sph} {a : K → A}

theorem level_time (hF : ∀ c, IsClosed (F c)) (hLm : Measurable L) (hXm : Measurable X) (ham : Measurable a) :
    Measurable fun h => (X h).firstTime (F (a (L h))) :=
  meas_code (f := fun a (c : Curve) => c.firstTime (F a)) (fun a => N37_3.measurable_firstTime (hF a)) (ham.comp hLm) hXm

theorem level_meas (hF : ∀ c, IsClosed (F c)) (hLm : Measurable L) (hXm : Measurable X) (ham : Measurable a) :
    Measurable fun h => (X h).through (F (a (L h))) :=
  CurveMeas.measurable_part.comp (hXm.prodMk (measurable_const.prodMk (level_time hF hLm hXm ham)))

theorem level_loc (hSep : SepStep) (hm : Harmonic H m) (hLm : Measurable L) (hXm : Measurable X) (hS : SetRec S)
    (hStop : ∀ F, IsClosed F → Loc m (fun h => (X h).through F) Curve.trace) (hL : Loc m L S) {F : Set Sph} (hF : IsClosed F) :
    LocOn m {h | Apart (S (L h)) ((X h).through F).trace} (fun h => (L h, (X h).through F)) (fun k : K × Curve => S k.1 ∪ k.2.trace) :=
  hSep m hm K Curve L (fun h => (X h).through F) S Curve.trace hLm (fix_meas hXm hF) hS setRec_trace hL (hStop F hF)

/-- One level, for a code. -/
theorem code_loc (hSep : SepStep) (hm : Harmonic H m) (hP : IsProbabilityMeasure (gffLaw hWin m)) (hLm : Measurable L) (hXm : Measurable X)
    (hS : SetRec S) (hStop : ∀ F, IsClosed F → Loc m (fun h => (X h).through F) Curve.trace) (hL : Loc m L S) (hF : ∀ c, IsClosed (F c))
    (ham : Measurable a) (hap : ∀ᵐ h ∂gffLaw hWin m, Apart (S (L h)) ((X h).through (F (a (L h)))).trace) :
    Loc m (fun h => (L h, (X h).through (F (a (L h))))) (fun k : K × Curve => S k.1 ∪ k.2.trace) :=
  glue_loc (a := a) (Z := fun c h => (X h).through (F c)) (E := fun c => {h | Apart (S (L h)) ((X h).through (F c)).trace}) ham
    (fun c => fix_meas hXm (hF c)) hLm (level_meas hF hLm hXm ham) (fun c => level_loc hSep hm hLm hXm hS hStop hL (hF c)) hP hap

end

/-- **One level**: beside the record, the curve stopped at the cover of level `n` is local. -/
theorem stage_loc (hSep : SepStep) (hm : Harmonic H m) (hP : IsProbabilityMeasure (gffLaw hWin m)) (hLm : Measurable L) (hXm : Measurable X)
    (hS : SetRec S) (hC : IsClosed C) (hX0 : ∀ᵐ h ∂gffLaw hWin m, (X h).start = pt 0)
    (hStop : ∀ F, IsClosed F → Loc m (fun h => (X h).through F) Curve.trace) (hL : Loc m L S) (n : ℕ) :
    Loc m (fun h => (L h, (X h).through (nb (C ∪ S (L h)) n))) (fun k : K × Curve => S k.1 ∪ k.2.trace) := by
  have ham : Measurable fun k => codeOf (C ∪ S k) n := measurable_code (S := fun k => C ∪ S k) ((setRec_const hC).union hS) n
  have hap : ∀ᵐ h ∂gffLaw hWin m, Apart (S (L h)) ((X h).through (nb (C ∪ S (L h)) n)).trace := by
    filter_upwards [hX0] with h h0
    exact apart_of h0 (hS.1 (L h)) (subset_union_right.trans (subset_interior _ n))
  simp only [nb_eq] at hap ⊢
  exact code_loc (A := Cod n) (F := cov n) (a := fun k => codeOf (C ∪ S k) n) hSep hm hP hLm hXm hS hStop hL (isClosed_cov n) ham hap

end IGBlueprint.Lib.N78_Mct
