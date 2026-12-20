import IGBlueprint.Lib.N1_1Key
import IGBlueprint.Lib.N1_1Levy
import IGBlueprint.Lib.N1_1Factor

/-!
# Node 1.1, item 3(c): the log-gap process and its restart (IG.tex 298-314)

* `logGap_eq_of_cut`: two good curves with the same cut at a positive s-level have the same
  log-gap at every lower level (the drivers agree up to the capacity of the cut, hence the
  s-clocks, their inverses and the marks).
* `exists_measurable_factor_real`: factorization of a real function through a Borel image.
* `aeComap μ f`: the sets that agree `μ`-a.e. with a set read through `f`. It is the
  σ-algebra of the past used in `levy_of_restart`.
* `passT_zero`, `cut_zeroP`: at level `0` the cut is the constant curve at the start.
* `continuous_clockInv`, `logGap_zero`, `continuous_logGap`: the log-gap starts at `0` and is
  continuous in the s-clock on a curve with a good s-clock (`ClockOK`).
* **`levy_logGap`**: for the reference law `G x`, the log-gap read on a conull good set is a
  continuous process from `0` with `Y − m s` and `(Y − m s)² − σ² s` martingales for its natural
  filtration. Inputs: the restart of the family, the good sets, and `ClockOK` on the good set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The log-gap is read through the cut -/

theorem sInf_inter_Iic {S : Set ℝ} (hS : BddBelow S) {a : ℝ} (ha : a ∈ S) :
    sInf S = sInf (S ∩ Iic a) := by
  apply le_antisymm
  · exact csInf_le_csInf hS ⟨a, ha, show a ≤ a from le_rfl⟩ inter_subset_left
  · refine le_csInf ⟨a, ha⟩ fun b hb => ?_
    by_cases hba : b ≤ a
    · exact csInf_le (hS.mono inter_subset_left) ⟨hb, hba⟩
    · have hm : a ∈ S ∩ Iic a := ⟨ha, show a ≤ a from le_rfl⟩
      exact (csInf_le (hS.mono inter_subset_left) hm).trans (le_of_not_ge hba)

section Cut

variable {E : Set Curve} {x : ℝ} {Ψ : ℚ → Curve → ℝ≥0∞}

/-- **Two good curves with the same cut have the same log-gap below its level.** -/
theorem logGap_eq_of_cut
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    {c c' : Curve} (hc : c ∈ E) (hc' : c' ∈ E) (hg : GoodD c) (hg' : GoodD c')
    (hC : ClockOK E x c) (hC' : ClockOK E x c') {s : ℝ≥0} (hs : 0 < s)
    (h : (passStop (envL Ψ) s).cut c = (passStop (envL Ψ) s).cut c') {u : ℝ≥0} (hu : u ≤ s) :
    logGap E x c u = logGap E x c' u := by
  obtain ⟨-, hτ1, hcl⟩ := passT_spec hΨ hc hg.2.1 hC hs
  obtain ⟨-, hτ1', -⟩ := passT_spec hΨ hc' hg'.2.1 hC' hs
  set τ := passT (envL Ψ) s c with hτdef
  set Tc := capClock (cf c) (τ / (1 - τ)) with hTcdef
  have hsT : sT E x c Tc = s := by rw [← sclk_eq_sT E x c hτ1]; exact hcl
  have hTc0 : 0 < Tc := by
    by_contra hle
    push Not at hle
    have h0 : sT E x c Tc = 0 := by
      unfold sT
      rw [Ico_eq_empty (not_lt.2 hle), Measure.restrict_empty, lintegral_zero_measure]
    rw [h0] at hsT
    exact (ENNReal.coe_pos.2 hs).ne' hsT.symm
  have hWlt : ∀ t : ℝ≥0, (t : ℝ) < Tc → WE E c t = WE E c' t := fun t ht =>
    WE_eq_of_part hc hc' hg hg' (passT_mem c) hτ1 (passT_mem c') hτ1' h ht
  have hW : ∀ t : ℝ≥0, (t : ℝ) ≤ Tc → WE E c t = WE E c' t := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · exact hWlt t ht
    · have hcl' : IsClosed {r : ℝ≥0 | WE E c r = WE E c' r} :=
        isClosed_eq (continuous_WE E c) (continuous_WE E c')
      have hsub : Iio t ⊆ {r : ℝ≥0 | WE E c r = WE E c' r} := fun r hr =>
        hWlt r (by rw [← ht]; exact_mod_cast hr)
      have hne : (Iio t).Nonempty := ⟨0, by
        show (0 : ℝ≥0) < t
        rw [← NNReal.coe_pos, ht]; exact hTc0⟩
      exact hcl'.closure_subset_iff.2 hsub
        (by rw [closure_Iio' hne]; exact (show t ≤ t from le_rfl))
  have hgap : ∀ r : ℝ, r ≤ Tc → gapR E x c r = gapR E x c' r := by
    intro r hr
    have hr' : ((r.toNNReal : ℝ≥0) : ℝ) ≤ Tc := by
      rw [Real.coe_toNNReal']; exact max_le hr hTc0.le
    unfold gapR
    rw [hW _ hr']
    congr 1
    unfold VE
    exact Supp8.GB6.rightImg_congr (continuous_WE_real E c') (NNReal.coe_nonneg _) fun q hq =>
      hW _ (by rw [Real.coe_toNNReal _ hq.1]; exact hq.2.trans hr')
  have hsT_eq : ∀ T, T ≤ Tc → sT E x c T = sT E x c' T := by
    intro T hT
    unfold sT
    refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    unfold sDen
    rw [hgap t (ht.2.le.trans hT)]
  have hbdd : ∀ d : Curve, BddBelow {T : ℝ | 0 ≤ T ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ sT E x d T} :=
    fun d => ⟨0, fun T hT => hT.1⟩
  have hTcS : Tc ∈ {T : ℝ | 0 ≤ T ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ sT E x c T} :=
    ⟨hTc0.le, by rw [hsT]; exact ENNReal.coe_le_coe.2 hu⟩
  have hTcS' : Tc ∈ {T : ℝ | 0 ≤ T ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ sT E x c' T} :=
    ⟨hTc0.le, by rw [← hsT_eq Tc le_rfl, hsT]; exact ENNReal.coe_le_coe.2 hu⟩
  have hSS : {T : ℝ | 0 ≤ T ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ sT E x c T} ∩ Iic Tc =
      {T : ℝ | 0 ≤ T ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ sT E x c' T} ∩ Iic Tc := by
    ext T
    simp only [mem_inter_iff, mem_setOf_eq, mem_Iic]
    constructor
    · rintro ⟨⟨h0, h1⟩, hT⟩; exact ⟨⟨h0, by rwa [← hsT_eq T hT]⟩, hT⟩
    · rintro ⟨⟨h0, h1⟩, hT⟩; exact ⟨⟨h0, by rwa [hsT_eq T hT]⟩, hT⟩
  have hinv : sInvT E x c u = sInvT E x c' u := by
    unfold sInvT
    rw [sInf_inter_Iic (hbdd c) hTcS, sInf_inter_Iic (hbdd c') hTcS', hSS]
  have hle : sInvT E x c u ≤ Tc := csInf_le (hbdd c) hTcS
  unfold logGap
  rw [← hinv, hgap _ hle]

end Cut

/-! ### Factorization of a real function -/

theorem exists_measurable_factor_real {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {g : X → Y} (hg : Measurable g) {f : X → ℝ} (hf : Measurable f)
    {E : Set X} (hE : MeasurableSet E) (hfac : ∀ x ∈ E, ∀ x' ∈ E, g x = g x' → f x = f x') :
    ∃ h : Y → ℝ, Measurable h ∧ ∀ x ∈ E, f x = h (g x) := by
  obtain ⟨h1, hm1, he1⟩ := exists_measurable_factor hg (ENNReal.measurable_ofReal.comp hf) hE
    fun x hx x' hx' e => by simp only [Function.comp_apply]; rw [hfac x hx x' hx' e]
  obtain ⟨h2, hm2, he2⟩ := exists_measurable_factor hg (ENNReal.measurable_ofReal.comp hf.neg) hE
    fun x hx x' hx' e => by simp only [Function.comp_apply, Pi.neg_apply]; rw [hfac x hx x' hx' e]
  refine ⟨fun y => (h1 y).toReal - (h2 y).toReal, hm1.ennreal_toReal.sub hm2.ennreal_toReal,
    fun x hx => ?_⟩
  have e1 := he1 x hx
  have e2 := he2 x hx
  simp only [Function.comp_apply, Pi.neg_apply] at e1 e2
  show f x = (h1 (g x)).toReal - (h2 (g x)).toReal
  rw [← e1, ← e2, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

/-! ### The past up to null sets -/

/-- The sets that agree `μ`-a.e. with a set read through `f`. -/
def aeComap {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω) (f : Ω → β) :
    MeasurableSpace Ω where
  MeasurableSet' B := ∃ B', MeasurableSet B' ∧ B =ᵐ[μ] (f ⁻¹' B' : Set Ω)
  measurableSet_empty := ⟨∅, MeasurableSet.empty, by rw [preimage_empty]⟩
  measurableSet_compl := fun _ ⟨B', hB', h⟩ => ⟨B'ᶜ, hB'.compl, by
    rw [preimage_compl]; exact h.compl⟩
  measurableSet_iUnion := fun B hB => by
    choose B' hB' h using hB
    exact ⟨⋃ i, B' i, MeasurableSet.iUnion hB', by
      rw [preimage_iUnion]; exact EventuallyEqSet.countable_iUnion h⟩

/-! ### Level zero -/

theorem passT_zero (Φ : Curve → ℝ≥0∞) (c : Curve) : passT Φ 0 c = 0 :=
  le_antisymm (csInf_le (bddBelow_pass c) (Or.inr ⟨⟨le_rfl, zero_le_one⟩, zero_le⟩))
    (passT_mem c).1

theorem cut_zeroP (Φ : Curve → ℝ≥0∞) (c : Curve) :
    (passStop Φ 0).cut c = Curve.ofFun fun _ => c.start := by
  rw [passStop_cut, passT_zero]
  unfold Curve.part
  congr 1
  funext r
  simp only [sub_self, zero_mul, add_zero]
  rfl

/-! ### The log-gap at level zero and its continuity -/

/-- **The generalized inverse of a strictly increasing clock is continuous** at reachable levels. -/
theorem continuous_clockInv {f : ℝ → ℝ≥0∞} (hmono : Monotone f)
    (hstr : ∀ T₁ T₂, 0 ≤ T₁ → T₁ < T₂ → f T₁ ≠ ⊤ → f T₁ < f T₂)
    (hreach : ∀ σ : ℝ≥0, ∃ T, 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ f T) :
    Continuous fun σ : ℝ≥0 => sInf {T : ℝ | 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ f T} := by
  have hbdd : ∀ σ : ℝ≥0, BddBelow {T : ℝ | 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ f T} :=
    fun σ => ⟨0, fun T hT => hT.1⟩
  have hne : ∀ σ : ℝ≥0, {T : ℝ | 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ f T}.Nonempty := fun σ => by
    obtain ⟨T, hT0, hT⟩ := hreach σ
    exact ⟨T, hT0, hT⟩
  have hge : ∀ σ : ℝ≥0, 0 ≤ sInf {T : ℝ | 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ f T} := fun σ =>
    le_csInf (hne σ) fun T hT => hT.1
  refine continuous_iff_continuousAt.2 fun σ₀ => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- below
    set T₀ := sInf {T : ℝ | 0 ≤ T ∧ (σ₀ : ℝ≥0∞) ≤ f T} with hT₀
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun σ => lt_of_lt_of_le ha0 (hge σ)
    push Not at ha0
    set a' := (a + T₀) / 2 with ha'
    have ha'0 : 0 ≤ a' := by rw [ha']; linarith
    have hfa : f a' < σ₀ := by
      by_contra hle
      push Not at hle
      have := csInf_le (hbdd σ₀) ⟨ha'0, hle⟩
      rw [← hT₀, ha'] at this
      linarith
    have hopen : IsOpen {σ : ℝ≥0 | f a' < (σ : ℝ≥0∞)} :=
      isOpen_lt continuous_const ENNReal.continuous_coe
    filter_upwards [hopen.mem_nhds hfa] with σ hσ
    have h1 : a' ≤ sInf {T : ℝ | 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ f T} := by
      refine le_csInf (hne σ) fun T hT => ?_
      by_contra hlt
      push Not at hlt
      exact absurd (hσ.trans_le (hT.2.trans (hmono hlt.le))) (lt_irrefl _)
    have : a < a' := by rw [ha']; linarith
    exact lt_of_lt_of_le this h1
  · -- above
    set T₀ := sInf {T : ℝ | 0 ≤ T ∧ (σ₀ : ℝ≥0∞) ≤ f T} with hT₀
    set T' := (T₀ + b) / 2 with hT'
    have hT'b : T' < b := by rw [hT']; linarith
    have hT'0 : T₀ < T' := by rw [hT']; linarith
    obtain ⟨T, hTmem, hTlt⟩ := exists_lt_of_csInf_lt (hne σ₀) hT'0
    have hfT' : (σ₀ : ℝ≥0∞) < f T' := by
      by_cases htop : f T = ⊤
      · have := hmono hTlt.le
        rw [htop, top_le_iff] at this
        rw [this]; exact ENNReal.coe_lt_top
      · exact lt_of_le_of_lt hTmem.2 (hstr T T' hTmem.1 hTlt htop)
    have hopen : IsOpen {σ : ℝ≥0 | (σ : ℝ≥0∞) < f T'} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    filter_upwards [hopen.mem_nhds hfT'] with σ hσ
    have hT'0' : 0 ≤ T' := (hge σ₀).trans hT'0.le
    exact lt_of_le_of_lt (csInf_le (hbdd σ) ⟨hT'0', hσ.le⟩) hT'b

section LogGap

variable {E : Set Curve} {x : ℝ}

/-- **The log-gap starts at `0`.** -/
theorem logGap_zero (hx : 0 < x) {c : Curve} (hc : c ∈ E) (hg : GoodD c) :
    logGap E x c 0 = 0 := by
  have hinv : sInvT E x c 0 = 0 := by
    unfold sInvT
    have e : {T : ℝ | 0 ≤ T ∧ (0 : ℝ≥0∞) ≤ sT E x c T} = Ici 0 := by
      ext T; simp only [mem_setOf_eq, zero_le, and_true, mem_Ici]
    rw [e, csInf_Ici]
  have hW0 : WE E c 0 = 0 := WE_zero hc hg.2.1 hg.2.2
  have hV0 : VE E x c 0 = x := by
    unfold VE
    have h := MartChar.RealFlow.rightImg_zero (continuous_WE_real E c)
      (show WE E c (0 : ℝ).toNNReal = 0 by rw [Real.toNNReal_zero]; exact hW0) hx.le
    simpa using h
  unfold logGap
  rw [hinv]
  unfold gapR
  rw [Real.toNNReal_zero, hW0, hV0, sub_zero, abs_of_pos hx, div_self hx.ne', Real.log_one]

/-- **The log-gap is continuous in the s-clock** on a curve with a good s-clock. -/
theorem continuous_logGap (hx : 0 < x) {c : Curve} (hC : ClockOK E x c) :
    Continuous fun σ : ℝ≥0 => logGap E x c σ := by
  have hinv : Continuous fun σ : ℝ≥0 => sInvT E x c σ := by
    refine continuous_clockInv (sT_mono E x c) (fun T₁ T₂ h0 h12 hfin => sT_lt h0 h12 hfin)
      fun σ => ?_
    obtain ⟨u, hu, hσu⟩ := (hC.2 σ ENNReal.coe_ne_top).1
    refine ⟨max (capClock (cf c) (u / (1 - u))) 0, le_max_right _ _, ?_⟩
    rw [sclk_eq_sT E x c hu.2] at hσu
    exact hσu.trans (sT_mono E x c (le_max_left _ _))
  have hgap : Continuous fun σ : ℝ≥0 => gapR E x c (sInvT E x c σ) :=
    (continuous_gapR E x c).comp hinv
  refine continuous_iff_continuousAt.2 fun σ => ?_
  have hpos : 0 < gapR E x c (sInvT E x c σ) := (hC.2 σ ENNReal.coe_ne_top).2
  have hne : |gapR E x c (sInvT E x c σ)| / x ≠ 0 :=
    (div_pos (abs_pos.2 hpos.ne') hx).ne'
  exact ((hgap.abs.div_const x).continuousAt).log hne

end LogGap

/-! ### The process and its martingales -/

section Levy

variable {E E' : Set Curve} {x : ℝ} {Ψ : ℚ → Curve → ℝ≥0∞}

/-- The log-gap read on `E'` (zero elsewhere). -/
def procY (E E' : Set Curve) (x : ℝ) (σ : ℝ≥0) (c : Curve) : ℝ :=
  E'.indicator (fun c => logGap E x c σ) c

/-- **The restart identity of the log-gap process.** Restart and the good sets give a continuous
process from `0`, read through the cut at every s-time up to null sets, whose increments after `s`
satisfy the restart identity against the cut at `s`. -/
theorem restart_logGap {G : ℝ → Measure Curve} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c) (hR : RestartU (G x) (MarkQ G x))
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E)
    (hΨv : ∀ ℓ, (passStop (envL Ψ) ℓ).Valid)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (henv : ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = sclk E x c v)
    (hE'm : MeasurableSet E') (hE'x : ∀ᵐ c ∂G x, c ∈ E') (hE'E : E' ⊆ E)
    (hE'C : ∀ c ∈ E', ClockOK E x c)
    :
    (∀ t, Measurable (procY E E' x t)) ∧ (∀ c, Continuous fun s => procY E E' x s c) ∧
      (∀ c, procY E E' x 0 c = 0) ∧
      (∀ u s : ℝ≥0, u ≤ s →
        Measurable[aeComap (G x) (passStop (envL Ψ) s).cut] (procY E E' x u)) ∧
      ∀ s t : ℝ≥0, s ≤ t → ∀ B A,
        MeasurableSet[aeComap (G x) (passStop (envL Ψ) s).cut] B → MeasurableSet A →
        G x (B ∩ (fun c => procY E E' x t c - procY E E' x s c) ⁻¹' A) =
          G x B * G x (procY E E' x (t - s) ⁻¹' A) := by
  haveI := hprob x hx.le
  have hcont : ∀ c ∈ E', Continuous fun σ : ℝ≥0 => logGap E x c σ := fun c hc =>
    continuous_logGap hx (hE'C c hc)
  have hzero : ∀ c ∈ E', logGap E x c 0 = 0 := fun c hc =>
    logGap_zero hx (hE'E hc) (hEg c (hE'E hc))
  have hEd : ∀ c ∈ E, IsDrivenCurve (cf c) := fun c hc => (hEg c hc).2.1
  have hm : ∀ t, Measurable (procY E E' x t) := fun t =>
    (measurable_logGap hEm hEd x _).indicator hE'm
  have hc : ∀ c, Continuous fun s => procY E E' x s c := by
    intro c
    by_cases hc : c ∈ E'
    · simp only [procY, indicator_of_mem hc]; exact hcont c hc
    · simp only [procY, indicator_of_notMem hc]; exact continuous_const
  have h0 : ∀ c, procY E E' x 0 c = 0 := by
    intro c
    by_cases hc : c ∈ E'
    · simp only [procY, indicator_of_mem hc, ENNReal.coe_zero]; exact hzero c hc
    · simp only [procY, indicator_of_notMem hc]
  have hYe : ∀ σ : ℝ≥0, procY E E' x σ =ᵐ[G x] fun c => logGap E x c σ := fun σ => by
    filter_upwards [hE'x] with c hc
    simp only [procY, indicator_of_mem hc]
  -- adaptedness
  have hY : ∀ u s : ℝ≥0, u ≤ s →
      Measurable[aeComap (G x) (passStop (envL Ψ) s).cut] (procY E E' x u) := by
    intro u s hus A hA
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from zero_le) with hs | hs
    · have hu : u = 0 := le_antisymm (hs ▸ hus) zero_le
      subst hu
      have e : procY E E' x 0 = fun _ => 0 := funext h0
      rw [e]
      by_cases h0A : (0 : ℝ) ∈ A
      · refine ⟨univ, MeasurableSet.univ, ?_⟩
        rw [preimage_const_of_mem h0A, preimage_univ]
      · refine ⟨∅, MeasurableSet.empty, ?_⟩
        rw [preimage_const_of_notMem h0A, preimage_empty]
    · obtain ⟨h, hhm, hh⟩ := exists_measurable_factor_real (hΨv s).2.1 (hm u) hE'm
        fun c hc c' hc' e => by
          simp only [procY, indicator_of_mem hc, indicator_of_mem hc']
          exact logGap_eq_of_cut hΨ (hE'E hc) (hE'E hc') (hEg c (hE'E hc)) (hEg c' (hE'E hc'))
            (hE'C c hc) (hE'C c' hc') hs e hus
      refine ⟨h ⁻¹' A, hhm hA, ?_⟩
      filter_upwards [hE'x] with c hc
      show (procY E E' x u c ∈ A) = (h ((passStop (envL Ψ) s).cut c) ∈ A)
      rw [hh c hc]
  -- the restart identity
  have hRR : ∀ s t : ℝ≥0, s ≤ t → ∀ B A,
      MeasurableSet[aeComap (G x) (passStop (envL Ψ) s).cut] B → MeasurableSet A →
      G x (B ∩ (fun c => procY E E' x t c - procY E E' x s c) ⁻¹' A) =
        G x B * G x (procY E E' x (t - s) ⁻¹' A) := by
    intro s t hst B A hB hA
    obtain ⟨B', hB', hBB⟩ := hB
    have hΔ : (fun c => procY E E' x t c - procY E E' x s c) ⁻¹' A =ᵐ[G x]
        (fun c => logGap E x c t - logGap E x c s) ⁻¹' A := by
      filter_upwards [hYe t, hYe s] with c h1 h2
      show (procY E E' x t c - procY E E' x s c ∈ A) = (logGap E x c t - logGap E x c s ∈ A)
      rw [h1, h2]
    have hT : procY E E' x (t - s) ⁻¹' A =ᵐ[G x]
        (fun c => logGap E x c ((t - s : ℝ≥0) : ℝ≥0∞)) ⁻¹' A := by
      filter_upwards [hYe (t - s)] with c h1
      show (procY E E' x (t - s) c ∈ A) = (logGap E x c ((t - s : ℝ≥0) : ℝ≥0∞) ∈ A)
      rw [h1]
    rw [measure_congr (hBB.inter hΔ), measure_congr hBB, measure_congr hT]
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from zero_le) with hs | hs
    · subst hs
      have hk : ∀ c ∈ E, (passStop (envL Ψ) ((0 : ℝ≥0) : ℝ≥0∞)).cut c =
          Curve.ofFun fun _ => (pt 0 : Sph) := fun c hc => by
        rw [ENNReal.coe_zero, cut_zeroP]
        congr 1
        funext r
        exact (hEg c hc).1.1.1
      have hlog0 : (fun c => logGap E x c t - logGap E x c ((0 : ℝ≥0) : ℝ≥0∞)) ⁻¹' A =ᵐ[G x]
          (fun c => logGap E x c ((t - 0 : ℝ≥0) : ℝ≥0∞)) ⁻¹' A := by
        filter_upwards [hE'x] with c hc
        show (logGap E x c t - logGap E x c ((0 : ℝ≥0) : ℝ≥0∞) ∈ A) =
          (logGap E x c ((t - 0 : ℝ≥0) : ℝ≥0∞) ∈ A)
        rw [ENNReal.coe_zero, hzero c hc, sub_zero, tsub_zero]
      by_cases hkB : (Curve.ofFun fun _ => (pt 0 : Sph)) ∈ B'
      · have hu : (passStop (envL Ψ) ((0 : ℝ≥0) : ℝ≥0∞)).cut ⁻¹' B' =ᵐ[G x] (univ : Set Curve) := by
          filter_upwards [hEx] with c hc
          show ((passStop (envL Ψ) ((0 : ℝ≥0) : ℝ≥0∞)).cut c ∈ B') = (c ∈ univ)
          rw [hk c hc]
          simp only [hkB, mem_univ]
        rw [measure_congr (hu.inter hlog0), measure_congr hu, univ_inter, measure_univ, one_mul]
      · have hu : (passStop (envL Ψ) ((0 : ℝ≥0) : ℝ≥0∞)).cut ⁻¹' B' =ᵐ[G x] (∅ : Set Curve) := by
          filter_upwards [hEx] with c hc
          show ((passStop (envL Ψ) ((0 : ℝ≥0) : ℝ≥0∞)).cut c ∈ B') = (c ∈ (∅ : Set Curve))
          rw [hk c hc]
          exact propext ⟨fun h => absurd h hkB, fun h => absurd h (notMem_empty c)⟩
        rw [measure_congr (hu.inter (EventuallyEqSet.refl _ _)), measure_congr hu, empty_inter,
          measure_empty, zero_mul]
    · have hcut := cutAt_sclk hEg hΨ hE'E hE'C hs
      have hlive : ∀ᵐ c ∂G x, c ∈ (passStop (envL Ψ) s).live := by
        filter_upwards [hE'x] with c hc
        exact mem_live_sclk hEg hΨ henv (hE'E hc) (hE'C c hc) hs
      have e1 : ((passStop (envL Ψ) s).live ∩ (passStop (envL Ψ) s).cut ⁻¹' B' ∩
          (fun c => logGap E x c t - logGap E x c s) ⁻¹' A : Set Curve) =ᵐ[G x]
          ((passStop (envL Ψ) s).cut ⁻¹' B' ∩ (fun c => logGap E x c t - logGap E x c s) ⁻¹' A :
            Set Curve) := by
        filter_upwards [hlive] with c hc
        exact propext ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hc, h.1⟩, h.2⟩⟩
      have e2 : ((passStop (envL Ψ) s).live ∩ (passStop (envL Ψ) s).cut ⁻¹' B' : Set Curve) =ᵐ[G x]
          ((passStop (envL Ψ) s).cut ⁻¹' B' : Set Curve) := by
        filter_upwards [hlive] with c hc
        exact propext ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
      rw [← measure_congr e1, ← measure_congr e2]
      exact mul_logGap hx hprob hdil hgood hR hEm hEg hEx hΨv hΨ hE'm hE'x hE'E hE'C hst hcut hA hB'
  exact ⟨hm, hc, h0, hY, hRR⟩

/-- **The log-gap process of the reference law.** Restart and the good sets give a continuous
process from `0` with `Y − m s` and `(Y − m s)² − σ² s` martingales for its natural filtration. -/
theorem levy_logGap {G : ℝ → Measure Curve} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c) (hR : RestartU (G x) (MarkQ G x))
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E)
    (hΨv : ∀ ℓ, (passStop (envL Ψ) ℓ).Valid)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (henv : ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = sclk E x c v)
    (hE'm : MeasurableSet E') (hE'x : ∀ᵐ c ∂G x, c ∈ E') (hE'E : E' ⊆ E)
    (hE'C : ∀ c ∈ E', ClockOK E x c)
    :
    ∃ hm : ∀ t, Measurable (procY E E' x t), (∀ c, Continuous fun s => procY E E' x s c) ∧
      (∀ c, procY E E' x 0 c = 0) ∧ ∃ m σ : ℝ, 0 ≤ σ ∧
        Martingale (fun s c => procY E E' x s c - m * s) (ContinuousLevy.filt hm) (G x) ∧
        Martingale (fun s c => (procY E E' x s c - m * s) ^ 2 - σ ^ 2 * s)
          (ContinuousLevy.filt hm) (G x) := by
  haveI := hprob x hx.le
  obtain ⟨hm, hc, h0, hY, hRR⟩ := restart_logGap hx hprob hdil hgood hR hEm hEg hEx hΨv hΨ henv
    hE'm hE'x hE'E hE'C
  exact ⟨hm, hc, h0, levy_of_restart hm hc h0 _ hY hRR⟩

end Levy

end IGBlueprint.Lib.N1_1
