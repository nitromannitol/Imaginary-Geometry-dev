import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S81Ends
import IGBlueprint.Lib.N81_1FinRev
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData













/-!
# Root of `Two common winding statistics` (node 81.1)

The node is proved from the pieces `ResamplingReversal`, `FirstEndExists`, `FirstEndCommon`,
`EndReversal`, `WindingMeasurable`, `Resample`, `CanonicalFirstEnd`.

The second statistic is the first statistic of the inverted reversed pair, so only first ends are
asked for.  Measurability of the statistic and the preservation of the two conditional laws under
disintegration are proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root811

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology


/-! ### Node text, word for word -/

def T81_1 : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
    OrderedResampling p P →
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧ windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

example : T81_1 := n81_1

/-! ### Pieces -/

/-- The statistic of the end at the start of the curve. -/
def firstEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

/-- The statistic of the end at infinity. -/
def lastEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r) atTop (𝓝 c)

/-- Inversion with reversal keeps the two resampling rules, with the sides exchanged. -/
def ResamplingReversal : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → OrderedResampling p.swap (P.map directedReverse)

def FirstEndExists : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∃ c : ℝ, firstEnd p x.1 c

/-- The two ordered lines have the same winding. -/
def FirstEndCommon : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∀ c : ℝ, firstEnd p x.1 c → firstEnd p x.2 c

/-- The first end of the inverted reversed curve is the last end of the curve. -/
def EndReversal : Prop := ∀ (p : PairParameters) (A : Curve), A ∈ properCurves → ∀ c : ℝ,
  firstEnd p.swap (invertedReverse A) c → lastEnd p A c

def WindingMeasurable : Prop := ∀ (p : PairParameters), p.good →
  ∃ f : Curve → ℝ × ℝ, Measurable f ∧
    ∀ A ∈ properCurves, ∀ j : ℝ × ℝ, A.windingEnds p j.1 j.2 → f A = j

/-- The canonical pair has the two resampling rules. -/
def Resample : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  OrderedResampling p (canonicalPair p β)

/-- In the canonical law the statistic of the first end is the parameter. -/
def CanonicalFirstEnd : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  ∀ᵐ x ∂canonicalPair p β, firstEnd p x.1 β

/-! ### Two lifts differ by a constant -/

theorem lift_diff {A : Curve} {θ θ' : ℝ → ℝ} (h : A.argLift θ) (h' : A.argLift θ') :
    ∃ C : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, θ t = θ' t + C := by
  have hcis : ∀ t ∈ Ioo (0 : ℝ) 1,
      Complex.exp ((θ t - θ' t : ℝ) * Complex.I) = 1 := by
    intro t ht
    have h1 := (h.2 t ht).2.2
    have h2 := (h'.2 t ht).2.2
    have h3 : cis (θ t) = cis (θ' t) := h1.trans h2.symm
    have h4 : Complex.exp ((θ t : ℝ) * Complex.I) = Complex.exp ((θ' t : ℝ) * Complex.I) := h3
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h4, div_self (Complex.exp_ne_zero _)]
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ n : ℤ, θ t - θ' t = n * (2*π) := by
    intro t ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hcis t ht)
    refine ⟨n, ?_⟩
    have h1 := congrArg Complex.im hn
    simpa using h1
  have hcont : ContinuousOn (fun t => θ t - θ' t) (Ioo (0 : ℝ) 1) := h.1.sub h'.1
  have hhalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨θ (1/2) - θ' (1/2), fun t ht => ?_⟩
  have hconst : θ t - θ' t = θ (1/2) - θ' (1/2) := by
    by_contra hne
    obtain ⟨n, hn⟩ := hint t ht
    obtain ⟨m, hm⟩ := hint _ hhalf
    have hpi : (0 : ℝ) < π := Real.pi_pos
    have hnm : n ≠ m := fun e => hne (by rw [hn, hm, e])
    -- a value strictly between two multiples of a full turn would be taken
    have hmid : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → ∀ k l : ℤ,
        θ a - θ' a = k * (2*π) → θ b - θ' b = l * (2*π) → k < l → False := by
      intro a b ha hb k l hk hl hkl
      have hmem : (k : ℝ) * (2*π) + π ∈ Icc (θ a - θ' a) (θ b - θ' b) := by
        have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
        constructor
        · rw [hk]; linarith
        · rw [hl]; nlinarith
      obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value ha hb hcont hmem
      obtain ⟨i, hi⟩ := hint c hc
      have h5 : θ c - θ' c = (k : ℝ) * (2*π) + π := hce
      rw [hi] at h5
      have h6 : ((2*i : ℤ) : ℝ) = ((2*k+1 : ℤ) : ℝ) := by
        have h7 : ((i : ℝ)*2) * π = ((k : ℝ)*2+1) * π := by
          calc ((i : ℝ)*2) * π = (i : ℝ) * (2*π) := by ring
            _ = (k : ℝ) * (2*π) + π := h5
            _ = ((k : ℝ)*2+1) * π := by ring
        have h8 := mul_right_cancel₀ hpi.ne' h7
        push_cast; linarith
      have h9 : (2*i : ℤ) = 2*k+1 := by exact_mod_cast h6
      omega
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · exact hmid t (1/2) ht hhalf n m hn hm hlt
    · exact hmid (1/2) t hhalf ht m n hm hn hlt
  linarith

theorem const_over_log_zero (C : ℝ) : Tendsto (fun r => C / Real.log r) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_log_nhdsGT_zero.const_div_atBot C

theorem const_over_log_top (C : ℝ) : Tendsto (fun r => C / Real.log r) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.const_div_atTop C

/-! ### Radius times of a proper curve lie inside -/

theorem first_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.firstRadius r ∈ Ioo (0 : ℝ) 1 :=
  (IGBlueprint.Lib.N74_1Access.firstRadius_mem hA hr).1

theorem last_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.lastRadius r ∈ Ioo (0 : ℝ) 1 :=
  (IGBlueprint.Lib.N74_1Access.lastRadius_mem hA hr).1

/-- The two ends can be read with one lift. -/
theorem ends_of {p : PairParameters} {A : Curve} (hA : A ∈ properCurves) {a b : ℝ}
    (h1 : firstEnd p A a) (h2 : lastEnd p A b) : A.windingEnds p a b := by
  obtain ⟨θ, hθ, t1⟩ := h1
  obtain ⟨θ', hθ', t2⟩ := h2
  obtain ⟨C, hC⟩ := lift_diff hθ hθ'
  refine ⟨θ, hθ, t1, ?_⟩
  have e : ∀ᶠ r in atTop, -(AnnularCut.γ p)*θ' (A.lastRadius r)/Real.log r
      + (-(AnnularCut.γ p)*C)/Real.log r
      = -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hC _ (last_mem hA hr)]; ring
  have h := t2.add (const_over_log_top (-(AnnularCut.γ p)*C))
  rw [add_zero] at h
  exact h.congr' e

theorem ends_unique {p : PairParameters} {A : Curve} (hA : A ∈ properCurves) {j k : ℝ × ℝ}
    (hj : A.windingEnds p j.1 j.2) (hk : A.windingEnds p k.1 k.2) : j = k := by
  obtain ⟨θ, hθ, t1, t2⟩ := hj
  obtain ⟨θ', hθ', u1, u2⟩ := hk
  obtain ⟨C, hC⟩ := lift_diff hθ hθ'
  refine Prod.ext ?_ ?_
  · have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), -(AnnularCut.γ p)*θ' (A.firstRadius r)/Real.log r
        + (-(AnnularCut.γ p)*C)/Real.log r
        = -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hC _ (first_mem hA hr)]; ring
    have h := u1.add (const_over_log_zero (-(AnnularCut.γ p)*C))
    rw [add_zero] at h
    exact tendsto_nhds_unique t1 (h.congr' e)
  · have e : ∀ᶠ r in atTop, -(AnnularCut.γ p)*θ' (A.lastRadius r)/Real.log r
        + (-(AnnularCut.γ p)*C)/Real.log r
        = -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r := by
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [hC _ (last_mem hA hr)]; ring
    have h := u2.add (const_over_log_top (-(AnnularCut.γ p)*C))
    rw [add_zero] at h
    exact tendsto_nhds_unique t2 (h.congr' e)

theorem stats_eq {p : PairParameters} {A : Curve} (hA : A ∈ properCurves) {j : ℝ × ℝ}
    (hj : A.windingEnds p j.1 j.2) : windingStats p A = j := by
  have h : A.windingEnds p (windingStats p A).1 (windingStats p A).2 :=
    Classical.epsilon_spec (p := fun j : ℝ × ℝ => A.windingEnds p j.1 j.2) ⟨j, hj⟩
  exact ends_unique hA h hj

/-! ### Disintegration over a value read from either curve -/

theorem ae_disintegrate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (V : Ω → ℝ × ℝ) (hV : Measurable V) (J : Kernel (ℝ × ℝ) Ω) [IsMarkovKernel J]
    (hJ : (P.map V) ⊗ₘ J = P.map (fun ω => (V ω, ω)))
    (q : Ω → Prop) (hq : ∀ᵐ ω ∂P, q ω) : ∀ᵐ v ∂P.map V, ∀ᵐ ω ∂J v, q ω := by
  set s := toMeasurable P {ω | ¬ q ω} with hs
  have hs0 : P s = 0 := by rw [hs, measure_toMeasurable]; exact hq
  have hsm : MeasurableSet s := measurableSet_toMeasurable _ _
  have h1 : ((P.map V) ⊗ₘ J) (Prod.snd ⁻¹' s) = 0 := by
    rw [hJ, Measure.map_apply (show Measurable (fun ω => (V ω, ω)) from hV.prodMk measurable_id) (measurable_snd hsm)]
    exact hs0
  rw [Measure.compProd_apply (measurable_snd hsm),
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (measurable_snd hsm))] at h1
  refine h1.mono fun v hv => ?_
  have h2 : J v s = 0 := hv
  exact measure_mono_null (fun ω (h : ¬ q ω) => subset_toMeasurable _ _ h) h2

theorem ae_map_disintegrate {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsFiniteMeasure P]
    (V : Ω → ℝ × ℝ) (hV : Measurable V) (J : Kernel (ℝ × ℝ) Ω) [IsMarkovKernel J]
    (hJ : (P.map V) ⊗ₘ J = P.map (fun ω => (V ω, ω)))
    (F : Ω → X) (hF : Measurable F) (q : X → Prop) (hq : ∀ᵐ x ∂P.map F, q x) :
    ∀ᵐ v ∂P.map V, ∀ᵐ x ∂(J v).map F, q x := by
  set N := toMeasurable (P.map F) {x | ¬ q x} with hN
  have hN0 : P.map F N = 0 := by rw [hN, measure_toMeasurable]; exact hq
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNae : ∀ᵐ ω ∂P, F ω ∉ N := by
    rw [Measure.map_apply hF hNm] at hN0
    exact measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_disintegrate P V hV J hJ _ hNae] with v hv
  have h0 : (J v).map F N = 0 := by
    rw [Measure.map_apply hF hNm]
    exact measure_eq_zero_iff_ae_notMem.2 hv
  refine measure_mono_null (fun x (hx : ¬ q x) => ?_) h0
  exact subset_toMeasurable _ _ hx

theorem countable_genPi {α : Type*} {C : Set (Set α)} (hC : C.Countable) :
    (generatePiSystem C).Countable := by
  refine ((countable_ofPred_finite_subset hC).image fun t => ⋂₀ t).mono fun s hs => ?_
  induction hs with
  | base h => exact ⟨{_}, ⟨finite_singleton _, singleton_subset_iff.2 h⟩, sInter_singleton _⟩
  | inter _ _ _ ih1 ih2 =>
    obtain ⟨t1, h1, e1⟩ := ih1
    obtain ⟨t2, h2, e2⟩ := ih2
    refine ⟨t1 ∪ t2, ⟨h1.1.union h2.1, union_subset h1.2 h2.2⟩, ?_⟩
    show ⋂₀ (t1 ∪ t2) = _
    rw [sInter_union]
    exact congrArg₂ (· ∩ ·) e1 e2

/-- A conditional law of `G` given `F` survives disintegration over a value `V = f ∘ F`. -/
theorem given_disintegrate {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated X]
    [MeasurableSpace.CountablyGenerated Y] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Ω → X) (G : Ω → Y) (hF : Measurable F) (hG : Measurable G)
    (K : X → Measure Y) (hK : Given P F G K) (V : Ω → ℝ × ℝ) (hV : Measurable V)
    (f : X → ℝ × ℝ) (hf : Measurable f) (hVf : ∀ᵐ ω ∂P, V ω = f (F ω))
    (J : Kernel (ℝ × ℝ) Ω) [IsMarkovKernel J] (hJ : (P.map V) ⊗ₘ J = P.map (fun ω => (V ω, ω))) :
    ∀ᵐ v ∂P.map V, Given (J v) F G K := by
  set μ := P.map V with hμ
  -- the kernel of the conditional law, in a measurable version
  obtain ⟨-, -, hKm, hKp, hKid⟩ := hK
  have hPm : MeasurableSet {x | IsProbabilityMeasure (hKm.mk K x)} := by
    have : {x | IsProbabilityMeasure (hKm.mk K x)} = (fun x => hKm.mk K x univ) ⁻¹' {1} := by
      ext x; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [this]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hKm.measurable_mk)
      (measurableSet_singleton _)
  -- zero where the version is not a probability, so that it is a finite kernel
  obtain ⟨K', hK'm, hKK', hK'le⟩ : ∃ K' : X → Measure Y, Measurable K' ∧ K =ᵐ[P.map F] K' ∧
      ∀ x, K' x univ ≤ 1 := by
    refine ⟨fun x => if IsProbabilityMeasure (hKm.mk K x) then hKm.mk K x else 0,
      Measurable.ite hPm hKm.measurable_mk measurable_const, ?_, fun x => ?_⟩
    · filter_upwards [hKm.ae_eq_mk, hKp] with x h1 h2
      rw [h1] at h2
      rw [if_pos h2, h1]
    · beta_reduce
      split_ifs with h
      · exact h.measure_univ.le
      · simp
  have hPae : ∀ (q : Ω → Prop), (∀ᵐ ω ∂P, q ω) → ∀ᵐ v ∂μ, ∀ᵐ ω ∂J v, q ω :=
    fun q hq => ae_disintegrate P V hV J hJ q hq
  have hKae : ∀ᵐ ω ∂P, K (F ω) = K' (F ω) := ae_of_ae_map hF.aemeasurable hKK'
  have hKprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (K (F ω)) := ae_of_ae_map hF.aemeasurable hKp
  -- the rectangle identity for one rectangle
  have rect : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      ∀ᵐ v ∂μ, J v {ω | F ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in F ⁻¹' A, K' (F ω) B ∂J v := by
    intro A B hA hB
    have hS : MeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} := (hF hA).inter (hG hB)
    have hg : Measurable (fun ω => K' (F ω) B) :=
      (Measure.measurable_coe hB).comp (hK'm.comp hF)
    have hind : Measurable ((F ⁻¹' A).indicator fun ω => K' (F ω) B) := hg.indicator (hF hA)
    have hL : Measurable fun v => J v {ω | F ω ∈ A ∧ G ω ∈ B} := Kernel.measurable_coe J hS
    have hR : Measurable fun v => ∫⁻ ω in F ⁻¹' A, K' (F ω) B ∂J v := by
      have h := Measurable.lintegral_kernel (κ := J) hind
      simpa only [lintegral_indicator (hF hA)] using h
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hL hR fun C hC _ => ?_
    have h1 : ∫⁻ v in C, J v {ω | F ω ∈ A ∧ G ω ∈ B} ∂μ
        = P {ω | F ω ∈ A ∩ f ⁻¹' C ∧ G ω ∈ B} := by
      have h2 : (μ ⊗ₘ J) (C ×ˢ {ω | F ω ∈ A ∧ G ω ∈ B})
          = ∫⁻ v in C, J v {ω | F ω ∈ A ∧ G ω ∈ B} ∂μ := Measure.compProd_apply_prod hC hS
      rw [← h2, hJ, Measure.map_apply (show Measurable (fun ω => (V ω, ω)) from hV.prodMk measurable_id) (hC.prod hS)]
      refine measure_congr ?_
      filter_upwards [hVf] with ω hω
      refine propext ⟨fun h => ⟨⟨h.2.1, ?_⟩, h.2.2⟩, fun h => ⟨?_, h.1.1, h.2⟩⟩
      · show f (F ω) ∈ C
        rw [← hω]; exact h.1
      · show V ω ∈ C
        rw [hω]; exact h.1.2
    have h3 : ∫⁻ v in C, (∫⁻ ω in F ⁻¹' A, K' (F ω) B ∂J v) ∂μ
        = ∫⁻ ω in F ⁻¹' (A ∩ f ⁻¹' C), K (F ω) B ∂P := by
      set Φ : (ℝ × ℝ) × Ω → ℝ≥0∞ := fun z => (F ⁻¹' A).indicator (fun ω => K' (F ω) B) z.2 with hΦ
      have hΦm : Measurable Φ := hind.comp measurable_snd
      have h4 : ∫⁻ z in C ×ˢ univ, Φ z ∂(μ ⊗ₘ J)
          = ∫⁻ v in C, (∫⁻ ω in F ⁻¹' A, K' (F ω) B ∂J v) ∂μ := by
        rw [Measure.setLIntegral_compProd hΦm hC MeasurableSet.univ]
        refine lintegral_congr fun v => ?_
        rw [Measure.restrict_univ]
        exact lintegral_indicator (hF hA) _
      rw [← h4, hJ, setLIntegral_map (hC.prod MeasurableSet.univ) hΦm
        (show Measurable (fun ω => (V ω, ω)) from hV.prodMk measurable_id)]
      have h5 : (fun ω => (V ω, ω)) ⁻¹' (C ×ˢ univ) =ᵐ[P] F ⁻¹' (f ⁻¹' C) := by
        filter_upwards [hVf] with ω hω
        refine propext ⟨fun h => ?_, fun h => ⟨?_, mem_univ _⟩⟩
        · show f (F ω) ∈ C
          rw [← hω]; exact h.1
        · show V ω ∈ C
          rw [hω]; exact h
      rw [Measure.restrict_congr_set h5]
      show ∫⁻ ω in F ⁻¹' (f ⁻¹' C), (F ⁻¹' A).indicator (fun ω => K' (F ω) B) ω ∂P = _
      rw [setLIntegral_indicator (hF hA), ← preimage_inter]
      exact lintegral_congr_ae (ae_restrict_of_ae (hKae.mono fun ω hω => by beta_reduce; rw [hω]))
    rw [h1, h3]
    exact hKid _ _ (hA.inter (hf hC)) hB
  -- all rectangles
  set CX := insert univ (MeasurableSpace.countableGeneratingSet X) with hCX
  set CY := insert univ (MeasurableSpace.countableGeneratingSet Y) with hCY
  have hCXc : CX.Countable := (MeasurableSpace.countable_countableGeneratingSet).insert _
  have hCYc : CY.Countable := (MeasurableSpace.countable_countableGeneratingSet).insert _
  set πX := generatePiSystem CX with hπX
  set πY := generatePiSystem CY with hπY
  have hπXc : πX.Countable := countable_genPi hCXc
  have hπYc : πY.Countable := countable_genPi hCYc
  have hXm : ∀ a ∈ πX, MeasurableSet a := fun a ha => by
    refine generatePiSystem_measurableSet (fun s hs => ?_) a ha
    rcases mem_insert_iff.1 hs with rfl | hs
    exacts [MeasurableSet.univ, MeasurableSpace.measurableSet_countableGeneratingSet hs]
  have hYm : ∀ b ∈ πY, MeasurableSet b := fun b hb => by
    refine generatePiSystem_measurableSet (fun s hs => ?_) b hb
    rcases mem_insert_iff.1 hs with rfl | hs
    exacts [MeasurableSet.univ, MeasurableSpace.measurableSet_countableGeneratingSet hs]
  have rects : ∀ᵐ v ∂μ, ∀ a ∈ πX, ∀ b ∈ πY,
      J v {ω | F ω ∈ a ∧ G ω ∈ b} = ∫⁻ ω in F ⁻¹' a, K' (F ω) b ∂J v := by
    rw [ae_ball_iff hπXc]
    intro a ha
    rw [ae_ball_iff hπYc]
    exact fun b hb => rect a b (hXm a ha) (hYm b hb)
  -- a measurable null set outside which the two versions agree
  set N := toMeasurable (P.map F) {x | ¬ K x = K' x} with hN
  have hN0 : P.map F N = 0 := by rw [hN, measure_toMeasurable]; exact hKK'
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNae : ∀ᵐ ω ∂P, F ω ∉ N := by
    rw [Measure.map_apply hF hNm] at hN0
    exact measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [rects, hPae _ hKae, hPae _ hKprob, hPae _ hNae] with v hv hvK hvp hvN
  have hprod : ∀ᵐ x ∂(J v).map F, IsProbabilityMeasure (K' x) := by
    have hm : MeasurableSet {x | IsProbabilityMeasure (K' x)} := by
      have : {x | IsProbabilityMeasure (K' x)} = (fun x => K' x univ) ⁻¹' {1} := by
        ext x; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
      rw [this]
      exact ((Measure.measurable_coe MeasurableSet.univ).comp hK'm) (measurableSet_singleton _)
    rw [ae_map_iff hF.aemeasurable hm]
    filter_upwards [hvK, hvp] with ω h1 h2
    rwa [← h1]
  have hKv : K =ᵐ[(J v).map F] K' := by
    have h0 : (J v).map F N = 0 := by
      rw [Measure.map_apply hF hNm]
      exact measure_eq_zero_iff_ae_notMem.2 hvN
    refine measure_mono_null (fun x (hx : ¬ K x = K' x) => ?_) h0
    exact subset_toMeasurable _ _ hx
  have hKvm : AEMeasurable K ((J v).map F) := ⟨K', hK'm, hKv⟩
  refine ⟨hF.aemeasurable, hG.aemeasurable, hKvm, ?_, ?_⟩
  · filter_upwards [hprod, hKv] with x hx hxK
    rwa [hxK]
  intro A B hA hB
  have hlin : ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂J v = ∫⁻ ω in F ⁻¹' A, K' (F ω) B ∂J v :=
    lintegral_congr_ae (ae_restrict_of_ae (hvK.mono fun ω hω => by beta_reduce; rw [hω]))
  rw [hlin]
  -- two finite measures on the product which agree on a generating π-system
  set m₁ := (J v).map (fun ω => (F ω, G ω)) with hm₁
  haveI : IsFiniteKernel (⟨K', hK'm⟩ : Kernel X Y) := ⟨⟨1, ENNReal.one_lt_top, hK'le⟩⟩
  set m₂ := ((J v).map F) ⊗ₘ (⟨K', hK'm⟩ : Kernel X Y) with hm₂
  have huX : (univ : Set X) ∈ πX := subset_generatePiSystem_self _ (mem_insert _ _)
  have huY : (univ : Set Y) ∈ πY := subset_generatePiSystem_self _ (mem_insert _ _)
  have hgX : MeasurableSpace.generateFrom πX = ‹MeasurableSpace X› := by
    rw [hπX, generateFrom_generatePiSystem_eq, hCX, MeasurableSpace.generateFrom_insert_univ,
      MeasurableSpace.generateFrom_countableGeneratingSet]
  have hgY : MeasurableSpace.generateFrom πY = ‹MeasurableSpace Y› := by
    rw [hπY, generateFrom_generatePiSystem_eq, hCY, MeasurableSpace.generateFrom_insert_univ,
      MeasurableSpace.generateFrom_countableGeneratingSet]
  have h1 : ∀ a ∈ πX, ∀ b ∈ πY, m₁ (a ×ˢ b) = ∫⁻ ω in F ⁻¹' a, K' (F ω) b ∂J v := by
    intro a ha b hb
    rw [hm₁, Measure.map_apply (hF.prodMk hG) ((hXm a ha).prod (hYm b hb))]
    exact hv a ha b hb
  have h2 : ∀ a ∈ πX, ∀ b ∈ πY, m₂ (a ×ˢ b) = ∫⁻ ω in F ⁻¹' a, K' (F ω) b ∂J v := by
    intro a ha b hb
    rw [hm₂, Measure.compProd_apply_prod (hXm a ha) (hYm b hb),
      setLIntegral_map (hXm a ha) (Kernel.measurable_coe _ (hYm b hb)) hF]
    rfl
  have hm12 : m₁ = m₂ := by
    refine ext_of_generate_finite (image2 (fun a b => a ×ˢ b) πX πY)
      (generateFrom_eq_prod hgX hgY ⟨fun _ => univ, fun _ => huX, iUnion_const _⟩
        ⟨fun _ => univ, fun _ => huY, iUnion_const _⟩).symm
      ((isPiSystem_generatePiSystem _).prod (isPiSystem_generatePiSystem _)) ?_ ?_
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (h1 a ha b hb).trans (h2 a ha b hb).symm
    · rw [← univ_prod_univ, h1 _ huX _ huY, h2 _ huX _ huY]
  have h3 : J v {ω | F ω ∈ A ∧ G ω ∈ B} = m₁ (A ×ˢ B) := by
    rw [hm₁, Measure.map_apply (hF.prodMk hG) (hA.prod hB)]
    rfl
  rw [h3, hm12, hm₂, Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (Kernel.measurable_coe _ hB) hF]
  rfl

/-! ### Inversion with reversal is measurable -/

theorem measurable_directedReverse : Measurable directedReverse := by
  have h : Measurable invertedReverse :=
    IGBlueprint.Lib.N73_1Fin.continuous_invertedReverse.measurable
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

theorem good_swap (p : PairParameters) (hp : p.good) : p.swap.good := by
  refine ⟨hp.1, ?_, ?_⟩
  · show 0 < p.r - p.d
    linarith [hp.2.2]
  · show p.r - p.d < p.r
    linarith [hp.2.1]

theorem first_unique {p : PairParameters} {A : Curve} (hA : A ∈ properCurves) {a b : ℝ}
    (ha : firstEnd p A a) (hb : firstEnd p A b) : a = b := by
  obtain ⟨θ, hθ, t1⟩ := ha
  obtain ⟨θ', hθ', u1⟩ := hb
  obtain ⟨C, hC⟩ := lift_diff hθ hθ'
  have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), -(AnnularCut.γ p)*θ' (A.firstRadius r)/Real.log r
      + (-(AnnularCut.γ p)*C)/Real.log r
      = -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hC _ (first_mem hA hr)]; ring
  have h := u1.add (const_over_log_zero (-(AnnularCut.γ p)*C))
  rw [add_zero] at h
  exact tendsto_nhds_unique t1 (h.congr' e)

/-- Both lines of an ordered pair have the same two statistics. -/
theorem common_ends (hrr : ResamplingReversal) (hex : FirstEndExists) (hcom : FirstEndCommon)
    (hrev : EndReversal) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, ∃ j : ℝ × ℝ, x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 := by
  have hP' := hrr p hp P hP
  have h3 := ae_of_ae_map measurable_directedReverse.aemeasurable
    (hex p.swap (good_swap p hp) _ hP')
  have h4 := ae_of_ae_map measurable_directedReverse.aemeasurable
    (hcom p.swap (good_swap p hp) _ hP')
  filter_upwards [hP.2.1, hex p hp P hP, hcom p hp P hP, h3, h4] with x hx h1 h2 h5 h6
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h5
  have hd1 : lastEnd p x.1 d := hrev p x.1 hx.1 d hd
  have hd2 : lastEnd p x.2 d := hrev p x.2 hx.2 d (h6 d hd)
  exact ⟨(c, d), ends_of hx.1 hc hd1, ends_of hx.2 (h2 c hc) hd2⟩

/-! ### The node -/

theorem n81_1_root (hrr : ResamplingReversal) (hex : FirstEndExists) (hcom : FirstEndCommon)
    (hrev : EndReversal) (hmw : WindingMeasurable) (hres : Resample)
    (hcf : CanonicalFirstEnd) : T81_1 := by
  intro p hp P hP
  have : IsProbabilityMeasure P := hP.1
  have : Nonempty DirectedPair := nonempty_of_isProbabilityMeasure P
  obtain ⟨f, hf, hfj⟩ := hmw p hp
  have hV : ∀ᵐ x ∂P, x.1.windingEnds p (f x.1).1 (f x.1).2 ∧
      x.2.windingEnds p (f x.1).1 (f x.1).2 ∧ windingStats p x.1 = f x.1 ∧
      windingStats p x.2 = f x.1 ∧ f x.2 = f x.1 := by
    filter_upwards [hP.2.1, common_ends hrr hex hcom hrev p hp P hP] with x hx ⟨j, h1, h2⟩
    have e1 : f x.1 = j := hfj x.1 hx.1 j h1
    have e2 : f x.2 = j := hfj x.2 hx.2 j h2
    rw [e1, e2]
    exact ⟨h1, h2, stats_eq hx.1 h1, stats_eq hx.2 h2, rfl⟩
  set V : DirectedPair → ℝ × ℝ := fun x => f x.1 with hVd
  have hVm : Measurable V := hf.comp measurable_fst
  refine ⟨?_, ⟨measurable_fst.aemeasurable, f, hf, hV.mono fun x h => h.2.2.1.symm⟩,
    ⟨measurable_snd.aemeasurable, f, hf, hV.mono fun x h => h.2.2.2.2.trans h.2.2.1.symm⟩,
    ?_, ?_, hrr p hp P hP⟩
  · filter_upwards [hV] with x h
    intro j
    have hj : j = f x.1 := h.2.2.1
    rw [hj]
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  · set F : DirectedPair → ℝ × ℝ := windingStats p ∘ Prod.fst with hFd
    have hFV : F =ᵐ[P] V := hV.mono fun x h => h.2.2.1
    set J : Kernel (ℝ × ℝ) DirectedPair := condDistrib id V P with hJd
    have hJ : (P.map V) ⊗ₘ J = P.map (fun ω => (V ω, ω)) := compProd_map_condDistrib hVm.aemeasurable aemeasurable_id
    have hmap : P.map F = P.map V := Measure.map_congr hFV
    refine ⟨J, ⟨hVm.aemeasurable.congr hFV.symm, aemeasurable_id, J.measurable.aemeasurable,
      ae_of_all _ fun v => inferInstance, ?_⟩, ?_⟩
    · intro A B hA hB
      have h1 : P {ω | F ω ∈ A ∧ id ω ∈ B} = ((P.map V) ⊗ₘ J) (A ×ˢ B) := by
        rw [hJ, Measure.map_apply (show Measurable (fun ω => (V ω, ω)) from hVm.prodMk measurable_id) (hA.prod hB)]
        refine measure_congr ?_
        filter_upwards [hFV] with ω h
        show (F ω ∈ A ∧ ω ∈ B) = (V ω ∈ A ∧ ω ∈ B)
        rw [h]
      rw [h1, Measure.compProd_apply_prod hA hB,
        setLIntegral_map hA (Kernel.measurable_coe _ hB) hVm]
      have hs : F ⁻¹' A =ᵐ[P] V ⁻¹' A := by
        filter_upwards [hFV] with ω h
        show (F ω ∈ A) = (V ω ∈ A)
        rw [h]
      rw [Measure.restrict_congr_set hs]
      exact lintegral_congr_ae (ae_restrict_of_ae (hFV.mono fun ω h => by beta_reduce; rw [h]))
    · rw [hmap]
      obtain ⟨-, hprop, ⟨K1, hK1, hc1⟩, ⟨K2, hK2, hc2⟩⟩ := hP
      have g1 := given_disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K1 hK1
        V hVm f hf (ae_of_all _ fun _ => rfl) J hJ
      have g2 := given_disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K2 hK2
        V hVm f hf (hV.mono fun x h => h.2.2.2.2.symm) J hJ
      have m1 := ae_map_disintegrate P V hVm J hJ Prod.fst measurable_fst
        (fun y => pairComponents p y (K1 y)) hc1
      have m2 := ae_map_disintegrate P V hVm J hJ Prod.snd measurable_snd
        (fun y => pairComponents p.swap y (K2 y)) hc2
      filter_upwards [g1, g2, ae_disintegrate P V hVm J hJ _ hprop, m1, m2] with v a b c d e
      exact ⟨inferInstance, c, ⟨K1, a, d⟩, ⟨K2, b, e⟩⟩
  · intro β
    have hQ := hres p hp β
    filter_upwards [hQ.2.1, common_ends hrr hex hcom hrev p hp _ hQ, hcf p hp β]
      with x hx ⟨j, h1, _⟩ h2
    rw [stats_eq hx.1 h1]
    obtain ⟨θ, hθ, t1, _⟩ := h1
    exact first_unique hx.1 ⟨θ, hθ, t1⟩ h2

#print axioms n81_1_root

/-! ### Piece `EndReversal` -/

theorem endReversal : EndReversal := by
  intro p A hA c ⟨θ, hθ, ht⟩
  obtain ⟨θ', hθ', hv⟩ :=
    IGBlueprint.Lib.N81_1Fin.lift_inverted (IGBlueprint.Lib.N81_1Fin.proper_inverted hA) hθ
  simp only [IGBlueprint.Lib.N81_1Fin.invertedReverse_twice] at hθ' hv
  refine ⟨θ', hθ', (ht.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  show -(AnnularCut.γ p.swap) * θ ((invertedReverse A).firstRadius R⁻¹) / Real.log R⁻¹
    = -(AnnularCut.γ p) * θ' (A.lastRadius R) / Real.log R
  rw [(hv R hR).2, Real.log_inv, show AnnularCut.γ p.swap = AnnularCut.γ p from rfl]
  ring

#print axioms endReversal

end IGBlueprint.Root811
