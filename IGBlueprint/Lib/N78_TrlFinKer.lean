import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N78_TrlFinRay

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 3950 to 4128, with text and names unchanged,
over the common words `N78_1FinWrd`. The kernel of the auxiliaries of a `Source`. -/

section
/-! The kernel of the two auxiliaries for a given `Source`. A `Source` is a sample `(X, Γ)` in which `Γ` has the
conditional law `auxLaw × auxLaw` given `X`. So a Markov kernel equal to that product a.e. is the conditional law of the
sample: no measurability of the flow ray law in its seed point is needed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib IGBlueprint.Lib.N28_3

/-- A function whose lower integrals over measurable sets are those of a measurable function lies above it. -/
theorem le_of_setLIntegral {α : Type*} [MeasurableSpace α] (P : Measure α) [IsFiniteMeasure P] {f k : α → ℝ≥0∞}
    (hk : Measurable k) (hk1 : ∀ x, k x ≤ 1) (h : ∀ B, MeasurableSet B → ∫⁻ x in B, f x ∂ P = ∫⁻ x in B, k x ∂ P) :
    ∀ᵐ x ∂ P, k x ≤ f x := by
  have hfin : ∀ B : Set α, ∫⁻ x in B, k x ∂ P ≠ ∞ := fun B => by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in B, 1 ∂ P) ?_ (lintegral_mono hk1)
    rw [setLIntegral_one]
    exact measure_ne_top P B
  obtain ⟨g, hg, hgf, hint⟩ := exists_measurable_le_lintegral_eq P f
  have htot : ∫⁻ x, g x ∂ P = ∫⁻ x, k x ∂ P := by
    rw [← hint]
    have := h univ MeasurableSet.univ
    rwa [Measure.restrict_univ] at this
  have hle : ∀ B, MeasurableSet B → ∫⁻ x in B, g x ∂ P ≤ ∫⁻ x in B, k x ∂ P := fun B hB =>
    (lintegral_mono hgf).trans_eq (h B hB)
  have heq : ∀ B, MeasurableSet B → ∫⁻ x in B, g x ∂ P = ∫⁻ x in B, k x ∂ P := by
    intro B hB
    refine le_antisymm (hle B hB) ?_
    have h1 := lintegral_add_compl (μ := P) g hB
    have h2 := lintegral_add_compl (μ := P) k hB
    have hc := hle Bᶜ hB.compl
    have hsum : ∫⁻ x in B, k x ∂ P + ∫⁻ x in Bᶜ, k x ∂ P ≤ ∫⁻ x in B, g x ∂ P + ∫⁻ x in Bᶜ, k x ∂ P := by
      rw [h2, ← htot, ← h1]
      exact add_le_add le_rfl hc
    exact (ENNReal.add_le_add_iff_right (hfin Bᶜ)).1 hsum
  have hae : g =ᵐ[P] k := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hg hk (fun B hB _ => heq B hB)
  filter_upwards [hae] with x hx
  rw [← hx]
  exact hgf x

abbrev RayCodes := (ℕ → RayCoordinates) × (ℕ → RayCoordinates)

instance : StandardBorelSpace RayCoordinates := inferInstance

instance : StandardBorelSpace (ℕ → RayCoordinates) := StandardBorelSpace.pi_countable

instance : StandardBorelSpace RayCodes := StandardBorelSpace.prod

def rayCode (γ : Ray × Ray) : RayCodes := (fun i => encodeRay (γ.1 i), fun i => encodeRay (γ.2 i))

def rayDecode (c : RayCodes) : Ray × Ray := (fun i => decodeRay (c.1 i), fun i => decodeRay (c.2 i))

theorem measurable_rayCode : Measurable rayCode := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_)
  · exact measurable_encodeRay.comp ((measurable_pi_apply i).comp measurable_fst)
  · exact measurable_encodeRay.comp ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_rayDecode : Measurable rayDecode := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_)
  · exact measurable_decodeRay.comp ((measurable_pi_apply i).comp measurable_fst)
  · exact measurable_decodeRay.comp ((measurable_pi_apply i).comp measurable_snd)

theorem prob_auxLaw (p : PairParameters) (e : Exp) (x : DirectedPair) (j : Bool) :
    IsProbabilityMeasure (auxLaw p e x j) := by
  unfold auxLaw
  split_ifs with h
  · exact h.2
  · infer_instance

/-- Under `auxLaw` all the pieces of the ray are continuous. -/
theorem auxLaw_cont (hX : HalfRayConv) {p : PairParameters} (hp : p.good) (e : Exp) (x : DirectedPair) (j : Bool) :
    ∀ᵐ γ ∂auxLaw p e x j, ∀ i : ℕ, γ i ∈ N24_5.Good := by
  by_cases h : (∃ l, lensProp e x j l) ∧ IsProbabilityMeasure (flowRayLaw p e x j)
  · have hlaw : auxLaw p e x j = flowRayLaw p e x j := by
      unfold auxLaw
      rw [if_pos h]
    have hfl := RayW.flow_good hX hp (bankL p (e.side j)) (bankR p (e.side j))
      (rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ) (RayW.seed_mem h.1) (seed_height h.1)
    rw [hlaw]
    have h2 : ∀ᵐ γ ∂flowRayLaw p e x j, γ ∈ RayW.Good := hfl.2
    refine h2.mono fun γ hγ i => ?_
    have hr : γ i ∈ N22_1.PrefixRegular := hγ.1 i
    exact ⟨hr.1.1.1, hr.1.1.2, hr.1.2⟩
  · have hlaw : auxLaw p e x j = Measure.dirac default := by
      unfold auxLaw
      rw [if_neg h]
    rw [hlaw]
    have hm : MeasurableSet {γ : Ray | ∀ i : ℕ, γ i ∈ N24_5.Good} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i N24_5.measurableSet_good
    refine (ae_dirac_iff hm).2 fun i => ?_
    exact ⟨continuous_const, continuous_const, continuous_const⟩

theorem kernel_of_source (hX : HalfRayConv) {p : PairParameters} (hp : p.good) {P : Measure DirectedPair}
    [IsProbabilityMeasure P] {e : Exp} (S : Source p P e) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) := by
  letI := S.ms
  have := S.fin
  set m : DirectedPair → Measure (Ray × Ray) := fun x => (auxLaw p e x false).prod (auxLaw p e x true) with hm
  have hprob : ∀ x, IsProbabilityMeasure (m x) := fun x => by
    have := prob_auxLaw p e x false
    have := prob_auxLaw p e x true
    exact inferInstanceAs (IsProbabilityMeasure ((auxLaw p e x false).prod (auxLaw p e x true)))
  have hpair : AEMeasurable (fun ω => (S.X ω, rayCode (S.Γ ω))) S.μ :=
    S.hX.prodMk (measurable_rayCode.comp_aemeasurable S.hΓ)
  set ρ : Measure (DirectedPair × RayCodes) := S.μ.map (fun ω => (S.X ω, rayCode (S.Γ ω))) with hρ
  have hfst : ρ.fst = P := by
    rw [Measure.fst, hρ, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
    exact S.law
  have : IsProbabilityMeasure ρ := by
    constructor
    have h : ρ univ = ρ.fst univ := by rw [Measure.fst_univ]
    rw [h, hfst]
    exact measure_univ
  set κ' := ρ.condKernel with hκ'
  have key : ∀ D : Set RayCodes, MeasurableSet D → ∀ᵐ x ∂ P, m x (rayCode ⁻¹' D) = κ' x D := by
    intro D hD
    have hint : ∀ E : Set RayCodes, MeasurableSet E → ∀ B : Set DirectedPair, MeasurableSet B →
        ∫⁻ x in B, m x (rayCode ⁻¹' E) ∂ P = ∫⁻ x in B, κ' x E ∂ P := by
      intro E hE B hB
      have h1 : ρ (B ×ˢ E) = ∫⁻ x in B, m x (rayCode ⁻¹' E) ∂ P := by
        rw [hρ, Measure.map_apply_of_aemeasurable hpair (hB.prod hE)]
        exact S.auxiliaries B (rayCode ⁻¹' E) hB (measurable_rayCode hE)
      have h2 : ρ (B ×ˢ E) = ∫⁻ x in B, κ' x E ∂ P := by
        conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
        rw [Measure.compProd_apply_prod hB hE, hfst]
      exact h1.symm.trans h2
    have hle : ∀ E : Set RayCodes, MeasurableSet E → ∀ᵐ x ∂ P, κ' x E ≤ m x (rayCode ⁻¹' E) := by
      intro E hE
      refine le_of_setLIntegral P (κ'.measurable_coe hE) (fun x => ?_) (hint E hE)
      exact prob_le_one
    filter_upwards [hle D hD, hle Dᶜ hD.compl] with x h1 h2
    have := hprob x
    refine le_antisymm ?_ h1
    rw [preimage_compl, prob_compl_eq_one_sub (measurable_rayCode hD), prob_compl_eq_one_sub hD] at h2
    exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).1 h2
  set Gen := generateSetAlgebra (MeasurableSpace.countableGeneratingSet RayCodes) with hGen
  have hcount : Gen.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : (inferInstance : MeasurableSpace RayCodes) = MeasurableSpace.generateFrom Gen := by
    rw [hGen, generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hmeas : ∀ D ∈ Gen, MeasurableSet D := fun D hD => by
    have h := MeasurableSpace.measurableSet_generateFrom hD
    rwa [← hgen] at h
  have hall : ∀ᵐ x ∂ P, ∀ D ∈ Gen, m x (rayCode ⁻¹' D) = κ' x D :=
    (ae_ball_iff hcount).2 fun D hD => key D (hmeas D hD)
  refine ⟨κ'.map rayDecode, Kernel.IsMarkovKernel.map κ' measurable_rayDecode, ?_⟩
  filter_upwards [hall] with x hx
  have := hprob x
  have := prob_auxLaw p e x false
  have := prob_auxLaw p e x true
  have hmap : IsProbabilityMeasure ((m x).map rayCode) :=
    (Measure.isProbabilityMeasure_map_iff measurable_rayCode.aemeasurable).2 inferInstance
  have h1 : (m x).map rayCode = κ' x := by
    refine ext_of_generate_finite Gen hgen isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
      (fun D hD => ?_) ?_
    · rw [Measure.map_apply measurable_rayCode (hmeas D hD)]
      exact hx D hD
    · rw [measure_univ, measure_univ]
  have hid : ∀ᵐ γ ∂m x, rayDecode (rayCode γ) = γ := by
    have h0 : ∀ᵐ γ ∂m x, ∀ i : ℕ, γ.1 i ∈ N24_5.Good :=
      Measure.quasiMeasurePreserving_fst.ae (auxLaw_cont hX hp e x false)
    have h1 : ∀ᵐ γ ∂m x, ∀ i : ℕ, γ.2 i ∈ N24_5.Good :=
      Measure.quasiMeasurePreserving_snd.ae (auxLaw_cont hX hp e x true)
    filter_upwards [h0, h1] with γ a b
    exact Prod.ext (funext fun i => decode_encodeRay (a i)) (funext fun i => decode_encodeRay (b i))
  have h2 : (m x).map (rayDecode ∘ rayCode) = m x := by
    exact (Measure.map_congr (f := rayDecode ∘ rayCode) (g := id) hid).trans Measure.map_id
  rw [Kernel.map_apply _ measurable_rayDecode, ← h1,
    Measure.map_map measurable_rayDecode measurable_rayCode]
  exact h2


end IGBlueprint.E3
end
