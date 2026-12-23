import IGBlueprint.Lib.N81_2FinSel
import IGBlueprint.Lib.N81_2FinCrs
import IGBlueprint.Lib.N81_2FinTrunc

/-!
# Node 81.2, `InitialGivenObservation`: the root

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 3613 to 4429), text and names unchanged; what the library has already is left out.
-/

/-!
# Root of the piece `InitialGivenObservation` of node 81.2

The piece is proved from the texts of 79.1, 80.1, 80.4, 80.5 (with one added clause) and 77.2,
and the pieces `RetainedMeas`, `GoodBorelAE`, `GaussianProb`, `GrowthAlong`, `StubStatistic`.

The argument.  The conditional law of the two paths given the outer observation is that of the
successful trials of a base experiment.  For almost every observation `M` the cuts of the deep
trials have the selected transitions, so 80.4 and 80.5 represent their law as a mixture over the
slope of the entrance references.  At a cut the stub is the initial part of the first path, so the
first statistic of the path is read from early stubs, both under the reference of slope `c` and
under the paths.  Hence the slope is the first statistic, the mixture is one reference, and its
initial stub is dominated by the canonical law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812I

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.SelSupplier3

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-! ### Node texts -/

/-- 77.2, word for word. -/
def T77_2 : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
    OrderedResampling p P →
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry x.1 ∧ stubGeometry x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct v A (τ A) M)

/-- 80.4, word for word. -/
def T804 : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst)

/-- 80.5 word for word, with `AEMeasurable L ζ` added: without it `Measure.bind ζ L` says nothing
about `L`. -/
def T805M : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
    ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), selectedTransitions p M s μ →
    ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
    ∀ (ζ : Measure ℝ), gaussianSteps p s ζ (R.map Prod.fst) →
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c)


/-! ### Pieces -/

/-- The cut of modulus `s`, for the trials of countably many experiments: one Borel function of (data cut, crossing)
and one of (observation, paths) which, for almost every successful trial of each experiment, give the growth of the
data cut, agree on the trial, and have the initial part of the first path as stub. -/
def GrowthAlong (p : PairParameters) : Prop :=
  ∀ R : ℕ → Measure OuterTrial, (∀ n, IsFiniteMeasure (R n)) → (∀ n, OuterTrial.observationKernel p (R n)) →
  (∀ n, ∀ᵐ x ∂ R n, x.success → stubGeometry x.full.1) →
  (∀ n, ∀ᵐ x ∂ R n, x.success → Lib.N15_3R.NoReturn x.full.1) →
  ∃ (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut)
    (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut),
    (∀ s, Measurable (Ψ s)) ∧ (∀ s, Measurable (cutAt s)) ∧
    ∀ (s : ℝ) (n : ℕ), ∀ᵐ x ∂ R n, x.success → s ∈ Ioo 0 x.data.modulus →
      (∀ᵐ h ∂x.data.gaussian p, x.data.crossing (x.data.experiment p h) →
        x.data.unselectedGrowth p s h = Ψ s (x.data, x.data.experiment p h)) ∧
      Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full) ∧
      (stubGeometry x.full.1 →
        (cutAt s (x.observation, x.full)).stub =
          orderedPrefix x.full.1 (cutAt s (x.observation, x.full)).time)

/-- The first statistic is read from a stub at any integer level: it is the parameter under the
canonical law, and the first statistic of a path under a pair with fixed ends. -/
def StubStatistic : Prop := ∀ (p : PairParameters), p.good → ∀ l : ℕ, ∃ Φ : Curve → ℝ, Measurable Φ ∧
  (∀ β : ℝ, ∀ᵐ γ ∂canonicalStub p β (-(l : ℝ)), Φ γ = β) ∧
  ∀ (j : ℝ × ℝ) (P : Measure DirectedPair), fixedEnds p j P →
    ∀ᵐ x ∂P, Φ (orderedPrefix x.1 (-(l : ℝ))) = j.1

/-! ### The piece, word for word -/

/-- An experiment of 78.1 over the single-tip event at the two levels. -/
def baseExperiment (p : PairParameters) (P : Measure DirectedPair) (s t : ℝ)
    (R : Measure OuterTrial) : Prop :=
  0 < P {x | singleEnds x.1 s t} ∧
  R.map OuterTrial.full = P.restrict {x | singleEnds x.1 s t} ∧
  OuterTrial.observationKernel p R ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p R R' D

def onSuccess (R : Measure OuterTrial) : Measure OuterTrial := R.restrict {x | x.test = true}

/-- Given the outer observation, the initial stub at an early level is dominated by the canonical
law for the first winding statistic. -/
def InitialGivenObservation : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ)
  (P : Measure DirectedPair), fixedEnds p j P →
  ∀ (s t : ℝ) (R : Measure OuterTrial), baseExperiment p P s t R →
  ∃ (D : ℕ → Set OuterTrial) (l : ℕ → ℕ), (∀ k, MeasurableSet (D k)) ∧
    onSuccess R (⋃ k, D k)ᶜ = 0 ∧
    ∀ k, ((onSuccess R).restrict (D k)).map
        (fun x => (orderedPrefix x.full.1 (-(l k : ℝ)), x.observation)) ≪
      (canonicalStub p j.1 (-(l k : ℝ))).prod
        (((onSuccess R).restrict (D k)).map OuterTrial.observation)

/-! ### Measure facts -/

/-- An almost-everywhere fact about a joint law holds for almost every fibre. -/
theorem ae_fibres {ν : Measure (OuterObservation × DirectedPair)}
    {κ : OuterObservation → Measure DirectedPair} (hκ : Disint ν κ)
    {Q : OuterObservation × DirectedPair → Prop} (h : ∀ᵐ z ∂ν, Q z) :
    ∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ y ∂κ M, Q (M, y) := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hm : Measurable fun M : OuterObservation => (κ M).map (Prod.mk M) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply measurable_prodMk_left hA]
    have : ∀ M, IsProbabilityMeasure (κ M) := hκ.1
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) hA
  have h0 : ∫⁻ M, κ M (Prod.mk M ⁻¹' N) ∂ν.map Prod.fst = 0 := by
    have e : ν N = ∫⁻ M, κ M (Prod.mk M ⁻¹' N) ∂ν.map Prod.fst := by
      conv_lhs => rw [hκ.2.2]
      rw [Measure.bind_apply hN hm.aemeasurable]
      exact lintegral_congr fun M => Measure.map_apply measurable_prodMk_left hN
    rw [← e, hN0]
  have hmeas : Measurable fun M : OuterObservation => κ M (Prod.mk M ⁻¹' N) := by
    have : ∀ M, IsProbabilityMeasure (κ M) := hκ.1
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) hN
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 h0] with M hM
  rw [ae_iff]
  exact measure_mono_null (fun y hy => hsub hy) hM

/-! ### The selected transitions for almost every observation -/

section Sel
variable {p : PairParameters} (hp : p.good) (h791 : T791) (h801 : T801) (hGB : GoodBorelAE p)
  (hCB : CrossingBorel) (hGP : GaussianProb p)
  {ν : Measure (OuterObservation × DirectedPair)} (hD : DeepTrials p ν)
  {κ : OuterObservation → Measure DirectedPair} (hκ : Disint ν κ)
  {Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut} {cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut}
  (hΨ : ∀ s, Measurable (Ψ s)) (hcut : ∀ s, Measurable (cutAt s))
  (F : ∀ N : ℕ, Family p ν Ψ cutAt N)

include hp h791 h801 hGB hCB hGP hD hκ hΨ hcut F in
/-- The body of the selector, kept for almost every observation and one countable family of levels. -/
theorem selector_ae : ∃ s : ℕ → ℕ → ℝ, (∀ Z : ℕ, (Z : ℝ) ≤ s Z 0) ∧ (∀ Z n, 0 < s Z n) ∧
    ∀ᵐ M ∂ν.map Prod.fst, M.good ∧ M.matched p ∧
      ∀ Z, selectedTransitions p M (s Z) (fun n => cutKernel hκ hcut (s Z n) M) := by
  have hν : IsProbabilityMeasure ν := hD.1
  set m := ν.map Prod.fst with hmd
  have hZ := fun Z : ℕ => levels hp h791 h801 hGB hD (Z : ℝ) F
  choose s hmono htop hs0 hpos hsep using hZ
  let N : ℕ → ℕ → ℕ := fun Z n => ⌈s Z n⌉₊ + 1
  have hNgt : ∀ Z n, s Z n ≤ (N Z n : ℝ) := fun Z n => by
    have := Nat.le_ceil (s Z n)
    push_cast [N]; linarith
  have hsepN : ∀ Z n i, i ≤ n → ∀ᵐ x ∂(F (N Z n)).P, Sep p x.data (s Z i) := by
    intro Z n i hin
    filter_upwards [hsep Z i (N Z n), (F (N Z n)).facts] with x a b
    refine a ⟨hpos Z i, ?_⟩
    exact lt_of_le_of_lt (((hmono Z).monotone hin).trans (hNgt Z n)) b.2.2.2.2
  have hid : ∀ Z n i, i < n →
      (∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
        Good p J ∧ J.outer = M ∧ J.modulus = s Z n ∧ Sep p J (s Z i)) ∧
      ∀ᵐ M ∂m, cutKernel hκ hcut (s Z i) M =
        Measure.bind (cutKernel hκ hcut (s Z n) M) (fun I => selectedGrowth p I (s Z i)) :=
    fun Z n i hin => identity hp h791 hGB hCB hGP hD hκ hΨ hcut (F (N Z n)) (hpos Z i)
      (hmono Z hin) (hNgt Z n) (hsepN Z n n le_rfl) (hsepN Z n i hin.le)
  have hgood : ∀ Z n, ∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
      Good p J ∧ J.outer = M ∧ J.modulus = s Z n :=
    fun Z n => fibres hp h791 hGB hCB hGP hD hκ hΨ hcut (F (N Z n)) (hpos Z n) (hNgt Z n)
      (hsepN Z n n le_rfl)
  have hall : ∀ᵐ M ∂m, ∀ Z n, (∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
      Good p J ∧ J.outer = M ∧ J.modulus = s Z n) ∧
      ∀ i < n, (∀ᵐ J ∂cutKernel hκ hcut (s Z n) M, Sep p J (s Z i)) ∧
        cutKernel hκ hcut (s Z i) M =
          Measure.bind (cutKernel hκ hcut (s Z n) M) (fun I => selectedGrowth p I (s Z i)) := by
    refine ae_all_iff.2 fun Z => ae_all_iff.2 fun n => (hgood Z n).and ?_
    refine ae_all_iff.2 fun i => ?_
    by_cases hin : i < n
    · filter_upwards [(hid Z n i hin).1, (hid Z n i hin).2] with M a b _
      exact ⟨by filter_upwards [a] with J hJ using hJ.2.2.2, b⟩
    · exact Filter.Eventually.of_forall fun M h => absurd h hin
  refine ⟨s, hs0, hpos, ?_⟩
  filter_upwards [hall] with M hx
  have hMM : M.good ∧ M.matched p := by
    have := cutKernel_markov hκ hcut (s 0 0) (ν := ν)
    obtain ⟨J, hJ⟩ := (hx 0 0).1.exists
    exact ⟨hJ.2.1 ▸ hJ.1.1.1, hJ.2.1 ▸ hJ.1.2.2⟩
  refine ⟨hMM.1, hMM.2, fun Z => ⟨hmono Z, htop Z, fun n => ?_, fun i n hin => ((hx Z n).2 i hin).2⟩⟩
  have := cutKernel_markov hκ hcut (s Z n)
  refine ⟨inferInstance, ?_⟩
  have hsepall : ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M, ∀ i < n, Sep p J (s Z i) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hin : i < n
    · filter_upwards [((hx Z n).2 i hin).1] with J hJ _ using hJ
    · exact Filter.Eventually.of_forall fun J h => absurd h hin
  filter_upwards [(hx Z n).1, hsepall] with J a b
  refine ⟨a.1.1, a.1.2.1, a.2.1, a.2.2, sp_pos hp h791 a.1, fun i hin => ?_⟩
  have hmod : s Z i ∈ Ioo 0 J.modulus := ⟨hpos Z i, a.2.2 ▸ hmono Z hin⟩
  filter_upwards [grown_good hp h791 hGB hGP a.1 hmod (b i hin)] with J' hJ'
  exact ⟨hJ'.1.1, hJ'.1.2.1⟩

end Sel

/-! ### One observation -/

/-- For one observation: if the cuts of one level are read along the paths, the early stub of the
first path has a law dominated by the canonical law. -/
theorem one_observation (p : PairParameters) (hp : p.good) (h791 : T791) (h801 : T801) (h804 : T804)
    (h805 : T805M) (hGP : GaussianProb p) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (β : ℝ) (Φ : ℕ → Curve → ℝ) (hΦm : ∀ l, Measurable (Φ l))
    (hΦc : ∀ (l : ℕ) (c : ℝ), ∀ᵐ γ ∂canonicalStub p c (-(l : ℝ)), Φ l γ = c)
    (H : ℕ → Curve × ℝ → Curve) (hHm : ∀ l, Measurable (H l))
    (hH : ∀ (l : ℕ) (e : PlaneRay) (T : ℝ), (-(l : ℝ)) ≤ T → e.geometricTo T →
      e.prefixTo (-(l : ℝ)) = H l (e.prefixTo T, T))
    (s : ℕ → ℕ → ℝ) (hs0 : ∀ Z : ℕ, (Z : ℝ) ≤ s Z 0) (hspos : ∀ Z n, 0 < s Z n)
    (μ : ℕ → ℕ → Measure AnnularCut) (hsel : ∀ Z, selectedTransitions p M (s Z) (μ Z))
    (hΦμ : ∀ Z l : ℕ, ∀ᵐ J ∂μ Z 0, (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = β) :
    ∃ Z l₀ : ℕ, ∀ l ≥ l₀, (∀ᵐ J ∂μ Z 0, (-(l : ℝ)) ≤ J.time) ∧
      (μ Z 0).map (fun J => H l (J.stub, J.time)) ≪ canonicalStub p β (-(l : ℝ)) := by
  obtain ⟨s4, h4⟩ := h804 p M hp hM hm
  obtain ⟨⟨cr, s1, -, h1⟩, -⟩ := h801 p hp M hM hm
  obtain ⟨Z, hZ⟩ := exists_nat_ge (max s4 s1)
  have hs4 : s4 ≤ s Z 0 := (le_max_left _ _).trans (hZ.trans (hs0 Z))
  have hs1 : s1 ≤ s Z 0 := (le_max_right _ _).trans (hZ.trans (hs0 Z))
  obtain ⟨R, hR, ζ, ⟨hζfin, hζ⟩, -⟩ := h4 (s Z) (μ Z) hs4 (hsel Z)
  obtain ⟨L, hLm, hbind, hL⟩ := h805 p M hp hM hm (s Z) (μ Z) (hsel Z) R hR ζ hζ
  obtain ⟨hμp, hμae⟩ := (hsel Z).2.2.1 0
  set m0 := μ Z 0 with hm0
  -- the times of the cuts are bounded below
  set r : ℝ := Real.log ‖deriv (localCoord M.diskChart) 0‖ with hr
  obtain ⟨l1, hl1⟩ := exists_nat_ge (max 0 (s Z 0 + cr - r + 1))
  have htime : ∀ l ≥ l1, ∀ᵐ J ∂m0, (-(l : ℝ)) ≤ J.time := by
    intro l hl
    filter_upwards [hμae] with J hJ
    have hcl : (l1 : ℝ) ≤ l := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hbig : s Z 0 + cr - r + 1 ≤ l := (le_max_right _ _).trans (hl1.trans hcl)
    have hest := (h1 J hJ.1 hJ.2.2.1 (by rw [hJ.2.2.2.1]; exact hs1)).1
    have hrad : J.radius = ‖deriv (localCoord M.diskChart) 0‖ := by
      unfold AnnularCut.radius; rw [hJ.2.2.1]
    rw [hrad, ← hr, hJ.2.2.2.1] at hest
    by_contra hlt
    rw [not_le] at hlt
    have he : Real.exp J.time ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hcr : 0 ≤ cr := by
      by_contra hneg
      rw [not_le] at hneg
      have := (abs_nonneg _).trans hest
      exact absurd this (not_le.2 (mul_neg_of_neg_of_pos hneg (Real.exp_pos _)))
    have hce : cr * Real.exp J.time ≤ cr := by
      simpa using mul_le_mul_of_nonneg_left he hcr
    have := (abs_le.1 (hest.trans hce)).1
    linarith
  -- success probabilities
  have hsp01 : ∀ᵐ J ∂m0, J.successProbability p ≠ 0 ∧ J.successProbability p ≠ ⊤ ∧
      J.successProbability p ≤ 1 := by
    filter_upwards [hμae] with J hJ
    have := hGP J hJ.1
    have h1 : J.successProbability p ≤ 1 := by
      unfold AnnularCut.successProbability; exact prob_le_one
    exact ⟨hJ.2.2.2.2.1.ne', ne_top_of_le_ne_top ENNReal.one_ne_top h1, h1⟩
  have hspm : AEMeasurable (fun J : AnnularCut => J.successProbability p) m0 := by
    have hgm : AnnularCut.growthMeasurable p := by
      have : (ae m0).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero m0)
      obtain ⟨J, hJ⟩ := hμae.exists
      exact (h791 p J hp hJ.1 hJ.2.1 (hJ.2.2.1 ▸ hm)).2.2.2.2.2.2.1
    have hpair : Measurable fun J : AnnularCut => (J, s Z 0 / 2) := measurable_id.prodMk measurable_const
    have h := (hgm (m0.map (fun J => (J, s Z 0 / 2))) inferInstance ?_).2
    · exact h.comp_measurable hpair
    · refine (measurableEmbedding_prod_mk_right (s Z 0 / 2)).ae_map_iff.2 ?_
      have hZ0 : 0 < s Z 0 := hspos Z 0
      filter_upwards [hμae] with J hJ
      refine ⟨hJ.1, hJ.2.1, hJ.2.2.1 ▸ hm, show 0 < s Z 0 / 2 by linarith, ?_⟩
      show s Z 0 / 2 < J.modulus
      rw [hJ.2.2.2.1]; linarith
  obtain ⟨sp, hsp, hspe⟩ := hspm
  -- the marginal of the first cut
  have hpr : Measurable fun x : markedHistory M => x.1 0 := (measurable_pi_apply 0).comp measurable_fst
  have hRpr : R.map (fun x => x.1 0) = removeSelection p m0 := (hR.1 0).1
  have hrem : removeSelection p m0 ≪ m0 := withDensity_absolutelyContinuous _ _
  have hfsp : ∀ᵐ x ∂ R, (x.1 0).successProbability p = sp (x.1 0) ∧ sp (x.1 0) ≠ 0 ∧
      sp (x.1 0) ≤ 1 := by
    have h : ∀ᵐ J ∂ R.map (fun x => x.1 0), J.successProbability p = sp J ∧ sp J ≠ 0 ∧ sp J ≤ 1 := by
      rw [hRpr]
      refine hrem.ae_le ?_
      filter_upwards [hsp01, hspe] with J a b
      have b' : J.successProbability p = sp J := b
      exact ⟨b', by rw [← b']; exact a.1, by rw [← b']; exact a.2.2⟩
    exact ae_of_ae_map hpr.aemeasurable h
  set f : markedHistory M → ℝ≥0∞ := fun x => sp (x.1 0) with hf
  have hfm : Measurable f := hsp.comp hpr
  have hfe : (fun x : markedHistory M => (x.1 0).successProbability p) =ᵐ[R] f :=
    hfsp.mono fun x hx => hx.1
  set Dm := R.withDensity f with hDm
  have hDmap : Dm.map (fun x => x.1 0) = m0 := by
    rw [hDm, ← withDensity_congr_ae hfe]
    exact hR.2.2.2 0
  -- the statistic under the success weighted reference
  set l2 := l1 with hl2
  have hstat : ∀ᵐ x ∂ R, (∀ l ≥ l2, (-(l : ℝ)) ≤ (x.1 0).time ∧
      Φ l (H l ((x.1 0).stub, (x.1 0).time)) = β) ∧ (x.1 0).marked := by
    have hac : R ≪ Dm := withDensity_absolutelyContinuous' hfm.aemeasurable
      (hfsp.mono fun x hx => hx.2.1)
    refine hac.ae_le ?_
    have h : ∀ᵐ J ∂Dm.map (fun x => x.1 0), (∀ l ≥ l2, (-(l : ℝ)) ≤ J.time ∧
        Φ l (H l (J.stub, J.time)) = β) ∧ J.marked := by
      rw [hDmap]
      have hall : ∀ᵐ J ∂m0, ∀ l ≥ l2, (-(l : ℝ)) ≤ J.time ∧ Φ l (H l (J.stub, J.time)) = β := by
        refine ae_all_iff.2 fun l => ?_
        by_cases hl : l ≥ l2
        · filter_upwards [htime l hl, hΦμ Z l] with J a b _ using ⟨a, b a⟩
        · exact Eventually.of_forall fun J h => absurd h hl
      filter_upwards [hall, hμae] with J a b using ⟨a, b.1⟩
    exact ae_of_ae_map hpr.aemeasurable h
  have hR0ne : R ≠ 0 := by
    intro h0
    have : Dm = 0 := by rw [hDm, h0, withDensity_zero_left]
    rw [this, Measure.map_zero] at hDmap
    exact IsProbabilityMeasure.ne_zero m0 hDmap.symm
  -- the references
  have hbindae : ∀ {Q : markedHistory M → Prop}, (∀ᵐ x ∂ R, Q x) → ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, Q x := by
    intro Q hQ
    rw [hbind] at hQ
    exact Measure.ae_ae_of_ae_bind hLm hQ
  have hfec : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, (x.1 0).successProbability p = f x := hbindae hfe
  have hfc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, sp (x.1 0) ≠ 0 ∧ sp (x.1 0) ≤ 1 :=
    hbindae (hfsp.mono fun x hx => hx.2)
  -- one reference
  have hone : ∀ᵐ c ∂ζ, c = β ∧ ∃ t₀ : ℝ, ∀ t ≤ t₀,
      durableInitial p M c t (normalize ((L c).withDensity f)) := by
    filter_upwards [hL, hbindae hstat, hfec, hfc] with c hc hst he hsp1
    obtain ⟨hLp, -, -, t₀, ht⟩ := hc
    have hw : (L c).withDensity (fun x => (x.1 0).successProbability p) = (L c).withDensity f :=
      withDensity_congr_ae he
    have hdur : ∀ t ≤ t₀, durableInitial p M c t (normalize ((L c).withDensity f)) := fun t h => by
      rw [← hw]; exact (ht t h).2.1
    refine ⟨?_, t₀, hdur⟩
    obtain ⟨l, hl⟩ := exists_nat_ge (max (l2 : ℝ) (-t₀))
    have hll : l ≥ l2 := by exact_mod_cast (le_max_left _ _).trans hl
    have htl : (-(l : ℝ)) ≤ t₀ := by
      have := (le_max_right (l2 : ℝ) (-t₀)).trans hl
      linarith
    set Q := normalize ((L c).withDensity f) with hQ
    have hWQ : Q ≪ L c := by
      rw [hQ]; unfold normalize
      exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    have hQp : IsProbabilityMeasure Q := by
      have h0 : (L c).withDensity f univ ≠ 0 := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Ne,
          lintegral_eq_zero_iff hfm]
        intro h
        have : (ae (L c)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero (L c))
        obtain ⟨x, hx, hx'⟩ := (h.and hsp1).exists
        exact hx'.1 hx
      have h1 : (L c).withDensity f univ ≠ ⊤ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc ∫⁻ x, f x ∂L c ≤ ∫⁻ _, 1 ∂L c := lintegral_mono_ae (hsp1.mono fun x hx => hx.2)
          _ = 1 := by rw [lintegral_one, measure_univ]
      refine ⟨?_⟩
      rw [hQ]; unfold normalize
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]
    obtain ⟨hG, hdom⟩ := hdur _ htl
    have hGH : (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo (-(l : ℝ))) =ᵐ[Q]
        fun x => H l ((x.1 0).stub, (x.1 0).time) := by
      filter_upwards [hWQ.ae_le hst] with x hx
      obtain ⟨e, he, hstub, -⟩ := hx.2.2.2.2.2.2.2.2.1
      have hex : ∃ a : PlaneRay, a.geometricTo (x.1 0).time ∧ (x.1 0).stub = a.prefixTo (x.1 0).time :=
        ⟨e, he _, hstub⟩
      have hspec : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
          (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := Classical.epsilon_spec hex
      rw [hH l _ _ (hx.1 l hll).1 hspec.1, ← hspec.2]
    rw [Measure.map_congr hGH] at hdom
    have hHx : Measurable fun x : markedHistory M => H l ((x.1 0).stub, (x.1 0).time) :=
      (hHm l).comp ((cut_tuple.snd.fst.comp hpr).prodMk (cut_tuple.snd.snd.fst.comp hpr))
    have hc' : ∀ᵐ x ∂Q, Φ l (H l ((x.1 0).stub, (x.1 0).time)) = c := by
      have h : ∀ᵐ γ ∂Q.map (fun x => H l ((x.1 0).stub, (x.1 0).time)), Φ l γ = c :=
        hdom.ae_le (hΦc l c)
      exact ae_of_ae_map hHx.aemeasurable h
    have : (ae Q).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero Q)
    obtain ⟨x, hx1, hx2⟩ := (hc'.and (hWQ.ae_le hst)).exists
    exact hx1.symm.trans (hx2.1 l hll).2
  have hζ0 : ζ ≠ 0 := by
    intro h0
    apply hR0ne
    rw [hbind, h0, Measure.bind_zero_left]
  have : (ae ζ).NeBot := ae_neBot.2 hζ0
  have hβ : ∃ t₀ : ℝ, ∀ t ≤ t₀, durableInitial p M β t (normalize ((L β).withDensity f)) := by
    obtain ⟨c, hc⟩ := hone.exists
    exact hc.1 ▸ hc.2
  have hcβ : ∀ᵐ c ∂ζ, c = β := hone.mono fun c hc => hc.1
  have hζfinu : ζ univ ≠ ⊤ := by
    have h : ζ univ ≤ ζ (Icc (-(|β| + 1)) (|β| + 1)) := by
      refine measure_mono_ae (hcβ.mono fun c hc _ => ?_)
      rw [hc]
      exact ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩
    exact ne_top_of_le_ne_top (hζfin _).ne h
  have hRL : R = ζ univ • L β := by
    refine Measure.ext fun S hS => ?_
    conv_lhs => rw [hbind]
    rw [Measure.bind_apply hS hLm, Measure.smul_apply, smul_eq_mul, mul_comm, ← lintegral_const]
    exact lintegral_congr_ae (hcβ.mono fun c hc => by simp only [hc])
  have hDL : Dm = ζ univ • (L β).withDensity f := by
    rw [hDm, hRL, withDensity_smul_measure]
  have hLDm : (L β).withDensity f ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hDL
    rw [hDL, Measure.map_zero] at hDmap
    exact IsProbabilityMeasure.ne_zero m0 hDmap.symm
  have hfin : (L β).withDensity f univ ≠ ⊤ := by
    intro htop
    have h1 : Dm univ = m0 univ := by rw [← hDmap, Measure.map_apply hpr MeasurableSet.univ, preimage_univ]
    rw [hDL, Measure.smul_apply, smul_eq_mul, htop, ENNReal.mul_top (by
      intro h
      exact hζ0 (Measure.measure_univ_eq_zero.1 h))] at h1
    exact measure_ne_top m0 univ h1.symm
  obtain ⟨t₀, hdur⟩ := hβ
  obtain ⟨l3, hl3⟩ := exists_nat_ge (max (l2 : ℝ) (-t₀))
  refine ⟨Z, l3, fun l hl => ?_⟩
  have hll : l ≥ l2 := by
    have : (l2 : ℝ) ≤ l := ((le_max_left _ _).trans hl3).trans (by exact_mod_cast hl)
    exact_mod_cast this
  have htl : (-(l : ℝ)) ≤ t₀ := by
    have h1 := (le_max_right (l2 : ℝ) (-t₀)).trans hl3
    have h2 : (l3 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  refine ⟨htime l hll, ?_⟩
  set Q := normalize ((L β).withDensity f) with hQ
  have hHx : Measurable fun x : markedHistory M => H l ((x.1 0).stub, (x.1 0).time) :=
    (hHm l).comp ((cut_tuple.snd.fst.comp hpr).prodMk (cut_tuple.snd.snd.fst.comp hpr))
  have hHJ : Measurable fun J : AnnularCut => H l (J.stub, J.time) :=
    (hHm l).comp (cut_tuple.snd.fst.prodMk cut_tuple.snd.snd.fst)
  have hWQ : (L β).withDensity f ≪ Q := by
    rw [hQ]; unfold normalize
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hfin)
  have hDQ : Dm ≪ Q := by
    rw [hDL]; exact Measure.smul_absolutelyContinuous.trans hWQ
  have hQD : Q ≪ Dm := by
    rw [hQ, hDL]; unfold normalize
    refine Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_smul ?_)
    intro h
    exact hζ0 (Measure.measure_univ_eq_zero.1 h)
  obtain ⟨-, hdom⟩ := hdur _ htl
  have hGH : (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo (-(l : ℝ))) =ᵐ[Q]
      fun x => H l ((x.1 0).stub, (x.1 0).time) := by
    have hDR : Dm ≪ R := withDensity_absolutelyContinuous _ _
    filter_upwards [(hQD.trans hDR).ae_le hstat] with x hx
    obtain ⟨e, he, hstub, -⟩ := hx.2.2.2.2.2.2.2.2.1
    have hex : ∃ a : PlaneRay, a.geometricTo (x.1 0).time ∧ (x.1 0).stub = a.prefixTo (x.1 0).time :=
      ⟨e, he _, hstub⟩
    have hspec : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
        (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := Classical.epsilon_spec hex
    rw [hH l _ _ (hx.1 l hll).1 hspec.1, ← hspec.2]
  rw [Measure.map_congr hGH] at hdom
  have e : m0.map (fun J => H l (J.stub, J.time)) =
      Dm.map (fun x => H l ((x.1 0).stub, (x.1 0).time)) := by
    rw [← hDmap, Measure.map_map hHJ hpr]
    rfl
  rw [e]
  exact (hDQ.map hHx).trans hdom

/-! ### The root -/

theorem initial_root (h772 : T77_2) (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805M)
    (hRM : RetainedMeas) (hGB : ∀ p, p.good → GoodBorelAE p) (hGP : ∀ p, p.good → GaussianProb p)
    (hgb : ∀ p, p.good → GrowthAlong p) (hStat : StubStatistic) : InitialGivenObservation := by
  intro p hp j P hP s t R hbase
  have hR : OrderedResampling p P := hP.1
  have hPp : IsProbabilityMeasure P := hR.1
  obtain ⟨-, hfull, hok, hdeeper⟩ := hbase
  have hfm : Measurable (fun x : OuterTrial => x.full) := trial_tuple.snd.snd.snd.snd.fst
  have hom : Measurable (fun x : OuterTrial => x.observation) := trial_tuple.fst
  have hofm : Measurable (fun x : OuterTrial => (x.observation, x.full)) := hom.prodMk hfm
  have hRf : IsFiniteMeasure R := by
    have h1 : R.map OuterTrial.full univ = P.restrict {x | singleEnds x.1 s t} univ := by rw [hfull]
    rw [Measure.map_apply hfm MeasurableSet.univ, preimage_univ] at h1
    exact ⟨by rw [h1]; exact measure_lt_top _ _⟩
  by_cases hS0 : onSuccess R = 0
  · refine ⟨fun _ => univ, fun _ => 0, fun _ => MeasurableSet.univ, by rw [hS0]; rfl, fun k => ?_⟩
    rw [hS0, Measure.restrict_zero, Measure.map_zero]
    exact Measure.AbsolutelyContinuous.zero _
  set S := onSuccess R with hSdef
  have hSf : IsFiniteMeasure S := by rw [hSdef]; unfold onSuccess; infer_instance
  set ν := (normalize S).map (fun x => (x.observation, x.full)) with hνd
  have hSu : S univ ≠ 0 := fun h => hS0 (Measure.measure_univ_eq_zero.1 h)
  have hnS : IsProbabilityMeasure (normalize S) := by
    refine ⟨?_⟩
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hSu (measure_ne_top S univ)]
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hofm.aemeasurable).2 hnS
  have hD : DeepTrials p ν := by
    refine ⟨hν, fun L => ?_⟩
    obtain ⟨R', hR'f, hR'ok, hR'mod, hR'law⟩ := hdeeper L
    refine ⟨R', hR'f, hR'ok, hR'mod, ?_⟩
    have hu : (R'.restrict {x | x.test = true}) univ = S univ := by
      have := congrArg (fun m : Measure (OuterObservation × DirectedPair) => m univ) hR'law
      simpa only [Measure.map_apply hofm MeasurableSet.univ, preimage_univ, hSdef, onSuccess] using this
    rw [hνd]
    unfold normalize
    rw [Measure.map_smul, Measure.map_smul, hu, hR'law]
    · rfl
    all_goals exact hofm.aemeasurable
  -- countably many experiments over the same observations, and the cut maps for them
  choose T hTf hTok hTmod hTlaw using fun n : ℕ => hD.2 (n : ℝ)
  -- almost-everywhere facts about the paths
  have hνP : ν.map Prod.snd ≪ P := by
    have e : ν.map Prod.snd = (normalize S).map (fun x => x.full) := by
      rw [hνd, Measure.map_map measurable_snd hofm]
      rfl
    have h1 : normalize S ≪ R :=
      (show normalize S ≪ S by unfold normalize; exact Measure.smul_absolutelyContinuous).trans
        (Measure.absolutelyContinuous_of_le (show S ≤ R from Measure.restrict_le_self))
    rw [e]
    refine (h1.map hfm).trans ?_
    rw [hfull]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hνae : ∀ {Q : DirectedPair → Prop}, (∀ᵐ y ∂P, Q y) → ∀ᵐ z ∂ν, Q z.2 := fun h =>
    ae_of_ae_map measurable_snd.aemeasurable (hνP.ae_le h)
  have hgeo : ∀ᵐ y ∂P, stubGeometry y.1 := by
    have h : ∀ᵐ x ∂(if false = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
      (h772 p P hp hR false).1
    rw [if_neg Bool.false_ne_true] at h
    exact h.mono fun y h => h.1
  have hsg : ∀ n, ∀ᵐ x ∂T n, x.success → stubGeometry x.full.1 := by
    intro n
    have := hTf n
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    have h : ∀ᵐ z ∂ν, stubGeometry z.2.1 := hνae hgeo
    rw [← hlaw] at h
    have h' : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}), stubGeometry x.full.1 :=
      ae_of_ae_map hofm.aemeasurable h
    have hac : (T n).restrict {x | x.test = true} ≪ normalize ((T n).restrict {x | x.test = true}) := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    filter_upwards [(ae_restrict_iff' test_set).1 (hac.ae_le h'), (hTok n).2.1] with x hx ht hs
    exact hx (ht.2 hs)
  have hnrP : ∀ᵐ y ∂P, Lib.N15_3R.NoReturn y.1 := by
    refine hR.2.1.mono fun y hy t ht ht0 hrun => ?_
    rcases ht.2.lt_or_eq with h1 | h1
    · exact Set.disjoint_left.1 hy.1.2.2 (mem_image_of_mem _ ⟨ht0, h1⟩) (Or.inl hrun)
    · have hfin : y.1.run 1 = pole := hy.1.2.1
      rw [h1, hfin] at hrun
      exact OnePoint.infty_ne_coe 0 hrun
  have hnr : ∀ n, ∀ᵐ x ∂T n, x.success → Lib.N15_3R.NoReturn x.full.1 := by
    intro n
    have := hTf n
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    have h : ∀ᵐ z ∂ν, Lib.N15_3R.NoReturn z.2.1 := hνae hnrP
    rw [← hlaw] at h
    have h' : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}), Lib.N15_3R.NoReturn x.full.1 :=
      ae_of_ae_map hofm.aemeasurable h
    have hac : (T n).restrict {x | x.test = true} ≪ normalize ((T n).restrict {x | x.test = true}) := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    filter_upwards [(ae_restrict_iff' test_set).1 (hac.ae_le h'), (hTok n).2.1] with x hx ht hs
    exact hx (ht.2 hs)
  obtain ⟨Ψ, cutAt, hΨ, hcut, halong⟩ := hgb p hp T hTf hTok hsg hnr
  have F : ∀ N : ℕ, Family p ν Ψ cutAt N := fun N =>
    (family p hp h791 ν hν Ψ cutAt (N : ℝ) (T N) (hTf N) (hTok N) (hTmod N) (hTlaw N)
      (fun s => (halong s N).mono fun x h a b => (h a b).1)
      (fun s => (halong s N).mono fun x h a b => (h a b).2.1)).some
  -- the stubs at the integer levels
  have hΓ : ∀ l : ℕ, AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 (-(l : ℝ))) P := by
    intro l
    have h := (hRM p hp P hR (-(l : ℝ)) (-(l : ℝ)))
    exact measurable_fst.comp_aemeasurable h
  choose Γ hΓm hΓe using hΓ
  choose Φ hΦm hΦc hΦP using hStat p hp
  choose H hHm hH0 using fun l : ℕ => IGBlueprint.Lib.N81_2Fin.prefix_of_level (-(l : ℝ))
  have hH : ∀ (l : ℕ) (e : PlaneRay) (T : ℝ), (-(l : ℝ)) ≤ T → e.geometricTo T →
      e.prefixTo (-(l : ℝ)) = H l (e.prefixTo T, T) := fun l => hH0 l
  obtain ⟨κ, hκ⟩ := disint ν
  obtain ⟨sZ, hs0, hspos, hsel⟩ := selector_ae hp h791 h801 (hGB p hp)
    IGBlueprint.CrossBorel.crossingBorel (hGP p hp) hD hκ hΨ hcut F
  set m := ν.map Prod.fst with hmd
  -- the cuts are read along the paths
  have hread : ∀ Z l : ℕ, ∀ᵐ z ∂ν, (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time →
      Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time) := by
    intro Z l
    set n := ⌈sZ Z 0⌉₊ + 1 with hn
    have hlt : sZ Z 0 < (n : ℝ) := by
      have := Nat.le_ceil (sZ Z 0)
      rw [hn]; push_cast; linarith
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    have hQm : MeasurableSet {z : OuterObservation × DirectedPair |
        (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time →
          Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} := by
      have h1 : Measurable fun z => (cutAt (sZ Z 0) z).time := cut_tuple.snd.snd.fst.comp (hcut _)
      have h2 : Measurable fun z => (cutAt (sZ Z 0) z).stub := cut_tuple.snd.fst.comp (hcut _)
      have h3 : MeasurableSet {z : OuterObservation × DirectedPair |
          Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} :=
        measurableSet_eq_fun ((hΓm l).comp measurable_snd) ((hHm l).comp (h2.prodMk h1))
      have h4 : MeasurableSet {z : OuterObservation × DirectedPair |
          (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time} := measurableSet_le measurable_const h1
      have e : {z : OuterObservation × DirectedPair | (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time →
          Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} =
          {z | (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time}ᶜ ∪
            {z | Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} := by
        ext z; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [e]; exact h4.compl.union h3
    have hfacts : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}),
        stubGeometry x.full.1 ∧ Γ l x.full = orderedPrefix x.full.1 (-(l : ℝ)) := by
      have h : ∀ᵐ z ∂ν, stubGeometry z.2.1 ∧ Γ l z.2 = orderedPrefix z.2.1 (-(l : ℝ)) :=
        hνae (hgeo.and ((hΓe l).mono fun y h => h.symm))
      rw [← hlaw] at h
      exact ae_of_ae_map hofm.aemeasurable h
    have htrial : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}),
        (-(l : ℝ)) ≤ (cutAt (sZ Z 0) (x.observation, x.full)).time →
          Γ l x.full = H l ((cutAt (sZ Z 0) (x.observation, x.full)).stub,
            (cutAt (sZ Z 0) (x.observation, x.full)).time) := by
      have hac : normalize ((T n).restrict {x | x.test = true}) ≪ (T n).restrict {x | x.test = true} := by
        unfold normalize; exact Measure.smul_absolutelyContinuous
      have hsucc : ∀ᵐ x ∂T n, x.test = true → x.success := (hTok n).2.1.mono fun x h => h.1
      filter_upwards [hfacts, hac.ae_le (ae_restrict_mem test_set),
        hac.ae_le (ae_restrict_of_ae (halong (sZ Z 0) n)), hac.ae_le (ae_restrict_of_ae hsucc),
        hac.ae_le (ae_restrict_of_ae (hTmod n))] with x hx ht hal hsu hmod htime
      have hstub := (hal (hsu ht) ⟨hspos Z 0, hlt.trans (hmod ht)⟩).2.2 hx.1
      obtain ⟨-, hgen, -⟩ := hx.1
      rw [hx.2, hstub]
      exact hH l _ _ htime (hgen _)
    rw [← hlaw]
    exact (ae_map_iff hofm.aemeasurable hQm).2 htrial
  have hstatν : ∀ l : ℕ, ∀ᵐ z ∂ν, Φ l (Γ l z.2) = j.1 := fun l =>
    hνae (by
      filter_upwards [hΦP l j P hP, hΓe l] with y a b
      exact (congrArg (Φ l) b.symm).trans a)
  have hκread : ∀ᵐ M ∂m, ∀ Z l : ℕ, ∀ᵐ y ∂κ M, (-(l : ℝ)) ≤ (cutAt (sZ Z 0) (M, y)).time →
      Γ l y = H l ((cutAt (sZ Z 0) (M, y)).stub, (cutAt (sZ Z 0) (M, y)).time) :=
    ae_all_iff.2 fun Z => ae_all_iff.2 fun l => ae_fibres hκ (hread Z l)
  have hκstat : ∀ᵐ M ∂m, ∀ l : ℕ, ∀ᵐ y ∂κ M, Φ l (Γ l y) = j.1 :=
    ae_all_iff.2 fun l => ae_fibres hκ (hstatν l)
  -- the kernel of the stubs
  let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
  have hk : IsMarkovKernel k := ⟨hκ.1⟩
  have hfinc : ∀ l : ℕ, IsFiniteMeasure (canonicalStub p j.1 (-(l : ℝ))) := by
    intro l
    have hρ : -2 < p.ρ := by
      have hl : 0 < lam p.q := by
        have : 0 < p.q := hp.1.1
        have : 0 < Real.sqrt p.q := Real.sqrt_pos.2 this
        unfold lam InteractingSLE.sleLambda
        exact div_pos Real.pi_pos this
      have e : p.ρ = p.r/lam p.q - 2 := by
        unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
      have : 0 < p.r/lam p.q := div_pos (hp.2.1.trans hp.2.2) hl
      linarith
    have : IsProbabilityMeasure (wpLaw p.q p.ρ (-j.1/Real.sqrt p.q)) :=
      (Classical.epsilon_spec (IGBlueprint.Lib.N20_0.exists_planeLaw hp.1.1 hρ)).1
    unfold canonicalStub; infer_instance
  let E : ℕ → Set OuterObservation := fun l =>
    {M | (k.map (Γ l)) M ≪ (Kernel.const OuterObservation (canonicalStub p j.1 (-(l : ℝ)))) M}
  have hEm : ∀ l, MeasurableSet (E l) := by
    intro l
    have := hfinc l
    have : IsMarkovKernel (k.map (Γ l)) := Kernel.IsMarkovKernel.map k (hΓm l)
    exact Kernel.measurableSet_absolutelyContinuous _ _
  have hEmem : ∀ (l : ℕ) (M : OuterObservation),
      M ∈ E l ↔ (κ M).map (Γ l) ≪ canonicalStub p j.1 (-(l : ℝ)) := by
    intro l M
    show (k.map (Γ l)) M ≪ _ ↔ _
    rw [Kernel.map_apply _ (hΓm l), Kernel.const_apply]
    rfl
  have hcover : ∀ᵐ M ∂m, ∃ l : ℕ, M ∈ E l := by
    filter_upwards [hsel, hκread, hκstat] with M hsM hrM hstM
    have : IsProbabilityMeasure (κ M) := hκ.1 M
    have hcm : ∀ Z, Measurable fun y : DirectedPair => cutAt (sZ Z 0) (M, y) := fun Z =>
      (hcut _).comp measurable_prodMk_left
    have hHJ : ∀ l : ℕ, Measurable fun J : AnnularCut => H l (J.stub, J.time) := fun l =>
      (hHm l).comp (cut_tuple.snd.fst.prodMk cut_tuple.snd.snd.fst)
    have hΦμ : ∀ Z l : ℕ, ∀ᵐ J ∂cutKernel hκ hcut (sZ Z 0) M,
        (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = j.1 := by
      intro Z l
      have hQm : MeasurableSet {J : AnnularCut |
          (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = j.1} := by
        have h1 : MeasurableSet {J : AnnularCut | (-(l : ℝ)) ≤ J.time} :=
          measurableSet_le measurable_const cut_tuple.snd.snd.fst
        have h2 : MeasurableSet {J : AnnularCut | Φ l (H l (J.stub, J.time)) = j.1} :=
          ((hΦm l).comp (hHJ l)) (measurableSet_singleton j.1)
        have e : {J : AnnularCut | (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = j.1} =
            {J | (-(l : ℝ)) ≤ J.time}ᶜ ∪ {J | Φ l (H l (J.stub, J.time)) = j.1} := by
          ext J; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
        rw [e]; exact h1.compl.union h2
      refine (ae_map_iff (hcm Z).aemeasurable hQm).2 ?_
      filter_upwards [hrM Z l, hstM l] with y a b htime
      rw [← a htime]; exact b
    obtain ⟨Z, l₀, h⟩ := one_observation p hp h791 h801 h804 h805 (hGP p hp) M hsM.1 hsM.2.1 j.1 Φ hΦm
      (fun l c => hΦc l c) H hHm hH sZ hs0 hspos (fun Z n => cutKernel hκ hcut (sZ Z n) M) hsM.2.2 hΦμ
    refine ⟨l₀, (hEmem l₀ M).2 ?_⟩
    obtain ⟨htime, hdom⟩ := h l₀ le_rfl
    have htime' : ∀ᵐ y ∂κ M, (-(l₀ : ℝ)) ≤ (cutAt (sZ Z 0) (M, y)).time :=
      ae_of_ae_map (hcm Z).aemeasurable htime
    have e : (κ M).map (Γ l₀) =
        (cutKernel hκ hcut (sZ Z 0) M).map (fun J => H l₀ (J.stub, J.time)) := by
      show _ = ((κ M).map (fun y => cutAt (sZ Z 0) (M, y))).map _
      rw [Measure.map_map (hHJ l₀) (hcm Z)]
      refine Measure.map_congr ?_
      filter_upwards [hrM Z l₀, htime'] with y a b using a b
    rw [e]; exact hdom
  -- assembly
  have hSmap : ∀ᵐ x ∂S, ∃ l, x.observation ∈ E l := by
    have hac : S ≪ normalize S := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top S univ))
    refine hac.ae_le ?_
    have e : m = (normalize S).map (fun x => x.observation) := by
      rw [hmd, hνd, Measure.map_map measurable_fst hofm]
      rfl
    rw [e] at hcover
    exact ae_of_ae_map hom.aemeasurable hcover
  refine ⟨fun l => {x | x.observation ∈ E l}, fun l => l, fun l => hom (hEm l), ?_, fun l => ?_⟩
  · refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hSmap)
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq] at hx ⊢
    exact hx
  set Sl := S.restrict {x | x.observation ∈ E l} with hSl
  have hSlS : Sl ≪ S := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hSn : S ≪ normalize S := by
    unfold normalize
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top S univ))
  have hΓS : ∀ᵐ x ∂Sl, orderedPrefix x.full.1 (-(l : ℝ)) = Γ l x.full := by
    refine (hSlS.trans hSn).ae_le ?_
    have h : ∀ᵐ z ∂ν, orderedPrefix z.2.1 (-(l : ℝ)) = Γ l z.2 := hνae (hΓe l)
    rw [hνd] at h
    exact ae_of_ae_map hofm.aemeasurable h
  have hpair : Measurable fun x : OuterTrial => (Γ l x.full, x.observation) :=
    ((hΓm l).comp hfm).prodMk hom
  have hcongr : Sl.map (fun x => (orderedPrefix x.full.1 (-(l : ℝ)), x.observation)) =
      Sl.map (fun x => (Γ l x.full, x.observation)) :=
    Measure.map_congr (hΓS.mono fun x h => by simp only [h])
  show Sl.map _ ≪ (canonicalStub p j.1 (-(l : ℝ))).prod (Sl.map OuterTrial.observation)
  rw [hcongr]
  have := hfinc l
  have hSlf : IsFiniteMeasure Sl := by rw [hSl]; infer_instance
  refine Measure.AbsolutelyContinuous.mk fun T hT h0 => ?_
  set β := Sl.map OuterTrial.observation with hβ
  rw [Measure.prod_apply_symm hT, lintegral_eq_zero_iff (measurable_measure_prodMk_right hT)] at h0
  set B : Set OuterObservation := {M | canonicalStub p j.1 (-(l : ℝ)) ((fun γ => (γ, M)) ⁻¹' T) ≠ 0}
    with hB
  have hBm : MeasurableSet B := (measurable_measure_prodMk_right hT) (measurableSet_singleton 0).compl
  have hBβ : β B = 0 := ae_iff.1 h0
  have hSB : Sl {x | x.observation ∈ B} = 0 := by
    rw [hβ, Measure.map_apply hom hBm] at hBβ
    exact hBβ
  rw [Measure.map_apply hpair hT]
  have hgood : ∀ᵐ x ∂Sl, x.observation ∈ E l ∧ x.observation ∉ B :=
    (ae_restrict_mem (hom (hEm l))).and (measure_eq_zero_iff_ae_notMem.1 hSB)
  -- on the good observations the sections are null for the stub law
  have hZm : MeasurableSet {z : OuterObservation × DirectedPair |
      z.1 ∈ E l ∧ z.1 ∉ B → (Γ l z.2, z.1) ∉ T} := by
    have h1 : MeasurableSet {z : OuterObservation × DirectedPair | z.1 ∈ E l ∧ z.1 ∉ B} :=
      (measurable_fst (hEm l)).inter (measurable_fst hBm).compl
    have h2 : MeasurableSet {z : OuterObservation × DirectedPair | (Γ l z.2, z.1) ∈ T} :=
      (((hΓm l).comp measurable_snd).prodMk measurable_fst) hT
    have e : {z : OuterObservation × DirectedPair | z.1 ∈ E l ∧ z.1 ∉ B → (Γ l z.2, z.1) ∉ T} =
        {z | z.1 ∈ E l ∧ z.1 ∉ B}ᶜ ∪ {z | (Γ l z.2, z.1) ∈ T}ᶜ := by
      ext z; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]; exact h1.compl.union h2.compl
  have hZν : ∀ᵐ z ∂ν, z.1 ∈ E l ∧ z.1 ∉ B → (Γ l z.2, z.1) ∉ T := by
    have hm' : Measurable fun M : OuterObservation => (κ M).map (Prod.mk M) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [Measure.map_apply measurable_prodMk_left hA]
      exact Kernel.measurable_kernel_prodMk_left (κ := k) hA
    rw [ae_iff]
    conv_lhs => rw [hκ.2.2]
    have hZc := hZm.compl
    rw [compl_setOf] at hZc
    rw [Measure.bind_apply hZc hm'.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun M => ?_)
    show (κ M).map (Prod.mk M) _ = 0
    rw [Measure.map_apply measurable_prodMk_left hZc]
    by_cases hM : M ∈ E l ∧ M ∉ B
    · have h1 : canonicalStub p j.1 (-(l : ℝ)) ((fun γ => (γ, M)) ⁻¹' T) = 0 := by
        by_contra h; exact hM.2 h
      have h2 := (hEmem l M).1 hM.1 h1
      rw [Measure.map_apply (hΓm l) (measurable_prodMk_right hT)] at h2
      refine measure_mono_null (fun y hy => ?_) h2
      simp only [mem_preimage, mem_setOf_eq, Classical.not_imp, not_not] at hy
      exact hy.2
    · refine measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty
      simp only [mem_preimage, mem_setOf_eq, Classical.not_imp, not_not] at hy
      exact (hM hy.1).elim
  have hZx : ∀ᵐ x ∂Sl, x.observation ∈ E l ∧ x.observation ∉ B → (Γ l x.full, x.observation) ∉ T := by
    refine (hSlS.trans hSn).ae_le ?_
    rw [hνd] at hZν
    exact ae_of_ae_map hofm.aemeasurable hZν
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hgood, hZx] with x a b
  exact b a


end IGBlueprint.Root812I
