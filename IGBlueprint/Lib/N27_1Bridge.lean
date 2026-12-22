import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N27_1Levy
import IGBlueprint.Lib.N20_0Given

/-! Node 27.1 (board draft, igc-c2): the bridge from the (L1′) event inequality to the
good-receiver clause of `TrialBound`.

Take the kernel `K` of the rays given the field (Markov version, independent coordinates). Put
`Good g := {r | ∑ₙ K g {(r, w (jf r n)) ∈ A n} = ∞}`, so that the divergence clause of `TrialBound`
holds by definition. Then the a.s. clause `γ 0 ∈ Good (field)` follows from:
for a filtration `ℱ` of finite information about (field, receiver), every `S ∈ ℱ n` satisfies
`P(S ∩ trial m) ≥ c P(S)` eventually in `m`.
Proof: `setLIntegral_trial_eq` turns the event inequality into the conditional mean bound, and the
Lévy 0–1 step `ae_tsum_eq_top_of_lower` finishes. The measurability clauses of `TrialBound` for this
`Good` are proved here too. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Evaluation of a sequence at a measurably chosen index is measurable. -/
theorem measurable_eval_index {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {j : Z → ℕ}
    (hj : Measurable j) : Measurable fun q : Z × (ℕ → Y) => q.2 (j q.1) := by
  have h : Measurable fun p : ℕ × (ℕ → Y) => p.2 p.1 :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply k
  exact h.comp ((hj.comp measurable_fst).prodMk measurable_snd)

/-- The conditional success probability of trial `n` is jointly measurable in (field, receiver). -/
theorem measurable_trialProb {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) (n : ℕ) :
    Measurable fun q : G × Y => K q.1 {w | (q.2, w (jf q.2 n)) ∈ A n} := by
  have ht : MeasurableSet {p : (G × Y) × (ℕ → Y) | (p.1.2, p.2 (jf p.1.2 n)) ∈ A n} :=
    ((measurable_snd.comp measurable_fst).prodMk
      (measurable_eval_index ((hjf n).comp measurable_snd))) (hA n)
  exact Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst) ht

/-- The canonical good set: receivers along which the conditional trial probabilities diverge. -/
def goodSet {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y] (K : Kernel G (ℕ → Y))
    (jf : Y → ℕ → ℕ) (A : ℕ → Set (Y × Y)) (g : G) : Set Y :=
  {r | ∑' n, K g {w | (r, w (jf r n)) ∈ A n} = ∞}

theorem measurableSet_goodSet {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ}
    (hjf : ∀ n, Measurable fun r => jf r n) {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n))
    (g : G) : MeasurableSet (goodSet K jf A g) :=
  (Measurable.ennreal_tsum fun n =>
    (measurable_trialProb K hjf hA n).comp (measurable_prodMk_left (x := g)))
    (measurableSet_singleton ∞)

/-- The joint event of `TrialBound` is measurable for the canonical good set. -/
theorem measurableSet_goodEvent {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ}
    (hjf : ∀ n, Measurable fun r => jf r n) {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) :
    MeasurableSet {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1 →
      ∃ᶠ n in atTop, (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} := by
  have h0 : Measurable fun p : G × (ℕ → Y) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
  have hgood : MeasurableSet {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1} :=
    (Measurable.ennreal_tsum fun n =>
      (measurable_trialProb K hjf hA n).comp (measurable_fst.prodMk h0)) (measurableSet_singleton ∞)
  have hB : ∀ n, MeasurableSet {p : G × (ℕ → Y) | (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} := fun n =>
    (h0.prodMk ((measurable_eval_index (Z := G × (ℕ → Y)) ((hjf n).comp h0)).comp
      (measurable_id.prodMk measurable_snd))) (hA n)
  have e : {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1 →
      ∃ᶠ n in atTop, (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} =
      {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1}ᶜ ∪
        limsup (fun n => {p : G × (ℕ → Y) | (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n}) atTop := by
    ext p
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, Filter.mem_limsup_iff_frequently_mem]
    tauto
  rw [e]
  exact hgood.compl.union (MeasurableSet.measurableSet_limsup hB)

/-- Set integral of one conditional trial probability over a finite-information event of
(field, receiver): it is the joint probability of the event and the realized success. -/
theorem setLIntegral_trialProb_eq {Ω G Y : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K] (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n) (hj0 : ∀ r n, jf r n ≠ 0)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) {T : Set (G × Y)} (hT : MeasurableSet T)
    (m : ℕ) :
    ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T, K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} ∂P =
      P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m}) := by
  have hE : MeasurableSet {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m} :=
    (measurable_fst.prodMk (measurable_eval_index
      ((measurable_from_nat (f := fun k : ℕ => k - 1)).comp (hjf m)))) (hA m)
  have h := setLIntegral_trial_eq hG.1 hG.2.1 hG hind hT hE
  have hsub : ∀ r, jf r m - 1 + 1 = jf r m := fun r =>
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hj0 r m))
  have e1 : ∀ ω, {w : ℕ → Y | (Γ ω 0, fun n => w (n + 1)) ∈
      {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} =
      {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} := by
    intro ω
    ext w
    simp only [mem_setOf_eq, hsub]
  have e2 : {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈
      {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} =
      (fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m} := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, hsub]
  calc ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T, K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} ∂P
      = ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T, K (F ω) {w : ℕ → Y | (Γ ω 0, fun n => w (n + 1)) ∈
          {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} ∂P :=
        lintegral_congr fun ω => by rw [e1 ω]
    _ = P {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈
          {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} := h
    _ = P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m}) := by
        rw [e2]

/-- Lower bound of a set integral for the function that is `f` on `H` and `1` off `H`. -/
theorem le_setLIntegral_ite {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H S : Set Ω}
    (hH : MeasurableSet H) (hS : MeasurableSet S) {f : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (h : c * P (S ∩ H) ≤ ∫⁻ ω in S ∩ H, f ω ∂P) :
    min c 1 * P S ≤ ∫⁻ ω in S, (if ω ∈ H then f ω else 1) ∂P := by
  calc min c 1 * P S = min c 1 * P (S ∩ H) + min c 1 * P (S \ H) := by
        rw [← mul_add, measure_inter_add_sdiff _ hH]
    _ ≤ c * P (S ∩ H) + P (S \ H) :=
        add_le_add (by gcongr; exact min_le_left _ _)
          (mul_le_of_le_one_left zero_le (min_le_right _ _))
    _ ≤ ∫⁻ ω in S ∩ H, f ω ∂P + ∫⁻ ω in S \ H, 1 ∂P := by
        rw [setLIntegral_one]
        gcongr
    _ = ∫⁻ ω in S ∩ H, (if ω ∈ H then f ω else 1) ∂P +
          ∫⁻ ω in S \ H, (if ω ∈ H then f ω else 1) ∂P := by
        congr 1
        · exact setLIntegral_congr_fun (hS.inter hH) fun ω hω => (if_pos hω.2).symm
        · exact setLIntegral_congr_fun (hS.diff hH) fun ω hω => (if_neg hω.2).symm
    _ = ∫⁻ ω in S, (if ω ∈ H then f ω else 1) ∂P := lintegral_inter_add_sdiff _ _ hH

/-- **The bridge.** Let `H0` be a Borel set of receivers whose event is part of the initial
finite information `ℱ 0`. Suppose the (L1′) event inequality holds on `H0`: for every `S ∈ ℱ n`,
eventually in `m`, `c P(S ∩ H0) ≤ P(S ∩ H0 ∩ trial m)`. Then almost surely a receiver in `H0` lies in
the canonical good set. Restricting to `H0` is necessary: off the trial geometry (for example a
receiver that does not approach), successes may have probability zero.
Proof: apply the Lévy step to `p' = p` on `H0` and `1` off `H0`. -/
theorem ae_mem_goodSet {Ω G Y : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K] (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n) (hj0 : ∀ r n, jf r n ≠ 0)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) (ℱ : Filtration ℕ m0)
    (hle : ∀ n, ℱ n ≤ MeasurableSpace.comap (fun ω => (F ω, Γ ω 0)) inferInstance)
    (hpm : ∀ n, Measurable[⨆ i, ℱ i] fun ω => K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n})
    {H0 : Set Y} (hH0m : MeasurableSet H0) (hH0 : MeasurableSet[ℱ 0] {ω | Γ ω 0 ∈ H0})
    {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hL : ∀ n S, MeasurableSet[ℱ n] S → ∀ᶠ m in atTop,
      c * P (S ∩ {ω | Γ ω 0 ∈ H0}) ≤
        P (S ∩ {ω | Γ ω 0 ∈ H0} ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m})) :
    ∀ᵐ ω ∂P, Γ ω 0 ∈ H0 → Γ ω 0 ∈ goodSet K jf A (F ω) := by
  have hHsup : MeasurableSet[⨆ i, ℱ i] {ω | Γ ω 0 ∈ H0} :=
    le_iSup (fun i => ℱ i) 0 _ hH0
  have hHm : MeasurableSet {ω | Γ ω 0 ∈ H0} := ℱ.le 0 _ hH0
  have hp'm : ∀ m, Measurable[⨆ i, ℱ i] fun ω =>
      if ω ∈ {ω | Γ ω 0 ∈ H0} then K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} else 1 :=
    fun m => Measurable.ite hHsup (hpm m) measurable_const
  have hp'1 : ∀ m ω, (if ω ∈ {ω | Γ ω 0 ∈ H0} then
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} else 1) ≤ 1 := by
    intro m ω
    split_ifs
    · exact prob_le_one
    · exact le_rfl
  have hc'0 : min c 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hc0) one_pos).ne'
  have hmain := ae_tsum_eq_top_of_lower ℱ hp'm hp'1 hc'0 fun n S hS => by
    filter_upwards [hL n S hS] with m hm
    have hSm : MeasurableSet S := ℱ.le n S hS
    obtain ⟨T, hT, rfl⟩ := (MeasurableSpace.measurableSet_comap).1 (hle n S hS)
    have hT' : MeasurableSet (T ∩ {q : G × Y | q.2 ∈ H0}) := hT.inter (measurable_snd hH0m)
    have hI := setLIntegral_trialProb_eq hG hind hjf hj0 hA hT' m
    refine le_setLIntegral_ite (P := P) (c := c)
      (f := fun ω => K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m}) hHm hSm ?_
    calc c * P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | Γ ω 0 ∈ H0})
        ≤ P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | Γ ω 0 ∈ H0} ∩
            {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m}) := hm
      _ = ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | Γ ω 0 ∈ H0},
            K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} ∂P := hI.symm
  filter_upwards [hmain] with ω hω hω0
  have e : ∀ m, (if ω ∈ {ω | Γ ω 0 ∈ H0} then
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} else 1) =
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} := fun m => if_pos hω0
  show ∑' m, K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} = ∞
  rw [← tsum_congr e]
  exact hω

/-- The finite-information filtration generated by an increasing family of readings `W n`. -/
def comapFiltration {Ω β : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace β] (W : ℕ → Ω → β)
    (hW : ∀ n, Measurable (W n))
    (hmono : ∀ n, MeasurableSpace.comap (W n) inferInstance ≤
      MeasurableSpace.comap (W (n + 1)) inferInstance) : Filtration ℕ m0 :=
  ⟨fun n => MeasurableSpace.comap (W n) inferInstance, monotone_nat_of_le_succ hmono,
    fun n => (hW n).comap_le⟩

/-- `hle` of `EventLower`: each reading factors measurably through (field, receiver). -/
theorem comap_le_of_factor {Ω β Z : Type} [MeasurableSpace β] [MeasurableSpace Z] {W : Ω → β}
    {Φ : Ω → Z} {g : Z → β} (hg : Measurable g) (hW : W = g ∘ Φ) :
    MeasurableSpace.comap W inferInstance ≤ MeasurableSpace.comap Φ inferInstance := by
  rw [hW, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- `hpm` of `EventLower`: if the finite information generates (field, receiver), the trial
probabilities are measurable for the limit σ-algebra. -/
theorem measurable_trialProb_iSup {Ω G Y : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace G]
    [MeasurableSpace Y] (ℱ : Filtration ℕ m0) {F : Ω → G} {Γ : Ω → ℕ → Y}
    (hgen : MeasurableSpace.comap (fun ω => (F ω, Γ ω 0)) inferInstance ≤ ⨆ i, ℱ i)
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ}
    (hjf : ∀ n, Measurable fun r => jf r n) {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n))
    (n : ℕ) : Measurable[⨆ i, ℱ i] fun ω => K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n} :=
  (measurable_trialProb K hjf hA n).comp (Measurable.of_comap_le hgen)

/-- The kernel input of `EventLower` comes from `IndependentOver` (part of `OrdinaryFamily`):
take a Markov version of its kernel. It agrees a.e., so it is still a Given kernel with independent
coordinates. -/
theorem exists_markov_of_independentOver {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} (hI : IndependentOver P F Γ) :
    ∃ K : Kernel G (ℕ → Y), IsMarkovKernel K ∧ Given P F Γ K ∧
      ∀ᵐ g ∂P.map F, iIndepFun (fun i (w : ℕ → Y) => w i) (K g) := by
  obtain ⟨K₀, hG, hind⟩ := hI
  obtain ⟨κ, hκ, hκK, -⟩ := N1_1.map_pair_eq_compProd hG
  refine ⟨κ, hκ, N20_0.given_kernel_congr hG (hκK.mono fun g hg => hg.symm), ?_⟩
  filter_upwards [hind, hκK] with g hg hgK
  rw [hgK]
  exact hg

/-- **The per-ball interface reduced to (L1′).** Compared with `TrialBound`:
- the good set is the canonical `goodSet` and is no longer data;
- the divergence and measurability clauses are gone;
- the a.s. good-receiver clause is replaced by the event inequality (L1′) on a filtration `ℱ` of
  finite information about (field, receiver), restricted to a Borel set `H0` of good-geometry
  receivers that contains the receiver a.s. under the trial hypotheses.
What remains: the success sub-events `A n` (S-c), the labels `jf` (S-d), `H0` and (L1′). -/
def EventLower (k : ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∃ (K : Kernel (Fld b.U) (ℕ → Ray)) (jf : Ray → ℕ → ℕ) (A : ℕ → Set (Ray × Ray))
        (ℱ : Filtration ℕ mΩ) (H0 : Set Ray) (c : ℝ≥0∞),
        IsMarkovKernel K ∧ Given P h γ K ∧
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ n, MeasurableSet (A n)) ∧
        (∀ n, ℱ n ≤ MeasurableSpace.comap (fun x => (h x, γ x 0)) inferInstance) ∧
        (∀ n, Measurable[⨆ i, ℱ i] fun x => K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n}) ∧
        MeasurableSet H0 ∧ MeasurableSet[ℱ 0] {x | γ x 0 ∈ H0} ∧ c ≠ 0 ∧
        (∀ n S, MeasurableSet[ℱ n] S → ∀ᶠ m in atTop,
          c * P (S ∩ {x | γ x 0 ∈ H0}) ≤
            P (S ∩ {x | γ x 0 ∈ H0} ∩ {x | (γ x 0, γ x (jf (γ x 0) m)) ∈ A m})) ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          γ x 0 ∈ H0 ∧ ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

theorem trialBound_of_eventLower {k : ℝ} (hL : EventLower k) : TrialBound k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, ℱ, H0, c, hK, hG, hindep, hjm, hj0, hjinj, hA, hle, hpm, hH0m, hH0, hc0, hlow,
    hsucc⟩ :=
    hL b P z θ h γ hfam T s i e hind hrec j
  haveI := hK
  have hgood : ∀ᵐ x ∂P, γ x 0 ∈ H0 → γ x 0 ∈ goodSet K jf A (h x) := by
    rcases isEmpty_or_nonempty Ω with hΩ | hΩne
    · exact Eventually.of_forall fun x => isEmptyElim x
    obtain ⟨x₀⟩ := hΩne
    haveI : Nonempty Ray := ⟨γ x₀ 0⟩
    haveI : IsProbabilityMeasure P := hfam.2.2.1
    exact ae_mem_goodSet hG hindep hjm hj0 hA ℱ hle hpm hH0m hH0 hc0 hlow
  refine ⟨K, jf, goodSet K jf A, A, hG, hindep, hjm, hj0, hjinj,
    measurableSet_goodSet K hjm hA, hA, measurableSet_goodEvent K hjm hA, ?_,
    Eventually.of_forall fun g r hr => hr⟩
  filter_upwards [hgood, hsucc] with x hx hs h1 h2 h3 h4 h5 h6
  obtain ⟨hx0, hsel⟩ := hs h1 h2 h3 h4 h5 h6
  exact ⟨hx hx0, hsel⟩

theorem shrinkingTrials_of_eventLower {k : ℝ} (hL : EventLower k) : ShrinkingTrials k :=
  shrinkingTrials_of_trialBound (trialBound_of_eventLower hL)

end IGBlueprint.Lib.N27_1
