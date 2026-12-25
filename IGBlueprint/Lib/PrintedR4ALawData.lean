import IGBlueprint.Lib.PrintedR4ADriveStmt
import InteractingSLE.Spec.Sec2.Assembly3Entr
import InteractingSLE.Spec.Sec2.Assembly2Entr
import InteractingSLE.Spec.Sec2.Assembly2Life
import InteractingSLE.Spec.Exist.StagedLaw2Flow
import InteractingSLE.Spec.Ito.Loewner

/-!
# The data of a killed evolution and what can be read from it

The data of an evolution at countably many times has a law fixed by uniqueness in law. From the
data alone one reads the time at which the flow of a point `z` first comes within `1/k` of the
real line, the noise at dyadic times and the integral of the square of the drift.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull fwdMap IsForwardSol)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.DriveLaw

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2

variable {nL nR m : ℕ}

/-- Driving value and force points. -/
abbrev St (nL nR : ℕ) := ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)

/-- The index set: all dyadic times and `m` further times. -/
abbrev Idx (m : ℕ) := (ℕ × ℕ) ⊕ Fin m

def tm (ts : Fin m → ℝ≥0) : Idx m → ℝ≥0 := Sum.elim (fun q => dyad q.1 q.2) ts

abbrev Data (nL nR m : ℕ) := Idx m → St nL nR ⊕ Unit

/-- The values at the times `tm ts i` of a path killed at `life`. -/
def kd (ts : Fin m → ℝ≥0) (S : ℝ≥0 → St nL nR) (life : ℝ≥0∞) : Data nL nR m :=
  fun i => if (tm ts i : ℝ≥0∞) < life then .inl (S (tm ts i)) else .inr ()

theorem measurable_kd {Ω : Type*} [MeasurableSpace Ω] (ts : Fin m → ℝ≥0) {S : ℝ≥0 → Ω → St nL nR}
    {ζ : Ω → ℝ≥0∞} (h : ∀ (r : ℝ≥0) (A : Set (St nL nR)), MeasurableSet A →
      MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω ∧ S r ω ∈ A}) :
    Measurable fun ω => kd ts (fun t => S t ω) (ζ ω) := by
  refine Measurable.of_eval fun i => ?_
  intro A hA
  have hlt : MeasurableSet {ω | (tm ts i : ℝ≥0∞) < ζ ω} := by
    simpa using h (tm ts i) univ MeasurableSet.univ
  have e : (fun ω => kd ts (fun t => S t ω) (ζ ω) i) ⁻¹' A =
      {ω | (tm ts i : ℝ≥0∞) < ζ ω ∧ S (tm ts i) ω ∈ Sum.inl ⁻¹' A} ∪
        ({ω | (tm ts i : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (Sum.inr () : St nL nR ⊕ Unit) ∈ A}) := by
    ext ω
    by_cases hω : (tm ts i : ℝ≥0∞) < ζ ω <;> simp [kd, hω]
  rw [e]
  exact (h _ _ (measurable_inl hA)).union (hlt.compl.inter (MeasurableSet.const _))

/-! ### The law of the data -/

/-- Cylinders which only ask for values of the living path. -/
def cyl (nL nR m : ℕ) : Set (Set (Data nL nR m)) :=
  {C | ∃ (J : Finset (Idx m)) (A : Idx m → Set (St nL nR)), (∀ i, MeasurableSet (A i)) ∧
    C = {d | ∀ i ∈ J, d i ∈ Sum.inl '' A i}}

theorem isPiSystem_cyl : IsPiSystem (cyl nL nR m) := by
  rintro _ ⟨J, A, hA, rfl⟩ _ ⟨J', A', hA', rfl⟩ -
  refine ⟨J ∪ J', fun i => (if i ∈ J then A i else univ) ∩ (if i ∈ J' then A' i else univ),
    fun i => ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · split_ifs; exacts [hA i, MeasurableSet.univ]
    · split_ifs; exacts [hA' i, MeasurableSet.univ]
  ext d
  simp only [mem_inter_iff, mem_setOf_eq, Finset.mem_union, image_inter Sum.inl_injective]
  constructor
  · rintro ⟨h, h'⟩ i hi
    have hinl : d i ∈ Sum.inl '' (univ : Set (St nL nR)) := by
      rcases hi with hi | hi
      · exact image_mono (subset_univ _) (h i hi)
      · exact image_mono (subset_univ _) (h' i hi)
    constructor
    · split_ifs with hJ; exacts [h i hJ, hinl]
    · split_ifs with hJ; exacts [h' i hJ, hinl]
  · intro h
    constructor
    · intro i hi
      have := (h i (Or.inl hi)).1
      rwa [if_pos hi] at this
    · intro i hi
      have := (h i (Or.inr hi)).2
      rwa [if_pos hi] at this

theorem generateFrom_cyl :
    (MeasurableSpace.pi : MeasurableSpace (Data nL nR m)) =
      MeasurableSpace.generateFrom (cyl nL nR m) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨A, hA, rfl⟩
    have hgen : ∀ B : Set (St nL nR), MeasurableSet B →
        MeasurableSet[MeasurableSpace.generateFrom (cyl nL nR m)]
          {d : Data nL nR m | d i ∈ Sum.inl '' B} := fun B hB =>
      MeasurableSpace.measurableSet_generateFrom
        ⟨{i}, fun _ => B, fun _ => hB, by ext d; simp⟩
    have e : (fun d : Data nL nR m => d i) ⁻¹' A =
        {d | d i ∈ Sum.inl '' (Sum.inl ⁻¹' A)} ∪
          ({d | d i ∈ Sum.inl '' (univ : Set (St nL nR))}ᶜ ∩
            {_d | (Sum.inr () : St nL nR ⊕ Unit) ∈ A}) := by
      ext d
      simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      rcases d i with s | u
      · simp only [Sum.inl_injective.mem_set_image, mem_preimage, mem_univ, not_true_eq_false,
          false_and, or_false]
      · have hno : ∀ B : Set (St nL nR), (Sum.inr u : St nL nR ⊕ Unit) ∉ Sum.inl '' B :=
          fun B ⟨_, _, h⟩ => by cases h
        simp only [hno, false_or, not_false_eq_true, true_and]
    rw [e]
    exact (hgen _ (measurable_inl hA)).union
      ((hgen _ MeasurableSet.univ).compl.inter (MeasurableSet.const _))
  · rintro _ ⟨J, A, hA, rfl⟩
    have e : {d : Data nL nR m | ∀ i ∈ J, d i ∈ Sum.inl '' A i} =
        ⋂ i ∈ J, (fun d : Data nL nR m => d i) ⁻¹' (Sum.inl '' A i) := by
      ext d; simp
    rw [e]
    exact Finset.measurableSet_biInter J fun i _ =>
      (measurable_pi_apply i) (measurableSet_inl_image.2 (hA i))

theorem kd_preimage {Ω : Type*} (ts : Fin m → ℝ≥0) (J : Finset (Idx m))
    (A : Idx m → Set (St nL nR)) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) :
    (fun ω => kd ts (fun t => (W t ω, fun i => VL i t ω, fun j => VR j t ω)) (ζ ω)) ⁻¹'
        {d | ∀ i ∈ J, d i ∈ Sum.inl '' A i} =
      {ω | ∀ j : Fin J.card, (tm ts (J.equivFin.symm j).1 : ℝ≥0∞) < ζ ω ∧
        (W (tm ts (J.equivFin.symm j).1) ω, (fun i => VL i (tm ts (J.equivFin.symm j).1) ω),
          (fun i => VR i (tm ts (J.equivFin.symm j).1) ω), B (tm ts (J.equivFin.symm j).1) ω) ∈
        {p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) × ℝ | ((p.1, p.2.1, p.2.2.1) : St nL nR) ∈
          A (J.equivFin.symm j).1}} := by
  set e := J.equivFin with he
  have one : ∀ (i : Idx m) (ω : Ω),
      kd ts (fun t => (W t ω, fun i => VL i t ω, fun j => VR j t ω)) (ζ ω) i ∈ Sum.inl '' A i ↔
        (tm ts i : ℝ≥0∞) < ζ ω ∧
          (W (tm ts i) ω, (fun k => VL k (tm ts i) ω), fun k => VR k (tm ts i) ω) ∈ A i := by
    intro i ω
    by_cases h : (tm ts i : ℝ≥0∞) < ζ ω <;> simp [kd, h]
  ext ω
  simp only [mem_preimage, mem_setOf_eq]
  constructor
  · intro h j
    exact (one _ _).1 (h _ (e.symm j).2)
  · intro h i hi
    have := h (e ⟨i, hi⟩)
    rw [Equiv.symm_apply_apply] at this
    exact (one _ _).2 this

/-- Two evolutions from one seed give their data one law. -/
theorem map_kd_eq {a : ℝ} (ha : 0 < a) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} (hF : IsOrderedForceWord xL xR) (ts : Fin m → ℝ≥0)
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {𝓕₁ : Filtration ℝ≥0 m₁} {W₁ : ℝ≥0 → Ω₁ → ℝ} {VL₁ : Fin nL → ℝ≥0 → Ω₁ → ℝ}
    {VR₁ : Fin nR → ℝ≥0 → Ω₁ → ℝ} {B₁ : ℝ≥0 → Ω₁ → ℝ} {ζ₁ : Ω₁ → ℝ≥0∞}
    (h₁ : IsIntegratedSLEEvolution a xL xR ρL ρR P₁ 𝓕₁ W₁ VL₁ VR₁ B₁ ζ₁)
    {Ω₂ : Type*} {m₂ : MeasurableSpace Ω₂} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {𝓕₂ : Filtration ℝ≥0 m₂} {W₂ : ℝ≥0 → Ω₂ → ℝ} {VL₂ : Fin nL → ℝ≥0 → Ω₂ → ℝ}
    {VR₂ : Fin nR → ℝ≥0 → Ω₂ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ} {ζ₂ : Ω₂ → ℝ≥0∞}
    (h₂ : IsIntegratedSLEEvolution a xL xR ρL ρR P₂ 𝓕₂ W₂ VL₂ VR₂ B₂ ζ₂)
    (hm₁ : Measurable fun ω => kd ts (fun t => (W₁ t ω, fun i => VL₁ i t ω, fun j => VR₁ j t ω))
      (ζ₁ ω))
    (hm₂ : Measurable fun ω => kd ts (fun t => (W₂ t ω, fun i => VL₂ i t ω, fun j => VR₂ j t ω))
      (ζ₂ ω)) :
    P₁.map (fun ω => kd ts (fun t => (W₁ t ω, fun i => VL₁ i t ω, fun j => VR₁ j t ω)) (ζ₁ ω)) =
      P₂.map fun ω => kd ts (fun t => (W₂ t ω, fun i => VL₂ i t ω, fun j => VR₂ j t ω)) (ζ₂ ω) := by
  have : IsProbabilityMeasure (P₁.map fun ω =>
      kd ts (fun t => (W₁ t ω, fun i => VL₁ i t ω, fun j => VR₁ j t ω)) (ζ₁ ω)) :=
    ⟨by rw [Measure.map_apply hm₁ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P₂.map fun ω =>
      kd ts (fun t => (W₂ t ω, fun i => VL₂ i t ω, fun j => VR₂ j t ω)) (ζ₂ ω)) :=
    ⟨by rw [Measure.map_apply hm₂ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (cyl nL nR m) generateFrom_cyl isPiSystem_cyl ?_
    (by rw [measure_univ, measure_univ])
  intro C hC
  have hCm : MeasurableSet C := by
    rw [generateFrom_cyl]
    exact MeasurableSpace.measurableSet_generateFrom hC
  rw [Measure.map_apply hm₁ hCm, Measure.map_apply hm₂ hCm]
  obtain ⟨J, A, hA, rfl⟩ := hC
  set e := J.equivFin with he
  have hA' : ∀ j : Fin J.card, MeasurableSet
      {p : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) × ℝ | ((p.1, p.2.1, p.2.2.1) : St nL nR) ∈
        A (e.symm j).1} := fun j =>
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)) (hA _)
  have key := IsIntegratedSLEEvolution.measure_killedState_eq_assembled ha hF h₁ h₂
    (n := J.card) (ts := fun j => tm ts (e.symm j).1) hA'
  rw [kd_preimage ts J A W₁ VL₁ VR₁ B₁ ζ₁, kd_preimage ts J A W₂ VL₂ VR₂ B₂ ζ₂]
  exact key

/-! ### The flow of `z` read from the data -/

def wco (s : St nL nR ⊕ Unit) : ℝ := Sum.elim (fun p => p.1) (fun _ => 0) s

/-- The code of the driving function stopped at the dyadic time `q`. -/
def wcode (q : ℕ × ℕ) (d : Data nL nR m) : PCode := fun n k =>
  wco (d (.inl (if dyad n k ≤ dyad q.1 q.2 then (n, k) else q)))

def goodCode (c : PCode) : Prop := (∀ T : ℕ, UC c T) ∧ dec c 0 = 0

def drv (q : ℕ × ℕ) (d : Data nL nR m) : ℝ → ℝ := fun s =>
  if goodCode (wcode q d) then dec (wcode q d) s.toNNReal else 0

/-- `f_q z`, read from the data. -/
def fq (z : ℂ) (q : ℕ × ℕ) (d : Data nL nR m) : ℂ := fwdMap (drv q d) (dyad q.1 q.2) z

theorem measurable_wco : Measurable (wco (nL := nL) (nR := nR)) :=
  Measurable.sumElim measurable_fst measurable_const

theorem measurable_wcode (q : ℕ × ℕ) : Measurable (wcode (nL := nL) (nR := nR) (m := m) q) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    measurable_wco.comp (measurable_pi_apply _)

theorem measurableSet_goodCode : MeasurableSet {c : PCode | goodCode c} := by
  have e : {c : PCode | goodCode c} = (⋂ T : ℕ, {c | UC c T}) ∩ {c | dec c 0 = 0} := by
    ext c; simp [goodCode]
  rw [e]
  refine (MeasurableSet.iInter fun T => measurableSet_UC _).inter ?_
  exact measurableSet_eq_fun (measurable_dec.comp (measurable_id.prodMk measurable_const))
    measurable_const

theorem measurable_fq (z : ℂ) (q : ℕ × ℕ) :
    Measurable (fq (nL := nL) (nR := nR) (m := m) z q) := by
  refine (Exist.StagedLaw.measurable_fwdMap_param (W := drv (nL := nL) (nR := nR) (m := m) q)
    (fun d => ?_) (fun t => ?_) (fun d => ?_) (τ := fun _ => (dyad q.1 q.2 : ℝ))
    measurable_const (fun _ => NNReal.coe_nonneg _) (y := fun _ => z) measurable_const).1
  · unfold drv
    by_cases h : goodCode (wcode q d)
    · simp only [if_pos h]
      exact (continuous_dec_of_uc h.1).comp continuous_real_toNNReal
    · simp only [if_neg h]
      exact continuous_const
  · exact Measurable.ite (measurable_wcode q measurableSet_goodCode)
      (measurable_dec.comp ((measurable_wcode q).prodMk measurable_const)) measurable_const
  · unfold drv
    split_ifs with h
    · simpa using h.2
    · rfl

theorem fq_kd {ts : Fin m → ℝ≥0} {S : ℝ≥0 → St nL nR} {life : ℝ≥0∞}
    (hc : ContinuousOn (fun s => (S s).1) {s : ℝ≥0 | (s : ℝ≥0∞) < life}) (h0 : (S 0).1 = 0)
    (z : ℂ) {q : ℕ × ℕ} (hq : (dyad q.1 q.2 : ℝ≥0∞) < life) :
    fq z q (kd ts S life) = fwdMap (fun s => (S s.toNNReal).1) (dyad q.1 q.2) z := by
  set r : ℝ≥0 := dyad q.1 q.2 with hr
  set f : ℝ≥0 → ℝ := fun s => (S (min s r)).1 with hf
  have hfc : Continuous f :=
    hc.comp_continuous (continuous_id.min continuous_const) fun s =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right s r)) hq
  have hcode : wcode q (kd ts S life) = enc f := by
    funext n k
    unfold wcode enc
    by_cases h : dyad n k ≤ r
    · rw [if_pos h]
      have hlt : (tm ts (.inl (n, k)) : ℝ≥0∞) < life :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 h) hq
      simp only [kd, if_pos hlt, wco, Sum.elim_inl, hf, min_eq_left h]
      rfl
    · rw [if_neg h]
      have hlt : (tm ts (.inl q) : ℝ≥0∞) < life := hq
      simp only [kd, if_pos hlt, wco, Sum.elim_inl, hf, min_eq_right (not_le.1 h).le]
      rfl
  have hdec : dec (enc f) = f := dec_enc_of_continuous hfc
  have hgood : goodCode (wcode q (kd ts S life)) := by
    rw [hcode]
    refine ⟨uc_enc_of_continuous hfc, ?_⟩
    rw [hdec]
    simpa [hf] using h0
  refine Ito.fwdMap_congr_of_eqOn fun s hs => ?_
  have hsr : s.toNNReal ≤ r := by
    rw [← Real.toNNReal_coe (r := r)]
    exact Real.toNNReal_le_toNNReal hs.2
  simp only [drv, if_pos hgood]
  rw [hcode, hdec]
  simp [hf, min_eq_left hsr]

/-! ### The cutoff read from the data -/

def bad (z : ℂ) (k : ℕ) (q : ℕ × ℕ) (d : Data nL nR m) : Prop :=
  d (.inl q) = .inr () ∨ (fq z q d).im ≤ 1 / (k : ℝ)

def tauD (z : ℂ) (k : ℕ) (d : Data nL nR m) : ℝ≥0 :=
  (min (k : ℝ≥0∞) (⨅ q : ℕ × ℕ, if bad z k q d then (dyad q.1 q.2 : ℝ≥0∞) else ⊤)).toNNReal

def gate (ts : Fin m → ℝ≥0) (τ : ℝ≥0) (d : Data nL nR m) : Data nL nR m :=
  fun i => if tm ts i < τ then d i else .inr ()

/-- The cutoff and the data before it. -/
def Phi (ts : Fin m → ℝ≥0) (z : ℂ) (k : ℕ) (d : Data nL nR m) : ℝ≥0 × Data nL nR m :=
  (tauD z k d, gate ts (tauD z k d) d)

theorem measurableSet_bad (z : ℂ) (k : ℕ) (q : ℕ × ℕ) :
    MeasurableSet {d : Data nL nR m | bad z k q d} := by
  have h1 : MeasurableSet {d : Data nL nR m | d (.inl q) = .inr ()} := by
    have e : {d : Data nL nR m | d (.inl q) = .inr ()} =
        (fun d : Data nL nR m => d (.inl q)) ⁻¹' range (Sum.inr : Unit → St nL nR ⊕ Unit) := by
      ext d
      exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    rw [e]
    exact (measurable_pi_apply _) measurableSet_range_inr
  exact h1.union (measurableSet_le (Complex.measurable_im.comp (measurable_fq z q))
    measurable_const)

theorem measurable_tauD (z : ℂ) (k : ℕ) : Measurable (tauD (nL := nL) (nR := nR) (m := m) z k) :=
  ENNReal.measurable_toNNReal.comp (measurable_const.min
    (Measurable.iInf fun q => Measurable.ite (measurableSet_bad z k q) measurable_const
      measurable_const))

theorem measurable_Phi (ts : Fin m → ℝ≥0) (z : ℂ) (k : ℕ) :
    Measurable (Phi (nL := nL) (nR := nR) ts z k) := by
  refine (measurable_tauD z k).prodMk (Measurable.of_eval fun i => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_tauD z k))
    (measurable_pi_apply i) measurable_const

theorem gate_kd (ts : Fin m → ℝ≥0) (S : ℝ≥0 → St nL nR) {life : ℝ≥0∞} {τ : ℝ≥0}
    (hτ : (τ : ℝ≥0∞) ≤ life) : gate ts τ (kd ts S life) = kd ts S (τ : ℝ≥0∞) := by
  funext i
  by_cases h : tm ts i < τ
  · have h' : (tm ts i : ℝ≥0∞) < life := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h) hτ
    simp [gate, kd, h, h']
  · simp [gate, kd, h]

theorem tendsto_dyad_above (t : ℝ≥0) :
    (∀ N, t < dyad N (flr N t + 1)) ∧ Tendsto (fun N => dyad N (flr N t + 1)) atTop (𝓝 t) := by
  have hlt : ∀ N, t < dyad N (flr N t + 1) := by
    intro N
    unfold dyad flr
    rw [lt_div_iff₀ (by positivity)]
    push_cast
    exact Nat.lt_floor_add_one _
  have hle : ∀ N, dyad N (flr N t + 1) ≤ t + (1 / 2) ^ N := by
    intro N
    unfold dyad flr
    have h2 : (0 : ℝ≥0) < 2 ^ N := by positivity
    rw [div_le_iff₀ h2, add_mul, div_pow, one_pow, one_div, inv_mul_cancel₀ h2.ne']
    push_cast
    exact add_le_add (Nat.floor_le bot_le) le_rfl
  refine ⟨hlt, tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun N => t + (1 / 2) ^ N)
    tendsto_const_nhds ?_ (fun N => (hlt N).le) hle⟩
  have h := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0))
    (by rw [div_lt_one two_pos]; exact one_lt_two)
  simpa using h.const_add t

/-- On the data of a path which is above `1/k` before `ν` and below it, or dead, after `ν`, the
cutoff is `ν`. -/
theorem tauD_kd {ts : Fin m → ℝ≥0} {S : ℝ≥0 → St nL nR} {life : ℝ≥0∞} {z : ℂ} {k : ℕ} {ν : ℝ≥0}
    (hc : ContinuousOn (fun s => (S s).1) {s : ℝ≥0 | (s : ℝ≥0∞) < life}) (h0 : (S 0).1 = 0)
    (hνk : ν ≤ k)
    (hbefore : ∀ t < ν, (t : ℝ≥0∞) < life ∧
      1 / (k : ℝ) < (fwdMap (fun s => (S s.toNNReal).1) t z).im)
    (hafter : ν < k → ∀ s : ℝ≥0, ν < s →
      (s : ℝ≥0∞) < life → (fwdMap (fun s => (S s.toNNReal).1) s z).im ≤ 1 / (k : ℝ)) :
    tauD z k (kd ts S life) = ν := by
  have key : min (k : ℝ≥0∞)
      (⨅ q : ℕ × ℕ, if bad z k q (kd ts S life) then (dyad q.1 q.2 : ℝ≥0∞) else ⊤) = ν := by
    refine le_antisymm ?_ (le_min (by exact_mod_cast hνk) (le_iInf fun q => ?_))
    · rcases hνk.eq_or_lt with h | h
      · exact le_trans (min_le_left _ _) (by rw [h]; simp)
      refine le_trans (min_le_right _ _) ?_
      obtain ⟨hlt, hten⟩ := tendsto_dyad_above ν
      refine ge_of_tendsto' (ENNReal.tendsto_coe.2 hten) fun N => ?_
      set q : ℕ × ℕ := (N, flr N ν + 1) with hq
      have hbad : bad z k q (kd ts S life) := by
        by_cases hl : (dyad q.1 q.2 : ℝ≥0∞) < life
        · right
          rw [fq_kd hc h0 z hl]
          exact hafter h _ (hlt N) hl
        · left
          have : ¬ (tm ts (.inl q) : ℝ≥0∞) < life := hl
          simp [kd, this]
      exact le_trans (iInf_le _ q) (by rw [if_pos hbad])
    · split_ifs with hbad
      swap; · exact le_top
      rw [ENNReal.coe_le_coe]
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨hl, him⟩ := hbefore _ hcon
      rcases hbad with hd | hd
      · have : (tm ts (.inl q) : ℝ≥0∞) < life := hl
        simp [kd, this] at hd
      · rw [fq_kd hc h0 z hl] at hd
        exact absurd him (not_lt.2 hd)
  unfold tauD
  rw [key, ENNReal.toNNReal_coe]

/-! ### The noise and the drift read from the data -/

/-- The drift of the noise at a point where the flow is at `f`. -/
def thf (α β : ℝ) (f : ℂ) : ℝ := 2 * (β * (f⁻¹).im - α * (f⁻¹).re)

/-- The noise as a function of the state. -/
def noise (a : ℝ) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) (s : St nL nR) : ℝ :=
  (s.1 + (∑ i, ρL i * (s.2.1 i - xL i) / 2) + ∑ j, ρR j * (s.2.2 j - xR j) / 2) / Real.sqrt a

theorem measurable_thf (α β : ℝ) : Measurable (thf α β) := by
  unfold thf
  exact measurable_const.mul
    ((measurable_const.mul (Complex.measurable_im.comp measurable_inv)).sub
      (measurable_const.mul (Complex.measurable_re.comp measurable_inv)))

theorem continuous_noise (a : ℝ) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) :
    Continuous (noise a ρL xL ρR xR) := by
  unfold noise
  fun_prop

abbrev Code (nL nR m : ℕ) := ℝ≥0 × Data nL nR m

def thX (α β : ℝ) (z : ℂ) (q : ℕ × ℕ) (x : Code nL nR m) : ℝ := thf α β (fq z q x.2)

def bX (a : ℝ) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) (q : ℕ × ℕ) (x : Code nL nR m) : ℝ :=
  Sum.elim (noise a ρL xL ρR xR) (fun _ => 0) (x.2 (.inl q))

/-- The Riemann sum of the drift against the noise, over the cells ending before the cutoff. -/
def RX (a α β : ℝ) (z : ℂ) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) (N : ℕ)
    (x : Code nL nR m) : ℝ :=
  ∑ i ∈ Finset.range (Girsanov.cells N),
    if dyad N (i + 1) < x.1 then
      thX α β z (N, i) x * (bX a ρL xL ρR xR (N, i + 1) x - bX a ρL xL ρR xR (N, i) x)
    else 0

def thc (α β : ℝ) (z : ℂ) (x : Code nL nR m) (u : ℝ) : ℝ :=
  liminf (fun N => thX α β z (N, flr N u.toNNReal) x) atTop

/-- The integral of the square of the drift up to the cutoff. -/
def qX (α β : ℝ) (z : ℂ) (x : Code nL nR m) : ℝ :=
  ∫ u : ℝ, if 0 < u ∧ u < (x.1 : ℝ) then thc α β z x u ^ 2 else 0

theorem measurable_thX (α β : ℝ) (z : ℂ) (q : ℕ × ℕ) :
    Measurable (thX (nL := nL) (nR := nR) (m := m) α β z q) :=
  (measurable_thf α β).comp ((measurable_fq z q).comp measurable_snd)

theorem measurable_bX (a : ℝ) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) (q : ℕ × ℕ) :
    Measurable (bX (m := m) a ρL xL ρR xR q) :=
  (Measurable.sumElim (continuous_noise a ρL xL ρR xR).measurable measurable_const).comp
    ((measurable_pi_apply _).comp measurable_snd)

theorem measurable_RX (a α β : ℝ) (z : ℂ) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) (N : ℕ) :
    Measurable (RX (m := m) a α β z ρL xL ρR xR N) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_thX α β z _).mul ((measurable_bX a ρL xL ρR xR _).sub
      (measurable_bX a ρL xL ρR xR _))) measurable_const

attribute [local irreducible] fq thf dyad flr

theorem measurable_qX (α β : ℝ) (z : ℂ) : Measurable (qX (nL := nL) (nR := nR) (m := m) α β z) := by
  have hth : Measurable fun p : Code nL nR m × ℝ => thc α β z p.1 p.2 := by
    refine Measurable.liminf fun N => ?_
    have h : Measurable fun p : Code nL nR m × ℕ => thX α β z (N, p.2) p.1 :=
      measurable_from_prod_countable_left fun j => measurable_thX α β z (N, j)
    have hflr : Measurable fun u : ℝ => flr N u.toNNReal := by
      unfold flr
      exact Nat.measurable_floor.comp (measurable_real_toNNReal.mul_const _)
    exact h.comp (measurable_fst.prodMk (hflr.comp measurable_snd))
  have hF : Measurable fun p : Code nL nR m × ℝ =>
      if 0 < p.2 ∧ p.2 < (p.1.1 : ℝ) then thc α β z p.1 p.2 ^ 2 else 0 := by
    refine Measurable.ite ?_ (hth.pow_const 2) measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.fst.coe_nnreal_real))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

/-! ### Their values on the data of a path -/

section Values

variable {ts : Fin m → ℝ≥0} {S : ℝ≥0 → St nL nR} {ν : ℝ≥0} {z : ℂ}
  (hc : ContinuousOn (fun s => (S s).1) {s : ℝ≥0 | (s : ℝ≥0∞) < (ν : ℝ≥0∞)}) (h0 : (S 0).1 = 0)

include hc h0

theorem thX_kd (α β : ℝ) {q : ℕ × ℕ} (hq : dyad q.1 q.2 < ν) :
    thX α β z q (ν, kd ts S (ν : ℝ≥0∞)) =
      thf α β (fwdMap (fun s => (S s.toNNReal).1) (dyad q.1 q.2) z) := by
  unfold thX
  rw [fq_kd hc h0 z (ENNReal.coe_lt_coe.2 hq)]

theorem RX_kd (a α β : ℝ) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) (N : ℕ) :
    RX a α β z ρL xL ρR xR N (ν, kd ts S (ν : ℝ≥0∞)) =
      ∑ i ∈ Finset.range (Girsanov.cells N),
        if dyad N (i + 1) < ν then
          thf α β (fwdMap (fun s => (S s.toNNReal).1) (dyad N i) z) *
            (noise a ρL xL ρR xR (S (dyad N (i + 1))) - noise a ρL xL ρR xR (S (dyad N i)))
        else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  have hi : dyad N i < ν := lt_of_le_of_lt (by unfold dyad; gcongr; omega) h
  have h1 : (tm ts (.inl (N, i + 1)) : ℝ≥0∞) < ν := ENNReal.coe_lt_coe.2 h
  have h2 : (tm ts (.inl (N, i)) : ℝ≥0∞) < ν := ENNReal.coe_lt_coe.2 hi
  rw [thX_kd hc h0 α β hi]
  simp only [bX, kd, if_pos h1, if_pos h2, Sum.elim_inl]
  rfl

theorem qX_kd (α β : ℝ) {θ : ℝ → ℝ}
    (hθ : ∀ t < ν, thf α β (fwdMap (fun s => (S s.toNNReal).1) t z) = θ t)
    (hθc : ∀ u : ℝ, 0 < u → u < (ν : ℝ) → Tendsto
      (fun N => θ (dyad N (flr N u.toNNReal))) atTop (𝓝 (θ u))) :
    qX α β z (ν, kd ts S (ν : ℝ≥0∞)) =
      ∫ u : ℝ, if 0 < u ∧ u < (ν : ℝ) then θ u ^ 2 else 0 := by
  unfold qX
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine if_ctx_congr Iff.rfl (fun hu => ?_) fun _ => rfl
  have hun : u.toNNReal < ν := (Real.toNNReal_lt_iff_lt_coe hu.1.le).2 hu.2
  have hlt : ∀ N, dyad N (flr N u.toNNReal) < ν := fun N =>
    lt_of_le_of_lt (dyad_flr_le N _) hun
  have e : ∀ N, θ (dyad N (flr N u.toNNReal)) =
      thX α β z (N, flr N u.toNNReal) (ν, kd ts S (ν : ℝ≥0∞)) := fun N =>
    ((thX_kd hc h0 α β (q := (N, flr N u.toNNReal)) (hlt N)).trans (hθ _ (hlt N))).symm
  have h : Tendsto (fun N => thX α β z (N, flr N u.toNNReal) (ν, kd ts S (ν : ℝ≥0∞))) atTop
      (𝓝 (θ u)) := (hθc u hu.1 hu.2).congr e
  show thc α β z (ν, kd ts S (ν : ℝ≥0∞)) u ^ 2 = θ u ^ 2
  unfold thc
  rw [h.liminf_eq]

end Values

end IGBlueprint.PrintedIV.DriveLaw
