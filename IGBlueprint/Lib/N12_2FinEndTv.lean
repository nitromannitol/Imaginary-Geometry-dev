import IGBlueprint.Lib.N12_1FinGl
import IGBlueprint.Lib.N12_1FinRun

/-!
# Node 12.2: common trivial tails of kernels and of runs

`tv_fibre`: two kernels whose laws have a common trivial tail are close on the sets which are invariant under a late relation of the second
variable (the first variable is seen fully).
`Itk`: the kernel of the first `n` outputs of a run, as a sequence with a constant end. `itk_tt`: its laws have a common trivial tail.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N12_1Fin (Flt Rel Tl TT two joint_eq tv_small invS rel_two)

/-! ### Kernels with a common trivial tail -/

section Fibre

variable {V Y Z : Type} [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Y] [StandardBorelSpace Z]
  {s : ℕ → Y → Z}

/-- **Closeness on late sets.** -/
theorem tv_fibre (h : Flt s) {μ : Measure V} [IsProbabilityMeasure μ] {κ κ' : Kernel V Y} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (ht : ∀ᵐ a ∂μ, TT s (κ a) (κ' a)) {S : Set Y} (hS : ∀ᵐ a ∂μ, ∀ᵐ y ∂(κ a + κ' a), y ∈ S)
    {R : ℕ → Y → Y → Prop} (hR : ∀ n m, n ≤ m → ∀ x y, R n x y → R m x y)
    (hr : ∀ x ∈ S, ∀ y ∈ S, Rel s x y → ∃ n, R n x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ A : Set (V × Y), MeasurableSet A → (∀ a, ∀ x ∈ S, ∀ y ∈ S, R n x y → ((a, x) ∈ A ↔ (a, y) ∈ A)) →
      |(μ ⊗ₘ κ).real A - (μ ⊗ₘ κ').real A| ≤ ε := by
  let m : ℕ → MeasurableSpace (V × Y) := fun n => invS (V × Y) fun x y => x.1 = y.1 ∧ x.2 ∈ S ∧ y.2 ∈ S ∧ R n x.2 y.2
  have hle : ∀ n, m n ≤ (inferInstance : MeasurableSpace (V × Y)) := fun n A hA => hA.1
  have hanti : Antitone m := fun a b hab A hA => ⟨hA.1, fun x y hxy => hA.2 x y ⟨hxy.1, hxy.2.1, hxy.2.2.1, hR a b hab _ _ hxy.2.2.2⟩⟩
  have hAll : ∀ A, MeasurableSet[⨅ n, m n] A → (μ ⊗ₘ κ) A = (μ ⊗ₘ κ') A := by
    intro A hA
    have h1 : ∀ n, MeasurableSet[m n] A := fun n => (iInf_le m n) A hA
    have hAm := (h1 0).1
    rw [Measure.compProd_apply hAm, Measure.compProd_apply hAm]
    refine lintegral_congr_ae ?_
    filter_upwards [ht, hS] with a a1 a2
    refine (a1.apply h (measurable_prodMk_left hAm).nullMeasurableSet a2 fun x hx y hy hxy => ?_).1
    obtain ⟨n, hn⟩ := hr x hx y hy hxy
    exact (h1 n).2 (a, x) (a, y) ⟨rfl, hx, hy, hn⟩
  obtain ⟨n, hn⟩ := tv_small hle hanti hAll hε
  refine ⟨n, fun A hA hi => hn A ⟨hA, ?_⟩⟩
  rintro ⟨a, x⟩ ⟨b, y⟩ ⟨h1, h2, h3, h4⟩
  obtain rfl : a = b := h1
  exact hi a x h2 y h3 h4

omit [StandardBorelSpace Y] in
theorem joint_ker [Nonempty Y] {μ : Measure V} [IsProbabilityMeasure μ] (κ : Kernel V Y) [IsMarkovKernel κ] :
    joint μ (fun x => κ x) = μ ⊗ₘ κ := by
  obtain ⟨κ₀, h0, e0, e1⟩ := joint_eq (μ := μ) κ.measurable.aemeasurable (.of_forall fun x => inferInstance)
  rw [e1]
  exact Measure.compProd_congr (e0.mono fun x hx => hx.symm)

end Fibre

/-! ### Sequences -/

/-- A sequence with a new first term. -/
def csq {X : Type} (q : X × (ℕ → X)) : ℕ → X
  | 0 => q.1
  | n + 1 => q.2 n

/-- The first `n` terms, with a constant end. -/
def tru {X : Type} (c : X) (n : ℕ) (f : ℕ → X) : ℕ → X := fun i => if i < n then f i else c

/-- The observations of the first `n` terms. -/
def obsq {X Z : Type} (s : ℕ → X → Z) (c : Z) (n m : ℕ) (f : ℕ → X) : ℕ → Z := fun i => if i < n then s m (f i) else c

theorem tru_cs {X : Type} (c : X) (n : ℕ) (f : ℕ → X) : tru c (n + 1) f = csq (f 0, tru c n fun i => f (i + 1)) := by
  funext i
  cases i with
  | zero => simp [tru, csq]
  | succ i => simp [tru, csq]

section Seq

variable {X Z V W : Type} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace V] [MeasurableSpace W]

theorem meas_cs : Measurable (csq (X := X)) := measurable_pi_iff.2 fun i => by
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

theorem meas_tru (c : X) (n : ℕ) : Measurable (tru c n) := measurable_pi_iff.2 fun i => by
  unfold tru
  by_cases h : i < n
  · simp only [h, ite_true]; exact measurable_pi_apply i
  · simp only [h, ite_false]; exact measurable_const

variable {s : ℕ → X → Z} {c : Z}

theorem flt_sq (h : Flt s) (c : Z) (n : ℕ) : Flt (obsq s c n) where
  meas m := measurable_pi_iff.2 fun i => by
    unfold obsq
    by_cases hi : i < n
    · simp only [hi, ite_true]; exact (h.meas m).comp (measurable_pi_apply i)
    · simp only [hi, ite_false]; exact measurable_const
  fac a b hab := by
    obtain ⟨g, hg, e⟩ := h.fac a b hab
    refine ⟨fun f i => if i < n then g (f i) else c, measurable_pi_iff.2 fun i => ?_, fun f => funext fun i => ?_⟩
    · by_cases hi : i < n
      · simp only [hi, ite_true]; exact hg.comp (measurable_pi_apply i)
      · simp only [hi, ite_false]; exact measurable_const
    · by_cases hi : i < n
      · simp only [obsq, hi, ite_true, e]
      · simp only [obsq, hi, ite_false]

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem rel_sq {n : ℕ} {f g : ℕ → X} (h : Rel (obsq s c n) f g) {i : ℕ} (hi : i < n) : Rel s (f i) (g i) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have := congrFun hm i
  simpa only [obsq, hi, ite_true] using this

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem rel_cs {n : ℕ} {a b : X × (ℕ → X)} (hr : Rel (two s (obsq s c n)) a b) : Rel (obsq s c (n + 1)) (csq a) (csq b) := by
  obtain ⟨m, hm⟩ := hr
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hm
  refine ⟨m, funext fun i => ?_⟩
  cases i with
  | zero => simpa [obsq, csq, two] using h1
  | succ i =>
    have h3 := congrFun h2 i
    simpa [obsq, csq, two] using h3

/-! ### The kernel of a run -/

/-- The first `n` outputs of a run, with a constant end. -/
def Itk (κ : Kernel V X) (q : X → V) (hq : Measurable q) (z₀ : X) : ℕ → Kernel V (ℕ → X)
  | 0 => Kernel.const V (Measure.dirac fun _ => z₀)
  | n + 1 => (κ ⊗ₖ ((Itk κ q hq z₀ n).comap (fun p : V × X => q p.2) (hq.comp measurable_snd))).map csq

variable {κ : Kernel V X} {q : X → V} {hq : Measurable q} {z₀ : X}

instance itk_markov [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (Itk κ q hq z₀ n) := by
  induction n with
  | zero => unfold Itk; infer_instance
  | succ n ih => unfold Itk; exact Kernel.IsMarkovKernel.map _ meas_cs

theorem itk_succ [IsMarkovKernel κ] (n : ℕ) (x : V) :
    Itk κ q hq z₀ (n + 1) x = (κ x ⊗ₘ (Itk κ q hq z₀ n).comap q hq).map csq := by
  show ((κ ⊗ₖ ((Itk κ q hq z₀ n).comap (fun p : V × X => q p.2) (hq.comp measurable_snd))).map csq) x = _
  rw [Kernel.map_apply _ meas_cs, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

variable [StandardBorelSpace X] [StandardBorelSpace Z]

omit [MeasurableSpace W] in
/-- **The laws of a run have a common trivial tail.** -/
theorem itk_tt [IsMarkovKernel κ] (h : Flt s) (c : Z) {r : ℕ → V → W} {μ : Measure V} (hst : ∀ G : Set V, (∀ᵐ x ∂μ, x ∈ G) → ∀ᵐ x ∂μ, ∀ᵐ z ∂κ x, q z ∈ G)
    (hrel : ∀ z w, Rel s z w → Rel r (q z) (q w)) {G₀ : Set V} (hG₀ : ∀ᵐ x ∂μ, x ∈ G₀)
    (h0 : ∀ x ∈ G₀, ∀ y ∈ G₀, Rel r x y → TT s (κ x) (κ y)) (n : ℕ) :
    ∃ G : Set V, (∀ᵐ x ∂μ, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, Rel r x y → TT (obsq s c n) (Itk κ q hq z₀ n x) (Itk κ q hq z₀ n y) := by
  have nX : Nonempty X := ⟨z₀⟩
  induction n with
  | zero =>
    refine ⟨univ, .of_forall fun _ => trivial, fun x _ y _ _ => ⟨inferInstance, inferInstance, fun B hB => ⟨rfl, ?_⟩⟩⟩
    obtain ⟨D, hD, rfl⟩ := hB 0
    have e : obsq s c 0 0 = fun _ _ => c := by funext f i; simp [obsq]
    rw [e]
    by_cases hc : (fun _ : ℕ => c) ∈ D
    · right
      rw [show (fun (_ : ℕ → X) (_ : ℕ) => c) ⁻¹' D = univ from eq_univ_of_forall fun _ => hc]
      exact measure_univ
    · left
      rw [show (fun (_ : ℕ → X) (_ : ℕ) => c) ⁻¹' D = ∅ from eq_empty_of_forall_notMem fun _ => hc]
      exact measure_empty
  | succ n ih =>
    obtain ⟨G, hG, ih⟩ := ih
    refine ⟨G₀ ∩ {x | ∀ᵐ z ∂κ x, q z ∈ G}, hG₀.and (hst G hG), fun x hx y hy hxy => ?_⟩
    have t := TT.comp h (flt_sq h c n) (h0 x hx.1 y hy.1 hxy) (κ := fun z => (Itk κ q hq z₀ n).comap q hq z)
      (κ' := fun z => (Itk κ q hq z₀ n).comap q hq z) (Kernel.measurable _).aemeasurable (Kernel.measurable _).aemeasurable (S := {z | q z ∈ G})
      (ae_add_measure_iff.2 ⟨hx.2, hy.2⟩) fun z hz w hw hr => ih _ hz _ hw (hrel z w hr)
    rw [itk_succ, itk_succ, ← joint_ker, ← joint_ker]
    exact t.map (h.two (flt_sq h c n)) (flt_sq h c (n + 1)) meas_cs.aemeasurable meas_cs.aemeasurable (S := univ) (.of_forall fun _ => trivial)
      fun a _ b _ hr => rel_cs hr

end Seq

end IGBlueprint.Lib.N12_2Fin
