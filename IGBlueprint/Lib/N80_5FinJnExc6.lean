import IGBlueprint.Lib.N80_5FinJnExc5

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (6 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

section

set_option autoImplicit false

section

set_option autoImplicit false

open IGBlueprint.Lib.N79_2

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal Real Classical

noncomputable section

set_option autoImplicit false

noncomputable section

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

namespace Free

section Chain

variable {X : Type} [MeasurableSpace X]

def gl (n : ℕ) (a : X × (ℕ → X)) : ℕ → X := fun j => if j ≤ n then a.2 j else a.1

def ct (n : ℕ) (g : ℕ → X) : ℕ → X := fun j => if j ≤ n then g j else g n

def fl (i : ℕ) (x : ℕ → X) : ℕ → X := fun j => if j ≤ i then x i else x j

def sw (i : ℕ) (x : ℕ → X) (y : X) : ℕ → X := fun j => if j ≤ i then y else x j

theorem measurable_gl (n : ℕ) : Measurable (gl (X := X) n) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ n
  · simp only [gl, if_pos h]; exact (measurable_pi_apply j).comp measurable_snd
  · simp only [gl, if_neg h]; exact measurable_fst

theorem measurable_ct (n : ℕ) : Measurable (ct (X := X) n) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ n
  · simp only [ct, if_pos h]; exact measurable_pi_apply j
  · simp only [ct, if_neg h]; exact measurable_pi_apply n

theorem measurable_fl (i : ℕ) : Measurable (fl (X := X) i) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ i
  · simp only [fl, if_pos h]; exact measurable_pi_apply i
  · simp only [fl, if_neg h]; exact measurable_pi_apply j

theorem measurable_sw (i : ℕ) : Measurable (fun a : (ℕ → X) × X => sw i a.1 a.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ i
  · simp only [sw, if_pos h]; exact measurable_snd
  · simp only [sw, if_neg h]; exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_sw_right (i : ℕ) (x : ℕ → X) : Measurable (fun y : X => sw i x y) :=
  (measurable_sw i).comp measurable_prodMk_left

theorem ct_ct {n m : ℕ} (h : n ≤ m) (g : ℕ → X) : ct n (ct m g) = ct n g := by
  funext j
  by_cases hj : j ≤ n
  · simp only [ct, if_pos hj, if_pos (hj.trans h)]
  · simp only [ct, if_neg hj, if_pos h]

/-- Two finite laws of sequences with the same images under all the stoppings are equal. -/
theorem ext_ct (M₁ M₂ : Measure (ℕ → X)) [IsFiniteMeasure M₁] (N : ℕ)
    (h : ∀ n, N ≤ n → M₁.map (ct n) = M₂.map (ct n)) : M₁ = M₂ := by
  let C : Set (Set (ℕ → X)) := {S | ∃ n, N ≤ n ∧ ∃ A : Set (ℕ → X), MeasurableSet A ∧ S = ct n ⁻¹' A}
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ℕ → X)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun j => ?_
      rintro S ⟨B, hB, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨max N j, le_max_left _ _, (fun g => g j) ⁻¹' B, measurable_pi_apply j hB, ?_⟩
      ext g
      simp only [mem_preimage, ct, if_pos (le_max_right N j)]
    · rintro S ⟨n, -, A, hA, rfl⟩
      exact measurable_ct n hA
  have hpi : IsPiSystem C := by
    have key : ∀ n m, n ≤ m → N ≤ m → ∀ A B : Set (ℕ → X), MeasurableSet A → MeasurableSet B →
        ct n ⁻¹' A ∩ ct m ⁻¹' B ∈ C := by
      intro n m hnm hm A B hA hB
      refine ⟨m, hm, ct n ⁻¹' A ∩ B, (measurable_ct n hA).inter hB, ?_⟩
      ext g
      simp only [mem_inter_iff, mem_preimage, ct_ct hnm]
    rintro _ ⟨n, hn, A, hA, rfl⟩ _ ⟨m, hm, B, hB, rfl⟩ -
    rcases le_total n m with h' | h'
    · exact key n m h' hm A B hA hB
    · rw [inter_comm]; exact key m n h' hn B A hB hA
  have huniv : M₁ univ = M₂ univ := by
    have := congrArg (fun m : Measure (ℕ → X) => m univ) (h N le_rfl)
    simpa only [Measure.map_apply (measurable_ct N) MeasurableSet.univ, preimage_univ] using this
  refine ext_of_generate_finite C hgen hpi ?_ huniv
  rintro _ ⟨n, hn, A, hA, rfl⟩
  rw [← Measure.map_apply (measurable_ct n) hA, ← Measure.map_apply (measurable_ct n) hA, h n hn]

variable (κ : ℕ → Kernel X X)

noncomputable def pathK : ℕ → Kernel X (ℕ → X)
  | 0 => Kernel.deterministic (fun z _ => z) (measurable_pi_iff.2 fun _ => measurable_id)
  | n+1 => (Kernel.id ×ₖ (pathK n ∘ₖ κ n)).map (gl n)

variable [∀ n, IsMarkovKernel (κ n)]

instance pathK_markov (n : ℕ) : IsMarkovKernel (pathK κ n) := by
  induction n with
  | zero => unfold pathK; infer_instance
  | succ n ih =>
    unfold pathK
    exact Kernel.IsMarkovKernel.map _ (measurable_gl n)

theorem lint_path_zero (z : X) {g : (ℕ → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂pathK κ 0 z = g (fun _ => z) := by
  rw [pathK]
  exact Kernel.lintegral_deterministic' _ hg

theorem lint_path_succ (n : ℕ) (z : X) {g : (ℕ → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂pathK κ (n+1) z = ∫⁻ w, ∫⁻ t, g (gl n (z, t)) ∂pathK κ n w ∂κ n z := by
  have hg' : Measurable (fun a : X × (ℕ → X) => g (gl n a)) := hg.comp (measurable_gl n)
  rw [pathK, Kernel.lintegral_map _ (measurable_gl n) _ hg, Kernel.lintegral_prod _ _ _ hg',
    Kernel.id_apply, lintegral_dirac' z (Measurable.lintegral_prod_right' (ν := (pathK κ n ∘ₖ κ n) z) hg')]
  exact Kernel.lintegral_comp _ _ _ (hg'.comp measurable_prodMk_left)

variable [MeasurableSingletonClass X]

theorem path_const (n : ℕ) (z : X) : ∀ᵐ t ∂pathK κ n z, ∀ j, n ≤ j → t j = z := by
  have hS : ∀ m (w : X), MeasurableSet {t : ℕ → X | ∀ j, m ≤ j → t j = w} := by
    intro m w
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      show MeasurableSet ((fun t : ℕ → X => t j) ⁻¹' {w}) from
        measurable_pi_apply j (measurableSet_singleton w)
  rw [ae_iff]
  change pathK κ n z {t : ℕ → X | ∀ j, n ≤ j → t j = z}ᶜ = 0
  rw [← lintegral_indicator_one (hS n z).compl]
  have hm : Measurable (({t : ℕ → X | ∀ j, n ≤ j → t j = z}ᶜ).indicator (1 : (ℕ → X) → ℝ≥0∞)) :=
    measurable_one.indicator (hS n z).compl
  cases n with
  | zero =>
    rw [lint_path_zero κ z hm, indicator_of_notMem]
    simp
  | succ n =>
    rw [lint_path_succ κ n z hm]
    have : ∀ t : ℕ → X, gl n (z, t) ∈ {t : ℕ → X | ∀ j, n+1 ≤ j → t j = z} := by
      intro t j hj
      simp only [gl, if_neg (show ¬ j ≤ n by omega)]
    have h0 : ∀ t : ℕ → X, ({t : ℕ → X | ∀ j, n+1 ≤ j → t j = z}ᶜ).indicator (1 : (ℕ → X) → ℝ≥0∞)
        (gl n (z, t)) = 0 := fun t => indicator_of_notMem
        (fun h : gl n (z, t) ∈ {t : ℕ → X | ∀ j, n+1 ≤ j → t j = z}ᶜ => h (this t)) _
    simp only [h0, lintegral_zero]

/-- Below the level `n` the coordinates up to `i` can be drawn again from the one above. -/
theorem path_step (i n : ℕ) (hn : i+1 ≤ n) (z : X) (g : (ℕ → X) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ t, g (fl i t) ∂pathK κ n z = ∫⁻ t, ∫⁻ y, g (sw i t y) ∂κ i (t (i+1)) ∂pathK κ n z := by
  have hK : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      Measurable (fun t : ℕ → X => ∫⁻ y, g (sw i t y) ∂κ i (t (i+1))) := by
    intro g hg
    exact Measurable.lintegral_kernel_prod_right (κ := (κ i).comap (fun t : ℕ → X => t (i+1))
      (measurable_pi_apply _)) (f := fun t y => g (sw i t y)) (hg.comp (measurable_sw i))
  induction n, hn using Nat.le_induction generalizing z g with
  | base =>
    have hfl : Measurable (fun t : ℕ → X => g (fl i t)) := hg.comp (measurable_fl i)
    have e1 : ∀ w, ∫⁻ t, g (fl i (gl i (z, t))) ∂pathK κ i w = g (fun j => if j ≤ i then w else z) := by
      intro w
      have : ∀ᵐ t ∂pathK κ i w, g (fl i (gl i (z, t))) = g (fun j => if j ≤ i then w else z) := by
        filter_upwards [path_const κ i w] with t ht
        congr 1
        funext j
        by_cases hj : j ≤ i
        · simp only [fl, gl, if_pos hj, if_pos le_rfl, ht i le_rfl]
        · simp only [fl, gl, if_neg hj]
      rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    have e2 : ∀ w, ∫⁻ t, ∫⁻ y, g (sw i (gl i (z, t)) y) ∂κ i ((gl i (z, t)) (i+1)) ∂pathK κ i w =
        ∫⁻ y, g (fun j => if j ≤ i then y else z) ∂κ i z := by
      intro w
      have : ∀ t : ℕ → X, ∫⁻ y, g (sw i (gl i (z, t)) y) ∂κ i ((gl i (z, t)) (i+1)) =
          ∫⁻ y, g (fun j => if j ≤ i then y else z) ∂κ i z := by
        intro t
        have h1 : (gl i (z, t)) (i+1) = z := by simp [gl]
        rw [h1]
        refine lintegral_congr fun y => ?_
        congr 1
        funext j
        by_cases hj : j ≤ i
        · simp only [sw, if_pos hj]
        · simp only [sw, gl, if_neg hj]
      simp only [this, lintegral_const, measure_univ, mul_one]
    rw [lint_path_succ κ i z hfl, lint_path_succ κ i z (hK g hg)]
    simp only [e1, e2, lintegral_const, measure_univ, mul_one]
  | succ n hn ih =>
    have hfl : Measurable (fun t : ℕ → X => g (fl i t)) := hg.comp (measurable_fl i)
    rw [lint_path_succ κ n z hfl, lint_path_succ κ n z (hK g hg)]
    refine lintegral_congr fun w => ?_
    have hg' : Measurable (fun t : ℕ → X => g (gl n (z, t))) :=
      hg.comp ((measurable_gl n).comp measurable_prodMk_left)
    have e1 : ∀ t : ℕ → X, fl i (gl n (z, t)) = gl n (z, fl i t) := by
      intro t
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        have h2 : i ≤ n := by omega
        simp only [fl, gl, if_pos hj, if_pos h1, if_pos h2]
      · simp only [fl, gl, if_neg hj]
    have e2 : ∀ (t : ℕ → X) (y : X), sw i (gl n (z, t)) y = gl n (z, sw i t y) := by
      intro t y
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [sw, gl, if_pos hj, if_pos h1]
      · simp only [sw, gl, if_neg hj]
    have e3 : ∀ t : ℕ → X, (gl n (z, t)) (i+1) = t (i+1) := by
      intro t
      simp only [gl, if_pos hn]
    simp only [e1, e2, e3]
    exact ih w _ hg'

end Chain

theorem chain {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (ν : ℕ → Measure X) [∀ n, SigmaFinite (ν n)] (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (hν : ∀ n, ν n = (ν (n+1)).bind (κ n)) :
    ∃ Q : Measure (ℕ → X), (∀ n, Q.map (fun x => x n) = ν n) ∧
      ∀ i (f : (ℕ → X) × X → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
          ∫⁻ x, ∫⁻ y, f (fun k => x (i+1+k), y) ∂κ i (x (i+1)) ∂Q := by
  have htot : ∀ n, ν n univ = ν 0 univ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, hν n, Measure.bind_apply MeasurableSet.univ (κ n).aemeasurable]
      simp
  by_cases h0 : ν 0 = 0
  · have hz : ∀ n, ν n = 0 := fun n => by
      rw [← Measure.measure_univ_eq_zero, htot, h0]; rfl
    exact ⟨0, fun n => by rw [Measure.map_zero, hz n], fun i f _ => by simp⟩
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite (ν 0) (ε := 1) one_ne_zero
  have hWm : Measurable (fun z => (w z : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hW0 : ∀ z, (w z : ℝ≥0∞) ≠ 0 := fun z => by
    simpa using (hwpos z).ne'
  obtain ⟨m, hm⟩ : ∃ m, m = ∫⁻ z, (w z : ℝ≥0∞) ∂ν 0 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm, lintegral_eq_zero_iff hWm] at h
    refine h0 (Measure.measure_univ_eq_zero.1 ?_)
    have : ∀ᵐ z ∂ν 0, False := h.mono fun z hz => hW0 z hz
    simpa using ae_iff.1 this
  have hmtop : m ≠ ⊤ := by
    rw [hm]; exact (hwint.trans ENNReal.one_lt_top).ne
  set lam : ℕ → Measure (ℕ → X) := fun n => (ν n).bind (pathK κ n) with hlam
  have lint_lam : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g t ∂lam n = ∫⁻ z, ∫⁻ t, g t ∂pathK κ n z ∂ν n := fun n g hg =>
    Measure.lintegral_bind (pathK κ n).aemeasurable hg.aemeasurable
  have lint_down : ∀ n (g : X → ℝ≥0∞), Measurable g →
      ∫⁻ z, ∫⁻ y, g y ∂κ n z ∂ν (n+1) = ∫⁻ y, g y ∂ν n := by
    intro n g hg
    rw [hν n, Measure.lintegral_bind (κ n).aemeasurable hg.aemeasurable]
  have hm2 : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      Measurable (fun z => ∫⁻ t, g t ∂pathK κ n z) := fun n g hg => hg.lintegral_kernel
  have lam_eval : ∀ n j, j ≤ n → ∀ g : X → ℝ≥0∞, Measurable g → ∫⁻ t, g (t j) ∂lam n = ∫⁻ y, g y ∂ν j := by
    intro n
    induction n with
    | zero =>
      intro j hj g hg
      obtain rfl : j = 0 := by omega
      have hg0 : Measurable (fun t : ℕ → X => g (t 0)) := hg.comp (measurable_pi_apply 0)
      rw [lint_lam 0 _ hg0]
      exact lintegral_congr fun z => lint_path_zero κ z hg0
    | succ n ih =>
      intro j hj g hg
      have hgj : Measurable (fun t : ℕ → X => g (t j)) := hg.comp (measurable_pi_apply j)
      rw [lint_lam (n+1) _ hgj]
      simp only [lint_path_succ κ n _ hgj]
      rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n+1 := by omega
        have : ∀ (z : X) (t : ℕ → X), (gl n (z, t)) (n+1) = z := fun z t => by simp [gl]
        simp only [this, lintegral_const, measure_univ, mul_one]
      · have : ∀ (z : X) (t : ℕ → X), (gl n (z, t)) j = t j := fun z t => by simp [gl, h]
        simp only [this]
        rw [lint_down n _ (hm2 n _ hgj), ← lint_lam n _ hgj]
        exact ih j h g hg
  have lam_ct : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g (ct n t) ∂lam (n+1) = ∫⁻ t, g t ∂lam n := by
    intro n g hg
    have hgc : Measurable (fun t : ℕ → X => g (ct n t)) := hg.comp (measurable_ct n)
    have e : ∀ (z w : X), ∫⁻ t, g (ct n (gl n (z, t))) ∂pathK κ n w = ∫⁻ t, g t ∂pathK κ n w := by
      intro z w
      refine lintegral_congr_ae ?_
      filter_upwards [path_const κ n w] with t ht
      congr 1
      funext j
      by_cases hj : j ≤ n
      · simp only [ct, gl, if_pos hj]
      · have h1 : n ≤ j := by omega
        simp only [ct, gl, if_neg hj, if_pos le_rfl, ht n le_rfl, ht j h1]
    rw [lint_lam (n+1) _ hgc]
    simp only [lint_path_succ κ n _ hgc, e]
    rw [lint_down n _ (hm2 n _ hg), ← lint_lam n _ hg]
  set ρ : ℕ → Measure (ℕ → X) := fun n => m⁻¹ • (lam n).withDensity (fun t => (w (t 0) : ℝ≥0∞)) with hρ
  have hW0m : Measurable (fun t : ℕ → X => (w (t 0) : ℝ≥0∞)) := hWm.comp (measurable_pi_apply 0)
  have lint_ρ : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g t ∂ρ n = m⁻¹ * ∫⁻ t, (w (t 0) : ℝ≥0∞) * g t ∂lam n := by
    intro n g hg
    rw [hρ]
    simp only [lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_withDensity_eq_lintegral_mul _ hW0m hg]
    rfl
  have hρprob : ∀ n, IsProbabilityMeasure (ρ n) := by
    intro n
    refine ⟨?_⟩
    have := lint_ρ n (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [lam_eval n 0 (Nat.zero_le _) _ hWm, ← hm, ENNReal.inv_mul_cancel hm0 hmtop]
  have hρct : ∀ n, (ρ (n+1)).map (ct n) = ρ n := by
    intro n
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgc : Measurable (fun t : ℕ → X => g (ct n t)) := hg.comp (measurable_ct n)
    rw [lintegral_map hg (measurable_ct n), lint_ρ (n+1) _ hgc, lint_ρ n _ hg]
    congr 1
    have e : ∀ t : ℕ → X, (w (t 0) : ℝ≥0∞) * g (ct n t) =
        (fun u : ℕ → X => (w (u 0) : ℝ≥0∞) * g u) (ct n t) := by
      intro t
      have : (ct n t) 0 = t 0 := by simp [ct]
      simp only [this]
    simp only [e]
    exact lam_ct n _ (hW0m.mul hg)
  obtain ⟨Q₀, hQ₀, hmarg, hcomp⟩ := IGBlueprint.Lib.N21_2.exists_compatible_sequence
    (X := fun _ : ℕ => ℕ → X) ρ (fun n => ct n) (fun n => measurable_ct n) hρct
  let Φ : (ℕ → ℕ → X) → (ℕ → X) := fun z j => z j j
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun j =>
    (measurable_pi_apply j).comp (measurable_pi_apply j)
  have hQΦ : ∀ᵐ z ∂Q₀, ∀ n, ct n (Φ z) = z n := by
    filter_upwards [hcomp] with z hz n
    have hdiag : ∀ j n, j ≤ n → z n j = z j j := by
      intro j n hjn
      induction n, hjn using Nat.le_induction with
      | base => rfl
      | succ n hjn ih =>
        rw [← ih, ← hz n]
        simp only [ct, if_pos hjn]
    funext j
    by_cases hj : j ≤ n
    · simp only [ct, if_pos hj, Φ]
      exact (hdiag j n hj).symm
    · simp only [ct, if_neg hj, Φ]
      have h1 : z n j = z (n+1) n := by
        conv_lhs => rw [← hz n]
        simp only [ct, if_neg hj]
      rw [← hz n]
      simp only [ct, if_neg hj, ite_self]
  set Q₁ : Measure (ℕ → X) := Q₀.map Φ with hQ₁
  set Q : Measure (ℕ → X) := Q₁.withDensity (fun x => m / (w (x 0) : ℝ≥0∞)) with hQ
  have hdm : Measurable (fun x : ℕ → X => m / (w (x 0) : ℝ≥0∞)) := measurable_const.div hW0m
  have lint_Q : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂Q = ∫⁻ x, m / (w (x 0) : ℝ≥0∞) * g x ∂Q₁ := by
    intro g hg
    rw [hQ, lintegral_withDensity_eq_lintegral_mul _ hdm hg]
    rfl
  have lint_Q₁ : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g → ∫⁻ x, g (ct n x) ∂Q₁ = ∫⁻ t, g t ∂ρ n := by
    intro n g hg
    have h1 : Measurable (fun x : ℕ → X => g (ct n x)) := hg.comp (measurable_ct n)
    rw [hQ₁, lintegral_map h1 hΦ, ← hmarg n, lintegral_map hg (measurable_pi_apply n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hQΦ] with z hz
    rw [hz n]
  have Qct : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g → ∫⁻ x, g (ct n x) ∂Q = ∫⁻ t, g t ∂lam n := by
    intro n g hg
    have h1 : Measurable (fun x : ℕ → X => g (ct n x)) := hg.comp (measurable_ct n)
    have hF : Measurable (fun y : ℕ → X => m / (w (y 0) : ℝ≥0∞) * g y) := hdm.mul hg
    have e : ∀ x : ℕ → X, m / (w (x 0) : ℝ≥0∞) * g (ct n x) =
        (fun y : ℕ → X => m / (w (y 0) : ℝ≥0∞) * g y) (ct n x) := by
      intro x
      have : (ct n x) 0 = x 0 := by simp [ct]
      simp only [this]
    rw [lint_Q _ h1]
    simp only [e]
    rw [lint_Q₁ n _ hF, lint_ρ n _ hF]
    have e' : ∀ t : ℕ → X, (w (t 0) : ℝ≥0∞) * (m / (w (t 0) : ℝ≥0∞) * g t) = m * g t := by
      intro t
      rw [← mul_assoc, ENNReal.mul_div_cancel (hW0 _) ENNReal.coe_ne_top]
    simp only [e']
    rw [lintegral_const_mul _ hg, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul]
  have Qeval : ∀ j (g : X → ℝ≥0∞), Measurable g → ∫⁻ x, g (x j) ∂Q = ∫⁻ y, g y ∂ν j := by
    intro j g hg
    have h1 : Measurable (fun t : ℕ → X => g (t j)) := hg.comp (measurable_pi_apply j)
    have e : ∀ x : ℕ → X, g (x j) = (fun t : ℕ → X => g (t j)) (ct j x) := by
      intro x; simp [ct]
    calc ∫⁻ x, g (x j) ∂Q = ∫⁻ x, (fun t : ℕ → X => g (t j)) (ct j x) ∂Q := lintegral_congr e
      _ = ∫⁻ t, g (t j) ∂lam j := Qct j _ h1
      _ = ∫⁻ y, g y ∂ν j := lam_eval j j le_rfl g hg
  refine ⟨Q, fun n => ?_, fun i f hf => ?_⟩
  · refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg (measurable_pi_apply n)]
    exact Qeval n g hg
  obtain ⟨v, hvpos, hvm, hvint⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite (ν (i+1)) (ε := 1) one_ne_zero
  have hVm : Measurable (fun z => (v z : ℝ≥0∞)) := hvm.coe_nnreal_ennreal
  have hV1 : Measurable (fun x : ℕ → X => (v (x (i+1)) : ℝ≥0∞)) := hVm.comp (measurable_pi_apply _)
  have hV0 : ∀ z, (v z : ℝ≥0∞) ≠ 0 := fun z => by
    simpa using (hvpos z).ne'
  set R : Measure (ℕ → X) := Q.withDensity (fun x => (v (x (i+1)) : ℝ≥0∞)) with hR
  have lint_R : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂ R = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * g x ∂Q := by
    intro g hg
    rw [hR, lintegral_withDensity_eq_lintegral_mul _ hV1 hg]
    rfl
  have hRfin : IsFiniteMeasure R := by
    refine ⟨?_⟩
    have := lint_R (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [Qeval (i+1) _ hVm]
    exact hvint.trans ENNReal.one_lt_top
  set K : Kernel (ℕ → X) X := (κ i).comap (fun x => x (i+1)) (measurable_pi_apply _) with hK
  have hKm : IsMarkovKernel K := by rw [hK]; infer_instance
  have hinner : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      Measurable (fun t : ℕ → X => ∫⁻ y, g (sw i t y) ∂κ i (t (i+1))) := by
    intro g hg
    exact Measurable.lintegral_kernel_prod_right (κ := K) (f := fun t y => g (sw i t y))
      (hg.comp (measurable_sw i))
  set M₁ : Measure (ℕ → X) := R.map (fl i) with hM₁
  set M₂ : Measure (ℕ → X) := (R ⊗ₘ K).map (fun a => sw i a.1 a.2) with hM₂
  have lint_M₁ : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂M₁ = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * g (fl i x) ∂Q := by
    intro g hg
    have h1 : Measurable (fun x : ℕ → X => g (fl i x)) := hg.comp (measurable_fl i)
    rw [hM₁, lintegral_map hg (measurable_fl i), lint_R _ h1]
  have lint_M₂ : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂M₂ = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, g (sw i x y) ∂κ i (x (i+1)) ∂Q := by
    intro g hg
    have h1 : Measurable (fun a : (ℕ → X) × X => g (sw i a.1 a.2)) := hg.comp (measurable_sw i)
    rw [hM₂, lintegral_map hg (measurable_sw i), Measure.lintegral_compProd h1]
    exact lint_R _ (hinner g hg)
  have hM₁fin : IsFiniteMeasure M₁ := by rw [hM₁]; infer_instance
  have hM : M₁ = M₂ := by
    refine ext_ct M₁ M₂ (i+1) fun n hn => ?_
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have hφc : Measurable (fun x : ℕ → X => φ (ct n x)) := hφ.comp (measurable_ct n)
    rw [lintegral_map hφ (measurable_ct n), lintegral_map hφ (measurable_ct n), lint_M₁ _ hφc,
      lint_M₂ _ hφc]
    have hi1 : ∀ x : ℕ → X, (ct n x) (i+1) = x (i+1) := fun x => by simp only [ct, if_pos hn]
    have e1 : ∀ x : ℕ → X, ct n (fl i x) = fl i (ct n x) := by
      intro x
      funext j
      have hin : i ≤ n := by omega
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [ct, fl, if_pos hj, if_pos h1, if_pos hin]
      · by_cases h2 : j ≤ n
        · simp only [ct, fl, if_neg hj, if_pos h2]
        · have h3 : ¬ n ≤ i := by omega
          simp only [ct, fl, if_neg hj, if_neg h2, if_neg h3]
    have e2 : ∀ (x : ℕ → X) (y : X), ct n (sw i x y) = sw i (ct n x) y := by
      intro x y
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [ct, sw, if_pos hj, if_pos h1]
      · by_cases h2 : j ≤ n
        · simp only [ct, sw, if_neg hj, if_pos h2]
        · have h3 : ¬ n ≤ i := by omega
          simp only [ct, sw, if_neg hj, if_neg h2, if_neg h3]
    have hF1 : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) * φ (fl i t)) :=
      hV1.mul (hφ.comp (measurable_fl i))
    have hF2 : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) *
        ∫⁻ y, φ (sw i t y) ∂κ i (t (i+1))) := hV1.mul (hinner φ hφ)
    have a1 : ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * φ (ct n (fl i x)) ∂Q =
        ∫⁻ t, (v (t (i+1)) : ℝ≥0∞) * φ (fl i t) ∂lam n := by
      rw [← Qct n _ hF1]
      refine lintegral_congr fun x => ?_
      simp only [e1, hi1]
    have a2 : ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, φ (ct n (sw i x y)) ∂κ i (x (i+1)) ∂Q =
        ∫⁻ t, (v (t (i+1)) : ℝ≥0∞) * ∫⁻ y, φ (sw i t y) ∂κ i (t (i+1)) ∂lam n := by
      rw [← Qct n _ hF2]
      refine lintegral_congr fun x => ?_
      simp only [e2, hi1]
    rw [a1, a2, lint_lam n _ hF1, lint_lam n _ hF2]
    refine lintegral_congr fun z => ?_
    have hg : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) * φ t) := hV1.mul hφ
    have := path_step κ i n hn z _ hg
    have f1 : ∀ t : ℕ → X, (fl i t) (i+1) = t (i+1) := fun t => by
      simp only [fl, if_neg (show ¬ i+1 ≤ i by omega)]
    have f2 : ∀ (t : ℕ → X) (y : X), (sw i t y) (i+1) = t (i+1) := fun t y => by
      simp only [sw, if_neg (show ¬ i+1 ≤ i by omega)]
    simp only [f1, f2] at this
    rw [this]
    refine lintegral_congr fun t => ?_
    exact lintegral_const_mul _ (hφ.comp (measurable_sw_right i t))
  set F₀ : (ℕ → X) → ℝ≥0∞ := fun x => f (fun k => x (i+1+k), x i) * ((v (x (i+1)) : ℝ≥0∞))⁻¹ with hF₀
  have htail : Measurable (fun x : ℕ → X => fun k => x (i+1+k)) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  have hF₀m : Measurable F₀ := (hf.comp (htail.prodMk (measurable_pi_apply i))).mul hV1.inv
  have hcancel : ∀ (z : X) (a : ℝ≥0∞), (v z : ℝ≥0∞) * (a * (v z : ℝ≥0∞)⁻¹) = a := by
    intro z a
    rw [mul_comm a, ← mul_assoc, ENNReal.mul_inv_cancel (hV0 z) ENNReal.coe_ne_top, one_mul]
  have s1 : ∀ x : ℕ → X, (fun k => (fl i x) (i+1+k)) = fun k => x (i+1+k) := by
    intro x; funext k
    simp only [fl, if_neg (show ¬ i+1+k ≤ i by omega)]
  have s2 : ∀ (x : ℕ → X) (y : X), (fun k => (sw i x y) (i+1+k)) = fun k => x (i+1+k) := by
    intro x y; funext k
    simp only [sw, if_neg (show ¬ i+1+k ≤ i by omega)]
  have s3 : ∀ x : ℕ → X, (fl i x) i = x i := fun x => by simp [fl]
  have s4 : ∀ x : ℕ → X, (fl i x) (i+1) = x (i+1) := fun x => by
    simp only [fl, if_neg (show ¬ i+1 ≤ i by omega)]
  have s5 : ∀ (x : ℕ → X) (y : X), (sw i x y) i = y := fun x y => by simp [sw]
  have s6 : ∀ (x : ℕ → X) (y : X), (sw i x y) (i+1) = x (i+1) := fun x y => by
    simp only [sw, if_neg (show ¬ i+1 ≤ i by omega)]
  have key := congrArg (fun P : Measure (ℕ → X) => ∫⁻ x, F₀ x ∂P) hM
  simp only [lint_M₁ F₀ hF₀m, lint_M₂ F₀ hF₀m] at key
  have k1 : ∀ x : ℕ → X, (v (x (i+1)) : ℝ≥0∞) * F₀ (fl i x) = f (fun k => x (i+1+k), x i) := by
    intro x
    simp only [hF₀, s1, s3, s4, hcancel]
  have k2 : ∀ x : ℕ → X, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, F₀ (sw i x y) ∂κ i (x (i+1)) =
      ∫⁻ y, f (fun k => x (i+1+k), y) ∂κ i (x (i+1)) := by
    intro x
    have hfm : Measurable (fun y : X => f (fun k => x (i+1+k), y)) := hf.comp measurable_prodMk_left
    simp only [hF₀, s2, s5, s6]
    rw [lintegral_mul_const _ hfm, hcancel]
  simp only [k1, k2] at key
  exact key

/-! ## Conditional laws and growth -/

theorem markov_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] (ν : Measure X)
    (K : X → Measure Y) (hK : AEMeasurable K ν) (hp : ∀ᵐ x ∂ν, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂ν, κ x = K x := by
  have hm := hK.measurable_mk
  have hs : MeasurableSet {x | hK.mk K x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let κ : Kernel X Y :=
    ⟨fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y),
      Measurable.ite hs hm measurable_const⟩
  have hκ : ∀ x, κ x = if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y) :=
    fun _ => rfl
  refine ⟨κ, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact h
    · exact measure_univ
  · filter_upwards [hK.ae_eq_mk, hp] with x hx hpx
    rw [hκ, ← hx, if_pos hpx.measure_univ]

theorem setLintegral_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F P) (g : X → ℝ≥0∞) (hg : AEMeasurable g (P.map F)) (A : Set X) (hA : MeasurableSet A) :
    ∫⁻ x in A, g x ∂P.map F = ∫⁻ ω in F ⁻¹' A, g (F ω) ∂P := by
  have h1 : (P.map F).restrict A = (P.restrict (F ⁻¹' A)).map F :=
    Measure.restrict_map_of_aemeasurable hF hA
  have h2 : AEMeasurable g ((P.restrict (F ⁻¹' A)).map F) := h1 ▸ hg.restrict
  rw [h1, lintegral_map' h2 hF.restrict]

theorem given_unique {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] [Nonempty Y] (P : Measure Ω) (F : Ω → X) (G : Ω → Y)
    (K₁ K₂ : X → Measure Y) [IsFiniteMeasure (P.map F)] (h₁ : Given P F G K₁) (h₂ : Given P F G K₂) :
    ∀ᵐ x ∂P.map F, K₁ x = K₂ x := by
  obtain ⟨κ₁, hm₁, e₁⟩ := markov_version _ K₁ h₁.2.2.1 h₁.2.2.2.1
  obtain ⟨κ₂, hm₂, e₂⟩ := markov_version _ K₂ h₂.2.2.1 h₂.2.2.2.1
  have key : ∀ (K : X → Measure Y) (κ : Kernel X Y) [IsMarkovKernel κ], Given P F G K →
      (∀ᵐ x ∂P.map F, κ x = K x) → ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      (P.map F ⊗ₘ κ) (A ×ˢ B) = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    intro K κ _ h e A B hA hB
    have hKB : AEMeasurable (fun x => K x B) (P.map F) :=
      (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
    rw [Measure.compProd_apply_prod hA hB, h.2.2.2.2 A B hA hB,
      ← setLintegral_law P F h.1 _ hKB A hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e] with x hx
    rw [hx]
  have heq : P.map F ⊗ₘ κ₁ = P.map F ⊗ₘ κ₂ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [key K₁ κ₁ h₁ e₁ A B hA hB, key K₂ κ₂ h₂ e₂ A B hA hB]
  have := Kernel.ae_eq_of_compProd_eq heq
  filter_upwards [this, e₁, e₂] with x hx h1 h2
  rw [← h1, ← h2, hx]

theorem given_bind {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω)
    (F : Ω → X) (G : Ω → Y) (K : X → Measure Y) (h : Given P F G K) : P.map G = (P.map F).bind K := by
  ext B hB
  rw [Measure.bind_apply hB h.2.2.1, Measure.map_apply_of_aemeasurable h.2.1 hB]
  have hKB : AEMeasurable (fun x => K x B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  have := h.2.2.2.2 univ B MeasurableSet.univ hB
  rw [← setLintegral_law P F h.1 _ hKB univ MeasurableSet.univ, Measure.restrict_univ] at this
  simp only [mem_univ, true_and] at this
  exact this

theorem ae_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K m) {P : Y → Prop} (h : ∀ᵐ y ∂m.bind K, P y) : ∀ᵐ x ∂m, ∀ᵐ y ∂K x, P y := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN hK,
    lintegral_eq_zero_iff' (by exact (Measure.measurable_coe hN).comp_aemeasurable hK)] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

/-- Growth to `u` is growth to `s₁` followed by growth to `u` (from `grows` and `restarts`). -/
theorem growth_semigroup (p : PairParameters) (I : AnnularCut) (s₁ u : ℝ)
    [IsProbabilityMeasure (I.gaussian p)]
    (hF : I.grows p s₁ (I.unselectedGrowth p s₁)) (hG : I.grows p u (I.unselectedGrowth p u))
    (hr : I.restarts p s₁) (hu : u ∈ Ioo 0 s₁)
    (hJ : ∀ᵐ J ∂I.growthLaw p s₁, J.separated ∧ J.grows p u (J.unselectedGrowth p u))
    (B : Set AnnularCut) (hB : MeasurableSet B) :
    I.growthLaw p u B = ∫⁻ J, J.growthLaw p u B ∂I.growthLaw p s₁ := by
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have : Nonempty (Fld I.window) := ⟨0⟩
  obtain ⟨K₁, hK₁, hR₁⟩ := hF.2.2
  obtain ⟨K₂, hK₂, hR₂⟩ := hr.2 u hu
  have hfin : IsFiniteMeasure ((I.gaussian p).map (I.unselectedGrowth p s₁)) := inferInstance
  have h12 := given_unique _ _ _ K₁ K₂ hK₁ hK₂
  have hbind := given_bind _ _ _ K₂ hK₂
  rw [Measure.map_id] at hbind
  have hGm : AEMeasurable (I.unselectedGrowth p u) (I.gaussian p) := hG.1
  have hae : ∀ᵐ J ∂I.growthLaw p s₁, ∀ᵐ h ∂K₂ J,
      I.unselectedGrowth p u h = hGm.mk (I.unselectedGrowth p u) h := by
    have h0 := hGm.ae_eq_mk
    generalize hGm.mk (I.unselectedGrowth p u) = g at h0 ⊢
    rw [hbind] at h0
    exact ae_of_bind _ K₂ hK₂.2.2.1 h0
  have hL : I.growthLaw p u B = ∫⁻ J, K₂ J (hGm.mk (I.unselectedGrowth p u) ⁻¹' B) ∂I.growthLaw p s₁ := by
    have hB' := hGm.measurable_mk hB
    unfold AnnularCut.growthLaw
    rw [Measure.map_congr hGm.ae_eq_mk, Measure.map_apply hGm.measurable_mk hB]
    refine (congrArg (fun m : Measure (Fld I.window) =>
      m (hGm.mk (I.unselectedGrowth p u) ⁻¹' B)) hbind).trans ?_
    exact Measure.bind_apply hB' hK₂.2.2.1
  rw [hL]
  refine lintegral_congr_ae ?_
  have h12' : ∀ᵐ J ∂I.growthLaw p s₁, K₁ J = K₂ J := h12
  have hR₁' : ∀ᵐ J ∂I.growthLaw p s₁, HasLawOn (K₁ J) (restrictField J.window) (J.gaussian p) ∧
      (J.separated → J.twoGraphs p (J.experiment p)) := hR₁
  have hR₂' : ∀ᵐ J ∂I.growthLaw p s₁, J.separated →
      ∀ᵐ h ∂K₂ J, I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h) := hR₂
  filter_upwards [hJ, h12', hR₁', hR₂', hae] with J hJJ h12J h1J h2J haeJ
  have hlaw : HasLawOn (K₂ J) (restrictField J.window) (J.gaussian p) := h12J ▸ h1J.1
  have hFJ : AEMeasurable (J.unselectedGrowth p u) ((K₂ J).map (restrictField J.window)) := by
    rw [hlaw.2]; exact hJJ.2.1
  have hcomp : AEMeasurable (J.unselectedGrowth p u ∘ restrictField J.window) (K₂ J) :=
    hFJ.comp_aemeasurable hlaw.1
  have e : J.growthLaw p u = (K₂ J).map (J.unselectedGrowth p u ∘ restrictField J.window) := by
    unfold AnnularCut.growthLaw
    rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hFJ hlaw.1]
  rw [e, Measure.map_apply_of_aemeasurable hcomp hB]
  refine measure_congr ?_
  filter_upwards [h2J hJJ.1, haeJ] with h h2 h3
  change (hGm.mk (I.unselectedGrowth p u) h ∈ B) =
    (J.unselectedGrowth p u (restrictField J.window h) ∈ B)
  rw [← h3, h2]

/-! ## Geometry and the slope -/

theorem cut_geometry (M : OuterObservation) (hM : M.good) (I : AnnularCut) (hI : I.marked) (hIM : I.outer = M)
    (hd : Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)) ≤
      8*Real.exp (-I.modulus)) :
    pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧
      ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧ ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z := by
  obtain ⟨-, hsub, -, -, -, -, -, ⟨e, he, hstub, -⟩, -⟩ := hI
  rw [hIM] at hsub
  have hbij : BijOn M.diskChart disc M.region := hM.2.2.2.1.1.2.2.1
  have hpole : pole ∉ M.region := by
    intro h
    have h1 : pole ∈ (M.paths.1.trace ∪ M.paths.2.trace)ᶜ :=
      connectedComponentIn_subset _ _ h
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hM.1⟩)
  have h0 : pt 0 ∈ I.fill := by
    have h1 : pt 0 ∈ I.stub.trace := by
      rw [hstub]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, N27_1.PrefixState.start_prefixTo he I.time⟩
    intro h2
    exact (connectedComponentIn_subset _ _ h2) h1
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
  have key : ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧ M.diskChart (pt v) = z ∧
      v ∈ (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill) := by
    intro z hz
    have hzp : z ≠ pole := fun h => hpole (h ▸ hsub hz)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn (hsub hz)
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨v, hv, hfx, w, ?_, ?_⟩
    · change pt w ∈ I.fill
      rw [show pt w = z from hw]; exact hz
    · have hex : ∃ x, x ∈ disc ∧ M.diskChart x = pt w :=
        ⟨pt v, ⟨v, hv, rfl⟩, hfx.trans hw.symm⟩
      have hsp := Classical.epsilon_spec hex
      have hinv : InverseOn M.diskChart disc (pt w) = pt v :=
        hbij.injOn hsp.1 ⟨v, hv, rfl⟩ (hsp.2.trans (hw.trans hfx.symm))
      change value (InverseOn M.diskChart disc (pt w)) = v
      rw [hinv]
      rfl
  have hbdd : Bornology.IsBounded ((localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn (hsub hw)
    have hex : ∃ x, x ∈ disc ∧ M.diskChart x = pt w := ⟨x, hx, hfx⟩
    have hsp := Classical.epsilon_spec hex
    obtain ⟨v, hv, hv'⟩ := hsp.1
    change value (InverseOn M.diskChart disc (pt w)) ∈ D
    rw [show InverseOn M.diskChart disc (pt w) = pt v from hv'.symm]
    exact hv
  have h0S : (0 : ℂ) ∈ (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill) := by
    obtain ⟨v, hv, hfv, hvS⟩ := key _ h0
    have : pt v = pt 0 := hbij.injOn ⟨v, hv, rfl⟩ ⟨0, h0D, rfl⟩ (hfv.trans hM.2.2.1.symm)
    rwa [OnePoint.coe_injective this] at hvS
  refine ⟨h0, hsub, fun z hz => ?_⟩
  obtain ⟨v, hv, hfv, hvS⟩ := key z hz
  refine ⟨v, hv, ?_, hfv⟩
  have := (Metric.dist_le_diam_of_mem hbdd hvS h0S).trans hd
  rwa [dist_zero_right] at this

theorem normal_map (μ : Measure ℝ) (v : ℝ) (h : NormalAt μ 0 v) : μ = gaussianReal 0 v.toNNReal := by
  have := h.1
  refine Measure.ext_of_charFun ?_
  funext t
  have h1 := h.2.2 t
  rw [charFun_apply_real, charFun_gaussianReal]
  have h2 : ∀ x : ℝ, Complex.exp (t * x * Complex.I) = cis (t*x) := by
    intro x
    unfold cis
    push_cast
    ring_nf
  simp only [h2, h1, charGaussian]
  congr 1
  rw [Real.coe_toNNReal _ h.2.1]
  push_cast
  ring

end Free

/-- A conditional law read on test functions. -/
theorem xw_given_lintegral {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hF : Measurable F) (hG : Measurable G) {φ : X → ℝ≥0∞}
    (hφ : Measurable φ) {B : Set Y} (hB : MeasurableSet B) :
    ∫⁻ ω in G ⁻¹' B, φ (F ω) ∂P = ∫⁻ a, φ a * K a B ∂P.map F := by
  obtain ⟨-, -, hK, -, hI⟩ := h
  have hKB : AEMeasurable (fun a => K a B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable hK
  have e : (P.restrict (G ⁻¹' B)).map F = (P.map F).withDensity (fun a => K a B) := by
    ext A hA
    rw [Measure.map_apply hF hA, Measure.restrict_apply (hF hA), withDensity_apply _ hA,
      Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
    · exact hI A B hA hB
    · rw [← Measure.restrict_map hF hA]
      exact hKB.restrict
  calc ∫⁻ ω in G ⁻¹' B, φ (F ω) ∂P = ∫⁻ a, φ a ∂(P.restrict (G ⁻¹' B)).map F :=
        (lintegral_map hφ hF).symm
    _ = ∫⁻ a, φ a ∂(P.map F).withDensity (fun a => K a B) := by rw [e]
    _ = ∫⁻ a, ((fun a => K a B) * φ) a ∂P.map F :=
        lintegral_withDensity_eq_lintegral_mul₀ hKB hφ.aemeasurable
    _ = ∫⁻ a, φ a * K a B ∂P.map F := lintegral_congr fun a => mul_comm _ _

theorem xw_map_withDensity {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω)
    {F : Ω → X} (hF : Measurable F) {w : X → ℝ≥0∞} (hw : AEMeasurable w (P.map F)) :
    (P.withDensity fun ω => w (F ω)).map F = (P.map F).withDensity w := by
  ext A hA
  rw [Measure.map_apply hF hA, withDensity_apply _ (hF hA), withDensity_apply _ hA,
    Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
  rw [← Measure.restrict_map hF hA]
  exact hw.restrict

/-- A conditional law does not change under a density that is read from the condition. -/
theorem xw_given_withDensity {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hF : Measurable F) (hG : Measurable G) {w : X → ℝ≥0∞}
    (hw : Measurable w) : Given (P.withDensity fun ω => w (F ω)) F G K := by
  have hm : (P.withDensity fun ω => w (F ω)).map F = (P.map F).withDensity w :=
    xw_map_withDensity P hF hw.aemeasurable
  have hac : (P.map F).withDensity w ≪ P.map F := withDensity_absolutelyContinuous _ _
  refine ⟨hF.aemeasurable, hG.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [hm]; exact h.2.2.1.mono_ac hac
  · rw [hm]; exact hac.ae_le h.2.2.2.1
  have hKB : AEMeasurable (fun a => K a B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  have l : (P.withDensity fun ω => w (F ω)) {ω | F ω ∈ A ∧ G ω ∈ B}
      = ∫⁻ a, A.indicator w a * K a B ∂P.map F := by
    have e : {ω | F ω ∈ A ∧ G ω ∈ B} = F ⁻¹' A ∩ G ⁻¹' B := rfl
    rw [← xw_given_lintegral h hF hG (hw.indicator hA) hB, e,
      withDensity_apply _ ((hF hA).inter (hG hB)), ← Measure.restrict_restrict (hF hA),
      ← lintegral_indicator (hF hA)]
    rfl
  rw [l]
  refine Eq.trans ?_ (lintegral_map' (f := fun a => K a B) (g := F) ?_ hF.aemeasurable)
  swap
  · rw [← Measure.restrict_map hF hA, hm]
    exact (hKB.mono_ac hac).restrict
  rw [← Measure.restrict_map hF hA, hm, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hKB.restrict, ← lintegral_indicator hA]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ A
  · simp [ha]
  · simp [ha]

/-- A Markov version of an almost everywhere probability kernel. -/
theorem xw_kernel {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Nonempty β]
    (μ : Measure α) (K : α → Measure β) (hK : AEMeasurable K μ)
    (hp : ∀ᵐ a ∂μ, IsProbabilityMeasure (K a)) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ∀ᵐ a ∂μ, κ a = K a := by
  set K' := hK.mk K
  have hm : Measurable K' := hK.measurable_mk
  have hS : MeasurableSet {a | K' a univ = 1} :=
    (measurableSet_singleton 1).preimage ((Measure.measurable_coe MeasurableSet.univ).comp hm)
  set f : α → Measure β := fun a =>
    if K' a univ = 1 then K' a else Measure.dirac (Classical.arbitrary β) with hf
  have hfm : Measurable f := Measurable.ite hS hm measurable_const
  refine ⟨⟨f, hfm⟩, ⟨fun a => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (f a)
    by_cases h : K' a univ = 1
    · rw [hf]; simp only [h, if_true]; exact ⟨h⟩
    · rw [hf]; simp only [h, if_false]; infer_instance
  · filter_upwards [hK.ae_eq_mk, hp] with a h1 h2
    have h : K' a univ = 1 := by
      show (hK.mk K a) univ = 1
      rw [← h1]; exact h2.measure_univ
    show f a = K a
    rw [hf]; simp only [h, if_true]; exact h1.symm

/-- The chain read down `d` steps: a function of the cut `i` becomes, against every function of the
tail from `i + d` on, a function of the cut `i + d`. -/
theorem xw_descend {α : Type} [MeasurableSpace α] (Q : Measure (ℕ → α)) (κ : ℕ → Kernel α α)
    [∀ i, IsMarkovKernel (κ i)]
    (hQ : ∀ i (f : (ℕ → α) × α → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q = ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂κ i (I (i+1)) ∂Q)
    (d : ℕ) : ∀ (i : ℕ) (h : α → ℝ≥0∞), Measurable h → ∃ h' : α → ℝ≥0∞, Measurable h' ∧
      ∀ F : (ℕ → α) → ℝ≥0∞, Measurable F →
        ∫⁻ I, F (fun k => I (i+d+k)) * h (I i) ∂Q
          = ∫⁻ I, F (fun k => I (i+d+k)) * h' (I (i+d)) ∂Q := by
  induction d with
  | zero => exact fun i h hh => ⟨h, hh, fun F _ => rfl⟩
  | succ d ih =>
    intro i h hh
    set h1 : α → ℝ≥0∞ := fun J => ∫⁻ x, h x ∂κ i J with hh1
    have h1m : Measurable h1 := hh.lintegral_kernel
    obtain ⟨h', h'm, H⟩ := ih (i+1) h1 h1m
    refine ⟨h', h'm, fun F hF => ?_⟩
    have e : i+(d+1) = i+1+d := by omega
    set f : (ℕ → α) × α → ℝ≥0∞ := fun a => F (fun k => a.1 (d+k)) * h a.2 with hf
    have hfm : Measurable f :=
      (hF.comp ((Measurable.of_eval fun k => measurable_pi_apply (d+k)).comp measurable_fst)).mul
        (hh.comp measurable_snd)
    have step := hQ i f hfm
    have a1 : ∀ I : ℕ → α, (fun k => I (i+1+(d+k))) = fun k => I (i+(d+1)+k) := by
      intro I; funext k; congr 1; omega
    simp only [hf, a1] at step
    rw [step]
    have a2 : ∀ I : ℕ → α, ∫⁻ J, F (fun k => I (i+(d+1)+k)) * h J ∂κ i (I (i+1))
        = F (fun k => I (i+(d+1)+k)) * h1 (I (i+1)) := fun I => lintegral_const_mul _ hh
    simp only [a2]
    rw [e]
    exact H F hF

/-! ### The wiring -/

/-- The pair laws of the free chain. (A step of `chainCoupling_of`.) -/
theorem chain_hpair (p : PairParameters) {M : OuterObservation} {s : ℕ → ℝ} {ν : ℕ → Measure AnnularCut}
    {Q : Measure (ℕ → AnnularCut)}
    (κ : ℕ → Kernel AnnularCut AnnularCut) (hκm : ∀ i, IsMarkovKernel (κ i))
    (hκe : ∀ i, ∀ᵐ I ∂ν (i+1), κ i I = I.growthLaw p (s i)) (hQe : ∀ n, Q.map (fun x => x n) = ν n)
    (hQm : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q = ∫⁻ x, ∫⁻ y, f (fun k => x (i+1+k), y) ∂κ i (x (i+1)) ∂Q)
    (hbindν : ∀ i n, i < n → ν i = (ν n).bind (fun I => I.growthLaw p (s i)))
    (hKν : ∀ i n, i < n → AEMeasurable (fun I => I.growthLaw p (s i)) (ν n))
    (hsemi : ∀ i n, i+1 < n → ∀ᵐ I ∂ν n, I.growthLaw p (s i) =
      (I.growthLaw p (s (i+1))).bind (fun J => J.growthLaw p (s i)))
    (hGν : ∀ n, ∀ᵐ I ∂ν n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub)
    (hsmono : StrictMono s)
    (meas : ∀ (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (c : ℝ), 0 < c →
      (∀ᵐ I ∂lam', I.marked ∧ I.separated ∧ I.outer = M ∧ c < I.modulus) →
      AEMeasurable (fun I => I.growthLaw p c) lam' ∧ AEMeasurable (fun I => I.successProbability p) lam')
    (hspos : ∀ n, 0 < s n) :
    ∀ d i (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
    ∫⁻ x, Φ (x (i+1+d), x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν (i+1+d) := by
  intro d
  induction d with
  | zero =>
    intro i Φ hΦ
    have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
      Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
        (f := fun a y => Φ (a.1, y))
        (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have h1 := hQm i (fun a => Φ (a.1 0, a.2))
      (hΦ.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
    simp only [Nat.add_zero] at h1 ⊢
    have h2 : ∫⁻ x, ∫⁻ y, Φ (x (i+1), y) ∂κ i (x (i+1)) ∂Q =
        ∫⁻ I, ∫⁻ y, Φ (I, y) ∂κ i I ∂ν (i+1) := by
      rw [← hQe (i+1)]
      exact (lintegral_map (hΦ'.comp (measurable_id.prodMk measurable_id))
        (measurable_pi_apply (i+1))).symm
    rw [h1, h2]
    refine lintegral_congr_ae ?_
    filter_upwards [hκe i] with I hI
    rw [hI]
  | succ d ih =>
    intro i Φ hΦ
    have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
      Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
        (f := fun a y => Φ (a.1, y))
        (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have h1 := hQm i (fun a => Φ (a.1 (d+1), a.2))
      (hΦ.comp (((measurable_pi_apply (d+1)).comp measurable_fst).prodMk measurable_snd))
    have e : i+1+(d+1) = i+1+1+d := by omega
    have h2 := ih (i+1) _ hΦ'
    rw [← e] at h2
    rw [h1, h2]
    have hin : i+1 < i+1+(d+1) := by omega
    refine lintegral_congr_ae ?_
    have h3 : ∀ᵐ I ∂ν (i+1+(d+1)), ∀ᵐ J ∂I.growthLaw p (s (i+1)), κ i J = J.growthLaw p (s i) := by
      have h4 := hκe i
      rw [hbindν (i+1) (i+1+(d+1)) hin] at h4
      exact Free.ae_of_bind _ _ (hKν (i+1) _ hin) h4
    filter_upwards [h3, hsemi i _ hin, hGν (i+1+(d+1))] with I h3I h4I h5I
    have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
      obtain ⟨hprob, hJ⟩ := h5I (i+1) hin
      refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsmono (Nat.lt_succ_self i)⟩
    have hΦI : Measurable (fun y : AnnularCut => Φ (I, y)) := hΦ.comp measurable_prodMk_left
    rw [h4I, Measure.lintegral_bind hKi hΦI.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [h3I] with J hJ
    rw [hJ]

/-- Each cut of the chain given a deeper one. (A step of `chainCoupling_of`.) -/
theorem chain_hgiven (p : PairParameters) {M : OuterObservation} {s : ℕ → ℝ} {ν : ℕ → Measure AnnularCut}
    {Q : Measure (ℕ → AnnularCut)}
    (hQe : ∀ n, Q.map (fun x => x n) = ν n) (hKν : ∀ i n, i < n → AEMeasurable (fun I => I.growthLaw p (s i)) (ν n))
    (hGν : ∀ n, ∀ᵐ I ∂ν n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub)
    (hpair' : ∀ i n, i < n → ∀ (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x n, x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν n) :
    ∀ i n, i < n → Given Q (fun x => x n) (fun x => x i) (fun J => J.growthLaw p (s i)) := by
  intro i n hin
  have hKν : AEMeasurable (fun I => I.growthLaw p (s i)) (ν n) := hKν i n hin
  refine ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply i).aemeasurable, ?_, ?_, ?_⟩
  · rw [hQe n]; exact hKν
  · rw [hQe n]; exact (hGν n).mono fun I h => (h i hin).1
  intro A B hA hB
  have h1 := hpair' i n hin ((A ×ˢ B).indicator 1) (measurable_one.indicator (hA.prod hB))
  have e1 : ∫⁻ x, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (x n, x i) ∂Q =
      Q {x | x n ∈ A ∧ x i ∈ B} := by
    have hm : Measurable (fun x : ℕ → AnnularCut => (x n, x i)) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply i)
    have : MeasurableSet {x : ℕ → AnnularCut | x n ∈ A ∧ x i ∈ B} := hm (hA.prod hB)
    rw [← lintegral_indicator_one this]
    refine lintegral_congr fun x => ?_
    simp only [indicator_apply, mem_prod, mem_setOf_eq, Pi.one_apply]
  have e2 : ∀ I : AnnularCut, ∫⁻ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J)
      ∂I.growthLaw p (s i) = A.indicator (fun I => I.growthLaw p (s i) B) I := by
    intro I
    by_cases hI : I ∈ A
    · rw [indicator_of_mem hI, ← lintegral_indicator_one hB]
      refine lintegral_congr fun J => ?_
      simp only [indicator_apply, mem_prod, hI, true_and, Pi.one_apply]
    · rw [indicator_of_notMem hI]
      have : ∀ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) = 0 := fun J =>
        indicator_of_notMem (fun h => hI h.1) _
      simp only [this, lintegral_zero]
  rw [e1] at h1
  rw [h1]
  simp only [e2]
  have hKB : AEMeasurable (fun I => I.growthLaw p (s i) B) (Q.map fun x => x n) := by
    rw [hQe n]; exact (Measure.measurable_coe hB).comp_aemeasurable hKν
  rw [lintegral_indicator hA, ← hQe n]
  exact Free.setLintegral_law Q (fun x => x n) (measurable_pi_apply n).aemeasurable _ hKB A hA

end IGBlueprint.Root80_5

end

end

end

end

end

end

end
