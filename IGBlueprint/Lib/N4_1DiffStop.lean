import IGBlueprint.Lib.N4_1DiffOne
import IGBlueprint.Lib.N2_2Fam

/-! # Node 4.1, fact 5: the stops that protect a compact set

`Guard D T`: `T` is a stop of the completed filtration, below the lifetime, up to which the points of
`D` stay at a deterministic distance from the hull and the coordinates are bounded. A guard gives a
protected stop of every test on `D` (`Guard.isProt`); guards are stable under maxima, under minima
with stops, and under smaller sets. `exists_guards`: a sequence of compact sets with guards that
exhausts the times before the lifetime. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- The points of `D` are protected up to time `t`, with the constants `δ`, `R`, `N`. -/
def SafeTo (w : Word) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (D : Set ℂ) (δ R N : ℝ) (t : ℝ≥0) (ω : Ω) :
    Prop :=
  (t : ℝ≥0∞) < drvζ X ω ∧ (t : ℝ) ≤ N ∧
    (∀ s ≤ t, |drvW X s ω| ≤ R ∧ |B s ω| ≤ R ∧ (∀ i, |drvL w X i s ω| ≤ R) ∧ ∀ i, |drvR w X i s ω| ≤ R) ∧
    ∀ z ∈ D, (∃ u, IsForwardSol (rpath (drvW X · ω)) z t u) ∧ δ ≤ (fwdMap (rpath (drvW X · ω)) t z).im

omit mΩ in
theorem SafeTo.mono_const {D : Set ℂ} {δ R N δ' R' N' : ℝ} {t : ℝ≥0} {ω : Ω}
    (h : SafeTo w X B D δ R N t ω) (h1 : δ' ≤ δ) (h2 : R ≤ R') (h3 : N ≤ N') :
    SafeTo w X B D δ' R' N' t ω :=
  ⟨h.1, h.2.1.trans h3, fun s hs => ⟨(h.2.2.1 s hs).1.trans h2, (h.2.2.1 s hs).2.1.trans h2,
    fun i => ((h.2.2.1 s hs).2.2.1 i).trans h2, fun i => ((h.2.2.1 s hs).2.2.2 i).trans h2⟩,
    fun z hz => ⟨(h.2.2.2 z hz).1, h1.trans (h.2.2.2 z hz).2⟩⟩

/-- `T` is a stop that protects the set `D`. -/
def Guard (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (w : Word) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ)
    (D : Set ℂ) (T : Ω → ℝ≥0) : Prop :=
  IsStoppingTime (filt F P) (stopE T) ∧ ∃ δ R N : ℝ, 0 < δ ∧ ∀ᵐ ω ∂P, SafeTo w X B D δ R N (T ω) ω

theorem Guard.mono {D D' : Set ℂ} {T : Ω → ℝ≥0} (h : Guard P F w X B D T) (hD : D' ⊆ D) :
    Guard P F w X B D' T := by
  obtain ⟨h1, δ, R, N, hδ, h2⟩ := h
  refine ⟨h1, δ, R, N, hδ, ?_⟩
  filter_upwards [h2] with ω hω
  exact ⟨hω.1, hω.2.1, hω.2.2.1, fun z hz => hω.2.2.2 z (hD hz)⟩

theorem Guard.sup {D : Set ℂ} {T T' : Ω → ℝ≥0} (h : Guard P F w X B D T) (h' : Guard P F w X B D T') :
    Guard P F w X B D fun ω => T ω ⊔ T' ω := by
  obtain ⟨h1, δ, R, N, hδ, h2⟩ := h
  obtain ⟨h1', δ', R', N', hδ', h2'⟩ := h'
  refine ⟨?_, min δ δ', max R R', max N N', lt_min hδ hδ', ?_⟩
  · have e : (stopE fun ω => T ω ⊔ T' ω) = fun ω => max (stopE T ω) (stopE T' ω) :=
      funext fun ω => ENNReal.coe_max _ _
    rw [e]
    exact h1.max h1'
  · filter_upwards [h2, h2'] with ω hω hω'
    have a := hω.mono_const (min_le_left δ δ') (le_max_left R R') (le_max_left N N')
    have b := hω'.mono_const (min_le_right δ δ') (le_max_right R R') (le_max_right N N')
    show SafeTo w X B D _ _ _ (max (T ω) (T' ω)) ω
    rcases max_choice (T ω) (T' ω) with e | e <;> rw [e]
    exacts [a, b]

theorem Guard.inf {D : Set ℂ} (hD : D ⊆ QuantumZipper.H) {T S : Ω → ℝ≥0} (hC : Ev q w P F X B)
    (h : Guard P F w X B D T) (hS : IsStoppingTime (filt F P) (stopE S)) (hle : ∀ᵐ ω ∂P, S ω ≤ T ω) :
    Guard P F w X B D S := by
  obtain ⟨h1, δ, R, N, hδ, h2⟩ := h
  refine ⟨hS, δ, R, N, hδ, ?_⟩
  filter_upwards [h2, hle, (evol hC).2.2.2.2] with ω hω hSω hP
  have hle' : (S ω : ℝ) ≤ T ω := by exact_mod_cast hSω
  refine ⟨lt_of_le_of_lt (by exact_mod_cast hSω) hω.1, hle'.trans hω.2.1,
    fun s hs => hω.2.2.1 s (hs.trans hSω), fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := (hω.2.2.2 z hz).1
    exact ⟨u, Ito.isForwardSol_of_le hu (S ω).coe_nonneg hle'⟩
  · have hanti := antitoneOn_im_fwdMap_of_continuousOn (T ω).coe_nonneg
      (Ito.continuousOn_rpath hP.2.2.2.1 hω.1) (hD hz) (hω.2.2.2 z hz).1
    exact (hω.2.2.2 z hz).2.trans
      (hanti ⟨(S ω).coe_nonneg, hle'⟩ ⟨(T ω).coe_nonneg, le_rfl⟩ hle')

/-- A guard of the support is a protected stop of the test. -/
theorem Guard.isProt {D : Set ℂ} {T : Ω → ℝ≥0} (h : Guard P F w X B D T) (hC : Ev q w P F X B)
    {ψ : HTest} (hψ : tsupport ψ ⊆ D) : ∃ G δ R N, IsProt P F q w X B ψ T G δ R N := by
  obtain ⟨h1, δ, R, N, hδ, h2⟩ := h
  obtain ⟨G, hG⟩ := exists_isProt hC (ψ := ψ) h1 (R := R) (N := N) hδ (by
    filter_upwards [h2] with ω hω
    exact ⟨hω.1, hω.2.1, hω.2.2.1, fun z hz => hω.2.2.2 z (hψ hz)⟩)
  exact ⟨G, δ, R, N, hG⟩

/-- A finite maximum of guards. -/
theorem Guard.finset_sup {ι : Type*} {D : Set ℂ} {T₀ : Ω → ℝ≥0} (h₀ : Guard P F w X B D T₀)
    (s : Finset ι) {T : ι → Ω → ℝ≥0} (h : ∀ i ∈ s, Guard P F w X B D (T i)) :
    Guard P F w X B D fun ω => T₀ ω ⊔ s.sup fun i => T i ω := by
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | insert i s hi ih =>
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 := (h i (Finset.mem_insert_self i s)).sup h1
    convert h2 using 2 with ω
    rw [Finset.sup_insert, sup_left_comm]

/-- **Compact sets with guards that exhaust the times before the lifetime.** -/
theorem exists_guards (hC : Ev q w P F X B) (hq : 0 < q) (hw : w.ready) :
    ∃ (K : ℕ → Set ℂ) (T : ℕ → Ω → ℝ≥0), (∀ n, K n ⊆ QuantumZipper.H) ∧
      (∀ n, Guard P F w X B (K n) (T n)) ∧
      (∀ D : Set ℂ, IsCompact D → D ⊆ QuantumZipper.H → ∃ n, D ⊆ K n) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < drvζ X ω → ∀ D : Set ℂ, IsCompact D → D ⊆ QuantumZipper.H →
        Disjoint D (fwdHull (rpath (drvW X · ω)) t) → ∃ n, D ⊆ K n ∧ t ≤ T n ω := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨S, hS⟩ := exists_isAnnouncingSeq (evol hC) hq hw.2
  obtain ⟨s, δ, R, N, hδ, hs, -, hprot, hexh⟩ := N2_2Fam.exists_protFamily (evol hC) hq hS
  have : Nonempty N2_2Fam.PIdx := ⟨(⟨∅, by simp [ballsK]⟩, 0, 0)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat N2_2Fam.PIdx
  refine ⟨fun n => ballsK (e n).1.1, fun n => s (e n), fun n => (e n).1.2, fun n => ?_, ?_, ?_⟩
  · refine ⟨hs (e n), δ (e n), R (e n), N (e n), hδ (e n), ?_⟩
    set φ : ℂ → ℝ := (ballsK (e n).1.1).indicator fun _ => 1 with hφ
    have hsupp : tsupport φ = ballsK (e n).1.1 := by
      have : support φ = ballsK (e n).1.1 := by
        rw [hφ, support_indicator, support_const one_ne_zero, inter_univ]
      rw [tsupport, this, (isCompact_ballsK _).isClosed.closure_eq]
    filter_upwards [hprot (e n) φ hsupp.le] with ω hω
    obtain ⟨h1, h2, h3, h4⟩ := hω
    rw [hsupp] at h4
    exact ⟨h1, h2, h3, h4⟩
  · intro D hD hDH
    obtain ⟨F₀, hF, hFH⟩ := exists_rationalBalls hD isOpen_H hDH
    obtain ⟨n, hn⟩ := he (⟨F₀, hFH⟩, 0, 0)
    refine ⟨n, ?_⟩
    show D ⊆ ballsK (e n).1.1
    simp only [hn]
    exact hF.trans (ballsU_subset_ballsK F₀)
  · filter_upwards [hexh] with ω hω t ht D hD hDH hdis
    obtain ⟨i, h1, -, h3⟩ := hω t ht D hD hDH hdis univ isOpen_univ (subset_univ _)
    obtain ⟨n, hn⟩ := he i
    exact ⟨n, by simp only [hn]; exact h1.trans (ballsU_subset_ballsK _), by simp only [hn]; exact h3⟩

/-- **Guards of level `k`** for every compact set: they increase to the exhaustion. -/
theorem exists_guard_levels (hC : Ev q w P F X B) (hq : 0 < q) (hw : w.ready) :
    ∃ T : ℕ → Set ℂ → Ω → ℝ≥0,
      (∀ k D, IsCompact D → D ⊆ QuantumZipper.H → Guard P F w X B D (T k D)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < drvζ X ω → ∀ D : Set ℂ, IsCompact D → D ⊆ QuantumZipper.H →
        Disjoint D (fwdHull (rpath (drvW X · ω)) t) → ∃ n, ∀ k ≥ n, ∀ D' ⊆ D, t ≤ T k D' ω := by
  obtain ⟨K, T, hKH, hG, hcov, hexh⟩ := exists_guards hC hq hw
  have hne : ∀ D : Set ℂ, ∃ n, (IsCompact D ∧ D ⊆ QuantumZipper.H) → D ⊆ K n := fun D => by
    by_cases h : IsCompact D ∧ D ⊆ QuantumZipper.H
    · obtain ⟨n, hn⟩ := hcov D h.1 h.2; exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hne
  refine ⟨fun k D ω => T (m D) ω ⊔ ((Finset.range (k + 1)).filter (D ⊆ K ·)).sup fun i => T i ω,
    fun k D hD hDH => ?_, ?_⟩
  · refine Guard.finset_sup ((hG (m D)).mono (hm D ⟨hD, hDH⟩)) _ fun i hi => ?_
    exact (hG i).mono (Finset.mem_filter.1 hi).2
  · filter_upwards [hexh] with ω hω t ht D hD hDH hdis
    obtain ⟨n, h1, h2⟩ := hω t ht D hD hDH hdis
    refine ⟨n, fun k hk D' hD' => h2.trans (le_trans ?_ le_sup_right)⟩
    exact Finset.le_sup (f := fun i => T i ω)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), hD'.trans h1⟩)

end IGBlueprint.Lib.N4_1Diff
