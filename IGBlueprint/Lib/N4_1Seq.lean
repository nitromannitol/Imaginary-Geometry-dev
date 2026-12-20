import IGBlueprint.Lib.N4_1Proj

/-! # Node 4.1, L3 (iii) for a basis sequence

IG.tex 1489-1492: "every finite list is independent ...". Independence of each finite prefix of a
real sequence gives independence of the whole sequence (`indepFun_of_prefix`, a directed supremum
of σ-algebras). With node 2.2's `ProjectionTest` this gives L3 (iii) for the coefficient sequence of a
Dirichlet-orthonormal sequence of tests living off the image of the middle cap
(`indepFun_seqCoeff`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

/-- The first `n` terms of a sequence. -/
def pre (n : ℕ) (x : ℕ → ℝ) : Fin n → ℝ := fun i => x i

theorem measurable_pre (n : ℕ) : Measurable (pre n) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

theorem comap_le_pre (i : ℕ) :
    MeasurableSpace.comap (fun x : ℕ → ℝ => x i) inferInstance ≤
      MeasurableSpace.comap (pre (i + 1)) inferInstance := by
  have e : (fun x : ℕ → ℝ => x i) = (fun y : Fin (i + 1) → ℝ => y ⟨i, Nat.lt_succ_self i⟩) ∘
      pre (i + 1) := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

theorem comap_pre_mono : Monotone fun n : ℕ =>
    MeasurableSpace.comap (pre n) (inferInstance : MeasurableSpace (Fin n → ℝ)) := by
  intro n k hnk
  have e : pre n = (fun y : Fin k → ℝ => fun i : Fin n => y (Fin.castLE hnk i)) ∘ pre k := rfl
  show MeasurableSpace.comap (pre n) _ ≤ _
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE hnk i)).comap_le

/-- **Independence of every finite prefix gives independence of the sequence.** -/
theorem indepFun_of_prefix {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Type*} [MeasurableSpace Z] {X : Ω → Z} (hX : Measurable X)
    {ξ : Ω → ℕ → ℝ} (hξ : Measurable ξ)
    (h : ∀ n, IndepFun X (fun ω => pre n (ξ ω)) P) : IndepFun X ξ P := by
  rw [IndepFun_iff_Indep]
  refine Indep.symm ?_
  set m : ℕ → MeasurableSpace Ω := fun n =>
    MeasurableSpace.comap (fun ω => pre n (ξ ω)) inferInstance with hm
  have hind : ∀ n, Indep (m n) (MeasurableSpace.comap X inferInstance) P := fun n => by
    have := h n
    rw [IndepFun_iff_Indep] at this
    exact this.symm
  have hle : ∀ n, m n ≤ mΩ := fun n => ((measurable_pre n).comp hξ).comap_le
  have hdir : Directed (· ≤ ·) m := by
    refine Monotone.directed_le fun n k hnk => ?_
    simp only [hm]
    have e : ∀ j, (fun ω => pre j (ξ ω)) = pre j ∘ ξ := fun _ => rfl
    rw [e, e, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (comap_pre_mono hnk)
  have hsup := indep_iSup_of_directed_le hind hle hX.comap_le hdir
  refine indep_of_indep_of_le_left hsup ?_
  -- `σ(ξ) ≤ ⨆ n, σ(pre n ∘ ξ)`
  show MeasurableSpace.comap ξ MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  refine le_trans ?_ (le_iSup _ (i + 1))
  simp only [hm]
  have e : (fun ω => pre (i + 1) (ξ ω)) = pre (i + 1) ∘ ξ := rfl
  rw [e, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (comap_le_pre i)

/-! ### The coefficient sequence -/

/-- Dirichlet-orthonormal sequence of tests. -/
def OrthonormalSeq {U : Window} (v : ℕ → Test U) : Prop :=
  ∀ i j, dirPair (points U) (v i) (v j) = if i = j then 1 else 0

/-- The coefficient sequence of a field against a sequence of tests. -/
def seqCoeff {U : Window} (v : ℕ → Test U) (m : ℂ → ℝ) (h : Fld U) : ℕ → ℝ :=
  fun k => (h - regular U m) (dirTest (v k))

theorem measurable_seqCoeff {U : Window} (v : ℕ → Test U) (m : ℂ → ℝ) :
    Measurable (seqCoeff v m) :=
  measurable_pi_iff.2 fun k => (N25_2.measurable_eval _).comp (N25_2.measurable_sub_fld _)

theorem pre_seqCoeff {U : Window} (v : ℕ → Test U) (m : ℂ → ℝ) (h : Fld U) (n : ℕ) :
    pre n (seqCoeff v m h) = coefficients (fun i : Fin n => v i) m h := rfl

theorem orthonormal_pre {U : Window} {v : ℕ → Test U} (hv : OrthonormalSeq v) (n : ℕ) :
    OrthonormalTests (fun i : Fin n => v i) := by
  intro i j
  rw [hv]
  simp only [Fin.val_inj]

/-- **L3 (iii)**: the coefficient sequence of a Dirichlet-orthonormal sequence off `K` and inside
the surviving set is independent of any `G`-measurable record together with a field record that
reads the field only on `K`. -/
theorem indepFun_seqCoeff {Ω : Type} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {h : Ω → HField} (hh : Measurable h) {m : ℂ → ℝ} {S : Ω → Set ℂ}
    (hPT : ProjectionTest P G h m S)
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {v : ℕ → HTest} (hv : OrthonormalSeq v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ S ω)
    {Z : Type} [MeasurableSpace Z] {X : Ω → Z} (hX : Measurable[G] X) :
    IndepFun (fun ω => (X ω, L (h ω))) (fun ω => seqCoeff v m (h ω)) P := by
  refine indepFun_of_prefix ((hX.mono hG le_rfl).prodMk (hL.comp hh))
    ((measurable_seqCoeff v m).comp hh) fun n => ?_
  simp only [pre_seqCoeff]
  exact indepFun_coefficients_local hG hh hPT hL hloc (orthonormal_pre hv n) (fun i => hd i)
    (hsupp.mono fun ω hω i => hω i) hX

end IGBlueprint.Lib.N4_1
