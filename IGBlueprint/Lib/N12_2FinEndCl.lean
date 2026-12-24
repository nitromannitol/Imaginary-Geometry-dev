import IGBlueprint.Lib.N12_2FinEndCh
import IGBlueprint.Lib.N12_2FinLocAux

/-!
# Node 12.2: the ends of a run

`matO_of`: outputs with the same small stubs agree near the ends. `NearF M n`: agreement of two sequences of outputs, up to the term `M`,
at the height `n + 1`. `tail_all`: the kernel of a run of the chain has a common trivial tail on a set of full measure, and lives on the
sequences of simple paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (CL)
open IGBlueprint.Lib.N12_1Fin (Flt Rel TT two rel_two tw twW twO flt_tw flt_twW flt_twO mat_of mat_of_rev mid_good)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {P : Measure Chain}

/-! ### Agreement near the ends -/

theorem matO_of {z w : Output} (hz : FineO z) (hw : FineO w) (h : Rel twO z w) : ∃ H : ℝ, 0 < H ∧ MatO H z w := by
  obtain ⟨h0, r5⟩ := (rel_two flt_twW flt_tw).1 h
  obtain ⟨h1, h2⟩ := (rel_two (flt_tw.two flt_tw) (flt_tw.two flt_tw)).1 h0
  obtain ⟨r1, r2⟩ := (rel_two flt_tw flt_tw).1 h1
  obtain ⟨r3, r4⟩ := (rel_two flt_tw flt_tw).1 h2
  obtain ⟨H1, p1, m1⟩ := mat_of hz.1.1.1 hw.1.1.1 r1
  obtain ⟨H2, p2, m2⟩ := mat_of_rev hz.1.1.2 hw.1.1.2 r2
  obtain ⟨H3, p3, m3⟩ := mat_of hz.1.2.1 hw.1.2.1 r3
  obtain ⟨H4, p4, m4⟩ := mat_of_rev hz.1.2.2 hw.1.2.2 r4
  obtain ⟨H5, p5, m5⟩ := mat_of (mid_good hz.2) (mid_good hw.2) r5
  exact ⟨H1 + H2 + H3 + H4 + H5, by positivity, ⟨⟨mat_mono p1 (by linarith) m1, mat_mono p2 (by linarith) m2⟩,
    mat_mono p3 (by linarith) m3, mat_mono p4 (by linarith) m4⟩, mat_mono p5 (by linarith) m5⟩

/-- Sequences of simple paths. -/
def FineF : Set (ℕ → Output) := {f | ∀ i, FineO (f i)}

/-- Agreement near the ends up to the term `M`. -/
def NearF (M n : ℕ) (f g : ℕ → Output) : Prop := ∀ i ≤ M, MatO ((n : ℝ) + 1) (f i) (g i)

theorem meas_fineF : MeasurableSet FineF := by
  have e : FineF = ⋂ i : ℕ, (fun f : ℕ → Output => f i) ⁻¹' {z | FineO z} := by ext f; simp [FineF]
  rw [e]; exact .iInter fun i => measurable_pi_apply i meas_fineO

theorem nearF_mono {M n m : ℕ} (h : n ≤ m) {f g : ℕ → Output} (hf : NearF M n f g) : NearF M m f g := fun i hi =>
  matO_mono (by positivity) (by have : (n : ℝ) ≤ m := by exact_mod_cast h
                                linarith) (hf i hi)

theorem nearF_of {M : ℕ} {c} {f g : ℕ → Output} (hf : f ∈ FineF) (hg : g ∈ FineF) (h : Rel (obsq twO c (M + 1)) f g) : ∃ n, NearF M n f g := by
  have h1 : ∀ i ∈ Iic M, ∀ᶠ n : ℕ in atTop, MatO ((n : ℝ) + 1) (f i) (g i) := fun i hi => by
    obtain ⟨H, hH, hm⟩ := matO_of (hf i) (hg i) (rel_sq h (Nat.lt_succ_of_le hi))
    obtain ⟨N, hN⟩ := exists_nat_ge H
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact matO_mono hH (by linarith) hm
  exact ((Set.finite_Iic M).eventually_all.2 h1).exists

theorem tru_fine {z₀ : Output} (h0 : FineO z₀) (n : ℕ) {f : ℕ → Output} (hf : ∀ i, FineO (f i)) : tru z₀ n f ∈ FineF := fun i => by
  unfold tru; split_ifs
  · exact hf i
  · exact h0

theorem tru_of_le {z₀ : Output} {M i : ℕ} (h : i ≤ M) (f : ℕ → Output) : tru z₀ (M + 1) f i = f i := ite_eq_left (Nat.lt_succ_of_le h)

/-! ### Conditional laws as measures -/

theorem cl_apply {Ω X C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → C} {K : Kernel X C} [IsMarkovKernel K] (h : CL P F G K) {A : Set (X × C)} (hA : MeasurableSet A) :
    (P.map F ⊗ₘ K) A = P {ω | (F ω, G ω) ∈ A} ∧ (P.map F ⊗ₘ K) A = ∫⁻ ω, K (F ω) (Prod.mk (F ω) ⁻¹' A) ∂P := by
  have h1 : (P.map F ⊗ₘ K) A = ∫⁻ ω, K (F ω) (Prod.mk (F ω) ⁻¹' A) ∂P := by
    rw [Measure.compProd_apply hA, lintegral_map' (Kernel.measurable_kernel_prodMk_left hA).aemeasurable h.mF]
  refine ⟨?_, h1⟩
  rw [h1]
  have h2 := h.test (A.indicator 1) (measurable_one.indicator hA)
  have h3 : ∫⁻ ω, A.indicator 1 (F ω, G ω) ∂P = P {ω | (F ω, G ω) ∈ A} :=
    lintegral_indicator_one₀ (s := (fun ω => (F ω, G ω)) ⁻¹' A) ((h.mF.prodMk h.mG).nullMeasurableSet_preimage hA)
  rw [← h3, h2]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_indicator_one (measurable_prodMk_left hA)]; rfl

/-! ### The kernel of the chain -/

/-- The law of the middle. -/
abbrev midL (P : Measure Chain) : Measure Curve := P.map fun X => X.old 0

theorem mid_prob (hP : StripChain p k P) : IsProbabilityMeasure (midL P) := by
  have := hP.1
  exact (Measure.isProbabilityMeasure_map_iff (measurable_old 0).aemeasurable).2 this

theorem mid_old (hP : StripChain p k P) (j : ℤ) : P.map (fun X => X.old j) = midL P := by
  unfold midL
  conv_rhs => rw [← (hP.2 j).1, Measure.map_map (measurable_old 0) (meas_shift j)]
  congr 1
  funext X
  show X.old j = X.old (0 + j)
  rw [zero_add]

theorem mid_mid (hP : StripChain p k P) : ∀ᵐ x ∂midL P, Middle x :=
  (ae_map_iff (measurable_old 0).aemeasurable N9_4Fin.measurableSet_middle).2 (hP.2 0).2.1

theorem fine_fu {X : Chain} (h : Fine (trk k p X)) (j : ℤ) (n : ℕ) : FineO (fu k p j X n) := by
  have a : (X (j + (n : ℤ))).walks p k ∈ N12_1Fin.SW' := (h (j + (n : ℤ))).1
  have b : Middle (X.old (j + (n : ℤ) + 1)) := (h (j + (n : ℤ) + 1)).2
  exact And.intro a b

theorem fine_ba {X : Chain} (h : Fine (trk k p X)) (j : ℤ) (n : ℕ) : FineO (ba k p j X n) := h (j - 1 - (n : ℤ))

theorem exists_fine (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) : ∃ z₀ : Output, FineO z₀ := by
  have := hP.1
  obtain ⟨X, hX⟩ := (fine_ae hk hp hw hP).exists
  exact ⟨_, hX 0⟩

/-- What is used of the forward kernel. -/
structure Fwk (k : ℝ) (p : Profile) (P : Measure Chain) (κ : Kernel Curve Output) (φ : StripRow → Walks) (z₀ : Output) : Prop where
  mark : IsMarkovKernel κ
  ver : Ver k p P φ
  law : ∀ᵐ x ∂midL P, κ x = N12_1Fin.fw k p x
  cl : ∀ j, CL P (fun X => X.past j) (fun X => ((X j).walks p k, X.old (j + 1))) (κ.comap Prod.fst measurable_fst)
  fine : FineO z₀

theorem exists_fwk (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) : ∃ κ φ z₀, Fwk k p P κ φ z₀ := by
  obtain ⟨κ, i, e, c⟩ := fwd_all hk hp hw hP
  obtain ⟨φ, hφ⟩ := walks_ver hk hp hP
  obtain ⟨z₀, h0⟩ := exists_fine hk hp hw hP
  exact ⟨κ, φ, z₀, i, hφ, e, c, h0⟩

section Tail

variable {κ : Kernel Curve Output} {φ : StripRow → Walks} {z₀ : Output}

theorem fwk_cl0 (h : Fwk k p P κ φ z₀) (n : ℕ) : CL P (fun X => X.old 0) (fun X => tru z₀ n (fu k p 0 X)) (Kn κ z₀ n) := by
  have := h.mark
  exact (fu_cl (z₀ := z₀) h.ver h.cl n 0).coarsen (g := Prod.fst) measurable_fst (.of_forall fun X => rfl)

/-- **The tail of a run.** -/
theorem tail_all (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) (h : Fwk k p P κ φ z₀) (c) (n : ℕ) :
    ∃ G : Set Curve, MeasurableSet G ∧ (∀ᵐ x ∂midL P, x ∈ G) ∧
      (∀ x ∈ G, ∀ y ∈ G, Rel tw x y → TT (obsq twO c n) (Kn κ z₀ n x) (Kn κ z₀ n y)) ∧
      ∀ x ∈ G, Middle x ∧ ∀ᵐ f ∂Kn κ z₀ n x, f ∈ FineF := by
  have i1 := h.mark
  have i2 := hP.1
  have mo := (measurable_old 0).aemeasurable (μ := P)
  have hst : ∀ G : Set Curve, (∀ᵐ x ∂midL P, x ∈ G) → ∀ᵐ x ∂midL P, ∀ᵐ z ∂κ x, z.2 ∈ G := by
    intro G hG
    obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
    have c0 : CL P (fun X => X.old 0) (fun X => ((X 0).walks p k, X.old (0 + 1))) κ :=
      (h.cl 0).coarsen (g := Prod.fst) measurable_fst (.of_forall fun X => rfl)
    have mE : MeasurableSet ((fun q : Curve × Output => q.2.2) ⁻¹' Nᶜ) := (measurable_snd.comp measurable_snd) mN.compl
    have h1 : ∀ᵐ X ∂P, X.old (0 + 1) ∈ Nᶜ := by
      refine ae_of_ae_map (measurable_old (0 + 1)).aemeasurable (p := fun x => x ∈ Nᶜ) ?_
      rw [mid_old hP]; exact measure_eq_zero_iff_ae_notMem.1 h0
    have h2 := (c0.ae_iff mE).1 h1
    refine ((ae_map_iff mo (meas_aeset mE)).2 h2).mono fun x hx => ?_
    exact Eventually.mono hx fun z hz => by_contra fun hn => hz (hN hn)
  obtain ⟨G, g1, g2⟩ := itk_tt (hq := measurable_snd) (z₀ := z₀) flt_twO c (r := tw) hst (fun z w hr => ((rel_two flt_twW flt_tw).1 hr).2)
    (G₀ := {x | Middle x ∧ κ x = N12_1Fin.fw k p x}) ((mid_mid hP).and h.law)
    (fun x hx y hy hr => by rw [hx.2, hy.2]; exact N12_1Fin.fw_tt hk hp hx.1 hy.1 hr) n
  have mF : MeasurableSet ((Prod.snd : Curve × (ℕ → Output) → _) ⁻¹' FineF) := measurable_snd meas_fineF
  have h3 : ∀ᵐ x ∂midL P, ∀ᵐ f ∂Kn κ z₀ n x, f ∈ FineF := (ae_map_iff mo (meas_aeset mF)).2
    (((fwk_cl0 h n).ae_iff mF).1 ((fine_ae hk hp hw hP).mono fun X hX => tru_fine h.fine n (fine_fu hX 0)))
  have h4 : ∀ᵐ x ∂midL P, x ∈ G ∧ Middle x ∧ ∀ᵐ f ∂Kn κ z₀ n x, f ∈ FineF := g1.and ((mid_mid hP).and h3)
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
  have key : ∀ x ∈ Nᶜ, x ∈ G ∧ Middle x ∧ ∀ᵐ f ∂Kn κ z₀ n x, f ∈ FineF := fun x hx => by_contra fun hn => hx (hN hn)
  exact ⟨Nᶜ, mN.compl, measure_eq_zero_iff_ae_notMem.1 h0, fun x hx y hy hr => g2 x (key x hx).1 y (key y hy).1 hr, fun x hx => (key x hx).2⟩

end Tail

end IGBlueprint.Lib.N12_2Fin
