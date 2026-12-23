import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N57_2FinPha

/-!
# Node 65.4: the assembly of the steps

`recovers_of`: a measurable quantity which on a set of full measure is constant on the fibres of an observation is recovered from it.
`statement_of`: the statement of 65.4 from the steps and 64.5, 65.2, 65.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **Recovery from determination on fibres.** -/
theorem recovers_of {Ω Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω} {A : Ω → Y} {f : Ω → Z} (hA : Measurable A) (hf : AEMeasurable f P)
    {G : Set Ω} (hG : ∀ᵐ x ∂P, x ∈ G) (h : ∀ x ∈ G, ∀ y ∈ G, A x = A y → f x = f y) : Recovers P A f := by
  refine ⟨hA.aemeasurable, ?_⟩
  obtain ⟨f', hf', e⟩ := hf
  have hB : ∀ᵐ x ∂P, x ∈ G ∩ {x | f x = f' x} := by filter_upwards [hG, e] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (show P (G ∩ {x | f x = f' x})ᶜ = 0 from hB)
  have hin : ∀ x ∈ Nᶜ, x ∈ G ∧ f x = f' x := fun x hx => by
    by_contra h'; exact hx (hN h')
  have : StandardBorelSpace (Nᶜ : Set Ω) := hNm.compl.standardBorel
  set A₀ : (Nᶜ : Set Ω) → Y := fun x => A x
  have hA₀ : Measurable A₀ := hA.comp measurable_subtype_coe
  have hfib : ∀ x y : (Nᶜ : Set Ω), A₀ x = A₀ y → f' x = f' y := fun x y hxy => by
    rw [← (hin x x.2).2, ← (hin y y.2).2]
    exact h _ (hin x x.2).1 _ (hin y y.2).1 hxy
  let q : range A₀ → Z := fun y => f' (Classical.choose (show ∃ x, A₀ x = y.1 from y.2) : (Nᶜ : Set Ω)).1
  have hq : q ∘ rangeFactorization A₀ = fun x : (Nᶜ : Set Ω) => f' x := funext fun x =>
    hfib _ _ (Classical.choose_spec (show ∃ y, A₀ y = (rangeFactorization A₀ x).1 from (rangeFactorization A₀ x).2))
  have hr : Measurable (rangeFactorization A₀) := hA₀.subtype_mk
  have hqm : Measurable q := (hr.measurable_comp_iff_of_surjective rangeFactorization_surjective).1 (by
    rw [hq]; exact hf'.comp measurable_subtype_coe)
  obtain ⟨F, hF, hFe⟩ := Measurable.exists_eq_measurable_comp (f := (Subtype.val : range A₀ → Y)) hqm
  refine ⟨F, hF, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
  rw [(hin x hx).2]
  have h1 := congrFun hFe (rangeFactorization A₀ ⟨x, hx⟩)
  have h2 := congrFun hq ⟨x, hx⟩
  exact h1.symm.trans h2

theorem half_open (W : Window) : IsOpen (H ∩ points W) := (isOpen_lt continuous_const Complex.continuous_im).inter W.2

theorem pts_seen (W : Window) : points (win (H ∩ points W)) = H ∩ points W := (half_open W).interior_eq

theorem seen_le (W : Window) : win (H ∩ points W) ≤ hWin := fun _ hz => (interior_subset hz).1

theorem meas_outIn (K : ℝ) (U : Window) : Measurable (outIn K U) :=
  (N2_3R.measurable_restrictField (seen_le U)).comp (N56_9Fin.meas_out _)

theorem not_closed (U : Window) : IsClosed (onSphere U)ᶜ := (OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen).isClosed_compl

/-- **Node 65.4 from the steps**, 64.5, 65.2 and 65.3. -/
theorem statement_of (h64 : Open64_5) (h2 : N65_2Fin.Statement) (h3 : N65_3Fin.Statement)
    (hr : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, Rooted (fusedAt K w g u))
    (s1 : EndStep) (s2 : StemStep) (s3 : RideStep) (s4 : RealStep) (s5 : RayStep) (s6 : TwinStep) (s7 : MeasStep) : Statement := by
  intro K w u hK hw hu
  obtain ⟨C, hC, hT⟩ := s6 K hK
  obtain ⟨b, hb⟩ := s4 K hK C hC w hw
  have hiu : -u⁻¹ ∈ points hWin := N57_2Fin.neg_inv_mem hu
  obtain ⟨z, hz, i, hi⟩ : ∃ z : ℕ → ℂ, denseList hWin z ∧ -u⁻¹ ∈ range z := by
    obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨_, hiu⟩
    refine ⟨fun n => Nat.casesOn n (-u⁻¹) z, ⟨?_, hz.2.trans (closure_mono ?_)⟩, 0, rfl⟩
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact hiu
      | succ n => exact hz.1 ⟨n, rfl⟩
    · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
  have key : ∀ᵐ g ∂w.field K, RayGood K w z g ∧ ∀ s, ArmGood C K w u b z s g (parentArm (fusedAt K w g u) s) := by
    filter_upwards [h64 K w u hK hw hu, hr K w u hK hw hu, s2 K w u hK hw hu, s3 K w u hK hw hu z hz, hb u hu, s5 K w hK hw z hz]
      with g h1 h2 h3 h4 h5 h6
    exact ⟨h6, fun s => ⟨(s1 _ hu h1 h2 s).1, (s1 _ hu h1 h2 s).2.1, (s1 _ hu h1 h2 s).2.2, h3 s, h4 s, h5 s⟩⟩
  set G : Set HField := {g | RayGood K w z g ∧ ∀ s, ArmGood C K w u b z s g (parentArm (fusedAt K w g u) s)}
  have hG : ∀ (U : Window) (s : Side), pt (-u⁻¹) ∈ onSphere U → ∀ g ∈ G, ∀ h ∈ G, outIn K U g = outIn K U h →
      parentExitCode K w u s U g = parentExitCode K w u s U h := fun U s hU g hg h hh e =>
    hT w u b z s g h _ _ hu hz ⟨i, hi⟩ hg.1 hh.1 (hg.2 s) (hh.2 s) U (by
      obtain ⟨x, hx, e'⟩ := hU
      exact (OnePoint.coe_injective e') ▸ hx) e
  refine ⟨⟨G ∩ {g | actualParentBanks (fusedAt K w g u)}, ?_, fun g hg => hg.2, fun U s hU g hg h hh e => hG U s hU g hg.1 h hh.1 e⟩,
    fun U s hU => ?_⟩
  · filter_upwards [key, h64 K w u hK hw hu, h2 K w u hK hw hu, h3 K w u hK hw hu] with g h1 h4 h5 h6
    exact ⟨h1, fun s => ⟨(h1.2 s).start, (h1.2 s).finish, (h1.2 s).stem⟩, h5, h6, h4.2.2.2.1⟩
  · have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have : StandardBorelSpace (Fld (win (H ∩ points U))) := LQGMetric.standardBorelSpace_distOn (win (H ∩ points U))
    exact recovers_of (meas_outIn K U) ((N6_1C.measurable_through (not_closed U)).comp_aemeasurable (s7 K w u hK hw hu s)) key (hG U s hU)

end IGBlueprint.Lib.N65_4Fin
