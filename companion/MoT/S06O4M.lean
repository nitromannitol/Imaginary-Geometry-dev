import MoT.S06O4L
import MoT.Anc_6_2Def

/-!
# 6.O4, part M: the characters of the fresh field together with readings of the exterior, on an event of `𝒟`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (Frame.ker Frame.win Frame.model Frame.mean FreeEnd FreeGiven FreeGivenOn rightStrip mixKer GoodModes fresh exterior seenPatch seen seenMod)
open S03F1 (pair)
open S05M6 (KnownBy star move move_mem move_eq cis_add cis_mul_charGaussian knownBy_of_star)

/-! ## The exterior is known -/

instance : Nonempty (points rightStrip) := ⟨⟨1 + (π / 2 : ℝ) * Complex.I, right_iff.2 (by simp; exact Real.pi_pos)⟩⟩

/-- A dense sequence of points of the right half-strip. -/
def rq (n : ℕ) : ℂ := (TopologicalSpace.denseSeq (points rightStrip) n : ℂ)

theorem rq_right (n : ℕ) : rq n ∈ points rightStrip := (TopologicalSpace.denseSeq (points rightStrip) n).2

theorem ext_le (D : Anc6.Frame) (f : ℂ → ℂ) : exterior D f ≤ D.win := fun _ hz => (interior_subset hz).1

theorem sub_ext_iff {D : Anc6.Frame} {f : ℂ → ℂ} (hf : Conf f quantumStrip D.win) {U : Set ℂ} (hU : IsOpen U) :
    U ⊆ points (exterior D f) ↔ U ⊆ points D.win ∧ ∀ n, f (rq n) ∉ U := by
  constructor
  · refine fun h => ⟨h.trans (ext_le D f), fun n hn => (interior_subset (h hn)).2 (subset_closure ⟨_, rq_right n, rfl⟩)⟩
  · rintro ⟨h1, h2⟩
    refine interior_maximal (fun x hx => ⟨h1 hx, fun hc => ?_⟩) hU
    obtain ⟨_, hy, z, hz, rfl⟩ := mem_closure_iff.1 hc U hU hx
    have hcont : Continuous fun w : points rightStrip => f w :=
      continuousOn_iff_continuous_domRestrict.1 (hf.diff.continuousOn.mono fun _ h => right_strip h)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (points rightStrip)).exists_mem_open (hU.preimage hcont) ⟨⟨z, hz⟩, hy⟩
    exact h2 n hn

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : Anc6.Frame} {F : Ω → ℂ → ℂ}
  {h : Ω → Fld D.win} {U V : Ω → ℂ} {γ w : ℝ}

theorem meas_ext (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z) (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) :
    Measurable[S05M6.star 𝒟 P] fun ω => exterior D (F ω) := by
  refine @measurable_generateFrom _ _ (S05M6.star 𝒟 P) _ _ ?_
  rintro _ ⟨U, hU, rfl⟩
  have h1 : MeasurableSet[S05M6.star 𝒟 P] {ω | ¬ (U ⊆ points D.win ∧ ∀ n, F ω (rq n) ∉ U)} := by
    have h : MeasurableSet[S05M6.star 𝒟 P] {ω | ∀ n, F ω (rq n) ∉ U} := by
      simp only [ofPred_forall]
      exact .iInter fun n => ((hF _ (right_strip (rq_right n))).star hU.measurableSet).compl
    exact (MeasurableSet.inter (MeasurableSet.const _) h).compl
  obtain ⟨B, hB, e⟩ := h1
  refine ⟨B, hB, EventuallyEq.trans ?_ e⟩
  filter_upwards [hc] with ω hω
  refine propext ?_
  show (U \ points (exterior D (F ω))).Nonempty ↔ ¬ (U ⊆ points D.win ∧ ∀ n, F ω (rq n) ∉ U)
  rw [← sub_ext_iff hω hU, sdiff_nonempty]

/-- The tests of mass zero on the plane. -/
abbrev Neu : Type := {φ : PlaneTest // ∫ z, φ z = 0}

/-- One if the test lives in the exterior, else zero. -/
def ind (D : Anc6.Frame) (f : ℂ → ℂ) (i : Neu) : ℝ := if tsupport (i.1 : ℂ → ℝ) ⊆ points (exterior D f) then 1 else 0

theorem meas_ind (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z) (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win)
    (i : Neu) : Measurable[S05M6.star 𝒟 P] fun ω => ind D (F ω) i := by
  have hs : MeasurableSet[S05M6.star 𝒟 P] {ω | tsupport (i.1 : ℂ → ℝ) ⊆ points (exterior D (F ω))} :=
    (meas_ext hF hc) (Lib.N2_3.measurableSet_subset_window i.1.hasCompactSupport)
  refine Measurable.ite (f := fun _ => (1 : ℝ)) (g := fun _ => (0 : ℝ)) hs ?_ ?_ <;>
    exact @measurable_const _ _ _ (S05M6.star 𝒟 P) _

theorem read_eq {f : ℂ → ℂ} (h : Fld D.win) (i : Neu) :
    (⟨exterior D f, restrictField (exterior D f) h⟩ : Patch).read i.1 = ind D f i * h (asTest D.win i.1) := by
  unfold Patch.read ind
  by_cases hφ : tsupport (i.1 : ℂ → ℝ) ⊆ points (exterior D f)
  · rw [ite_eq_left hφ, ite_eq_left hφ, Lib.N2_3R.restrictField_apply (ext_le D f), one_mul]
    congr 1
    refine DFunLike.ext' ?_
    have e : ⇑(asTest (exterior D f) i.1) = ⇑i.1 := Lib.N2_3.coe_asTest i.1 hφ
    rw [Lib.N2_3.coe_asTest i.1 (hφ.trans (ext_le D f)), Lib.N2_3.coe_asTest _ (by rw [e]; exact hφ.trans (ext_le D f)), e]
  · rw [ite_eq_right hφ, ite_eq_right hφ, zero_mul]

/-- The test which gives a linear combination of readings. -/
def comb (D : Anc6.Frame) (f : ℂ → ℂ) (s : Finset Neu) (t : Neu → ℝ) : Test D.win :=
  ∑ i ∈ s, (t i * ind D f i) • asTest D.win i.1

theorem sum_val {W : Window} (s : Finset Neu) (f : Neu → Test W) (z : ℂ) : (∑ i ∈ s, f i : Test W) z = ∑ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem comb_apply (f : ℂ → ℂ) (s : Finset Neu) (t : Neu → ℝ) (z : ℂ) :
    comb D f s t z = ∑ i ∈ s, t i * ind D f i * asTest D.win i.1 z := by
  unfold comb; rw [sum_val]; rfl

theorem fld_comb (f : ℂ → ℂ) (s : Finset Neu) (t : Neu → ℝ) (y : Fld D.win) :
    y (comb D f s t) = ∑ i ∈ s, t i * (ind D f i * y (asTest D.win i.1)) := by
  unfold comb; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_assoc]

theorem ind_test (f : ℂ → ℂ) (i : Neu) (z : ℂ) : ind D f i * asTest D.win i.1 z = ind D f i * i.1 z := by
  unfold ind
  split_ifs with hφ
  · rw [Lib.N2_3.coe_asTest i.1 (hφ.trans (ext_le D f))]
  · simp

theorem comb_int (f : ℂ → ℂ) (s : Finset Neu) (t : Neu → ℝ) : ∫ z, comb D f s t z = 0 := by
  simp only [comb_apply, mul_assoc, ind_test]
  rw [integral_finsetSum _ fun i _ => ((test_int i.1).const_mul _).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, i.2, mul_zero, mul_zero]

theorem comb_supp (f : ℂ → ℂ) (s : Finset Neu) (t : Neu → ℝ) :
    Disjoint (tsupport (comb D f s t : ℂ → ℝ)) (closure (f '' points rightStrip)) := by
  set A : Set ℂ := ⋃ i ∈ s.filter fun i => tsupport (i.1 : ℂ → ℝ) ⊆ points (exterior D f), tsupport (i.1 : ℂ → ℝ)
  have hA : IsClosed A := isClosed_biUnion_finset fun i _ => isClosed_tsupport _
  have h1 : tsupport (comb D f s t : ℂ → ℝ) ⊆ A := by
    refine closure_minimal (fun z hz => ?_) hA
    by_contra hn
    refine hz ?_
    rw [comb_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_assoc, ind_test]
    unfold ind
    split_ifs with hφ
    · have : z ∉ tsupport (i.1 : ℂ → ℝ) := fun h => hn (mem_biUnion (Finset.mem_filter.2 ⟨hi, hφ⟩) h)
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero, mul_zero]
    · rw [zero_mul, mul_zero]
  refine Set.disjoint_left.2 fun z hz hc => ?_
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h1 hz)
  exact (interior_subset ((Finset.mem_filter.1 hi).2 hzi)).2 hc

/-! ## The characters on an event of `𝒟` -/

/-- A linear combination of readings. -/
def rd (D : Anc6.Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) (s : Finset Neu) (t : Neu → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ s, t i * (seenPatch D F h ω).read i.1

omit mΩ in
theorem rd_eq (s : Finset Neu) (t : Neu → ℝ) (ω : Ω) : rd D F h s t ω = h ω (comb D (F ω) s t) := by
  unfold rd seenPatch
  rw [fld_comb]
  simp only [read_eq]

section
variable (hh : FreeGiven 𝒟 P D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h)
  (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z)
  (hE : ∀ᵐ ω ∂P, FreeEnd D (F ω) (U ω) (V ω))

include hh in
theorem aem_h : AEMeasurable h P := by have := hh.meas; rwa [Measure.restrict_univ] at this

include hh hF hE in
theorem aem_rd (s : Finset Neu) (t : Neu → ℝ) : AEMeasurable (rd D F h s t) P := by
  unfold rd seenPatch
  simp only [read_eq]
  refine Finset.aemeasurable_fun_sum _ fun i _ => AEMeasurable.const_mul (AEMeasurable.mul ?_ ?_) _
  · exact (knownBy_of_star (meas_ind hF (hE.mono fun ω h => h.conf) i)).aemeasurable hh.le
  · exact (S03F1.measurable_eval _).comp_aemeasurable (aem_h hh)

include hh hF hE in
theorem aem_H (χ : Test quantumStrip) : AEMeasurable (fun ω => chg γ quantumStrip (F ω) (h ω) χ) P :=
  (S03F1.measurable_eval _).comp_aemeasurable (S05M6.aemeasurable_chg γ (aem_h hh) (hE.mono fun _ h => h.conf)
    fun z hz => (hF z hz).aemeasurable hh.le)

include hh hF hE in
/-- **The limit of the joint characters**, on an event of `𝒟`. -/
theorem joint_lim (hγ : γ ≠ 0) {A : Set Ω} (hA : MeasurableSet[𝒟] A) (s : Finset Neu) (t : Neu → ℝ) (φ : Test rightStrip) :
    Tendsto (fun j => ∫ ω in A, cis (chg γ quantumStrip (F ω) (h ω) (tst φ j) + rd D F h s t ω) ∂P) D3
      (𝓝 (charGaussian (wedgeDrift γ w * ∫ z : ℂ, z.re * φ z) (pair mixKer φ φ) * ∫ ω in A, cis (rd D F h s t ω) ∂P)) := by
  have hP := hh.prob
  have hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win := hE.mono fun ω h => h.conf
  obtain ⟨κ, hκ, h1, h2⟩ := S05M6.exists_freeLaw hh D.model.ker (Eventually.of_forall fun _ _ => S05M6.locInt_mean D γ (w + 2) _ _)
  obtain ⟨ω₀, h₀⟩ := hc.exists
  set C : Set Ω := {ω | Conf (F ω) quantumStrip D.win}
  set r := move C ω₀
  have hfst := @measurable_fst Ω (Fld D.win) (S05M6.star 𝒟 P) inferInstance
  have hsnd := @measurable_snd Ω (Fld D.win) (S05M6.star 𝒟 P) inferInstance
  -- the readings
  have m1 : Measurable[(S05M6.star 𝒟 P).prod inferInstance] fun q : Ω × Fld D.win => q.2 (comb D (F q.1) s t) := by
    simp only [fld_comb]
    refine @Finset.measurable_fun_sum _ _ _ _ _ _ ((S05M6.star 𝒟 P).prod inferInstance) _ _ fun i _ => ?_
    exact (((meas_ind hF hc i).comp hfst).mul ((S03F1.measurable_eval _).comp hsnd)).const_mul _
  have m2 : ∀ χ : Test quantumStrip, Measurable[(S05M6.star 𝒟 P).prod inferInstance] fun q : Ω × Fld D.win =>
      chg γ quantumStrip (F (r q.1)) q.2 χ := fun χ => by
    have h3 := @S05M6.meas_family Ω (S05M6.star 𝒟 P) γ D.win quantumStrip (fun ω => F (r ω))
      (fun ω => move_mem (C := C) h₀ ω) fun z hz => (hF z hz).move hc ω₀
    exact (S03F1.measurable_eval χ).comp (h3.comp (hsnd.prodMk hfst))
  have hcis := S03F1.continuous_cis.measurable
  -- the conditional characters
  have main : ∀ (Φ : Ω × Fld D.win → ℂ), Measurable[(S05M6.star 𝒟 P).prod inferInstance] Φ → (∀ q, ‖Φ q‖ ≤ 1) →
      ∀ g : Ω → ℂ, (∀ᵐ ω ∂P, g ω = Φ (ω, h ω)) → AEStronglyMeasurable g P →
      AEStronglyMeasurable (fun ω => ∫ y, Φ (ω, y) ∂κ ω) P ∧ ∫ ω in A, g ω ∂P = ∫ ω in A, ∫ y, Φ (ω, y) ∂κ ω ∂P := by
    intro Φ hΦ hb g hg hgm
    have h3 : P[g | 𝒟] =ᵐ[P] fun ω => ∫ y, Φ (ω, y) ∂κ ω := by
      refine EventuallyEq.trans (condExp_congr_ae (g := univ.indicator fun ω => Φ (ω, h ω)) ?_) ((h2 Φ hΦ hb).mono fun ω h => h (mem_univ ω))
      rw [indicator_univ]; exact hg
    have hgi : Integrable g P := Integrable.of_bound hgm 1 (hg.mono fun ω hω => by rw [hω]; exact hb _)
    refine ⟨((stronglyMeasurable_condExp.mono hh.le).aestronglyMeasurable).congr h3, ?_⟩
    rw [← setIntegral_condExp hh.le hgi hA]
    exact setIntegral_congr_ae (hh.le _ hA) (h3.mono fun ω h _ => h)
  have aH := aem_H hh hF hE
  have aR := aem_rd hh hF hE s t
  have M1 := main (fun q => cis (q.2 (comb D (F q.1) s t))) (hcis.comp m1) (fun q => (S03F1.norm_cis _).le)
    (fun ω => cis (rd D F h s t ω)) (Eventually.of_forall fun ω => by simp only [rd_eq]) (hcis.comp_aemeasurable aR).aestronglyMeasurable
  have M2 := fun j => main (fun q => cis (chg γ quantumStrip (F (r q.1)) q.2 (tst φ j) + q.2 (comb D (F q.1) s t)))
    (hcis.comp ((m2 (tst φ j)).add m1)) (fun q => (S03F1.norm_cis _).le)
    (fun ω => cis (chg γ quantumStrip (F ω) (h ω) (tst φ j) + rd D F h s t ω))
    (hc.mono fun ω hω => by
      have e : r ω = ω := move_eq (show ω ∈ C from hω)
      simp only [rd_eq, e])
    (hcis.comp_aemeasurable ((aH _).add aR)).aestronglyMeasurable
  rw [M1.2, ← integral_const_mul]
  simp only [fun j => (M2 j).2]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun j => (M2 j).1.restrict)
    (Eventually.of_forall fun j => Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
  · have := hκ ω
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun y => (S03F1.norm_cis _).le)).trans ?_
    simp
  · refine ae_restrict_of_ae ?_
    filter_upwards [hE, h1] with ω hω h1ω
    have e : r ω = ω := move_eq (show ω ∈ C from hω.conf)
    simp only [e]
    exact char_lim hω hγ (h1ω (mem_univ ω)) _ (comb_int _ _ _) (comb_supp _ _ _) φ

end

end MoT.S06O4
