import IGBlueprint.Lib.N47_4FinPsh
import IGBlueprint.Lib.N37_4FinGrpTl
import IGBlueprint.Lib.N47_4FinStr
import IGBlueprint.Lib.N64_6FinLaw

/-!
# Node 47.4: the Gaussian law of the field in the cells

`GauC K u Z mf ν`: under `ν` the characters of the outward field at tests in the cells are those of a free field with mean `mf`.
`gau_of_graphs`: this holds if the cells have the graph laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (gc)
open IGBlueprint.Lib.N21_2Fin (IsPush)

/-- **A test in finitely many disjoint open sets is the sum of its parts.** -/
theorem test_sum {ι : Type} [DecidableEq ι] {D : ι → Set ℂ} (hD : ∀ i, IsOpen (D i)) (hd : Pairwise (Function.onFun Disjoint D)) (S : Finset ι) :
    ∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ ⋃ i ∈ S, D i → ∃ ψ : ι → HTest, (∀ i ∈ S, tsupport (ψ i : ℂ → ℝ) ⊆ D i) ∧ φ = ∑ i ∈ S, ψ i := by
  induction S using Finset.induction_on with
  | empty =>
    intro φ hφ
    refine ⟨fun _ => 0, fun i hi => absurd hi (Finset.notMem_empty i), ?_⟩
    rw [Finset.sum_empty]
    refine DFunLike.ext _ _ fun z => image_eq_zero_of_notMem_tsupport fun hz => ?_
    simpa using hφ hz
  | insert a S ha ih =>
    intro φ hφ
    set O₂ : Set ℂ := ⋃ i ∈ S, D i with eO
    have hO₂ : IsOpen O₂ := isOpen_biUnion fun i _ => hD i
    have hdis : Disjoint (D a) O₂ := by
      rw [eO, disjoint_iUnion₂_right]
      exact fun i hi => hd (show a ≠ i from fun e => ha (e ▸ hi))
    have hsub : tsupport (φ : ℂ → ℝ) ⊆ D a ∪ O₂ := by rw [Finset.set_biUnion_insert] at hφ; exact hφ
    have hcut : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → Disjoint A B → tsupport (φ : ℂ → ℝ) ⊆ A ∪ B →
        ∃ θ : HTest, tsupport (θ : ℂ → ℝ) ⊆ A ∧ (∀ z ∈ A, θ z = φ z) ∧ ∀ z ∉ A, θ z = 0 := fun {A B} hA hB hAB hs => by
      obtain ⟨θ, h1, h2, h3⟩ := N37_4Fin.split_part φ.contDiff φ.hasCompactSupport hA hB hAB hs
      have h4 : tsupport θ.1 ⊆ tsupport (φ : ℂ → ℝ) := closure_minimal (fun z hz => by
        by_cases hh : z ∈ A
        · exact subset_tsupport _ (by rw [Function.mem_support, ← h2 z hh]; exact hz)
        · exact absurd (h3 z hh) hz) (isClosed_tsupport _)
      exact ⟨⟨θ.1, θ.2.1, θ.2.2.1, h4.trans φ.tsupport_subset⟩, h1, h2, h3⟩
    obtain ⟨θ₁, a1, a2, a3⟩ := hcut (hD a) hO₂ hdis hsub
    obtain ⟨θ₂, b1, b2, b3⟩ := hcut hO₂ (hD a) hdis.symm (by rwa [union_comm])
    obtain ⟨ψ, c1, c2⟩ := ih θ₂ b1
    refine ⟨fun i => if i = a then θ₁ else ψ i, fun i hi => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simpa using a1
      · simpa [h] using c1 i ((Finset.mem_insert.1 hi).resolve_left h)
    · rw [Finset.sum_insert ha]
      have e : ∑ i ∈ S, (if i = a then θ₁ else ψ i) = θ₂ := by
        rw [c2]; exact Finset.sum_congr rfl fun i hi => ite_eq_right (by rintro rfl; exact ha hi)
      simp only [ite_true]
      rw [e]
      refine DFunLike.ext _ _ fun z => ?_
      show φ z = θ₁ z + θ₂ z
      by_cases h1 : z ∈ D a
      · rw [a2 z h1, b3 z (Set.disjoint_left.1 hdis h1), add_zero]
      · by_cases h2 : z ∈ O₂
        · rw [a3 z h1, b2 z h2, zero_add]
        · rw [a3 z h1, b3 z h2, image_eq_zero_of_notMem_tsupport fun h => (hsub h).elim h1 h2, add_zero]

/-- The variance of the sum. -/
theorem gc_sum {ι : Type} {D : ι → Set ℂ} (hD : ∀ i, IsOpen (D i)) (hd : Pairwise (Function.onFun Disjoint D)) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H)
    (hDO : ∀ i, D i ⊆ O) (hsp : ∀ i, IsOpen (O \ D i)) (S : Finset ι) (ψ : ι → HTest) (hψ : ∀ i ∈ S, tsupport (ψ i : ℂ → ℝ) ⊆ D i) :
    gc O (∑ i ∈ S, ψ i : HTest) (∑ i ∈ S, ψ i : HTest) = ∑ i ∈ S, gc (D i) (ψ i) (ψ i) := by
  have hu : ∀ i, D i ∪ (O \ D i) = O := fun i => union_sdiff_cancel (hDO i)
  have h1 : ∀ i ∈ S, ∀ ρ : HTest, gc O (ψ i) ρ = gc (D i) (ψ i) ρ := fun i hi ρ => by
    have := N42_1Fin.cov_part (hD i) (hsp i) disjoint_sdiff_right (by rw [hu]; exact hOH) (ψ i) ρ (hψ i hi)
    rwa [hu] at this
  have h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → gc O (ψ i) (ψ j) = 0 := fun i hi j hj hij =>
    InteractingSLE.Theorem14.GW3Joint.zeroGFFTestCov_eq_zero_of_split hO hOH (hD i) (hsp i) (hDO i) (ψ i).continuous (ψ i).hasCompactSupport (hψ i hi)
      (ψ j).continuous (ψ j).hasCompactSupport fun z hz => ⟨hDO j (hψ j hj hz), Set.disjoint_right.1 (hd hij) (hψ j hj hz)⟩
  rw [N42_1Fin.gc_inner hO hOH, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j hj hij => ?_]
  · rw [← N42_1Fin.gc_inner hO hOH, h1 i hi]
  · rw [← N42_1Fin.gc_inner hO hOH, h2 i hi j hj hij.symm]

theorem charG_sum {ι : Type} (S : Finset ι) (m v : ι → ℝ) : ∏ i ∈ S, charGaussian (m i) (v i) = charGaussian (∑ i ∈ S, m i) (∑ i ∈ S, v i) := by
  unfold charGaussian
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {t : Sph} {ν : Measure HField}

/-- The cell of a chamber in the outward half-plane. -/
abbrev Ce (u : ℂ) (C : Chamber) : Set ℂ := {ζ : ℂ | pt ζ ∈ toOut u '' C.U}

/-- **Gaussian characters in the cells.** -/
def GauC (K : ℝ) (u : ℂ) (Z : BankPair) (mf : ℂ → ℝ) (ν : Measure HField) : Prop :=
  ∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ Ot u Z → ∫ g, cis (centeredOut (dual K) g φ) ∂ν = charGaussian (∫ z, mf z * φ z) (gc (Ot u Z) φ φ)

/-- The value at a test in one cell, and its character. -/
theorem cell_char (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) {R : RoundCell} (hR : R.valid K w u Z C) (hK : 0 < K)
    (hl : HasLawOn ν (R.field K u) ((R.b.innerWord K).field K)) {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf) {φ : HTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ Ce u C) :
    ∃ L : HField → ℝ, Measurable L ∧ (∀ g, centeredOut (dual K) g φ = L (R.field K u g)) ∧
      ∫ g, cis (L (R.field K u g)) ∂ν = charGaussian (∫ z, mf z * φ z) (gc (Ce u C) φ φ) := by
  have hU := h.uni hC hR.1
  have eC : Ce u C = localCoord (R.chart u) '' H := cell_img h hC hR.1
  obtain ⟨ψ, hp⟩ := hU.pull φ (eC ▸ hφ)
  have hac : ContinuousOn R.arg H := hR.2.2.1.2.1.1
  have hap := hU.apply hp (β := fun z => -(chi (dual K)) * R.arg z) (continuousOn_const.mul hac)
  have hval : ∀ g, centeredOut (dual K) g φ = cOut R K u g ψ + ∫ z, chi (dual K) * R.arg z * ψ z := fun g => by
    have e := hap (centeredOut (dual K) g)
    have e2 : ∫ z, -(chi (dual K)) * R.arg z * ψ z = -∫ z, chi (dual K) * R.arg z * ψ z := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by simp only [neg_mul])
    rw [e2] at e
    show _ = pullAdd hWin _ _ _ ψ + _
    rw [show pullAdd hWin (localCoord (R.chart u)) (fun z => -(chi (dual K)) * R.arg z) (centeredOut (dual K) g) ψ = _ from e]; ring
  have hmo := N56_9Fin.meas_out (dual K)
  refine ⟨fun T => centeredOut (dual K) T ψ + ∫ z, chi (dual K) * R.arg z * ψ z,
    ((LQGMetric.measurable_distOn_apply ψ).comp hmo).add_const _, fun g => by rw [hval g, ← cOut_eq], ?_⟩
  obtain ⟨l1, l2⟩ := cOut_law hK hR.2.2.2.1 hl
  have hbv := hR.2.2.2.1
  have hbc : ContinuousOn R.b.mean (points hWin) := fun z hz => ((N25_6Fin.mean_spec hbv).1 z hz).1.continuousAt.continuousWithinAt
  have hm1 : LocallyIntegrableOn R.b.mean (points hWin) := hbc.locallyIntegrableOn hWin.isOpen.measurableSet
  have hch := N26_1Fin.gff_char N7_1F.hWin_adm (N25_2.gff_gffLaw N7_1F.hWin_adm hm1) ψ
  have hc1 : ∫ g, cis (cOut R K u g ψ) ∂ν = charGaussian (∫ z, R.b.mean z * ψ z) (greenCov H ψ ψ) := by
    refine Eq.trans ?_ hch
    rw [← show R.b.law = gffLaw hWin R.b.mean from rfl, ← l2]
    exact (integral_map (f := fun T : HField => cis (T ψ)) l1
      (measurable_cis.comp (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable).symm
  simp only [cOut_eq, cis_add]
  rw [integral_mul_const, hc1, mul_comm, eC, show gc (localCoord (R.chart u) '' H) φ φ = gc H ψ ψ from hU.green hp]
  have hi1 : Integrable fun z => R.b.mean z * ψ z := N21_2Fin.integrable_mul_test (V := hWin) hbc ψ
  have hi2 : Integrable fun z => chi (dual K) * R.arg z * ψ z :=
    N21_2Fin.integrable_mul_test (V := hWin) (continuousOn_const.mul hac) ψ
  have hmi : ∫ y, mf y * φ y = (∫ z, chi (dual K) * R.arg z * ψ z) + ∫ z, R.b.mean z * ψ z := by
    rw [hU.integral hp (m := mf) (m' := cellMean K R) fun z hz => hm C hC R hR z hz, ← integral_add hi2 hi1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (R.b.mean z + chi (dual K) * R.arg z) * ψ z = _
    ring
  rw [hmi]
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **The cells of a round pair are disjoint and open**, also in the plane. -/
theorem Ce_disj (h : Rnd K u Z X t) {C C' : Chamber} (hC : C ∈ Z.disks) (hC' : C' ∈ Z.disks) (hne : C ≠ C') : Disjoint (Ce u C) (Ce u C') := by
  refine Set.disjoint_left.2 fun ζ => ?_
  rintro ⟨x, hx, e⟩ ⟨y, hy, e'⟩
  have := N64_6Fin.out_injective h.hu (e.trans e'.symm)
  exact Set.disjoint_left.1 (h.band.1.2.2.2.2.1 C hC C' hC' hne) hx (this ▸ hy)

theorem Ce_sub {C : Chamber} (hC : C ∈ Z.disks) : Ce u C ⊆ Ot u Z := fun _ hζ => mem_Ot.2 ⟨C, hC, hζ⟩

theorem Ot_eq : Ot u Z = ⋃ C : Z.disks, Ce u C.val := by
  ext ζ; rw [mem_Ot]; simp

theorem Ce_split (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) : IsOpen (Ot u Z \ Ce u C) := by
  have : Ot u Z \ Ce u C = ⋃ C' : {C' : Z.disks // C'.val ≠ C}, Ce u C'.val.val := by
    ext ζ
    simp only [Set.mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨C', hC', h3⟩ := mem_Ot.1 h1
      exact ⟨⟨⟨C', hC'⟩, fun e => h2 (e ▸ h3)⟩, h3⟩
    · rintro ⟨⟨⟨C', hC'⟩, hne⟩, h3⟩
      exact ⟨mem_Ot.2 ⟨C', hC', h3⟩, Set.disjoint_left.1 (Ce_disj h hC' hC hne) h3⟩
  rw [this]; exact isOpen_iUnion fun C' => cell_op h C'.val.2

/-- **The Gaussian law in the cells from the laws of the fields in them.** -/
theorem gau_of [IsProbabilityMeasure ν] (h : Rnd K u Z X t) (hK : 0 < K) {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf) {c : Chamber → RoundCell}
    (hc : ∀ C ∈ Z.disks, (c C).valid K w u Z C) (hl : ∀ C ∈ Z.disks, HasLawOn ν ((c C).field K u) (((c C).b.innerWord K).field K))
    (hi : iIndepFun (fun C : Z.disks => (c C.val).field K u) ν) : GauC K u Z mf ν := by
  classical
  intro φ hφ
  have hop : ∀ C : Z.disks, IsOpen (Ce u C.val) := fun C => cell_op h C.2
  have hd : Pairwise (Function.onFun Disjoint fun C : Z.disks => Ce u C.val) := fun C C' hne => Ce_disj h C.2 C'.2 fun e => hne (Subtype.ext e)
  obtain ⟨S, hS⟩ := (show IsCompact (tsupport (φ : ℂ → ℝ)) from φ.hasCompactSupport).elim_finite_subcover (fun C : Z.disks => Ce u C.val) hop
    (hφ.trans Ot_eq.subset)
  obtain ⟨ψ, h1, h2⟩ := test_sum hop hd S φ hS
  have hOo := Ot_open h
  have h3 := gc_sum hop hd hOo (Ot_H h) (fun C => Ce_sub C.2) (fun C => Ce_split h C.2) S ψ h1
  rw [← h2] at h3
  choose L hL1 hL2 hL3 using fun C : S => cell_char h C.1.2 (hc _ C.1.2) hK (hl _ C.1.2) hm (h1 C.1 C.2)
  have e1 : ∀ g : HField, cis (centeredOut (dual K) g φ) = ∏ C : S, cis (L C ((c C.1.1).field K u g)) := fun g => by
    have e2 : centeredOut (dual K) g φ = ∑ C : S, L C ((c C.1.1).field K u g) := by
      rw [h2, map_sum, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun C _ => hL2 C g
    rw [e2]
    unfold cis
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  have hi' : iIndepFun (fun C : S => (c C.1.1).field K u) ν := hi.precomp Subtype.val_injective
  simp only [e1]
  rw [hi'.integral_fun_prod_comp (f := fun C T => cis (L C T)) (fun C => (hl _ C.1.2).1)
    fun C => (measurable_cis.comp (hL1 C)).aestronglyMeasurable]
  rw [Finset.prod_congr rfl fun C _ => hL3 C, charG_sum, h3, ← Finset.sum_coe_sort S]
  congr 1
  have hin : ∀ C : S, Integrable fun z => mf z * ψ C.1 z := fun C => by
    have hco : ContinuousOn mf (Ce u C.1.1) := fun z hz => ((hm.harm h C.1.2 (hc _ C.1.2)) z hz).1.continuousAt.continuousWithinAt
    let W : Window := ⟨Ce u C.1.1, hop C.1⟩
    let ψ' : Test W := ⟨ψ C.1, (ψ C.1).contDiff, (ψ C.1).hasCompactSupport, h1 C.1 C.2⟩
    exact N21_2Fin.integrable_mul_test (V := W) hco ψ'
  rw [← integral_finsetSum _ fun C _ => hin C]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ∑ C : S, mf z * ψ C.1 z = mf z * φ z
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [h2]
  rw [Finset.sum_coe_sort S fun C => ψ C z]
  exact (by simp : (∑ C ∈ S, ψ C : HTest) z = ∑ C ∈ S, ψ C z).symm

/-- The same from the graph laws. -/
theorem gau_of_graphs [IsProbabilityMeasure ν] (h : Rnd K u Z X t) (hK : 0 < K) {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf) {Y : HField → Curve}
    (hν : componentGraphs K w u Z Y ν) : GauC K u Z mf ν := by
  obtain ⟨c, h1, -, h3⟩ := hν
  exact gau_of h hK hm (fun C hC => (h1 C hC).1) (fun C hC => N64_6Fin.field_law hK _ (h1 C hC).2)
    (h3.comp (fun _ p => p.2) fun _ => measurable_snd)

end IGBlueprint.Lib.N47_4Fin
