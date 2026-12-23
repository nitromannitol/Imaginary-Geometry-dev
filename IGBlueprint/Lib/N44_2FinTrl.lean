import IGBlueprint.Lib.N44_2FinTgt
import IGBlueprint.Lib.N44_2FinStg

/-!
# Node 44.2, step `EdgeStep`: the field given the records of a tree of labels

`Tree`: records with their free boundary kernels, the order read from them, and for each label a part `V i` which its record and all earlier records
leave open. `Tree.law`: on `V i` the conditional law given the record of `i` and all earlier records is the law given the record of `i` alone.
`Tree.prj`: the projection identities, in the frame of the target.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern Mean)
open InteractingSLE.LocalSets (lapTest)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.Coupling

variable {Y : Type} [MeasurableSpace Y]

/-- **Records of a tree of labels.** -/
structure Tree (P : Measure HField) (m : ℂ → ℝ) (F : ℕ → HField → Y) (S : Y → Set ℂ) (T : ℕ → HField → HField) (U : ℕ → Set Y)
    (V : ℕ → HField → Set ℂ) : Prop where
  mean : Mean m
  gff : GFF P id m
  meas : ∀ i, Measurable (F i)
  kern : ∀ i, Kern P (F i) S (T i)
  order : ∀ k, MeasurableSet (U k)
  part : ∀ i C, IsCompact C → MeasurableSet[readSigma P (F i)] {h | C ⊆ V i h}
  sub : ∀ i h, V i h ⊆ H
  comp : ∀ i, ∀ᵐ h ∂P, (V i h).Nonempty → IsComp (H \ S (F i h)) (V i h)
  away : ∀ i k, ∀ᵐ h ∂P, F i h ∈ U k → (V i h).Nonempty → Disjoint (S (F k h)) (V i h)

variable {P : Measure HField} {m : ℂ → ℝ} {F : ℕ → HField → Y} {S : Y → Set ℂ} {T : ℕ → HField → HField} {U : ℕ → Set Y}
  {V : ℕ → HField → Set ℂ} {y₀ : Y}

/-- A component which misses more. -/
theorem comp_less {A A' V : Set ℂ} (hV : IsComp A V) (h1 : A' ⊆ A) (h2 : V ⊆ A') : IsComp A' V := by
  obtain ⟨z, hz, rfl⟩ := hV
  have hzV : z ∈ connectedComponentIn A z := mem_connectedComponentIn hz
  refine ⟨z, h2 hzV, subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzV h2) (connectedComponentIn_mono z h1)⟩

namespace Tree
variable (h : Tree P m F S T U V)
include h

/-- **A joint record of finitely many earlier labels.** -/
theorem joint (i : ℕ) (J : Finset ℕ) : ∃ (Z : Type) (_ : MeasurableSpace Z) (F' : HField → Z) (S' : Z → Set ℂ) (M : HField → HField), Kern P F' S' M ∧
    Jn P F i J ≤ readSigma P F' ∧ readSigma P (F i) ≤ readSigma P F' ∧
      ∀ᵐ x ∂P, (∀ k ∈ J, F i x ∈ U k) → (V i x).Nonempty → IsComp (H \ S' (F' x)) (V i x) := by
  obtain ⟨Z, _, F', S', M, k, h1, h2⟩ := fin_join h.mean h.gff h.kern (insert i J) (Finset.insert_nonempty _ _)
  refine ⟨Z, _, F', S', M, k, iSup₂_le h2, h2 i (Finset.mem_insert_self _ _), ?_⟩
  filter_upwards [h.comp i, ae_all_iff.2 fun k => h.away i k] with x a1 a2 a3 a4
  have hV := a1 a4
  have h3 := SphereTopology.isComp_subset hV
  refine comp_less hV (sdiff_subset_sdiff_right ?_) fun v hv => ⟨(h3 hv).1, ?_⟩
  · rw [h1]; exact subset_biUnion_of_mem (u := fun j => S (F j x)) (Finset.mem_coe.2 (Finset.mem_insert_self i J))
  · rw [h1]
    simp only [mem_iUnion, not_exists]
    intro k hk hvk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact (h3 hv).2 hvk
    · exact disjoint_left.1 (a2 k (a3 k hk) a4) hvk hv

theorem prob : IsProbabilityMeasure P := h.gff.1

theorem cis_int (φ : HTest) : Integrable (fun x : HField => cis (x φ)) P := by
  have := h.prob
  have h1 := N44_2Fin.cis_int (P := P) (N29_8Fin.memLp_gff (f := id) h.gff φ).1 1
  simpa using h1

/-- An event which sees the test inside the part of the label. -/
theorem part_ev (i : ℕ) (φ : HTest) : MeasurableSet[readSigma P (F i)] {x | tsupport (φ : ℂ → ℝ) ⊆ V i x} := h.part i _ φ.hasCompactSupport.isCompact

/-- **The conditional law.** -/
theorem law (i : ℕ) (φ : HTest) : ∀ᵐ x ∂P, tsupport (φ : ℂ → ℝ) ⊆ V i x →
    condExp (readSigma P (Qr F U y₀ i)) P (fun x : HField => cis (x φ)) x = charGaussian (T i x φ) (greenCov (V i x) φ φ) := by
  have := h.prob
  by_cases h0 : tsupport (φ : ℂ → ℝ) = ∅
  · have h3 : φ = 0 := DFunLike.ext _ _ fun x => image_eq_zero_of_notMem_tsupport (by rw [h0]; exact notMem_empty x)
    refine ae_of_all _ fun x _ => ?_
    have e1 : (fun x : HField => cis (x φ)) = fun _ => (1 : ℂ) := by funext x; rw [h3, map_zero]; unfold cis; simp
    have e2 : greenCov (V i x) φ φ = 0 := by
      rw [h3]
      have := InteractingSLE.LocalSets.zeroGFFTestCov_smul_self isOpen_empty (empty_subset _) 0 (0 : HTest)
      unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
      simp [QuantumZipper.testMeasPos, QuantumZipper.testMeasNeg]
    rw [e1, condExp_const (N30_2Ker.readSigma_le _), e2, h3, map_zero]
    unfold charGaussian; simp
  have hle : (readSigma P (Qr F U y₀ i)) ≤ _ := N30_2Ker.readSigma_le (P := P) (Qr F U y₀ i)
  have hle' : readSigma P (F i) ≤ (readSigma P (Qr F U y₀ i)) := own_le i
  set A := fun x : HField => cis (x φ) with hA
  have iA : Integrable A P := h.cis_int φ
  set A' := condExp (readSigma P (F i)) P A with hA'
  set E := {x : HField | tsupport (φ : ℂ → ℝ) ⊆ V i x} with hE
  have hEm := h.part_ev i φ
  have hEm' : MeasurableSet[(readSigma P (Qr F U y₀ i))] E := hle' _ hEm
  have hne : ∀ x ∈ E, (V i x).Nonempty := fun x hx => (nonempty_iff_ne_empty.2 h0).mono hx
  have key : ∀ C, MeasurableSet[(readSigma P (Qr F U y₀ i))] C → C ⊆ E → ∫ x in C, A x ∂P = ∫ x in C, A' x ∂P := fun C hC hCE => by
    refine cyl h.meas h.order i iA integrable_condExp hEm (fun J C hC hCJ => ?_) hC hCE
    obtain ⟨Z, _, F', S', M, k, j1, j2, j3⟩ := h.joint i J
    have hCm := N30_2Ker.readSigma_le (P := P) F' _ (j1 _ hC)
    -- the event that the labels in `J` are earlier
    set O := {x : HField | ∀ k ∈ J, F i x ∈ U k} with hO
    have hOm : MeasurableSet[readSigma P (F i)] O := by
      have : O = ⋂ k ∈ J, F i ⁻¹' U k := by ext x; simp [hO]
      rw [this]
      exact @Finset.measurableSet_biInter _ _ (readSigma P (F i)) _ _ fun k _ => read_pre (h.meas i) (h.order k)
    have hs : Same P (F i) S F' S' fun x => {v | v ∈ V i x ∧ x ∈ O} := by
      refine ⟨j2, fun C hC => ?_, fun x v hv => h.sub i x hv.1, ?_, ?_⟩
      · rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
        · simp only [empty_subset, ofPred_true]; exact @MeasurableSet.univ _ (readSigma P (F i))
        · have : {x | C ⊆ {v | v ∈ V i x ∧ x ∈ O}} = {x | C ⊆ V i x} ∩ O := by
            ext x; exact ⟨fun hx => ⟨fun v hv => (hx hv).1, (hx hc).2⟩, fun hx v hv => ⟨hx.1 hv, hx.2⟩⟩
          rw [this]; exact @MeasurableSet.inter _ (readSigma P (F i)) _ _ (h.part i C hC) hOm
      · filter_upwards [h.comp i] with x hx ⟨v, hv⟩
        have e : {v | v ∈ V i x ∧ x ∈ O} = V i x := by ext u; exact ⟨fun h => h.1, fun h => ⟨h, hv.2⟩⟩
        rw [e]; exact hx ⟨v, hv.1⟩
      · filter_upwards [j3] with x hx ⟨v, hv⟩
        have e : {v | v ∈ V i x ∧ x ∈ O} = V i x := by ext u; exact ⟨fun h => h.1, fun h => ⟨h, hv.2⟩⟩
        rw [e]; exact hx hv.2 ⟨v, hv.1⟩
    have h4 := loc_test h.gff (h.kern i) k hs φ
    rw [← setIntegral_condExp (N30_2Ker.readSigma_le (P := P) F') iA (j1 _ hC)]
    refine setIntegral_congr_ae hCm ?_
    filter_upwards [k.green.2.2 φ, (h.kern i).green.2.2 φ, h4, (h.kern i).isOpen, k.isOpen, h.comp i, j3] with x a1 a2 a3 a4 a5 a6 a7 hx
    obtain ⟨hx1, hx2⟩ := hCJ x hx
    have a1' : condExp (readSigma P F') P A x = charGaussian (M x φ) (greenCov (H \ S' (F' x)) φ φ) := a1
    have a2' : condExp (readSigma P (F i)) P A x = charGaussian (T i x φ) (greenCov (H \ S (F i x)) φ φ) := a2
    rw [a1', a2', a3 fun v hv => ⟨hx1 hv, hx2⟩, green_part a4 (a6 (hne x hx1)) hx1, green_part a5 (a7 hx2 (hne x hx1)) hx1]
  have h5 : condExp (readSigma P (Qr F U y₀ i)) P (E.indicator A) =ᵐ[P] E.indicator A' := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle (iA.indicator (hle _ hEm')) (fun C _ _ => (integrable_condExp.indicator (hle _ hEm')).integrableOn)
      (fun C hC _ => ?_) ((stronglyMeasurable_condExp.mono hle').indicator hEm').aestronglyMeasurable).symm
    rw [setIntegral_indicator (hle _ hEm'), setIntegral_indicator (hle _ hEm')]
    exact (key _ (@MeasurableSet.inter _ (readSigma P (Qr F U y₀ i)) _ _ hC hEm') inter_subset_right).symm
  filter_upwards [h5, condExp_indicator iA hEm', (h.kern i).green.2.2 φ, (h.kern i).isOpen, h.comp i] with x a1 a2 a3 a4 a5 hx
  have hx' : x ∈ E := hx
  rw [a2, indicator_of_mem hx', indicator_of_mem hx'] at a1
  have a3' : condExp (readSigma P (F i)) P A x = charGaussian (T i x φ) (greenCov (H \ S (F i x)) φ φ) := a3
  rw [a1]
  refine Eq.trans a3' ?_
  rw [green_part a4 (a5 (hne x hx')) hx]

/-- An event which sees an open set inside the part of the label. -/
theorem open_ev (i : ℕ) {ρ : ℂ → ℂ} (hρ : ContinuousOn ρ H) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) :
    MeasurableSet[readSigma P (F i)] {x | ρ '' O ⊆ V i x} := by
  have e : {x | ρ '' O ⊆ V i x} = ⋂ (p : ℚ × ℚ) (n : ℕ) (_ : closedBall ((p.1 : ℂ) + p.2 * Complex.I) (1 / ((n : ℝ) + 1)) ⊆ O),
      {x | ρ '' closedBall ((p.1 : ℂ) + p.2 * Complex.I) (1 / ((n : ℝ) + 1)) ⊆ V i x} := by
    ext x
    simp only [mem_iInter]
    refine ⟨fun hx p n hB => (image_mono hB).trans hx, fun hx => ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO v hv
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨_, hp, ⟨p, rfl⟩⟩ := Metric.dense_iff.1 dense_rat v _ hδ
    refine hx p n (fun u hu => hb ?_) ⟨v, ?_, rfl⟩
    · rw [mem_ball] at hp ⊢
      rw [mem_closedBall] at hu
      calc dist u v ≤ dist u ((p.1 : ℂ) + p.2 * Complex.I) + dist ((p.1 : ℂ) + p.2 * Complex.I) v := dist_triangle _ _ _
        _ < ε := by linarith
    · rw [mem_closedBall, dist_comm]; exact (mem_ball.1 hp).le
  rw [e]
  refine @MeasurableSet.iInter _ _ (readSigma P (F i)) _ _ fun p => @MeasurableSet.iInter _ _ (readSigma P (F i)) _ _ fun n =>
    @MeasurableSet.iInter _ _ (readSigma P (F i)) _ _ fun hB => h.part i _ ?_
  exact (isCompact_closedBall _ _).image_of_continuousOn (hρ.mono (hB.trans hOH))

omit h in
/-- The characters of the moved field given a record. -/
theorem moved_int {Z : Type} [MeasurableSpace Z] {F' : HField → Z} {S' : Z → Set ℂ} {M : HField → HField} (hfd : GFF P id m) (k : Kern P F' S' M)
    {E : HField → HField} {T' : HTest → HTest} {c : HTest → ℝ} {ρ : ℂ → ℂ} (hT : Tgt E T' c ρ) (hρ : BijOn ρ H H) (hρc : ContinuousOn ρ H) (ξ : HTest)
    {C : Set HField} (hC : MeasurableSet[readSigma P F'] C) :
    ∫ x in C, cis (E x ξ) ∂P = ∫ x in C, charGaussian (E (M x) ξ) (greenCov (H ∩ ρ ⁻¹' (H \ S' (F' x))) ξ ξ) ∂P := by
  have := hfd.1
  have hle := N30_2Ker.readSigma_le (P := P) F'
  have iA : Integrable (fun x : HField => cis (x (T' ξ))) P := by
    have h1 := N44_2Fin.cis_int (P := P) (N29_8Fin.memLp_gff (f := id) hfd (T' ξ)).1 1
    simpa using h1
  have e1 : ∀ a b : ℝ, cis (a + b) = cis b * cis a := fun a b => by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : (fun x : HField => cis (E x ξ)) = fun x => cis (c ξ) * cis (x (T' ξ)) := by funext x; rw [hT.val, e1]
  rw [e2, integral_const_mul, ← setIntegral_condExp hle iA hC, ← integral_const_mul]
  refine setIntegral_congr_ae (hle _ hC) ?_
  filter_upwards [k.green.2.2 (T' ξ), k.isOpen] with x a1 a2 _
  have a1' : condExp (readSigma P F') P (fun x : HField => cis (x (T' ξ))) x = charGaussian (M x (T' ξ)) (greenCov (H \ S' (F' x)) (T' ξ) (T' ξ)) := a1
  have hB : IsOpen (H ∩ ρ ⁻¹' (H \ S' (F' x))) := hρc.isOpen_inter_preimage QuantumZipper.isOpen_H a2
  have e3 : ρ '' (H ∩ ρ ⁻¹' (H \ S' (F' x))) = H \ S' (F' x) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv.2
    · intro hy
      obtain ⟨v, hv, rfl⟩ := hρ.surjOn hy.1
      exact ⟨v, ⟨hv, hy⟩, rfl⟩
  have e4 := hT.cov _ hB inter_subset_left ξ
  rw [e3] at e4
  rw [a1', e4, hT.val]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The projection identities** in a moved frame. -/
theorem prj {E : HField → HField} {T' : HTest → HTest} {c : HTest → ℝ} {ρ : ℂ → ℂ} (hT : Tgt E T' c ρ) (hρ : BijOn ρ H H) (hρc : ContinuousOn ρ H)
    (i : ℕ) (O : Window) (hO : (O : Set ℂ) ⊆ H) (g : zsSub (O : Set ℂ)) (Ξ : HTest) {D : Set HField}
    (hD : MeasurableSet[readSigma P (Qr F U y₀ i)] D) (hDO : ∀ x ∈ D, ρ '' (O : Set ℂ) ⊆ V i x) :
    ∫ x in D, cis (E x (lapTest O g + Ξ)) ∂P = projFactor O g Ξ * ∫ x in D, cis (E x Ξ) ∂P := by
  have := h.prob
  have hint : ∀ ξ : HTest, Integrable (fun x : HField => cis (E x ξ)) P := fun ξ => by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => (N29_8Fin.norm_cis _).le)
    have h1 : Measurable fun x : HField => E x ξ := (N25_2.measurable_fld_iff.1 hT.meas ξ)
    have h2 : Continuous cis := by unfold cis; fun_prop
    exact (h2.measurable.comp h1).aestronglyMeasurable
  rw [← integral_const_mul]
  refine cyl h.meas h.order i (hint _) ((hint Ξ).const_mul _) (h.open_ev i hρc O.isOpen hO) (fun J C hC hCJ => ?_) hD hDO
  obtain ⟨Z, _, F', S', M, k, j1, j2, j3⟩ := h.joint i J
  rw [integral_const_mul, moved_int h.gff k hT hρ hρc _ (j1 _ hC), moved_int h.gff k hT hρ hρc _ (j1 _ hC), ← integral_const_mul]
  refine setIntegral_congr_ae (N30_2Ker.readSigma_le (P := P) F' _ (j1 _ hC)) ?_
  filter_upwards [k.isOpen, k.harm, j3] with x a1 a2 a3 hx
  obtain ⟨hx1, hx2⟩ := hCJ x hx
  refine N29_8Fin.cg_factor (hρc.isOpen_inter_preimage QuantumZipper.isOpen_H a1) inter_subset_left (hT.harm _ a1 sdiff_subset _ a2) hO (fun v hv => ⟨hO hv, ?_⟩) g Ξ
  have hv' : ρ v ∈ V i x := hx1 ⟨v, hv, rfl⟩
  exact SphereTopology.isComp_subset (a3 hx2 ⟨_, hv'⟩) hv'

end Tree

end IGBlueprint.Lib.N44_2Fin
