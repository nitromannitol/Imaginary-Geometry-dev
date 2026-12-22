import IGBlueprint.Lib.N30_5FinFamRun

/-!
# Node 30.5, `FamilyLaw`: the records and the lattice

`toFam`, `toExits`: the record of the complete rays and the records of all stages are read from each other. `given_move`:
a conditional law may be moved between two such observations. `lattice_eq`: a displacement of bounded cost is constant on
the components of the union of the complete ranges, so the lattice of the complete rays is the one of the first stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinFam

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_5Fin

/-! ### Conditional laws -/

section Given

variable {Ω X Y C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
  {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {J : Ω → C}

/-- **The conditional law given an equivalent observation.** -/
theorem given_move {K : X → Measure C} (h : Given P F J K) (hK : Measurable K) (hKp : ∀ z, IsProbabilityMeasure (K z))
    {f : Y → X} (hf : Measurable f) (hfe : ∀ᵐ x ∂P, f (G x) = F x) (hFG : Recovers P F G) :
    Given P G J (K ∘ f) := by
  obtain ⟨hF, g, hg, hge⟩ := hFG
  have hG : AEMeasurable G P := (hg.comp_aemeasurable hF).congr hge
  refine ⟨hG, h.2.1, (hK.comp hf).aemeasurable, ae_of_all _ fun y => hKp _, fun A B hA hB => ?_⟩
  have e1 : P {x | G x ∈ A ∧ J x ∈ B} = P {x | F x ∈ g ⁻¹' A ∧ J x ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hge] with x hx
    show (G x ∈ A ∧ J x ∈ B) = (g (F x) ∈ A ∧ J x ∈ B)
    rw [hx]
  rw [e1, h.2.2.2.2 _ _ (hg hA) hB]
  have e2 : (F ⁻¹' (g ⁻¹' A) : Set Ω) =ᵐ[P] G ⁻¹' A := by
    filter_upwards [hge] with x hx
    show (g (F x) ∈ A) = (G x ∈ A)
    rw [hx]
  rw [setLIntegral_congr e2]
  exact lintegral_congr_ae (ae_restrict_of_ae (hfe.mono fun x hx => by
    show K (F x) B = K (f (G x)) B
    rw [hx]))

end Given

variable {n : ℕ} [NeZero n] {Ω : Type} {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {x : Ω}

/-! ### The records -/

/-- The index of the complete ray. -/
def ixf (d : Survey n) (g : Fin n → Ray) (i : Fin n) : ℤ := Request.index ⟨i, .full, false⟩ d.b.U d.z g

omit [NeZero n] in
theorem ix_cut {g : Fin n → Ray} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (i : Fin n) (k : ℕ) (b : Bool) :
    Request.index ⟨i, .cut (et d g i k), b⟩ d.b.U d.z g = ixf d g i := by
  show (g i 0).index (min (et d g i k) (et d g i 0)) = (g i 0).index (et d g i 0)
  rw [min_eq_right (et_mono (hg i) (Nat.zero_le k))]

/-- The entry of a ray stopped at its exit number `k`. -/
def enc (d : Survey n) (g : Fin n → Ray) (i : Fin n) (k : ℕ) : Entry n :=
  (i, .cut (et d g i k), false, fun j => ((g i j).absolute (et d g i k)).addIndex (-ixf d g i))

theorem exr_Z (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (k : ℕ) :
    (exr d h γ k).Z x = List.ofFn fun l : Fin k => enc d (γ x) (lb' n l) (l / n) := by
  show Schedule.record _ _ (γ x) _ _ = _
  rw [record_eq]
  refine congrArg List.ofFn (funext fun l => ?_)
  show (lb' n l, RayCut.cut _, false, fun j => ((γ x (lb' n l) j).absolute (et d (γ x) (lb' n l) (l / n))).addIndex
    (-(Request.index ⟨lb' n l, .cut (et d (γ x) (lb' n l) (l / n)), false⟩ d.b.U d.z (γ x)))) = _
  rw [ix_cut hg]; rfl

omit [NeZero n] in
theorem fam_Z : (famRun d h γ).Z x = List.ofFn fun i : Fin n =>
    ((i, .full, false, Ray.addIndex (γ x i) (-ixf d (γ x) i)) : Entry n) := by
  show Schedule.record _ _ (γ x) _ _ = _
  rw [record_eq]
  rfl

/-- The record of the complete rays from the records of the stages. -/
def toFam (n : ℕ) [NeZero n] (w : ℕ → Reports n) : Reports n :=
  List.ofFn fun i : Fin n => ((i, .full, false, fun k => (entry (w k) (k * n + i)).2.2.2 k) : Entry n)

theorem measurable_toFam : Measurable (toFam n) :=
  measurable_ofFn fun i => measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_pi_iff.2 fun k => (measurable_pi_apply k).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
      ((measurable_entry (k * n + i)).comp (measurable_pi_apply k))))))

theorem toFam_eq (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) :
    toFam n (fun k => (exr d h γ (n * (k + 1))).Z x) = (famRun d h γ).Z x := by
  rw [fam_Z]
  refine congrArg List.ofFn (funext fun i => ?_)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_)))
  obtain ⟨h1, h2, h3⟩ := lb_block i k
  show (entry ((exr d h γ (n * (k + 1))).Z x) (k * n + i)).2.2.2 k = (γ x i k).addIndex _
  rw [exr_Z hg]
  have h4 := entry_ofFn (fun l : Fin (n * (k + 1)) => enc d (γ x) (lb' n l) (l / n)) ⟨k * n + i, h1⟩
  rw [show ((⟨k * n + i, h1⟩ : Fin (n * (k + 1))) : ℕ) = k * n + i from rfl, h2, h3] at h4
  rw [h4]
  show ((γ x i k).absolute (et d (γ x) i k)).addIndex _ = _
  rw [show (γ x i k).absolute (et d (γ x) i k) = γ x i k from ((hg i).cons k).1.2.2]

/-- The time of an exit, read from an entry. -/
def etE (d : Survey n) (i : Fin n) (k : ℕ) (e : Entry n) : ℝ :=
  onGood (fun a => a.exitTime (exhauster (around d.b.U (d.z i)) k)) (e.2.2.2 k)

/-- The records of the stages from the record of the complete rays. -/
def toExits (d : Survey n) (L : Reports n) (j : ℕ) : Reports n :=
  List.ofFn fun l : Fin (n * (j + 1)) =>
    ((lb' n l, .cut (etE d (lb' n l) (l / n) (entry L (lb' n l))), false, fun k =>
      N27_3K2.absR (etE d (lb' n l) (l / n) (entry L (lb' n l)), (entry L (lb' n l)).2.2.2 k)) : Entry n)

theorem measurable_toExits : Measurable (toExits d) := by
  have hr : ∀ i k : ℕ, Measurable fun L : Reports n => (entry L i).2.2.2 k := fun i k =>
    (measurable_pi_apply k).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (measurable_entry i))
  refine measurable_pi_iff.2 fun j => measurable_ofFn fun l => ?_
  have ht : Measurable fun L : Reports n => etE d (lb' n l) (l / n) (entry L (lb' n l)) :=
    (measurable_onGood (f := fun a => a.exitTime (exhauster (around d.b.U (d.z (lb' n l))) (l / n)))
      (N22_1Fin.measurable_exitTime _)).comp (hr _ _)
  exact measurable_const.prodMk ((measurable_cutOf.comp ht).prodMk (measurable_const.prodMk
    (measurable_pi_iff.2 fun k => N27_3K2.meas_absR.comp (ht.prodMk (hr _ k)))))

theorem toExits_eq (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) :
    toExits d ((famRun d h γ).Z x) = fun k => (exr d h γ (n * (k + 1))).Z x := by
  funext j
  rw [exr_Z hg]
  refine congrArg List.ofFn (funext fun l => ?_)
  generalize lb' n l = i
  generalize (l : ℕ) / n = b
  have h1 : entry ((famRun d h γ).Z x) i = (i, .full, false, Ray.addIndex (γ x i) (-ixf d (γ x) i)) := by
    rw [fam_Z, entry_ofFn]
  have hG : ∀ k, (γ x i k).addIndex (-ixf d (γ x) i) ∈ Good := fun k => good_addIndex ((hg i).adm k).good _
  have h2 : etE d i b (i, .full, false, Ray.addIndex (γ x i) (-ixf d (γ x) i)) = et d (γ x) i b := by
    unfold etE
    exact onGood_eq (f := fun a => a.exitTime (exhauster (around d.b.U (d.z i)) b)) (hG b)
  rw [h1, h2]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_)))
  exact N27_3K2.absR_eq (r := (et d (γ x) i b, (γ x i k).addIndex (-ixf d (γ x) i))) (hG k)

/-! ### The lattice -/

omit [NeZero n] in
/-- **A displacement of bounded cost is constant on the components** of the union of the limit sets. -/
theorem same_val {U : Window} {E : ℕ → Plates n} {a : Charges n} {c : Fin n → ℂ} (ha : finiteCost U E a)
    (hm : ∀ i, Monotone fun t => E t i) (hcn : ∀ t i, IsPreconnected (E t i)) (hfar : ∀ i y, ∃ p ∈ E 0 i, p ≠ y)
    (hU : ∀ t i, E t i ⊆ points U) (hc : ∀ i, c i ∈ E 0 i) {i j : Fin n}
    (hij : c i ∈ connectedComponentIn (⋃ l, ⋃ t, E t l) (c j)) : a i = a j := by
  by_contra hne
  let D : (Fin n → Prop) → Set ℂ := fun S => ⋃ l, ⋃ (_ : S l), ⋃ t, E t l
  have hD : ∀ S : Fin n → Prop, ∀ l, S l → (⋃ t, E t l) ⊆ D S := fun S l hl =>
    subset_iUnion₂ (s := fun l (_ : S l) => ⋃ t, E t l) l hl
  have hcl : ∀ (S : Fin n → Prop) y, y ∈ closure (D S) → ∃ l, S l ∧ y ∈ closure (⋃ t, E t l) := fun S y hy => by
    simp only [D, closure_iUnion_of_finite, mem_iUnion, exists_prop] at hy
    exact hy
  have hcov : (⋃ l, ⋃ t, E t l) ⊆ closure (D fun l => a l = a j) ∪ closure (D fun l => a l ≠ a j) := fun y hy => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    by_cases h : a l = a j
    · exact Or.inl (subset_closure (hD (fun l => a l = a j) l h hl))
    · exact Or.inr (subset_closure (hD (fun l => a l ≠ a j) l h hl))
  have hsub := connectedComponentIn_subset (⋃ l, ⋃ t, E t l) (c j)
  have h0 : ∀ l, c l ∈ ⋃ t, E t l := fun l => mem_iUnion.2 ⟨0, hc l⟩
  obtain ⟨y, hy, hy1, hy2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ isClosed_closure
    isClosed_closure (hsub.trans hcov)
    ⟨c j, mem_connectedComponentIn (mem_iUnion.2 ⟨j, h0 j⟩), subset_closure (hD (fun l => a l = a j) j rfl (h0 j))⟩
    ⟨c i, hij, subset_closure (hD (fun l => a l ≠ a j) i hne (h0 i))⟩
  obtain ⟨l, hl, hyl⟩ := hcl _ _ hy1
  obtain ⟨l', hl', hyl'⟩ := hcl _ _ hy2
  have hyU : y ∈ points U := by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hy)
    obtain ⟨t, ht⟩ := mem_iUnion.1 hl
    exact hU t l ht
  exact hl' ((N30_3FinJn.eq_of_touch ha (hm l) (hm l') (fun t => hcn t l) (fun t => hcn t l') hyU (hfar l y) (hfar l' y)
    hyl hyl').symm.trans hl)

omit [NeZero n] in
theorem fam_active (i : Fin n) : (famRun d h γ).active x i := by show RayCut.full ≠ .seed; simp

omit [NeZero n] in
theorem fam_piece (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (i : Fin n) :
    (famRun d h γ).pieces x i = ⋃ t, pc d (γ x) t i := by
  refine (ite_eq_left (fam_active i)).trans ?_
  exact iUnion_congr fun t => (sn_et (hg i) t).symm

/-- **The lattice of the complete rays** is the one of the rays at their first exits, for the same plates. -/
theorem lattice_eq (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (hz : ∀ i, d.z i ∈ points d.b.U)
    (hfar : ∀ i, ∃ y ∈ (exr d h γ n).pieces x i, y ≠ d.z i) :
    (famRun d h γ).lattice x (pc d (γ x)) = (exr d h γ n).lattice x (pc d (γ x)) := by
  have hp : ∀ i, (exr d h γ n).pieces x i = pc d (γ x) 0 i := fun i => by
    rw [exr_piece, lb_lt, Nat.div_eq_of_lt i.2]
  have hanc : ∀ i, (exr d h γ n).anchor x i = d.z i := fun i => congrArg d.z (exr_label i)
  have hin : ∀ i, d.z i ∈ pc d (γ x) 0 i := fun i => (sn_geo (hg i) _).2.2
  have hfar' : ∀ i y, ∃ p ∈ pc d (γ x) 0 i, p ≠ y := fun i y => by
    obtain ⟨w, hw, hne⟩ := hfar i
    rw [hp] at hw
    by_cases h : w = y
    · exact ⟨d.z i, hin i, fun e => hne (h.trans e.symm)⟩
    · exact ⟨w, hw, h⟩
  ext a
  refine and_congr_left fun hf => ?_
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun i hi => absurd (exr_active i) hi, fun i j hij => h2 i j ⟨fam_active i, fam_active j, ?_⟩,
      fun hU i _ hj => h3 hU i (fam_active i) fun j hji _ => hj j hji (exr_active j)⟩
    have h4 := hij.2.2
    rw [hanc, hanc] at h4
    refine connectedComponentIn_mono _ (iUnion_mono fun l => ?_) h4
    rw [hp, fam_piece hg]
    exact subset_iUnion (fun t => pc d (γ x) t l) 0
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun i hi => absurd (fam_active i) hi, fun i j hij => ?_,
      fun hU i _ hj => h3 hU i (exr_active i) fun j hji _ => hj j hji (fam_active j)⟩
    have h4 := hij.2.2
    rw [iUnion_congr fun l => fam_piece hg l] at h4
    exact same_val (c := d.z) hf (fun i => pc_mono hg i) (fun t i => (sn_geo (hg i) _).2.1.isPreconnected) hfar'
      (fun t i => sn_sub (hg i) (hz i) ⟨t, le_rfl⟩) hin h4

end IGBlueprint.Lib.N30_5FinFam
