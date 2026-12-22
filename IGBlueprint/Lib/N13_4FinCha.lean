import IGBlueprint.Lib.N13_4FinBi
import IGBlueprint.Lib.N10_9RwFin
import IGBlueprint.Lib.N10_9FinRun
import IGBlueprint.Lib.N9_4FinBuf
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 13.4: every stationary law is a row law of a strip chain

`exists_chain`: for a stationary law `ν` of the middle path there is a two-sided strip chain whose middle paths have law `ν`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_4Fin (GP rd wmap wmap_cont map_fold buf_eq wk K_eq redraw_eq isMiddle_iff wk_safe)
open IGBlueprint.Lib.N10_9Fin (exists_uM all_meas inSide_valid)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {ν : Measure Curve}

/-- The walks of one side in terms of the field. -/
theorem all_law (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) {M : Curve} (hM : Middle M) :
    AEMeasurable (⟨k, s, u, M⟩ : SideRun).all (⟨k, s, u, M⟩ : SideRun).law ∧
      (⟨k, s, u, M⟩ : SideRun).law.map (⟨k, s, u, M⟩ : SideRun).all = bufferedWalks k s u M := by
  set v := u.inSide (incident M s.sign) with hv
  have hvv : v.valid := inSide_valid hM s hu
  have hB : N8_1Fin.Base k s v := base k hk s v hvv
  have hD := N8_1Fin.dbl_of hB
  have hE : ContinuousOn (incident M s.sign).chart (closure half) := (middle_side hM s).emb.cont
  have h1 : (fun h => wmap (incident M s.sign).chart (bothPasses k s v h)) =ᵐ[(passWord k s v).field k]
      (⟨k, s, u, M⟩ : SideRun).all := by
    filter_upwards [N8_1Fin.down_facts hB] with h hh
    exact Prod.ext (map_fold hh.1) (map_fold hh.2.1)
  have h2 : AEMeasurable (fun h => wmap (incident M s.sign).chart (bothPasses k s v h)) ((passWord k s v).field k) :=
    (wmap_cont hE).measurable.comp_aemeasurable hD.meas
  refine ⟨h2.congr h1, ?_⟩
  rw [buf_eq hB]
  show ((passWord k s v).field k).map _ = _
  rw [← Measure.map_congr h1]
  exact (AEMeasurable.map_map_of_aemeasurable (wmap_cont hE).measurable.aemeasurable hD.meas).symm

/-- Both walks in terms of the two fields. -/
theorem walks_law (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {M : Curve} (hM : Middle M) :
    AEMeasurable (fun f => StripRow.walks (M, f) p k) (p.freshFields k M) ∧
      (p.freshFields k M).map (fun f => StripRow.walks (M, f) p k) = p.K k M := by
  obtain ⟨a1, e1⟩ := all_law hk .left (hp.1 .left) hM
  obtain ⟨a2, e2⟩ := all_law hk .right (hp.1 .right) hM
  have i1 : IsProbabilityMeasure (⟨k, .left, p.wall .left, M⟩ : SideRun).law := N7_1F.isProb_word k _
  have i2 : IsProbabilityMeasure (⟨k, .right, p.wall .right, M⟩ : SideRun).law := N7_1F.isProb_word k _
  have i3 : ∀ s, IsProbabilityMeasure (p.run k s M).law := fun s => N7_1F.isProb_word k _
  have b1 : AEMeasurable (fun f : HField × HField => (p.run k .left M).all f.1) (p.freshFields k M) :=
    a1.comp_fst
  have b2 : AEMeasurable (fun f : HField × HField => (p.run k .right M).all f.2) (p.freshFields k M) :=
    a2.comp_snd
  refine ⟨b1.prodMk b2, ?_⟩
  rw [K_eq hw]
  unfold wk
  rw [← e1, ← e2, Measure.map_congr a1.ae_eq_mk, Measure.map_congr a2.ae_eq_mk,
    Measure.map_prod_map _ _ a1.measurable_mk a2.measurable_mk]
  refine Measure.map_congr ?_
  have c1 := Measure.quasiMeasurePreserving_fst (μ := (p.run k .left M).law) (ν := (p.run k .right M).law)
    |>.ae a1.ae_eq_mk
  have c2 := Measure.quasiMeasurePreserving_snd (μ := (p.run k .left M).law) (ν := (p.run k .right M).law)
    |>.ae a2.ae_eq_mk
  filter_upwards [c1, c2] with f h1 h2 using Prod.ext h1 h2

/-- The fields given the middle path, as a kernel. -/
theorem exists_fresh (hk : ordinary k) (hp : p.valid) : ∃ F : Kernel Curve (HField × HField), IsMarkovKernel F ∧
    ∀ M, Middle M → F M = p.freshFields k M := by
  obtain ⟨U₁, h1, e1⟩ := exists_uM .left (hp.1 .left)
  obtain ⟨U₂, h2, e2⟩ := exists_uM .right (hp.1 .right)
  refine ⟨((WK k).comap (fun c => passWord k .left (U₁ c)) ((measurable_passWord k _).comp h1)) ×ₖ
    ((WK k).comap (fun c => passWord k .right (U₂ c)) ((measurable_passWord k _).comp h2)), inferInstance, fun M hM => ?_⟩
  rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, ← e1 M hM, ← e2 M hM,
    WK_eq hk (passWord_ordered (inSide_valid hM .left (hp.1 _))),
    WK_eq hk (passWord_ordered (inSide_valid hM .right (hp.1 _)))]
  rfl

/-- The walks are measurable for a random middle path with its fields. -/
theorem walks_aem (hk : ordinary k) (hp : p.valid) {F : Kernel Curve (HField × HField)} [IsMarkovKernel F]
    (hF : ∀ M, Middle M → F M = p.freshFields k M) [IsProbabilityMeasure ν] (hmid : ∀ᵐ M ∂ν, Middle M) :
    AEMeasurable (fun r : StripRow => r.walks p k) (ν ⊗ₘ F) := by
  have hm : ∀ᵐ r ∂(ν ⊗ₘ F), Middle r.1 := by
    have h1 : (ν ⊗ₘ F).map Prod.fst = ν := Measure.fst_compProd ν F
    rw [← h1] at hmid
    exact ae_of_ae_map measurable_fst.aemeasurable hmid
  have c1 : CL (ν ⊗ₘ F) Prod.fst Prod.snd F := by
    refine cl_of_map_eq measurable_fst.aemeasurable measurable_snd.aemeasurable ?_
    have h1 : (ν ⊗ₘ F).map Prod.fst = ν := Measure.fst_compProd ν F
    rw [h1]; exact Measure.map_id
  have key : ∀ s : Side, AEMeasurable (fun r : StripRow => (p.run k s r.1).all (s.select r.2.1 r.2.2)) (ν ⊗ₘ F) := by
    intro s
    refine all_meas (Y := fun r : StripRow => r.1) (M := fun r : StripRow => r.1) (u := p.wall s) (s := s) (k := k)
      (H := fun r : StripRow => s.select r.2.1 r.2.2) ⟨hk, hp.1 s, measurable_fst.aemeasurable, hm, ?_⟩
    obtain ⟨U, hU, hUe⟩ := exists_uM s (hp.1 s)
    have hsel : Measurable fun q : HField × HField => s.select q.1 q.2 := by
      cases s
      · exact measurable_fst
      · exact measurable_snd
    let K1 : Kernel Curve HField := (WK k).comap (fun z => passWord k s (U z)) ((measurable_passWord k s).comp hU)
    have c2 := c1.output (K' := K1) (T := fun q => s.select q.2.1 q.2.2) (hsel.comp measurable_snd) (by
      filter_upwards [hm] with r h2
      rw [hF _ h2]
      have i1 : ∀ t, IsProbabilityMeasure (p.run k t r.1).law := fun t => N7_1F.isProb_word k _
      have e1 : (p.freshFields k r.1).map (fun q : HField × HField => s.select q.1 q.2) = (p.run k s r.1).law := by
        show (((p.run k .left r.1).law.prod (p.run k .right r.1).law)).map _ = _
        cases s
        · exact Measure.fst_prod
        · exact Measure.snd_prod
      refine e1.trans ?_
      show (passWord k s ((p.wall s).inSide (incident r.1 s.sign))).field k = WK k (passWord k s (U r.1))
      rw [hUe _ h2, WK_eq hk (passWord_ordered (hUe _ h2 ▸ inSide_valid h2 s (hp.1 s)))])
    have c3 := c2.coarsen (K' := kap0 Curve k s) (g := fun z => (z, U z)) (measurable_id.prodMk hU)
      (Eventually.of_forall fun X => rfl)
    exact c3.congr (hm.mono fun X h2 => Prod.ext rfl (hUe _ h2).symm) (Eventually.of_forall fun X => rfl)
  exact (key .left).prodMk (key .right)

/-- **The update of a stationary law in terms of the fields.** -/
theorem pair_eq (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {F : Kernel Curve (HField × HField)}
    [IsMarkovKernel F] (hF : ∀ M, Middle M → F M = p.freshFields k M) [IsProbabilityMeasure ν]
    (hmid : ∀ᵐ M ∂ν, Middle M) {J : Measure Update} [IsProbabilityMeasure J] (hJ : J.map Update.old = ν)
    (hG : Given J Update.old Update.draws (p.K k)) :
    J.map (fun u => (u.old, u.draws)) = (ν ⊗ₘ F).map (fun r : StripRow => (r.1, r.walks p k)) := by
  have hW := walks_aem hk hp hF hmid
  obtain ⟨κ, hκ, h1, h2⟩ := N1_1.map_pair_eq_compProd hG
  rw [hJ] at h1 h2
  refine h2.trans ?_
  have e1 : (fun r : StripRow => (r.1, r.walks p k)) =ᵐ[ν ⊗ₘ F] fun r => (r.1, hW.mk _ r) :=
    hW.ae_eq_mk.mono fun r hr => Prod.ext rfl hr
  have hmk := hW.measurable_mk
  rw [Measure.map_congr e1]
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hS : MeasurableSet {r : Curve × (HField × HField) | r.1 ∈ A ∧ hW.mk _ r ∈ B} := (measurable_fst hA).inter (hmk hB)
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (measurable_fst.prodMk hmk) (hA.prod hB)]
  show _ = (ν ⊗ₘ F) {r : Curve × (HField × HField) | r.1 ∈ A ∧ hW.mk _ r ∈ B}
  rw [Measure.compProd_apply hS, ← lintegral_indicator hA]
  have h3 := Measure.ae_ae_of_ae_compProd hW.ae_eq_mk
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h3, hmid] with M a1 a2 a3
  by_cases hM : M ∈ A
  · rw [indicator_of_mem hM, a1, ← (walks_law hk hp hw a3).2]
    have a4 : (fun f => StripRow.walks (M, f) p k) =ᵐ[p.freshFields k M] fun f => hW.mk _ (M, f) := by
      rw [← hF M a3]; exact a2
    have a5 : Measurable fun f : HField × HField => hW.mk _ (M, f) := hmk.comp measurable_prodMk_left
    rw [Measure.map_congr a4, Measure.map_apply a5 hB, ← hF M a3]
    congr 1
    ext f; exact ⟨fun h => ⟨hM, h⟩, fun h => h.2⟩
  · rw [indicator_of_notMem hM]
    have : Prod.mk M ⁻¹' {r : Curve × (HField × HField) | r.1 ∈ A ∧ hW.mk _ r ∈ B} = ∅ :=
      eq_empty_of_forall_notMem fun f h => hM h.1
    rw [this, measure_empty]

/-- **The fields of the next row given its middle path and all rows before it.** -/
theorem given_fields {F : Kernel Curve (HField × HField)} [IsMarkovKernel F] {κ : Kernel StripRow StripRow}
    [IsMarkovKernel κ] {κ₁ : Kernel StripRow Curve} [IsMarkovKernel κ₁] (hκ : ∀ r, κ r = κ₁ r ⊗ₘ F)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → StripRow} {b : Ω → ℕ → StripRow}
    (h : Given P (fun X => (Y X, b X)) Z (fun z => κ z.1)) :
    Given P (fun X => ((Z X).1, cs (Y X) (b X))) (fun X => (Z X).2) (F ∘ Prod.fst) := by
  have cl : CL P (fun X => (Y X, b X)) Z (κ.comap Prod.fst measurable_fst) := cl_of_given h (.of_forall fun _ => rfl)
  have hg : Measurable fun q : (StripRow × (ℕ → StripRow)) × StripRow => (q.2.1, cs q.1.1 q.1.2) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_cs.comp measurable_fst)
  have hF1 : AEMeasurable (fun X => ((Z X).1, cs (Y X) (b X))) P := hg.comp_aemeasurable (h.1.prodMk h.2.1)
  refine ⟨hF1, measurable_snd.comp_aemeasurable h.2.1, (F.measurable.comp measurable_fst).aemeasurable,
    .of_forall fun _ => inferInstanceAs (IsProbabilityMeasure (F _)), fun S B hS hB => ?_⟩
  set I : (StripRow × (ℕ → StripRow)) × StripRow → ℝ≥0∞ := fun q => S.indicator 1 (q.2.1, cs q.1.1 q.1.2) with hI
  have mI : Measurable I := (measurable_one.indicator hS).comp hg
  have mB : Measurable fun q : (StripRow × (ℕ → StripRow)) × StripRow => B.indicator (1 : HField × HField → ℝ≥0∞) q.2.2 :=
    (measurable_one.indicator hB).comp (measurable_snd.comp measurable_snd)
  have mF : Measurable fun q : (StripRow × (ℕ → StripRow)) × StripRow => F q.2.1 B :=
    (F.measurable_coe hB).comp (measurable_fst.comp measurable_snd)
  have t1 := cl.test (fun q => I q * B.indicator 1 q.2.2) (mI.mul mB)
  have t2 := cl.test (fun q => I q * F q.2.1 B) (mI.mul mF)
  have l1 : P {X | ((Z X).1, cs (Y X) (b X)) ∈ S ∧ (Z X).2 ∈ B} =
      ∫⁻ X, I ((Y X, b X), Z X) * B.indicator 1 (Z X).2 ∂P := by
    have hn : NullMeasurableSet {X | ((Z X).1, cs (Y X) (b X)) ∈ S ∧ (Z X).2 ∈ B} P :=
      (hF1.nullMeasurableSet_preimage hS).inter ((measurable_snd.comp_aemeasurable h.2.1).nullMeasurableSet_preimage hB)
    rw [← lintegral_indicator_one₀ hn]
    refine lintegral_congr fun X => ?_
    by_cases h1 : ((Z X).1, cs (Y X) (b X)) ∈ S <;> by_cases h2 : (Z X).2 ∈ B <;> simp [indicator, h1, h2, hI]
  have l2 : ∫⁻ X in (fun X => ((Z X).1, cs (Y X) (b X))) ⁻¹' S, F (Z X).1 B ∂P = ∫⁻ X, I ((Y X, b X), Z X) * F (Z X).1 B ∂P := by
    rw [← lintegral_indicator₀ (hF1.nullMeasurableSet_preimage hS)]
    refine lintegral_congr fun X => ?_
    by_cases h1 : ((Z X).1, cs (Y X) (b X)) ∈ S <;> simp [indicator, h1, hI]
  rw [l1]
  refine Eq.trans (t1.trans (Eq.trans (lintegral_congr fun X => ?_) t2.symm)) l2.symm
  have m1 : Measurable fun y : StripRow => I ((Y X, b X), y) * B.indicator 1 y.2 := (mI.mul mB).comp measurable_prodMk_left
  have m2 : Measurable fun y : StripRow => I ((Y X, b X), y) * F y.1 B := (mI.mul mF).comp measurable_prodMk_left
  show ∫⁻ y, I ((Y X, b X), y) * B.indicator 1 y.2 ∂κ (Y X) = ∫⁻ y, I ((Y X, b X), y) * F y.1 B ∂κ (Y X)
  rw [hκ, Measure.lintegral_compProd m1, Measure.lintegral_compProd m2]
  refine lintegral_congr fun M => ?_
  show ∫⁻ f, S.indicator 1 (M, cs (Y X) (b X)) * B.indicator 1 f ∂F M = ∫⁻ f, S.indicator 1 (M, cs (Y X) (b X)) * F M B ∂F M
  rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB, lintegral_const, measure_univ, mul_one]

/-- **Every stationary law is the law of the middle paths of a strip chain.** -/
theorem exists_chain (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hν : p.stationary k ν) :
    ∃ P : Measure Chain, StripChain p k P ∧ P.map (fun X => X.old 0) = ν := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨J, ⟨hJp, hJo, hm0, hG1, hG2⟩, hJn⟩ := hν
  have hνp : IsProbabilityMeasure ν := by
    rw [← hJo]; exact (Measure.isProbabilityMeasure_map_iff hG1.1).2 hJp
  have hmid : ∀ᵐ M ∂ν, Middle M := hm0.mono fun M h => (isMiddle_iff hw).1 h
  obtain ⟨F, hFm, hF⟩ := exists_fresh hk hp
  have hW := walks_aem hk hp hF hmid
  have hpair := pair_eq hk hp hw hF hmid hJo hG1
  set π : Measure StripRow := ν ⊗ₘ F with hπ
  have hπp : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  have hπf : π.map Prod.fst = ν := Measure.fst_compProd ν F
  have hWp : AEMeasurable (fun r : StripRow => (r.1, r.walks p k)) π := measurable_fst.aemeasurable.prodMk hW
  -- the redraw of a row
  have hR : AEMeasurable (fun r : StripRow => p.redraw k (shields (r.walks p k))) π := by
    have h1 := hG2.2.2.1
    rw [hpair] at h1
    exact h1.comp_aemeasurable hWp
  have hRp : ∀ᵐ r ∂π, IsProbabilityMeasure (p.redraw k (shields (StripRow.walks r p k))) := by
    have h1 := hG2.2.2.2.1
    rw [hpair] at h1
    exact ae_of_ae_map hWp h1
  obtain ⟨κ₁, hκ₁, hκR⟩ := N1_1.exists_markov_version hR hRp
  let κ : Kernel StripRow StripRow := (Kernel.id ×ₖ F) ∘ₖ κ₁
  have hκ : ∀ r, κ r = κ₁ r ⊗ₘ F := fun r => by
    show ((Kernel.id ×ₖ F) ∘ₖ κ₁) r = _
    rw [Kernel.comp_apply, Measure.compProd_eq_comp_prod]
  have hinv1 : κ₁ ∘ₘ π = ν := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.bind_apply hB κ₁.aemeasurable]
    have h1 : ∫⁻ r, κ₁ r B ∂π = ∫⁻ r, p.redraw k (shields (StripRow.walks r p k)) B ∂π :=
      lintegral_congr_ae (hκR.mono fun r hr => by simp only [hr])
    have h2 := hG2.2.2.2.2 univ B .univ hB
    rw [preimage_univ, Measure.restrict_univ] at h2
    have h3 : AEMeasurable (fun z : Curve × Walks => p.redraw k (shields z.2) B) (J.map fun u => (u.old, u.draws)) :=
      (Measure.measurable_coe hB).comp_aemeasurable hG2.2.2.1
    have h4 : J.map Update.new B = J {u | (u.old, u.draws) ∈ univ ∧ u.new ∈ B} := by
      rw [Measure.map_apply_of_aemeasurable hG2.2.1 hB]
      congr 1; ext u; simp
    rw [← hJn, h4, h2, h1]
    rw [← lintegral_map' h3 hG2.1, hpair]
    rw [hpair] at h3
    exact (lintegral_map' h3 hWp).symm
  have hinv : κ ∘ₘ π = π := by
    show ((Kernel.id ×ₖ F) ∘ₖ κ₁) ∘ₘ π = π
    rw [← Measure.comp_assoc, hinv1, ← Measure.compProd_eq_comp_prod]
  obtain ⟨P, hP, hsh, h0, hnext⟩ := two_sided π κ hinv
  have hrow : ∀ j : ℤ, P.map (fun X => X j) = π := fun j => by
    have h1 : P.map (fun X : ℤ → StripRow => X j) = (P.map fun X i => X (i + j)).map fun X => X 0 := by
      have m1 : Measurable fun (X : ℤ → StripRow) (i : ℤ) => X (i + j) := measurable_pi_iff.2 fun i => measurable_pi_apply _
      have m2 : Measurable fun X : ℤ → StripRow => X 0 := measurable_pi_apply 0
      refine Eq.trans ?_ (Measure.map_map m2 m1).symm
      congr 1; funext X; show X j = X (0 + j); rw [zero_add]
    rw [h1, hsh j, h0]
  have hrm : ∀ j : ℤ, ∀ᵐ X ∂P, Middle (X j).1 := fun j => by
    rw [← hπf, ← hrow j] at hmid
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable (ae_of_ae_map measurable_fst.aemeasurable hmid)
  refine ⟨P, ⟨hP, fun j => ⟨hsh j, hrm j, ?_, ?_⟩⟩, ?_⟩
  · have h1 := given_fields hκ (hnext (j - 1))
    have e1 : ∀ n : ℕ, j - 1 - 1 - (n : ℤ) = j - 1 - ((n + 1 : ℕ) : ℤ) := fun n => by push_cast; ring
    have e2 : j - 1 + 1 = j := by ring
    simp only [e2] at h1
    have e3 : (fun X : Chain => ((X j).1, cs (X (j - 1)) fun n : ℕ => X (j - 1 - 1 - (n : ℤ)))) = fun X => X.past j := by
      funext X
      refine Prod.ext rfl (funext fun n => ?_)
      cases n with
      | zero => show X (j - 1) = X (j - 1 - ((0 : ℕ) : ℤ)); rw [Nat.cast_zero, sub_zero]
      | succ n => exact congrArg X (e1 n)
    rw [e3] at h1
    refine N14_1.given_kernel_congr h1 ?_
    have h4 : (P.map fun X : Chain => X.past j).map Prod.fst = ν := by
      rw [← hπf, ← hrow j]
      refine (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1).trans ?_
      have m2 : Measurable fun X : ℤ → StripRow => X j := measurable_pi_apply j
      exact (Measure.map_map measurable_fst m2).symm
    rw [← h4] at hmid
    exact (ae_of_ae_map measurable_fst.aemeasurable hmid).mono fun z hz => hF _ hz
  · have h1 := N29_2.given_comp_output (hnext j) (T := Prod.fst) measurable_fst
    refine N14_1.given_kernel_congr h1 ?_
    have h4 : (P.map fun X : ℤ → StripRow => (X j, fun n : ℕ => X (j - 1 - (n : ℤ)))).map Prod.fst = π := by
      rw [← hrow j]
      exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1
    have h3 := hκR
    rw [← h4] at h3
    refine (ae_of_ae_map measurable_fst.aemeasurable h3).mono fun z hz => ?_
    rw [← hz, hκ]
    exact Measure.fst_compProd _ _
  · show P.map (fun X => (X 0).1) = ν
    rw [← hπf, ← h0]
    exact (Measure.map_map measurable_fst (measurable_pi_apply 0)).symm

end IGBlueprint.Lib.N13_4Fin
