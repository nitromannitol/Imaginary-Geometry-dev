import IGBlueprint.Lib.N24_2FinRest

/-!
# Node 24.2: the conditional law of the restarted pair

`exists_kappa` is the conditional law of the rest and the recharted field given the code at `s`;
`givenL_disk` identifies it with the disk kernel under the disk kernel, and `core_rest` shows that it
has the survival property for the word at `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {a : CircleWord} {P Q : Measure DiskPair}

theorem Rm_cset (α σ b : ℝ) (s : ℝ≥0) (x : DiskPair) : (Rm α σ b s x).1 ∈ N21_3.Cset :=
  rest_mem_Cset (radC_mem _) s

/-- The code of a pair. -/
def pc (y : DiskPair) : RadialCode × DiskField := (encodeRadial y.1, y.2)
def pd (y : RadialCode × DiskField) : DiskPair := (decodeRadial y.1, y.2)

theorem measurable_pc : Measurable pc := (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
theorem measurable_pd : Measurable pd := (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd

theorem pd_pc {y : DiskPair} (h : y.1 ∈ N21_3.Cset) : pd (pc y) = y :=
  Prod.ext (decodeRadial_encode h) rfl

instance : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin

theorem stdAe_pair {P : Measure DiskPair} (h : ∀ᵐ x ∂P, x.1 ∈ N21_3.Cset) : StdAe P :=
  ⟨RadialCode × DiskField, inferInstance, inferInstance, pc, pd, measurable_pc, measurable_pd,
    h.mono fun _ hx => pd_pc hx⟩

theorem exists_kappa [IsProbabilityMeasure Q] (α σ b : ℝ) (s : ℝ≥0) :
    ∃ κ : Kernel RadialCode DiskPair, IsMarkovKernel κ ∧
      GivenL Q (fun x => cod s x.1) (Rm α σ b s) κ := by
  have : Nonempty (RadialCode × DiskField) := ⟨pc (default, 0)⟩
  exact exists_givenL_code (measurable_cod1 s) (measurable_Rm α σ b s) measurable_pc measurable_pd
    (ae_of_all _ fun x => pd_pc (Rm_cset α σ b s x))

theorem Gp.atCut_ordered {μ : ℝ} {r : Radial} (h : Gp q μ a r) (s : ℝ≥0) : (r.atCut a s).ordered := by
  obtain ⟨B, hB⟩ := h.sol
  exact (hB.2 s (by rw [h.life]; exact le_top)).1

/-- The disk kernel is the conditional law of the restarted pair under the disk kernel. -/
theorem givenL_disk (hL : DiskKernels q b C L) (ha : a.ordered) {K₀ : Kernel CircleWord DiskPair}
    [IsMarkovKernel K₀] (hK : ∀ a : CircleWord, a.ordered → K₀ a = L a)
    (hg : ∀ᵐ x ∂L a, Gp q (b/Real.sqrt q) a x.1) (s : ℝ≥0) :
    GivenL (L a) (fun x => cod s x.1) (Rm (a.strength q) (chi q) b s)
      (K₀.comap (wd a s) (measurable_wd a s)) := by
  have hp := hL.1.2 a ha
  obtain ⟨-, -, M, -, hτ⟩ := hL.2 a ha
  have h1 := (hτ (fun _ => s) (recordStop_const s)).2.2
  have hr : (L a).restrict {x : DiskPair | ((s : ℝ≥0) : ℝ≥0∞) < x.1.life} = L a :=
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hg] with x hx
      show _ < _
      rw [hx.life]; exact ENNReal.coe_lt_top)
  simp only [hr] at h1
  have hmw : Measurable fun z : RMk.Rec => z.2.2 := measurable_snd.snd
  have h2 := givenL_of_given (K := K₀.comap (fun z : RMk.Rec => z.2.2) hmw) h1 (by
    filter_upwards [hg] with x hx
    exact (hK _ (hx.atCut_ordered s)).symm)
  have hcd : ∀ᵐ x ∂L a, (recordCode (x.1.record a s)).2 = cod s x.1 := by
    filter_upwards [hg] with x hx
    exact encodePast_eq_stopRadialCode hx.cset s
  have h3 := h2.coarsen (g := fun z => (recordCode z).2) (measurable_snd.comp measurable_recordCode)
    (K' := K₀.comap (wd a s) (measurable_wd a s)) (by
      filter_upwards [hg, hcd] with x hx hc
      rw [Kernel.comap_apply, Kernel.comap_apply, hc, wd_cod hx.cset hx.life]
      rfl)
  refine h3.congr hcd ?_
  filter_upwards [hg] with x hx
  exact (Rm_eq _ _ _ _ hx.cset).symm

/-- The path law of the fibres. -/
theorem fibre_fst [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P.map Prod.fst = Q.map Prod.fst)
    (α σ b : ℝ) (s : ℝ≥0) {κ κ' : Kernel RadialCode DiskPair} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hκ : GivenL P (fun x => cod s x.1) (Rm α σ b s) κ)
    (hκ' : GivenL Q (fun x => cod s x.1) (Rm α σ b s) κ') :
    ∀ᵐ z ∂P.map (fun x => cod s x.1), (κ z).map Prod.fst = (κ' z).map Prod.fst := by
  have hen : Measurable fun y : DiskPair => encodeRadial y.1 := measurable_encodeRadial.comp measurable_fst
  have hR := measurable_Rm α σ b s
  have hc1 : ∀ (R : Measure DiskPair) [IsProbabilityMeasure R] (η : Kernel RadialCode DiskPair)
      [IsMarkovKernel η], GivenL R (fun x => cod s x.1) (Rm α σ b s) η →
      ∀ᵐ z ∂R.map (fun x => cod s x.1), ∀ᵐ y ∂η z, y.1 ∈ N21_3.Cset := by
    intro R _ η _ hη
    have hm := (measurable_cod1 s).prodMk hR
    have hS : MeasurableSet {x : RadialCode × DiskPair | x.2.1 ∈ N21_3.Cset} :=
      measurable_snd.fst N21_3.measurableSet_Cset
    have : ∀ᵐ x ∂R.map (fun x => (cod s x.1, Rm α σ b s x)), x.2.1 ∈ N21_3.Cset :=
      (ae_map_iff hm.aemeasurable hS).2 (ae_of_all _ fun x => Rm_cset α σ b s x)
    rw [hη.map_eq] at this
    exact Measure.ae_ae_of_ae_compProd this
  have hm0 := map_cod h s
  have hj : ∀ (R : Measure DiskPair) [IsProbabilityMeasure R] (η : Kernel RadialCode DiskPair)
      [IsMarkovKernel η], GivenL R (fun x => cod s x.1) (Rm α σ b s) η →
      ((R.map fun x => cod s x.1) ⊗ₘ η).map (fun x => (x.1, encodeRadial x.2.1)) =
        (R.map Prod.fst).map fun r => (cod s r, encodeRadial ((radC r).rest s)) := by
    intro R _ η _ hη
    rw [← hη.map_eq]
    have e1 := Measure.map_map (μ := R) (g := fun x : RadialCode × DiskPair => (x.1, encodeRadial x.2.1))
      (measurable_fst.prodMk (hen.comp measurable_snd)) ((measurable_cod1 s).prodMk hR)
    have e2 := Measure.map_map (μ := R) (g := fun r => (cod s r, encodeRadial ((radC r).rest s)))
      ((measurable_cod s).prodMk (measurable_encodeRadial.comp (measurable_rest' s))) measurable_fst
    exact e1.trans e2.symm
  have key := ae_map_of_joint (ν := P.map fun x => cod s x.1) (κ := κ) (κ' := κ') hen (by
    have h2 := hj Q κ' hκ'
    rw [← hm0] at h2
    exact (hj P κ hκ).trans ((congrArg _ h).trans h2.symm))
  have h2 := hc1 Q κ' hκ'
  rw [← hm0] at h2
  filter_upwards [key, hc1 P κ hκ, h2] with z hz h3 h4
  have h5 : ∀ (η : Measure DiskPair), (∀ᵐ y ∂η, y.1 ∈ N21_3.Cset) →
      η.map Prod.fst = (η.map fun y => encodeRadial y.1).map decodeRadial := by
    intro η hη
    rw [Measure.map_map measurable_decodeRadial hen]
    refine Measure.map_congr ?_
    filter_upwards [hη] with y hy
    exact (decodeRadial_encode hy).symm
  rw [h5 _ h3, h5 _ h4, hz]

/-- **The survival property restarts.** -/
theorem core_rest (hL : DiskKernels q b C L) (ha : a.ordered) {K₀ : Kernel CircleWord DiskPair}
    [IsMarkovKernel K₀] (hK : ∀ a : CircleWord, a.ordered → K₀ a = L a)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r)
    (hP : Core q (b/Real.sqrt q) a (L a) P) (s : ℚ≥0) {κ : Kernel RadialCode DiskPair} [IsMarkovKernel κ]
    (hκ : GivenL P (fun x => cod s x.1) (Rm (a.strength q) (chi q) b s) κ) :
    ∀ᵐ z ∂P.map (fun x => cod s x.1),
      Core q (b/Real.sqrt q) (wd a s z) (L (wd a s z)) (κ z) := by
  set μ := b/Real.sqrt q with hμ
  have := hP.prob
  have hpK := hL.1.2 a ha
  have hfK : (L a).map Prod.fst = radial q μ a := (hL.2 a ha).1.1
  have hgP : ∀ᵐ x ∂P, Gp q μ a x.1 := ae_good_pair hP.fst hg
  have hgK : ∀ᵐ x ∂L a, Gp q μ a x.1 := ae_good_pair hfK hg
  have hκ' := givenL_disk hL ha hK hgK s
  have hPK : P.map Prod.fst = (L a).map Prod.fst := hP.fst.trans hfK.symm
  have hord : ∀ᵐ z ∂P.map (fun x => cod s x.1), (wd a s z).ordered := by
    refine ae_map_of_ae' (measurable_cod1 s) (stdAe_pair (hgP.mono fun _ h => h.cset)) (stdAe_std _) ?_
    filter_upwards [hgP] with x hx
    rw [wd_cod hx.cset hx.life]
    exact hx.atCut_ordered _
  have hfst := fibre_fst hPK (a.strength q) (chi q) b s hκ hκ'
  -- the field given the codes
  have hker : ∀ t : ℚ≥0, ∃ (N N' : Kernel (RadialCode × RadialCode) DiskField), IsMarkovKernel N ∧
      IsMarkovKernel N' ∧
      (∀ᵐ z ∂P.map (fun x => cod s x.1), GivenL (κ z) (fun y => cod t y.1) Prod.snd (Kernel.sectR N z)) ∧
      (∀ᵐ z ∂P.map (fun x => cod s x.1),
        GivenL (K₀ (wd a s z)) (fun y => cod t y.1) Prod.snd (Kernel.sectR N' z)) ∧
      ∀ᵐ z ∂P.map (fun x => cod s x.1), ∀ᵐ p ∂(κ z).map (fun y => cod t y.1),
        Cc (dm t p) (N (z, p)) (N' (z, p)) := by
    intro t
    obtain ⟨ν, hν, h1⟩ := exists_givenL (P := P) (measurable_cod1 ((s : ℝ≥0) + t)) (measurable_snd (α := Radial) (β := DiskField))
    obtain ⟨ν', hν', h1'⟩ := exists_givenL (P := L a) (measurable_cod1 ((s : ℝ≥0) + t)) (measurable_snd (α := Radial) (β := DiskField))
    have hN : ∀ (η : Kernel RadialCode DiskField) [IsMarkovKernel η] {r : Radial}, Gp q μ a r →
        tk (η.comap (glue s) (measurable_glue s)) (measurable_Tm (a.strength q) (chi q) b s) (pr s t r) =
          (η (cod ((s : ℝ≥0) + t) r)).map (r.rechart (a.strength q) (chi q) b s) := by
      intro η _ r hr
      rw [tk_apply, Kernel.comap_apply, pr_eq _ _ hr.cset, glue_cod hr.cset hr.life]
      congr 1
      funext k
      exact Tm_eq _ _ _ _ hr.cset hr.life _ _
    refine ⟨tk (ν.comap (glue s) (measurable_glue s)) (measurable_Tm (a.strength q) (chi q) b s),
      tk (ν'.comap (glue s) (measurable_glue s)) (measurable_Tm (a.strength q) (chi q) b s),
      inferInstance, inferInstance, fibre_field hgP _ _ s t h1 hκ, ?_, ?_⟩
    · rw [map_cod hPK s]
      exact fibre_field hgK _ _ s t h1' hκ'
    · have h2 := hP.cond hfK (s + t) (ν := ν) (ν' := ν') (by push_cast; exact h1) (by push_cast; exact h1')
      have h3 : ∀ᵐ x ∂P, Cc (dm t (pr s t x.1).2)
          (tk (ν.comap (glue s) (measurable_glue s)) (measurable_Tm (a.strength q) (chi q) b s) (pr s t x.1))
          (tk (ν'.comap (glue s) (measurable_glue s)) (measurable_Tm (a.strength q) (chi q) b s) (pr s t x.1)) := by
        filter_upwards [ae_of_ae_map (measurable_cod1 _).aemeasurable h2, hgP] with x hx hgx
        rw [hN ν hgx, hN ν' hgx, pr_eq _ _ hgx.cset]
        dsimp only
        rw [dm_cod (rest_mem_Cset hgx.cset _) (rest_life hgx.life _)]
        push_cast at hx
        rw [dm_cod hgx.cset hgx.life] at hx
        refine cc_rechart hgx.cset _ _ _ ?_ hx
        have h4 := measurable_rechart' (a.strength q) (chi q) b s (Y := DiskField) (f := fun _ => x.1)
          (k := fun k => k) measurable_const measurable_id
        rwa [radC_of_mem hgx.cset] at h4
      have h4 := ae_map_of_ae' ((measurable_pr s t).comp measurable_fst)
        (stdAe_pair (hgP.mono fun _ h => h.cset)) (stdAe_std _)
        (p := fun y => Cc (dm t y.2)
          (tk (ν.comap (glue s) (measurable_glue s)) (measurable_Tm (a.strength q) (chi q) b s) y)
          (tk (ν'.comap (glue s) (measurable_glue s)) (measurable_Tm (a.strength q) (chi q) b s) y)) h3
      have := Kernel.IsMarkovKernel.map κ (measurable_cod1 t)
      have h5 : P.map (pr s t ∘ Prod.fst) =
          (P.map fun x => cod s x.1) ⊗ₘ (κ.map fun y => cod t y.1) := by
        rw [← compProd_map_snd κ (measurable_cod1 t), ← hκ.map_eq]
        exact (Measure.map_map (μ := P) (g := fun x : RadialCode × DiskPair => (x.1, cod t x.2.1))
          (measurable_fst.prodMk ((measurable_cod1 t).comp measurable_snd))
            ((measurable_cod1 s).prodMk (measurable_Rm _ _ _ _))).symm
      rw [h5] at h4
      filter_upwards [Measure.ae_ae_of_ae_compProd h4] with z hz
      rwa [Kernel.map_apply _ (measurable_cod1 t)] at hz
  choose N N' _ _ h1 h2 h3 using hker
  filter_upwards [hord, hfst, ae_all_iff.2 h1, ae_all_iff.2 h2, ae_all_iff.2 h3] with z hz h0 h1 h2 h3
  have hz' := hK _ hz
  have hpL := hL.1.2 _ hz
  have hfL : (L (wd a s z)).map Prod.fst = radial q μ (wd a s z) := (hL.2 _ hz).1.1
  rw [Kernel.comap_apply, hz', hfL] at h0
  rw [hz'] at h2
  exact core_of_cond h0 hfL fun t => ⟨_, _, inferInstance, inferInstance, h1 t, h2 t, h3 t⟩

end IGBlueprint.Lib.N24_2Fin
