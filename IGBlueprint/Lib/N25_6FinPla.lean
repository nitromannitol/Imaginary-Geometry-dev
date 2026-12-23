import IGBlueprint.Lib.N25_6FinThe

/-!
# Node 25.6: the comparison at a fixed record

`Fibre`: the data of the conditional law of the plane pair and the proper field at one absolute
record. `Fibre.tested`: the opened pair of the exit satisfies the interior test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N22_1Fin (StdAe ae_map_of_ae' Leaves SamePast Gap Good dec toW stdAe_trip)

/-- The point `x` of the sample space has the record `(s, e₁)`. -/
structure Pt (p : Seed) (V O U : Window) (s : ℝ) (e₁ : PlaneRay) (l : ℤ)
    (x : PlanePair p × Fld U) : Prop where
  good : x.1.1 ∈ Good
  adm : x.1.1.admissible
  leaves : Leaves V x.1.1
  le : s ≤ x.1.1.exitTime V
  past : e₁ = ((x.1.1.addIndex l).exitRay V).absolute s
  gap : ∃ k, Gap O x k

variable {p : Seed} {V O U : Window} {s : ℝ} {e₁ : PlaneRay} {m : ℂ → ℝ}

theorem Pt.same {l : ℤ} {x : PlanePair p × Fld U} (h : Pt p V O U s e₁ l x) :
    SamePast (x.1.1.addIndex l) e₁ s ∧ SamePast ((x.1.1.addIndex l).exitRay V) e₁ s := by
  have h1 : SamePast (x.1.1.addIndex l) ((x.1.1.addIndex l).exitRay V) s :=
    (SamePast.absolute _ _).mono h.le
  have h2 : SamePast ((x.1.1.addIndex l).exitRay V) e₁ s := by
    rw [h.past]; exact SamePast.absolute _ _
  exact ⟨⟨h1.U.trans h2.U, h1.X.trans h2.X, h1.η.trans h2.η⟩, h2⟩

/-- **The fibre over one record.** -/
structure Fibre (p : Seed) (V O U : Window) (m : ℂ → ℝ) (s : ℝ) (e₁ : PlaneRay)
    (Γ : Measure (PlanePair p × Fld U)) (lv : PlanePair p × Fld U → ℤ)
    (pm : PlanePair p × Fld U → ExitPair U) (L : CircleWord → Measure DiskPair) : Prop where
  prob : IsProbabilityMeasure Γ
  good : e₁ ∈ Good
  pts : ∀ᵐ x ∂Γ, Pt p V O U s e₁ (lv x) x
  pmm : Measurable pm
  pme : ∀ᵐ x ∂Γ, pm x = ((x.1.1.addIndex (lv x)).exitRay V, x.2)
  gau : ∃ M : Fld U, e₁.grounded p m s M ∧ ∀ φ : Test U, ∫ x, cis (x.2 φ) ∂Γ =
    charGaussian (M φ) (greenCov (points U \ e₁.trace s) φ φ)
  cmp : ∃ G : PlanePair p → Rdg p.r, Measurable G ∧ (∀ᵐ x ∂Γ, G x.1 = rdg p s x.1) ∧
    Equivalent (Γ.map fun x => G x.1) ((L (e₁.initial p.ρ s)).map (diskReduction p.r))

theorem Fibre.tested {Γ : Measure (PlanePair p × Fld U)} {lv : PlanePair p × Fld U → ℤ}
    {pm : PlanePair p × Fld U → ExitPair U} {L : CircleWord → Measure DiskPair}
    (F : Fibre p V O U m s e₁ Γ lv pm L) (hp : p.good) (hL : DiskKernels p.q p.b p.C L)
    (hU : ZBAdmissible U) (hm : Harmonic (points U) m) (h0V : (0 : ℂ) ∈ points V)
    (hVO : insideCompactly V O) (hOU : insideCompactly O U) {o : Opening} {N : Nest}
    (ha : o.a = e₁.lifted p.ρ s) (hu : o.usable N) (hun : o.unforced)
    (hmaps : MapsTo (localCoord (e₁.inv s) ∘ o.f) (closure (points N.outer.inside)) (points V)) :
    o.tested N p.q ((Γ.map pm).map (o.fromExit N p s)) := by
  have := F.prob
  have hr := N21_3Fin.r_pos hp
  have hN := hu.2.1
  have hVU : points V ⊆ points U := subset_closure.trans (hVO.2.trans (subset_closure.trans hOU.2))
  have hmid : points N.middle.inside ⊆ closure (points N.outer.inside) := fun z hz => by
    rw [← clos_eq_closure]
    exact clos_mono hN.2.2.2.2 (subset_closure ⟨z, hz, rfl⟩)
  -- a regular representative
  obtain ⟨x₀, hx₀⟩ := F.pts.exists
  obtain ⟨hs0, -⟩ := hx₀.same
  set e := x₀.1.1.addIndex (lv x₀) with he
  have hinv : e.inv s = e₁.inv s := hs0.inv le_rfl
  have hrec : PlRec p e s U o N := by
    refine ⟨hp, ?_, ?_, hU, ?_, ?_, hu, hun, fun z hz => ?_⟩
    · exact fun t => N26_1Fin.geometricTo_addIndex _ _ (hx₀.adm.2 t).1
    · exact N22_1Fin.pit_outside hx₀.adm s
    · exact (N22_1Fin.trace_sub hx₀.good hx₀.leaves h0V hx₀.le).trans
        (hVO.2.trans (subset_closure.trans hOU.2))
    · rw [ha, hs0.lifted le_rfl]
    · have h1 := hmaps (hmid hz)
      rw [← hinv] at h1
      exact hVU h1
  obtain ⟨o', hB⟩ := exists_bank hu.1 hN
  obtain ⟨hso, -, -⟩ := hrec.turned
  have hu0 := hso.usable.1 hu
  have hini : e.initial p.ρ s = e₁.initial p.ρ s := by
    unfold PlaneRay.initial PlaneRay.v PlaneRay.w
    rw [hs0.U (mem_Iic.2 le_rfl), hs0.X (mem_Iic.2 le_rfl)]
  have hS : Surv (geo_of_valid hu0.1) p.q p.b p.C (L (norm0 p e s o).a) :=
    surv_of_kernels hp.1 _ hu0.1.1 hL
  obtain ⟨hw, G, hGm, hE, hcut⟩ := hrec.disk_side hB hu0 hS
  obtain ⟨⟨t, ht, hg, hEt, hKt, hRg⟩, hC⟩ := exists_tub_ae hp.1 hu0 hS
  have := hS.prob
  obtain ⟨R, hRm, hRe, hRq⟩ := F.cmp
  have hR1 : Measurable fun x : PlanePair p × Fld U => R x.1 := hRm.comp measurable_fst
  rw [← hini] at hRq
  -- the path statements on the plane
  have hRg' : ∀ᵐ w ∂(L (norm0 p e s o).a).map (diskReduction p.r), Tube.Rg t w.1 := by
    refine ae_map_of_ae' (measurable_red p.r) (N24_2Fin.stdAe_pair hC) (stdAe_red hr ?_) hRg
    exact (ae_map_iff (measurable_red p.r).aemeasurable (measurable_fst measurableSet_Cset)).2 hC
  have hpath : ∀ᵐ x ∂Γ, Tube.Rg t (x.1.1.inward s) ∧
      o.toEdge N (x.1.1.inward s) = G (Bf p o N o' (rdg p s x.1)) := by
    have h1 := ae_of_ae_map hR1.aemeasurable (hRq.1.ae_le (hRg'.and hcut))
    filter_upwards [h1, hRe] with x hx hx2
    rw [hx2] at hx
    exact hx
  -- the readings
  obtain ⟨M, hM, hchar⟩ := F.gau
  have hg1 : Tendsto e₁.η atBot (𝓝 0) := by
    have h1 : Tendsto e.η atBot (𝓝 0) := (hx₀.adm.2 0).1.1
    exact hs0.tendsto h1
  have hMe : e.grounded p m s M := hs0.symm.grounded hg1 F.good.2.1.continuousOn le_rfl p hM
  have hreads := hrec.ae_reads hB hm hMe (Γ := Γ) (g := Prod.snd) measurable_snd fun φ => by
    rw [hchar φ, hs0.trace le_rfl]
  -- the frozen map on the fibre
  have hfld : ∀ᵐ x ∂Γ, Bf p o N o' (rdg p s x.1) =
      pullAdd N.middle.inside (fx e s o) (tm p e s o N) x.2 := by
    filter_upwards [F.pts, hreads] with x hx hx2
    obtain ⟨hs1, -⟩ := hx.same
    obtain ⟨k, hk⟩ := hx.gap
    have hsub : fx e s o '' points N.middle.inside ⊆ points O := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 := hmaps (hmid hz)
      rw [← hinv] at h1
      exact hVO.2 (subset_closure h1)
    obtain ⟨j, hj⟩ := hrec.plane_rep (H := x.1.2.rep) (g := x.2) (l := k)
      fun χ hχ => hk χ (hχ.trans hsub)
    have e1 : x.1.1.inv s = e.inv s := by
      rw [hinv]; exact hs1.inv le_rfl
    have e2 : x.1.1.chartTerm p s = e.chartTerm p s := by
      have h1 : (x.1.1.addIndex (lv x)).chartTerm p s = e.chartTerm p s := by
        funext z
        unfold PlaneRay.chartTerm
        rw [hs1.jCoord le_rfl, hs1.extLog le_rfl, hs1.extLog le_rfl, hs0.jCoord le_rfl,
          hs0.extLog le_rfl, hs0.extLog le_rfl]
      exact h1
    show sec _ _ _ (pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b)
      (reduceField p.r (pullAdd punctured (localCoord (x.1.1.inv s))
        (fun z => -x.1.1.chartTerm p s (localCoord (x.1.1.inv s) z)) x.1.2.rep)).rep) = _
    rw [e1, e2, hj]
    exact sec_shift hr hB.mass_one hx2 j
  have hfrom : ∀ᵐ x ∂Γ, o.fromExit N p s (pm x) = Th p o N o' G (R x.1) := by
    filter_upwards [F.pts, F.pme, hRe, hpath, hfld] with x hx hx1 hx2 hx3 hx4
    obtain ⟨hs1, hs2⟩ := hx.same
    have e1 : ((x.1.1.addIndex (lv x)).exitRay V).inv s = e.inv s := by
      rw [hinv]; exact hs2.inv le_rfl
    have e2 : ((x.1.1.addIndex (lv x)).exitRay V).chartTerm p s = e.chartTerm p s := by
      funext z
      unfold PlaneRay.chartTerm
      rw [hs2.jCoord le_rfl, hs2.extLog le_rfl, hs2.extLog le_rfl, hs0.jCoord le_rfl,
        hs0.extLog le_rfl, hs0.extLog le_rfl]
    have e3 : o.toEdge N (x.1.1.inward s) =
        o.toEdge N (((x.1.1.addIndex (lv x)).exitRay V).inward s) := by
      have hf : t.f = o.f := by rw [ht]; exact hso.f.symm
      have hi1 : x.1.1.inv s = e₁.inv s := hs1.inv le_rfl
      have h1 := edge_eq (l := lv x) hg hN hEt hKt (fun t => (hx.adm.2 t).1) hx3.1 hx.leaves hx.le
        (by rw [hf, hi1]; exact hmaps)
      rw [ht, ← hso.toEdge] at h1
      exact h1
    rw [hx1, hx2]
    refine Prod.ext ?_ ?_
    · show o.toEdge N (((x.1.1.addIndex (lv x)).exitRay V).inward s) = G (Bf p o N o' (rdg p s x.1))
      rw [← e3, hx3.2]
    · show pullAdd N.middle.inside (localCoord (((x.1.1.addIndex (lv x)).exitRay V).inv s) ∘ o.f)
        (fun z => o.windowTerm N p.q p.b z - ((x.1.1.addIndex (lv x)).exitRay V).chartTerm p s
          ((localCoord (((x.1.1.addIndex (lv x)).exitRay V).inv s) ∘ o.f) z)) x.2 =
        Bf p o N o' (rdg p s x.1)
      rw [hx4, e1, e2]; rfl
  -- the law
  have hBfm := measurable_Bf (o' := o') hp hu hrec.cont_term
  have hTm : Measurable (Th p o N o' G) := (hGm.comp hBfm).prodMk hBfm
  have hgood : ∀ᵐ x ∂Γ, (pm x).1 ∈ Good := by
    filter_upwards [F.pts, F.pme] with x hx hx1
    rw [hx1]
    exact N22_1Fin.good_absolute (N26_1Fin.good_addIndex hx.good _) _
  have hstd : StdAe Γ := stdAe_trip hp (F.pts.mono fun x hx => hx.good)
  have hstd' : StdAe (Γ.map pm) := N22_1Fin.stdAe_pair
    ((ae_map_iff F.pmm.aemeasurable (measurable_fst N22_1Fin.measurableSet_good)).2 hgood)
  obtain ⟨hd, hi, -⟩ := fx_conf hu hrec.gen (s := s)
  obtain ⟨-, -, -, htc, -⟩ := hrec.term_value
  have hPm : Measurable (pullAdd N.middle.inside (fx e s o) (tm p e s o N) :
      Fld U → Fld N.middle.inside) := measurable_pull hd hi hrec.maps htc
  let Ψ : ExitPair U → Curve × Fld N.middle.inside := fun z =>
    (G (pullAdd N.middle.inside (fx e s o) (tm p e s o N) z.2),
      pullAdd N.middle.inside (fx e s o) (tm p e s o N) z.2)
  have hΨ : Measurable Ψ := (hGm.comp (hPm.comp measurable_snd)).prodMk (hPm.comp measurable_snd)
  have hae : ∀ᵐ z ∂Γ.map pm, o.fromExit N p s z = Ψ z := by
    refine ae_map_of_ae' F.pmm hstd hstd' ?_
    filter_upwards [hfrom, F.pme, hRe, hfld] with x h1 h2 h3 h4
    rw [h1, h2, h3]
    show (G _, _) = (G _, _)
    rw [h4]
  have hAE : AEMeasurable (o.fromExit N p s) (Γ.map pm) := ⟨Ψ, hΨ, hae⟩
  have hlaw : (Γ.map pm).map (o.fromExit N p s) = (Γ.map fun x => R x.1).map (Th p o N o' G) := by
    rw [AEMeasurable.map_map_of_aemeasurable hAE F.pmm.aemeasurable, Measure.map_map hTm hR1]
    exact Measure.map_congr hfrom
  refine tested_of_equivalent hp.1 hN hw ?_
  rw [hlaw]
  exact ⟨(hRq.1.map hTm).trans hE.1, hE.2.trans (hRq.2.map hTm)⟩

end IGBlueprint.Lib.N25_6Fin
