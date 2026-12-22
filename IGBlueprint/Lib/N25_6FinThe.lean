import IGBlueprint.Lib.N25_6FinEdg
import IGBlueprint.Lib.N25_6FinDisk
import IGBlueprint.Lib.N25_6FinGsl
import IGBlueprint.Lib.N24_2FinRestB

/-!
# Node 25.6: reading the opened pair from the reduced pair

`Th`: the opened pair as a measurable function of the restarted pair, whose field is known modulo the
period: the representative is chosen with the correct reading at the bank, and the curve is the graph
of the field. `disk_side`: under the disk law this is the frozen window map of the opening with the
recorded word, so its law is equivalent to the chordal experiment.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N22_1Fin (StdAe ae_map_of_ae')
open IGBlueprint.Lib.N21_1Pair

theorem measurable_pull {U V : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hU : MapsTo f (points V) (points U)) (ha : ContinuousOn a (points V)) :
    Measurable (pullAdd V f a : Fld U → Fld V) := by
  obtain ⟨P, -, hP⟩ := N21_2Fin.pullAdd_formula hd hi hU
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun h : Fld U => pullAdd V f a h φ) = fun h : Fld U => h (P φ) + ∫ z, a z * φ z :=
    funext fun h => hP a ha h φ
  rw [e]
  exact (N2_3R.measurable_fld_iff.1 measurable_id (P φ)).add_const _

variable {p : Seed} {o o₀ o' : Opening} {N : Nest}

/-- The field of the opened pair with the correct reading at the bank. -/
def Bf (p : Seed) (o : Opening) (N : Nest) (o' : Opening) (w : Rdg p.r) : Fld N.middle.inside :=
  sec (bank N o') p.r (o.word.heights p.q o'.x)
    (pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b) w.2.rep)

/-- The opened pair read from the reduced pair. -/
def Th (p : Seed) (o : Opening) (N : Nest) (o' : Opening) (G : Fld N.middle.inside → Curve)
    (w : Rdg p.r) : Curve × Fld N.middle.inside := (G (Bf p o N o' w), Bf p o N o' w)

theorem measurable_Bf (hp : p.good) (hu : o.usable N)
    (hc : ContinuousOn (o.windowTerm N p.q p.b) (points N.middle.inside)) :
    Measurable (Bf p o N o') := by
  obtain ⟨hd, hi⟩ := opening_conf hu
  exact (measurable_sec _ _ _).comp ((measurable_pull hd hi (f_mid hu) hc).comp
    ((N21_2Fin.measurable_rep (V := punctured) (N21_3Fin.r_pos hp)).comp measurable_snd))

theorem measurable_red (r : ℝ) : Measurable (diskReduction r) := by
  have hpD : punctured ≤ dWin := interior_mono sdiff_subset
  exact measurable_fst.prodMk ((N21_2Fin.measurable_reduce r).comp
    ((N2_3R.measurable_restrictField hpD).comp measurable_snd))

theorem stdAe_red {r : ℝ} (hr : 0 < r) {P : Measure (Rdg r)} (h : ∀ᵐ x ∂P, x.1 ∈ Cset) : StdAe P := by
  have h1 : StandardBorelSpace (Fld punctured) := LQGMetric.standardBorelSpace_distOn punctured
  exact ⟨RadialCode × Fld punctured, inferInstance, inferInstance, cc, cd r, measurable_cc hr,
    measurable_cd r, h.mono fun _ hx => cd_cc hr hx⟩

/-- **The regular paths of the disk law.** -/
theorem exists_tub_ae {q b C : ℝ} (hq : 0 < q) (hu : o₀.usable N) {J : Measure DiskPair}
    (hS : Surv (geo_of_valid hu.1) q b C J) :
    (∃ t : Tube.Tub, t.toOpening = o₀ ∧ Tube.Ge t ∧ t.E = pt ⁻¹' N.inner.edge.trace ∧
      t.K = clos N.inner ∧ ∀ᵐ x ∂J, Tube.Rg t x.1) ∧ ∀ᵐ x ∂J, x.1 ∈ Cset := by
  obtain ⟨t, rfl, g, hE, -, hK⟩ := exists_tub hu
  have h1 := ae_of_ae_map measurable_fst.aemeasurable (Tube.ae_gd hq hu.1 g hS)
  refine ⟨⟨t, rfl, g, hE, hK, h1.mono fun x hx => hx.reg⟩, h1.mono fun x hx => ?_⟩
  obtain ⟨B, hB⟩ := hx.sol
  exact ⟨hB.1.1, hB.1.2.1⟩

variable {e : PlaneRay} {s : ℝ} {U : Window}

/-- **The disk side.** -/
theorem PlRec.disk_side (h : PlRec p e s U o N) (hB : Bank o N o')
    (hu : (norm0 p e s o).usable N) {J : Measure DiskPair}
    (hS : Surv (geo_of_valid hu.1) p.q p.b p.C J) :
    o.word.ready ∧ ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      Equivalent ((J.map (diskReduction p.r)).map (Th p o N o' G)) (o.model.experiment N p.q) ∧
      ∀ᵐ w ∂J.map (diskReduction p.r), o.toEdge N w.1 = G (Bf p o N o' w) := by
  have hr := N21_3Fin.r_pos h.hp
  have hN := h.use.2.1
  obtain ⟨hso, hc0, -⟩ := h.turned
  obtain ⟨hw, -, hm, hE⟩ := window_law h.hp.1 hu hS
  rw [← hso.model] at hE
  rw [← hso.word] at hw
  have := hS.prob
  obtain ⟨-, G, hGm, hG, -⟩ := tested_of_equivalent h.hp.1 hN hw hE
  have hrd := hB.model_reads h.hp.1 hN hw
  have h1 := ae_of_ae_map hm (hG.and (hE.1.ae_le hrd))
  have hBfm := measurable_Bf (o' := o') h.hp h.use h.cont_term
  have h2 : ∀ᵐ x ∂J, Bf p o N o' (diskReduction p.r x) =
      ((norm0 p e s o).toWindow N p.q p.b p.C x).2 := by
    filter_upwards [h1] with x hx
    obtain ⟨j, hj⟩ := h.disk_rep x.2
    show sec _ _ _ (pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b)
      (reduceField p.r (restrictField punctured x.2)).rep) = _
    rw [hj]
    exact sec_shift hr hB.mass_one hx.2 j
  have h3 : ∀ᵐ x ∂J, o.toEdge N (diskReduction p.r x).1 = G (Bf p o N o' (diskReduction p.r x)) := by
    filter_upwards [h1, h2] with x hx hx2
    rw [hx2, hx.1, hso.toEdge]; rfl
  refine ⟨hw, G, hGm, ?_, ?_⟩
  · have hTm : Measurable (Th p o N o' G) := (hGm.comp hBfm).prodMk hBfm
    rw [Measure.map_map hTm (measurable_red p.r)]
    have e1 : J.map (Th p o N o' G ∘ diskReduction p.r) =
        J.map ((norm0 p e s o).toWindow N p.q p.b p.C) := by
      refine Measure.map_congr ?_
      filter_upwards [h1, h2] with x hx hx2
      show (G _, _) = _
      rw [hx2, hx.1]
    rw [e1]; exact hE
  · obtain ⟨-, hC⟩ := exists_tub_ae h.hp.1 hu hS
    refine ae_map_of_ae' (measurable_red p.r) (N24_2Fin.stdAe_pair hC) (stdAe_red hr ?_) h3
    exact (ae_map_iff (measurable_red p.r).aemeasurable (measurable_fst measurableSet_Cset)).2 hC

end IGBlueprint.Lib.N25_6Fin
