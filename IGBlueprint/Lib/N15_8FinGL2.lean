import IGBlueprint.Lib.N15_8FinGL

/-!
# Node 15.8: the coupling of the two readings

`xi_law`, `pi_law`: both triples have the law of the image of a product with the law of a chord of
`(k-4; 0, -k/2)`. `exists_gl`: a coupling of `(x,(r,l))` and `(y,v)` with the relations `Rel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {k ρ : ℝ}

/-- The rest of the path after its visit. -/
def rest (v : Curve) : Curve := v.part (v.firstTime wall) 1

theorem measurable_rest : Measurable rest :=
  CurveMeas.measurable_part.comp (measurable_id.prodMk
    ((N2_9.measurable_firstTime closed_wall).prodMk measurable_const))

/-- The first line from the second one and the cut path. -/
def backc (q : Curve × Curve) : Curve :=
  glue ((N15_5Fin.join .left (q.1, q.2.map turn)).map up, q.1.map up)

theorem measurable_backc : Measurable backc :=
  measurable_glue.comp (((N61_1.measurable_cmap cont_up).comp ((N15_5Fin.measurable_join .left).comp
    (measurable_fst.prodMk ((N61_1.measurable_cmap cont_turn).comp measurable_snd)))).prodMk
        ((N61_1.measurable_cmap cont_up).comp measurable_fst))

/-- The second arm in the pocket of the first line. -/
def Gm (g : Curve × Curve → Curve) (z : (Curve × Curve) × Curve) : Curve :=
  outread (z.1.2, inread (g (z.1.2, z.1.1), z.2))

theorem measurable_Gm {g : Curve × Curve → Curve} (hg : Measurable g) : Measurable (Gm g) := by
  have h1 : Measurable fun z : (Curve × Curve) × Curve => z.1.2 := measurable_snd.comp measurable_fst
  have h2 : Measurable fun z : (Curve × Curve) × Curve => z.1.1 := measurable_fst.comp measurable_fst
  exact measurable_outread.comp (h1.prodMk (measurable_inread.comp
    ((hg.comp (h1.prodMk h2)).prodMk measurable_snd)))

/-- The law of the pair of lines. -/
def lines (k ρ : ℝ) : Measure (Curve × Curve) :=
  ((chordal k (near k ρ)).prod (chordal k (far k ρ))).map fun z => (z.1, back z)

theorem lines_eq (H : Par k ρ) : lines k ρ =
    ((adjLaw k ρ (-k/2)).prod (chordal k (outgoing k))).map fun z => (second z, z.1) := by
  have h := congrArg (Measure.map Prod.swap) (two_readings H.flow H.two H.low H.land)
  rw [Measure.map_map measurable_swap (measurable_fst.prodMk measurable_second),
    Measure.map_map measurable_swap (measurable_back.prodMk measurable_fst)] at h
  exact h.symm

/-- **The law of the triple of the first reading.** -/
theorem xi_law (H : Par k ρ) {g : Curve × Curve → Curve} (hg : Measurable g)
    (hge : ∀ᵐ z ∂(adjLaw k ρ (-k/2)).prod (chordal k (outgoing k)), z.2 = g (z.1, second z) ∧
      Pair g z.1 (second z)) :
    ((adjLaw k ρ (-k/2)).prod (stripArms k)).map
        (fun z => ((second (z.1, z.2.1), z.1), outread (z.1, z.2.2))) =
      ((lines k ρ).prod (chordal k (endw k 1))).map fun z => (z.1, Gm g z) := by
  have := adj_prob H
  have := out_prob H
  have := endw_prob (k := k) H.flow.1 zero_le_one
  set α := adjLaw k ρ (-k/2)
  set μ := chordal k (outgoing k)
  set Λ := chordal k (endw k 1)
  have m1 : Measurable fun z : Curve × Curve => (z.1, inread z) := measurable_fst.prodMk measurable_inread
  have m2 : Measurable fun z : Curve × Arms => ((second (z.1, z.2.1), z.1), outread (z.1, z.2.2)) :=
    ((measurable_second.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      measurable_fst).prodMk (measurable_outread.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have m3 : Measurable fun z : Curve × Curve => (second z, z.1) := measurable_second.prodMk measurable_fst
  have m4 : Measurable fun z : (Curve × Curve) × Curve => (z.1, Gm g z) :=
    measurable_fst.prodMk (measurable_Gm hg)
  have e1 : α.prod (stripArms k) =
      (α.prod (μ.prod Λ)).map (Prod.map id fun z : Curve × Curve => (z.1, inread z)) := by
    rw [strip_eq H.flow.1 H.land, ← Measure.map_prod_map α (μ.prod Λ) measurable_id m1, Measure.map_id]
  rw [e1, ← Measure.prodAssoc_prod, Measure.map_map (measurable_id.prodMap m1) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map m2 ((measurable_id.prodMap m1).comp MeasurableEquiv.prodAssoc.measurable),
    lines_eq H]
  have e2 : (((α.prod μ).map fun z => (second z, z.1)).prod Λ) =
      ((α.prod μ).prod Λ).map (Prod.map (fun z => (second z, z.1)) id) := by
    rw [← Measure.map_prod_map (α.prod μ) Λ m3 measurable_id, Measure.map_id]
  rw [e2, Measure.map_map m4 (m3.prodMap measurable_id)]
  refine Measure.map_congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := α.prod μ) (ν := Λ)).ae hge] with z hz
  show ((second (z.1.1, z.1.2), z.1.1), outread (z.1.1, inread (z.1.2, z.2))) =
    ((second z.1, z.1.1), outread (z.1.1, inread (g (z.1.1, second z.1), z.2)))
  rw [← hz.1]

theorem hits_live {v : Curve} (h : Hits v) (hv : Good v) : v ∈ (setStop wall).live := by
  have hc := h.cut hv
  have hI : v.firstTime wall ∈ I := ⟨hc.mem.1.le, hc.mem.2.le⟩
  refine ⟨⟨⟨_, hI⟩, ?_⟩, fun he => ?_⟩
  · rw [← N17_2Chart.run_coe v ⟨_, hI⟩]
    obtain ⟨x, hx, he⟩ := hc.hit
    exact mem_wall.2 (Or.inr ⟨x, show x ≤ -1 from le_of_lt hx, he⟩)
  · obtain ⟨x, -, hx⟩ := h
    have h1 : (v.through wall).finish = pole := by
      rw [show v.through wall = v from he]; exact hv.2.2.1
    rw [h1] at hx
    exact OnePoint.coe_ne_infty _ hx

theorem tail_rest {v : Curve} (hv : Good v) : (setStop wall).tail v = rest v := by
  refine N1_1.after_part v (N15_4Fin.ft_mem wall v) (N1_1.Lc_pos_of_ne ?_)
  rw [hv.2.1, hv.2.2.1]
  exact OnePoint.coe_ne_infty _

/-- **The law of the triple of the second reading.** -/
theorem pi_law (H : Par k ρ) {g : Curve × Curve → Curve} (hg : Measurable g)
    (hge : ∀ᵐ z ∂(adjLaw k ρ (-k/2)).prod (chordal k (outgoing k)), z.2 = g (z.1, second z) ∧
      Pair g z.1 (second z)) :
    ((chordal k (near k ρ)).prod (chordal k (far k ρ))).map
        (fun z => ((z.1, back z), pread (z.1, rest z.2))) =
      ((lines k ρ).prod (chordal k (endw k 1))).map fun z => (z.1, Gm g z) := by
  have := near_prob H
  have := far_prob H
  have := adj_prob H
  have := out_prob H
  have := endw_prob (k := k) H.flow.1 zero_le_one
  have hfl := far_legal' H.flow H.two H.low
  -- the pair of lines is a pair with its arm
  have hpair : ∀ᵐ z ∂(chordal k (near k ρ)).prod (chordal k (far k ρ)), Pair g (back z) z.1 := by
    have h1 := AeFactor.ae_map_of_ae (π := fun z : Curve × Curve => (second z, z.1))
      (measurable_second.prodMk measurable_fst) (p := fun q => Pair g q.2 q.1)
      (hge.mono fun z hz => hz.2)
    rw [← lines_eq H] at h1
    exact ae_of_ae_map (measurable_fst.prodMk measurable_back).aemeasurable h1
  set β := chordal k (near k ρ)
  set γ := chordal k (far k ρ)
  set Λ := chordal k (endw k 1)
  have hgood : ∀ᵐ v ∂γ, Good v ∧ Hits v := by
    filter_upwards [N5_3Fin.legal_good ⟨H.flow.1, H.flow.2.le⟩ hfl, hits_ae H.flow H.two H.low]
      with v h1 h2
    exact ⟨h1, h2⟩
  have hres : γ.restrict (setStop wall).live = γ :=
    Measure.restrict_eq_self_of_ae_mem (hgood.mono fun v hv => hits_live hv.2 hv.1)
  obtain ⟨K, hK, hKr⟩ := restart_far H.flow H.two H.neg H.neg' hfl
  rw [show chordal k (far k ρ) = γ from rfl, hres] at hK hKr
  have m4 : Measurable fun z : (Curve × Curve) × Curve => (z.1, Gm g z) :=
    measurable_fst.prodMk (measurable_Gm hg)
  have m5 : Measurable fun z : Curve × Curve => (z.1, back z) := measurable_fst.prodMk measurable_back
  have m6 : Measurable fun z : Curve × Curve => ((z.1, back z), pread (z.1, rest z.2)) :=
    m5.prodMk (measurable_pread.comp (measurable_fst.prodMk (measurable_rest.comp measurable_snd)))
  have e2 : (lines k ρ).prod Λ = ((β.prod γ).prod Λ).map (Prod.map (fun z => (z.1, back z)) id) := by
    unfold lines
    rw [← Measure.map_prod_map (β.prod γ) Λ m5 measurable_id, Measure.map_id]
  have m7 : Measurable fun z : Curve × (Curve × Curve) => ((z.1, back (z.1, z.2.1)),
      Gm g ((z.1, back (z.1, z.2.1)), z.2.2)) := by
    have := m4.comp ((m5.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable)
    exact this
  rw [e2, Measure.map_map m4 (m5.prodMap measurable_id)]
  have e3 : ((β.prod γ).prod Λ) = (β.prod (γ.prod Λ)).map MeasurableEquiv.prodAssoc.symm := by
    rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    simp
  rw [e3, Measure.map_map (m4.comp (m5.prodMap measurable_id)) MeasurableEquiv.prodAssoc.symm.measurable]
  refine prod_section m6 m7 ?_
  filter_upwards [good_near H.flow H.low, near_off_floor H, Measure.ae_ae_of_ae_prod hpair]
    with y ⟨hy, hy1⟩ hav hyp
  have hInn := exists_inn hy hy1
  have mcut : Measurable fun v : Curve => v.through wall := N2_9.measurable_through closed_wall
  have hcut : ∀ᵐ c ∂γ.map (setStop wall).cut, ∃ v, Good v ∧ Hits v ∧ c = v.through wall ∧
      Pair g (backc (y, c)) y := by
    refine AeFactor.ae_map_of_ae mcut ?_
    filter_upwards [hgood, hyp] with v h1 h2
    exact ⟨v, h1.1, h1.2, rfl, h2⟩
  have mb : Measurable fun c => backc (y, c) := measurable_backc.comp measurable_prodMk_left
  have mH : Measurable fun z : Curve × Curve => Gm g ((y, backc (y, z.1)), z.2) :=
    (measurable_Gm hg).comp ((measurable_const.prodMk (mb.comp measurable_fst)).prodMk measurable_snd)
  have mp : Measurable fun e => pread (y, e) := measurable_pread.comp measurable_prodMk_left
  have key := given_image hK (Λ := Λ) mp mH (by
    filter_upwards [hcut, hKr] with c ⟨v, hv, hh, hcv, h1, h2, h3, h4⟩ hr
    obtain ⟨U, f, a, r1, r2, r3, r4⟩ := hr
    have hc := hh.cut hv
    have hcp : c = v.part 0 (v.firstTime wall) := hcv
    have hx : backc (y, c) = back (y, v) := by rw [hcv]; rfl
    obtain ⟨hS, -⟩ := second_back hInn hv hc
    rw [← hx] at hS
    obtain ⟨υ', σ, τ, hc', hJ, hs⟩ := hS
    obtain ⟨σ', τ', hJ', hr'⟩ := h4
    obtain ⟨rfl, rfl⟩ := hJ.unique hJ' h1.1 (simple_up hy.1 hy.2.2.2)
    have hυ : υ' = v.firstTime wall := hc'.time.symm
    subst hυ
    rw [hcp] at r1 r2 r3
    exact rest_law H.flow.1 hInn hav (exists_out h1 h2) (exists_inc h3) hv hc hJ hs hr' r1 r2 r3 r4)
  -- from the cut path to the first line
  have m8 : Measurable fun z : Curve × Curve => (((y, backc (y, z.1)), z.2) : (Curve × Curve) × Curve) :=
    (measurable_const.prodMk (mb.comp measurable_fst)).prodMk measurable_snd
  have hT : AEMeasurable (fun v => ((setStop wall).cut v, pread (y, (setStop wall).tail v))) γ :=
    hK.1.prodMk (mp.comp_aemeasurable hK.2.1)
  have key' := congrArg (Measure.map fun z : Curve × Curve =>
    (((y, backc (y, z.1)), z.2) : (Curve × Curve) × Curve)) key
  rw [AEMeasurable.map_map_of_aemeasurable m8.aemeasurable hT,
    Measure.map_map m8 (measurable_fst.prodMk mH)] at key'
  have e4 : (γ.map (setStop wall).cut).prod Λ = (γ.prod Λ).map (Prod.map (setStop wall).cut id) := by
    rw [← Measure.map_prod_map γ Λ (show Measurable (setStop wall).cut from mcut) measurable_id,
      Measure.map_id]
  rw [e4, Measure.map_map (m8.comp (measurable_fst.prodMk mH))
    ((show Measurable (setStop wall).cut from mcut).prodMap measurable_id)] at key'
  refine Eq.trans (Measure.map_congr ?_) key'
  filter_upwards [hgood] with v hv
  show ((y, back (y, v)), pread (y, rest v)) =
    ((y, back (y, v)), pread (y, (setStop wall).tail v))
  rw [tail_rest hv.1]

/-- The relations of the two readings. -/
structure Rel (x : Curve) (a : Arms) (y v : Curve) : Prop where
  hy : y = second (x, a.1)
  hx : x = back (y, v)
  hl : outread (x, a.2) = pread (y, rest v)

/-- **The coupling of the two readings.** -/
theorem exists_gl (H : Par k ρ) : ∃ J : Measure ((Curve × Arms) × (Curve × Curve)),
    J.map Prod.fst = (adjLaw k ρ (-k/2)).prod (stripArms k) ∧
    J.map Prod.snd = (chordal k (near k ρ)).prod (chordal k (far k ρ)) ∧
    ∀ᵐ z ∂J, Rel z.1.1 z.1.2 z.2.1 z.2.2 := by
  obtain ⟨g, hg, hge⟩ := arm_factor H
  have := near_prob H
  have := far_prob H
  have := adj_prob H
  have := out_prob H
  have := endw_prob (k := k) H.flow.1 zero_le_one
  have : IsProbabilityMeasure (stripArms k) := by
    rw [strip_eq H.flow.1 H.land]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk measurable_inread).aemeasurable).2 inferInstance
  have m1 : Measurable fun z : Curve × Arms => ((second (z.1, z.2.1), z.1), outread (z.1, z.2.2)) :=
    ((measurable_second.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      measurable_fst).prodMk (measurable_outread.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have m2 : Measurable fun z : Curve × Curve => ((z.1, back z), pread (z.1, rest z.2)) :=
    (measurable_fst.prodMk measurable_back).prodMk (measurable_pread.comp
      (measurable_fst.prodMk (measurable_rest.comp measurable_snd)))
  have hlaw := (xi_law H hg hge).trans (pi_law H hg hge).symm
  obtain ⟨J, h1, h2, h3⟩ := N8_3Fin.fiber_coupling ((adjLaw k ρ (-k/2)).prod (stripArms k))
    ((chordal k (near k ρ)).prod (chordal k (far k ρ))) m1 m2
    (measurableSet_eq_fun measurable_fst measurable_snd) (ε := 0) fun A hA => by
      rw [add_zero, ← Measure.map_apply m1 hA, ← Measure.map_apply m2 hA, hlaw]
  refine ⟨J, h1, h2, ?_⟩
  have h4 : ∀ᵐ z ∂J, ((second (z.1.1, z.1.2.1), z.1.1), outread (z.1.1, z.1.2.2)) =
      ((z.2.1, back z.2), pread (z.2.1, rest z.2.2)) :=
    ae_iff.2 (nonpos_iff_eq_zero.1 h3)
  filter_upwards [h4] with z hz
  have a1 := congrArg (fun q => q.1.1) hz
  have a2 := congrArg (fun q => q.1.2) hz
  have a3 := congrArg (fun q => q.2) hz
  exact ⟨a1.symm, a2, a3⟩

end IGBlueprint.Lib.N15_8Fin
