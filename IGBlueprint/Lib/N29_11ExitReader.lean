import IGBlueprint.Lib.N22_1LocalGraph
import IGBlueprint.Lib.N22_1AbsoluteGraph
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N29_11
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N22_1

/-- For a generated transient ray, the path up to the first exit from a
window is read from the whole path, and also from the ray stopped there. -/
theorem exit_path_of_generated {U V : Window} (hV : exitWindow V U) {e : PlaneRay}
    (hgen : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) :
    e.exitPath V = e.path.through (pt '' points V)ᶜ ∧ (e.exitRay V).exitPath V = e.exitPath V := by
  have hhit := generated_has_exit hgen hV.1 (hV.2.2.1.isBounded.subset subset_closure)
  obtain ⟨hT,hStop⟩ := exitRay_stopped_of_hit hV.1 (N20_0.continuous_of_generated hgen).2 (hgen 0).1 hhit
  have hhit' : e.η (e.exitTime V)∉points V := by
    have hh := hStop.1
    change (e.exitRay V).η ((e.exitRay V).exitTime V)∉points V at hh
    rw [hT] at hh
    simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh
  have hprev (s : ℝ) (hs : s<e.exitTime V) : e.η s∈points V := by
    have hh := hStop.2.1 s (by rwa [hT])
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right hs.le] using hh
  refine ⟨exitPath_eq_through hV.1 hgen ht hhit' hprev,?_⟩
  unfold PlaneRay.exitPath
  rw [hT]
  apply N1_2.ofFun_congr
  intro t ht
  by_cases hz : t≤0
  · simp [PlaneRay.prefixTo,hz]
  · simp only [PlaneRay.prefixTo,hz,if_false,PlaneRay.exitRay,PlaneRay.absolute,Function.comp_apply]
    rw [min_eq_right (by linarith [Real.log_nonpos ht.1 ht.2])]

/-- One measurable reader of the local field quotient gives the exit path
of every proper exit prescription and of the plane entrance ray. -/
theorem exit_reader_two_sided (p : Seed) (hp : p.good) {U V O : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hGraph : PlaneGraph p) :
    ∃ A : Window, A ≤ O ∧ (points A).Nonempty ∧ ∃ k : ModField A p.r → Curve, Measurable k ∧
      (∀ J : Measure (ExitPair U), ExitPrescription p m V J →
        ∀ᵐ x ∂J, k (reduceField p.r (restrictDist A x.2)) = x.1.exitPath V) ∧
      (∀ᵐ y ∂entrance p, k (y.2.part A) = y.1.exitPath V) := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hS,hField⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  let T := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
  let I (x : N21_2.EntranceSample×ℤ) := ((absoluteSampler p F x).1.exitRay V,(absoluteSampler p F x).2)
  let S := T.map I
  have hS' : AbsoluteExitLaw p V S := hS
  have hField' : S.map Prod.snd=(P.prod volume).map (model 1 h) := hField
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 hKne hVO.2 (subset_closure.trans hO.2.2.2)
  have hA : (points G.A).Nonempty := G.A_nonempty hKne
  obtain ⟨hFull,hReduce⟩ := absolute_quotient_graph hp hV hA hGraph hF hJoin hRed hS'.1
  have hLocal := absolute_graph_collapse hh hU hV G hS' hFull
  obtain ⟨_,k,hk,hkS⟩ := hReduce hLocal
  have hI₀ := measurable_absoluteSampler p hF
  have hCont : ∀ᵐ x∂T,(absoluteSampler p F x).1∈planeCont :=
    ae_of_all _ fun x=>liftRay_cont (decodePlane_cont (x.1.1 0).1) x.2
  have hI : AEMeasurable I T :=
    (aemeasurable_exitRay (measurable_fst.comp hI₀) hCont V).prodMk
      (measurable_snd.comp hI₀).aemeasurable
  have hIc : ∀ᵐ x∂T,(I x).1∈planeCont := by
    filter_upwards [hCont] with x hx
    exact ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),hx.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.2.comp (continuous_const.min continuous_id)⟩
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (N21_2.EntranceSample×ℤ) := StandardBorelSpace.prod
  have hkT : ∀ᵐ x∂T, k (reduceField p.r (restrictDist G.A (I x).2)) = (I x).1.exitPath V :=
    ae_of_ae_map hI hkS
  refine ⟨G.A, subset_closure.trans G.AO.2, hA, k, hk, ?_, ?_⟩
  · intro J hJ
    obtain ⟨S₁,hS₁,hF₁,_,hden⟩ := reverse_absolute_exit_retained hh hU hV G hJ
    have hEq : S₁ = S := absolute_exit_unique hh.1 hp hV hS₁ hS' hF₁ hField'
    let E₀ (z : PlaneRay×PlaneField) : PlaneRay×Fld G.A := (z.1,restrictDist G.A z.2)
    let E₁ (z : PlaneRay×Fld U) : PlaneRay×Fld G.A := (z.1,restrictDist G.A z.2)
    have hE₀ : Measurable E₀ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
    have hE₁ : Measurable E₁ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
    have hac : J.map E₁ ≪ S.map E₀ := by
      dsimp only at hden
      change J.map E₁ ≪ S.map E₀
      rw [← hEq]
      change _ = J.map E₁ at hden
      rw [← hden]
      exact withDensity_absolutelyContinuous _ _
    have hIE : AEMeasurable (fun x => E₀ (I x)) T := hE₀.comp_aemeasurable hI
    have hmap : S.map E₀ = T.map (fun x => E₀ (I x)) :=
      AEMeasurable.map_map_of_aemeasurable hE₀.aemeasurable hI
    haveI : SigmaFinite (T.map (fun x => E₀ (I x))) := by
      rw [← hmap]
      apply SigmaFinite.of_map _ measurable_snd.aemeasurable
      have h2 : (S.map E₀).map Prod.snd = (S.map Prod.snd).map (restrictDist G.A) := by
        rw [Measure.map_map measurable_snd hE₀,
          Measure.map_map (measurable_restrictDist G.A) measurable_snd]
        rfl
      rw [h2, hField']
      exact sigmaFinite_local_unpinned hh.1.measurable hA
    have h3 : ∀ᵐ y∂T.map (fun x => E₀ (I x)), k (reduceField p.r y.2) = y.1.exitPath V :=
      ae_map_continuous_pair_sigmaFinite (A := fun y => k (reduceField p.r y.2) = y.1.exitPath V)
        hIE hIc hkT
    rw [← hmap] at h3
    exact ae_of_ae_map hE₁.aemeasurable (hac.ae_le h3)
  · have hpos : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
    have hAC : Q.prod (Measure.count : Measure ℤ) ≪ T := by
      intro B hB; exact (mul_eq_zero.1 hB).resolve_left hpos
    have hQ0 : ∀ᵐ x∂Q, k (reduceField p.r (restrictDist G.A (I (x,0)).2)) = (I (x,0)).1.exitPath V := by
      filter_upwards [Measure.ae_ae_of_ae_prod (hAC.ae_le hkT)] with x hx
      exact (Measure.ae_count_iff.1 hx) 0
    obtain ⟨_,g,hg,hRec⟩ := hGraph
    let cut (c : Curve) := c.through (pt '' points V)ᶜ
    have hcut : Measurable cut := N37_3.measurable_through
      (OnePoint.isOpenMap_coe _ V.isOpen).isClosed_compl
    have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
    have hGenJ : ∀ᵐ y∂entrance p,y.1.generated :=
      ae_of_ae_map measurable_fst.aemeasurable
        (hE.1.1.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun e he=>he.1)
    have hTransRay : ∀ᵐ e∂p.rayLaw,Tendsto e.η atTop (Bornology.cobounded ℂ) :=
      (n20_1 p.q p.ρ p.μ hp.1 hp.2).2.mono fun e he=>N24_5.tendsto_cobounded_of_pt he
    have hTransJ : ∀ᵐ y∂entrance p,Tendsto y.1.η atTop (Bornology.cobounded ℂ) :=
      ae_of_ae_map measurable_fst.aemeasurable (hE.1.1.symm ▸ hTransRay)
    have hThrough : ∀ᵐ y∂entrance p, cut (g y.2) = y.1.exitPath V := by
      filter_upwards [hRec,hGenJ,hTransJ] with y hr hgen ht
      change g y.2 = y.1.path at hr
      rw [hr]
      exact (exit_path_of_generated hV hgen ht).1.symm
    have hJ := measurable_entranceJoin p
    have hRecQ := ae_of_ae_map hJ.aemeasurable (hJoin.symm ▸ hThrough)
    have hGen := ae_of_ae_map hJ.aemeasurable (hJoin.symm ▸ hGenJ)
    have hTrans := ae_of_ae_map hJ.aemeasurable (hJoin.symm ▸ hTransJ)
    let R : Set (PlanePair p) := {y | k (y.2.part G.A) = cut (g y.2)}
    have hmp : Measurable (fun y : WPField p.r => y.part G.A) :=
      measurable_mod_part (seed_r_pos hp) le_top ⟨0,trivial⟩
    have hR : MeasurableSet R :=
      measurableSet_eq_fun ((hk.comp hmp).comp measurable_snd) ((hcut.comp hg).comp measurable_snd)
    have hRQ : ∀ᵐ x∂Q, entranceJoin p x ∈ R := by
      filter_upwards [hQ0,hRecQ,hGen,hTrans,hRed] with x h0 hr hgen ht hred
      have h1 : (I (x,0)).1 = (entranceJoin p x).1.exitRay V := by
        change (liftRay (entranceJoin p x).1 0).exitRay V = _
        have : liftRay (entranceJoin p x).1 0 = (entranceJoin p x).1 := by
          unfold liftRay
          simp
        rw [this]
      have h2 : reduceField p.r (restrictDist G.A (I (x,0)).2) = (entranceJoin p x).2.part G.A := by
        change reduceField p.r (restrictDist G.A (shift (F x) (((0:ℤ):ℝ)*p.r))) =
          (reduceField p.r x.2).part G.A
        obtain ⟨φ,hφ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor
          (U := (⊤:Window)) ⟨0,trivial⟩
        rw [← hred, part_reduce (seed_r_pos hp) le_top hφ,
          ← restrictField_eq (le_top : G.A≤⊤), restrict_shift le_top]
        exact (reduce_eq_iff_window.2 ⟨0,rfl⟩).symm
      change k ((entranceJoin p x).2.part G.A) = cut (g (entranceJoin p x).2)
      rw [← h2, h0, h1, (exit_path_of_generated hV hgen ht).2]
      exact hr.symm
    have hRJ : ∀ᵐ y∂entrance p, y ∈ R := by
      rw [← hJoin]; exact (ae_map_iff hJ.aemeasurable hR).2 hRQ
    filter_upwards [hRJ,hThrough] with y h1 h2
    exact h1.trans h2

end IGBlueprint.Lib.N29_11
