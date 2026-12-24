import IGBlueprint.Lib.N74_3FinKer

/-!
# Node 74.3: the law of the projected path given the walls

`low_ker`, `high_ker`: the two regimes, for one pair of walls. `kerStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N40_4Fin (walls)
open IGBlueprint.Lib.N53_5Fin (Two two_ae)

variable {K : ℝ} {p : Seed}

theorem comp_countable {G : Set ℂ} {T : Set Lens} (h : ∀ l ∈ T, IsComp G (points l.dom))
    (hone : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l') : T.Countable := by
  refine PairwiseDisjoint.countable_of_isOpen (s := fun l : Lens => points l.dom) (fun l hl l' hl' hne => ?_) (fun l _ => l.dom.isOpen) fun l hl => ?_
  · refine Set.disjoint_left.2 fun w hw hw' => hne (hone l hl l' hl' ?_)
    obtain ⟨z,-,e⟩ := h l hl
    obtain ⟨z',-,e'⟩ := h l' hl'
    show points l.dom = points l'.dom
    have hw : w ∈ points l.dom := hw
    have hw' : w ∈ points l'.dom := hw'
    rw [e] at hw ⊢; rw [e'] at hw' ⊢
    exact (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw').symm
  · obtain ⟨z,hz,e⟩ := h l hl
    exact ⟨z,by show z ∈ points l.dom; rw [e]; exact mem_connectedComponentIn hz⟩

/-- **Below eight.** -/
theorem low_ker (hK : narrow K) (hq : p.q = dual K) {d : Walls} {J : Measure PlaneField} [IsProbabilityMeasure J] {f : PlaneField → Curve}
    (mf : Measurable f) {x : DirectedPair} (hs : sectorShape K p d) (str : Str (wallLines p d).1 (wallLines p d).2)
    (la : (wallLines p d).1.lifts x.1) (lc : (wallLines p d).2.lifts x.2) (hJ : occupiedKernels K p d J) (hf : ∀ᵐ g ∂J, f g = cp K p g) :
    Low K x (J.map f) := by
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have := crl_prob hK.1
  obtain ⟨T,hT,hall,hone⟩ := exists_pick hs
  have hcT : Countable T := (comp_countable (fun l hl => (hT l hl).1.1.2.1) hone).to_subtype
  obtain ⟨j1,j2,j3⟩ := hJ
  have hc : ∀ (l : Lens) (h : PlaneField), (l.gapGraph K p h).1 = crd K p h l := fun l h => by
    unfold Lens.gapGraph Lens.signedGap crd; rw [hq]
  let G : PlaneField → T → Curve := fun h l => crd K p h l
  have m1 : ∀ l : T, AEMeasurable (fun h => G h l) J := fun l =>
    (measurable_fst.comp_aemeasurable (j2 l (hT l l.2)).1).congr (ae_of_all _ fun h => hc l h)
  have m2 : ∀ l : T, J.map (fun h => G h l) = crl K := fun l => by
    have h1 := j2 l (hT l l.2)
    rw [show (fun h => G h l) = Prod.fst ∘ l.1.gapGraph K p from funext fun h => (hc l h).symm,
      ←AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1,h1.2]
    exact N15_6.paired_fst (by linarith [hK.1]) (N3_2.ordered_adj _ _)
  have mG : AEMeasurable G J := aemeasurable_pi_iff.2 m1
  have hI : iIndepFun (fun (l : T) h => G h l) J := by
    refine iIndepFun_iff_finset.2 fun s => ?_
    let e := s.equivFin.symm
    have h1 := j1 s.card (fun i => (e i).1.1) (fun i => hT _ (e i).1.2) fun i i' h => e.injective (Subtype.ext (Subtype.ext
      (hone _ (e i).1.2 _ (e i').1.2 (congrArg points h))))
    have h2 := h1.comp (fun _ => Prod.fst) fun _ => measurable_fst
    have h3 := h2.precomp (g := e.symm) e.symm.injective
    convert h3 using 1
    funext l h
    show crd K p h l.1 = ((e (e.symm l)).1.1.gapGraph K p h).1
    rw [e.apply_symm_apply,hc]
  have hQ : J.map G = fam K T := by
    rw [show G = fun h l => G h l from rfl,hI.map_fun_eq_infinitePi_map₀ mG]
    exact congrArg Measure.infinitePi (funext m2)
  have hC : ∀ᵐ h ∂J, ∀ l : T, Chd (G h l) := ae_all_iff.2 fun l => by
    have h1 := crl_chd hK
    rw [←m2 l] at h1
    exact ae_of_ae_map (m1 l) h1
  have key : ∀ᵐ h ∂J, Joins (wallLines p d).1 (wallLines p d).2 T (ext T (G h)) (f h) := by
    filter_upwards [hC,j3,hf] with h h1 ⟨h2,h3⟩ h4
    subst h2
    obtain ⟨φ,S,R⟩ := N48_6Fin.pathStep _ _ T (crd K p h) ⟨str,fun l hl => (hT l hl).1.1,hall,hone,
      fun l hl => (hs.2.2.2.2.2.2 hK.2).2 _ (hT l hl).1.1.2.1,fun l hl => h1 ⟨l,hl⟩⟩
    have h5 := (concat_of hs R hT).2 _ h3
    refine ⟨φ,S,run_congr R fun l hl => ext_mem (G h) ⟨l,hl⟩,?_⟩
    rw [h4,←h5]
    unfold cp conicalPath
    rw [ite_eq_left hK.2]
  have h1 : ∀ᵐ h ∂J, phys (wallLines p d).1 (wallLines p d).2 T (G h) = f h := key.mono fun h hh => phys_eq hh
  have h2 : AEMeasurable (phys (wallLines p d).1 (wallLines p d).2 T) (fam K T) := by
    rw [←hQ]
    exact N77_1Fin.aem_of_comp (std_of J) mG (mf.aemeasurable.congr (h1.mono fun _ h => h.symm))
  refine ⟨_,_,T,la,lc,fun l hl => (hT l hl).2,h2,?_,?_⟩
  · rw [←hQ]
    exact N26_1Fin.ae_push (std_of J) mG (q := fun b => ∃ y, Joins _ _ T (ext T b) y) (key.mono fun h hh => ⟨_,hh⟩)
  · conv_rhs => rw [←hQ]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hQ]; exact h2) mG]
    exact (Measure.map_congr h1).symm

/-- **From eight on.** -/
theorem high_ker (h8 : 8 ≤ K) {d : Walls} {J : Measure PlaneField} [IsProbabilityMeasure J] {f : PlaneField → Curve}
    (mf : Measurable f) {x : DirectedPair} (hs : sectorShape K p d) (str : Str (wallLines p d).1 (wallLines p d).2)
    (la : (wallLines p d).1.lifts x.1) (lc : (wallLines p d).2.lifts x.2) (hJ : highChordKernel K p d J) (hf : ∀ᵐ g ∂J, f g = cp K p g) :
    High K x (J.map f) := by
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨j1,j2,-,j3,j4⟩ := hJ
  set l := occupiedStrip p d
  have m1 : AEMeasurable (fun h => crd K p h l) J := measurable_fst.comp_aemeasurable j3.1
  have m2 : J.map (fun h => crd K p h l) = crl K := by
    have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst (α := Curve) (β := HField)).aemeasurable j3.1
    exact h1.symm.trans ((congrArg (Measure.map Prod.fst) j3.2).trans (N15_6.paired_fst (by linarith) (N3_2.ordered_adj _ _)))
  have h1 : ∀ᵐ h ∂J, one l (crd K p h l) = f h := by
    filter_upwards [j4,hf] with h ⟨h2,_⟩ h3
    rw [h3,←gapChord_one,←h2]
    unfold cp conicalPath
    rw [ite_eq_right (not_lt.2 h8)]
  have h2 : AEMeasurable (one l) (crl K) := by
    rw [←m2]
    exact N77_1Fin.aem_of_comp (std_of J) m1 (mf.aemeasurable.congr (h1.mono fun _ h => h.symm))
  refine ⟨_,_,l,la,lc,str,j1.1,j2,(hs.2.2.2.2.2.1 h8).2,h2,?_⟩
  conv_rhs => rw [←m2]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [m2]; exact h2) m1]
  exact (Measure.map_congr h1).symm

/-- **The conditional law of the projected path.** -/
theorem kerStep : KerStep := by
  intro K p hp hm
  have hW : ∀ᵐ x ∂wpField p.r, sectorShape K p (walls p x) ∧ Str (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 :=
    (two_ae hp).mono fun x h => ⟨h.2.shape,h.2.str⟩
  rcases lt_or_ge K 8 with h8 | h8
  · obtain ⟨J,h1,h2⟩ := (N48_6Fin.n48_6_low ⟨hp.1,h8⟩ hp).1
    obtain ⟨f,mf,h3,h4⟩ := ker_push hp h1 hm
    refine ⟨_,h3,?_⟩
    filter_upwards [hW,wall_lifts hp,h4,ae_of_ae_map h1.1 h2,ae_of_ae_map h1.1 h1.2.2.2.1] with x ⟨a1,a2⟩ ⟨a3,a4⟩ a5 a6 a7
    have := a7
    exact ⟨fun _ => low_ker ⟨hp.1,h8⟩ hp.2.1 mf a1 a2 a3 a4 a6 a5,fun h => absurd h8 (not_lt.2 h)⟩
  · obtain ⟨J,h1,h2⟩ := N53_5Fin.kerStep K p h8 hp
    obtain ⟨f,mf,h3,h4⟩ := ker_push hp h1 hm
    refine ⟨_,h3,?_⟩
    filter_upwards [hW,wall_lifts hp,h4,ae_of_ae_map h1.1 h2,ae_of_ae_map h1.1 h1.2.2.2.1] with x ⟨a1,a2⟩ ⟨a3,a4⟩ a5 a6 a7
    have := a7
    exact ⟨fun h => absurd h (not_lt.2 h8),fun _ => high_ker h8 mf a1 a2 a3 a4 a6 a5⟩

end IGBlueprint.Lib.N74_3Fin
