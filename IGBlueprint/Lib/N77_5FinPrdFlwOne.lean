import IGBlueprint.Lib.N77_5FinPrdFlwFac
import IGBlueprint.Lib.N77_5FinPrdFlwLen
import IGBlueprint.Lib.N77_5FinPrdMea

/-!
# 77.5, the law given the first path: one first path

`fam_indep`, `fam_law`: the pieces of the second path in all lenses, by their indices. `pock_eq`: the indices of the pockets are the
same for all first paths with the same stubs. `law_of`: the law of the exterior part and the pockets, from the geometric parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_1Fin.Lin (idx)
open IGBlueprint.Lib.N29_7Fin (dil incident_dil)

/-- The indices of the lenses, and of the pocket lenses. -/
def All (X : Curve) : Set ℕ := {j | ∃ k, Has X j k}
def Pock (A D X : Curve) : Set ℕ := {j | ∃ k, Has X j k ∧ Pocket A D k}

variable {p : PairParameters} {A D X X' : Curve} {M M' : Measure Curve} {l l' : Lens}

theorem idx_congr (h : l'.physical = l.physical) : idx l' = idx l := by unfold idx; rw [h]

theorem pock_sub (hm : MoveStep) (hd : Disjoint (innerFill A) (outerFill D)) (h : Held A D X) (h' : Held A D X') : Pock A D X ⊆ Pock A D X' := by
  rintro j ⟨k, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  obtain ⟨k', h5, h6⟩ := hm A D X X' k hd h h' h1 h4
  exact ⟨k', ⟨h5, (idx_congr h6).trans h3⟩, by unfold Pocket; rw [h6]; exact h4⟩

theorem pock_eq (hm : MoveStep) (hd : Disjoint (innerFill A) (outerFill D)) (h : Held A D X) (h' : Held A D X') : Pock A D X = Pock A D X' :=
  (pock_sub hm hd h h').antisymm (pock_sub hm hd h' h)

section
variable [IsProbabilityMeasure M] (hc : pairComponents p X M)
include hc

omit [IsProbabilityMeasure M] in
theorem comp_ord : ∀ᵐ Y ∂M, orderedLifts (heldLift X) (relativeLift (heldLift X) Y) (X, Y) := hc.2.2.2.mono fun _ h => h.1

theorem hit_all {j : ℕ} (hj : j ∈ All X) : ¬ ∀ᵐ Y ∂M, ¬ Hit j (X, Y) := fun hn => by
  obtain ⟨Y, h1, h2⟩ := ((laws_of_comp hc).ord.and hn).exists
  exact h2 ((hit_iff h1).2 hj)

theorem fam_law {j : ℕ} (hj : j ∈ All X) : M.map (fun Y => trav j (X, Y)) = chordal p.q p.word :=
  ((laws_of_comp hc).law j).resolve_left (hit_all hc hj)

theorem fam_indep : iIndepFun (fun (j : All X) Y => trav j (X, Y)) M :=
  indep_of_fin fun n J hJ => ((laws_of_comp hc).ind n (fun i => J i) (Subtype.val_injective.comp hJ)).resolve_left
    fun ⟨i, hi⟩ => hit_all hc (J i).2 hi

/-- The joint law of the pieces in the pocket lenses. -/
theorem pock_law (S : Set ℕ) (hS : S ⊆ All X) :
    M.map (fun Y (j : S) => trav j (X, Y)) = Measure.infinitePi fun _ : S => chordal p.q p.word := by
  have h := (fam_indep hc).precomp (g := fun j : S => ⟨j, hS j.2⟩) fun i j e => Subtype.ext (congrArg (fun x : All X => (x : ℕ)) e)
  have h1 : M.map (fun Y (j : S) => trav j (X, Y)) = Measure.infinitePi fun j : S => M.map fun Y => trav j (X, Y) :=
    iIndepFun.map_fun_eq_infinitePi_map₀' (X := fun (j : S) Y => trav j (X, Y)) (fun i => (laws_of_comp hc).aem i) h
  rw [h1]
  exact congrArg _ (funext fun j => fam_law hc (hS j.2))

/-- The big lens has a scaled chart, with an index which is not one of a pocket. -/
theorem big_index (hn : ¬ Pocket A D l) (hl : Inc X l) :
    ∃ r : ℝ, 0 < r ∧ Has X (idx (dil l r)) (dil l r) ∧ idx (dil l r) ∉ Pock A D X := by
  obtain ⟨Y, hY⟩ := (comp_ord hc).exists
  have hcr := N77_2Fin.core_of_ordered hY
  obtain ⟨r, hr, hs⟩ := N29_8Prop.exists_scale (N29_7Fin.exists_walls (a := heldLift X) (c := (heldLift X).translate 1) hcr.lf
    (N77_2Fin.proper_deck hcr.lf 1) hl.1 hl.2.2).1
  refine ⟨r, hr, ⟨⟨incident_dil hr hl, hs⟩, rfl⟩, ?_⟩
  rintro ⟨k, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  have h5 := (idx_dom hcr h1 h2 (incident_dil hr hl) hs h3).1
  refine hn ?_
  have h6 : l.physical = k.physical := by unfold Lens.physical; rw [h5]; rfl
  unfold Pocket; rw [h6]; exact h4

theorem ae_nice (hp : p.good) (hl : Inc X l) : ∀ᵐ Y ∂M, Nice X Y l := by
  obtain ⟨Y₀, hY₀⟩ := (comp_ord hc).exists
  obtain ⟨h1, h2⟩ := (N77_2Fin.laws_all hp.1.1 hc).1 l hl
  have h3 := nice_ae hp hY₀ hl
  rw [← h2] at h3
  filter_upwards [comp_ord hc, ae_of_ae_map h1 h3] with Y a b
  exact ⟨a, b⟩
end

/-- **The law of the exterior part and the pockets**, with the law of the pockets read on another first path. -/
theorem law_of (s1 : EndStep) (s2 : RestStep) (s3 : MoveStep) (s4 : CutStep) (s5 : GlueStep) (hp : p.good)
    [IsProbabilityMeasure M] [IsProbabilityMeasure M'] (hd : Disjoint (innerFill A) (outerFill D)) (hh : Held A D X) (hh' : Held A D X')
    (hc : pairComponents p X M) (hc' : pairComponents p X' M') (hl : BigLens A X l) (hl' : BigLens A X' l') {a b : Sph}
    (ha : a = lensMap l' (pt 0)) (hb : b = lensMap l' pole) :
    lensMap l (pt 0) = a ∧ lensMap l pole = b ∧
      HasLawOn M (cutUp a b) ((inChart (lensMap l) (chordal p.q p.word)).prod (M'.map fun Y => Y.pocketPart a b)) := by
  obtain ⟨e0, e1⟩ := s1 A D X X' l l' hd hh hh' hl hl'
  have ea := e0.trans ha.symm
  have eb := e1.trans hb.symm
  refine ⟨ea, eb, (meas_cutUp a b).aemeasurable, ?_⟩
  have mp : Measurable fun Y : Curve => Y.pocketPart a b := measurable_snd.comp (meas_cutUp a b)
  have mo : Measurable fun Y : Curve => Y.outerPart a b := measurable_fst.comp (meas_cutUp a b)
  have hS := pock_eq s3 hd hh hh'
  have sA : Pock A D X ⊆ All X := fun j ⟨k, h, _⟩ => ⟨k, h⟩
  have sA' : Pock A D X ⊆ All X' := by rw [hS]; exact fun j ⟨k, h, _⟩ => ⟨k, h⟩
  -- the pockets are one measurable function of the pieces in the pocket lenses
  obtain ⟨g, hg, g1, g2⟩ := factor (M := M) (M' := M') (T := fun Y (j : Pock A D X) => trav j (X, Y))
    (T' := fun Y (j : Pock A D X) => trav j (X', Y)) (q := fun Y => Y.pocketPart a b) (q' := fun Y => Y.pocketPart a b)
    (aemeasurable_pi_iff.2 fun j => (laws_of_comp hc).aem j) (aemeasurable_pi_iff.2 fun j => (laws_of_comp hc').aem j) mp.aemeasurable
    mp.aemeasurable (by rw [pock_law hc _ sA, pock_law hc' _ sA']) (ae_nice hc hp hl.1) (ae_nice hc' hp hl'.1)
    fun Y hY Y' hY' e => by
      have := s5 A D X X' Y Y' l l' hd hh hh' hl hl' hY hY' fun j hj => congrFun e ⟨j, hj⟩
      rwa [ea, eb, ← ha, ← hb] at this
  have hpl : M.map (fun Y => Y.pocketPart a b) = M'.map fun Y => Y.pocketPart a b := by
    have hT := pock_law hc _ sA
    have hT' := pock_law hc' _ sA'
    rw [Measure.map_congr g1, Measure.map_congr g2]
    have m1 := AEMeasurable.map_map_of_aemeasurable (μ := M) hg.aemeasurable
      (aemeasurable_pi_iff.2 fun j : Pock A D X => (laws_of_comp hc).aem j)
    have m2 := AEMeasurable.map_map_of_aemeasurable (μ := M') hg.aemeasurable
      (aemeasurable_pi_iff.2 fun j : Pock A D X => (laws_of_comp hc').aem j)
    exact m1.symm.trans ((by rw [hT, hT'] : _ = _).trans m2)
  -- the exterior part is a function of the piece in the big lens
  obtain ⟨r, hr, hr1, hr2⟩ := big_index hc (s2 A D X l hd hh hl).1 hl.1
  set j₀ := idx (dil l r)
  obtain ⟨t1, t2⟩ := (N77_2Fin.laws_all hp.1.1 hc).1 l hl.1
  obtain ⟨Y₀, hY₀⟩ := (comp_ord hc).exists
  have hcont := lens_cont hY₀.1.1 hl.1
  have hw : p.word.ordered := N3_2.ordered_adj _ _
  have hm : AEMeasurable (fun c : Curve => c.map (lensMap l)) (chordal p.q p.word) := N14_1.aemeasurable_map_chordal hp.1.1 hw hcont
  have hmd := N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')
  have ho : (fun Y : Curve => Y.outerPart a b) =ᵐ[M] fun Y => (l.traversal (line X Y)).map (lensMap l) := by
    filter_upwards [ae_nice hc hp hl.1] with Y hY
    have := s4 A D X Y l hd hh hl hY
    rwa [ea, eb] at this
  have hφ : (fun Y : Curve => Y.outerPart a b) =ᵐ[M] (hm.mk _ ∘ fun c : Curve => c.map (dilation r)) ∘ fun Y => trav j₀ (X, Y) := by
    have h1 : ∀ᵐ c ∂M.map (fun Y => l.traversal (relativeLift (N77_2Fin.heldLift' X) Y).packedLine), c.map (lensMap l) = hm.mk _ c := by
      rw [t2]; exact hm.ae_eq_mk
    filter_upwards [ho, ae_of_ae_map t1 h1, comp_ord hc, (laws_of_comp hc).ord] with Y k1 k2 k3 k4
    rw [k1, Function.comp_apply, Function.comp_apply, trav_lens k4 hr1]
    have h2 := N77_2Fin.trav_dil hl.1.1 hr (q := line X Y) ((N77_1Fin.clauses k3).2.2.1 l hl.1)
    refine k2.trans (congrArg _ ?_)
    exact h2.symm
  have hind : IndepFun (fun Y : Curve => Y.outerPart a b) (fun Y => Y.pocketPart a b) M := by
    have h1 := indep_rest (fam_indep hc) (fun j => (laws_of_comp hc).aem j) (i₀ := ⟨j₀, ⟨_, hr1⟩⟩) (S := {j : All X | (j : ℕ) ∈ Pock A D X}) hr2
    have hψ : Measurable fun (v : {j : All X | (j : ℕ) ∈ Pock A D X} → Curve) (j : Pock A D X) => v ⟨⟨j, sA j.2⟩, j.2⟩ := by fun_prop
    exact (h1.comp (hm.measurable_mk.comp hmd) (hg.comp hψ)).congr hφ.symm (EventuallyEq.symm g1)
  have h3 := hind.map_prod_eq_prod_map_map mo.aemeasurable mp.aemeasurable
  refine h3.trans ?_
  rw [hpl]
  congr 1
  rw [Measure.map_congr ho]
  unfold inChart
  rw [← t2] at hm ⊢
  exact (AEMeasurable.map_map_of_aemeasurable hm t1).symm

end IGBlueprint.Lib.N77_5FinPrd.Flw
