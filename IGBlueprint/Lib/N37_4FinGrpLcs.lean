import IGBlueprint.Lib.N37_4FinGrpMst
import IGBlueprint.Lib.N37_4FinGrpTl
import IGBlueprint.Lib.N37_4FinGrpCpl

/-!
# Node 37.4: the step `LocalStep`

`fam_link`: two good samples with the same first ray, whose fields differ by a member of the countable group with support off the face `C`,
have the same part in `C` if both second rays visit `C`: first the change in the later faces, then the change in the earlier faces.
`localStep`: therefore the part is a function of the field in `C` (`tail`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N28_2Fin (Fine)

/-- An encoding of the responses by numbers. -/
theorem exists_enc : ∃ (e : Response → ℝ≥0∞) (d : ℝ≥0∞ → Response), Measurable e ∧ Measurable d ∧ (∀ x, e x ≤ 1) ∧ ∀ x, d (e x) = x := by
  obtain ⟨f, hf⟩ := MeasureTheory.exists_measurableEmbedding_real Response
  have hg : Measurable fun x : Response => (1 + Real.exp (f x))⁻¹ := ((Real.measurable_exp.comp hf.measurable).const_add 1).inv
  have h0 : ∀ x : Response, 0 < 1 + Real.exp (f x) := fun x => by positivity
  have h1 : ∀ x : Response, Real.log ((1 + Real.exp (f x))⁻¹⁻¹ - 1) = f x := fun x => by rw [inv_inv, add_sub_cancel_left, Real.log_exp]
  obtain ⟨g, hg1, hg2⟩ := hf.exists_measurable_extend (g := id) measurable_id fun _ => ⟨default⟩
  refine ⟨fun x => ENNReal.ofReal (1 + Real.exp (f x))⁻¹, fun t => g (Real.log (t.toReal⁻¹ - 1)), hg.ennreal_ofReal, ?_, fun x => ?_, fun x => ?_⟩
  · exact hg1.comp (Real.measurable_log.comp (ENNReal.measurable_toReal.inv.sub_const _))
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (f x)]))
  · show g (Real.log ((ENNReal.ofReal (1 + Real.exp (f x))⁻¹).toReal⁻¹ - 1)) = x
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 (h0 x).le), h1]
    exact congrFun hg2 x

/-- A good second ray: a good sample which runs through the faces. -/
structure Gd (U : Window) (a : Ray) (D₀ : Window → SlitFace) (R : Ray → Ray → Fld U → Prop) (q : Ray) (T : Fld U) : Prop where
  rel : R a q T
  fine : Fine U q
  pass : Passes U a q D₀

variable {p : Seed} {U A C : Window} {a : Ray} {D₀ : Window → SlitFace} {θ : Fin 2 → ℝ} {R : Ray → Ray → Fld U → Prop}

section Link

variable (r : Rays U a) (hD : SlitFace.decomposition p U a D₀) (hA : points A = points U \ Ray.rangeAt U 0 a)
  (hR : ∀ (c : Ix →₀ ℤ) (a q q' : Ray) (h : Fld U), R a q h → R a q' (h + dirFld U (sm c) 1) →
    ∀ M ⊆ points U, IsCompact M → ∃ W, M ⊆ points W ∧ Linked p (θ 0) (θ 1) U W (tsupport (sm c).1) a q q')
include r hD hR

/-- The same field gives the same visit and the same part. -/
theorem same_field {q q' : Ray} {T : Fld U} (h : Gd U a D₀ R q T) (h' : Gd U a D₀ R q' T) (hC : Face U a C) :
    (Enters U q C ↔ Enters U q' C) ∧ (Enters U q C → resp U q C = resp U q' C) := by
  have e0 : dirFld U (sm 0) 1 = 0 := by
    have h4 := dir_sm_add (U := U) 0 0
    rw [add_zero] at h4
    exact left_eq_add.1 h4
  have s0 : tsupport (sm 0).1 = ∅ := by rw [_root_.map_zero]; exact tsupport_eq_empty_iff.2 rfl
  have key : ∀ {q q' : Ray}, Gd U a D₀ R q T → Gd U a D₀ R q' T → Enters U q C → Enters U q' C ∧ resp U q C = resp U q' C := fun h h' he =>
    resp_later (K := tsupport (sm 0).1) r h.fine h'.fine hD h.pass h'.pass hC
      (hR 0 a _ _ T h.rel (by rw [e0, add_zero]; exact h'.rel)) (by rw [s0]; exact fun z hz => absurd hz (notMem_empty _)) he
  exact ⟨⟨fun he => (key h h' he).1, fun he => (key h' h he).1⟩, fun he => (key h h' he).2⟩

omit r hR in
include hA in
/-- A disc off `C` lies in a later or in an earlier face. -/
theorem disc_face (hC : Face U a C) {i : ℕ × ℕ} (hi : (disc i : Set ℂ) ⊆ points A \ points C) :
    (∃ V, Face U a V ∧ (disc i : Set ℂ) ⊆ points V ∧ (D₀ C).inOrder (D₀ V)) ∨ ∃ V, Face U a V ∧ (disc i : Set ℂ) ⊆ points V ∧ (D₀ V).inOrder (D₀ C) := by
  have h0 : N28_4Fin.dcenter i ∈ (disc i : Set ℂ) := Metric.mem_ball_self (by unfold N28_4Fin.drad; positivity)
  have h1 : (disc i : Set ℂ) ⊆ points U \ Ray.rangeAt U 0 a := by rw [← hA]; exact hi.trans sdiff_subset
  have hop : IsOpen (points U \ Ray.rangeAt U 0 a) := by rw [← hA]; exact A.isOpen
  let V : Window := ⟨connectedComponentIn (points U \ Ray.rangeAt U 0 a) (N28_4Fin.dcenter i), hop.connectedComponentIn⟩
  have hV : Face U a V := ⟨_, h1 h0, rfl⟩
  have h2 : (disc i : Set ℂ) ⊆ points V := (convex_ball _ _).isPreconnected.subset_connectedComponentIn h0 h1
  have hne : C ≠ V := fun h => (hi h0).2 (by rw [h]; exact h2 h0)
  rcases hD.2 C V hC hV hne with h3 | h3
  · exact Or.inl ⟨V, hV, h2, h3⟩
  · exact Or.inr ⟨V, hV, h2, h3⟩

/-- **A change off the face `C` does not change the part in `C`**, if both rays visit `C`. -/
theorem link_two (hC : Face U a C) {b c : Ix →₀ ℤ} (hb : ∀ j ∈ b.support, ∃ V, Face U a V ∧ (disc j.1 : Set ℂ) ⊆ points V ∧ (D₀ C).inOrder (D₀ V))
    (hc : ∀ j ∈ c.support, ∃ V, Face U a V ∧ (disc j.1 : Set ℂ) ⊆ points V ∧ (D₀ V).inOrder (D₀ C)) {q q₁ q₂ : Ray} {T : Fld U}
    (h : Gd U a D₀ R q T) (h₁ : Gd U a D₀ R q₁ (T + dirFld U (sm b) 1)) (h₂ : Gd U a D₀ R q₂ (T + dirFld U (sm b) 1 + dirFld U (sm c) 1))
    (he : Enters U q C) (he₂ : Enters U q₂ C) : resp U q C = resp U q₂ C := by
  obtain ⟨e1, e2⟩ := resp_later (K := tsupport (sm b).1) r h.fine h₁.fine hD h.pass h₁.pass hC (hR b a _ _ _ h.rel h₁.rel) (fun z hz => by
    obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 (supp_sm b hz)
    obtain ⟨V, hV, h5, h6⟩ := hb j hj
    exact ⟨V, hV, h5 (supp_fam j h4), h6⟩) he
  rw [e2]
  have h7 : ∀ z ∈ tsupport (sm c).1, ∃ V, Face U a V ∧ z ∈ points V ∧ (D₀ V).inOrder (D₀ C) := fun z hz => by
    obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 (supp_sm c hz)
    obtain ⟨V, hV, h5, h6⟩ := hc j hj
    exact ⟨V, hV, h5 (supp_fam j h4), h6⟩
  rcases (tsupport (sm c).1).eq_empty_or_nonempty with h8 | h8
  · exact (resp_later (K := tsupport (sm c).1) r h₁.fine h₂.fine hD h₁.pass h₂.pass hC (hR c a _ _ _ h₁.rel h₂.rel)
      (by rw [h8]; exact fun z hz => absurd hz (notMem_empty _)) e1).2
  · exact resp_earlier (K := tsupport (sm c).1) r h₁.fine h₂.fine hD hC (hR c a _ _ _ h₁.rel h₂.rel) h7 h8 e1 he₂

/-- **The step in one fibre.** -/
theorem local_fibre {M : Fld U} (hU : ZBAdmissible U) {J : Measure (MaxPair U)} [IsProbabilityMeasure J] (hJ : StdAe J) (hAU : A ≤ U)
    (hG : Gau A J (Prod.snd : MaxPair U → Fld U) M) (hA : points A = points U \ Ray.rangeAt U 0 a) (hC : Face U a C)
    (hm : AEMeasurable (fun y : MaxPair U => resp U y.1 C) J ∧ NullMeasurableSet {y : MaxPair U | Enters U y.1 C} J)
    (hgd : ∀ᵐ y ∂J, Gd U a D₀ R y.1 y.2) :
    ∃ G : Fld C → Response, Measurable G ∧ ∀ᵐ y ∂J, Enters U y.1 C → resp U y.1 C = G (restrictField C y.2) := by
  obtain ⟨hCA, hsp⟩ := face_open hA hC
  -- the visit and the part are read from the field
  have hm1 : AEMeasurable (fun y : MaxPair U => decide (Enters U y.1 C)) J := by
    refine ⟨fun y => decide (y ∈ toMeasurable J {y : MaxPair U | Enters U y.1 C}), measurable_to_bool ?_, ?_⟩
    · have : (fun y => decide (y ∈ toMeasurable J {y : MaxPair U | Enters U y.1 C})) ⁻¹' {true} = toMeasurable J {y : MaxPair U | Enters U y.1 C} := by
        ext y; simp
      rw [this]; exact measurableSet_toMeasurable _ _
    · filter_upwards [hm.2.toMeasurable_ae_eq] with y hy
      exact decide_eq_decide.2 (iff_of_eq hy).symm
  have hm2 : AEMeasurable (fun y : MaxPair U => if Enters U y.1 C then resp U y.1 C else default) J := by
    have h1 : AEMeasurable (fun y : MaxPair U => if decide (Enters U y.1 C) = true then resp U y.1 C else default) J := by
      have h2 : Measurable fun z : Bool × Response => if z.1 = true then z.2 else default :=
        Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const
      exact h2.comp_aemeasurable (hm1.prodMk hm.1)
    simpa only [decide_eq_true_eq] using h1
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hJ (F := (Prod.snd : MaxPair U → Fld U)) measurable_snd.aemeasurable (hm1.prodMk hm2)
    (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl) hgd fun y hy y' hy' h => by
      have hy2 : Gd U a D₀ R y'.1 y.2 := by rw [show y.2 = y'.2 from h]; exact hy'
      obtain ⟨h1, h2⟩ := same_field r hD hR hy hy2 hC
      refine Prod.ext (decide_eq_decide.2 h1) ?_
      show (if _ then _ else _) = (if _ then _ else _)
      by_cases h3 : Enters U y.1 C
      · rw [ite_eq_left h3, ite_eq_left (h1.1 h3), h2 h3]
      · rw [ite_eq_right h3, ite_eq_right (mt h1.2 h3)]
  set ν : Measure (Fld U) := J.map Prod.snd with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hGν : Gau A ν (fun T => T) M := fun φ => by
    rw [hν, integral_map measurable_snd.aemeasurable (N25_6Fin.measurable_cis_apply φ).aestronglyMeasurable]
    exact hG φ
  have hstd : StdAe ν := ⟨Fld U, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have hW : ∀ᵐ T ∂ν, ∃ q, Gd U a D₀ R q T ∧ g T = (decide (Enters U q C), if Enters U q C then resp U q C else default) :=
    ae_map_of_ae' measurable_snd hJ hstd (by filter_upwards [hgd, hge] with y h1 h2 using ⟨y.1, h1, h2.symm⟩)
  obtain ⟨e, d, he, hd, he1, hde⟩ := exists_enc
  have hoff : ∀ c ∈ ixIn (points A \ points C), tsupport (sm c).1 ⊆ points A := fun c hc z hz => by
    obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 (supp_sm c hz)
    exact (hc j hj (supp_fam j h4)).1
  obtain ⟨G₀, hG₀, hG₁⟩ := tail hU hAU hGν hCA hsp (r := fun T => e (g T).2) (he.comp (measurable_snd.comp hg)) (fun T => he1 _)
    (E := {T | (g T).1 = true}) ((measurable_fst.comp hg) (measurableSet_singleton true)) fun c hc => by
      let L : Ix → Prop := fun j => ∃ V, Face U a V ∧ (disc j.1 : Set ℂ) ⊆ points V ∧ (D₀ C).inOrder (D₀ V)
      have e1 : c.filter L + c.filter (fun j => ¬ L j) = c := Finsupp.filter_add_filter_not c L
      have hsub : ∀ (P : Ix → Prop) [DecidablePred P], ∀ j ∈ (c.filter P).support, j ∈ c.support ∧ P j := fun P _ j hj => by
        rwa [Finsupp.support_filter, Finset.mem_filter] at hj
      have hcL : c.filter L ∈ ixIn (points A \ points C) := fun j hj => hc j (hsub L j hj).1
      filter_upwards [hW, ae_shift hU hAU hGν (sm (c.filter L)) (hoff _ hcL) 1 hW, ae_shift hU hAU hGν (sm c) (hoff _ hc) 1 hW] with T h1 h2 h3 a1 a2
      obtain ⟨q, k1, k2⟩ := h1
      obtain ⟨q₁, k3, k4⟩ := h2
      obtain ⟨q₂, k5, k6⟩ := h3
      have b1 : Enters U q C := by
        have : (g T).1 = true := a1
        rw [k2] at this; exact of_decide_eq_true this
      have b2 : Enters U q₂ C := by
        have : (g (T + dirFld U (sm c) 1)).1 = true := a2
        rw [k6] at this; exact of_decide_eq_true this
      have e2 : T + dirFld U (sm c) 1 = T + dirFld U (sm (c.filter L)) 1 + dirFld U (sm (c.filter fun j => ¬ L j)) 1 := by
        rw [add_assoc, ← dir_sm_add, e1]
      have h7 := link_two r hD hR hC (b := c.filter L) (c := c.filter fun j => ¬ L j) (fun j hj => (hsub _ j hj).2) (fun j hj => by
        obtain ⟨m1, m2⟩ := hsub _ j hj
        exact (disc_face hD hA hC (hc j m1)).resolve_left m2) k1 k3 (by rw [← e2]; exact k5) b1 b2
      show e (g _).2 = e (g T).2
      rw [k2, k6]
      show e (if _ then _ else _) = e (if _ then _ else _)
      rw [ite_eq_left b1, ite_eq_left b2, h7]
  refine ⟨fun T => d (G₀ T), hd.comp hG₀, ?_⟩
  filter_upwards [hge, ae_of_ae_map measurable_snd.aemeasurable hG₁] with y h1 h2 h3
  have h4 : (g y.2).1 = true := by rw [← h1]; exact decide_eq_true h3
  have h5 : (g y.2).2 = resp U y.1 C := by rw [← h1]; exact ite_eq_left h3
  have h6 := h2 h4
  rw [h5] at h6
  rw [← h6, hde]

end Link

/-- **`LocalStep`**, from the step `PassStep`. -/
theorem localStep (hP : PassStep) : LocalStep := by
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  have hQ := isProb hd
  have hU : ZBAdmissible U := hd.2.2.1.1.2
  obtain ⟨R, hR1, hR2⟩ := exists_linked (fun c : Ix →₀ ℤ => sm c) (can U p θ) hd
  have h1 := fibre_can hK (R := fun z => R z.1 z.2.1 z.2.2) hR1
  have h2 := fibre_can hK (R := fun z => Rays U z.1 ∧ N25_1Fin.Rg p U z.2.1 ∧ Fine U z.2.1) (ae_both (can U p θ) m Q hd)
  have h3 := fibre_can hK (R := fun z => ∀ D₀, SlitFace.decomposition p U z.1 D₀ → Passes U z.1 z.2.1 D₀) (hP (can U p θ) m Q hd)
  filter_upwards [h1, h2, h3, fibre_std hK hd, ae_gau hd hK, ae_rays (can U p θ) m Q hd] with z a1 a2 a3 a4 a5 r C hC
  obtain ⟨hJ, A, M, b1, b2, -, b4⟩ := a5
  have r' : Rays U z.1 := r
  obtain ⟨D₀, hD⟩ := r'.decomposition p
  refine local_fibre (θ := θ) (R := R) r' hD hR2 hU a4 b1 b4 b2 hC (meas_fibre (a2.mono fun y hy => hy.2) C) ?_
  filter_upwards [a1, a2, a3] with y c1 c2 c3 using ⟨c1, c2.2.2, c3 D₀ hD⟩

end IGBlueprint.Lib.N37_4Fin
