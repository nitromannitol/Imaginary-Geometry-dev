import IGBlueprint.Lib.N44_2FinEdv
import IGBlueprint.Lib.N44_2FinDefs
import IGBlueprint.Lib.N44_1FinExi
import IGBlueprint.Lib.N49_3FinStr
import IGBlueprint.Lib.N26_1FinField

/-!
# Node 44.2: the projection to a boundary target

`edge_of`: the step `EdgeStep`, from 25.6 and 27.6.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N44_1Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

variable {K : ℝ} {w : Word} {e : ℝ}

/-- The word of the target. -/
theorem moved_of (hK : 8 ≤ K) (hw : w.twoEnded K) (he : e ≠ 0) : Moved K w (w.retarget K e) e := by
  have hb : w.branching K := ⟨hw.1, fun s r hr => (hw.2 s r hr).trans_le (by unfold avoid; linarith)⟩
  exact ⟨N35_3.sums35 K w (by linarith) hb e he, N33_1FinBd.heights_retarget hw.1.1 (by linarith) he
    fun h => N35_3.positive_ordered (N15_3.ordered_swap hw.1.1) K (neg_pos.2 h)⟩

/-- The law of the target field. -/
theorem gff_target (hK : 0 < K) (hw : w.ordered) (he : e ≠ 0) : GFF (w.field K) (targetField K e) ((w.retarget K e).mean K) := by
  have : IsProbabilityMeasure (w.field K) := (N11_1FinCap.gff_field w K).1
  have hm := N33_1FinBd.measurable_targetField (K := K) he
  have hh := (mean_word K (w.retarget K e)).1
  refine N26_1Fin.gff_of_char N7_1F.hWin_adm (N37_3Cy.locInt_harmH hh) hm fun φ => ?_
  have h1 := N42_1Fin.char_gff (N37_3Cy.locInt_harmH hh) φ 1
  simp only [one_mul, one_pow] at h1
  have h2 : Measurable fun g : HField => cis (g φ) := by
    have h3 : Continuous cis := by unfold cis; fun_prop
    exact h3.measurable.comp (N25_2.measurable_fld_iff.1 measurable_id φ)
  have h4 : ∫ g, cis (g φ) ∂(w.retarget K e).field K = charGaussian (∫ z, (w.retarget K e).mean K z * φ z) (greenCov (points hWin) φ φ) := h1
  rw [← h4, ← N49_3Fin.target_law hK hw he, integral_map hm.aemeasurable h2.aestronglyMeasurable]

/-- An event of full measure. -/
theorem full_event {P : Measure HField} {p : HField → Prop} (h : ∀ᵐ x ∂P, p x) : ∃ E : Set HField, MeasurableSet E ∧ P Eᶜ = 0 ∧ ∀ x ∈ E, p x := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Nᶜ, h2.compl, by rwa [compl_compl], fun x hx => ?_⟩
  by_contra hcon
  exact hx (h1 hcon)

/-- **The projection to a boundary target.** -/
theorem edge_of (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) : EdgeStep := by
  intro h43 h44 h45 K w G hK hw hG e he
  have hP : IsProbabilityMeasure (w.field K) := (N11_1FinCap.gff_field w K).1
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  choose W hWm hWk hWa using fun i => rec_of h25 h27 hK hw (hzH i)
  have harm : ∀ {h : HField}, (∀ i, (W i h).1 = (armOf K w (z i) .left h, armOf K w (z i) .right h)) →
      (fun s i => (W i h).arm s) = N44_1Fin.legs K w z h := fun {h} hh => by
    funext s i
    unfold Rc.arm
    rw [hh i]
    cases s <;> rfl
  obtain ⟨S, hSm, hS0, hS⟩ := full_event ((ae_all_iff.2 hWa).and (hG.2 z hz))
  have c : Cx K w e G z W S := ⟨he, hz, hWm, hWk, hSm, hS0, fun h hh => by rw [harm fun i => ((hS h hh).1 i).1]; exact (hS h hh).2.1,
    fun h hh => by rw [harm fun i => ((hS h hh).1 i).1]; exact (hS h hh).2.2, fun h hh i => ((hS h hh).1 i).2⟩
  choose F₀ T₀ k₀ hF₀ hA using fun (s : Side) (d : ℕ) => ae_val h25 h27 hK hw (hzH d) s
  have h1 : ∀ s d, ∀ᵐ h ∂w.field K, Stem (F₀ s d h).2 ((W d h).arm s) ∧
      ArcVal K s (z d) ((W d h).arm .left) ((W d h).arm .right) (F₀ s d h).2 (T₀ s d h) := fun s d => by
    filter_upwards [hF₀ s d, hA s d, N44_1Fin.ae_stem h43 hK hw (hzH d), c.ae_good] with h a1 a2 a3 hh
    have e1 := harm fun i => ((hS h hh).1 i).1
    have e2 : ∀ s, (W d h).arm s = N44_1Fin.leg K w s (z d) h := fun s => congrFun (congrFun e1 s) d
    rw [e2, e2, e2, a1]
    exact ⟨a3 s, a2⟩
  have h2 : ∀ᵐ h ∂w.field K, (∀ s d, Stem (F₀ s d h).2 ((W d h).arm s) ∧
      ArcVal K s (z d) ((W d h).arm .left) ((W d h).arm .right) (F₀ s d h).2 (T₀ s d h)) ∧
      ∀ i d s, Lnk (Vd e W S z i d h) (F₀ s d h).2 (W i h).2 (T₀ s d h) := by
    refine Filter.Eventually.and ?_ (ae_all_iff.2 fun i => ae_all_iff.2 fun d => ?_)
    · have h3 := (ae_all_iff.2 (h1 .left)).and (ae_all_iff.2 (h1 .right))
      filter_upwards [h3] with h hh s d
      cases s
      exacts [hh.1 d, hh.2 d]
    · have h3 := fun s => lnk_ae c (k₀ s d) ((h1 s d).mono fun _ h => h.1) i
      filter_upwards [h3 .left, h3 .right] with h a1 a2 s
      cases s
      exacts [a1, a2]
  obtain ⟨E, hEm, hE0, hE⟩ := full_event h2
  have hSE : w.field K (S ∩ E)ᶜ = 0 := by rw [compl_inter]; exact measure_union_null hS0 hE0
  have c' : Cv K w (w.retarget K e) e G z W (S ∩ E) :=
    ⟨⟨he, hz, hWm, hWk, hSm.inter hEm, hSE, fun h hh => c.legs h hh.1, fun h hh => c.fills h hh.1, fun h hh => c.sta h hh.1⟩, by linarith,
      moved_of hK hw he, gff_target (by linarith) hw.1.1 he, fun h hh i hi =>
        vals_of c hh.1 (fun s d => ((hE h hh.2).1 s d).1) (fun s d => ((hE h hh.2).1 s d).2) (hE h hh.2).2 hi⟩
  obtain ⟨h₀, hh₀⟩ := c'.cx.ae_good.exists
  exact c'.projects hh₀

end IGBlueprint.Lib.N44_2Fin
