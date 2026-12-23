import IGBlueprint.Lib.N63_6FinCar
import IGBlueprint.Lib.N63_6FinHgt
import IGBlueprint.Lib.N63_6FinJnt
import IGBlueprint.Lib.N62_7FinChd
import IGBlueprint.Lib.N62_1FinNul
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N62_5FinAsm
import IGBlueprint.Lib.N62_5FinSea

/-!
# Node 63.6: the assembly

`goal_of`: 63.6 from their 62.5 and the five steps of `N63_6FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Open62_5 Slit completed viewed_valid slit_valid width_pos)

theorem meas_plain : MeasurableSet {c : Curve | Plain c} := by
  have he : {c : Curve | Plain c} = {c : Curve | c.Simple} ∩ {c | c.run 0 ∈ ({pt 0} : Set Sph)} ∩ {c | c.run 1 ∈ ({pole} : Set Sph)} ∩
      {c | c.trace ⊆ closure half} := by
    ext c
    exact ⟨fun h => ⟨⟨⟨h.simple, h.start⟩, h.finish⟩, h.sub⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [he]
  exact ((N4_5I.measurableSet_simple.inter (N1_1.measurable_run 0 (isClosed_singleton.measurableSet))).inter
    (N1_1.measurable_run 1 (isClosed_singleton.measurableSet))).inter (N11_1Rep.meas_sub isClosed_closure)

theorem ae_plain {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) : ∀ᵐ x ∂paired k w, Plain x.1 := by
  have h := N10_3Fin.ae_chord ⟨hk.1, hk.2.le⟩ hw
  rw [← N15_6.paired_fst hk.1 hw.1] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with c ⟨h3, h4⟩
  exact ⟨h4, h3.1, h3.2.1, h3.2.2⟩

/-- The seam of a landed ray is unique. -/
theorem ae_uni {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, let a : Arrival := ⟨k,θ,b,z,h⟩
      a.regularHit → a.jumpLaw → ∀ p, a.atSeam p → p = a.seam := by
  filter_upwards [N62_2Fin.ae_wlk (θ := θ) hk hb hz, N62_5Fin.ae_pl (θ := θ) hk hb hz] with h ⟨q, a2⟩ a3 a hreg hj p' hp'
  obtain ⟨p, hp, -, hu⟩ := N62_5Fin.seamStep _ _ _ _ _ _ (N62_5Fin.hyd_of hz a2 hreg hj.1.2.1) a3
  have hs : a.atSeam a.seam := Classical.epsilon_spec ⟨p, hp⟩
  exact (hu p' hp').trans (hu _ hs).symm

/-- **63.6 from 62.5 and the steps.** -/
theorem goal_of (h62 : Open62_5) (hSt : StemStep) (hMa : MatchStep) (hMk : MarkStep) (hIn : InterStep) (hSp : StopStep) : Goal := by
  intro Ω _ P K w v p q θ φ g h hK hw hv hp hq ht hf hg hh
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hbw := N47_2Fin.outerSteps_valid K w
  have hbv := N47_2Fin.outerSteps_valid K v
  obtain ⟨U, hU, hUf, hUu⟩ := hMk (dual K) hk
  obtain ⟨V, hV, hVf, hVv⟩ := hIn (dual K) hk
  let T : Set ((Word × ℝ) × (Curve × HField)) := ((fun p => (p.1.1, p.2)) ⁻¹' U ∩ V) ∩ {p | Plain p.2.1}
  have hT : MeasurableSet T :=
    ((((measurable_fst.comp measurable_fst).prodMk measurable_snd) hU).inter hV).inter
      ((measurable_fst.comp measurable_snd) meas_plain)
  have hTf : ∀ w', w'.legal → ∀ r > 0, ∀ᵐ x ∂paired (dual K) w', ((w',r),x) ∈ T := fun w' hw' r hr => by
    filter_upwards [hUf w' (N5_2.ready_of_legal hw'), hVf w' hw' r hr, ae_plain hk hw'] with x h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
  have hbr : ∀ {w : Word}, w.returnRange K → w.branching K := fun h => N62_1Fin.branching_of hK h
  have c1 := ae_of_ae_map hg.1 (by rw [hg.2]; exact carry h62 hK (hbr hw) hw hp ht hT hTf)
  have c2 := ae_of_ae_map hh.1 (by rw [hh.2]; exact carry h62 hK (hbr hv) hv hq hf hT hTf)
  have l1 : HasLawOn P (fun x => centeredOut (dual K) (g x)) (w.outerSteps K).law := by
    refine ⟨(N56_9Fin.meas_out _).comp_aemeasurable hg.1, ?_⟩
    rw [← N56_9Fin.out_law K w, ← hg.2]
    exact (AEMeasurable.map_map_of_aemeasurable (N56_9Fin.meas_out _).aemeasurable hg.1).symm
  have l2 : HasLawOn P (fun x => centeredOut (dual K) (h x)) (v.outerSteps K).law := by
    refine ⟨(N56_9Fin.meas_out _).comp_aemeasurable hh.1, ?_⟩
    rw [← N56_9Fin.out_law K v, ← hh.2]
    exact (AEMeasurable.map_map_of_aemeasurable (N56_9Fin.meas_out _).aemeasurable hh.1).symm
  have c3 := hSt P (dual K) _ _ _ _ (θ-π) (φ-π) _ _ hk hbw hbv (N62_7Fin.seed_mem hp) (N62_7Fin.seed_mem hq) l1 l2
  have c4 : ∀ᵐ x ∂P, let a := outwardArrival K w p θ (g x)
      a.regularHit → a.jumpLaw → ∀ p, a.atSeam p → p = a.seam :=
    ae_of_ae_map l1.1 (by rw [l1.2]; exact ae_uni (θ := θ-π) hk hbw (N62_7Fin.seed_mem hp))
  filter_upwards [c1, c2, c3, c4] with x h1 h2 h3 h4 E E' O
  set a := outwardArrival K w p θ (g x) with ha
  set b := outwardArrival K v q φ (h x) with hb
  show Comp E E' O a b → agrees _ _ E E' O a b
  intro hC
  obtain ⟨r, r'⟩ := Comp_rm hC
  obtain ⟨s1, s2, s3⟩ := h3 E E' O hC
  have hP : ∀ {a : Arrival}, (Facts a ∧ ∀ j ≤ a.turns, ((a.word j,a.width),(chd a j,lyr a j)) ∈ T) → Pcs a := fun h =>
    ⟨h.1.slit, fun j hj => (h.2 j hj).2⟩
  -- the case of a landing before the end
  have key : E.beforeEnd O a → E.integer a = E'.integer b ∧ a.turns = b.turns ∧
      ∀ j ≤ a.turns + 1, AgreeStop E E' O (joined a j) (joined b j) := by
    intro hB
    have hB' := s2.1 hB
    obtain ⟨f1, m1⟩ := h1 hB.1
    obtain ⟨f2, m2⟩ := h2 hB'.1
    have hst := s3 hB.1 hB'.1
    obtain ⟨hi, φ₁, θ₁, φ₂, θ₂, τ, M⟩ := hMa E E' O a b hk rfl hbw hbv hC f1.law f2.law f1.slit f2.slit (h4 hB.1 f1.law) hB hB' hst.1
    have ht := index_turns E E' hi
    refine ⟨hi, ht, fun j hj => joined_agree r r' (hP ⟨f1, m1⟩) (hP ⟨f2, m2⟩) ht hst (fun j hj => ?_) hj⟩
    have hj' : j ≤ b.turns := ht ▸ hj
    obtain ⟨⟨u1, v1⟩, p1⟩ := m1 j hj
    obtain ⟨⟨u2, v2⟩, p2⟩ := m2 j hj'
    have hka : a.k = dual K := rfl
    have hkb : b.k = dual K := rfl
    have htl : a.tilt j = b.tilt j := by unfold Arrival.tilt; rw [ht, hka, hkb]
    have hH : Hgt (a.viewedData a.chosen) (b.viewedData b.chosen) φ₁ φ₂ := M.height
    have hH' := hH.add (a.tilt j)
    have va := viewed_valid (slit_valid f1.slit hbw) a.chosen (a.tilt j)
    have vb := viewed_valid (slit_valid f2.slit hbv) b.chosen (a.tilt j)
    have hF := shift_field M.sym M.sym' M.field (a.tilt j)
    have hF' := shift_field M.sym' M.sym M.field.symm (a.tilt j)
    refine hSp E E' O a b φ₁ θ₁ φ₂ θ₂ τ j hC f1.slit f2.slit M ht p1 p2 fun ρ hρ => ?_
    by_cases hlt : j < a.turns
    · have hlt' : j < b.turns := ht ▸ hlt
      have ea : slt a j = (chd a j).map (targetMap (-a.width)) := ite_eq_left hlt
      have eb : slt b j = (chd b j).map (targetMap (-b.width)) := ite_eq_left hlt'
      have la : lyr a j = targetField (dual K) (-a.width) (shift (vw a) (a.tilt j)) := ite_eq_left hlt
      have lb : lyr b j = targetField (dual K) (-b.width) (shift (vw b) (a.tilt j)) := by
        rw [htl]; exact ite_eq_left hlt'
      have wa : a.word j = (Arrival.intermediate (dual K) a.width ((a.viewedData a.chosen).withHeight (a.tilt j))).word (dual K) 0 0 := by
        show (a.data j).word _ 0 0 = _
        exact congrArg (fun s : Steps => s.word (dual K) 0 0) (ite_eq_left hlt)
      have wb : b.word j = (Arrival.intermediate (dual K) b.width ((b.viewedData b.chosen).withHeight (a.tilt j))).word (dual K) 0 0 := by
        show (b.data j).word _ 0 0 = _
        rw [htl]; exact congrArg (fun s : Steps => s.word (dual K) 0 0) (ite_eq_left hlt')
      rw [ea, eb]
      obtain ⟨c, hc, hc1, hc2⟩ := M.port
      constructor
      · refine hVv _ v1 _ v2 _ _ φ₁ θ₁ φ₂ θ₂ M.sym M.sym' (width_pos f1.slit) (width_pos f2.slit) la lb ⟨c, hc, hc1, hc2⟩ hF ?_ ρ hρ
        intro u hu _ _ _ _ n1 n2 q1 q2
        simp only [wa, wb] at q1 q2 ⊢
        exact inter_heights hk.1 M.sym M.sym' va vb hH' (width_pos f1.slit) (width_pos f2.slit) ⟨c, hc, hc1, hc2⟩ hu n1 n2 q1 q2
      · refine hVv _ v2 _ v1 _ _ φ₂ θ₂ φ₁ θ₁ M.sym' M.sym (width_pos f2.slit) (width_pos f1.slit) lb la ⟨c, hc, hc2, hc1⟩ hF' ?_ ρ hρ
        intro u hu _ _ _ _ n1 n2 q1 q2
        simp only [wa, wb] at q1 q2 ⊢
        exact (inter_heights hk.1 M.sym M.sym' va vb hH' (width_pos f1.slit) (width_pos f2.slit) ⟨c, hc, hc1, hc2⟩ hu n2 n1 q2 q1).symm
    · have hlt' : ¬ j < b.turns := ht ▸ hlt
      have ea : slt a j = chd a j := ite_eq_right hlt
      have eb : slt b j = chd b j := ite_eq_right hlt'
      have la : lyr a j = shift (vw a) (a.tilt j) := ite_eq_right hlt
      have lb : lyr b j = shift (vw b) (a.tilt j) := by rw [htl]; exact ite_eq_right hlt'
      have wa : a.word j = ((a.viewedData a.chosen).withHeight (a.tilt j)).word (dual K) 0 0 := by
        show (a.data j).word _ 0 0 = _
        exact congrArg (fun s : Steps => s.word (dual K) 0 0) (ite_eq_right hlt)
      have wb : b.word j = ((b.viewedData b.chosen).withHeight (a.tilt j)).word (dual K) 0 0 := by
        show (b.data j).word _ 0 0 = _
        rw [htl]; exact congrArg (fun s : Steps => s.word (dual K) 0 0) (ite_eq_right hlt')
      rw [ea, eb]
      constructor
      · refine hUu _ u1 _ u2 φ₁ θ₁ φ₂ θ₂ M.sym M.sym' ?_ ?_ ρ hρ
        · show coordField _ _ _ _ (lyr a j) = coordField _ _ _ _ (lyr b j)
          rw [la, lb]; exact hF
        · intro u hu q1 q2
          simp only [wa, wb] at q1 q2 ⊢
          exact last_heights hk.1 M.sym M.sym' va vb hH' hu q1 q2
      · refine hUu _ u2 _ u1 φ₂ θ₂ φ₁ θ₁ M.sym' M.sym ?_ ?_ ρ hρ
        · show coordField _ _ _ _ (lyr b j) = coordField _ _ _ _ (lyr a j)
          rw [la, lb]; exact hF'
        · intro u hu q1 q2
          simp only [wa, wb] at q1 q2 ⊢
          exact (last_heights hk.1 M.sym M.sym' va vb hH' hu q2 q1).symm
  refine ⟨s1, s2, fun hB => ?_, fun ha hb => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := key hB
    exact ⟨k1, k2, fun j hj => (k3 j hj).1⟩
  · by_cases hB : E.beforeEnd O a
    · obtain ⟨k1, k2, k3⟩ := key hB
      have := (k3 (a.turns+1) le_rfl).1
      rw [joined_completed, joined_completed, ← k2]; exact this
    · have n1 : ¬ a.stem.trace ⊆ E.room O := fun h => hB ⟨ha, h⟩
      have n2 : ¬ b.stem.trace ⊆ E'.room O := fun h => hB (s2.2 ⟨hb, h⟩)
      rw [joined_completed, joined_completed, (joined_out r (hP (h1 ha)) n1 le_rfl).1, (joined_out r' (hP (h2 hb)) n2 le_rfl).1]
      exact (s3 ha hb).1

end IGBlueprint.Lib.N63_6Fin
