import IGBlueprint.Lib.N79_1RulOrdCal
import IGBlueprint.Lib.N79_1RulMetDet
import IGBlueprint.Lib.N34_4EveryMeeting
import IGBlueprint.Lib.N29_11FinPlane

/-!
# Node 79.1, `MeetStep`: two rays of one plane field, with the lifts which fit the field

`Good`: both rays have a lift which fits, are tame lines, and obey the rule of 27.5 at every contact, also at contacts which are not fresh; they
never run in opposite directions. `ae_good`: this holds for the plane field. `Good.shift`: it does not change when the field moves by whole periods.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulMet

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N28_4 (Tame)
open IGBlueprint.Lib.N29_11Fin (Apart ln_turn ae_nr)

variable {q θ φ : ℝ} {z w : ℂ} {F : WPField (sd q).r → PlaneRay} {G : PlaneField} {i j : ℤ}

/-- Two rays of one field, with the lifts which fit it. -/
structure Good (F : WPField (sd q).r → PlaneRay) (θ φ : ℝ) (z w : ℂ) (G : PlaneField) : Prop where
  nice₁ : Nice (ray F θ z G)
  nice₂ : Nice (ray F φ w G)
  has₁ : ∃ i, Turned F θ z G i
  has₂ : ∃ j, Turned F φ w G j
  tame₁ : ∀ i, Turned F θ z G i → Tame (lay F θ z G i)
  tame₂ : ∀ j, Turned F φ w G j → Tame (lay F φ w G j)
  rule : ∀ i j, Turned F θ z G i → Turned F φ w G j → ∀ s t, ln F θ z G s = ln F φ w G t →
    RuleClauses q (lay F θ z G i) (lay F φ w G j) s t
  norev : ∀ s t, ln F θ z G s = ln F φ w G t → ¬ Co (ln F θ z G) (neg (ln F φ w G)) s (-t)

theorem lay_pos (h : Nice (ray F θ z G)) (i : ℤ) : (lay F θ z G i).pos = ln F θ z G := funext fun t => h.pos_eq t

/-- A field has a lift which fits it. -/
theorem ae_has (hq : flowing q) (hF : PlaneVersion (sd q) F) (θ : ℝ) (z : ℂ) : ∀ᵐ G ∂plaw (sd q), ∃ i, Turned F θ z G i := by
  have hc := ae_read (good hq) hF z (θ * (sd q).σ) (Q := fun y => ∃ i : ℤ, (y.1.addIndex i).aligned (sd q) y.2.rep)
    (N28_4Fin.ae_entrance_aligned (good hq))
  have hr := N21_2.seed_r_pos (good hq)
  filter_upwards [hc, ae_ray hq hF θ z] with h ⟨i, h5⟩ hn
  set H := moveField (⊤ : Window) z (θ * (sd q).σ) h with hH
  set m := ⌊H (unitTest ⊤) / (sd q).r⌋
  have hrep : shift (nf (sd q).r z (θ * (sd q).σ) h).rep ((m : ℝ) * (sd q).r) = H := by
    change shift (reduceField (sd q).r H).rep ((m : ℝ) * (sd q).r) = H
    rw [N21_2.rep_reduce hr, N21_2.canon, N25_2Pin.shift_shift]
    have hm : ((-m : ℤ) : ℝ) * (sd q).r + (m : ℝ) * (sd q).r = 0 := by push_cast; ring
    rw [hm, N25_2Pin.shift_zero]
  have hal := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1 h5 m
  change ((ray F θ z h).addIndex (i + m)).aligned _ (shift (nf (sd q).r z (θ * (sd q).σ) h).rep ((m : ℝ) * (sd q).r)) at hal
  rw [hrep] at hal
  exact ⟨i + m, hal⟩

theorem ae_norev (hq : flowing q) (hF : PlaneVersion (sd q) F) (θ φ : ℝ) (z w : ℂ) :
    ∀ᵐ G ∂plaw (sd q), ∀ s t, ln F θ z G s = ln F φ w G t → ¬ Co (ln F θ z G) (neg (ln F φ w G)) s (-t) := by
  have h27 : N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  by_cases ha : Apart θ φ
  · filter_upwards [ae_nr h27 h28 hq hF ha z w] with G h s t e using (h s t e).rev
  · unfold Apart at ha
    push Not at ha
    obtain ⟨n, hn⟩ := ha
    obtain rfl : φ = θ + n * (2 * π) := by linarith
    filter_upwards [ae_contact h27 h28 hq (graph28_3 h27 h28 hq).1 hF θ z w] with G h s t e
    rw [ln_turn hq] at e ⊢
    exact (h s t e).1.norev

/-- **The plane field is good.** -/
theorem ae_good (hq : flowing q) (hF : PlaneVersion (sd q) F) (θ φ : ℝ) (z w : ℂ) : ∀ᵐ G ∂plaw (sd q), Good F θ φ z w G := by
  have hprob := isProb_plaw (good hq)
  have hid : HasLawOn (plaw (sd q)) (id : PlaneField → PlaneField) (Background.plane (sd q).r).law := ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨S, -, hS, hS'⟩ := exists_sample (good hq) hF z θ
  obtain ⟨T, -, hT, hT'⟩ := exists_sample (good hq) hF w φ
  have tS := N29_11.ae_tame hq (fits_plane hq) rfl hprob hid hS
  have tT := N29_11.ae_tame hq (fits_plane hq) rfl hprob hid hT
  filter_upwards [ae_has hq hF θ z, ae_has hq hF φ w, ae_ray hq hF θ z, ae_ray hq hF φ w, hS', hT', tS, tT, ae_norev hq hF θ φ z w,
    every_meeting q θ θ φ hq (.plane (sd q).r) rfl (plaw (sd q)) id (fits_plane hq) hid z w S S T hS hS hT]
    with G h1 h2 n1 n2 hS hT tS tT hr hm
  have eS : ∀ i, Turned F θ z G i → S G = ((ray F θ z G).addIndex i).sequence := fun i hi => hS i hi
  have eT : ∀ j, Turned F φ w G j → T G = ((ray F φ w G).addIndex j).sequence := fun j hj => hT j hj
  refine ⟨n1, n2, h1, h2, fun i hi => ?_, fun j hj => ?_, fun i j hi hj s t e => ?_, hr⟩
  · have := tS; rw [eS i hi] at this; exact this
  · have := tT; rw [eT j hj] at this; exact this
  · have tS' := tS
    have tT' := tT
    rw [eS i hi] at tS'
    rw [eT j hj] at tT'
    rw [eS i hi, eT j hj] at hm
    have al : ∀ {e : PlaneRay}, Nice e → ∀ (j : ℤ) (z : ℂ) (t : ℝ), Ray.live (around ⊤ z) (e.addIndex j).sequence t := by
      intro e hn j z t
      have : t ∈ N25_6Fin.Alive (around ⊤ z) (e.addIndex j).sequence := by rw [hn.alive]; trivial
      exact this
    have pS : ∀ s, (Passage.fromRay ⊤ z ((ray F θ z G).addIndex i).sequence (.flow q 0 0) θ 0).pos s = ln F θ z G s := fun s => n1.pos_eq s
    have pT : ∀ s, (Passage.fromRay ⊤ w ((ray F φ w G).addIndex j).sequence (.flow q 0 0) φ 0).pos s = ln F φ w G s := fun s => n2.pos_eq s
    obtain ⟨m, h3, -⟩ := hm t (al n2 j w t) (by erw [pT t]; rw [← e]; exact n1.ne_seed s) (by erw [pT t]; exact n2.ne_seed t)
    exact rule_gauge (θ := φ) (φ := θ) hq.1 ⊤ ⊤ w z _ _ 0 0 0 m s t tS' tT'
      (h3 s (al n1 i z s) (by erw [pS s, pT t]; exact e) 0)

/-! ### Whole periods -/

theorem ray_shift (F : WPField (sd q).r → PlaneRay) (θ : ℝ) (z : ℂ) (G : PlaneField) (n : ℤ) :
    ray F θ z (shift G (n * (sd q).r)) = ray F θ z G := by
  unfold ray nf
  rw [N29_12Fin.move_shift (U := ⊤) (W := ⊤) (fun _ _ => trivial), reduce_shift_int]

theorem turned_shift (hn : Nice (ray F θ z G)) {n : ℤ} (h : Turned F θ z (shift G (n * (sd q).r)) i) : Turned F θ z G (i - n) := by
  unfold Turned at h ⊢
  rw [ray_shift, N29_12Fin.move_shift (U := ⊤) (W := ⊤) (fun _ _ => trivial)] at h
  have h1 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1 h (-n)
  rw [N25_2Pin.shift_shift] at h1
  have e : (n : ℝ) * (sd q).r + ((-n : ℤ) : ℝ) * (sd q).r = 0 := by push_cast; ring
  rwa [e, N25_2Pin.shift_zero, ← sub_eq_add_neg] at h1

/-- Another lift: the same line, with whole turns added. -/
theorem lay_index (F : WPField (sd q).r → PlaneRay) (θ : ℝ) (z : ℂ) (G : PlaneField) (i n : ℤ) :
    lay F θ z G i = { Passage.fromRay ⊤ z ((ray F θ z G).addIndex (i - n)).sequence (sd q) θ n with offset := (lay F θ z G i).offset } := by
  have h1 : ((ray F θ z G).addIndex i).sequence = Ray.addIndex ((ray F θ z G).addIndex (i - n)).sequence n := by
    funext m
    show ((ray F θ z G).addIndex i).exitRay (exhauster ⊤ m) = _
    have h2 := PlaneTurn.addIndex_addIndex (((ray F θ z G)).exitRay (exhauster ⊤ m)) (i - n) n
    rw [sub_add_cancel] at h2
    exact h2.symm
  have h2 : ∀ γ : Ray, deck 0 ∘ Ray.logPath (around ⊤ z) (Ray.addIndex γ n) = deck n ∘ Ray.logPath (around ⊤ z) γ := fun γ => by
    funext t
    rw [IGBlueprint.Lib.N25_1Fin.around_top rfl]
    exact congrFun ((N29_11.lifts_addIndex γ n 0).trans (by rw [zero_add]; rfl)) t
  unfold lay
  rw [h1]
  have h3 := h2 ((ray F θ z G).addIndex (i - n)).sequence
  unfold Passage.fromRay Passage.logLine Passage.project
  simp only [h3]
  rfl

theorem lay_twin (F : WPField (sd q).r → PlaneRay) (θ : ℝ) (z : ℂ) (G : PlaneField) (i n : ℤ) (s : ℝ) :
    Twin (lay F θ z G i) (lay F θ z G (i - n)) s n (OrderIso.refl ℝ) := by
  have h := fromRay_twin ⊤ z ((ray F θ z G).addIndex (i - n)).sequence (sd q) θ n 0 s
  rw [sub_zero] at h
  rw [lay_index F θ z G i n]
  exact ⟨h.pos, h.arg⟩

theorem lay_tame (n : ℤ) (h : Tame (lay F θ z G (i - n))) : Tame (lay F θ z G i) := by
  have h1 := tame_gauge ⊤ z ((ray F θ z G).addIndex (i - n)).sequence (sd q) θ n 0 h
  rw [lay_index F θ z G i n]
  exact ⟨h1.all, h1.cont, h1.arcs, h1.proper⟩

/-- The property does not change when the field moves by whole periods. -/
theorem Good.shift (h : Good F θ φ z w G) (n : ℤ) : Good F θ φ z w (shift G (n * (sd q).r)) := by
  have l1 : ∀ i, lay F θ z (IGBlueprint.shift G (n * (sd q).r)) i = lay F θ z G i := fun i => by unfold lay; rw [ray_shift]
  have l2 : ∀ i, lay F φ w (IGBlueprint.shift G (n * (sd q).r)) i = lay F φ w G i := fun i => by unfold lay; rw [ray_shift]
  have k1 : ln F θ z (IGBlueprint.shift G (n * (sd q).r)) = ln F θ z G := by unfold ln; rw [ray_shift]
  have k2 : ln F φ w (IGBlueprint.shift G (n * (sd q).r)) = ln F φ w G := by unfold ln; rw [ray_shift]
  have has : ∀ {θ : ℝ} {z : ℂ}, Nice (ray F θ z G) → (∃ i, Turned F θ z G i) → ∃ i, Turned F θ z (IGBlueprint.shift G (n * (sd q).r)) i := by
    rintro θ z hn ⟨i, hi⟩
    refine ⟨i + n, ?_⟩
    unfold Turned at hi ⊢
    rw [ray_shift, N29_12Fin.move_shift (U := ⊤) (W := ⊤) (fun _ _ => trivial)]
    exact N29_1.aligned_add_int (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1 hi n
  refine ⟨by rw [ray_shift]; exact h.nice₁, by rw [ray_shift]; exact h.nice₂, has h.nice₁ h.has₁, has h.nice₂ h.has₂, fun i hi => ?_,
    fun j hj => ?_, fun i j hi hj s t e => ?_, by rw [k1, k2]; exact h.norev⟩
  · rw [l1]; exact lay_tame n (h.tame₁ _ (turned_shift h.nice₁ hi))
  · rw [l2]; exact lay_tame n (h.tame₂ _ (turned_shift h.nice₂ hj))
  · rw [k1, k2] at e
    rw [l1, l2]
    have hi' := turned_shift h.nice₁ hi
    have hj' := turned_shift h.nice₂ hj
    have h3 := h.rule _ _ hi' hj' s t e
    exact meet_twin (lay_tame n (h.tame₁ _ hi')) (lay_tame n (h.tame₂ _ hj')) (h.tame₁ _ hi') (h.tame₂ _ hj') (lay_twin F θ z G i n s)
      (lay_twin F φ w G j n t) (by
        rw [sub_self, Int.cast_zero, zero_mul, add_zero]; rfl) h3.1 h3.2

/-- **A field whose class has a law below that of the plane field is good.** -/
theorem ae_good_of_ac (hq : flowing q) (hF : PlaneVersion (sd q) F) (θ φ : ℝ) (z w : ℂ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → PlaneField} (hG : AEMeasurable G P) (hac : P.map (fun ω => reduceField (sd q).r (G ω)) ≪ wpField (sd q).r) :
    ∀ᵐ ω ∂P, Good F θ φ z w (G ω) := by
  have hr := N21_2.seed_r_pos (good hq)
  have h1 := ae_good hq hF θ φ z w
  have h2 : ∀ᵐ y ∂wpField (sd q).r, Good F θ φ z w y.rep := by
    have h3 := h1
    unfold plaw at h3
    rw [N28_3.plane_background_law (good hq)] at h3
    exact ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h3
  filter_upwards [ae_of_ae_map ((N21_2.measurable_reduce _).comp_aemeasurable hG) (hac.ae_le h2)] with ω h3
  obtain ⟨m, hm⟩ := N21_2Fin.reduce_eq_iff.1 (N21_2Fin.reduce_rep hr (reduceField (sd q).r (G ω)))
  rw [hm]
  exact h3.shift m

end IGBlueprint.Lib.N79_1RulMet
