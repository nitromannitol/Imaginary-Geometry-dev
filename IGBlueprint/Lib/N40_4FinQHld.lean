import IGBlueprint.Lib.N40_4FinQMst

/-!
# Node 40.4: the held path is measurable

`held_aem`: on the event that the next piece runs, the past after holding the angle to the end is measurable. `pnt_aem`: so are the points of
the next strand. `pull_aem`: measurability for the field of the gap gives measurability for the field of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_4Fin

variable {k : ℝ} {ps : ℕ → Switch} {m : ℕ}

theorem valid_top : OwnTest.valid fun _ _ => ⊤ := ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

/-- The program which holds the angle of the piece `m`. -/
def hpr (ps : ℕ → Switch) (m : ℕ) : ℕ → Switch := fun j => if j = m then hold (ps m).1 else ps j

theorem hpr_valid (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m i : ℕ) :
    OwnTest.valid (hpr ps m i).2 ∧ (hpr ps m i).1 ∈ strictAngles := by
  unfold hpr
  split_ifs
  · exact ⟨valid_top, (hp m).2⟩
  · exact hp i

theorem hpr_sta (g : HField) : sta k (hpr ps m) g m = sta k ps g m := by
  have e : seg (hpr ps m) m = seg ps m := List.map_congr_left fun j hj => by
    unfold hpr; rw [ite_eq_right (List.mem_range.1 hj).ne]
  show (gst k g).run k _ = (gst k g).run k _
  rw [e]

theorem hld_flow {g : HField} (hg : g ∈ Rns k ps m) :
    (wlk k (hpr ps m) m (m + 1) g).state.past = ((sta k ps g m).step k (hold (ps m).1)).past := by
  have hA : g ∈ Alv k (hpr ps m) m := by show (sta k (hpr ps m) g m).done = false; rw [hpr_sta]; exact hg.1
  have ht : (seg (hpr ps m) (m + 1)).take m = seg (hpr ps m) m := seg_take _ (by omega)
  obtain ⟨s1, -, s3, -⟩ := sw_run (k := k) (b := gapHeights k) (seg (hpr ps m) (m + 1)) g m (by rw [seg_len]; omega) (by rw [ht]; exact hA)
  rw [ht] at s1
  have h1 : (wlk k (hpr ps m) m m g).state = sta k ps g m := s1.trans (hpr_sta g)
  have hidx : (plan (seg (hpr ps m) (m + 1)))[(wlk k (hpr ps m) m m g).index]? = some (tn (hold (ps m).1)) := by
    rw [show (wlk k (hpr ps m) m m g).index = m from s3]
    unfold plan
    rw [List.getElem?_map, seg_succ, List.getElem?_append_right (seg_len _ m).le, seg_len]
    simp [hpr]
  have hne : ¬ (wlk k (hpr ps m) m m g).ended (plan (seg (hpr ps m) (m + 1))) := by
    rintro (h | h)
    · rw [h1] at h; exact Bool.noConfusion (h.symm.trans hg.1)
    · rw [show (wlk k (hpr ps m) m m g).index = m from s3] at h
      unfold plan at h
      rw [List.length_map, seg_len] at h; omega
  have h2 : wlk k (hpr ps m) m (m + 1) g = (wlk k (hpr ps m) m m g).step k (plan (seg (hpr ps m) (m + 1))) := N42_1Fin.atStage_succ m
  have hr : (wlk k (hpr ps m) m m g).state.runs k (tn (hold (ps m).1)).θ := by rw [h1]; exact hg
  rw [h2, N42_1Fin.step_flow hne hidx hr]
  have h3 : (sta k ps g m).step k (hold (ps m).1) =
      (sta k ps g m).advance k (hold (ps m).1) ((sta k ps g m).strand k (ps m).1) := ite_eq_left hg
  rw [h3, ← h1]; rfl

/-- **The held path is measurable.** -/
theorem held_aem (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ) :
    AEMeasurable (fun g => ((sta k ps g m).step k (hold (ps m).1)).past) ((gapHeights k).law.restrict (Rns k ps m)) := by
  have h := (wlk_mo hk (hpr_valid hp m) m (m + 1)).mono (Measure.restrict_le_self (s := Rns k ps m)).absolutelyContinuous
  have he := ae_restrict_mem₀ (rns_null (alv_null hk hp m) (sta_aem hk hp m))
  exact h.past.congr (he.mono fun g hg => hld_flow hg)

theorem Sm.mono {Q Q' : Measure HField} (h : Sm k ps m Q) (hQ : Q' ≪ Q) : Sm k ps m Q' :=
  ⟨h.past.mono_ac hQ, fun z hz => (h.chart z hz).mono_ac hQ, h.record.mono_ac hQ, fun θ => (h.turn θ).mono_ac hQ,
    fun θ => (h.strand θ).mono_ac hQ⟩

theorem rns_sm (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ) :
    Sm k ps m ((gapHeights k).law.restrict (Rns k ps m)) :=
  (sta_aem hk hp m).mono (Measure.restrict_mono (fun _ hg => hg.1) le_rfl).absolutelyContinuous

theorem eta_half {a : Stage} {w : Word} (h : N42_1Fin.Reg w a) (t : ℝ≥0) : pt (a.η t) ∈ closure half := by
  rcases le_total (t : ℝ≥0∞) a.life with h1 | h1
  · exact N40_1Fin.pt_half h h1
  · have hne : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
    rw [h.gen.2.2.1 t h1]
    exact N40_1Fin.pt_half h (by rw [ENNReal.coe_toNNReal hne])

/-- **The points of the next strand are measurable.** -/
theorem pnt_aem (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ) (t : ℝ≥0) :
    AEMeasurable (fun g => pnt k (sta k ps g m) (ps m).1 t) ((gapHeights k).law.restrict (Rns k ps m)) := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  have := N14_1.sph_borelM
  have h := rns_sm hk hp m
  have he := ae_restrict_mem₀ (rns_null (alv_null hk hp m) (sta_aem hk hp m))
  have hF := ae_restrict_of_ae (s := Rns k ps m) (state_ok hk hp)
  refine N42_1Fin.aemeasurable_at (K := closure half) (F := fun g z => (sta k ps g m).chart z) isClosed_closure.measurableSet ?_ h.chart
    (X := fun g => pt (((sta k ps g m).strand k (ps m).1).η t)) ?_ ?_
  · filter_upwards [he, hF] with g h1 h2
    exact (h2.sound h1.1).1.cont
  · exact OnePoint.continuous_coe.measurable.comp_aemeasurable ((PathMeasurable.measurable_eta_at t).comp_aemeasurable (h.strand _))
  · filter_upwards [he, hF] with g h1 h2
    exact eta_half ((h2.sound h1.1).2 h1).ok.reg t

/-- **From the field of the gap to the field of the plane.** -/
theorem pull_aem {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω} {P : Measure HField} {Y : Ω → HField}
    (hY : AEMeasurable Y μ) (hP : μ.map Y = P) {E : Set HField} (hE : NullMeasurableSet E P) {f : HField → β}
    (hf : AEMeasurable f (P.restrict E)) {S : Set Ω} (hS : NullMeasurableSet S μ) (hSE : ∀ᵐ x ∂μ, x ∈ S → Y x ∈ E) :
    AEMeasurable (fun x => f (Y x)) (μ.restrict S) := by
  subst hP
  refine ⟨fun x => hf.mk f (hY.mk Y x), hf.measurable_mk.comp hY.measurable_mk, ?_⟩
  have h1 : ∀ᵐ g ∂μ.map Y, g ∈ E → f g = hf.mk f g := (ae_restrict_iff'₀ hE).1 hf.ae_eq_mk
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ hS]
  filter_upwards [ae_of_ae_map hY h1, hSE, hY.ae_eq_mk] with x a1 a2 a3 hx
  show f (Y x) = hf.mk f (hY.mk Y x)
  rw [← a3]; exact a1 (a2 hx)

theorem pull_null {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Measure HField} {Y : Ω → HField} (hY : AEMeasurable Y μ)
    (hP : μ.map Y = P) {E : Set HField} (hE : NullMeasurableSet E P) : NullMeasurableSet {x | Y x ∈ E} μ := by
  subst hP
  obtain ⟨M, hM, hME⟩ := hE
  refine ⟨hY.mk Y ⁻¹' M, hY.measurable_mk hM, ?_⟩
  filter_upwards [ae_of_ae_map hY hME, hY.ae_eq_mk] with x a1 a2
  exact (show (Y x ∈ E) = (hY.mk Y x ∈ M) by rw [← a2]; exact a1)

end IGBlueprint.Lib.N40_4Fin
