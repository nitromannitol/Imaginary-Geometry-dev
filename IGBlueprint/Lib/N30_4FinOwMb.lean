import IGBlueprint.Lib.N30_4FinOwMa

/-!
# Node 30.4, `OwnMean`, in a proper window

`proper_stop`: an own stop, cut off at the exit of the stage `k`, is a stop of the ray of this stage. `proper_mean`: the exit
law of the stage gives the field given the stopped ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinOwM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_2Fin LQGMetric
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1 IGBlueprint.Lib.N30_4FinOwR
open IGBlueprint.Lib.N27_1Q14 (histOf meas_histOf left_iff rec_snd)
open IGBlueprint.Lib.N24_3Fin (leftSet leftSet_meas)
open IGBlueprint.Lib.N30_2FinB1 (laws stage_law)
open IGBlueprint.Lib.N25_1Fin (Rg)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {U : Window} {m : ℂ → ℝ} {z : ℂ} {θ : ℝ}
  {h : Ω → Fld U} {γ : Ω → Ray} {T : Ω → ℝ}

/-- **An own stop is a stop of the ray of one stage**, after the cut at the exit. -/
theorem proper_stop (hp : p.good) (hD : Dom U m) (hs : RaySample (.proper U m) p P z θ h γ)
    (hr : ∀ᵐ x ∂P, Rg p (around U z) (γ x))
    (hT : ∀ t, Known P (observed fun x => Ray.history (around U z) (γ x) t) {x | T x ≤ t}) (k : ℕ) :
    ∃ f : PlaneRay → ℝ, Measurable f ∧ (∀ᵐ x ∂P, min (T x) (Ray.endTime (around U z) (γ x) k) = f (γ x k)) ∧
      exitStop (exhauster (around U z) k)
        (exitJoint p (fun w => m (w + z) + θ * p.σ) (exhauster (around U z) k) (around U z)) f := by
  have hV : around U z ≠ ⊤ := N27_1Q14.around_proper hD.2.2.1 z
  have h1 := stage_law hp hD hs k
  have he : AEMeasurable (fun x => γ x k) P := measurable_fst.comp_aemeasurable h1.1
  choose D hD' hDe using fun t => N21_2FinK.known_iff.1 (hT t)
  obtain ⟨f, hf, hfe, hfk⟩ := stop_factor (P := P) he (past := fun t => onGood fun e : PlaneRay => e.absolute t)
    (fun t => measurable_onGood (measurable_absolute t)) (S := fun x => min (T x) (Ray.endTime (around U z) (γ x) k)) fun t => by
      have hm : Measurable fun b : PlaneRay => histOf U z k (0, b) := (meas_histOf k).comp measurable_prodMk_left
      refine N21_2FinK.known_iff.2 ⟨leftSet (exhauster (around U z) k) ∪ (fun b => histOf U z k (0, b)) ⁻¹' D t,
        (leftSet_meas _).union (hm (hD' t)), ?_⟩
      filter_upwards [hr, hDe t] with x hg hx
      have hG := (hg.adm k).good
      show min _ _ ≤ t ↔ _
      rw [onGood_eq hG, mem_union, left_iff hg]
      by_cases hk : Ray.endTime (around U z) (γ x) k ≤ t
      · exact iff_of_true ((min_le_right _ _).trans hk) (Or.inl hk)
      · have h2 := ev_iff hV hg k t (D t)
        have h3 : γ x k ∈ Ev U z k t (D t) ↔ (γ x k).absolute t ∈ (fun b => histOf U z k (0, b)) ⁻¹' D t := by
          unfold Ev
          rw [mem_ofPred_eq, onGood_eq hG, left_iff hg]
          exact ⟨fun h => h.2.2, fun h => ⟨hG, hk, h⟩⟩
        rw [← h3, h2, ← hx, min_le_iff]
        simp only [hk, or_false, false_or, not_le.1 hk, true_and]
  refine ⟨f, hf, hfe, ?_⟩
  have hE := laws hp hD hs.1 (θ * p.σ)
  have hW := (hE.ex.1 k).1
  have hgood := N22_1Fin.ae_good (hE.pres _ hW)
  set J := exitJoint p (fun w => m (w + z) + θ * p.σ) (exhauster (around U z) k) (around U z)
  have hfst : J.map Prod.fst = P.map fun x => γ x k := by
    rw [← h1.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1]; rfl
  refine ⟨⟨hf.aemeasurable, fun t => ?_⟩, ?_⟩
  · obtain ⟨C, hC, h2⟩ := N21_2FinK.known_iff.1 (hfk t)
    refine N21_2FinK.known_iff.2 ⟨C, hC, ?_⟩
    rw [hfst]
    have h3 : ∀ᵐ a ∂P.map fun x => γ x k, a ∈ Good :=
      (ae_map_iff he measurableSet_good).2 (hr.mono fun x hx => (hx.adm k).good)
    filter_upwards [h2, h3] with a h4 h5
    rw [h4, onGood_eq h5]
  · let Q : Set PlaneRay := {a | a ∈ Good ∧ f a ≤ onGood (fun e => e.exitTime (exhauster (around U z) k)) a}
    have hm : MeasurableSet Q :=
      measurableSet_good.inter (measurableSet_le hf (measurable_onGood (measurable_exitTime _)))
    have h2 : ∀ᵐ x ∂J, x.1 ∈ Q := by
      refine ae_of_ae_map measurable_fst.aemeasurable (p := fun a => a ∈ Q) ?_
      rw [hfst]
      refine (ae_map_iff he hm).2 ?_
      filter_upwards [hfe, hr] with x h3 h4
      have hG := (h4.adm k).good
      refine ⟨hG, ?_⟩
      rw [onGood_eq hG, ← h3]
      exact min_le_right _ _
    filter_upwards [h2] with x h3
    have h4 := h3.2
    rwa [onGood_eq h3.1] at h4

/-- **`OwnMean` for one ray of a proper window.** -/
theorem proper_mean [IsProbabilityMeasure P] (hp : p.good) (hD : Dom U m) (hh : AEMeasurable h P)
    (hs : RaySample (.proper U m) p P z θ h γ) (hr : ∀ᵐ x ∂P, Rg p (around U z) (γ x))
    (hT : ∀ t, Known P (observed fun x => Ray.history (around U z) (γ x) t) {x | T x ≤ t}) (k : ℕ) :
    MeanAt P p U z (θ * p.σ) h (fun x => γ x k) fun x => min (T x) (Ray.endTime (around U z) (γ x) k) := by
  obtain ⟨f, hf, hfe, hst⟩ := proper_stop hp hD hs hr hT k
  have hE := laws hp hD hs.1 (θ * p.σ)
  have h1 := stage_law hp hD hs k
  set V := around U z with hVd
  set V₀ := exhauster V k with hV₀
  set c := θ * p.σ with hc
  set m' : ℂ → ℝ := fun w => m (w + z) + c with hm'
  set J := exitJoint p m' V₀ V
  set Φ : Ω → ExitPair V := fun x => (γ x k, moveField V z c (h x)) with hΦ
  have hV : exitWindow V₀ V := (hE.ex.1 k).1
  have hJ : ExitPrescription p m' V₀ J := hE.pres _ hV
  have hprob : IsProbabilityMeasure J := hJ.1.1
  obtain ⟨N, hN, hNG⟩ := hJ.2.2 f hst
  have hrec : AEMeasurable (fun x : ExitPair V => rcdAt f x.1) J :=
    N22_1Fin.aemeasurable_record (N22_1Fin.ae_good hJ) hst.1.1
  have hrec' : AEMeasurable (fun x => rcdAt f (γ x k)) P := by
    have h2 := hrec
    rw [← h1.2] at h2
    exact h2.comp_aemeasurable h1.1
  have push : ∀ {q : ExitPair V → Prop}, (∀ᵐ x ∂J, q x) → ∀ᵐ x ∂P, q (Φ x) := fun {q} hq => by
    rw [← h1.2] at hq
    exact ae_of_ae_map h1.1 hq
  have hpast : ∀ᵐ x ∂P, N27_3K1.Past U z k f (γ x k) := by
    filter_upwards [push (N22_1Fin.ae_adm hJ), push hst.2] with x a b
    exact ⟨a.good, a.geometricTo_le b, a.trace_subset hV.1 b, hV.2.2⟩
  have pull := N27_3K1.green_pull (F := fun x : ExitPair V => rcdAt f x.1) h1.1 h1.2 hrec measurable_snd hNG
  have back := green_back (z := z) (c := c) (h := h) (K := fun x => (γ x k).trace (f (γ x k)))
    (hpast.mono fun x a => a.closed) pull
  set M : Ω → Fld U := fun x => moveField U (-z) (-c) (N (Φ x)) with hM
  have hA : ∀ᵐ x ∂P, points (offPast U z (γ x k) (min (T x) (Ray.endTime V (γ x) k))) =
      points U \ (· + z) '' (γ x k).trace (f (γ x k)) := by
    filter_upwards [hpast, hfe] with x a b
    rw [b]; exact points_off a.geo
  have hUz : ZBAdmissible U := hD.1.2
  refine meanAt_of (F₀ := fun x => rcdAt f (γ x k)) (rd₀ := id) (M := M) hrec' measurable_id back.1
    ?_ ?_ ?_ ?_
  · filter_upwards [hfe] with x a
    refine ⟨0, ?_⟩
    rw [a]
    have h2 : ((γ x k).absolute (f (γ x k))).addIndex 0 = (γ x k).absolute (f (γ x k)) := by
      unfold PlaneRay.addIndex; simp
    rw [h2]; rfl
  · filter_upwards [hpast, hfe, hA] with x a b a'
    refine ⟨N26_1Fin.adm_mono hUz (fun w hw => ?_), ?_, by rw [b]; exact a.geo, a.good⟩
    · have : w ∈ points (offPast U z (γ x k) (min (T x) (Ray.endTime V (γ x) k))) := hw
      rw [a'] at this; exact this.1
    · rw [a']
      have hKc : IsCompact ((γ x k).trace (f (γ x k))) := (N24_3Fin.hull_trace a.geo le_rfl).comp
      obtain ⟨w, hw, hwK⟩ := N24_3Fin.rest_ne hKc a.sub_V hE.data.2.2.1
      refine ⟨w + z, N25_1Fin.mem_around.1 hw, ?_⟩
      rintro ⟨v, hv, hvw⟩
      exact hwK (add_right_cancel hvw ▸ hv)
  · obtain ⟨M', hM', he⟩ := N30_2RecordedMean.exists_measurable_of_recorded (M := M) (G := _) ⟨back.1, back.2.1⟩
    have h2 := green_shift (N21_3.readSigma_le _ _) hh hM' he hM' he back
    have e1 : (fun x => M x - M x) = fun _ => 0 := funext fun x => sub_self _
    rw [e1] at h2
    exact N26_1Fin.greenGiven_congr h2 (ae_of_all _ fun _ => rfl) (hA.mono fun x hx => hx.symm)
  · filter_upwards [hpast, push hN, hfe, hA] with x a b a1 a2
    have hKc : IsCompact ((γ x k).trace (f (γ x k))) := (N24_3Fin.hull_trace a.geo le_rfl).comp
    obtain ⟨g, g1, g2, g3⟩ := ground_bank' hE.data.1.2 hE.data.2.2.2.2 hKc a.sub_V b
    rw [a2, a1]
    refine ⟨N30_2FinB1.harmonic_back ⟨g, g1, g2⟩, b.1, fun F R hR hd hi hT' hb y hy => ?_⟩
    have hT2 : ∀ w ∈ halfDisk R, F w - z ∈ points V \ (γ x k).trace (f (γ x k)) := fun w hw => by
      obtain ⟨h2, h3⟩ := hT' hw
      exact ⟨by rw [N25_1Fin.mem_around, sub_add_cancel]; exact h2, fun h => h3 ⟨_, h, sub_add_cancel _ _⟩⟩
    refine (g3 (fun w => F w - z) R (hd.sub_const z) (fun u hu v hv huv => hi hu hv (sub_left_injective huv)) hT2
      (fun t ht => ?_) y hy).congr' ?_
    · obtain ⟨v, hv, hlim⟩ := hb t ht
      exact ⟨v - z, hv, hlim.sub_const z⟩
    filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy] with w hw
    rw [hvalue_back a.closed g1 g2 (hT' hw)]
    ring

end IGBlueprint.Lib.N30_4FinOwM
