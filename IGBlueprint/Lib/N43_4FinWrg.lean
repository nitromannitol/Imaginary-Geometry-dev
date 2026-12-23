import IGBlueprint.Lib.N43_3FinPos
import IGBlueprint.Lib.N43_4FinSlt
import IGBlueprint.Lib.N43_4FinGlu
import IGBlueprint.Lib.N43_4FinArc

/-!
# Node 43.4: the whole arc of the positive colour after a wrong landing

`ae_reach`: the chord in the slit reaches the matching interval (as in `positiveStep` of 43.3). `wrong_pieces`: the compact pieces of the two
arcs together are pieces of the rays of a dense list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR decR_encR)
open IGBlueprint.Lib.N43_1Fin (given_all)

variable {K : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ}

/-- **The chord in the slit reaches the matching interval.** -/
theorem ae_reach (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (extra : Finset ℝ) :
    ∀ᵐ h ∂wr K w z, Known (inp K w z h) ∧ ∃ t S, Reaches ((inp K w z h).slit.stage (inp K w z h))
      ((inp K w z h).slit.M (inp K w z h).slit.other) (inp K w z h).slit.q S t := by
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 hb
  have hE := null_wrong hK w hz
  obtain ⟨W, T, hG, hWT⟩ := hR K w z hK hw hz
  have hArc := (ae_restrict_iff'₀ hE).2 ((Rst.ae_arc (vertexStep R) hK hw hz).mono fun h hh => hh.2)
  have hWr := ae_restrict_mem₀ hE
  have hoff := ae_restrict_of_ae (s := {h | Wrong (inp K w z h)}) (ae_off R hK hw hz extra)
  have hfst := (aem_initial (w := w) hK hz .left).mono_measure (Measure.restrict_le_self (s := {h | Wrong (inp K w z h)}))
  have hgood := ae_restrict_of_ae (s := {h | Wrong (inp K w z h)})
    ((N43_2Fin.ae_rg_half (θ := Side.θ .left) hk.1 hb hz).mono fun h hh => decR_encR fun n => (hh.adm n).good)
  have hsl : ∀ᵐ h ∂(w.unsigned K).law.restrict {h | Wrong (inp K w z h)}, (inp K w z h).slit.valid (inp K w z h) :=
    hArc.mono fun h hh => Classical.epsilon_spec (slitStep _ hh)
  have key : ∀ (a : HField → ArmInput), (∀ h, a h = inp K w z h) → ∀ Q : Measure HField,
      Q = (w.unsigned K).law.restrict {h | Wrong (inp K w z h)} → ∀ᵐ h ∂Q, Known (a h) ∧ ∃ t S, Reaches ((a h).slit.stage (a h)) ((a h).slit.M (a h).slit.other) (a h).slit.q S t := by
    intro a ha Q hQ
    have hfin : IsFiniteMeasure Q := by rw [hQ]; infer_instance
    have e1 : ∀ h, (a h).K = K := fun h => by rw [ha]; rfl
    have e2 : ∀ h, (a h).w = w := fun h => by rw [ha]; rfl
    have e3 : ∀ h, (a h).z = z := fun h => by rw [ha]; rfl
    have ek : ∀ h, (a h).k = dual K := fun h => by show dual (a h).K = _; rw [e1]
    have hArc' : ∀ᵐ h ∂Q, Arc (a h) := by rw [hQ]; exact hArc.mono fun h hh => by rw [ha]; exact hh
    have hsl' : ∀ᵐ h ∂Q, (a h).slit.valid (a h) := by rw [hQ]; exact hsl.mono fun h hh => by rw [ha]; exact hh
    have hfst' : AEMeasurable (fun h => (a h).first) Q := by
      rw [hQ]; exact hfst.congr (ae_of_all _ fun h => by show _ = (a h).first; rw [ha]; rfl)
    have hoff' : ∀ᵐ h ∂Q, (a h).x ∉ extra := by
      rw [hQ]; filter_upwards [hoff, hArc] with h h1 h2; rw [ha]; exact h1 h2
    have hneg : ∀ᵐ h ∂Q, (a h).w.cum .right (a h).x < 0 := by
      rw [hQ]; exact hWr.mono fun h hh => by rw [ha]; exact hh.2
    have hch : ∀ᵐ h ∂Q, ((a h).slit.steps (a h)).valid ∧ ((a h).slit.word (a h)).ready ∧
        ∀ᵐ y ∂stageLaw (dual K) ((a h).slit.word (a h)), ∃ t,
          Reaches y ((a h).slit.M (a h).slit.other) (a h).slit.q (joinSet (a h).slit w extra) t := by
      filter_upwards [hArc', hsl', hneg] with h h1 h2 h3
      have h4 := chordStep (a h) (a h).slit (joinSet (a h).slit w extra) (by rw [e1]; exact hK) (by rw [e1, e2]; exact hw) h1 h2 h3
      rw [ek] at h4; exact h4
    have hr := ae_reach_slit (Q := Q) (a := a) (l := fun h => (a h).slit) (extra := extra) (R := halfRay (dual K) (Side.θ .left) (w.unsigned K) z) (W := W) (T := T) hk.1 ek e1 e2 e3
      (by rw [hQ, funext ha]; exact hG)
      (by rw [hQ]; exact hWT.mono fun h hh => by rw [ha]; exact hh)
      (by rw [hQ]; exact hgood) hfst' (by filter_upwards [hArc', hsl'] with h h1 h2 using ⟨h1, h2⟩) hoff' hch
    filter_upwards [hr, hArc', hsl', hoff', hch] with h ⟨t, h1⟩ h2 h3 h4 h5
    exact ⟨⟨h2, h3, h5.1, h5.2.1⟩, t, _, h1⟩
  exact key _ (fun _ => rfl) _ rfl

/-- The curve of the positive colour after a wrong landing. -/
def two (a : ArmInput) : Curve := a.first.join (a.slit.tail a)

theorem aem_two (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    AEMeasurable (fun h => two (inp K w z h)) (wr K w z) := by
  have hE := null_wrong hK w hz
  have hP := positiveStep R hR
  obtain ⟨W, Y, c, -, -, hc, h1⟩ := secondMeas (vertexStep R) hP hR K w z hK hw hz
  have h2 : AEMeasurable (fun h => (inp K w z h).first) (wr K w z) := (aem_initial hK hz .left).mono_measure Measure.restrict_le_self
  refine (N1_1J.measurable_joinC.comp_aemeasurable (h2.prodMk hc.aemeasurable)).congr ?_
  filter_upwards [(ae_restrict_iff'₀ hE).2 h1, (ae_restrict_iff'₀ hE).2 (hP K w z ∅ hK hw hz)] with h h3 h4
  show N1_1J.joinC ((inp K w z h).first, c h) = _
  rw [← h3.2.2, N1_1J.joinC_eq_join h4.start.symm]; rfl

/-- **The pieces of the whole arc after a wrong landing.** -/
theorem wrong_pieces (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hd : denseList hWin d) :
    ∀ᵐ h ∂(w.unsigned K).law, Wrong (inp K w z h) →
      Pieces (two (inp K w z h)) d fun i => halfPath (dual K) pang (w.unsigned K) (d i) h := by
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hE := null_wrong hK w hz
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 hb
  have hfin : IsFiniteMeasure (wr K w z) := by unfold wr; infer_instance
  have hac : wr K w z ≪ (w.unsigned K).law := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hre := ae_reach R hR hK hw hz ∅
  obtain ⟨Q, hQ, h1, h2⟩ := slit_pieces hR hK hw hz hd (hre.mono fun _ h => h.1)
  have hsec : ∀ᵐ h ∂wr K w z, Second (inp K w z h) ∅ := (ae_restrict_iff'₀ hE).2 (positiveStep R hR K w z ∅ hK hw hz)
  have hray : ∀ᵐ h ∂(w.unsigned K).law, ∀ i, (halfPath (dual K) pang (w.unsigned K) (d i) h).Simple ∧
      (halfPath (dual K) pang (w.unsigned K) (d i) h).start = pt (d i) := ae_all_iff.2 fun i =>
    (rayStep _ pang _ (d i) hk.1.1 hk.2 hb (hdH i)).mono fun h hh => ⟨hh.1, hh.2.1⟩
  have hpre : ∀ᵐ h ∂(w.unsigned K).law, ∀ i n, (geometries hWin d (fun i => halfRay (dual K) pang (w.unsigned K) (d i) h) i n).Prefix
      (halfPath (dual K) pang (w.unsigned K) (d i) h) := ae_all_iff.2 fun i =>
    (ae_rep (θ := pang) hk.1 (by linarith [hk.2]) hb (hdH i)).mono fun h hh => hh.2
  -- the rational form, on the fibres
  have key : ∀ᵐ h ∂wr K w z, PiecesQ d (two (inp K w z h)) fun i => halfPath (dual K) pang (w.unsigned K) (d i) h := by
    refine ae_back hQ ?_ ?_
    · have hm : AEMeasurable (fun h => (two (inp K w z h), fun i => halfPath (dual K) pang (w.unsigned K) (d i) h)) (wr K w z) :=
        (aem_two R hR hK hw hz).prodMk (aemeasurable_pi_iff.2 fun i => (aem_initial (w := w) hK (hdH i) .left).mono_measure Measure.restrict_le_self)
      exact hm.nullMeasurableSet_preimage (measurable_piecesQ d)
    · have g0 := h2 (fun a => a.generated ∧ InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) fun v hv => by
        filter_upwards [N42_1Fin.ae_inj hk.1 hv, N7_2Fin.ae_facts ⟨hk.1.1, hk.1.2.le⟩ hv] with a a1 a2
        exact ⟨a2.2.1, a1.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le⟩
      filter_upwards [h1, g0, given_all hQ hre, given_all hQ hsec, given_all hQ (hac hray), given_all hQ (hac hpre),
        given_all hQ (hac (first_pieces (θ := pang) hk.1 hk.2 hb hz hd))] with s f1 f2 f3 f4 f5 f6 f7
      filter_upwards [f1, f2, f3, f4, f5, f6, f7] with h a1 a2 ⟨a3, t, S, hS⟩ a4 a5 a6 a7
      obtain ⟨φ, hφ, hφin⟩ := tail_timed a3.1 a3.2.1 hS
      have hAr := a3.1
      have hst : (inp K w z h).first.start ≠ (inp K w z h).first.finish := fun e =>
        absurd (hAr.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e) zero_ne_one
      have hen : ((inp K w z h).slit.tail (inp K w z h)).start ≠ ((inp K w z h).slit.tail (inp K w z h)).finish := fun e => by
        rw [a4.start, a4.finish, hAr.finish] at e
        have e' : ((inp K w z h).x : ℂ) = _ := OnePoint.coe_injective e
        have := hAr.pos
        rw [Complex.ofReal_inj.1 e'] at this
        exact lt_asymm this a4.shore
      have hts : ((inp K w z h).slit.tail (inp K w z h)).Simple := simple_right a4.start.symm hst hen a4.simple
      have hP2 : Pieces ((inp K w z h).slit.tail (inp K w z h)) d fun i => halfPath (dual K) pang (w.unsigned K) (d i) h :=
        fun r u v hr hru huv hv hin O hO => hφ.pieces a2.1 a2.2 (chart_cont a3.2.1) (chart_inj hAr a3.2.1) (fun t _ => hφin t)
          a6 (fun i => (a5 i).2) a1 hr hru huv hv hin hO
      have hx : (inp K w z h).first.finish ∉ half := by rw [hAr.finish]; exact real_not_half _
      exact (join_pieces a4.start.symm hst hen a4.simple hAr.simple hts hx a7 hP2).rat a4.simple fun i => (a5 i).1
  refine (ae_restrict_iff'₀ hE).1 ?_
  filter_upwards [key, hsec, hac hray] with h a1 a2 a3
  exact a1.pieces a2.simple fun i => (a3 i).1

end IGBlueprint.Lib.N43_4Fin
