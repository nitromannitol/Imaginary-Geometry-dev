import IGBlueprint.Lib.N11_4RgdScl
import IGBlueprint.Lib.N11_4RgdInn
import IGBlueprint.Lib.N11_4PokSlit
import IGBlueprint.Lib.N11_4Rdm2Msr
import IGBlueprint.Lib.N11_4Rdm2Okp

/-! # Node 11.4: almost every arc of the middle has a path back

`arc_gate`: for a good legal chord to infinity almost every arc of the middle, cut at the first hit of the gate `v` of the top box, has the chosen path back, and it is
simple. The arcs are an analytic set, so the event that there is one can be used for almost every chord. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N11_4Gate (gateBack gate_inner gate_markov_stage)

variable {J₀ J₁ : Junction} {k D₀ D₁ : ℝ}

/-- The curves which begin with a curve of an analytic set are an analytic set. -/
theorem ana_prefix {A : Set Curve} (hA : Ana A) : Ana {c : Curve | ∃ m, m ∈ A ∧ m.Prefix c} := by
  have h := ((hA.preimage meas_cutAt).inter (measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).ana).proj
  refine (congrArg Ana (Set.ext fun c => ?_)).mp h
  constructor
  · rintro ⟨t, h1, h2⟩; exact ⟨_, h1, t, h2, rfl⟩
  · rintro ⟨_, h1, t, h2, rfl⟩; exact ⟨t, h1, h2⟩

/-- **Almost every arc has a simple path back.** -/
theorem arc_gate (hk : ordinary k) (hE : J₁.OK) {x : MidChord} (hx : x.D₁ = D₁) (hd : x.d.good) (hl : x.d.w.legal) (hgo : x.d.goal = pole)
    (hA : Ana {m | x.Arc J₀ J₁ .redraw m}) :
    ∀ᵐ m ∂((x.d.law k).restrict {c | ∃ m, x.Arc J₀ J₁ .redraw m ∧ m.Prefix c}).map (arm J₁ D₁), x.Arc J₀ J₁ .redraw m ∧
      Back (zoomData J₁.e (h₁ J₁ D₁) x.d) (zoomEnd J₁.e (h₁ J₁ D₁) m)
        (gateBack k (zoomData J₁.e (h₁ J₁ D₁) x.d) (box₁ J₁).box.v (zoomEnd J₁.e (h₁ J₁ D₁) m)) := by
  subst hx
  set S : Set Curve := {c | ∃ m, x.Arc J₀ J₁ .redraw m ∧ m.Prefix c} with hS
  set g := zoomData J₁.e (h₁ J₁ x.D₁) x.d with hg
  set v := (box₁ J₁).box.v with hv
  set z : Curve → Curve := fun c => zoomEnd J₁.e (h₁ J₁ x.D₁) c with hz
  have hbox : (box₁ J₁).box.valid := (N11_4Rdj.box_ok hE).1
  have hvc : IsClosed v := N11_3Fin.v_closed hbox
  have hvh : v ⊆ half := (image_mono fun _ h => h.1 : v ⊆ (box₁ J₁).box.area).trans hbox.2.2
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  have hfin : IsFiniteMeasure (x.d.law k) := by
    show IsFiniteMeasure ((chordal k x.d.w).map _)
    infer_instance
  by_cases hla : g.launch ∈ v
  · -- no arc starts in the gate
    have hem : S = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro c ⟨m, hm, -⟩
      have e0 : (z m).start = g.launch := by
        show (m.map _).start = _
        rw [N62_6Fin.start_map' (cont_zoom _ _).continuousOn, hm.start]
        rfl
      have h1 : (z m).start = (z m).finish := hm.first ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by rw [e0]; exact hla⟩
      have h2 : (z m).Simple := simple_zoom _ _ hm.simple
      exact zero_ne_one (h2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
    rw [hem, Measure.restrict_empty, Measure.map_zero]
    exact ae_zero.symm ▸ eventually_bot
  have gg : g.good := good_zoom hd _ _
  have ggo : g.goal = pole := by
    show dilation _ x.d.goal = pole
    rw [hgo]; rfl
  have ggv : g.goal ∉ v := fun h => N1_1.pole_not_mem_half (hvh (ggo ▸ h))
  have mth : Measurable fun c : Curve => c.through v := N37_3.measurable_through hvc
  have mz : Measurable z := meas_zoom _ _
  obtain ⟨L, -, -, hae⟩ := gate_markov_stage k hk g gg gg.1 v hvc hvh hla ggv
  have hT : MeasurableSet {c : Curve | (c.through v).finish ∈ v ∧ c.through v ≠ c} :=
    (N11_3Fin.meas_finish (A := v) hvc |>.preimage mth).inter (measurableSet_eq_fun mth measurable_id).compl
  -- the facts at the gate, for the chord
  have h1 : ∀ᵐ c ∂g.law k, ((c.through v).finish ∈ v ∧ c.through v ≠ c) → Back g (c.through v) (gateBack k g v (c.through v)) := by
    refine (ae_restrict_iff' hT).1 ?_
    filter_upwards [ae_of_ae_map mth.aemeasurable hae, ae_of_ae_map mth.aemeasurable (gate_inner hk gg hvc hla)] with c hc hi
    exact ⟨hc.2.1, hi.1, hc.2.2.2, hc.2.2.1, hc.1.2.1⟩
  have h2 := h1.and (N11_3Fin.ae_ends hk gg (show g.w.legal from hl))
  rw [zoom_law' hk hd J₁.e (h₁ J₁ x.D₁)] at h2
  have h3 := ae_of_ae_map mz.aemeasurable h2
  refine AeFactor.ae_map_of_ae (N11_4Rdj.meas_arm hE) ((ae_restrict_iff'₀ (ana_null (ana_prefix hA) _)).2 ?_)
  filter_upwards [h3] with c hc
  rintro ⟨m, hm, hpre⟩
  have eth : (z c).through v = z m := through_eq_of_first (prefix_zoom _ _ hpre) (simple_zoom _ _ hm.simple) hvc hm.finish hm.first
  have em : arm J₁ x.D₁ c = m := by
    show zoomEnd _ _ ((z c).through v) = m
    rw [eth]
    exact zoom_cancel_neg _ _ _
  have hne : (z c).through v ≠ z c := fun e => ggv (by
    rw [← hc.2.2, ← e, eth]
    exact hm.finish)
  have := hc.1 ⟨by rw [eth]; exact hm.finish, hne⟩
  rw [em]
  rw [eth] at this
  exact ⟨hm, this⟩

/-- The word after a departure is legal. -/
theorem dep_legal {d₀ d : ChordData} {u : Curve} (hl : d₀.w.legal) (h : Departed J₀ d₀ D₀ u d) : d.w.legal := by
  obtain ⟨-, -, -, -, -, c, t, hc, hm, -, -, hde, -, -⟩ := h
  rw [hde]
  exact N11_4Pok.legal_after hl hc hm t

end IGBlueprint.Lib.N11_4Rgd
