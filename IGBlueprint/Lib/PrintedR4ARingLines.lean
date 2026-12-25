import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.Lib.RingStrandsDef
import IGBlueprint.Lib.PrintedR4ARingRead
import IGBlueprint.Lib.PrintedR4ATransfer
import IGBlueprint.Lib.PrintedR4ALawWindow
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N31_3FinDiscs
import IGBlueprint.Lib.N31_8FinRules
import IGBlueprint.Lib.N31_9FinRef

/-! # Lines of a disc as functions of the field, with a bounded number of ring crossings -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd)

/-- **The ring half.** Lines from the dyadic seeds of a disc, as functions of the field on a larger disc, which are the
lines of every coupling up to the exit from the small disc, and whose ring crossings are bounded for the sheet field. -/
theorem ring_lines (hT : IGBlueprint.Lib.RingStrands.CrossRing) (k α β θ : ℝ) (z : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (o : ℂ) (ρ ρ' ρ'' : ℝ) (h0 : 0 < ρ) (h1 : ρ < ρ') (h2 : ρ' < ρ'') (ho : ρ'' < ‖o‖)
    (hU : closedBall o ρ'' ⊆ points (around hWin z)) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∃ (w : ℕ → ℂ) (G : ℕ → Fld (ballWin o ρ') → ℝ → ℂ),
      (∀ i, w i ∈ points (ballWin o ρ)) ∧ dyadicSeeds (ballWin o ρ) ⊆ range w ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → Fld (ballWin o ρ'')) (γ : Ω → ℕ → Ray),
        SameField (.proper (ballWin o ρ'') 0) k P w (fun _ => θ) h γ) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld (ballWin o ρ'')) (γ : Ω → ℕ → Ray),
        SameField (.proper (ballWin o ρ'') 0) k P w (fun _ => θ) h γ →
        ∀ᵐ x ∂P, ∀ i, IGBlueprint.Lib.RingStrands.SameTo (G i (restrictField (ballWin o ρ') (h x)))
          (Ray.atPoint (ballWin o ρ'') (w i) (γ x i)) (points (ballWin o ρ))) ∧
      ∀ l : Sheet, l.z = 0 → l.«over» (ballWin o ρ') → ∀ᵐ g ∂moved.law,
        ∀ (c : ℂ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → closedBall c r₂ ⊆ points (ballWin o ρ) →
          IGBlueprint.Lib.RingStrands.RingBound (ballWin o ρ) w
            (fun i => G i (l.field (ballWin o ρ') (Seed.flow k α β) g)) c r₁ r₂ := by
  intro moved
  obtain ⟨ρm, hm1, hm2⟩ : ∃ ρm, ρ < ρm ∧ ρm < ρ' := exists_between h1
  have hD := N28_2Fin.disc_facts (q := o) h0
  have hD' := N28_2Fin.disc_facts (q := o) (h0.trans h1)
  have hD'' := N28_2Fin.disc_facts (q := o) ((h0.trans h1).trans h2)
  have hDm := N28_2Fin.disc_facts (q := o) (h0.trans hm1)
  have hmD' : ballWin o ρm ≤ ballWin o ρ' := subset_closure.trans (N28_2Fin.inside_disc hm2).2
  have hD'D'' : ballWin o ρ' ≤ ballWin o ρ'' := subset_closure.trans (N28_2Fin.inside_disc h2).2
  have hcount : ∀ U : Window, (dyadicSeeds U).Countable := fun U =>
    N31_8Fin.dyadic_countable.mono (show dyadicSeeds U ⊆ dyadicSeeds ⊤ from fun _ hz => ⟨trivial, hz.2⟩)
  have hne : ∀ U : Window, (points U).Nonempty → (dyadicSeeds U).Nonempty := fun U hU =>
    closure_nonempty_iff.1 (hU.mono (N31_3Fin.dyadic_dense U))
  obtain ⟨w, hw⟩ := (hcount (ballWin o ρ)).exists_eq_range (hne _ hD.1.1)
  have hwS : ∀ i, w i ∈ dyadicSeeds (ballWin o ρ) := fun i => hw ▸ mem_range_self i
  have hwD : ∀ i, w i ∈ points (ballWin o ρ) := fun i => (hwS i).1
  have hwB : ∀ i, w i ∈ ball o ρ := fun i => by rw [← points_disc]; exact hwD i
  choose T hTm hTr using fun i => ray_read_disc hk θ hm1 (hwB i)
  refine ⟨w, fun i f t => (T i (restrictField (ballWin o ρm) f)).η t + w i, hwD, hw.le, ?_, ?_, ?_⟩
  · have harm : Harmonic (points (ballWin o ρ'')) (fun _ => (0 : ℝ)) := fun _ _ =>
      InnerProductSpace.harmonicAt_const 0
    have hfit : (Background.proper (ballWin o ρ'') 0).fits (sd k) :=
      ⟨.inl ⟨hD''.1, hD''.2.1, harm, rfl⟩, hD''.2.2, fun h => absurd h hD''.2.1⟩
    have hww : ∀ j, w j ∈ points (ballWin o ρ'') := fun j => by
      rw [points_disc]; exact ball_subset_ball (h1.trans h2).le (hwB j)
    obtain ⟨Gr, H⟩ := N31_9Fin.exists_ref (U := ballWin o ρ'') (m := 0) ⟨hD''.1, hD''.2.1, hD''.2.2, harm⟩ hk hfit θ hww
    exact ⟨Fld (ballWin o ρ''), inferInstance, LQGMetric.standardBorelSpace_distOn _, gffLaw (ballWin o ρ'') 0,
      H.prob, id, fun f j => Gr j f, H.same⟩
  · intro Ω _ P h γ hs
    obtain ⟨-, hfit, -, -, hs⟩ := hs
    have e : ∀ x, restrictField (ballWin o ρm) (restrictField (ballWin o ρ') (h x)) =
        restrictField (ballWin o ρm) (h x) := fun x => N28_2Fin.restrict_restrict hmD' hD'D'' (h x)
    have hall := ae_all_iff.2 fun i => hTr i (P := P) (b := .proper (ballWin o ρ'') 0) (h := h)
      (γ := fun x => γ x i) hfit hD''.2.1 (hs i) (N28_2Fin.inside_disc (hm2.trans h2))
    filter_upwards [hall] with x hx i
    obtain ⟨τ, hE, ha⟩ := hx i
    rw [e, points_disc]
    refine ⟨τ, τ, hE, ⟨?_, fun r hr => ?_⟩, OrderIso.refl _, fun r => ha r.1 r.2⟩
    · exact (congrArg (fun y => y ∉ ball o ρ) (ha τ le_rfl)).mpr hE.1
    · exact (congrArg (fun y => y ∈ ball o ρ) (ha r hr.le)).mpr (hE.2 r hr)
  · intro l hl0 hl
    have harm : Harmonic (points (ballWin o ρ')) (fun _ => (0 : ℝ)) := fun _ _ =>
      InnerProductSpace.harmonicAt_const 0
    have hfit : (Background.proper (ballWin o ρ') 0).fits (sd k) :=
      ⟨.inl ⟨hD'.1, hD'.2.1, harm, rfl⟩, hD'.2.2, fun h => absurd h hD'.2.1⟩
    obtain ⟨u, hu⟩ := (hcount (ballWin o ρ')).exists_eq_range (hne _ hD'.1.1)
    have huD : ∀ j, u j ∈ points (ballWin o ρ') := fun j =>
      (show u j ∈ dyadicSeeds (ballWin o ρ') from hu ▸ mem_range_self j).1
    obtain ⟨Gr, H⟩ := N31_9Fin.exists_ref (U := ballWin o ρ') (m := 0) ⟨hD'.1, hD'.2.1, hD'.2.2, harm⟩ hk hfit θ huD
    have hsub : ∀ i, ∃ j, u j = w i := fun i => by
      have h3 : w i ∈ dyadicSeeds (ballWin o ρ') :=
        ⟨by rw [points_disc]; exact ball_subset_ball h1.le (hwB i), (hwS i).2⟩
      rw [hu] at h3
      exact h3
    choose e he using hsub
    have hC := hT k θ (gffLaw (ballWin o ρ') 0) (.proper (ballWin o ρ') 0) u id (fun f j => Gr j f) H.same hu.le
    have hA := ae_all_iff.2 fun i => hTr i (P := gffLaw (ballWin o ρ') 0) (b := .proper (ballWin o ρ') 0)
      (h := id) (γ := fun f => Gr (e i) f) H.fit hD'.2.1 (he i ▸ H.smp (e i)) (N28_2Fin.inside_disc hm2)
    set Q : Fld (ballWin o ρm) → Prop := fun a => ∀ (c : ℂ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ →
      closedBall c r₂ ⊆ points (ballWin o ρ) →
        IGBlueprint.Lib.RingStrands.RingBound (ballWin o ρ) w (fun i t => (T i a).η t + w i) c r₁ r₂ with hQ
    have href : ∀ᵐ f ∂gffLaw (ballWin o ρ') 0, Q (restrictField (ballWin o ρm) f) := by
      filter_upwards [hC, hA] with f hf ha c r₁ r₂ hr1 hr2 hcl
      have hDD' : points (ballWin o ρ) ⊆ points (ballWin o ρ') := subset_closure.trans (N28_2Fin.inside_disc h1).2
      obtain ⟨N, hN⟩ := ringBound_mono hDD' (hf c r₁ r₂ hr1 hr2 (hcl.trans hDD'))
      refine ⟨N, fun n σ hσ hsh => hN n σ (fun q => ?_) hsh⟩
      obtain ⟨g1, g2, g3, g4⟩ := hσ q
      refine ⟨g1, g2, g3, fun t ht => ?_⟩
      obtain ⟨a, b', ha1, hb1, o', s, hgd, i, hi, S, hS, τ, hF, hτ⟩ := g4 t ht
      obtain ⟨τD, hED, hag⟩ := ha i
      have hin : ball o' (4 * s) ⊆ ball o ρ := by
        have h6 := hgd.2.2.2.2
        rw [points_disc, points_disc] at h6
        exact (ball_subset_ball (by linarith [hgd.2.2.1])).trans (subset_closure.trans h6)
      have hSD : S ≤ τD := le_of_not_gt fun hlt => hED.1 (hin (hS.2 τD hlt))
      have ag : ∀ r ≤ S, Ray.atPoint (ballWin o ρ') (u (e i)) (Gr (e i) f) r =
          (T i (restrictField (ballWin o ρm) f)).η r + w i := fun r hr => by
        rw [he]; exact hag r (hr.trans hSD)
      refine ⟨a, b', ha1, hb1, o', s, hgd, e i, by rw [he]; exact hi, S,
        ⟨(congrArg (fun y => y ∉ ball o' (4 * s)) (ag S le_rfl)).mpr hS.1,
          fun r hr => (congrArg (fun y => y ∈ ball o' (4 * s)) (ag r hr.le)).mpr (hS.2 r hr)⟩, τ,
        ⟨hF.cont, hF.mono, fun r hr => (ag (τ r) (hτ r hr).le).trans (hF.pos r hr)⟩, hτ⟩
    have hc : insideCompactly (ballWin o ρ') (around hWin z) := by
      refine ⟨(N28_2Fin.inside_disc h2).1, ?_⟩
      rw [points_disc]
      exact closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall h2.le).trans hU)
    have h00 : (0 : ℂ) ∉ closure (points (ballWin o ρ')) := fun hh => by
      rw [points_disc] at hh
      have := mem_closedBall.1 (closure_ball_subset_closedBall hh)
      rw [dist_zero_left] at this
      linarith
    have hac := sheet_field_ac k α β z hk hα hz b hb (ballWin o ρm) (ballWin o ρ') hDm.2.2 hD'.2.2
      (N28_2Fin.inside_disc hm2) hc h00 l hl0 hl
    have hlaw : (Background.proper (ballWin o ρ') 0).law = gffLaw (ballWin o ρ') 0 := ite_eq_right hD'.2.1
    rw [hlaw] at hac
    have hD'U : ballWin o ρ' ≤ around hWin z := subset_closure.trans hc.2
    have hmeas : Measurable fun g : Fld (around hWin z) => l.field (ballWin o ρm) (Seed.flow k α β) g :=
      (N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField (hmD'.trans hD'U))
    have := H.prob
    have i1 : StandardBorelSpace (Fld (ballWin o ρ')) := LQGMetric.standardBorelSpace_distOn _
    have i2 : StandardBorelSpace (Fld (ballWin o ρm)) := LQGMetric.standardBorelSpace_distOn _
    have hres : Measurable fun f : Fld (ballWin o ρ') => restrictField (ballWin o ρm) f :=
      N25_2.measurable_restrictField hmD'
    have hφ : Measurable fun f : Fld (ballWin o ρ') => (restrictField (ballWin o ρm) f, f) :=
      hres.prodMk measurable_id
    have hprob : IsProbabilityMeasure moved.law := by
      obtain ⟨hHG, hHt, hHc, -⟩ := Lib.N43_1Fin.half_greenian
      have hbv : (Background.proper hWin (mirrorMean b α β z)).valid :=
        Or.inl ⟨hHG, hHt, harmonic_mirrorMean hb α β hz, rfl⟩
      obtain ⟨g1, -, -, g4, g5⟩ := Lib.N25_1.properData_around hbv hHc hHt (show z ∈ points hWin from hz) 0
      simp only [add_zero] at g5
      have hmc : ContinuousOn (fun w => mirrorMean b α β z (w + z)) (points (around hWin z)) := fun w hw =>
        (g5 w hw).1.continuousAt.continuousWithinAt
      have e : (moved.law : Measure (Fld (around hWin z))) =
          gffLaw (around hWin z) (fun w => mirrorMean b α β z (w + z)) := ite_eq_right g4
      rw [e]
      exact (N25_2.gff_gffLaw g1.2 (hmc.locallyIntegrableOn (around hWin z).isOpen.measurableSet)).1
    have key := ae_exists_of_coupling moved.law
      ((gffLaw (ballWin o ρ') 0).map fun f => (restrictField (ballWin o ρm) f, f))
      (fun g => l.field (ballWin o ρm) (Seed.flow k α β) g) hmeas.aemeasurable
      (by rw [Measure.fst_map_prodMk]; all_goals first | exact hac | exact hres | exact measurable_id)
      (fun a f => restrictField (ballWin o ρm) f = a ∧ Q a) (by
        obtain ⟨M, hsubM, hM, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 href)
        have hB : MeasurableSet {p : Fld (ballWin o ρm) × Fld (ballWin o ρ') |
            restrictField (ballWin o ρm) p.2 = p.1} :=
          measurableSet_eq_fun (hres.comp measurable_snd) measurable_fst
        have hS := (ae_map_iff hφ.aemeasurable (hB.inter (hM.compl.preimage measurable_snd))).2
          (by
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 hM0] with f hf
            exact ⟨rfl, hf⟩)
        filter_upwards [hS] with p hp
        refine ⟨hp.1, by_contra fun hn => hp.2 (hsubM ?_)⟩
        show ¬ Q (restrictField (ballWin o ρm) p.2)
        rwa [hp.1])
    filter_upwards [key] with g ⟨f, hf1, hf2⟩ c r₁ r₂ hr1 hr2 hcl
    have er : restrictField (ballWin o ρm) (l.field (ballWin o ρ') (Seed.flow k α β) g) =
        l.field (ballWin o ρm) (Seed.flow k α β) g := N28_2Fin.restrict_field hmD' hD'U hl (Seed.flow k α β) g
    show IGBlueprint.Lib.RingStrands.RingBound (ballWin o ρ) w
      (fun i t => (T i (restrictField (ballWin o ρm) (l.field (ballWin o ρ') (Seed.flow k α β) g))).η t + w i) c r₁ r₂
    rw [er]
    exact hf2 c r₁ r₂ hr1 hr2 hcl

end IGBlueprint.PrintedIV.R4A
