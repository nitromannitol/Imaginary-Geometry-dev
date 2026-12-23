import IGBlueprint.Lib.N47_2FinPieRun

/-!
# Node 47.2, `PieceStep`: a walk at the tip of a slit

`fol_chart`: the image under a chart. `cds_chart`: the curves of the field in the chart. `tip_fol`: the image of a walk at the tip of a
random slit follows the curves of the first field off the slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N43_1Fin (Basis ChartOk Enum pullW)

variable {ι ι' : Type} {k θ : ℝ} {s : Side} {f : SphereMap} {q₀ : Curve} {R : ι → Curve}

/-- **The image under a chart.** -/
theorem fol_chart (hg : Geo f q₀) {Y : Curve} (hY : Y.trace ⊆ closure half) (hR : ∀ i, (R i).trace ⊆ half) (h : Fol half Y.run R) :
    Fol (half \ q₀.trace) (Y.map f).run fun i => (R i).map f := by
  have hγK : ∀ t ∈ unitInterval, Y.run t ∈ closure half := fun t ht => hY ⟨t, ht, rfl⟩
  have hYc : ContinuousOn Y.run unitInterval := (N17_2Window.continuous_run Y).continuousOn
  refine fol_ofFun (hg.cont.comp hYc hγK) ?_
  refine fol_map (B := half) hg.cont subset_closure hg.inj subset_rfl hYc hγK hR (fun t ht hin => ?_) h
  rcases N7_3Fin.closed_cases (hγK t ht) with h1 | h1 | ⟨x, h1⟩
  · exact h1
  · rw [h1, hg.inf] at hin; exact absurd hin.1 pole_not_half
  · rw [h1] at hin
    by_cases hx : x = 0
    · rw [hx, N7_3Fin.realPt_zero, hg.tip] at hin
      exact absurd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hin.2
    · obtain ⟨s, hs⟩ := exists_side hx
      exact absurd hin.1 (real_off hg hs hin.2)

/-- **The curves of the field in the chart.** -/
theorem cds_chart {V : Window} {G : ℂ → ℂ} {a : ℂ → ℝ} {q : ℕ → ℂ} {e : ℕ → ℕ} {w : ι → Window × Window} {g h : HField}
    (hf : ∀ z ∈ H, f (pt z) = pt (localCoord f z))
    (C : N43_1Fin.Conf hWin V (localCoord f) G a) (hw : Basis (points hWin) w) (hV : V ≤ hWin) (he : Enum q (points V) e)
    (H : ChartOk k (θ * (Seed.flow k 0 0).σ) hWin V (localCoord f) G q e w g h)
    (p : Ix (fun n => G (q (e n))) (pullW G w (points V))) :
    (cds k θ (fun n => G (q (e n))) (pullW G w (points V)) g p).trace ⊆ half ∧
      ∃ p' : Ix q w, (cds k θ (fun n => G (q (e n))) (pullW G w (points V)) g p).map f = cds k θ q w h p' := by
  obtain ⟨⟨n, i⟩, h1⟩ := p
  have hP := hw.pair i.1
  have s2 : points (w i.1).2 ⊆ points V := subset_closure.trans i.2
  have s1 : points (w i.1).1 ⊆ points V := (subset_closure.trans hP.ins.2).trans s2
  have hPi := (C.pull_basis hw hV).pair i
  have hq : q (e n) ∈ points (w i.1).1 := by
    have h4 : G (q (e n)) ∈ points (N43_1Fin.imW G (w i.1).1) := h1
    rw [C.homeo.symm.points_imW s1] at h4
    obtain ⟨v, hv, h5⟩ := h4
    rwa [← C.gi (s1 hv) (he.mem n) h5]
  have ht : (cds k θ (fun n => G (q (e n))) (pullW G w (points V)) g ⟨(n, i), h1⟩).trace ⊆ half :=
    (H.tr n i hq).trans (image_mono hPi.sub)
  refine ⟨ht, ⟨(e n, i.1), hq⟩, ?_⟩
  refine Eq.trans ?_ (H.eq n i hq)
  refine N17_2Chart.map_congr ht ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hf z hz

variable {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **A walk at the tip of a slit.** -/
theorem tip_fol [Countable ι] (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    (hv : BoundaryPlan.valid [foreverTurn θ s]) (hI : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k [foreverTurn θ s])
    (hL : ∀ᵐ ω ∂P, Lifted k (c ω) ω)
    {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w) (m : ℕ) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → Fol (half \ (c ω).state.past.trace)
      ((runOf k [foreverTurn θ s] (c ω) m).state.past.map (c ω).state.chart).run (cds k θ q w ω) := by
  have hE := inv_live hI
  have hP := inv_path hk hv hI hG
  set Q := P.restrict {ω | (c ω).state.done = false} with hQ
  have hac : Q ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ hE
  have hN : NullMeasurableSet {ω | (c ω).state.done = false → Fol (half \ (c ω).state.past.trace)
      ((runOf k [foreverTurn θ s] (c ω) m).state.past.map (c ω).state.chart).run (cds k θ q w ω)} P := by
    have h1 : AEMeasurable (fun ω => (runOf k [foreverTurn θ s] (c ω) m).state.past.map (c ω).state.chart) Q := by
      refine aemeasurable_mapCurve ?_ (fun p hp => (hI.mo.chart p hp).mono_ac hac) (inv_mo hk hv hI hG m).past ?_
      · filter_upwards [hac.ae_le hI.same, hac.ae_le hI.sst, hlive] with ω e1 e2 e3
        rw [e1.f]
        exact (e2.conf (e1.done.symm.trans e3)).1.geo.cont
      · filter_upwards [hac.ae_le hP, hlive] with ω e1 e2 using ((e1 e2).st m).tame.sub
    have h2 := null_fol (R := fun ω => cds k θ q w ω) h1 (hI.mo.past.mono_ac hac)
      fun p => (measurable_cds (θ := θ) hk hF hw p).aemeasurable
    have h3 := (nullMeasurableSet_restrict hE).1 h2
    convert hE.compl.union h3 using 1
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
    tauto
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hN.compl ?_
  filter_upwards [inv_fiber hk.1 hI, hI.fibers, hI.same, hL, hG, CondKernelAe.ae_ae_condExpKernel (m := observed d) hP]
    with ω₀ a1 a2 a3 a4 a5 a6
  have hO : FibOK (fib P d ω₀) k b u (Φ (d ω₀)) := a2.2.2
  set S := Φ (d ω₀) with hSd
  by_cases hd : S.done = false
  swap
  · filter_upwards [a2.2.1] with ω e1 e2 using absurd (e1.done.symm.trans e2) hd
  have hd0 : (c ω₀).state.done = false := a3.done.trans hd
  obtain ⟨-, -, hm, b4⟩ := a1 hd0
  obtain ⟨hfit, hhol, hc⟩ := hO.sst.conf hd
  obtain ⟨a, l1, l2⟩ := lifted_skel hc hO.sst.cont a3 hd0 a4
  obtain ⟨hV', C⟩ := N43_1Fin.conf_of N43_1Fin.half_sc hc.hol hc.inj l1.1 l1.2
  set V := N43_1Fin.imW (localCoord S.f) hWin with hVd
  have hV : V ≤ hWin := by
    show points V ⊆ points hWin
    rw [hV']; rintro _ ⟨z, hz, rfl⟩; exact hc.maps hz
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hV hne
  set b' := (c ω₀).stepMean k with hb'
  have hbv : b'.valid := tipSteps_valid _ _
  have f1 := N43_1Fin.ae_chart hk hF C hHG hHt hHc le_rfl (N25_6Fin.mean_spec hbv).1 θ hw hV (q := q) (e := en)
  have f1' : ∀ᵐ g ∂b'.law, _ := f1
  have f2 := run_fol hk hS hF hbv hv (a5 hd0) (C.pull_dense hq hV hen) (C.pull_basis hw hV) m
  rw [← b4] at f1' f2
  filter_upwards [a2.2.1, a6, ae_of_ae_map hm.aemeasurable f1', ae_of_ae_map hm.aemeasurable f2] with ω e1 e2 g1 g2 hdω
  have hb'' : (c ω).stepMean k = b' := by
    rw [hb', stepMean_eq, stepMean_eq, e1.w, e1.l, a3.w, a3.l]; rfl
  have hrun : runOf k [foreverTurn θ s] (c ω) m = Outward.atStage k b' [foreverTurn θ s] (S.fld ω) m := by
    unfold runOf; rw [hb'', e1.h hdω]; rfl
  have hch : ChartOk k (θ * (Seed.flow k 0 0).σ) hWin V (localCoord S.f) _ q en w (S.fld ω) ω :=
    g1 hWin ω hV fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [l2 ω, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := localCoord S.f)
        (g := fun v => v) (a := fun v => -chi k * a v) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hV (C.bij.mapsTo hv)) (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const ω
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) ω)
  have hsub : (runOf k [foreverTurn θ s] (c ω) m).state.past.trace ⊆ closure half := ((e2 hdω).st m).tame.sub
  have hcd := cds_chart (fun z hz => (hfit.geo.pt_coord hz).2) C hw hV hen hch
  rw [hrun] at hsub ⊢
  rw [e1.q, e1.f]
  refine fol_prefix (fun p => ?_) (fol_chart hfit.geo hsub (fun p => (hcd p).1) g2)
  obtain ⟨p', hp'⟩ := (hcd p).2
  exact ⟨p', by rw [hp']; exact N43_1Fin.prefix_refl _⟩

end IGBlueprint.Lib.N47_2Fin.Pie
