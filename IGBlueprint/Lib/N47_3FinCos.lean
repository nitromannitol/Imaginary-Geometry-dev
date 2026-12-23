import IGBlueprint.Lib.N47_3FinCod

/-!
# Node 47.3: the strands of a program at the tip of a slit follow the rays of the field

`slit_fol`: the image of a piece of a strand under the chart of the slit follows, off the slit, the curves which are read from the first field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N43_1Fin (Basis ChartOk Enum pullW)

variable {ι : Type} {k : ℝ} {V : BoundaryPlan} {i : BoundaryTurn} {T : ℝ≥0}

theorem act_pre {l : WordLog} {x : Outward} (h : Act k V i T (pre l x)) : Act k (after V l) (shiftT l i) T x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, by rw [after_get, show V[x.index]? = some i from h2]; rfl, h3, h4⟩

variable {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- The piece in the chart of the slit. -/
def far (k : ℝ) (V : BoundaryPlan) (i : BoundaryTurn) (T : ℝ≥0) (m : ℕ) (c : Outward) : Curve :=
  (piece k i T (runL k V c m)).map c.state.chart

theorem piece_sub {v : BoundaryPlan} {b' : Steps} {x : Outward} (h : St k b' v x) (hg : N42_1Fin.Launch k v x) (hA : Act k v i T x) :
    (piece k i T x).trace ⊆ closure half := by
  obtain ⟨hd, hidx, hr, hl⟩ := hA
  have hs := (hg i hidx ⟨hd, hr⟩).ok
  have hgeo := (h.live hd).1.geo
  have hseg : ((x.state.strand k i.θ).segment T).trace ⊆ closure half := by
    rintro p hp
    obtain ⟨r, hr, rfl⟩ := segment_pt hs.reg T hp
    exact N40_1Fin.pt_half hs.reg ((ENNReal.coe_le_coe.2 hr).trans hl)
  unfold piece
  rw [(N7_3Fin.map_facts hseg hgeo.cont).2.2]
  rintro _ ⟨p, hp, rfl⟩
  exact hgeo.maps (hseg hp)

/-- The conclusion for one piece is a measurable event. -/
theorem far_null [Countable ι] (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) (hv : V.valid) (hI : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k V)
    {q : ℕ → ℂ} {w : ι → Window × Window} (hw : Basis (points hWin) w) (m : ℕ) :
    NullMeasurableSet {ω | (c ω).state.done = false → Act k V i T (runL k V (c ω) m) →
      Fol (half \ (c ω).state.past.trace) (far k V i T m (c ω)).run (cds k i.θ q w ω)} P := by
  have hE := inv_live hI
  have hP := inv_pathL hk hv hI hG
  obtain ⟨hmo, -⟩ := inv_runL hk hv hI hG m
  set Q := P.restrict {ω | (c ω).state.done = false} with hQ
  have hac : Q ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ hE
  set A := {ω | Act k V i T (runL k V (c ω) m)} with hA
  have hmA : NullMeasurableSet A Q := by
    refine MeasureTheory.NullMeasurableSet.congr ?_ (Eventually.of_forall fun _ => rfl)
    -- split off the states which are done
    have h1 : NullMeasurableSet {ω | (runL k V (c ω) m).state.done = false} Q :=
      hmo.done.nullMeasurableSet_preimage (measurableSet_singleton false)
    set Q' := Q.restrict {ω | (runL k V (c ω) m).state.done = false}
    have hac' : Q' ≪ Q := Measure.restrict_le_self.absolutelyContinuous
    have h2 := (act_meas (k := k) (v := V) (i := i) (T := T) (hmo.mono hac') (ae_restrict_mem₀ h1) (by
      filter_upwards [hac'.ae_le (hac.ae_le hP), hac'.ae_le hlive] with ω e1 e2
      exact ⟨mild_of (st_pre (l := (c ω).log) ((e1 e2).st m)), pre_launch.2 ((e1 e2).launch m)⟩)).1
    convert (nullMeasurableSet_restrict h1).1 h2 using 1
    ext ω
    exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩
  set Q'' := Q.restrict A with hQ''
  have hac'' : Q'' ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have hin : ∀ᵐ ω ∂Q'', Act k V i T (runL k V (c ω) m) := ae_restrict_mem₀ hmA
  have hgood : ∀ᵐ ω ∂Q'', (c ω).state.done = false ∧ Path k ((c ω).stepMean k) (after V (c ω).log) (c ω).state.h := by
    filter_upwards [hac''.ae_le (hac.ae_le hP), hac''.ae_le hlive] with ω e1 e2 using ⟨e2, e1 e2⟩
  have hp : AEMeasurable (fun ω => piece k i T (runL k V (c ω) m)) Q'' := by
    have h2 := (act_meas (k := k) (v := V) (i := i) (T := T) (hmo.mono hac'') (hin.mono fun _ h => h.1) (by
      filter_upwards [hgood] with ω e1
      exact ⟨mild_of (st_pre (l := (c ω).log) (e1.2.st m)), pre_launch.2 (e1.2.launch m)⟩)).2
    have h3 : Q''.restrict A = Q'' := Measure.restrict_eq_self_of_ae_mem hin
    have h4 : AEMeasurable (fun ω => piece k i T (runL k V (c ω) m)) (Q''.restrict A) := h2
    rwa [h3] at h4
  have hacP : Q'' ≪ P := hac''.trans hac
  have hf : AEMeasurable (fun ω => far k V i T m (c ω)) Q'' := by
    refine aemeasurable_mapCurve ?_ (fun p hp => (hI.mo.chart p hp).mono_ac hacP) hp ?_
    · filter_upwards [hacP.ae_le hI.same, hacP.ae_le hI.sst, hgood] with ω e1 e2 e3
      rw [e1.f]
      exact (e2.conf (e1.done.symm.trans e3.1)).1.geo.cont
    · filter_upwards [hgood, hin] with ω e1 e2
      exact piece_sub (st_pre (l := (c ω).log) (st_after.1 (e1.2.st m))) (pre_launch.2 (e1.2.launch m)) e2
  have h2 := null_fol (R := fun ω => cds k i.θ q w ω) hf (hI.mo.past.mono_ac hacP)
    fun p => (measurable_cds (θ := i.θ) hk hF hw p).aemeasurable
  have h3 := (nullMeasurableSet_restrict hE).1 ((nullMeasurableSet_restrict hmA).1 h2)
  have h4 := (nullMeasurableSet_restrict hE).1 hmA
  convert (hE.compl.union h4.compl).union h3 using 1
  ext ω
  constructor
  · intro h
    by_cases h5 : (c ω).state.done = false
    · by_cases h6 : Act k V i T (runL k V (c ω) m)
      · exact Or.inr ⟨⟨h h5 h6, h6⟩, h5⟩
      · exact Or.inl (Or.inr fun h7 => h6 h7.1)
    · exact Or.inl (Or.inl h5)
  · rintro ((h | h) | h) h5 h6
    · exact absurd h5 h
    · exact absurd ⟨h6, h5⟩ h
    · exact h.1.1

/-- **The strands at the tip of a slit.** -/
theorem slit_fol [Countable ι] (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    (hv : V.valid) (hI : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k V)
    (hL : ∀ᵐ ω ∂P, Lifted k (c ω) ω) (hT : 0 < T)
    {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w) (m : ℕ) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → Act k V i T (runL k V (c ω) m) →
      Fol (half \ (c ω).state.past.trace) (far k V i T m (c ω)).run (cds k i.θ q w ω) := by
  have hP := inv_pathL hk hv hI hG
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (far_null hk hF hv hI hG hw m).compl ?_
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
  set W := N43_1Fin.imW (localCoord S.f) hWin with hVd
  have hW : W ≤ hWin := by
    show points W ⊆ points hWin
    rw [hV']; rintro _ ⟨z, hz, rfl⟩; exact hc.maps hz
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points W).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hW hne
  set b' := (c ω₀).stepMean k with hb'
  have hbv : b'.valid := tipSteps_valid _ _
  have f1 := N43_1Fin.ae_chart hk hF C hHG hHt hHc le_rfl (N25_6Fin.mean_spec hbv).1 i.θ hw hW (q := q) (e := en)
  have f1' : ∀ᵐ g ∂b'.law, _ := f1
  have f2 := act_fol hk hS hF hbv (after_valid hv S.log) (after_permits (a5 hd0) S.log) (C.pull_dense hq hW hen) (C.pull_basis hw hW) hT m
    (shiftT S.log i)
  rw [← b4] at f1' f2
  filter_upwards [a2.2.1, a6, ae_of_ae_map hm.aemeasurable f1', ae_of_ae_map hm.aemeasurable f2] with ω e1 e2 g1 g2 hdω hA
  have hb'' : (c ω).stepMean k = b' := by
    rw [hb', stepMean_eq, stepMean_eq, e1.w, e1.l, a3.w, a3.l]; rfl
  have hlog : (c ω).log = S.log := e1.log
  have hrun : runOf k (after V (c ω).log) (c ω) m = Outward.atStage k b' (after V S.log) (S.fld ω) m := by
    unfold runOf; rw [hb'', e1.h hdω, hlog]; rfl
  have hch : ChartOk k (i.θ * (Seed.flow k 0 0).σ) hWin W (localCoord S.f) _ q en w (S.fld ω) ω :=
    g1 hWin ω hW fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [l2 ω, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := localCoord S.f)
        (g := fun v => v) (a := fun v => -chi k * a v) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hW (C.bij.mapsTo hv)) (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const ω
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) ω)
  have hsub : (piece k i T (runL k V (c ω) m)).trace ⊆ closure half := piece_sub (st_pre (l := (c ω).log) (st_after.1 ((e2 hdω).st m))) (pre_launch.2 ((e2 hdω).launch m)) hA
  have hcd := cds_chart (fun z hz => (hfit.geo.pt_coord hz).2) C hw hW hen hch
  have hA' : Act k (after V S.log) (shiftT S.log i) T (Outward.atStage k b' (after V S.log) (S.fld ω) m) := by
    rw [← hrun, ← hlog]; exact act_pre hA
  have hpc : piece k i T (runL k V (c ω) m) = piece k (shiftT S.log i) T (Outward.atStage k b' (after V S.log) (S.fld ω) m) := by
    rw [← hrun]; rfl
  unfold far
  rw [e1.q, e1.f, hpc]
  rw [hpc] at hsub
  refine fol_prefix (fun p => ?_) (fol_chart hfit.geo hsub (fun p => (hcd p).1) (g2 hA'))
  obtain ⟨p', hp'⟩ := (hcd p).2
  exact ⟨p', hp' ▸ N43_1Fin.prefix_refl _⟩

end IGBlueprint.Lib.N47_3Fin
