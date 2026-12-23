import IGBlueprint.Lib.N40_4FinFbr

/-!
# Node 40.4: the graph statement in one fibre of the own record, proof

`fib_held`: in a fibre of the entry history and of the own record, the crossing of the held ray after the last change, read in the chart
of the own state, is the field graph of the turned word.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N29_8Fin (Run Obs runPath hcurve pth ckt)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N29_8Fib (cod_meas fib_obs)
open IGBlueprint.Lib.N42_4Fin (sta ins Fair)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i : ℕ} {T : ℕ → OwnTest} {σ : ℕ → ℝ} {b : Eh} {c : SwitchState}
  {D : ℚ → PlaneField → PlaneField} {κ : Measure PlaneField}

/-- **The path of the sampled strand is the field graph.** -/
theorem smp_graph {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) : ∀ᵐ f ∂w.field k, (sampleStage (k, w, f)).path = graphPath k w f := by
  have h1 := (N15_6.fieldGraph_graphPath hk.1 hw.1).2
  have h2 : ∀ᵐ y ∂coupled k w, graphPath k w y.2 = y.1.path := ae_of_ae_map (N37_3.aemeasurable_pathPair hk.1 hw.1) h1
  have hG : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
    (N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  rw [← N40_1Fin.sample_law hk hw] at h2
  exact (ae_of_ae_map hG.aemeasurable h2).mono fun f hf => hf.symm

/-- The turned field of the own state. -/
abbrev ohf (p : Seed) (u : StrictPlan) (l : Lens) (T : ℕ → OwnTest) (n i : ℕ) (h : PlaneField) : HField :=
  shift (sta p.q (ins u T n) (l.field p 0 h) i).h (u.angle (n + i) * chi p.q)

/-- **The graph statement in one fibre.** -/
theorem fib_held [IsProbabilityMeasure κ] (F : Fbo u p d l T n i b σ c D κ) (hu : u.valid) (hT : ∀ i, (T i).valid) (hp : p.good)
    (hk : flowing p.q) (hl : l.occupied p d) {a a' : PlaneRay} (Wd : Wl d a a') (hY : Measurable (l.field p 0 : PlaneField → HField)) :
    ∀ᵐ h ∂κ, ∃ G B W Z', Pk (hr u p (n + i) h) p l i σ c G B W Z' ∧
      hcurve (runPath (aft (timesIn l (hr u p (n + i) h)) σ i) Z') =
        (sampleStage (p.q, c.turn p.q (u.angle (n + i)), ohf p u l T n i h)).path := by
  have hv := hl.1.1
  obtain ⟨θ, hθ, hae, hgs, hrm⟩ := F.pick
  have hw := Wd.lineP p
  set N := n + i with hN
  set e : PlaneField → PlaneRay := fun x => hr u p N (θ x) with he
  have x₀ : PlaneField := 0
  -- the common chart
  obtain ⟨G, B, hGB⟩ : ∃ G B, ∀ g, Fair p.q (ins u T n) g → g ∈ Alv p.q (ins u T n) i → Eqs (sta p.q (ins u T n) g i) c →
      acc p.q (ins u T n) g i = (G, B) := ⟨_, _, fun g h1 h2 h3 => (hgs x₀).gp.acc_const h1 h2 h3⟩
  have hPk : ∀ x, ∃ W Z', Pk (e x) p l i σ c G B W Z' := fun x => by
    have H := (hgs x).gp
    have h1 := H.pk hu hl hw
    rw [hGB _ H.fair H.sta_live H.sta_eq] at h1
    exact h1
  choose W Z' P using hPk
  have hdr : ∀ x, ∃ W', (runPath (aft (timesIn l (e x)) σ i) (Z' x)).driven W' := fun x => exists_driver (P x).run
  choose W' hW' using hdr
  have hfin : ∀ x, Fine (e x) := fun x => (hgs x).gp.gd.fine N
  have hof : ∀ x (q : ℚ), IsClosed (offW d p)ᶜ ∧ offH (cut u N) p d q (θ x) = offW d p \ (e x).trace q := fun x q => by
    obtain ⟨a, b, O⟩ := (hgs x).ofd q
    exact O.eq Wd
  have hWc : IsClosed (offW d p)ᶜ := (hof x₀ 0).1
  have Bt : ∀ x, Btw (cut u N) p d (θ x) := fun x => (hgs x).gp.gd.nic.btw N
  have hC := (P x₀).cell (Bt x₀) hl hWc (hfin x₀).gen
  have hEr : ∀ x, Er i σ (e x) = Er i σ (e x₀) := fun x => (hgs x).gp.er_same hu hv (hgs x₀).gp
  -- the times
  let V : Set ℚ := {q | (∀ j < i, σ j < q) ∧ Erl N q b}
  have hV : ∀ (t : ℚ) x, (t : ℝ) ∈ aft (timesIn l (e x)) σ i → t ∈ V := fun t x ht => ⟨ht.2, (hgs x).gp.erl hu hl ht.1⟩
  have hVn : V.Nonempty := by
    obtain ⟨t, ht⟩ := (P x₀).run.ne
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (P x₀).run.op t ht
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn (show t < t + ε by linarith)
    exact ⟨q, hV q x₀ (h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))⟩
  -- the domain
  have hdom : ∀ t ∈ V, ∀ x, (offW d p \ Er i σ (e x₀)) \ (offW d p \ (e x).trace (t : ℝ))ᶜ = offH (cut u N) p d t (θ x) := fun t ht x => by
    rw [(hof x t).2, sdiff_eq, compl_compl]
    refine inter_eq_right.2 ?_
    rw [← hEr x]
    exact (P x).er_sub ht.1
  -- the observation
  have hO : Obs κ (fun t : ℚ => readSigma κ (N29_8Fib.cod e t)) (fun x => aft (timesIn l (e x)) σ i) Z' := by
    have h1 := fib_obs (κ := κ) (b := e) (l := l) hrm fun x => (Bt x).runs (hfin x) hw hl
    refine obs_tail h1 (P x₀).geo (fun x => (P x).run) (fun t => ?_) (fun x s hs => hs.1) (fun x => (P x).zip) fun x s hs => (P x).off hs
    by_cases h2 : ∀ r < i, σ r < t
    · have : {x | (t : ℝ) ∈ aft (timesIn l (e x)) σ i} = {x | (t : ℝ) ∈ timesIn l (e x)} := by
        ext x; exact ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩
      rw [this]
      exact h1.mem t
    · have : {x | (t : ℝ) ∈ aft (timesIn l (e x)) σ i} = ∅ := by
        ext x; exact ⟨fun h => absurd h.2 h2, fun h => absurd h (notMem_empty _)⟩
      rw [this]
      exact @MeasurableSet.empty PlaneField (readSigma κ (N29_8Fib.cod e t))
  -- the field in the chart
  have hsta : ∀ g, Fair p.q (ins u T n) g → g ∈ Alv p.q (ins u T n) i → Eqs (sta p.q (ins u T n) g i) c →
      (sta p.q (ins u T n) g i).h = pullAdd hWin G (fun z => chi p.q * B z) g := fun g h1 h2 h3 => by
    have h4 := (own_ow h1 h2 i le_rfl).h
    rw [hGB g h1 h2 h3] at h4
    exact h4
  have hfd : ∀ h : PlaneField, fd p (fun z => l.liftMap (G z)) (fun z => l.argument (G z) - B z) (u.angle N) h =
      shift (pullAdd hWin G (fun z => chi p.q * B z) (l.field p 0 h)) (u.angle N * chi p.q) :=
    fd_own (cell_gap (Bt x₀) hl hWc) (P x₀).conf (P x₀).cont _
  have hmap : κ.map (fun x => l.field p 0 (θ x)) = κ.map (l.field p 0) := Measure.map_congr (hae.mono fun x hx => by beta_reduce; rw [hx])
  have hYθ : Measurable fun x => l.field p 0 (θ x) := hY.comp hθ
  have hgff : GFF κ (fun x => fd p (fun z => l.liftMap (G z)) (fun z => l.argument (G z) - B z) (u.angle N) (θ x))
      ((c.turn p.q (u.angle N)).mean p.q) := by
    refine Ofb.turned (ps := ins u T n) (m := i) hk hYθ.aemeasurable (by rw [hmap]; exact F.own)
      ((P x₀).conf.meas_pull (continuousOn_const.mul (P x₀).cont)) ?_ ((hC.fd_meas p _).comp hθ) fun x => hfd _
    rw [hmap]
    filter_upwards [F.fair, F.own.same] with g h1 h2 using hsta g h1 h2.1 h2.2
  have hD : ∀ q : ℚ, (fun x => D q (θ x)) =ᵐ[κ] D q := fun q => hae.mono fun x hx => by
    show D q (θ x) = D q x
    rw [hx]
  have hS : ∀ t ∈ V, Slit κ p (u.angle N) (offW d p \ Er i σ (e x₀)) (fun z => l.liftMap (G z)) (fun z => l.argument (G z) - B z)
      ((c.turn p.q (u.angle N)).mean p.q) (fun x => (offW d p \ (e x).trace (t : ℝ))ᶜ) θ (fun x => D t (θ x)) (N29_8Fib.cod e t) := fun t ht => by
    refine ⟨hC, Mean.word _ _, fun x => off_closed hWc (hfin x).gen _, hθ.aemeasurable, (F.mD t).congr (hD t).symm, cod_meas hrm hfin _, hgff, ?_, ?_⟩
    · have h1 : readSigma κ (fun x => (N29_8Fib.cod e t x, θ x - D t (θ x))) = readSigma κ fun h => (codL (cut u N) p t h, h - D t h) :=
        N42_1Fin.readSigma_congr (hae.mono fun x hx => by
          show (codL (cut u N) p t (θ x), θ x - D t (θ x)) = _
          rw [hx])
      rw [h1]
      refine green_cgr (F.green t ht.1 ht.2) (hD t).symm (hae.mono fun x hx => ?_)
      show offH (cut u N) p d t x = _
      rw [hdom t ht x, hx]
    · refine ae_of_all _ fun x => ?_
      show HarmonicDist _ ((offW d p \ Er i σ (e x₀)) \ (offW d p \ (e x).trace (t : ℝ))ᶜ)
      rw [hdom t ht x]
      exact (hgs x).harm t
  have key := graph_gen (κ := κ) (p := p) (φ := u.angle N) (w := c.turn p.q (u.angle N)) (I := fun x => aft (timesIn l (e x)) σ i) (Z := Z')
    (W := W') hk.1 hθ hO (F.own.legal hk (ins_ok hu hT n i).2) hV hVn hS (fun t x ht _ => (P x).reg (Bt x) hl hWc ht) hW'
    fun t => ae_of_all _ fun x ht hz => (hgs x).gp.tipval hu hp hl hWc (P x) ((hgs x).side t) (hof x t).2 ht hz (hW' x)
  have hlaw := N37_3.map_eq_gffLaw (N37_3.locInt_mean p.q (c.turn p.q (u.angle N))) hgff
  have hrd : (c.turn p.q (u.angle N)).ready := N5_2.ready_of_legal (F.own.legal hk (ins_ok hu hT n i).2)
  have hsm := smp_graph hk hrd
  rw [show (c.turn p.q (u.angle N)).field p.q = _ from hlaw.symm] at hsm
  filter_upwards [key, hae, ae_of_ae_map hgff.2.1.aemeasurable hsm] with x h1 h2 h5
  have h3 : ohf p u l T n i (θ x) = fd p (fun z => l.liftMap (G z)) (fun z => l.argument (G z) - B z) (u.angle N) (θ x) := by
    rw [hfd]
    exact congrArg (fun g => shift g _) (hsta _ (hgs x).gp.fair (hgs x).gp.sta_live (hgs x).gp.sta_eq)
  rw [← h5, ← h3] at h1
  have h4 : e x = hr u p N x := by show hr u p N (θ x) = _; rw [h2]
  rw [h2] at h1
  rw [← h4]
  exact ⟨G, B, W x, Z' x, P x, h1⟩

end IGBlueprint.Lib.N40_4Fin
