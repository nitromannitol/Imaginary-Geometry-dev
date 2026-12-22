import IGBlueprint.Lib.N4_1AdaptDrive
import IGBlueprint.Lib.N2_3Code

/-! # Node 4.1, the adapted image: the stop and the frozen image stage

* `exitT`: the first time the trace is on the image of the inner edge, or the lifetime if the path
  dies before. It is a stop (`stops_exitT`) and it is the end of `StopAt` (`stopAt_exitT`); the hit
  is searched only up to a level above the constant of `ImageChainWith`, which bounds all ends.
* `cutB`: the image stage with its driver frozen at the lifetime and no force paths. It is a
  generated stage read from its driver (`ctrace_cutB`) and has the same image chart
  (`chart_congr`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Adapt

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Hit
  IGBlueprint.Lib.N4_1Cut

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito in
theorem recorded_of_ev {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ} (hC : N4_1Diff.Ev q w P F X β) :
    RecordedDrive w X :=
  IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.2.1.1

variable {N : Nest} {A B : Launch} {l r K : ℝ}

/-! ### The stop -/

section Stop

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The first time in `[0, n]` on the image of the inner edge (or `n`). -/
def hitT (N : Nest) (A : Launch) (X : Ω → Stage) (n : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (fun t ω => pt (etaC X t ω)) (capE N A) 0 n ω

/-- The hit, or the lifetime if the path dies before. -/
def exitT (N : Nest) (A : Launch) (X : Ω → Stage) (n : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min ((hitT N A X n ω : ℝ≥0) : ℝ≥0∞) (X ω).life).toNNReal

omit mΩ in
theorem coe_exitT (X : Ω → Stage) (n : ℝ≥0) (ω : Ω) :
    ((exitT N A X n ω : ℝ≥0) : ℝ≥0∞) = min ((hitT N A X n ω : ℝ≥0) : ℝ≥0∞) (X ω).life :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

omit mΩ in
theorem exitT_le_hit (X : Ω → Stage) (n : ℝ≥0) (ω : Ω) : exitT N A X n ω ≤ hitT N A X n ω := by
  have h := (coe_exitT (N := N) (A := A) X n ω).le.trans (min_le_left _ _)
  exact_mod_cast h

omit mΩ in
theorem exitT_le_life (X : Ω → Stage) (n : ℝ≥0) (ω : Ω) :
    ((exitT N A X n ω : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life :=
  (coe_exitT X n ω).le.trans (min_le_right _ _)

/-- Up to the stop the trace is in the image of the closed inner cap. -/
theorem trace_exitT (hN : N.valid) (hA : A.valid N) {X : Ω → Stage} {ω : Ω}
    (hg : (X ω).generated) (n : ℝ≥0) :
    ∀ t ≤ exitT N A X n ω, pt ((X ω).η t) ∈ A.embed '' closure (onSphere N.inner.inside) := by
  have hηc := N4_3Start.eta_continuous hg
  intro t ht
  refine mem_of_local (isCompact_F hN hA).isClosed (hloc_launch hN hA)
    (γ := fun t => pt ((X ω).η t)) (OnePoint.continuous_coe.comp hηc)
    (by rw [eta_zero hg]; exact pt_zero_mem_capF hN hA)
    (fun t => pt_mem_closure_half (im_nonneg hg t)) (s := hitT N A X n ω) (fun u hu => ?_) t
    (ht.trans (exitT_le_hit X n ω))
  have h := notMem_of_lt_hittingBtwn hu bot_le
  rwa [etaC_eq hηc] at h

/-- **The stop is the exit from the inner cap or the death inside it.** -/
theorem stopAt_exitT (hN : N.valid) (hA : A.valid N) (hK : ImageChainWith N A B l r K)
    {X : Ω → Stage} {ω : Ω} (hg : (X ω).generated) (hW : Continuous (X ω).W) (h0 : (X ω).W 0 = 0)
    {n : ℝ≥0} (hn : K < n) : StopAt N A (X ω) (exitT N A X n ω) := by
  have hηc := N4_3Start.eta_continuous hg
  refine ⟨exitT_le_life X n ω, fun t ht => ?_, ?_⟩
  · have h := notMem_of_lt_hittingBtwn (ht.trans_le (exitT_le_hit X n ω)) bot_le
    rwa [etaC_eq hηc] at h
  · rcases le_total ((hitT N A X n ω : ℝ≥0) : ℝ≥0∞) (X ω).life with hle | hle
    · left
      have he : exitT N A X n ω = hitT N A X n ω := by
        have h := coe_exitT (N := N) (A := A) X n ω
        rw [min_eq_left hle] at h
        exact_mod_cast h
      -- all ends are at most `K`, so the hit is before the cap
      obtain ⟨b, s, f, -, -, -, -, -, hch⟩ := hK.2 (X ω) (exitT N A X n ω) hW h0 hηc hg
        (exitT_le_life X n ω) (trace_exitT hN hA hg n)
      have hlt : hitT N A X n ω < n := by
        rw [← he]
        exact_mod_cast hch.size.1.trans_lt hn
      have hex : ∃ j ∈ Icc (0 : ℝ≥0) n, pt (etaC X j ω) ∈ capE N A := by
        by_contra hno
        have : hitT N A X n ω = n := by
          unfold hitT hittingBtwn
          rw [ite_eq_right hno]
        exact absurd this hlt.ne
      have h := (hit_mem (γ := fun t => pt (etaC X t ω))
        (OnePoint.continuous_coe.comp (continuous_etaC X ω)) (isClosed_E hN hA) hex).2
      have h2 : hitT N A X n ω = sInf (Icc (0 : ℝ≥0) n ∩ {i | pt (etaC X i ω) ∈ capE N A}) := by
        unfold hitT hittingBtwn
        rw [ite_eq_left hex]
      rw [he, h2]
      have h3 : pt (etaC X (sInf (Icc (0 : ℝ≥0) n ∩ {i | pt (etaC X i ω) ∈ capE N A})) ω) ∈
        capE N A := h
      rwa [etaC_eq hηc] at h3
    · right
      rw [coe_exitT, min_eq_right hle]

/-- **The stop is a stop of the completed filtration.** -/
theorem stops_exitT {q : ℝ} {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ} (hN : N.valid) (hA : A.valid N)
    (hC : N4_1Diff.Ev q w P F X β) (hXm : Measurable X) (hreg : ∀ᵐ ω ∂P, (X ω).generated)
    (n : ℝ≥0) : Stops P F (exitT N A X n) := by
  have hr : RecordedDrive w X := recorded_of_ev hC
  have hR : Regular X P := by
    filter_upwards [hC.2.1.1.2.2.2.2, hreg] with ω hp hg
    exact ⟨hp.2.2.2.1, hp.1, hg⟩
  have h1 := InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hC.2.1.1 hr
    (isStoppingTime_hit hr hXm hR (isClosed_E hN hA) n)
  have h2 := InteractingSLE.Ito.isStoppingTime_lifetime (N4_1Diff.adaptedBefore_drv hC)
  have h := h1.min h2
  have e : (fun ω => ((exitT N A X n ω : ℝ≥0) : ℝ≥0∞)) =
      fun ω => min ((hitT N A X n ω : ℝ≥0) : ℝ≥0∞) (X ω).life := funext fun ω => coe_exitT X n ω
  unfold Stops
  rw [e]
  exact h

end Stop

/-! ### The frozen image stage -/

/-- The stage with its driver frozen at the lifetime and no force paths. -/
def cutB (b : Stage) : Stage :=
  ⟨⟨fun v => b.W (min v b.life.toNNReal), fun _ _ _ => 0, b.life⟩, b.η⟩

theorem cutB_W_of_le {b : Stage} {u : ℝ≥0} (hu : (u : ℝ≥0∞) ≤ b.life) (hl : b.life ≠ ⊤) :
    (cutB b).W u = b.W u := by
  show b.W (min u b.life.toNNReal) = b.W u
  rw [min_eq_left]
  rw [← ENNReal.coe_toNNReal hl] at hu
  exact_mod_cast hu

theorem continuous_cutB {b : Stage} (h : Continuous b.W) : Continuous (cutB b).W :=
  h.comp (continuous_id.min continuous_const)

theorem generated_cutB {b : Stage} (hg : b.generated) (hl : b.life ≠ ⊤) : (cutB b).generated :=
  ⟨InteractingSLE.Sec7.IsGeneratingTrace.congr_lt hg.1 fun _ ht => cutB_W_of_le ht.le hl,
    hg.2⟩

/-- The frozen stage is read from its driver. -/
theorem ctrace_cutB {b : Stage} (hg : b.generated) (hW : Continuous b.W) (h0 : b.W 0 = 0)
    (hl : b.life ≠ ⊤) : StageLaw.ctrace (cutB b).toDrive = b.η := by
  refine N2_3.ctrace_eq (w := Word.bare) (a := cutB b) ⟨⟨continuous_cutB hW,
    fun _ _ => continuous_const, fun _ _ _ => rfl, fun t ht => ⟨?_, fun _ _ => rfl⟩⟩,
    generated_cutB hg hl, ?_, fun i => i.elim0, fun i => i.elim0⟩
  · show b.W (min t b.life.toNNReal) = b.W (min b.life.toNNReal b.life.toNNReal)
    rw [min_self, min_eq_right]
    have ht' : b.life ≤ (t : ℝ≥0∞) := ht
    rw [← ENNReal.coe_toNNReal hl] at ht'
    exact_mod_cast ht'
  · show b.W (min 0 b.life.toNNReal) = 0
    rw [min_eq_left (zero_le (a := b.life.toNNReal)), h0]

/-- **The image chart only sees the image driver up to the end.** -/
theorem chart_congr {a b b' : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ}
    (h : ImageChart N A B l r K a b S s f) (hb : Continuous b.W) (hb' : Continuous b'.W)
    (hl : b'.life = b.life) (hη : b'.η = b.η) (hW : ∀ u ≤ s S, b'.W u = b.W u) :
    ImageChart N A B l r K a b' S s f := by
  have hs : ∀ t ≤ S, s t ≤ s S := fun t ht => h.mono.monotoneOn ht (le_refl S) ht
  have hh : ∀ t ≤ S, b'.toDrive.hull (s t) = b.toDrive.hull (s t) := fun t ht =>
    hull_congr hb' hb fun u hu => hW u (hu.trans (hs t ht))
  have hf : ∀ t ≤ S, ∀ z, flow b' (s t) z = flow b (s t) z := fun t ht z => by
    unfold flow
    rw [centered_congr (fun u hu => hW u (hu.trans (hs t ht))) z, hW _ (hs t ht)]
  exact
    { life := h.life
      life' := hl ▸ h.life'
      zero := h.zero
      mono := h.mono
      cont := h.cont
      trace := fun t ht => by rw [hη]; exact h.trace t ht
      hull := fun t ht z hz => by rw [hh t ht]; exact h.hull t ht z hz
      hull_sub := h.hull_sub
      hull_sub' := fun t ht => by rw [hh t ht]; exact h.hull_sub' t ht
      chart := fun t ht z hz hzh => by rw [hf t ht]; exact h.chart t ht z hz hzh
      ends := fun x hx => by
        obtain ⟨h1, ⟨u, hu⟩, h3⟩ := h.ends x hx
        refine ⟨h1, ⟨u, ?_⟩, fun t ht => by rw [hf t ht]; exact h3 t ht⟩
        exact (InteractingSLE.Ito.isForwardSol_iff_of_eqOn (eqOn_rd hW) u).2 hu
      near := h.near
      driver := fun t ht => by rw [hW _ (hs t ht)]; exact h.driver t ht
      clock := h.clock
      bound := h.bound
      gap := h.gap
      size := h.size }

end IGBlueprint.Lib.N4_1Adapt
