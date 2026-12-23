import IGBlueprint.Lib.N51_1FinTreRea

/-!
# Node 51.1, the step `CodeStep`

The time, the side, the driver and the values of the chart on a dense sequence of the half-plane are read from the cut (`code_eq`, and the
random variables of `Rd`). The chart is continuous on the closed half-plane, so its other values are limits (`codeStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A sequence in the half-plane such that each point of the closed half-plane is a limit of a subfamily. -/
theorem exists_grid : ∃ p : ℕ → ℂ, (∀ n, p n ∈ H) ∧ ∀ z ∈ closure half, ∃ s : ℕ → ℕ, Tendsto (fun k => pt (p (s k))) atTop (𝓝 z) := by
  have hne : Nonempty H := ⟨⟨Complex.I, I_mem⟩⟩
  let p : ℕ → ℂ := fun n => (TopologicalSpace.denseSeq H n : ℂ)
  have hd : H ⊆ closure (range p) := fun z hz => by
    have h1 := TopologicalSpace.denseRange_denseSeq H ⟨z, hz⟩
    have h2 := image_closure_subset_closure_image (continuous_subtype_val (p := (· ∈ H))) (mem_image_of_mem _ h1)
    rw [← range_comp] at h2; exact h2
  refine ⟨p, fun n => (TopologicalSpace.denseSeq H n).2, fun z hz => ?_⟩
  have h1 : closure half ⊆ closure (range fun n => pt (p n)) := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨y, hy, rfl⟩
    have h2 := image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ (hd hy))
    rw [← range_comp] at h2; exact h2
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (h1 hz)
  choose s hs using hx
  exact ⟨s, by simpa only [hs] using hl⟩

theorem sb_side : StandardBorelSpace Side := by
  have h1 : DiscreteMeasurableSpace Side := ⟨fun _ => trivial⟩
  have h2 : Finite Side := Finite.of_injective (fun s : Side => decide (s = Side.left)) fun a b h => by
    cases a <;> cases b <;> simp_all
  infer_instance

theorem sb_sph : StandardBorelSpace Sph := by
  have h : PolishSpace Sph := inferInstance
  infer_instance

/-- The record of the cut on the grid. -/
abbrev Rec := ℝ≥0 × Side × ℝ × (ℕ → Sph)

/-- The code decoded from the record. -/
def dec (s : closure half → ℕ → ℕ) (c : Curve) (y : Rec) : Curve × ℝ≥0 × Side × ℝ × SphereMap :=
  (c, y.1, y.2.1, y.2.2.1, fun z => if h : z ∈ closure half then limUnder atTop fun k => y.2.2.2 (s ⟨z, h⟩ k) else pole)

theorem meas_dec (s : closure half → ℕ → ℕ) : Measurable fun p : Curve × Rec => dec s p.1 p.2 := by
  refine measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.fst.prodMk ?_)))
  refine measurable_pi_iff.2 fun z => ?_
  by_cases h : z ∈ closure half
  · simp only [dite_eq_left h]
    exact (StronglyMeasurable.limUnder fun k => ((measurable_pi_apply (s ⟨z, h⟩ k)).comp measurable_snd.snd.snd.snd).stronglyMeasurable).measurable
  · simp only [dite_eq_right h]; exact measurable_const

/-- The record of one field. -/
def recd (K : ℝ) (w : Word) (q : ℂ) (p : ℕ → ℂ) (g : HField) : Rec :=
  (Fusion.time (fusedAt K w g q), Fusion.side (fusedAt K w g q), Fusion.W (fusedAt K w g q), fun n => Fusion.chart (fusedAt K w g q) (pt (p n)))

variable {K : ℝ} {w : Word} {q : ℂ} {p : ℕ → ℂ}

theorem recd_eq (hp : ∀ n, p n ∈ H) {g g' : HField} (h : Fusion.code (fusedAt K w g q) = Fusion.code (fusedAt K w g' q)) :
    recd K w q p g = recd K w q p g' := by
  unfold Fusion.code at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, h2, h3, h4, h5⟩ := h
  refine Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (funext fun n => ?_)))
  have h6 := congrFun h5 (pt (p n))
  have h7 : pt (p n) ∈ closure half := subset_closure ⟨_, hp n, rfl⟩
  simp only [ite_eq_left h7] at h6
  exact h6

/-- The record gives the code. -/
theorem dec_recd (hp : ∀ n, p n ∈ H) {s : closure half → ℕ → ℕ} (hs : ∀ z, Tendsto (fun k => pt (p (s z k))) atTop (𝓝 z.1)) {g : HField}
    (hc : ContinuousOn (Fusion.chart (fusedAt K w g q)) (closure half)) :
    dec s (Fusion.past (fusedAt K w g q)) (recd K w q p g) = Fusion.code (fusedAt K w g q) := by
  have key : (fun z => if h : z ∈ closure half then limUnder atTop fun k => Fusion.chart (fusedAt K w g q) (pt (p (s ⟨z, h⟩ k))) else pole) =
      fun z => if z ∈ closure half then Fusion.chart (fusedAt K w g q) z else pole := funext fun z => by
    by_cases h : z ∈ closure half
    · rw [dite_eq_left h, ite_eq_left h]
      refine Tendsto.limUnder_eq ?_
      exact (hc z h).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hs ⟨z, h⟩, .of_forall fun k => subset_closure ⟨_, hp _, rfl⟩⟩)
    · rw [dite_eq_right h, ite_eq_right h]
  unfold dec recd Fusion.code
  simp only [key]

/-- The path of the target `q` up to the full fusion, as a random path with a random time. -/
abbrev Pth (K : ℝ) (w : Word) (q : ℂ) : Prop :=
  Rd (w.field K) (radialTarget K w q) (fun g => (radialTarget K w q g).firstFull (w.circular K q)) (w.circular K q)

theorem pth_of (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) : Pth K w q :=
  ⟨(law_rad h35 hK hw hq).1, meas_time h35 hK hw hq, (start_ae h35 hK hw hq).mono fun _ hg => hg.1⟩

theorem Pth.side (h : Pth K w q) : AEMeasurable (fun g => Fusion.side (fusedAt K w g q)) (w.field K) := Rd.side h

theorem Pth.drv (h : Pth K w q) : AEMeasurable (fun g => Fusion.W (fusedAt K w g q)) (w.field K) := Rd.drv h

theorem Pth.chart (h : Pth K w q) (hq : q ∈ H) {z : ℂ} (hz : z ∈ H) :
    AEMeasurable (fun g => Fusion.chart (fusedAt K w g q) (pt z)) (w.field K) := Rd.kk h hq hz

theorem Pth.past (h : Pth K w q) (hq : q ∈ H) : AEMeasurable (fun g => Fusion.past (fusedAt K w g q)) (w.field K) := Rd.arc h hq

theorem meas_recd (h0 : AEMeasurable (fun g => Fusion.time (fusedAt K w g q)) (w.field K))
    (h1 : AEMeasurable (fun g => Fusion.side (fusedAt K w g q)) (w.field K)) (h2 : AEMeasurable (fun g => Fusion.W (fusedAt K w g q)) (w.field K))
    (h3 : ∀ n, AEMeasurable (fun g => Fusion.chart (fusedAt K w g q) (pt (p n))) (w.field K)) : AEMeasurable (recd K w q p) (w.field K) :=
  h0.prodMk (h1.prodMk (h2.prodMk (aemeasurable_pi_iff.2 h3)))

theorem Pth.time (h : Pth K w q) : AEMeasurable (fun g => Fusion.time (fusedAt K w g q)) (w.field K) := Rd.mT h

/-- The fields which are used. -/
def Gd (K : ℝ) (w : Word) (q : ℂ) : Set HField :=
  {g | Run (w.circular K q) (radialTarget K w q g) ∧ (radialTarget K w q g).W 0 = (w.circular K q).w}

theorem recd_inj (hq : q ∈ H) (hp : ∀ n, p n ∈ H) : ∀ g ∈ Gd K w q, ∀ g' ∈ Gd K w q,
    Fusion.past (fusedAt K w g q) = Fusion.past (fusedAt K w g' q) → recd K w q p g = recd K w q p g' := by
  rintro g ⟨h1, h2⟩ g' ⟨h1', h2'⟩ e
  exact recd_eq hp (code_eq hq h1 h1' (h2.trans h2'.symm) e)

/-- **The cut gives the record.** -/
theorem rec_recd (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) (hp : ∀ n, p n ∈ H) :
    Recovers (w.field K) (fun g => Fusion.past (fusedAt K w g q)) (recd K w q p) := by
  have hQ := pth_of h35 hK hw hq
  have hPr := N7_1F.isProb_word K w
  have h1 := sb_side
  have h2 := sb_sph
  have hne : Nonempty Rec := ⟨(0, Side.left, 0, fun _ => pole)⟩
  exact N32_3Fin.recovers_std stdAe_word (Pth.past hQ hq) (meas_recd (Pth.time hQ) (Pth.side hQ) (Pth.drv hQ) fun n => Pth.chart hQ hq (hp n))
    (start_ae h35 hK hw hq) (recd_inj hq hp)

theorem meas_dec' {s : closure half → ℕ → ℕ} {f : Curve → Rec} (hf : Measurable f) : Measurable fun c => dec s c (f c) :=
  (meas_dec _).comp (measurable_id.prodMk hf)

theorem dec_ae {s : closure half → ℕ → ℕ} (hs : ∀ z, Tendsto (fun k => pt (p (s z k))) atTop (𝓝 z.1)) (h35 : Open35_3) (hK : narrow K)
    (hw : w.branching K) (hq : q ∈ H) (hp : ∀ n, p n ∈ H) {f : Curve → Rec}
    (hfe : ∀ᵐ g ∂w.field K, f (Fusion.past (fusedAt K w g q)) = recd K w q p g) :
    ∀ᵐ g ∂w.field K, dec s (Fusion.past (fusedAt K w g q)) (f (Fusion.past (fusedAt K w g q))) = Fusion.code (fusedAt K w g q) := by
  filter_upwards [hfe, start_ae h35 hK hw hq] with g h1 h2
  rw [h1]
  exact dec_recd hp hs (fused_ck (d := fusedAt K w g q) hq h2.1 (Fusion.time (fusedAt K w g q))).K_cont

/-- The step for one target. -/
theorem code_rec (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    Recovers (w.field K) (fun g => Fusion.past (fusedAt K w g q)) (fun g => Fusion.code (fusedAt K w g q)) := by
  obtain ⟨p, hp, hs⟩ := exists_grid
  choose s hs using hs
  obtain ⟨hP, f, hf, hfe⟩ := rec_recd h35 hK hw hq hp
  exact ⟨hP, _, meas_dec' (s := fun z => s z.1 z.2) hf, dec_ae (fun z => hs z.1 z.2) h35 hK hw hq hp hfe⟩

/-- **The step `CodeStep`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.codeStep : CodeStep := fun h35 _ _ hK hw _ hq => code_rec h35 hK hw hq

end IGBlueprint.Lib.N51_1Fin.Tre
