import IGBlueprint.Lib.N53_3FinLog
import IGBlueprint.Lib.N53_3FinAsm

/-!
# Node 53.3: `ReadStep` from the boundary values

`diff o p q M`: the mean seen in the disk minus the harmonic function of the two marks. `ArcStep`: it tends to zero at all but finitely many
points of the circle. `readStep_of`: with the growth of the mean, `ArcStep` gives `ReadStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The mean `M`, seen in the disk, minus the harmonic function of the marks. -/
def diff (o : OuterView) (p q : Seed) (M : PlaneField) (ζ : ℂ) : ℝ := -hvalue M (localCoord o.f ζ) + tw o p ζ - o.mean q ζ

/-- **The boundary values of the mean**, off finitely many points of the circle. -/
def ArcStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i (o : WPField p.r → OuterView)
  (M : WPField p.r → PlaneField), IsView K G p z i o → IsMean K G p z (record' (lowVisits K G p z) i) i M →
    ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, ∃ S : Set ℂ, S.Finite ∧ ∀ a : ℂ, ‖a‖ = 1 → a ∉ S →
      Tendsto (diff (o h) p (p.exteriorSeed K) (M h)) (𝓝[D] a) (𝓝 0)

variable {U : Window} {o : OuterView} {p q : Seed} {M : PlaneField}

theorem tw_harm (h : normalizedDisk U o.time o.f) : Harmonic D (tw o p) := by
  obtain ⟨h1, h2⟩ := logs_diff h
  intro z hz
  have a1 := (h1.analyticAt (isOpen_ball.mem_nhds hz))
  have a2 := (h2.analyticAt (isOpen_ball.mem_nhds hz))
  exact ((a1.harmonicAt_im.const_smul (c := p.A)).add (a1.harmonicAt_re.const_smul (c := p.b))).add (a2.harmonicAt_im.const_smul (c := p.σ))

theorem diff_harm (h : normalizedDisk U o.time o.f) (hM : HarmonicDist M (points U)) : Harmonic D (diff o p q M) := by
  obtain ⟨g, h1, h2⟩ := hM
  have hF := N46_3Fin.chart_conf h
  have h3 : Harmonic D fun ζ => g (localCoord o.f ζ) := fun ζ hζ =>
    N4_1.harmonicAt_comp (h1 _ (hF.2.mapsTo hζ)) (hF.1.analyticAt (isOpen_ball.mem_nhds hζ))
  have h4 : Harmonic D fun ζ => hvalue M (localCoord o.f ζ) := fun ζ hζ => by
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h3 ζ hζ)
    filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
    exact N26_2.hvalue_eq U.isOpen (subset_univ _) h1 h2 (hF.2.mapsTo hw)
  exact fun ζ hζ => ((h4 ζ hζ).neg.add (tw_harm h ζ hζ)).sub (mean_harm q ζ hζ)

/-- **The mean is the harmonic function of the marks**, if it has its boundary values off a finite set. -/
theorem read_of_arc (h : normalizedDisk U o.time o.f) (hg : fieldGrowth U M) {S : Set ℂ} (hS : S.Finite)
    (h0 : ∀ a : ℂ, ‖a‖ = 1 → a ∉ S → Tendsto (diff o p q M) (𝓝[D] a) (𝓝 0)) : o.read p M = regular dWin (o.mean q) := by
  rw [read_iff h hg.1 (mean_cont q)]
  obtain ⟨C, hC, h1⟩ := hg.2.2 _ _ h
  obtain ⟨C', hC', h2⟩ := tw_grow (p := p) h
  obtain ⟨C'', hC'', h3⟩ := mean_bdd (o := o) q
  have h4 := disk_vanish (diff_harm (p := p) (q := q) h hg.1) (C := C + C' + C'') (fun z hz => by
    have hl : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith [mem_ball_zero_iff.1 hz]) (by linarith [norm_nonneg z])
    have a1 := h1 z hz
    have a2 := h2 z hz
    have a3 := h3 z hz
    rw [abs_le] at a1 a2 a3 ⊢
    unfold diff
    constructor <;> nlinarith) hS h0
  intro ζ hζ
  have := h4 ζ hζ
  unfold diff at this
  linarith

/-- **`ArcStep` gives `ReadStep`.** -/
theorem readStep_of (H : ArcStep) : ReadStep := by
  intro K G p z E i o M ho hM
  have hv : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, dom G (cutAt K G p z i h) = (lowVisits K G p z).target h i := by
    filter_upwards [ae_restrict_of_ae E.cone, ae_restrict_mem₀ (visited_null E i)] with h h1 h2
    exact ((h1.2 _).2.2.2 i h2).2.2.1
  filter_upwards [H K G p z E i o M ho hM, hM.grow, ho, hv] with h h1 h2 h3 h4
  obtain ⟨S, hS, h5⟩ := h1
  exact read_of_arc h3.2.2.1 (h4.symm ▸ h2) hS h5

end IGBlueprint.Lib.N53_3Fin
