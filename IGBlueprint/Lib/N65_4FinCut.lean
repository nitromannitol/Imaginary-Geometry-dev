import IGBlueprint.Lib.N65_4FinStd
import IGBlueprint.Lib.N59_1FinTrk

/-!
# Node 65.4: what holds almost surely behind the cuts of 65.1

`ae_ready`: for countably many candidates `c` and turns `τ`, fixed before the sample, the stage behind the cut `shiftT L.log τ` of the slit `L` of `c` is in the position
`Stand`, and the strands with the angles `turnAngle s σ m` are `Tested` and have the visits of `Vis` on the side `σ` of the turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin (Fit Path atStage_succ St)
open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing moved_valid profile_valid slit_inv slit_ae slit_state slit_permits live_of_available side_mem)
open IGBlueprint.Lib.N47_3Fin (shiftT after pre pre_launch)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open QuantumZipper (Hbar)

/-- **The position behind a cut.** -/
theorem cut_stand {k : ℝ} (hk : flowing k) {b : Steps} {r : ℝ} {ct : BoundaryTurn} {L : Outward} {ω : HField}
    (hfit : Fit k (b.moved r) [ct] L.state.chart L.state.past L.state.w L.state.last) (hP : Path k (L.stepMean k) [ct] L.state.h)
    (hv : ∃ f θ, View k (translate (r : ℂ)) L ω f θ) (n : ℕ) (hd : (runOf k [ct] L n).state.done = false) :
    ∃ f θ q, q.trace = L.state.past.trace ∪ L.state.chart '' (runOf k [ct] L n).state.past.trace ∧
      Stand k b r ct (L.state.chart ∘ (runOf k [ct] L n).state.chart) q (runOf k [ct] L n).state.w (runOf k [ct] L n).state.last
        (runOf k [ct] L n).state.h ω f θ := by
  have hviews : ∀ n, ∃ f θ, View k (translate (r : ℂ) ∘ L.state.chart) (runOf k [ct] L n) ω f θ := fun n => by
    induction n with
    | zero =>
      obtain ⟨f, θ, h1⟩ := hv
      exact ⟨f, θ, view_start h1⟩
    | succ n ih =>
      obtain ⟨f, θ, h1⟩ := ih
      rw [show runOf k [ct] L (n + 1) = (runOf k [ct] L n).step k [ct] from atStage_succ n]
      exact view_step (hP.launch n) h1
  obtain ⟨f, θ, h1⟩ := hviews n
  obtain ⟨q, hq, hF⟩ := (N47_3Fin.run_offV hk (self_turn ct) hfit hP n).2 hd
  exact ⟨f, θ, q, hq, hF, h1.eq, h1.plate, h1.tame, h1.fld⟩

/-- **The walks behind the cut of 65.1.** -/
theorem slit_ready {K : ℝ} {w : Word} {d : Candidate} (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {τ : BoundaryTurn} {s : Side}
    (hτ : τ.valid) (hs : τ.θ = s.θ) : ∀ᵐ g ∂w.field K, d.available K w g → let L := d.slit K w g
      ∀ n, (runOf (dual K) [shiftT L.log τ] L n).state.done = false → ∃ f θ q,
        q.trace = L.state.past.trace ∪ L.state.chart '' (runOf (dual K) [shiftT L.log τ] L n).state.past.trace ∧
        Stand (dual K) (clean (w.outerSteps K)) (N47_2Fin.Pie.root d) (shiftT L.log τ) (L.state.chart ∘ (runOf (dual K) [shiftT L.log τ] L n).state.chart) q
          (runOf (dual K) [shiftT L.log τ] L n).state.w (runOf (dual K) [shiftT L.log τ] L n).state.last
          (runOf (dual K) [shiftT L.log τ] L n).state.h (centeredOut (dual K) g) f θ := by
  have hk := dual_flowing hK
  have hv : BoundaryPlan.valid [τ] := ⟨by simp, fun i hi => by rw [List.mem_singleton.1 hi]; exact hτ, fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le⟩
  have := N42_1Fin.prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have h1 : ∀ m, _ := fun m => (inv_runL hk hv hI ((slit_permits hK hw hd).mono fun h a hl i hi => by
    rw [List.mem_singleton.1 hi]
    intro σ x hx hm
    have h2 := a hl _ (side_mem s) σ x hx hm
    unfold Steps.reading at h2 ⊢
    rw [hs]; exact h2) m).2
  filter_upwards [slit_ae hK hw hd (ae_all_iff.2 h1), slit_ae hK hw hd (slit_state hK hw hd), slit_good hK hw hd] with g a1 a2 a3 ha
  have hl := live_of_available (K := K) (w := w) a2 ha
  have hP : Path (dual K) ((d.slit K w g).stepMean (dual K)) [shiftT (d.slit K w g).log τ] (d.slit K w g).state.h :=
    ⟨fun m => (a1 m hl).1, fun m => pre_launch.1 (a1 m hl).2⟩
  obtain ⟨hSt, hview⟩ := a3
  have hF := (hSt.live hl).1
  have hfit : Fit (dual K) (own K w d) [shiftT (d.slit K w g).log τ] (d.slit K w g).state.chart (d.slit K w g).state.past (d.slit K w g).state.w
      (d.slit K w g).state.last := by
    refine ⟨hF.geo, hF.ord, hF.vis, hF.flank.imp fun _ hS => ⟨hS.1, fun s' x hx hn hq i hi => ?_⟩, hF.mrk⟩
    rw [List.mem_singleton.1 hi, show (shiftT (d.slit K w g).log τ).θ = s.θ from hs]
    exact hS.2 s' x hx hn hq _ (List.mem_append_right _ (side_mem s))
  exact cut_stand hk hfit hP hview

/-- **The visits of the turned strands.** -/
theorem slit_visAt {K : ℝ} {w : Word} {d : Candidate} (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {τ : BoundaryTurn} {s σ : Side}
    (hτ : τ.valid) (hs : τ.θ = s.θ) {φ : ℝ} (hφ : 0 ≤ σ.sign * (φ - τ.θ)) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ m, VisAt (dual K) φ σ (runOf (dual K) [shiftT (d.slit K w g).log τ] (d.slit K w g) m) := by
  have hk := dual_flowing hK
  have hv : BoundaryPlan.valid [τ] := ⟨by simp, fun i hi => by rw [List.mem_singleton.1 hi]; exact hτ, fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le⟩
  have := N42_1Fin.prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have h1 := inv_visAt (φ := φ) hk hv hI ((slit_permits hK hw hd).mono fun h a hl i hi => by
    rw [List.mem_singleton.1 hi]
    intro σ x hx hm
    have h2 := a hl _ (side_mem s) σ x hx hm
    unfold Steps.reading at h2 ⊢
    rw [hs]; exact h2) (List.mem_singleton_self τ) hφ
  filter_upwards [slit_ae hK hw hd h1, slit_ae hK hw hd (slit_state hK hw hd)] with g a1 a2 ha
  exact a1 (live_of_available (K := K) (w := w) a2 ha)

/-- What holds behind the cut `ct` of the slit `L`. -/
structure Ready (k : ℝ) (C : Set Sample) (b : Steps) (r : ℝ) (ω : HField) (L : Outward) (ct i : BoundaryTurn) : Prop where
  stand : let o := Outward.atStage k (L.stepMean k) [ct, i] L.state.h 1
    o.state.done = false → ∃ f θ q, q.trace = L.state.past.trace ∪ L.state.chart '' o.state.past.trace ∧
      Stand k b r ct (L.state.chart ∘ o.state.chart) q o.state.w o.state.last o.state.h ω f θ
  test : let o := Outward.atStage k (L.stepMean k) [ct, i] L.state.h 1
    ∀ (s σ : Side) (m : ℕ), 0 ≤ σ.sign * (turnAngle s σ m - ct.θ) → o.state.runs k (turnAngle s σ m) →
      Tested k C (o.state.turn k (turnAngle s σ m)) (o.state.strand k (turnAngle s σ m)) (shift o.state.h (turnAngle s σ m * chi k)) ∧
      Vis k σ (o.state.turn k (turnAngle s σ m)) (o.state.strand k (turnAngle s σ m))

theorem ae_ready {K : ℝ} {w : Word} (hK : 4 < K) (hw : w.branching K) {C : Set Sample} (hC : Carrier (dual K) C) {B : Set Candidate} (hB : B.Countable)
    (hv : ∀ c ∈ B, c.valid K w) {D : Set BoundaryTurn} (hD : D.Countable) (hDv : ∀ τ ∈ D, τ.valid ∧ ∃ s : Side, τ.θ = s.θ ∧ τ.atTie = s) :
    ∀ᵐ g ∂w.field K, ∀ c ∈ B, c.available K w g → ∀ τ ∈ D, ∀ i : BoundaryTurn,
      Ready (dual K) C (clean (w.outerSteps K)) (N47_2Fin.Pie.root c) (centeredOut (dual K) g) (c.slit K w g) (shiftT (c.slit K w g).log τ) i := by
  have hk := dual_flowing hK
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  have key : ∀ᵐ g ∂w.field K, ∀ c ∈ B, ∀ τ ∈ D, ∀ (s σ : Side) (m : ℕ), 0 ≤ σ.sign * (turnAngle s σ m - τ.θ) → c.available K w g →
      ∀ n, VisAt (dual K) (turnAngle s σ m) σ (runOf (dual K) [shiftT (c.slit K w g).log τ] (c.slit K w g) n) := by
    refine (ae_ball_iff hB).2 fun c hc => (ae_ball_iff hD).2 fun τ hτ => ?_
    obtain ⟨h1, s₀, h2, -⟩ := hDv τ hτ
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ae_all_iff.2 fun m => ?_
    by_cases hφ : 0 ≤ σ.sign * (turnAngle s σ m - τ.θ)
    · filter_upwards [slit_visAt hK hw (hv c hc) h1 h2 hφ] with g hg _ using hg
    · exact Eventually.of_forall fun g h => absurd h hφ
  have key2 : ∀ᵐ g ∂w.field K, ∀ c ∈ B, ∀ τ ∈ D, c.available K w g → _ :=
    (ae_ball_iff hB).2 fun c hc => (ae_ball_iff hD).2 fun τ hτ => by
      obtain ⟨h1, s₀, h2, -⟩ := hDv τ hτ
      exact slit_ready hK hw (hv c hc) h1 h2
  filter_upwards [ae_witness hK hw hB hv hD hDv hE hf, key, key2] with g a1 a2 a3 c hc ha τ hτ i
  refine ⟨?_, ?_⟩
  · rw [first_stage]; exact a3 c hc τ hτ ha 1
  · intro o s σ m hφ hr
    refine ⟨hT _ _ _ (a1 c hc ha τ hτ s σ m i hr), ?_⟩
    revert hr
    show VisAt (dual K) (turnAngle s σ m) σ o
    rw [show o = Outward.atStage (dual K) ((c.slit K w g).stepMean (dual K)) [shiftT (c.slit K w g).log τ] (c.slit K w g).state.h 1 from first_stage ..]
    exact a2 c hc τ hτ s σ m hφ ha 1

end IGBlueprint.Lib.N65_4Fin
