import IGBlueprint.Lib.N65_4FinC2
import IGBlueprint.Lib.N64_4FinHgt

/-!
# Node 65.4, `ContactStep`: behind the joint

`ae_walk`: the front of a comparison is a walk `Wlk` of 59.1 all strands of which lie in a given full set `E`. `root_reading`: the readings of the outward data of a root word
are above `-2`. So the walk has no line stage (`Along.absurd`), and each real point is an inner time of a flow stage (`walk_stage`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N64_5Fin (Trk)

/-- The strands of the walk lie in `E`. -/
def AllIn (E : Set (Word × (Stage × HField))) (k : ℝ) (s : Side) (c : Outward) : Prop :=
  ∀ n, (runOf k [ev s] c n).state.done = false → (runOf k [ev s] c n).state.runs k s.θ →
    ((runOf k [ev s] c n).state.turn k s.θ, ((runOf k [ev s] c n).state.strand k s.θ, shift (runOf k [ev s] c n).state.h (s.θ * chi k))) ∈ E

/-- **The walks of the candidates**, with the strands in `E`. -/
theorem ae_walk {K : ℝ} (hK : 4 < K) {C : Set Sample} (hC : Carrier (dual K) C) {E₀ : Set (Word × (Stage × HField))} (hE₀ : MeasurableSet E₀)
    (hf₀ : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E₀) {w : Word} (hw : w.branching K) {d : Candidate} (hd : d.valid K w) (s : Side) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∃ c N,
      Wlk (dual K) C (clean (w.outerSteps K)) s d.root c (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) (centeredOut (dual K) g)
        (d.stem K w g) (d.front K w g s) N ∧ AllIn E₀ (dual K) s c := by
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  filter_upwards [walk_launchE hK hw hd s hE hf, walk_launchE hK hw hd s hE₀ hf₀, slit_good hK hw hd, N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_state hK hw hd),
    N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_path hK hw hd s)] with g h1 h0 h2 h3 h4 ha
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h3 ha
  have hP : Path (dual K) ((d.slit K w g).stepMean (dual K)) [ev s] (d.slit K w g).state.h := h4 hl
  obtain ⟨hSt, hview⟩ := h2
  have hfit : Fit (dual K) (own K w d) [ev s] (d.slit K w g).state.chart (d.slit K w g).state.past (d.slit K w g).state.w
      (d.slit K w g).state.last := N47_2Fin.fit_mono (hSt.live hl).1 fun i hi => by
    rw [List.mem_singleton.1 hi]; exact List.mem_append_right _ (N47_2Fin.side_mem s)
  set c := d.slit K w g with hc
  set r := N47_2Fin.Pie.root d with hr
  set N := Outward.count (dual K) (c.stepMean (dual K)) [ev s] c.state.h with hN
  have hwalk : d.walks K w g s = (runOf (dual K) [ev s] c N).state.past := rfl
  have hlive : ∀ n < N, (runOf (dual K) [ev s] c n).state.done = false := fun n hn => by
    have h5 : ¬ (runOf (dual K) [ev s] c n).ended [ev s] := Nat.notMem_of_lt_sInf hn
    by_contra h6
    exact h5 (Or.inl (by simpa using h6))
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  change (runOf (dual K) [ev s] c N).state.past.start = _ at a1
  change (runOf (dual K) [ev s] c N).state.past.finish = _ at a2
  change (runOf (dual K) [ev s] c N).state.past.trace ⊆ _ at a3
  change (runOf (dual K) [ev s] c N).state.past.Simple at a4
  have hcont : ContinuousOn (translate (r : ℂ) ∘ c.state.chart) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hfit.geo.cont
  have hinj : InjOn (translate (r : ℂ) ∘ c.state.chart) (runOf (dual K) [ev s] c N).state.past.trace :=
    (N5_2L.translate_injective _).comp_injOn (hfit.geo.inj_seen.mono (Geo.seen_of a3 fun σ x hx hm =>
      (N47_3Fin.run_offV hk (self_turn (ev s)) hfit hP N).1 x (N7_2Fin.ray_ne hx) hm))
  have hfront : d.front K w g s = (runOf (dual K) [ev s] c N).state.past.map (translate (r : ℂ) ∘ c.state.chart) := by
    show (d.walks K w g s).map (d.outward ∘ c.state.chart) = _
    rw [outward_eq hd.1 hd.2.1, hwalk]
  have hstem : d.stem K w g = c.state.past.map (translate (r : ℂ)) := by
    show c.state.past.map d.outward = _
    rw [outward_eq hd.1 hd.2.1]
  rw [root_eq hd.1 hd.2.1]
  exact ⟨c, N,
    { hk := hk
      fit := hfit
      path := hP
      view := hview
      test := fun n hn hr => hT _ _ _ (h1 ha n (ev s) (Wlk.step n hn).2 hr)
      shft := rfl
      stem := hstem
      simple := by rw [hfront]; exact N61_4Fin.map_simple a3 hcont hinj a4
      finish := by
        rw [hfront, (N7_3Fin.map_facts a3 hcont).2.1, a2]
        show translate (r : ℂ) (c.state.chart pole) = pole
        rw [hfit.geo.inf]; rfl
      last := hfront.symm
      live := hlive }, fun n hn hr => h0 ha n (ev s) (Wlk.step n hn).2 hr⟩

/-! ### The readings of a root word -/

/-- **The readings of the outward data of a root word are above `-2`.** -/
theorem root_reading {K : ℝ} (hK : narrow K) (s' s σ : Side) {x : ℝ} (hx : x ≠ 0) : -2 < (clean ((s'.rootWord K).outerSteps K)).reading (dual K) s.θ σ x := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := N64_4Fin.per_facts hK
  unfold Steps.reading
  rw [clean_value (N47_2Fin.outerSteps_valid K _) (by rw [N63_7Fin.outer_changes]; simpa using hx), N63_7Fin.outer_value hK s' hx]
  have e1 : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  have e2 : s.θ * chi (dual K) = -s.sign * (period (dual K) / 4) := by unfold Side.θ; linear_combination -s.sign/2 * e1
  have e3 : s'.rootHeight K - π * chi (dual K) + s.θ * chi (dual K) = N64_4Fin.ht K s' s := by
    rw [e1, e2]
    unfold Side.rootHeight N64_4Fin.ht N64_4Fin.mt
    rw [N64_4Fin.lam_dual hK]
    cases s' <;> cases s <;> simp only [Side.select, Side.sign, reduceCtorEq, ite_true, ite_false] <;> ring
  rw [e3]
  have key : -1 < σ.sign * N64_4Fin.ht K s' s / lam (dual K) := by
    rw [lt_div_iff₀ h1]
    unfold N64_4Fin.ht N64_4Fin.mt
    rw [h3] at h2 ⊢
    have h6 : 0 < (dual K - 2) * lam (dual K) := mul_pos (by linarith) h1
    cases σ <;> cases s' <;> cases s <;> simp only [Side.sign, reduceCtorEq, ite_true, ite_false] <;> nlinarith
  linarith

/-- A walk along the line is at readings of at most `-2`. -/
theorem along_absurd {k : ℝ} {b : Steps} {i : BoundaryTurn} {r : ℝ} {S A : Curve} {t₀ t₁ : ℝ} {F : SphereMap} {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ}
    {θ : ℂ → ℝ} {s : Side} {ξ : ℝ → ℝ} (h : Along k b i r S A t₀ t₁ F q w l f θ s ξ) (hb : ∀ (σ : Side) (x : ℝ), x ≠ 0 → -2 < b.reading k i.θ σ x) : False := by
  obtain ⟨u, hu⟩ := exists_between h.lin.lt_end
  obtain ⟨y, hy, hs, -⟩ := h.real ⟨hu.1, hu.2.le⟩ (hu.2.trans_le h.lin.le_one)
  obtain ⟨hn, -⟩ := h.go ⟨hu.1.le, hu.2⟩ hy hs
  have h1 : ∀ᶠ x in 𝓝[{x | 0 < s.sign * (x - y)}] y, x ≠ 0 := by
    by_cases h0 : y = 0
    · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun x hx e => ?_)
      rw [mem_ofPred_eq, e, h0, sub_zero, mul_zero] at hx; exact lt_irrefl _ hx
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)
  have h2 : (𝓝[{x | 0 < s.sign * (x - y)}] y).NeBot := by
    cases s with
    | left =>
      have : {x : ℝ | 0 < Side.left.sign * (x - y)} = Iio y := by ext x; simp only [Side.sign, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
    | right =>
      have : {x : ℝ | 0 < Side.right.sign * (x - y)} = Ioi y := by ext x; simp only [Side.sign, mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
  obtain ⟨x, h3, h4⟩ := ((show ∀ᶠ x in 𝓝[{x | 0 < s.sign * (x - y)}] y, b.reading k i.θ s x ≤ -2 from hn).and h1).exists
  exact absurd (hb s x h4) (not_lt.2 h3)

/-- **A real point of a walk without line stages** is an inner time of a flow stage. `Y` is a curve which shares a piece with the walk `A`. -/
theorem walk_stage {k : ℝ} {C : Set Sample} {b : Steps} {s σ : Side} {r : ℝ} {c : Outward} {ω : HField} {S A Y : Curve} {N : ℕ} {E : Set (Word × (Stage × HField))}
    {t y p q p' q' : ℝ} {ρ : ℝ → ℝ} (h : Wlk k C b s r c (shift ω (s.θ * chi k)) ω S A N) (hE : AllIn E k s c) (hb : ∀ (σ : Side) (x : ℝ), x ≠ 0 → -2 < b.reading k s.θ σ x)
    (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hρ : Trk id A p q Y p' q' ρ) (ht : t ∈ Ioo p q) : HasStage E k s σ ω Y (ρ t) y := by
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨hρ.hu.1.trans_lt ht.1, ht.2.trans_le hρ.hv.2⟩
  obtain ⟨n, hn, T, T', h0, h1, htT, hAt, hd, hS⟩ := h.ico N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨htI.1.le, htI.2⟩
  rcases hS with ⟨hr, f₀, θ₀, q₀, κ, hq₀, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
  swap
  · exact (along_absurd hL hb).elim
  have hT : T < t := by
    refine lt_of_le_of_ne htT.1 fun e => ?_
    subst e
    obtain ⟨m, rfl, hd', hr', T₀, hT₀, f', θ', q', ξ, hL⟩ := h.before hn.le htI.1 htI.2.le hAt hr
    exact along_absurd hL hb
  obtain ⟨x, hx, h2, h3, h4⟩ := hF.hit ⟨hT, htT.2.le⟩ htI.2 hy hσ
  obtain ⟨f, θ, Q, hQ, hpos, hfld⟩ := h.pos hd hAt
  set X := (runOf k [ev s] c n).state.strand k s.θ with hX
  have hreg := hF.ok.reg
  have hi := inj_path h.hk hF.pos hF.ok
  have hc : ContinuousOn (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) X.path.trace :=
    ((N5_2.continuous_translate _).comp_continuousOn hpos.fit.geo.cont).mono (N4_1.trace_path_subset hreg.gen)
  have hTT : T < T' := htT.1.trans_lt htT.2
  obtain ⟨ζ, hζ⟩ := map_param h.simple h0 hTT h1 hc hi (reg_simple hreg hF.ok.pos) hm
  have hζ' : Trk (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) X.path 0 1 A T T' ζ :=
    ⟨zero_lt_one, N47_2Fin.mem0, N47_2Fin.mem1, ⟨h0, hTT.le.trans h1⟩, ⟨h0.trans hTT.le, h1⟩, hζ.cont, hζ.mono, hζ.zero, hζ.one, hζ.run⟩
  obtain ⟨a₁, b₁, a₂, b₂, ψ, hψ, hψI⟩ := trk_strand hζ' hρ ⟨hT, htT.2⟩ ht
  have hvm : x ∉ (turnW k (runOf k [ev s] c n).state.w ((ev s).θ - (runOf k [ev s] c n).state.last)).marks := fun hm' =>
    (hF.ok.visit _ (hF.clk.pos ⟨hT, htT.2.le⟩ htI.2) (hF.time_le ⟨hT, htT.2.le⟩ htI.2) σ x hx h2).1 (site_of_mark hF.ord hx hm')
  have hfree : realPt (y - r) ∉ Q.trace := by rw [hQ, ← hq₀, ← h3]; exact h4
  have hs0 : turnAngle s σ 0 = s.θ := turn_none s σ
  obtain ⟨r₁, ε, κ', hst⟩ := stage_at (E := E) (φ := turnAngle s σ 0) (g := ω) (by rw [hs0, hfld]; exact hE n hd hr) hpos.plate
    (by rw [hs0, hfld]; exact h.test n hd hr) (Hull.of_geo hpos.fit.geo) hpos.eq hi h3 hfree hx hvm hψ hψI
    ((hρ.run t (Ioo_subset_Icc_self ht)).trans hy)
  exact ⟨0, _, _, _, _, _, _, _, _, _, hst⟩

end IGBlueprint.Lib.N65_4Fin
