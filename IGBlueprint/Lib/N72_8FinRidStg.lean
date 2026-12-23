import IGBlueprint.Lib.N72_8FinRidCar
import IGBlueprint.Lib.N72_8FinGoiDefs
import IGBlueprint.Lib.N72_6FinWlkCov
import IGBlueprint.Lib.N29_12FinLoc

/-!
# Node 72.8, `RideStep`: a flow stage on the clock of its strand

`exists_clk`: a curve which runs through the points of an injective path of a simple curve. `Go`, `stage_go`: a flow stage with a positive time: the walk is the image of the
strand under the chart, on the clock of the strand. `Go.up`: over the half-plane the strand is over the half-plane. `rides_near`: **a walk which is near one time the image
of a good strand rides on it.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_6Fin (stg cut_at)
open IGBlueprint.Lib.N72_8Fin.Goi (Rides)
open QuantumZipper (Hbar)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {C : Set Sample} {R : Curve} {n : ℕ} {T T' : ℝ} {i : BoundaryTurn}

/-- **The clock of an injective path on a simple curve.** -/
theorem exists_clk (hR : R.Simple) {γ : ℝ → Sph} {a c : ℝ} (hac : a ≤ c) (hγ : ContinuousOn γ (Icc a c)) (hi : InjOn γ (Icc a c)) (hT : 0 ≤ T) (hT' : T' ≤ 1)
    (hr : ∀ s ∈ Icc a c, ∃ t ∈ Icc T T', R.run t = γ s) (h0 : R.run T = γ a) :
    ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc a c) ∧ StrictMonoOn κ (Icc a c) ∧ κ a = T ∧ ∀ s ∈ Icc a c, κ s ∈ Icc T T' ∧ R.run (κ s) = γ s := by
  have hTT : T ≤ T' := by obtain ⟨t, ht, -⟩ := hr a ⟨le_rfl, hac⟩; exact ht.1.trans ht.2
  have hRI : InjOn R.run (Icc T T') := hR.mono (Icc_subset_Icc hT hT')
  set κ : ℝ → ℝ := fun s => Function.invFunOn R.run (Icc T T') (γ s) with hκ
  have k1 : ∀ s ∈ Icc a c, κ s ∈ Icc T T' ∧ R.run (κ s) = γ s := fun s hs => by
    have h1 : γ s ∈ R.run '' Icc T T' := hr s hs
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have k2 : ContinuousOn κ (Icc a c) :=
    (N66_1Fin.cont_inv isCompact_Icc (N17_2Window.continuous_run R).continuousOn hRI).comp hγ fun s hs => hr s hs
  have k3 : κ a = T := hRI (k1 a ⟨le_rfl, hac⟩).1 ⟨le_rfl, hTT⟩ ((k1 a ⟨le_rfl, hac⟩).2.trans h0.symm)
  have k4 : InjOn κ (Icc a c) := fun s hs s' hs' e => hi hs hs' (by rw [← (k1 s hs).2, ← (k1 s' hs').2, e])
  refine ⟨κ, k2, ?_, k3, k1⟩
  rcases hac.eq_or_lt with rfl | hlt
  · intro s hs s' hs' hss
    exact absurd (hs'.2.trans hs.1) (not_le.2 hss)
  rcases k2.strictMonoOn_of_injOn_Icc' hac k4 with h1 | h1
  · exact h1
  · have := h1 ⟨le_rfl, hac⟩ ⟨hac, le_rfl⟩ hlt
    rw [k3] at this
    exact absurd (k1 c ⟨hac, le_rfl⟩).1.1 (not_le.2 this)

/-- **A flow stage with a positive time `S`.** On `[T, T']` the walk is the image of the strand `X` under the chart `f` of the complement of its past. -/
structure Go (R : Curve) (T T' : ℝ) (f : SphereMap) (X : Stage) (S : ℝ≥0∞) : Prop where
  zero_le : 0 ≤ T
  lt : T < T'
  le_one : T' ≤ 1
  life : S ≤ X.life
  start : R.run T = f (pt 0)
  hit : ∀ t ∈ Ioo T T', ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < S ∧ R.run t = f (pt (X.η s))
  last : ∀ s : ℝ≥0, S = s → R.run T' = f (pt (X.η s))
  top : S = ⊤ → R.run T' = f pole
  clk : ∀ s₁ : ℝ≥0, (s₁ : ℝ≥0∞) ≤ S → ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc 0 s₁) ∧ StrictMonoOn κ (Icc 0 s₁) ∧ κ 0 = T ∧
    ∀ s ∈ Icc (0 : ℝ) s₁, κ s ∈ Icc T T' ∧ R.run (κ s) = f (pt (X.η s.toNNReal))

/-- **A flow stage goes along its strand.** -/
theorem stage_go (hk : flowing k) (P : Path k b u h) (hR : R.Simple) (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some i)
    (hr : (stg k b u h n).state.runs k i.θ) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : (stg k b u h (n + 1)).state.past = R.part 0 T')
    (hpos : 0 < ftime (stg k b u h n) k i) :
    ∃ T ∈ Ico 0 T', (stg k b u h n).state.past = R.part 0 T ∧ Go R T T' (stg k b u h n).state.chart ((stg k b u h n).state.strand k i.θ) (ftime (stg k b u h n) k i) := by
  set c := stg k b u h n with hc
  have hdone : c.state.done = false := hr.1
  have hiu : i ∈ u := List.mem_of_getElem? hi
  have hfit := ((P.st n).live hdone).1
  change Fit k b u c.state.chart c.state.past c.state.w c.state.last at hfit
  have hg := hfit.geo
  have hs := (P.launch n i hi hr).ok
  change StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ) at hs
  set X := c.state.strand k i.θ with hX
  have hreg := hs.reg
  set S := ftime c k i with hS
  have hSl : S ≤ X.life := min_le_right _ _
  have hsim := N59_1Fin.reg_simple hreg hs.pos
  -- the piece
  obtain ⟨Q, hP, hQs, hQ0, hQi, hQm, hQm', hQ1, hQ2⟩ : ∃ Q : Curve, (stg k b u h (n + 1)).state.past = c.state.past.join (Q.map c.state.chart) ∧
      Q.trace ⊆ closure half ∧ Q.start = pt 0 ∧ Q.Simple ∧ (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ S → pt (X.η s) ∈ Q.trace) ∧
      (∀ p ∈ Q.trace, (p = pole ∧ S = ⊤) ∨ ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ S ∧ p = pt (X.η s)) ∧ (∀ s : ℝ≥0, S = s → Q.finish = pt (X.η s)) ∧ (S = ⊤ → Q.finish = pole) := by
    rw [show stg k b u h (n + 1) = c.step k u from atStage_succ n, step_flow hd hi hr]
    rcases lt_or_eq_of_le (le_top : S ≤ ⊤) with ht | ht
    · set t := S.toNNReal with htd
      have hSt : S = t := (ENNReal.coe_toNNReal ht.ne).symm
      have ht0 : 0 < t := ENNReal.coe_pos.1 (hSt ▸ hpos)
      have htl : (t : ℝ≥0∞) ≤ X.life := hSt ▸ hSl
      have hg' := hreg.geo ht0 htl
      obtain ⟨Z, hZ, hZr⟩ := hreg.segment_eq t
      refine ⟨X.segment t, by rw [flow_fin ht], hg'.sub, hg'.start, hg'.simple ?_, fun s hs => mem_segment hreg t (ENNReal.coe_le_coe.1 (hSt ▸ hs)), fun p hp => ?_, fun s hs => ?_, fun h => absurd h ht.ne⟩
      · refine ⟨_, mem_segment hreg t (r := 0) bot_le, _, mem_segment hreg t (r := t) le_rfl, fun e => ?_⟩
        exact ht0.ne (hreg.inj htl (by simp) (OnePoint.coe_injective e).symm).symm
      · obtain ⟨s, hs, rfl⟩ := segment_pt hreg t hp
        exact Or.inr ⟨s, by rw [hSt]; exact ENNReal.coe_le_coe.2 hs, rfl⟩
      · have e : s = t := by rw [hSt] at hs; exact (ENNReal.coe_inj.1 hs).symm
        rw [e, hZ, N4_3Rep.finish_ofRaw, hZr]
        simp
    · have hl : X.life = ⊤ := top_le_iff.1 (ht ▸ hSl)
      obtain ⟨-, h2, -, -, -⟩ := hreg.path_facts hs.pos hl
      refine ⟨X.path, by rw [flow_top ht], N4_1.trace_path_subset hreg.gen, N4_3Start.path_start hreg.gen, hsim, fun s _ => ?_, fun p hp => ?_, fun s hs => absurd (ht.symm.trans hs) (by simp), fun _ => h2⟩
      · obtain ⟨τ, D, hrun⟩ := N62_8Fin.stage_clock hreg hs.pos 0
        obtain ⟨r, hr, e⟩ := D.surj s (by rw [hl]; exact ENNReal.coe_lt_top)
        exact ⟨r, ⟨hr.1, hr.2.le⟩, by rw [hrun r hr, e]⟩
      · rcases path_pt hreg.gen hl hp with rfl | ⟨r, rfl⟩
        · exact Or.inl ⟨rfl, ht⟩
        · exact Or.inr ⟨r, by rw [ht]; exact le_top, rfl⟩
  obtain ⟨T, hT0, hT1, hT2, hinj⟩ := cut_at P hR hdone h0 h1 hT hP hQs hQ0 hQi fun σ x hx hm => by
    rcases hQm' _ hm with ⟨h2, -⟩ | ⟨s, hs', h2⟩
    · exact absurd h2 (OnePoint.coe_ne_infty _)
    · exact hfit.exp_strand hk.1 hiu hs (hs'.trans hSl) hx (OnePoint.coe_injective h2).symm
  change c.state.past = R.part 0 T at hT1
  change InjOn c.state.chart Q.trace at hinj
  change Q.map c.state.chart = R.part T T' at hT2
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hQs hg.cont
  have e0 : R.run T = c.state.chart (pt 0) := by
    rw [← hQ0, ← m1, hT2]; exact (N47_3Fin.run_part_zero ..).symm
  have e1 : R.run T' = c.state.chart Q.finish := by
    rw [← m2, hT2]; exact (N47_3Fin.run_part_one ..).symm
  have e2 : c.state.chart '' Q.trace = R.run '' Icc T T' := by
    rw [← m3, hT2, N47_3Fin.trace_part R hT0.1 hT0.2.le h1]
  have hη0 : X.η 0 = 0 := hreg.gen.1.1
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT0.1, hT0.2.le.trans h1⟩
  refine ⟨T, hT0, hT1, ⟨hT0.1, hT0.2, h1, hSl, e0, fun t ht => ?_, fun s hs => by rw [e1, hQ1 s hs], fun hs => by rw [e1, hQ2 hs], fun s₁ hs₁ => ?_⟩⟩
  · obtain ⟨p, hp, h2⟩ : R.run t ∈ c.state.chart '' Q.trace := e2 ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hT0.1.trans ht.1.le, ht.2.le.trans h1⟩
    rcases hQm' p hp with ⟨rfl, h3⟩ | ⟨s, hs', rfl⟩
    · exact absurd (hR htI ⟨h0, h1⟩ (h2.symm.trans (by rw [e1, hQ2 h3]))) ht.2.ne
    refine ⟨s, pos_iff_ne_zero.2 fun e => ?_, lt_of_le_of_ne hs' fun e => ?_, h2.symm⟩
    · rw [e, hη0] at h2
      exact absurd (hR htI hTI (h2.symm.trans e0.symm)) ht.1.ne'
    · exact absurd (hR htI ⟨h0, h1⟩ (h2.symm.trans (by rw [e1, hQ1 s e.symm]))) ht.2.ne
  · have hs₁' : ∀ s ∈ Icc (0 : ℝ) s₁, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ S := fun s hs =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hs₁
    refine exists_clk hR s₁.coe_nonneg ?_ (fun s hs s' hs' e => ?_) hT0.1 h1 (fun s hs => ?_) (by rw [Real.toNNReal_zero, hη0]; exact e0)
    · refine (hg.cont.mono hQs).comp (OnePoint.continuous_coe.comp (hreg.cont.comp continuous_real_toNNReal)).continuousOn fun s hs => hQm _ (hs₁' s hs)
    · have h2 := hreg.inj ((hs₁' s hs).trans hSl) ((hs₁' s' hs').trans hSl) (OnePoint.coe_injective (hinj (hQm _ (hs₁' s hs)) (hQm _ (hs₁' s' hs')) e))
      exact (Real.toNNReal_eq_toNNReal_iff hs.1 hs'.1).1 h2
    · have h2 : c.state.chart (pt (X.η s.toNNReal)) ∈ R.run '' Icc T T' := e2 ▸ ⟨_, hQm _ (hs₁' s hs), rfl⟩
      exact h2

/-- **Over the half-plane the strand is over the half-plane.** -/
theorem Go.up {f : SphereMap} {X : Stage} {S : ℝ≥0∞} {v : Word} (G : Go R T T' f X S) (hR : R.Simple) (hX : Reg v X) (hg : N42_1Fin.Geo f (R.part 0 T)) {t : ℝ} (ht : t ∈ Ioc T T')
    {s : ℝ≥0} (hs0 : 0 < s) (hs : (s : ℝ≥0∞) ≤ X.life) (e : R.run t = f (pt (X.η s))) (hH : R.run t ∈ half) : X.η s ∈ H := by
  have h1 : 0 ≤ (X.η s).im := hX.gen.2.1 s hs
  refine lt_of_le_of_ne h1 fun e' => ?_
  have h3 : X.η s = ((X.η s).re : ℂ) := Complex.ext rfl (by rw [← e']; simp)
  have h4 : (X.η s).re ≠ 0 := fun e' => by
    rw [e', Complex.ofReal_zero, ← hX.gen.1.1] at h3
    exact hs0.ne' (hX.inj hs (by simp) h3)
  obtain ⟨σ, hσ⟩ := N19_2.exists_side h4
  have h5 : R.run t = f (realPt (X.η s).re) := by rw [e]; exact congrArg f (congrArg _ h3)
  rcases hg.bd σ _ hσ with h6 | ⟨y, -, h6⟩
  · rw [← h5, N47_3Fin.trace_part R le_rfl G.zero_le (G.lt.le.trans G.le_one)] at h6
    obtain ⟨t', ht', h7⟩ := h6
    have := hR ⟨ht'.1, ht'.2.trans (G.lt.le.trans G.le_one)⟩ ⟨G.zero_le.trans ht.1.le, ht.2.trans G.le_one⟩ h7
    exact absurd ht'.2 (not_le.2 (this ▸ ht.1))
  · rw [h5, h6] at hH
    exact N7_3Fin.realPt_not_half y hH

/-- **A walk which is near one time the image of a good strand rides on it.** -/
theorem rides_near {l : WordLog} {v : Word} {X : Stage} {g G : HField} {f : ℂ → ℂ} {β : ℂ → ℝ} {θ : ℝ} {s₀ : ℝ≥0} {t₀ : ℝ} (hD : Rode k C u l v X g) (hP : Plate f β)
    (hg : g = shift (coordField hWin f β (chi k) G) (θ * chi k)) (hR : R.Simple) (h0 : 0 < s₀) (hl : (s₀ : ℝ≥0∞) < X.life) (hH : X.η s₀ ∈ H) (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (h1 : R.run t₀ = pt (f (X.η s₀))) (hn : ∀ᶠ s : ℝ in 𝓝 (s₀ : ℝ), ∃ t ∈ Icc (0 : ℝ) 1, R.run t = pt (f (X.η s.toNNReal)))
    (hlt : ∃ᶠ s : ℝ in 𝓝[<] (s₀ : ℝ), ∃ t ∈ Icc (0 : ℝ) t₀, R.run t = pt (f (X.η s.toNNReal))) : Rides C k θ G R t₀ := by
  have hreg := hD.base.reg
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H _ hH
  have hηc : Continuous fun s : ℝ => X.η s.toNNReal := hreg.cont.comp continuous_real_toNNReal
  have hs₀ : (s₀ : ℝ).toNNReal = s₀ := Real.toNNReal_coe
  have hl' : ∀ᶠ s : ℝ in 𝓝 (s₀ : ℝ), ENNReal.ofReal s < X.life := by
    refine (ENNReal.continuous_ofReal.tendsto (s₀ : ℝ)).eventually (Iio_mem_nhds ?_)
    rw [ENNReal.ofReal_coe_nnreal]; exact hl
  have e1 : ∀ᶠ s : ℝ in 𝓝 (s₀ : ℝ), X.η s.toNNReal ∈ ball (X.η s₀) ρ ∧ (∃ t ∈ Icc (0 : ℝ) 1, R.run t = pt (f (X.η s.toNNReal))) ∧ 0 < s ∧ ENNReal.ofReal s < X.life := by
    refine (hηc.continuousAt.eventually ?_).and (hn.and ((lt_mem_nhds (NNReal.coe_pos.2 h0)).and hl'))
    show ∀ᶠ y in 𝓝 (X.η (s₀ : ℝ).toNNReal), y ∈ ball (X.η s₀) ρ
    rw [hs₀]; exact ball_mem_nhds _ hρ
  obtain ⟨δ, hδ, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set ε₁ := δ / 2 with hε₁
  have hε₁0 : 0 < ε₁ := half_pos hδ
  have e3 : ∀ s ∈ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁), X.η s.toNNReal ∈ ball (X.η s₀) ρ ∧ (∃ t ∈ Icc (0 : ℝ) 1, R.run t = pt (f (X.η s.toNNReal))) ∧ 0 < s ∧ ENNReal.ofReal s < X.life :=
    fun s hs => e2 s (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  -- the clock
  set κ : ℝ → ℝ := fun s => Function.invFunOn R.run (Icc 0 1) (pt (f (X.η s.toNNReal))) with hκ
  have k1 : ∀ s ∈ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁), κ s ∈ Icc (0 : ℝ) 1 ∧ R.run (κ s) = pt (f (X.η s.toNNReal)) := fun s hs => by
    have h1 : pt (f (X.η s.toNNReal)) ∈ R.run '' Icc 0 1 := (e3 s hs).2.1
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have k2 : ContinuousOn κ (Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁)) := by
    refine (N66_1Fin.cont_inv isCompact_Icc (N17_2Window.continuous_run R).continuousOn hR).comp (t := R.run '' Icc 0 1) ?_ fun s hs => (e3 s hs).2.1
    exact OnePoint.continuous_coe.comp_continuousOn ((hP.hol.continuousOn.comp hηc.continuousOn fun s hs => hball (e3 s hs).1))
  have m0 : (s₀ : ℝ) ∈ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁) := ⟨by linarith, by linarith⟩
  have k3 : κ s₀ = t₀ := hR (k1 _ m0).1 (Ioo_subset_Icc_self ht) (by rw [(k1 _ m0).2, h1, hs₀])
  have k4 : InjOn κ (Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁)) := fun s hs s' hs' e => by
    have h2 : f (X.η s.toNNReal) = f (X.η s'.toNNReal) := OnePoint.coe_injective (by
      show pt _ = pt _
      rw [← (k1 s hs).2, ← (k1 s' hs').2, e])
    have h3 := hreg.inj (show ((s.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ X.life from (e3 s hs).2.2.2.le) (show ((s'.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ X.life from (e3 s' hs').2.2.2.le)
      (hP.inj (hball (e3 s hs).1) (hball (e3 s' hs').1) h2)
    exact (Real.toNNReal_eq_toNNReal_iff (e3 s hs).2.2.1.le (e3 s' hs').2.2.1.le).1 h3
  have k5 : StrictMonoOn κ (Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁)) := by
    rcases k2.strictMonoOn_of_injOn_Icc' (by linarith) k4 with h2 | h2
    · exact h2
    · exfalso
      obtain ⟨s, ⟨t, ht1, ht2⟩, hs⟩ := (hlt.and_eventually (Ioo_mem_nhdsLT (show (s₀ : ℝ) - ε₁ < s₀ by linarith))).exists
      have hsI : s ∈ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁) := ⟨hs.1.le, by linarith [hs.2]⟩
      have h3 := h2 hsI m0 hs.2
      have h4 : κ s = t := hR (k1 s hsI).1 ⟨ht1.1, ht1.2.trans ht.2.le⟩ ((k1 s hsI).2.trans ht2.symm)
      rw [k3, h4] at h3
      exact absurd ht1.2 (not_le.2 h3)
  have hκc : ContinuousAt κ s₀ := k2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ', hδ', e4⟩ := Metric.eventually_nhds_iff_ball.1 (hκc.eventually (by rw [k3]; exact Ioo_mem_nhds ht.1 ht.2) : ∀ᶠ s in 𝓝 (s₀ : ℝ), κ s ∈ Ioo (0 : ℝ) 1)
  set ε := min ε₁ (δ' / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁0 (half_pos hδ')
  have hI : Icc ((s₀ : ℝ) - ε) (s₀ + ε) ⊆ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁) := Icc_subset_Icc (by linarith [min_le_left ε₁ (δ' / 2)]) (by linarith [min_le_left ε₁ (δ' / 2)])
  have hlow : (s₀ : ℝ) - ε ∈ Icc ((s₀ : ℝ) - ε) (s₀ + ε) := ⟨le_rfl, by linarith⟩
  have hhigh : (s₀ : ℝ) + ε ∈ Icc ((s₀ : ℝ) - ε) (s₀ + ε) := ⟨by linarith, le_rfl⟩
  have hpts : points (win (ball (X.η s₀) ρ)) = ball (X.η s₀) ρ := isOpen_ball.interior_eq
  have hup : win (ball (X.η s₀) ρ) ≤ hWin := by
    show points (win (ball (X.η s₀) ρ)) ⊆ points hWin
    rw [hpts]; exact hball
  refine ⟨v, X, g, f, β, s₀, ρ, ε, κ,
    { ready := hD.base.ready, reg := hreg, rad := hρ, eps := hε0, low := by linarith [(e3 _ (hI hlow)).2.2.1], high := (e3 _ (hI hhigh)).2.2.2
      good := ?_
      up := by rw [hs₀]; exact hball
      diff := by rw [hs₀]; exact hP.hol.mono hball
      inj := by rw [hs₀]; exact hP.inj.mono hball
      maps := by rw [hs₀]; exact fun z hz => hP.up (hball hz)
      lift := by rw [hs₀]; exact ⟨hP.lift.1.mono hball, fun z hz => hP.lift.2 z (hball hz)⟩
      fld := ?_
      cont := k2.mono hI
      mono := k5.mono hI
      mem := fun s hs => e4 s (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1, min_le_right ε₁ (δ' / 2)], by linarith [hs.2, min_le_right ε₁ (δ' / 2)]⟩)
      at_ := k3
      run := fun s hs => ⟨by rw [hs₀]; exact (e3 s (hI hs)).1, (k1 s (hI hs)).2⟩ }⟩
  · filter_upwards [hD.ae] with s hs hs'
    obtain ⟨-, -, a1, a2⟩ := e3 s (hI (Ioo_subset_Icc_self hs'))
    exact hs (Real.toNNReal_pos.2 a1) a2
  · rw [hs₀, hg, N29_12Fin.restrict_shift hup]
    congr 1
    exact N21_2.restrictField_pullAdd (U := hWin) hup hP.hol hP.inj hP.up (continuousOn_const.mul hP.lift.1) G

end IGBlueprint.Lib.N72_8Fin.Rid
