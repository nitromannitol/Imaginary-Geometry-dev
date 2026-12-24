import IGBlueprint.Lib.N62_8FinDetFol
import IGBlueprint.Lib.N62_8FinDetAsm
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N65_1FinGluA
import IGBlueprint.Lib.N44_1FinOrd
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N6_2Germ

/-!
# Node 79.1, `ContactNext`: a stage which lands on the line is on the line again at once

`Early c`: the curve `c` is on the line at arbitrarily small times. `exists_early`: one Borel set of samples in which each path is early on every side
where the weight at the root is below `avoid k` (node 6.2). `again`: a good stage whose landings are in this set and which comes to the line at an unmarked point, after a time off the
line, is on the line again at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Dma

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin

variable {k : ℝ} {S : Set Sample} {w : Word} {X : Stage} {g : HField}

/-- A point of the closed half plane which is neither inside nor the pole is real (as `N72_8Fin.Ttc.line_of`). -/
theorem line_of {y : Sph} (h1 : y ∈ closure half) (h2 : y ∉ half) (h3 : y ≠ pole) : ∃ c : ℝ, y = realPt c := by
  rcases N44_1Fin.OrdAux.closure_half_im h1 with h | ⟨z, hz, rfl⟩
  · exact absurd h h3
  · have h4 : z.im = 0 := le_antisymm (not_lt.1 fun h => h2 ⟨z, h, rfl⟩) hz
    exact ⟨z.re, congrArg pt (Complex.ext rfl (by simpa using h4))⟩

/-- An interval of constant weight at a point which is no mark (as `N72_8Fin.Ttl.open_reading`). -/
theorem open_reading {w : Word} (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∉ w.marks) :
    ∃ ε > 0, OpenReading w s (Ioo (x - ε) (x + ε)) (w.cum s |x|) := by
  have h1 : ∀ᶠ y : ℝ in 𝓝 x, y ∈ s.ray ∧ w.cum s |y| = w.cum s |x| :=
    Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝 x, 0 < s.sign * y from
      (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hx)) ((continuous_abs.tendsto x).eventually (N65_1Fin.cum_flat hw hx hm))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  rw [Real.ball_eq_Ioo] at h2
  exact ⟨ε, hε, isOpen_Ioo, isConnected_Ioo (by linarith), fun y hy => (h2 y hy).1, fun y hy => (h2 y hy).2⟩

/-- The line, with the pole. -/
def rim : Set Sph := closure half \ half

theorem isClosed_rim : IsClosed rim := isClosed_closure.sdiff (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H)

/-- At arbitrarily small times on the line. -/
def Early (c : Curve) : Prop := N15_1.EarlyIn (rim) c

/-- **One Borel set of samples whose paths are early.** -/
theorem exists_early (hk : ordinary k) : ∃ S : Set Sample, Carrier k S ∧ ∀ q ∈ S, ∀ s, q.1.cum s 0 < avoid k → Early q.2.1 := by
  have hct : Countable Side := ⟨fun s => match s with | .left => (0:ℕ) | .right => 1, by intro a b h; cases a <;> cases b <;> simp_all⟩
  have hne : (rim).Nonempty := ⟨_, N4_5B.realPt_mem_frontier 0⟩
  have m1 : ∀ s : Side, MeasurableSet {q : Sample | q.1.cum s 0 < avoid k} := fun s =>
    measurableSet_lt ((N7_3Fin.measurable_cum s).comp (measurable_fst.prodMk measurable_const)) measurable_const
  have m2 : MeasurableSet {q : Sample | N15_1.EarlyQ (rim) q.2.1} :=
    (N15_1.measurableSet_earlyQ (rim)).preimage (measurable_fst.comp measurable_snd)
  refine ⟨{q | q.1.ready} ∩ ⋂ s : Side, ({q | q.1.cum s 0 < avoid k}ᶜ ∪ {q | N15_1.EarlyQ (rim) q.2.1}),
    ⟨(N42_1Fin.measurableSet_ready measurable_fst).inter (.iInter fun s => (m1 s).compl.union m2), fun q hq => hq.1, fun w hw => ?_⟩, fun q hq s hs => ?_⟩
  · have h : ∀ s : Side, ∀ᵐ z ∂paired k w, w.cum s 0 < avoid k → N15_1.EarlyQ (rim) z.1 := fun s => by
      by_cases hs : w.cum s 0 < avoid k
      · have h1 := N6_2Germ.n6_2_full k w s hk hw hs
        rw [← N15_6.paired_fst hk.1 hw.1] at h1
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with z hz _
        refine N15_1.earlyQ_of_earlyIn fun ε hε => ?_
        obtain ⟨t, ht, y, -, hy⟩ := hz ε hε
        exact ⟨t, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, hy ▸ N4_5B.realPt_mem_frontier y⟩
      · exact Eventually.of_forall fun z h => absurd h hs
    filter_upwards [ae_all_iff.2 h] with z hz
    refine ⟨hw, mem_iInter.2 fun s => ?_⟩
    by_cases hs : w.cum s 0 < avoid k
    · exact .inr (hz s hs)
    · exact .inl hs
  · exact N15_1.earlyIn_of_earlyQ isClosed_rim hne ((mem_iInter.1 hq.2 s).resolve_left fun h => h hs)

/-- **After a landing the stage is on the line again at once.** -/
theorem again (hS : ∀ q ∈ S, ∀ s, q.1.cum s 0 < avoid k → Early q.2.1) (hG : StageGoodD k S w X g) {t x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : X.path.run t = realPt x) (hm : x ∉ w.marks) (hoff : ∃ d > 0, ∀ r ∈ Ioo (t - d) t, ∀ y : ℝ, X.path.run r ≠ realPt y) :
    ∀ ε > 0, ∃ r ∈ Ioo t (t + ε), r < 1 ∧ ∃ y : ℝ, X.path.run r = realPt y := by
  intro ε hε
  obtain ⟨d, hd, hoff⟩ := hoff
  have hx0 : x ≠ 0 := fun h => hm (h ▸ mem_insert _ _)
  obtain ⟨s, hs⟩ := N42_1Fin.exists_side hx0
  -- the contact is a landing
  have hu0 : (0:ℝ) ≤ max 0 (t - d) := le_max_left _ _
  have hut : max 0 (t - d) < t := max_lt ht.1 (by linarith)
  obtain ⟨τ, hτ, hland⟩ := N4_6ClockAlive.landingEnd_of_clock (w := w) (s := s) (v := w.cum s |x|) hG.gen hG.contW hG.zero hG.life hG.simple hu0 hut ht.2 hx hs hm rfl
    fun r hr => by
      have hr0 : 0 < r := hu0.trans_lt hr.1
      have hr1 : r < 1 := hr.2.trans ht.2
      by_contra hn
      obtain ⟨y, hy⟩   := line_of (hG.upper ⟨r, ⟨hr0.le, hr1.le⟩, rfl⟩) hn (hG.finite r ⟨hr0.le, hr1⟩)
      exact hoff r ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩ y hy
  -- its weight
  have hw := hG.ready.1
  have hv : w.cum s |x| < avoid k := by
    refine lt_of_not_ge fun h2 => ?_
    obtain ⟨δ, hδ, h3⟩ := open_reading hw hs hm
    exact hG.misses _ _ _ h3 h2 t ht ⟨x, ⟨by linarith, by linarith⟩, hx.symm⟩
  have hc0 : (X.reword w τ).cum s 0 = w.cum s |x| := (landing_facts hw hG.gen hG.contW hG.zero hG.moves.marks hland).1.1
  have hE : Early (X.liftedFuture τ) := hS _ (hG.landing _ _ _ hland) s (by rw [hc0]; exact hv)
  -- the restarted stage
  have hτ0 : 0 < τ := pos_iff_ne_zero.2 fun h => by
    have h1 := hland.2.1.2.1
    rw [h, show X.η 0 = 0 from hG.gen.1.1] at h1
    revert h1; cases s <;> simp [Side.ray]
  obtain ⟨b, gb, Wb, b0, bl, bs⟩ := hG.moves.restart _ _ _ hland
  have R₀ : N43_1Fin.Rst X b τ := ⟨hG.gen, gb, hG.contW, Wb, hG.zero, b0, hτ0, hland.1, bl, bs, hG.simple.1⟩
  have hlb : 0 < b.life := by rw [bl]; exact tsub_pos_of_lt hland.1
  have hLX := N4_6PrefixGeom.clock_raw_pos_alive hG.gen hG.contW hG.zero hG.life
  have hLb := N4_6PrefixGeom.clock_raw_pos_alive gb Wb b0 hlb
  have hb := N4_6Lifted.liftedFuture_eq hG.gen gb hG.contW Wb hG.zero b0 hτ0 hland.1 bl bs
  have tip : ∀ e : ℝ≥0, (e : ℝ≥0∞) < b.life → X.zipChart τ (pt (b.η e)) = pt (X.η (τ + e)) := fun e he =>
    N4_6PathTip.tip_eq_before hG.gen gb hG.contW Wb hG.zero b0 hτ0 bl bs he
  have alive : ∀ e : ℝ≥0, (e : ℝ≥0∞) < b.life ↔ ((τ + e : ℝ≥0) : ℝ≥0∞) < X.life := fun e => by
    rw [bl, ENNReal.coe_add, add_comm]; exact lt_tsub_iff_right
  -- a later time
  have hr₁ : t < min (t + ε) ((t + 1) / 2) := lt_min (by linarith) (by linarith [ht.2])
  set r₁ := min (t + ε) ((t + 1) / 2) with hr₁d
  have hr₁1 : r₁ < 1 := (min_le_right _ _).trans_lt (by linarith [ht.2])
  obtain ⟨τ₁, a1, a2, -⟩ := N4_6LandingDensity.exists_alive_time_of_run hG.gen hG.contW hG.zero hG.life (t := r₁) ⟨ht.1.le.trans hr₁.le, hr₁1⟩
  have hττ : τ < τ₁ := by
    by_contra hn
    have := StrongMarkov.cl_mono X (not_lt.1 hn)
    rw [a2, hτ] at this
    exact absurd this (not_le.2 hr₁)
  obtain ⟨e₀, rfl⟩ : ∃ e₀, τ₁ = τ + e₀ := ⟨τ₁ - τ, (add_tsub_cancel_of_le hττ.le).symm⟩
  have he₀ : 0 < e₀ := pos_of_lt_add_right hττ
  have hb0 : ∀ e : ℝ≥0, (e : ℝ≥0∞) < b.life → b.η e = 0 → e = 0 := fun e he h => by
    have h1 := tip e he
    have h2 := tip 0 (by simpa using hlb)
    rw [h] at h1
    rw [show b.η 0 = 0 from gb.1.1, h1, add_zero] at h2
    have h3 := hG.simple.1 ((alive e).1 he) hland.1 (OnePoint.coe_injective h2)
    simpa using h3
  have hcl0 : 0 < StrongMarkov.cl b e₀ := by
    refine lt_of_le_of_ne (StrongMarkov.cl_mem b e₀).1 fun h => he₀.ne' (hb0 e₀ ((alive e₀).2 a1) ?_)
    have h1 := N4_6ClockAlive.run_cl_eq gb hLb e₀
    rw [← h] at h1
    have h2 : b.path.run 0 = pt 0 := N4_3Start.path_start gb |>.trans (by simp [realPt])
    exact OnePoint.coe_injective (h1.symm.trans h2)
  obtain ⟨u, hu, hf⟩ := hE _ (lt_min one_pos hcl0)
  obtain ⟨e, he, hce, hre⟩ := N4_6LandingDensity.exists_alive_time_of_run gb Wb b0 hlb (t := u) ⟨hu.1.le, hu.2.trans_le (min_le_left _ _)⟩
  rw [hb, hre] at hf
  obtain ⟨y, hyu⟩ := line_of hf.1 hf.2 (OnePoint.coe_ne_infty _)
  have hey : b.η e = (y : ℂ) := OnePoint.coe_injective hyu
  have hee : e < e₀ := by
    by_contra hn
    have := StrongMarkov.cl_mono b (not_lt.1 hn)
    rw [hce] at this
    exact absurd (hu.2.trans_le (min_le_right _ _)) (not_lt.2 this)
  have he0 : 0 < e := pos_iff_ne_zero.2 fun h => by
    rw [h] at hce
    have h1 : StrongMarkov.cl b 0 = 0 := by
      simp only [StrongMarkov.cl, StrongMarkov.phr]
      have h2 : projIcc (0:ℝ) 1 zero_le_one (((0:ℝ≥0) : ℝ) / (1 + ((0:ℝ≥0) : ℝ))) = 0 := by simp
      rw [h2, N4_3Rep.Phi_zero _ hLb]; rfl
    exact hu.1.ne' (hce.symm.trans h1)
  have hal := (alive e).1 he
  have hst := N4_6ClockAlive.cl_strict hG.gen hG.simple hLX
  have hrun := N4_6ClockAlive.run_cl_eq hG.gen hLX (τ + e)
  have him : (X.η (τ + e)).im = 0 := by
    have h1 := tip e he
    rw [hey] at h1
    refine (N62_4.zip_boundary_real_or_track hG.gen hG.contW hG.zero hτ0 hland.1 h1).resolve_right ?_
    rintro ⟨v, hv, hve⟩
    have hvl : v < τ + e := lt_of_le_of_lt hv.2 (lt_add_of_pos_right _ he0)
    exact hvl.ne (hG.simple.1 ((ENNReal.coe_lt_coe.2 hvl).trans hal) hal hve)
  have l1 : t < StrongMarkov.cl X (τ + e) := hτ ▸ hst hland.1 hal (lt_add_of_pos_right _ he0)
  have l2 : StrongMarkov.cl X (τ + e) < r₁ := a2 ▸ hst hal a1 (by gcongr)
  exact ⟨_, ⟨l1, l2.trans_le (min_le_left _ _)⟩, l2.trans hr₁1, (X.η (τ + e)).re, by rw [hrun]; exact congrArg pt (Complex.ext rfl (by simp [him]))⟩

end IGBlueprint.Lib.N79_1Dma
