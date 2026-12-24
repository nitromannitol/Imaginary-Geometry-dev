import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N47_2FinEdgTop

/-!
# Node 72.2: the assembly

`assembly`: `Stm72_2` from `LifeStep`, `FuseStep`, `SpanStep`, `FollowStep`, `ChordStep`, `FreshStep` and 42.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N47_2Fin (Seen exists_seen prefixStep stableStep clk clk_mem continuous_clk)

local notation "I" => unitInterval

variable {p : ConeProfile} {x : DiskPair} {d : Frame} {r : Radial}

theorem before_of_lt {t : ℝ≥0} (h : (t : ℝ≥0∞) < fusionTime p r) : r.beforeFusion (markedWord p) t := by
  intro s hs hf
  have h1 : fusionTime p r ≤ (s : ℝ≥0∞) := sInf_le ⟨s, rfl, hf⟩
  exact absurd (h.trans_le h1) (not_lt.2 (ENNReal.coe_le_coe.2 hs))

theorem trace_mono {v t : ℝ≥0} (hv : v ≤ t) : r.trace v ⊆ r.trace t := image_mono (Icc_subset_Icc_right hv)

theorem dom_mono (h : Whole r) {v t : ℝ≥0} (hv : v ≤ t) : r.dom t ⊆ r.dom v := by
  show radialDomain r.W t ⊆ radialDomain r.W v
  rw [(h.gen t).2.2.2.2.2, (h.gen v).2.2.2.2.2]
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right (trace_mono hv))

theorem part_trace {X : Curve} {S : Set Sph} (hX : X.trace ⊆ S) {τ : ℝ} (hτ : τ ∈ I) : (X.part 0 τ).trace ⊆ S := by
  rw [N15_1.trace_part X le_rfl hτ.1 hτ.2]
  rintro _ ⟨u, hu, rfl⟩
  exact hX ⟨u, ⟨hu.1, hu.2.trans hτ.2⟩, rfl⟩

theorem part_finish (X : Curve) {τ : ℝ} (hτ : τ ∈ I) : (X.part 0 τ).finish = X.run τ := by
  have := N17_1Fin.part_run X hτ (u := 1) ⟨zero_le_one, le_rfl⟩
  rwa [mul_one] at this

/-- **One comparison.** -/
theorem compared {z : ℕ → ℂ} {v : ℝ≥0} (hd : d.Good p) {X : Curve} (hX : X = d.path p.K x.2)
    (hXh : X.trace ⊆ closure half) {ρ : ℝ} (hρ : ρ ∈ I)
    (ha : x.1.arc v = (X.part 0 ρ).map d.chart) (h1 : X.firstTime {X.run ρ} = ρ) (hO : (x.1.arc v).trace ⊆ d.O)
    (hfl : planarFill (x.1.arc v).trace ∩ disc ⊆ d.O) {T : ChordTests} (hT : d.field x.2 ∈ T d.word)
    (he : cis d.e ∈ closure (x.1.dom v) \ x.1.trace v) {Z : BankPair} {S : Set Chamber}
    (hZ : Shown p.K d.word (d.field x.2) z (X.part 0 ρ) Z S) :
    ∃ B : ConeComparison p x v, B.chord = X.part 0 ρ ∧ Compared B T z S := by
  refine ⟨⟨X.part 0 ρ, Z, d.chart, d.field x.2, d.word, d.overlap, d.θ⟩, rfl, ⟨?_, ?_, ?_⟩, ?_, hT, ?_, ?_⟩
  · exact ⟨d.O, hd.isOpen, hO, hd.zero, hd.inter, hd.sub, hd.window.1, hd.cont.mono inter_subset_left, hd.window.2.1,
      hd.window.2.2⟩
  · exact part_trace hXh hρ
  · refine ⟨hd.hol.1, hd.hol.2.1, hd.hol.2.2, ha.symm, hZ.1, hd.legal, ?_, ?_⟩
    · show X.part 0 ρ = (d.path p.K x.2).part 0 ((d.path p.K x.2).firstTime {(X.part 0 ρ).finish})
      rw [part_finish X hρ, ← hX, h1]
    · obtain ⟨ω, a, b, c, e⟩ := hd.read
      exact ⟨ω, a, b, c, e x.2⟩
  · exact ⟨d.e, hd.mem, hd.chart, hd.mark, he, hd.start, hd.marks⟩
  · show _ ⊆ onSphere d.overlap
    rw [hd.inter]
    exact fun y hy => ⟨hfl hy, hy.2⟩
  · exact ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2⟩

/-- **The prefix is not a point.** -/
theorem time_pos (h : Whole r) {X : Curve} {f : SphereMap} {t : ℝ≥0} (ht : 0 < t) {τ : ℝ} (hτ : τ ∈ I)
    (hX : ContinuousOn f X.trace) (hi : InjOn f X.trace) (ha : r.arc t = (X.part 0 τ).map f) : 0 < τ := by
  refine hτ.1.lt_of_ne fun h0 => ?_
  obtain ⟨y, hy, hne⟩ := h.moves ht
  have h1 : (r.arc t).trace ⊆ {f (X.run 0)} := by
    have hs := part_trace (Subset.refl X.trace) hτ
    obtain ⟨σ, hσ⟩ := exists_seen (hX.mono hs) (hi.mono hs)
    rw [ha, hσ.trace, N15_1.trace_part X le_rfl hτ.1 hτ.2, ← h0]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [le_antisymm hu.2 hu.1]; rfl
  rw [h.arc_trace] at h1
  have h2 := h1 ⟨_, ⟨y, ⟨zero_le, hy.2⟩, rfl⟩, rfl⟩
  have h3 := h1 ⟨_, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, rfl⟩
  exact hne (OnePoint.coe_injective (h2.trans h3.symm))

/-- **The tip of a first entry into a ball is seen only at the end of the prefix.** -/
theorem fresh_end (h : Whole r) {t : ℝ≥0} (hf : r.freshBall t) {a : ℝ} (ha : a ∈ I)
    (he : (r.arc t).run a = (r.arc t).finish) : a = 1 := by
  obtain ⟨ht, z, δ, -, -, hm, hl⟩ := hf
  have h1 : (0 : ℝ) < t := ht
  by_contra hne
  have ha1 : a < 1 := ha.2.lt_of_ne hne
  have h0 : clk r t 0 = 0 := by
    unfold clk
    rw [projIcc_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ I)]
    exact congrArg Subtype.val (N4_3Rep.Phi_zero _ (h.arc_ne ht))
  obtain ⟨y, hy, hye⟩ := intermediate_value_Icc zero_le_one (continuous_clk (r := r) t).continuousOn
    (show a ∈ Icc (clk r t 0) (clk r t 1) by rw [h0, h.clk_one ht]; exact ha)
  have hy1 : y < 1 := hy.2.lt_of_ne fun e => by rw [e, h.clk_one ht] at hye; exact hne hye.symm
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = t * y := ⟨(t*y).toNNReal, Real.coe_toNNReal _ (mul_nonneg t.2 hy.1)⟩
  have hvt : v < t := by rw [← NNReal.coe_lt_coe, hv]; exact mul_lt_of_lt_one_right h1 hy1
  have h3 := h.arc_run ht hvt.le
  rw [hv, mul_div_cancel_left₀ _ h1.ne', hye, he, h.arc_finish] at h3
  have h4 : r.tip v ∈ Metric.closedBall z δ := by rw [← OnePoint.coe_injective h3]; exact hm
  exact absurd (hl h4) (not_le.2 hvt)

/-- The chord of a frame in one sample. -/
def Dense (K : ℝ) (w : Word) (g : HField) (z : ℕ → ℂ) : Prop :=
  let X := jointGraph ((K,w),g)
  X.start = pt 0 ∧ X.trace ⊆ closure half ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ τ ∈ Ioo a b,
    X.firstTime {X.run τ} = τ ∧ ∃ Z : BankPair, Shown K w g z (X.part 0 τ) Z univ

/-- **The comparisons at a dense set of times.** -/
theorem dense_part (h : Whole x.1) (hd : d.Good p) {z : ℕ → ℂ} (hX : Dense p.K d.word (d.field x.2) z) {s t : ℝ≥0}
    (hst : s < t) (hO : (x.1.arc t).trace ⊆ d.O)
    (hfl : planarFill (x.1.arc t).trace ∩ disc ⊆ d.O) {T : ChordTests} (hT : d.field x.2 ∈ T d.word) (he : cis d.e ∈ closure (x.1.dom t) \ x.1.trace t) {τ : ℝ} (hτ : τ ∈ I)
    (ha : x.1.arc t = ((d.path p.K x.2).part 0 τ).map d.chart) :
    ∃ v ∈ Ioo s t, ∃ B : ConeComparison p x v, Compared B T z univ := by
  set X := d.path p.K x.2 with hXd
  obtain ⟨-, hXh, hdn⟩ := hX
  have hXh' : X.trace ⊆ closure half := hXh
  have hτ0 := time_pos h (lt_of_le_of_lt zero_le hst) hτ (hd.cont.mono hXh') (hd.inj.mono hXh') ha
  have hQ := part_trace hXh' hτ
  obtain ⟨σ, hσ⟩ := exists_seen (hd.cont.mono hQ) (hd.inj.mono hQ)
  rw [← ha] at hσ
  obtain ⟨σ₀, hσ₀, key⟩ := prefixStep x.1 (x.1.arc t) 1 s t h ⟨zero_le_one, le_rfl⟩ (N1_1.part_zero_one _).symm hst
  obtain ⟨a, haI, rfl⟩ := hσ.surj ⟨hσ₀.1, hσ₀.2.le⟩
  have ha1 : a < 1 := haI.2.lt_of_ne fun e => by rw [e, hσ.one] at hσ₀; exact lt_irrefl _ hσ₀.2
  obtain ⟨ρ, hρ, h1, Z, hZ⟩ := hdn (τ * a) τ (mul_nonneg hτ.1 haI.1) (mul_lt_of_lt_one_right hτ0 ha1) hτ.2
  have hρ0 : 0 ≤ ρ := (mul_nonneg hτ.1 haI.1).trans hρ.1.le
  have hu : ρ / τ ∈ I := ⟨div_nonneg hρ0 hτ.1, (div_le_one hτ0).2 hρ.2.le⟩
  have hau : a < ρ / τ := (lt_div_iff₀ hτ0).2 (by rw [mul_comm]; exact hρ.1)
  have hu1 : ρ / τ < 1 := (div_lt_one hτ0).2 hρ.2
  obtain ⟨v, hv, hve⟩ := key (σ (ρ/τ)) ⟨hσ.mono haI hu hau, by
    have := hσ.mono hu ⟨zero_le_one, le_rfl⟩ hu1
    rwa [hσ.one] at this⟩
  have h2 := hσ.part (a := 0) ⟨le_rfl, zero_le_one⟩ hu hu.1
  rw [hσ.zero, N1_1.part_part _ hτ hu, mul_div_cancel₀ _ hτ0.ne'] at h2
  refine ⟨v, hv, ?_⟩
  have hmon : (x.1.arc v).trace ⊆ (x.1.arc t).trace := h.arc_trace v ▸ h.arc_trace t ▸ image_mono (trace_mono hv.2.le)
  obtain ⟨B, -, hB⟩ := compared (x := x) hd hXd hXh' ⟨hρ0, hρ.2.le.trans hτ.2⟩ (hve.trans h2) h1
    (hmon.trans hO) ((inter_subset_inter_left _ (N47_2Fin.fill_mono hmon)).trans hfl) hT
    ⟨closure_mono (dom_mono h hv.2.le) he.1, fun hc => he.2 (trace_mono hv.2.le hc)⟩ hZ
  exact ⟨B, hB⟩

/-- **The comparison at a first entry into a ball.** -/
theorem fresh_part (hF : FreshStep) (h : Whole x.1) (hK : 4 < p.K) (hd : d.Good p) {z : ℕ → ℂ}
    (hX : Dense p.K d.word (d.field x.2) z) {t : ℝ≥0} (hf : x.1.freshBall t) (hO : (x.1.arc t).trace ⊆ d.O)
    (hfl : planarFill (x.1.arc t).trace ∩ disc ⊆ d.O) {T : ChordTests} (hT : d.field x.2 ∈ T d.word)
    (he : cis d.e ∈ closure (x.1.dom t) \ x.1.trace t) {τ : ℝ} (hτ : τ ∈ I)
    (ha : x.1.arc t = ((d.path p.K x.2).part 0 τ).map d.chart) :
    ∃ B : ConeComparison p x t, Compared B T z (offTip B) := by
  set X := d.path p.K x.2 with hXd
  obtain ⟨hX0, hXh, hdn⟩ := hX
  have hXh' : X.trace ⊆ closure half := hXh
  have hτ0 := time_pos h hf.1 hτ (hd.cont.mono hXh') (hd.inj.mono hXh') ha
  have hQ := part_trace hXh' hτ
  obtain ⟨σ, hσ⟩ := exists_seen (hd.cont.mono hQ) (hd.inj.mono hQ)
  rw [← ha] at hσ
  have hfin := hσ.finish
  rw [part_finish X hτ, h.arc_finish] at hfin
  have hmem : X.run τ ∈ closure half := hXh' ⟨τ, hτ, rfl⟩
  -- the end is an interior point
  have hint : X.run τ ∈ half := by
    obtain ⟨-, y, δ, -, hy, hm, -⟩ := hf
    have hD : pt (x.1.tip t) ∈ onSphere d.overlap := by
      rw [hd.inter]
      refine ⟨hO ?_, ⟨_, (hy hm).1, rfl⟩⟩
      rw [h.arc_trace]; exact ⟨_, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩
    have := hd.window.2.2 hD
    rwa [hfin, N6_4Fin.inverseOn_eq hd.inj hmem] at this
  -- and a first visit
  have hfirst : X.firstTime {X.run τ} = τ := by
    refine le_antisymm (N4_1.firstTime_le hτ rfl) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    rintro u (rfl | ⟨huI, hu⟩)
    · exact hτ.2
    · by_contra hlt
      push Not at hlt
      have hu' : u / τ ∈ I := ⟨div_nonneg huI.1 hτ.1, (div_le_one hτ0).2 hlt.le⟩
      have h1 : (x.1.arc t).run (σ (u/τ)) = (x.1.arc t).finish := by
        rw [hσ.run _ hu', hσ.finish, part_finish X hτ, N17_1Fin.part_run X hτ hu', mul_div_cancel₀ _ hτ0.ne']
        exact congrArg _ hu
      have h2 := fresh_end h hf (hσ.mem hu') h1
      have h3 := hσ.mono hu' ⟨zero_le_one, le_rfl⟩ ((div_lt_one hτ0).2 hlt)
      rw [hσ.one, h2] at h3
      exact lt_irrefl _ h3
  obtain ⟨Z, hZ⟩ := hF p.K d.word (d.field x.2) z X τ hK hd.legal hX0 hXh' ⟨hτ0, hτ.2⟩ hint hfirst
    fun a b ha' hab hb => hdn a b ha' hab (hb.trans hτ.2)
  obtain ⟨B, hB, hC⟩ := compared (x := x) hd hXd hXh' hτ ha hfirst hO hfl hT he hZ
  refine ⟨B, ?_⟩
  unfold offTip
  rw [hB]
  exact hC

/-- **The assembly.** -/
theorem assembly (h1 : LifeStep) (h2 : FuseStep) (h3 : SpanStep) (h4 : FollowStep) (h5 : ChordStep) (h6 : FreshStep)
    (h42 : Open42_2L) : Stm72_2 := by
  intro p hp hc T hT z hz
  obtain ⟨E, hE, hgood, hfol⟩ := h4 p hp hc
  have hch : ∀ᵐ x ∂markedLaw p, ∀ d ∈ E, Dense p.K d.word (d.field x.2) z :=
    (ae_ball_iff hE).2 fun d hd => ae_of_ae_map (hgood d hd).meas
      ((hgood d hd).law.ae_le (h5 h42 p.K d.word z hp.1 (hgood d hd).legal hz))
  have hte : ∀ᵐ x ∂markedLaw p, ∀ d ∈ E, d.field x.2 ∈ T d.word :=
    (ae_ball_iff hE).2 fun d hd => ae_of_ae_map (hgood d hd).meas ((hgood d hd).law.ae_le (hT d.word (hgood d hd).legal))
  have hfu : ∀ᵐ x ∂markedLaw p, avoid p.K ≤ p.c → ∀ t, ¬x.1.allFused (markedWord p) t := by
    by_cases hh : avoid p.K ≤ p.c
    · filter_upwards [h2 p hp hh] with x hx _ using hx
    · exact ae_of_all _ fun _ h => absurd h hh
  filter_upwards [h1 p hp hc, hfu, h3 p hp hc, hfol, hch, hte] with x hl hf hs hw hd hx
  have hun : ∀ t : ℝ≥0, (t : ℝ≥0∞) < fusionTime p x.1 → x.1.untouched (markedWord p) t := fun t ht => hs t (before_of_lt ht)
  refine ⟨hl.1.life, hl.1.valid, hl.1.lim, hl.2, hf, fun s t hst ht => ?_, fun t ht => ⟨hun t ht, fun hfr => ⟨stableStep _ hl.1 t hfr, ?_⟩⟩⟩
  · obtain ⟨d, hdE, hO, hfl, he, τ, hτ, ha⟩ := hw t (hun t ht)
    exact dense_part hl.1 (hgood d hdE) (hd d hdE) hst hO hfl (hx d hdE) he hτ ha
  · obtain ⟨d, hdE, hO, hfl, he, τ, hτ, ha⟩ := hw t (hun t ht)
    exact fresh_part h6 hl.1 hp.1 (hgood d hdE) (hd d hdE) hfr hO hfl (hx d hdE) he hτ ha

end IGBlueprint.Lib.N72_2Fin
