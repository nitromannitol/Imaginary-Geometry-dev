import IGBlueprint.Lib.N72_2FinChA
import IGBlueprint.Lib.N47_2FinTipAsm

/-!
# Node 72.2, `ChordStep`: the tips of countably many stopped words are dense in the time of the chord

`tipStep`: the argument of node 47.2 (`N47_2FinTipAsm`) at the target `∞`, for legal words. The input 35.3 is not needed there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Ch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinTip InteractingSLE
open IGBlueprint.Lib.N40_1Fin (tip Al cs)
open IGBlueprint.Lib.N42_3Fin (Tips ratT HasData)

variable {K : ℝ} {w : Word} {e : Sph} {u : ℂ}

theorem pole_front {e : Sph} (he : e = pole) : e ∈ frontier half := by
  rw [he, N1_2.isRegion_half.1.frontier_eq]
  exact ⟨N17_2Chart.pole_mem, fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h⟩

/-- **The branch as a chord of its own word**, at the target `∞`. -/
theorem branch_facts (hw : w.legal) (he : e = pole) (h0 : e ≠ pt 0) :
    (bw K w e).legal ∧ AEMeasurable (bf K e) (w.field K) ∧ (w.field K).map (bf K e) = (bw K w e).field K ∧ Turn (bm e) ∧
      ∀ g, N47_2Fin.targetBranch K w e g = (graphPath K (bw K w e) (bf K e g)).map (bm e) := by
  unfold bw bf bm
  simp only [ite_eq_left he]
  refine ⟨hw, aemeasurable_id, Measure.map_id, turn_id, fun g => ?_⟩
  unfold N47_2Fin.targetBranch
  rw [ite_eq_right h0, ite_eq_left he, N61_1.map_id_curve]

/-- **The branch in the closed half-plane, with points visited in one window only.** -/
theorem branch_sv (hK : 4 < K) (hw : w.legal) (he : e = pole) (h0 : e ≠ pt 0) :
    ∀ᵐ g ∂w.field K, (graphPath K (bw K w e) (bf K e g)).trace ⊆ closure half ∧
      SV half (graphPath K (bw K w e) (bf K e g)).run := by
  have hK0 : 0 < K := by linarith
  obtain ⟨h1, h2, h3, -, -⟩ := branch_facts hw he h0
  have h4 := (N3_2.ae_trace hK0 h1.1).and (ae_sv hK h1)
  have h5 := N9_4Fin.ae_field hK0 h1.1 h4
  rw [← h3] at h5
  exact ae_of_ae_map h2 h5

/-- **The chord is in the closure of the tips.** -/
theorem branch_cone (hK : 4 < K) (hw : w.legal) (he : e = pole) (h0 : e ≠ pt 0)
    {A : Set ℝ} (hA : A.Countable) (hi : A ⊆ ordinaryAngles) (hc : ordinaryAngles ⊆ closure A) :
    ∀ᵐ g ∂w.field K, ∀ z ∈ IGBlueprint.H,
      pt z ∈ ((graphPath K (bw K w e) (bf K e g)).map exchange).trace →
        pt z ∈ closure (⋃ x ∈ rts (dual K) (pf K w e), Tips (dual K) A ratT (st (dual K) (pf K w e) x (bo K e g))) := by
  have hK0 : 0 < K := by linarith
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk := dual_flowing hK
  have hb : (pf K w e).valid := profile_valid _ K w
  have hf := bo_data (K := K) hK0 hw.1 (pole_front he) h0
  obtain ⟨W, ζ, h1, h2, h3⟩ := N42_3Fin.chord_step K (bw K w e) hK (branch_facts hw he h0).1 (w.field K) (bo K e) hf
  have hs : ∀ x : ℝ, Strt (w.field K) (dual K) (bo K e) (fun g => st (dual K) (pf K w e) x (bo K e g))
      (((pf K w e).moved x).word (dual K) 0 0) 0 x := fun x =>
    strt_st hk.1 hb hf.1 (slit_law (K := K) hK0 hw.1 (cand e x []) (pole_front he) h0).2
  filter_upwards [h3, cone_roots hk hb hf hs h1 h2 hA hi hc] with g g1 g2 z hz hzt
  refine g2 z hz ?_
  have e1 : N42_3Fin.chord K (bw K w e) (bo K e g) = (graphPath K (bw K w e) (bf K e g)).map exchange := by
    unfold N42_3Fin.chord bo
    rw [N42_3Fin.signedIn_eq]
    exact congrArg (fun h => (graphPath K (bw K w e) h).map exchange) (ret_out (dual K) (bf K e g))
  rw [← e1, g1] at hzt
  rcases hzt with h4 | ⟨y, hy, h4⟩
  · exact absurd h4 (OnePoint.coe_ne_infty z)
  · rwa [← OnePoint.coe_injective h4]

/-- **47.2, the step `TipStep`.** -/
theorem tipStep (h42 : Open42_2L) (K : ℝ) (w : Word) (u : ℂ) (e : Sph) (hK : 4 < K) (hw : w.legal) (hu : u ∈ IGBlueprint.H) (he : e = pole)
    (h0 : e ≠ pt 0) : ∃ B : Set Candidate, B.Countable ∧ (∀ d ∈ B, d.e = e ∧ d.valid K w) ∧
    ∀ᵐ g ∂w.field K, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ d ∈ B, d.available K w g ∧
      ((N47_2Fin.targetBranch K w e g).map (roundIn u)).firstTime {d.tip K w u g} ∈ Ioo a b := by
  obtain ⟨A, hA, hi, hc⟩ := N42_3Fin.ratAngles
  have hv : ∀ d ∈ cands K w e A, d.e = e ∧ d.valid K w := fun d hd => cands_valid hK (pole_front he) h0 hi hd
  have hl : ∀ d ∈ cands K w e A, Leg d w := fun d hd => ⟨hw, (hv d hd).1.trans he⟩
  refine ⟨cands K w e A, cands_countable hA, hv, ?_⟩
  obtain ⟨-, -, -, hT, hq⟩ := branch_facts hw he h0
  have h1 : ∀ᵐ g ∂w.field K, ∀ d ∈ cands K w e A, (d.available K w g →
      firstAt (d.slit K w g) K (d.place u) ((N47_2Fin.targetBranch K w d.e g).map (roundIn u))) ∧
      N42_1Fin.St (dual K) ((d.profile K w).moved d.x) (d.plan ++ tipPlan) (d.slit K w g) :=
    (ae_ball_iff (cands_countable hA)).2 fun d hd => by
      have hd' := (hv d hd).2
      exact (ae_imp_of_ae_restrict (use42 h42 K w disc _ _ d.e (roundIn u) d.x d.plan hK hw (strip_roundIn hu) hd'.1 hd'.2.1
        ((hv d hd).1.trans he) hd'.2.2.1 hd'.2.2.2).2.1).and (slit_ae hK (hl d hd) hd' (slit_state hK (hl d hd) hd'))
  filter_upwards [branch_sv hK hw he h0, branch_cone hK hw he h0 hA hi hc, h1] with g g1 g2 g3 a b ha hab hb
  obtain ⟨s1, s2⟩ := g1
  set G := graphPath K (bw K w e) (bf K e g) with hG
  have t1 := N7_3Fin.map_facts s1 (hT.cont.continuousOn (s := closure half))
  have s3 : (N47_2Fin.targetBranch K w e g).trace ⊆ closure half := by
    rw [hq g, t1.2.2]; exact (image_mono s1).trans (image_subset_iff.2 hT.maps')
  have t2 := N7_3Fin.map_facts s3 (continuousOn_roundIn hu)
  have s4 : SV disc ((N47_2Fin.targetBranch K w e g).map (roundIn u)).run := by
    refine sv_map s3 (continuousOn_roundIn hu) (injOn_roundIn hu) (bijOn_roundIn hu).mapsTo ?_
    rw [hq g]
    exact sv_map s1 hT.cont.continuousOn hT.inj.injOn hT.maps s2
  -- the tips of the candidates
  have hgeo : ∀ d ∈ cands K w e A, d.available K w g → N42_1Fin.Geo (d.slit K w g).state.chart (d.slit K w g).state.past :=
    fun d hd hav => ((g3 d hd).2.live (live_of_available (g3 d hd).2 hav)).1.geo
  have hD : {p | ∃ d ∈ cands K w e A, d.available K w g ∧ p = d.tip K w u g} ⊆
      ((N47_2Fin.targetBranch K w e g).map (roundIn u)).trace := by
    rintro _ ⟨d, hd, hav, rfl⟩
    have h2 := ((g3 d hd).1 hav).2.2.1
    rw [(hv d hd).1, (N7_3Fin.map_facts (hgeo d hd hav).sub (placeStep d u hu (hv d hd).2.1 (hv d hd).2.2.1).1).2.1] at h2
    exact h2
  suffices hdens : ∀ p ∈ ((N47_2Fin.targetBranch K w e g).map (roundIn u)).trace, p ∈ disc →
      p ∈ closure {p | ∃ d ∈ cands K w e A, d.available K w g ∧ p = d.tip K w u g} by
    obtain ⟨p, ⟨d, hd, hav, rfl⟩, h2⟩ := firstTime_of_sv s4 hdens hD ha hab hb
    exact ⟨d, hd, hav, h2⟩
  -- the density
  intro p hp hpd
  rw [t2.2.2, hq g, t1.2.2] at hp
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hp
  have hz1 : bm e z ∈ half := by
    obtain ⟨y, hy, h3⟩ := (bijOn_roundIn hu).surjOn hpd
    rw [← injOn_roundIn hu (subset_closure hy) (hT.maps' (s1 hz)) h3]; exact hy
  have hz2 : z ∈ half := by
    rw [← hT.image] at hz1
    obtain ⟨y, hy, h3⟩ := hz1
    rw [← hT.inj h3]; exact hy
  obtain ⟨y, hy, hyz⟩ : exchange z ∈ half := turn_exchange.maps hz2
  have h3 : pt y ∈ (G.map exchange).trace := by
    rw [(N7_3Fin.map_facts s1 (turn_exchange.cont.continuousOn (s := closure half))).2.2, show pt y = exchange z from hyz]
    exact ⟨z, hz, rfl⟩
  have h4 := g2 y hy h3
  have hφ : ContinuousAt (roundIn u ∘ bm e ∘ exchange) (pt y) := by
    refine ContinuousOn.continuousAt (s := half) ?_ (N17_2Far.isOpen_half.mem_nhds ⟨y, hy, rfl⟩)
    exact ((continuousOn_roundIn hu).mono subset_closure).comp (hT.cont.comp turn_exchange.cont).continuousOn
      (hT.maps.comp turn_exchange.maps)
  have hφe : (roundIn u ∘ bm e ∘ exchange) (pt y) = roundIn u (bm e z) := by
    show roundIn u (bm e (exchange (pt y))) = _
    rw [show pt y = exchange z from hyz, N3_2.exchange_exchange]
  rw [← hφe, mem_closure_iff_nhds]
  intro O hO
  obtain ⟨z', ⟨hz1', hz2'⟩, hz3⟩ := mem_closure_iff_nhds.1 h4 _ (inter_mem (hφ hO) (N17_2Far.isOpen_half.mem_nhds ⟨y, hy, rfl⟩))
  obtain ⟨x, hx, l, l1, l2, l3, rfl⟩ := mem_iUnion₂.1 hz3
  have hd : cand e x l ∈ cands K w e A := ⟨x, hx, l, l1, l2, rfl⟩
  obtain ⟨c1, c2, c3⟩ := outward_tip (x := x) l1 l3
  have c1 : ((cand e x l).slit K w g).state.done = false := c1
  have c2 : Lst ((cand e x l).slit K w g) := c2
  have c4 := (((g3 _ hd).2.live c1).1.geo).tip
  have c3 : tip ((st (dual K) (pf K w e) x (bo K e g)).run (dual K) (cs l)) =
      translate (x : ℂ) ((cand e x l).slit K w g).state.past.finish := by
    rw [← c4]; exact c3
  have hav : (cand e x l).available K w g := by
    refine ⟨?_, c2⟩
    rw [c3, ← (turn_translate x).image] at hz2'
    obtain ⟨v, hv1, hv2⟩ := hz2'
    rw [← (turn_translate x).inj hv2]; exact hv1
  refine ⟨_, hz1', cand e x l, hd, hav, ?_⟩
  rw [c3]
  rfl

end IGBlueprint.Lib.N72_2Fin.Ch
