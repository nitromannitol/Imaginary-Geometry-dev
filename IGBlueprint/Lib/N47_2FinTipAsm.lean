import IGBlueprint.Lib.N47_2FinTipSvl
import IGBlueprint.Lib.N47_2FinTipDic
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N9_4FinLnd
import IGBlueprint.Lib.N42_3FinCone

/-!
# Node 47.2, the step `TipStep`

`tipStep`: the first visits of the tips of countably many candidates are dense in the time of a boundary chord. The tips
of the candidates `cands K w e Θ` with rational angles `Θ` have the chord in their closure (light cone, `cone_roots`); they lie on
the chord (node 42.2); every time window has a point that the chord visits in this window only (`ae_sv`); so a tip near this point
has all its visits in the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin InteractingSLE
open IGBlueprint.Lib.N40_1Fin (tip Al cs)
open IGBlueprint.Lib.N42_3Fin (Tips ratT HasData)

variable {K : ℝ} {w : Word} {e : Sph} {u : ℂ}

/-- The word of a branch, its field, and its chart. -/
def bw (K : ℝ) (w : Word) (e : Sph) : Word := if e = pole then w else w.retarget K (value e).re
def bf (K : ℝ) (e : Sph) (g : HField) : HField := if e = pole then g else targetField K (value e).re g
def bm (e : Sph) : SphereMap := if e = pole then id else targetMap (value e).re

/-- **The branch as a chord of its own word.** -/
theorem branch_facts (h35 : Open35_3) (hK : 4 < K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    (bw K w e).legal ∧ AEMeasurable (bf K e) (w.field K) ∧ (w.field K).map (bf K e) = (bw K w e).field K ∧ Turn (bm e) ∧
      ∀ g, N47_2Fin.targetBranch K w e g = (graphPath K (bw K w e) (bf K e g)).map (bm e) := by
  have hK0 : 0 < K := by linarith
  unfold bw bf bm
  by_cases hp : e = pole
  · simp only [ite_eq_left hp]
    refine ⟨hw.1, aemeasurable_id, Measure.map_id, turn_id, fun g => ?_⟩
    unfold N47_2Fin.targetBranch
    rw [ite_eq_right h0, ite_eq_left hp, N61_1.map_id_curve]
  · simp only [ite_eq_right hp]
    have hn := value_ne_zero he h0 hp
    obtain ⟨-, -, h1, -⟩ := h35 K w hK hw disc _ _ (roundIn Complex.I) (strip_roundIn (show (0 : ℝ) < Complex.I.im by simp))
    obtain ⟨a1, -, a3, a4⟩ := h1 _ hn
    refine ⟨a1, a3.snd, ?_, turn_target hn, fun g => ?_⟩
    · rw [← N37_3.paired_snd hK0 a1.1, ← a4, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a3]
      rfl
    · unfold N47_2Fin.targetBranch
      rw [ite_eq_right h0, ite_eq_right hp, ite_eq_right]
      · rfl
      · intro h
        rw [N1_2.isRegion_half.1.frontier_eq] at he
        exact he.2 h

/-- The outward field of the branch. -/
def bo (K : ℝ) (e : Sph) (g : HField) : HField := centeredOut (dual K) (bf K e g)

theorem slit_bo (e : Sph) (x : ℝ) (l : List (ℝ × ℝ≥0)) (g : HField) :
    slitField (cand e x l) K g = moveField hWin x 0 (bo K e g) := rfl

theorem moved_zero (b : Steps) : b.moved 0 = b := by
  unfold Steps.moved
  simp

theorem bo_data (hK : 0 < K) (hw : w.ordered) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    HasData (w.field K) (bo K e) (pf K w e) := by
  obtain ⟨h1, h2⟩ := slit_law (K := K) hK hw (cand e 0 []) he h0
  have e1 : slitField (cand e 0 []) K = bo K e := funext fun g => pull_zero (bo K e g)
  rw [e1] at h1 h2
  have h3 : (w.field K).map (bo K e) = (pf K w e).law := h2.trans (congrArg Steps.law (moved_zero (pf K w e)))
  have h4 : HasData (pf K w e).law id (pf K w e) := N27_4Fin.gff_law (profile_valid (cand e 0 []) K w)
  rw [← h3] at h4
  exact ⟨h1, fun v hv => InteractingSLE.Restart.isZBGFFProcess_comp h1 (h4.2 v hv)⟩

/-- **The branch in the closed half-plane, with points visited in one window only.** -/
theorem branch_sv (h35 : Open35_3) (hK : 4 < K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    ∀ᵐ g ∂w.field K, (graphPath K (bw K w e) (bf K e g)).trace ⊆ closure half ∧
      SV half (graphPath K (bw K w e) (bf K e g)).run := by
  have hK0 : 0 < K := by linarith
  obtain ⟨h1, h2, h3, -, -⟩ := branch_facts h35 hK hw he h0
  have h4 := (N3_2.ae_trace hK0 h1.1).and (ae_sv hK h1)
  have h5 := N9_4Fin.ae_field hK0 h1.1 h4
  rw [← h3] at h5
  exact ae_of_ae_map h2 h5

/-- **The chord is in the closure of the tips.** -/
theorem branch_cone (h35 : Open35_3) (hK : 4 < K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0)
    {A : Set ℝ} (hA : A.Countable) (hi : A ⊆ ordinaryAngles) (hc : ordinaryAngles ⊆ closure A) :
    ∀ᵐ g ∂w.field K, ∀ z ∈ IGBlueprint.H,
      pt z ∈ ((graphPath K (bw K w e) (bf K e g)).map exchange).trace →
        pt z ∈ closure (⋃ x ∈ rts (dual K) (pf K w e), Tips (dual K) A ratT (st (dual K) (pf K w e) x (bo K e g))) := by
  have hK0 : 0 < K := by linarith
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk := dual_flowing hK
  have hb : (pf K w e).valid := profile_valid _ K w
  have hf := bo_data (K := K) hK0 hw.1.1 he h0
  obtain ⟨W, ζ, h1, h2, h3⟩ := N42_3Fin.chord_step K (bw K w e) hK (branch_facts h35 hK hw he h0).1 (w.field K) (bo K e) hf
  have hs : ∀ x : ℝ, Strt (w.field K) (dual K) (bo K e) (fun g => st (dual K) (pf K w e) x (bo K e g))
      (((pf K w e).moved x).word (dual K) 0 0) 0 x := fun x =>
    strt_st hk.1 hb hf.1 (slit_law (K := K) hK0 hw.1.1 (cand e x []) he h0).2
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
theorem tipStep : TipStep := by
  intro h35 h42 K w u e hK hw hu he h0
  obtain ⟨A, hA, hi, hc⟩ := N42_3Fin.ratAngles
  have hv : ∀ d ∈ cands K w e A, d.e = e ∧ d.valid K w := fun d hd => cands_valid hK he h0 hi hd
  refine ⟨cands K w e A, cands_countable hA, hv, ?_⟩
  obtain ⟨-, -, -, hT, hq⟩ := branch_facts h35 hK hw he h0
  have h1 : ∀ᵐ g ∂w.field K, ∀ d ∈ cands K w e A, (d.available K w g →
      firstAt (d.slit K w g) K (d.place u) ((N47_2Fin.targetBranch K w d.e g).map (roundIn u))) ∧
      N42_1Fin.St (dual K) ((d.profile K w).moved d.x) (d.plan ++ tipPlan) (d.slit K w g) :=
    (ae_ball_iff (cands_countable hA)).2 fun d hd => by
      have hd' := (hv d hd).2
      exact (ae_imp_of_ae_restrict (h42 K w disc _ _ d.e (roundIn u) d.x d.plan hK hw.1 (strip_roundIn hu) hd'.1 hd'.2.1
        (fun _ => hw) hd'.2.2.1 hd'.2.2.2).2.1).and (slit_ae hK hw hd' (slit_state hK hw hd'))
  filter_upwards [branch_sv h35 hK hw he h0, branch_cone h35 hK hw he h0 hA hi hc, h1] with g g1 g2 g3 a b ha hab hb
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

end IGBlueprint.Lib.N47_2FinTip
