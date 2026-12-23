import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N47_2FinRad

/-!
# Node 47.2: the assembly, first part

What the two open inputs and the steps give almost surely: `radial_facts` for the radial path, `split_facts` for the comparison with one
boundary chord, `word_facts` for one stopped word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (radialTarget interiorTarget interiorGraph)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem half_closure {e : Sph} (h : e ∈ frontier half) : e ∈ closure half := frontier_subset_closure h

theorem not_half {e : Sph} (h : e ∈ frontier half) : e ∉ half := fun h1 => by
  rw [N1_2.isRegion_half.1.frontier_eq] at h; exact h.2 h1

/-! ### The radial path -/

/-- An almost sure property of the radial law holds for the radial target. -/
theorem of_radial (hK : 0 < K) (h : interiorGraph K w u) {p : Radial → Prop}
    (hp : ∀ᵐ r ∂radial K 0 (w.circular K u), p r) : ∀ᵐ g ∂w.field K, p (radialTarget K w u g) := by
  obtain ⟨hleg, -, -, -, ⟨hm, hl⟩, -⟩ := h
  have h1 := ((N35_2Fin.diskK_spec K 0 (w.diskConstant K u) hK).2 _ hleg.1).1.1
  rw [zero_div] at h1
  rw [← h1] at hp
  have h2 := ae_of_ae_map measurable_fst.aemeasurable hp
  rw [← hl] at h2
  exact ae_of_ae_map hm h2

theorem radial_facts (h35 : Open35_3) (hF : FuseStep) (hS : SpanStep) (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, let r := radialTarget K w u g
      Whole r ∧ (8 ≤ K → ∀ t, ¬ r.allFused (w.circular K u) t) ∧
        ∀ t, r.beforeFusion (w.circular K u) t → r.untouched (w.circular K u) t := by
  have hK0 : 0 < K := by linarith
  have h1 := ((h35 K w hK hw disc _ _ _ (strip_roundIn hu)).2.1 u hu).1
  have h2 : ∀ᵐ r ∂radial K 0 (w.circular K u), N35_4FinRad.Fine r :=
    N35_4FinRad.ae_fine hK0 h1.1 (by rw [h1.2.1]; linarith)
  have h3 : ∀ᵐ r ∂radial K 0 (w.circular K u), 8 ≤ K → ∀ t, ¬ r.allFused (w.circular K u) t := by
    by_cases h8 : 8 ≤ K
    · filter_upwards [hF K w u h8 hw hu] with r hr _ using hr
    · exact ae_of_all _ fun r h => absurd h h8
  filter_upwards [of_radial hK0 h1 h2, of_radial hK0 h1 h3, of_radial hK0 h1 (hS K w u hK hw hu)] with g a b c
  exact ⟨⟨a.life, a.valid, a.lim, a.cont⟩, b, c⟩

theorem path_round {r : Radial} (h : Whole r) (hu : u ∈ H) : (r.path.map (diskToHalf u)).map (roundIn u) = r.path := by
  have hc := h.cont_path
  have hsub : ∀ v ∈ unitInterval, pathF r v ∈ closure disc := fun v _ => by
    unfold pathF
    split_ifs
    · exact mem_cdisc.2 (h.tip_mem _)
    · exact mem_cdisc.2 (by simp)
  have htr : r.path.trace ⊆ closure disc := by
    rw [path_def, N5_2.trace_ofFun hc]
    rintro _ ⟨v, hv, rfl⟩; exact hsub v hv
  have hd := (N59_2Fin.continuous_diskToHalf u hu)
  rw [N17_2Chart.map_map compact_cdisc compact_chalf htr hd.continuousOn (fun x hx => by
    rw [← image_dth hu]; exact mem_image_of_mem _ hx) (continuousOn_roundIn hu),
    N17_2Chart.map_congr (g := id) htr (show EqOn (roundIn u ∘ diskToHalf u) id (closure disc) from fun x hx => roundIn_dth hu hx)]
  exact N61_1.map_id_curve _

/-- **The radial path and the chord to another target agree up to the split.** -/
theorem split_facts (h35 : Open35_3) (hF : FuseStep) (hS : SpanStep) (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H)
    {e : Sph} (he : e ∈ frontier half) : ∀ᵐ g ∂w.field K,
      agreeToSplit disc (roundIn u e) (roundIn u (pt u)) ((targetBranch K w e g).map (roundIn u)) (radialTarget K w u g).path := by
  have hu' : pt u ∈ half := ⟨u, hu, rfl⟩
  have h1 := (h35 K w hK hw disc _ _ _ (strip_roundIn hu)).2.2.2 e (half_closure he) (pt u) (subset_closure hu')
    (fun h => not_half he (h ▸ hu'))
  filter_upwards [h1, radial_facts h35 hF hS hK hw hu] with g h2 h3
  have h0 : pt u ≠ pt 0 := fun h => by
    have hp : (0 : ℝ) < u.im := hu
    rw [OnePoint.coe_injective h] at hp; simp at hp
  have h4 : targetBranch K w (pt u) g = (radialTarget K w u g).path.map (diskToHalf u) := by
    unfold targetBranch
    rw [ite_eq_right h0, ite_eq_right (show pt u ≠ pole from OnePoint.coe_ne_infty u), ite_eq_left hu']; rfl
  rw [h4, path_round h3.1 hu] at h2
  exact h2

/-! ### One stopped word -/

/-- The slit read in the disc. -/
theorem word_facts (h42 : Open42_2) (hS : SlitStep) (hW : WalkStep) (hF : FillStep) (hB : BandStep) (hP : PlaceStep)
    (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) {d : Candidate} (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → comparison d K w u g ∧ (cut d K w u g).start = pt (cis (2*u.arg)) := by
  have h1 := ae_imp_of_ae_restrict (h42 K w disc _ _ d.e (roundIn u) d.x d.plan hK hw.1 (strip_roundIn hu) hd.1 hd.2.1
    (fun _ => hw) hd.2.2.1 hd.2.2.2).2.1
  have h4 : ∀ᵐ g ∂w.field K, 8 ≤ K → d.available K w g → ∀ C : Chamber,
      C.gap (d.walks K w g .left) (d.walks K w g .right) → closure C.U ⊆ ((tipChord (d.slit K w g) K).map exchange).trace := by
    by_cases h8 : 8 ≤ K
    · filter_upwards [hF h42 K w d h8 hw hd] with g hg _ using hg
    · exact ae_of_all _ fun g h => absurd h h8
  filter_upwards [h1, hS K w d hK hw hd, hW h42 K w d hK hw hd, h4] with g h1 h2 h3 h4 ha
  have h1 : firstAt (d.slit K w g) K (d.place u) (boundary d K w u g) := h1 ha
  have h2 := h2 ha
  obtain ⟨c1, c2, c3⟩ := h3 ha
  have htip : ((d.slit K w g).state.past.map (d.place u)).finish = d.tip K w u g :=
    (N59_2Fin.map_facts' compact_chalf h2.geo.sub (hP d u hu hd.1 hd.2.1).1).2.1
  have hcut : cut d K w u g = (tipChord (d.slit K w g) K).map (d.place u ∘ (d.slit K w g).state.chart ∘ exchange) := by
    rw [← h1.2.2.2.1, htip]; rfl
  have h5 := hB K u d (d.slit K w g) (d.walks K w g) (tipChord (d.slit K w g) K) hu hd.1 hd.2.1 h2
    ⟨c1, c2, c3, fun h8 => h4 h8 ha⟩
  rw [← hcut] at h5
  exact ⟨⟨h1, c3, h5.2⟩, h5.1⟩

end IGBlueprint.Lib.N47_2Fin
