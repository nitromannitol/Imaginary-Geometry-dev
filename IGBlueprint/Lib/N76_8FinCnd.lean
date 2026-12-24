import IGBlueprint.Lib.N76_8FinMea

/-!
# Node 76.8: the first two steps

`condStep`: given the reversed walls, the reversed chord is the unweighted chord between them. The conditional law of the field given the walls is
the finished step `N53_5Fin.kerStep`, so 46.1 is not needed. `pairStep`: the projected walls are the pair of 74.0.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N40_4Fin (walls)
open IGBlueprint.Lib.N48_4Fin (crd line_iff)
open IGBlueprint.Lib.N74_3Fin (crl fr tl crl_prob crl_half meas_fr std_of)
open IGBlueprint.Lib.N77_2Fin (ng ngl proper_ngl)

variable {K : ℝ} {p : Seed} {a c : Passage} {l : Lens}

/-- **The half turn of a gap.** -/
theorem Gap.turn (G : Gap a c l) : ∃ r : ℝ, 0 < r ∧ Gap (ng c) (ng a) (tl r l) := by
  obtain ⟨r,hr,hs⟩ := N74_3Fin.exists_tl G.str G.inc
  refine ⟨r,hr,⟨N74_3Fin.str_turn G.str,line_iff.2 ⟨rfl,proper_ngl G.str.lc⟩,line_iff.2 ⟨rfl,proper_ngl G.str.la⟩,?_,?_,N74_3Fin.inc_tl G.str G.inc hr,hs⟩⟩
  · show range (ngl c.pos) ∩ range (ngl a.pos) = ∅
    rw [N77_2Fin.range_ngl,N77_2Fin.range_ngl,←image_inter (Homeomorph.neg ℂ).injective,inter_comm,G.apart,image_empty]
  · rw [N74_3Fin.gap_turn]; exact G.conn.image _ (Homeomorph.neg ℂ).continuous.continuousOn

/-- The gap of the walls. -/
theorem gap_ae (hK : 8 ≤ K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r,
    Gap (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 (occupiedStrip p (walls p x)) := by
  filter_upwards [N53_5Fin.two_ae hp] with x ⟨_,H⟩
  obtain ⟨o1,o2⟩ := N74_3Fin.strip_spec hK H
  have h1 := H.shape.2.2.2.2.2.1 hK
  exact ⟨H.str,H.shape.1,H.shape.2.1,h1.1,h1.2,o1.1,o2⟩

/-- **The law of the reversed chord of a gap.** -/
theorem turn_law (hK : 8 ≤ K) (G : Gap a c l) (hm : AEMeasurable (lch l) (crl K)) :
    Hi K (logReverse c.packedLine,logReverse a.packedLine) ((crl K).map fun b => logReverse (lch l b)) := by
  have hK4 : 4 < K := by linarith
  have := crl_prob hK4
  obtain ⟨r,hr,G'⟩ := G.turn
  refine ⟨ng c,ng a,tl r l,G',by rw [log_packed G.str.la,log_packed G.str.lc],?_⟩
  have hf := crl_fr hK hr
  have mf := meas_fr hr
  have h1 : ∀ᵐ b ∂crl K, lch (tl r l) (fr r b) = logReverse (lch l b) := by
    have h2 := bar_half (K := K) (by linarith)
    rw [←hf] at h2
    filter_upwards [crl_half hK4,ae_of_ae_map mf.aemeasurable h2] with b g1 g2 using (log_chord hr G.str G.inc g1 g2).symm
  have h3 : AEMeasurable (fun b => lch (tl r l) (fr r b)) (crl K) := (meas_log.comp_aemeasurable hm).congr (h1.mono fun _ h => h.symm)
  have h4 : AEMeasurable (lch (tl r l)) ((crl K).map (fr r)) := N77_1Fin.aem_of_comp (std_of (crl K)) mf.aemeasurable h3
  rw [←hf,AEMeasurable.map_map_of_aemeasurable h4 mf.aemeasurable]
  exact (Measure.map_congr h1).symm

/-- A function of the field, given the walls. -/
theorem ker_fun (hp : p.sector K) {J : Walls → Measure PlaneField} (h : Given (wpField p.r) (walls p) (sectorField p) J) {G : PlaneField → Curve}
    (hm : AEMeasurable (fun x => G (sectorField p x)) (wpField p.r)) : ∃ f : PlaneField → Curve, Measurable f ∧
      Given (wpField p.r) (walls p) (fun x => G (sectorField p x)) (fun d => (J d).map f) ∧
      ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ g ∂J d, f g = G g := by
  have := N40_4Fin.prob_wp hp
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hP : StdAe (wpField p.r) := N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)
  have h1 : AEMeasurable G ((wpField p.r).map (sectorField p)) := N77_1Fin.aem_of_comp hP h.2.1 hm
  have h2 : ∀ᵐ x ∂wpField p.r, h1.mk _ (sectorField p x) = G (sectorField p x) := (ae_of_ae_map h.2.1 h1.ae_eq_mk).mono fun _ h => h.symm
  exact ⟨h1.mk _,h1.measurable_mk,RMk.given_congr (N73_1Fin.given_map_right h h1.measurable_mk) (ae_eq_refl _) h2,
    N40_4Fin.trans_ae h hP (N40_4Fin.std_walls hp h.1) (q := fun _ g => h1.mk _ g = G g) h2⟩

/-- **Step 1.** -/
theorem condStep : CondStep := by
  intro K p hK' hp
  have hK : 8 ≤ K := hK'.le
  have hK4 : 4 < K := hp.1
  have := N40_4Fin.prob_wp hp
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hP : StdAe (wpField p.r) := N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)
  obtain ⟨J,h1,h2⟩ := N53_5Fin.kerStep K p hK hp
  obtain ⟨f,mf,h3,h4⟩ := ker_fun hp h1 (G := fun g => logReverse (highStrip K p g)) (meas_log.comp_aemeasurable (strip_aem hK hp))
  obtain ⟨l1,l2⟩ := line_aem hp
  let s : Walls → Curve × Curve := fun d => (logReverse (wallLines p d).2.packedLine,logReverse (wallLines p d).1.packedLine)
  have hs : AEMeasurable s ((wpField p.r).map (walls p)) := (meas_log.comp_aemeasurable l2).prodMk (meas_log.comp_aemeasurable l1)
  have hG := N42_4Fin.ae_walls hp (q := fun d => Gap (wallLines p d).1 (wallLines p d).2 (occupiedStrip p d)) (gap_ae hK hp)
  have hR : ∀ᵐ d ∂(wpField p.r).map (walls p), Hi K (s d) ((J d).map f) := by
    filter_upwards [h2,h4,h1.2.2.2.1,hG] with d ⟨_,_,_,j3,j4⟩ hf hpr G
    have hpr' := hpr
    set l := occupiedStrip p d
    have m1 : AEMeasurable (fun h => crd K p h l) (J d) := measurable_fst.comp_aemeasurable j3.1
    have m2 : (J d).map (fun h => crd K p h l) = crl K := by
      have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst (α := Curve) (β := HField)).aemeasurable j3.1
      exact h1.symm.trans ((congrArg (Measure.map Prod.fst) j3.2).trans (N15_6.paired_fst (by linarith) (N3_2.ordered_adj _ _)))
    have h5 : ∀ᵐ h ∂J d, logReverse (lch l (crd K p h l)) = f h := by
      filter_upwards [j4,hf] with h ⟨a1,_⟩ a2
      rw [a2,a1]; rfl
    have h6 : ∀ᵐ h ∂J d, lch l (crd K p h l) = logReverse (f h) := by
      filter_upwards [h5] with h a1
      rw [←a1,log_log]
    have h7 : AEMeasurable (lch l) (crl K) := by
      rw [←m2]
      exact N77_1Fin.aem_of_comp (std_of (J d)) m1 ((meas_log.comp mf).aemeasurable.congr (h6.mono fun _ h => h.symm))
    have h8 := turn_law hK G h7
    have h9 : (J d).map f = (crl K).map fun b => logReverse (lch l b) := by
      conv_rhs => rw [←m2]
      rw [AEMeasurable.map_map_of_aemeasurable (by rw [m2]; exact meas_log.comp_aemeasurable h7) m1]
      exact (Measure.map_congr h5).symm
    rw [h9]; exact h8
  obtain ⟨ν,n1,n2⟩ := cond_coarse hP h3 hs (S := tks p) (fun _ => rfl) hR fun z ν ν' => hi_uniq (by linarith)
  exact ⟨ν,n1,(N26_1Fin.ae_push hP n1.1 (q := fun z => Hi K z (ν z)) n2).mono fun _ h => hi_occ h⟩

/-- **Step 2.** -/
theorem pairStep : PairStep := by
  intro h K p hp
  obtain ⟨hS,hM⟩ := N74_3Fin.pairStep h K p hp
  have hw := N74_3Fin.wall_lifts hp
  have e1 : ∀ᵐ x ∂wpField p.r, (prj2 ∘ bks p) x = N74_3Fin.prs p x := by
    filter_upwards [hw] with x ⟨a1,a2⟩
    exact Prod.ext a1.2 a2.2
  have e2 : ∀ᵐ x ∂wpField p.r, (prj2 ∘ tks p) x = swapReversed (N74_3Fin.prs p x) := by
    filter_upwards [hw] with x ⟨a1,a2⟩
    have pa := (line_iff.1 a1.1).2
    have pc := (line_iff.1 a2.1).2
    refine Prod.ext ?_ ?_
    · show (logReverse (wallLines p (walls p x)).2.packedLine).map expPacked = invertedReverse _
      rw [log_packed pc]; exact (N77_2Fin.ng_lifts a2).2
    · show (logReverse (wallLines p (walls p x)).1.packedLine).map expPacked = invertedReverse _
      rw [log_packed pa]; exact (N77_2Fin.ng_lifts a1).2
  rw [Measure.map_congr e1,Measure.map_congr e2]
  rw [AEMeasurable.map_map_of_aemeasurable N74_0Fin.meas_swapReversed.aemeasurable hS] at hM
  exact hM

end IGBlueprint.Lib.N76_8Fin
