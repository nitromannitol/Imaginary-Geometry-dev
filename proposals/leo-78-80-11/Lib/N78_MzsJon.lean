import IGBlueprint.Lib.N78_MzsGap
import IGBlueprint.Lib.N78_MzsIdx

/-!
# Node 78.1, `cx_cond`: a line which joins the boundary line lands with gap zero

`joined_co`: if the seed line joins the boundary line, the ray and the boundary line have a common arc after the first contact. **`backJoin`**: the converse of
`N78_Myv.mergeJ`: then the ray of the pocket has `GZ` on the bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Msm IGBlueprint.Lib.N78_Myv
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N28_2Fin (Co IsPath)
open IGBlueprint.Lib.N43_2Fin (Xr Lv path_of_fine locArc_of_fine)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns ae_rides)
open IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N78_Mld (ry lv run_time)

attribute [-instance] curveTopology

/-- **The common arc after the first contact.** -/
theorem joined_co {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField} (G : Go q w z d h) {L : Curve} {κ : ℝ → ℝ} {T τ : ℝ} (hT : T ∈ Ioo (0:ℝ) 1)
    (kc : ContinuousOn κ (Ioo 0 1)) (km : StrictMonoOn κ (Ioo 0 1)) (kr : ∀ r ∈ Ioo (0:ℝ) 1, κ r ∈ lv q w z h ∧ L.run r = pt (ry q w z h (κ r)))
    (hoff : ∀ r ∈ Ico (0:ℝ) T, L.run r ∉ (graphPath q w h).trace) (hτ : τ ∈ Ioo (0:ℝ) 1) (hon : L.run T = (graphPath q w h).run τ)
    (hJ : N78_Myu.Joined (graphPath q w h) L) :
    ∃ u > κ T, Icc (κ T) u ⊆ lv q w z h ∧ ∃ σ : ℝ → ℝ, σ (κ T) = τ ∧ N28_2Fin.Fol (ry q w z h) (fun r => value ((graphPath q w h).run r)) (κ T) u σ := by
  set X := graphPath q w h
  have hP := path_of_fine G.fine
  have hhalf : ∀ r ∈ lv q w z h, pt (ry q w z h r) ∈ half := fun r hr => ⟨_, hP.maps hr, rfl⟩
  obtain ⟨t, t', h0, h1, h2, h3⟩ := hJ
  have hTc : T ∈ Icc (0:ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hf : L.firstTime X.trace = T := by
    refine le_antisymm (N4_1.firstTime_le hTc (by rw [hon]; exact ⟨_, Ioo_subset_Icc_self hτ, rfl⟩)) (le_of_not_gt fun hlt => ?_)
    refine hoff _ ⟨(N78_Myu.first_mem _ _).1, hlt⟩ ?_
    rw [(N78_Myu.ends_joined h3).1]; exact ⟨_, ⟨h0.le, h1.le.trans h2⟩, rfl⟩
  have htr : ∀ s ∈ Icc T 1, L.run s ∈ X.trace := fun s hs => by
    have h4 : L.run s ∈ L.run '' Icc (L.firstTime X.trace) 1 := ⟨s, by rwa [hf], rfl⟩
    rw [N78_Myu.after_on h0 h1 h2 h3] at h4
    obtain ⟨r, hr, e⟩ := h4
    exact ⟨r, ⟨h0.le.trans hr.1, hr.2.trans h2⟩, e⟩
  set s₀ := (T + 1) / 2 with hs₀
  have hTs : T < s₀ := by rw [hs₀]; linarith [hT.2]
  have hs1 : s₀ < 1 := by rw [hs₀]; linarith [hT.2]
  have hI : Icc T s₀ ⊆ Ioo (0:ℝ) 1 := fun s hs => ⟨hT.1.trans_le hs.1, hs.2.trans_lt hs1⟩
  have hsurj : ∀ r ∈ Icc (κ T) (κ s₀), ∃ s ∈ Icc T s₀, κ s = r := fun r hr => intermediate_value_Icc hTs.le (kc.mono hI) hr
  have hA : Icc (κ T) (κ s₀) ⊆ lv q w z h := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := hsurj r hr; exact (kr s (hI hs)).1
  obtain ⟨ψ, p1, p2, p3, -⟩ := run_time (X := X) (p := ry q w z h) G.simple (A := Icc (κ T) (κ s₀)) ordConnected_Icc
    (fun r hr => locArc_of_fine G.fine r (hA hr))
    (fun r hr => by
      obtain ⟨s, hs, rfl⟩ := hsurj r hr
      rw [← (kr s (hI hs)).2]; exact htr s ⟨hs.1, hs.2.trans hs1.le⟩)
    (fun r hr h1 => by
      obtain ⟨y, hy⟩ := G.start
      obtain ⟨v, hv, h2⟩ := hhalf r (hA hr)
      rw [h1, hy] at h2
      have h3 : 0 < v.im := hv
      rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3)
    (fun r hr h1 => OnePoint.coe_ne_infty _ (h1.trans G.last))
    (fun r hr τ hτ h1 => by
      obtain ⟨j, τ', h2⟩ := G.ride τ hτ (h1 ▸ hhalf r (hA hr))
      exact ⟨_, τ', h2.germ, G.norev j r (hA hr) τ' h2.mem⟩)
  have hlt : κ T < κ s₀ := km hT (hI ⟨hTs.le, le_rfl⟩) hTs
  have m0 : κ T ∈ Icc (κ T) (κ s₀) := ⟨le_rfl, hlt.le⟩
  refine ⟨κ s₀, hlt, hA, ψ, ?_, p1, p2, fun r hr => ?_⟩
  · refine G.simple (Ioo_subset_Icc_self (p3 _ m0).1) (Ioo_subset_Icc_self hτ) ?_
    rw [(p3 _ m0).2, ← (kr T hT).2]; exact hon
  · show value (X.run (ψ r)) = _
    rw [(p3 r hr).2]; exact N79_1Cross.value_pt _

/-- A line which joins the boundary line gives the index of the ray of the pocket. -/
def BackJoin : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) →
      Jd X (seedCurve p.q (movingWord p j) z 0 h) → GZ (pocketSeed X z) (!n) (pocketRay p.q (movingWord p j) X z hc h)

/-- **The moving line.** -/
theorem backJoin : BackJoin := by
  intro p hp j n z hz κ hκ hν hc
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have h4 := (ae_whole hk hw hz hd).and (ae_go hp.1 hw hz hd)
  rw [hν] at h4
  filter_upwards [innerStep p hp j n z hz κ hκ hν hc, hc, Measure.ae_ae_of_ae_comp h4] with X a0 a1 a2
  by_cases hof : (pocketOf X z).ofChord X
  swap
  · exact ae_of_all _ fun h h1 => absurd h1 hof
  by_cases he : ∃ 𝔭, pocketAt X z 𝔭
  swap
  · exact ae_of_all _ fun h _ h1 => absurd h1 he
  obtain ⟨-, hu, huz⟩ := N78_Mpk.at_spec he
  filter_upwards [a0, a1.1, a2, ae_pocket_field hk hw hof hu hz huz a1.2] with h b0 b1 b2 b3
  intro _ _ hs ⟨_, hJ⟩ y hy hland
  have hin := b0 hof he hs y hy hland
  obtain ⟨⟨c1, ⟨S, hT⟩, c3, c4, c5, ⟨q', c6⟩, c7⟩, hG⟩ := b2
  obtain ⟨d1, ⟨q, d2⟩, d3, d4⟩ := b3
  rw [b1] at hT c3 c4
  have hyo := bank_side he hs hy
  have hfr : realPt y ∈ frontier half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y
  have hq : q = realPt y := d2.finish.symm.trans (N43_2Fin.closeStep (pocketSeed X z) _ (realPt y) hu d1.fine hfr hland).2.1
  rw [hq] at d2
  obtain ⟨f1, f2, -, -, f5⟩ := N4_5J.pocket_facts hof
  obtain ⟨f6, f7, f8⟩ := chart_cl hT.simple c3 hof
  have hIH : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨L, hL, hdg⟩ := N27_4.exists_pairLift_diag (U := H) N27_1Fin.isOpen_H (convex_halfSpace_im_gt 0) hIH f7 f8 f1 hof.2.2.2.2.2.2.2.2.2.1
  have hj : (if 0 < y then 0 else 1 : ℤ) = idx (pocketOf X z).side := by
    have h1 : 0 < (pocketOf X z).side.opp.sign * y := hyo
    cases h2 : (pocketOf X z).side <;> rw [h2] at h1 <;> simp only [Side.opp, Side.sign] at h1
    · exact ite_eq_left (by linarith)
    · exact ite_eq_right (by linarith)
  -- the index of the landing
  have hpos : Tendsto (Passage.ray hWin (pocketSeed X z) (pocketRay p.q (movingWord p j) X z hof h) p.q 0).pos
      (late (Passage.ray hWin (pocketSeed X z) (pocketRay p.q (movingWord p j) X z hof h) p.q 0).I) (𝓝 (y : ℂ)) := by
    have h1 := (N4_5.continuousAt_value (p := realPt y) (OnePoint.coe_ne_infty _)).tendsto.comp (N25_6Fin.tendsto_of_lands hland)
    exact h1.congr' (mem_of_superset (N25_6Fin.late_mem (N25_6Fin.endTime_alive 0)) fun t ht => (d1.fine.pos_eq ht.1).symm)
  obtain ⟨i, hi⟩ := N78_Mzi.exists_index (k := p.q) (θ := 0) d1.fine hu hpos
  obtain ⟨v, κ₁, T, hR, hF₁⟩ := exists_recJ (L := L) hk hu d1 c5 d2 c6 (d4 c7) hof.2.2.2.2.1.1.1.2 hof.2.2.2.2.1.2 f6 f1 f2 f5 hL hdg rfl hin hi
  obtain ⟨r, ω, hS, hω, hX⟩ := exists_shore hk hT c3 hof hyo hin d3 hL hdg
  -- the ray meets `X` first at the landing
  have hoff : ∀ w ∈ Ico (0:ℝ) T, (halfPath p.q 0 (N7_1H.stepsOf p.q (movingWord p j)) z h).run w ∉ (graphPath p.q (movingWord p j) h).trace := fun w hw hqX => by
    have hq := hF₁.early w hw
    have hU := hof.2.2.2.2.1.1.1.1
    have him : (pocketOf X z).chart '' half = onSphere (pocketOf X z).dom := hU.2.2.1.image_eq
    rw [him] at hq
    obtain ⟨x, hx, hx'⟩ := hq
    obtain ⟨z₀, -, h2⟩ := hof.2.2.2.1
    rw [h2] at hx
    rw [b1, ← hx'] at hqX
    exact (connectedComponentIn_subset _ _ hx).2 hqX
  rw [N78_Mpk.seedCurve_eq hz, ← b1] at hJ
  obtain ⟨u, hu', hI, σ, h0, hF⟩ := joined_co hG hF₁.mem hF₁.cont hF₁.mono hF₁.run hoff hω (by rw [b1, hX]; exact hF₁.hit) hJ
  rw [hF₁.time, b1] at hF
  rw [hF₁.time] at hu' hI h0
  have e := index_back hk c1 hT c4 hL hS hω (by rw [hX]; exact hin) hR ⟨u, hu', σ, h0, hF.cont, hF.mono, fun r hr => by
    have e1 : (rayPa p.q (N7_1H.stepsOf p.q (movingWord p j)) z h).pos r = _ := c5.fine.pos_eq (p := .flow p.q 0 0) (θ := 0) (j := 0) (hI hr)
    exact (hF.pos r hr).trans e1.symm⟩
  rw [hj, ← e]; exact hi

end IGBlueprint.Lib.N78_Mzs
