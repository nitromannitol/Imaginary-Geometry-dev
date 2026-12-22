import IGBlueprint.Lib.N7_4FinYCH
import IGBlueprint.Lib.N7_4FinY

/-!
# Node 7.4: the second line given the first one, after a cut of the first one

`Kin`: the law of the second line in the pocket of a first line. `kin_cut`: this law is the image, in the chart
of the cut, of the law for the rest of the first line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb Side1 realPt_inj realPt_mem sign_ne sign_opp)
open IGBlueprint.Lib.N8_4Fin (ss)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {v v' : Word} {a d : Stage} {T : ℝ≥0}

/-- The heights in the pocket of a line, for any word. -/
theorem pocket_hts {c : Curve} {q : Pocket} (h : Side1 s c q) (v : Word) :
    Hts k s v c q.chart (q.pocketHeights v k) := by
  refine ⟨{0}, finite_singleton _, fun y _ => ⟨fun z hz hzc => ?_, fun hm => ?_⟩⟩
  · unfold Pocket.pocketHeights
    by_cases hys : y ∈ q.side.ray
    · rw [ite_eq_left hys]
      unfold Pocket.atReal
      rw [hz]
      rfl
    · refine absurd (h.right (x := y) ?_) (hz ▸ hzc)
      rw [h.side] at hys
      have : ¬ 0 < s.opp.sign * y := hys
      rw [sign_opp] at this
      linarith
  · unfold Pocket.pocketHeights
    rw [ite_eq_right fun hys => ?_, h.side, sign_opp]
    · ring
    · rw [h.side] at hys
      exact disjoint_left.1 h.walk.off hm (h.to_opp hys)

/-- **The heights in the pocket of a line and in the pocket of its rest.** -/
theorem pocket_aeq (hv : v.ordered) (hr : N42_1Fin.Reg v a) (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    (hc : Cuts a T d) (hrw : a.reword v T = N7_3Fin.pushed v a.toDrive.realDriver T)
    (hv' : Aeq (v'.heights k) ((a.reword v T).heights k)) {q q' : Pocket} (h1 : Side1 s a.path q)
    (h2 : Side1 s d.path q') {A : ℝ ≃o ℝ} (hA : Iso s.opp a T A) {δ c : ℝ} (hδ : 0 < δ)
    (hZ : ∀ y : ℝ, a.zipChart T (q'.chart (realPt y)) = q.chart (realPt (δ * y + c))) :
    Aeq (q'.pocketHeights v' k) fun y => q.pocketHeights v k (δ * y + c) := by
  obtain ⟨S₁, hS₁, H1⟩ := pocket_hts (k := k) h1 v
  obtain ⟨S₂, hS₂, H2⟩ := pocket_hts (k := k) h2 v'
  obtain ⟨S₃, hS₃, H3⟩ := hv'
  obtain ⟨S₄, hS₄, H4⟩ := op_heights hA hv k
  have hf1 : {y : ℝ | δ * y + c ∈ S₁}.Finite := finite_affine hδ.ne' c hS₁
  have hf2 := finite_pre h2.emb ((hS₃.union hS₄).insert (s.opp.sign * A 0))
  obtain ⟨-, hTr⟩ := cut_trace hc
  refine ⟨(S₂ ∪ {y : ℝ | δ * y + c ∈ S₁}) ∪ _, (hS₂.union hf1).union hf2, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hy
  obtain ⟨⟨hy2, hy1⟩, hy3⟩ := hy
  have H1y := H1 _ hy1
  rw [← hZ] at H1y
  beta_reduce
  rcases lt_or_ge (s.sign * y) 0 with h5 | h5
  · obtain ⟨z, hz, h6⟩ := real_mem (h2.to_opp (y := y) (by show 0 < s.opp.sign * y; rw [sign_opp]; linarith))
    have hz3 : z ∉ insert (s.opp.sign * A 0) (S₃ ∪ S₄) := fun hm => hy3 ⟨z, hm, h6⟩
    simp only [mem_insert_iff, mem_union, not_or] at hz3
    have h7 : realPt z ∉ d.path.trace := fun hm => disjoint_left.1 h2.walk.off hm ⟨z, hz, rfl⟩
    rw [(H2 y hy2).1 z h6 h7, H3 z hz3.2.1, hrw]
    have hzq : z = s.opp.sign * (s.opp.sign * z) := (ss _ z).symm
    set p := s.opp.sign * z with hp
    rw [h6] at H1y
    rw [hzq] at H1y ⊢
    have hq4 : s.opp.sign * p ∉ S₄ := hzq ▸ hz3.2.2
    have hq0 : p ≠ A 0 := fun h => hz3.1 (by rw [hzq, h])
    rcases lt_or_gt_of_ne hq0 with h8 | h8
    · rw [(H4 p hz hq4).2 h8, H1y.2 (by rw [hTr]; exact Or.inl (flank_seg hr hT hTl.le hA hz h8)), sign_opp]
      ring
    · have hr0 : 0 < A.symm p := by rw [A.lt_symm_apply]; exact h8
      have h9 := hA.zip _ hr0
      rw [A.apply_symm_apply] at h9
      rw [(H4 p hz hq4).1 _ hr0 (A.apply_symm_apply p).symm,
        H1y.1 _ h9 fun hm => disjoint_left.1 h1.walk.off hm (ray_mem hr0)]
  · have h6 := h2.right h5
    rw [(H2 y hy2).2 h6, H1y.2 (by rw [hTr]; exact Or.inr ⟨_, h6, rfl⟩)]

/-- **A line is good exactly when its rest is good.** -/
theorem gd_cut (hr : N42_1Fin.Reg v a) (ha : Pre a) (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    (hs : a.path.Simple) (hoff : Disjoint (a.segment T).trace s.physicalRay) (hLd : Line d.path) :
    (a.path ∈ Gd s ↔ d.path ∈ Gd s) ∧ (a.path ∈ Gd s → a.life = ⊤) := by
  have htop : ∀ {b : Stage}, b.generated → b.path.finish = pole → b.life = ⊤ := fun hg h =>
    N4_5ZE.life_top_of_pole hg (h ▸ N7_3Fin.finish_mem _)
  refine ⟨⟨fun h => rest_gd hr ha hT hc (htop hr.gen h.1) h hLd, fun h => ?_⟩, fun h => htop hr.gen h.1⟩
  have h1 := htop hc.pre.gen h.1
  have h2 : a.life = ⊤ := by
    by_contra hn
    exact ENNReal.sub_ne_top hn (hc.life.symm.trans h1)
  exact ⟨StrongMarkov.path_finish' hr.gen h2, hs, (off_cut hr ha hT hTl hc s hoff).2 h.2.2⟩

/-- The law of the second line in the pocket of the first line `c`. -/
def Kin (k : ℝ) (s : Side) (w : Word) (e : ℝ) (c : Curve) (K : Measure Curve) : Prop :=
  (c ∉ Gd s → K = 0) ∧ (c ∈ Gd s → ∃ x₀, 0 ≤ s.sign * x₀ ∧ (pk s c).chart (realPt x₀) = realPt e ∧
    (wdOf k (hin k s w c) x₀).ready ∧
    K = (chordal k (wdOf k (hin k s w c) x₀)).map fun A => A.map ((pk s c).chart ∘ aff 1 x₀))

/-- The law of the second line sits in the closed half-plane. -/
theorem kin_sub (hk : ordinary k) {c : Curve} (hc : Line c) {K : Measure Curve} (hK : Kin k s w e c K) :
    ∀ᵐ y ∂K, y.trace ⊆ closure half := by
  by_cases hg : c ∈ Gd s
  swap
  · rw [hK.1 hg]; simp
  obtain ⟨x₀, -, -, hrdy, rfl⟩ := hK.2 hg
  have hE : Emb ((pk s c).chart ∘ aff 1 x₀) := (side1_pk hc hg).emb.comp (Emb.aff one_pos _)
  exact (law_map ((ae_line' hk hrdy).mono fun c hc => hc.sub) hE.cont hE.maps continuousOn_id).1

/-- **The second line given the first one, after a cut of the first one.** -/
theorem kin_cut (hk : ordinary k) (he : 0 ≤ s.sign * e) (hw : w.ready) (hr : N42_1Fin.Reg w a) (ha : Pre a)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    (hrw : a.reword w T = N7_3Fin.pushed w a.toDrive.realDriver T) (hrdy : (a.reword w T).ready)
    (hs : a.path.Simple) (hoff : Disjoint (a.segment T).trace s.physicalRay) (hLa : Line a.path)
    (hLd : Line d.path) {K K' : Measure Curve} (hK : Kin k s w e a.path K)
    (hK' : Kin k s (mW k w a T) (mE s e a T) d.path K') : K = K'.map fun c => c.map (a.zipChart T) := by
  obtain ⟨hiff, htop⟩ := gd_cut hr ha hT hTl hc hs hoff hLd
  by_cases hg : a.path ∈ Gd s
  swap
  · rw [hK.1 hg, hK'.1 fun h => hg (hiff.2 h), Measure.map_zero]
  have hg' := hiff.1 hg
  obtain ⟨x₀, -, hx, -, rfl⟩ := hK.2 hg
  obtain ⟨x', -, hx', hrdy', rfl⟩ := hK'.2 hg'
  obtain ⟨A, hA⟩ := op_iso hr hT hTl.le hoff
  have h1 := side1_pk hLa hg
  have h2 := side1_pk hLd hg'
  have hroot : a.zipChart T ((pk s d.path).chart (realPt x')) = (pk s a.path).chart (realPt x₀) := by
    have h3 := hA.loc _ he
    rw [ss] at h3
    rw [hx, hx']
    unfold mE
    rw [h3, hA.zip' hc.cont he, ss]
  obtain ⟨-, h3⟩ := pk_cut hr ha hT hc (htop hg) hLa hg hLd
  obtain ⟨δ, hδ, hZ⟩ := h3 x' x₀ hroot
  have hZ' : ∀ y : ℝ, a.zipChart T ((pk s d.path).chart (realPt y)) =
      (pk s a.path).chart (realPt (δ * y + (x₀ - δ * x'))) := fun y => by
    have h4 := hZ (realPt_mem (y - x'))
    simp only [Function.comp_apply, N17_2Chart.dilation_eq, N7_3Fin.aff_realPt] at h4
    rwa [show 1 * (y - x') + x' = y by ring,
      show 1 * (δ * (y - x') + 0) + x₀ = δ * y + (x₀ - δ * x') by ring] at h4
  have hm : (mW k w a T).heights k = (a.reword w T).heights k := (can_facts hk.1 hrdy.1).2.2.1
  have hA' : Iso s.opp.opp a T A := by rw [opp_opp]; exact hA
  have hH := pocket_aeq (k := k) hw.1 hr hT hTl hc hrw (v' := mW k w a T)
    ⟨∅, finite_empty, fun y _ => congrFun hm y⟩ h1 h2 hA' hδ hZ'
  have hH' : Aeq (hin k s (mW k w a T) d.path) fun y => hin k s w a.path (δ * y + (x₀ - δ * x')) := by
    obtain ⟨S, hS, h4⟩ := hH
    refine ⟨S, hS, fun y hy => ?_⟩
    have h5 := h4 y hy
    unfold hin
    rw [h5]
  have hS1 : Stp (hin k s w a.path) := (stp_pocket h1.chord w k).add _
  have hS2 : Stp (hin k s (mW k w a T) d.path) := (stp_pocket h2.chord _ k).add _
  rw [(wdOf_dil hk.1 hS1 hS2 hδ hH' (show δ * x' + (x₀ - δ * x') = x₀ by ring)).1]
  have hsub := (ae_line' hk hrdy').mono fun c (hc : Line c) => hc.sub
  have hD := emb_dil hδ
  have hE1 : Emb ((pk s a.path).chart ∘ aff 1 x₀) := h1.emb.comp (Emb.aff one_pos _)
  have hE2 : Emb ((pk s d.path).chart ∘ aff 1 x') := h2.emb.comp (Emb.aff one_pos _)
  rw [(law_map hsub hD.cont hD.maps hE1.cont).2, (law_map hsub hE2.cont hE2.maps hc.cont).2]
  refine Measure.map_congr ?_
  filter_upwards [hsub] with c hcs
  exact N17_2Chart.map_congr hcs fun p hp => (hZ hp).symm

end IGBlueprint.Lib.N7_4Fin
