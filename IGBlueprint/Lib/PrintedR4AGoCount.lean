import IGBlueprint.Lib.PrintedR4AWindow
import QuantumZipper.Proofs.RS.GenerationCor
import QuantumZipper.Proofs.Loewner.ForwardHolo

/-!
# Countably many windows

A point off the hull lies on the starting point of one of countably many polyline windows which
contain the hull.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open QuantumZipper (H fwdHull)

namespace IGBlueprint.PrintedIV.R4A

private def ratPt (a : ℚ × ℚ) : ℂ := ((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * I

private theorem denseRange_ratPt : DenseRange ratPt := by
  have h1 : DenseRange (Prod.map (fun x : ℚ => (x : ℝ)) (fun x : ℚ => (x : ℝ))) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have h2 := (equivRealProdCLM.symm.surjective.denseRange).comp h1
    equivRealProdCLM.symm.continuous
  convert h2 using 1
  funext a
  apply Complex.ext <;> simp [ratPt]

/-- Rational polylines join a point of a connected open set to its rational points. -/
private theorem exists_ratPolyline {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {z : ℂ}
    (hz : z ∈ U) (q : ℚ × ℚ) (hq : ratPt q ∈ U) :
    ∃ l : List (ℚ × ℚ), (∀ k < l.length, segment ℝ (polyV z l k) (polyV z l (k + 1)) ⊆ U) ∧
      polyV z l l.length = ratPt q := by
  set R : ℂ → ℂ → Prop := fun u v => (∃ a, v = ratPt a) ∧ segment ℝ u v ⊆ U with hR
  have hlist : ∀ v, Relation.ReflTransGen R z v → ∃ l : List (ℚ × ℚ),
      (∀ k < l.length, segment ℝ (polyV z l k) (polyV z l (k + 1)) ⊆ U) ∧
        polyV z l l.length = v := by
    intro v hv
    induction hv with
    | refl => exact ⟨[], by simp, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, h1, h2⟩ := ih
      obtain ⟨⟨a, rfl⟩, hs⟩ := hbc
      have hold : ∀ k ≤ l.length, polyV z (l ++ [a]) k = polyV z l k := by
        intro k hk
        cases k with
        | zero => rfl
        | succ k => simp only [polyV, List.getD_append l [a] (0, 1) k (Nat.lt_of_succ_le hk)]
      have hnew : polyV z (l ++ [a]) (l.length + 1) = ratPt a := by
        simp [polyV, ratPt, List.getD_eq_getElem?_getD]
      refine ⟨l ++ [a], fun k hk => ?_, by simpa using hnew⟩
      rw [List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with h | h
      · rw [hold k h.le, hold (k + 1) h]
        exact h1 k h
      · rw [h, hold _ le_rfl, hnew, h2]
        exact hs
  set A : Set ℂ := {u | u ∈ U ∧ ∃ v, Relation.ReflTransGen R z v ∧ segment ℝ v u ⊆ U} with hA
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro u ⟨-, v, hv, hs⟩
    have hcpt : IsCompact (segment ℝ v u) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨δ, hδ, hsub⟩ := hcpt.exists_cthickening_subset_open hU hs
    refine ⟨δ, hδ, fun u' hu' => ?_⟩
    have hseg : segment ℝ v u' ⊆ cthickening δ (segment ℝ v u) := by
      rintro y ⟨a, b, ha, hb, hab, rfl⟩
      refine mem_cthickening_of_dist_le _ (a • v + b • u) _ _ ⟨a, b, ha, hb, hab, rfl⟩ ?_
      rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      exact (mul_le_of_le_one_left dist_nonneg hb1).trans (mem_ball.1 hu').le
    exact ⟨hsub (hseg (right_mem_segment _ _ _)), v, hv, hseg.trans hsub⟩
  have hUA : U ⊆ A := by
    refine hc.subset_of_closure_inter_subset hAo ⟨z, hz, hz, z, .refl, by simpa⟩ ?_
    rintro u ⟨hcl, hu⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU u hu
    obtain ⟨u', h1, h2⟩ := mem_closure_iff.1 hcl (ball u ε) isOpen_ball (mem_ball_self hε)
    obtain ⟨a, ha⟩ := denseRange_ratPt.exists_mem_open (isOpen_ball.inter hAo) ⟨u', h1, h2⟩
    obtain ⟨-, v, hv, hs⟩ := ha.2
    exact ⟨hu, ratPt a, hv.tail ⟨⟨a, rfl⟩, hs⟩,
      ((convex_ball u ε).segment_subset ha.1 (mem_ball_self hε)).trans hball⟩
  obtain ⟨-, v, hv, hs⟩ := hUA hq
  exact hlist _ (hv.tail ⟨⟨q, rfl⟩, hs⟩)

/-- **A hull which misses `z` lies in a polyline window from `z`.** -/
theorem exists_winOK_of_notMem_hull {w : ℝ → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {r : ℝ}
    (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ H \ fwdHull w r) :
    ∃ (l : List (ℚ × ℚ)) (m : ℕ), WinOK z l m ∧ fwdHull w r ⊆ winC z l m := by
  set U : Set ℂ := H \ fwdHull w r with hUdef
  have hU : IsOpen U := QuantumZipper.FwdHolo.isOpen_compl_fwdHull hw hr
  have hc : IsPreconnected U := QuantumZipper.RS.isPreconnected_compl_fwdHull hw hw0 hr
  -- the hull is bounded
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_bound_of_continuousOn
    hw.continuousOn
  obtain ⟨m0, hm0⟩ := exists_nat_ge (max (max r M) 1)
  have hrm : r ≤ m0 := (le_max_left r M).trans ((le_max_left _ 1).trans hm0)
  have hm01 : 1 ≤ m0 := by exact_mod_cast (le_max_right _ (1 : ℝ)).trans hm0
  have hbd : ∀ y ∈ fwdHull w r, ‖y‖ ≤ 4 * (m0 : ℝ) := fun y hy =>
    hull_subset_ball hw hw0 hr hrm hm01 (fun s hs => by
      have := hM s hs
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right r M).trans ((le_max_left _ 1).trans hm0))) hy
  -- a high rational point and the polyline to it
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (m0 : ℝ))
  have hhigh : ∀ y : ℂ, (N : ℝ) ≤ y.im → y ∈ U := by
    intro y hy
    have h1 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    refine ⟨lt_of_lt_of_le h1 hy, fun h => ?_⟩
    have h2 := (hbd y h).trans_lt (hN.trans_le hy)
    exact absurd ((le_abs_self _).trans (abs_im_le_norm y)) (not_le.2 h2)
  have hqU : ratPt (0, N) ∈ U := hhigh _ (by simp [ratPt])
  obtain ⟨l, hseg, hlast⟩ := exists_ratPolyline hU hc hz (0, N) hqU
  have hcut : winCut z l ⊆ U := by
    rintro y (hy | ⟨s, hs, rfl⟩)
    · obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 hy
      exact hseg k (Finset.mem_range.1 hk) hy
    · refine hhigh _ ?_
      have : (0 : ℝ) ≤ s := hs
      simp [hlast, ratPt]
      linarith
  have hvert : ∀ k ≤ l.length, polyV z l k ∈ winCut z l := by
    intro k hk
    rcases lt_or_eq_of_le hk with h | h
    · exact Or.inl (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 h, left_mem_segment _ _ _⟩)
    · exact Or.inr ⟨0, self_mem_Ici, by simp [h]⟩
  have hclosed : IsClosed (winCut z l) := by
    refine IsClosed.union ?_ ?_
    · refine (Finset.range l.length).finite_toSet.isClosed_biUnion fun k _ => ?_
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    · have hiso : Isometry fun s : ℝ => polyV z l l.length + (s : ℂ) * I := by
        refine Isometry.of_dist_eq fun s t => ?_
        rw [dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub,
          norm_real, Real.dist_eq, Real.norm_eq_abs]
      exact hiso.isClosedEmbedding.isClosedMap _ isClosed_Ici
  -- the heights of the vertices
  obtain ⟨k0, hk0, hmin⟩ := (Finset.range (l.length + 1)).exists_min_image
    (fun k => (polyV z l k).im) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  set h0 := (polyV z l k0).im with hh0
  have h0pos : 0 < h0 := (hcut (hvert k0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk0)))).1
  have hheight : ∀ k ≤ l.length, h0 ≤ (polyV z l k).im := fun k hk =>
    hmin k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  -- the distance from the hull to the polyline
  set K : Set ℂ := closedBall 0 (4 * (m0 : ℝ)) ∩ ({y | h0 / 2 ≤ y.im} ∩ Uᶜ) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_im).inter hU.isClosed_compl)
  obtain ⟨δ, hδ, hδsub⟩ := hKc.exists_cthickening_subset_open hclosed.isOpen_compl
    (fun y hy hc => hy.2.2 (hcut hc))
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max (m0 : ℝ) (1 / min δ (h0 / 2))) (2 / h0))
  have hmm0 : (m0 : ℝ) ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm1 : 1 ≤ m := hm01.trans (by exact_mod_cast hmm0)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmin0 : 0 < min δ (h0 / 2) := lt_min hδ (by positivity)
  have h1m : 1 / (m : ℝ) ≤ min δ (h0 / 2) := by
    have h := (le_max_right (m0 : ℝ) _).trans ((le_max_left _ (2 / h0)).trans hm)
    rw [div_le_iff₀ hmin0] at h
    rw [div_le_iff₀ hmpos, mul_comm]
    exact h
  refine ⟨l, m, ⟨hm1, fun k hk => ?_⟩, fun y hy => ?_⟩
  · refine le_trans ?_ (hheight k hk)
    have h := (le_max_right _ (2 / h0)).trans hm
    rw [div_le_iff₀ h0pos] at h
    rw [div_le_iff₀ hmpos, mul_comm]
    exact h
  · refine ⟨le_of_lt hy.1, ?_, (le_infDist winCut_nonempty).2 fun c hc => h1m.trans ?_⟩
    · have := hbd y hy
      rw [winR]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · rcases le_or_gt (h0 / 2) y.im with h | h
      · refine (min_le_left _ _).trans (le_of_lt (not_le.1 fun hd => ?_))
        have hyK : y ∈ K := ⟨by simpa using hbd y hy, h, fun hu => hu.2 hy⟩
        exact hδsub (mem_cthickening_of_dist_le c y _ _ hyK (by rwa [dist_comm])) hc
      · refine (min_le_right _ _).trans ?_
        have h1 := winCut_im hheight c hc
        have h2 : c.im - y.im ≤ dist y c := by
          rw [dist_comm, dist_eq_norm]
          exact (le_abs_self _).trans (by simpa using abs_im_le_norm (c - y))
        linarith

end IGBlueprint.PrintedIV.R4A
