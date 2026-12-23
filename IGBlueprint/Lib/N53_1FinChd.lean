import IGBlueprint.Lib.N53_1FinDefs
import IGBlueprint.Lib.N48_3FinAsm

/-!
# Node 53.1: the paired filling of a cell covers both rays in order

`free_ray`: if a closed set in the closed half-plane misses the real points from `y` outwards and infinity, the points of the half-plane near such
a real point are in the component of infinity. `chd_pair`: a curve which fills the half-plane, is at both ends once and has a chord as its projection
to infinity, has the properties `Chd` which the path through the cells uses. `chd_cel`: this holds for the paired filling almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (Fill JJ Proj to_pair pair_run pair_ae endStep)
open IGBlueprint.Lib.N48_4Fin (Chd)

local notation "I" => unitInterval

variable {A b : Curve} {K : ℝ} {G : HGraph}

/-- **The free ray.** -/
theorem free_ray {P : Set Sph} (hP : IsClosed P) (hpole : pole ∉ P) {σ : ℝ} (hσ : |σ| = 1) {x : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → realPt (x + t * σ) ∉ P) : ∃ ε > 0, ∀ v : ℂ, v ∈ H → ‖v - x‖ < ε → pt v ∈ Sv P pole := by
  obtain ⟨r, r0, hr⟩ := far_nhds (hP.isOpen_compl.mem_nhds hpole)
  -- the compact piece of the ray
  set M := r + |x| + 2 with hM
  set E : Set ℂ := (fun t : ℝ => ((x + t * σ : ℝ) : ℂ)) '' Icc 0 M with hE
  have cE : IsCompact E := isCompact_Icc.image (by fun_prop)
  have hd : Disjoint E (pt ⁻¹' P) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ h'
    exact h t ht.1 h'
  obtain ⟨δ, δ0, hδ⟩ := hd.exists_thickenings cE (hP.preimage OnePoint.continuous_coe)
  refine ⟨min δ 1, lt_min δ0 one_pos, fun v hv hvx => ?_⟩
  have hv' : 0 < v.im := hv
  set γ : ℝ → ℂ := fun t => v + ((t * σ : ℝ) : ℂ) with hγ
  have cγ : Continuous γ := by fun_prop
  have him : ∀ t, (γ t).im = v.im := fun t => by simp [hγ]
  have hnear : ∀ t, ‖γ t - ((x + t * σ : ℝ) : ℂ)‖ < min δ 1 := fun t => by
    have : γ t - ((x + t * σ : ℝ) : ℂ) = v - x := by simp only [hγ]; push_cast; ring
    rw [this]; exact hvx
  have hfar : ∀ t, r + |x| + 1 < t → r < ‖γ t‖ := fun t ht => by
    have h1 := hnear t
    have h2 : ‖((x + t * σ : ℝ) : ℂ)‖ ≥ t - |x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h3 : |t * σ| = t := by rw [abs_mul, hσ, mul_one, abs_of_pos (by linarith [abs_nonneg x])]
      have h4 := abs_sub_abs_le_abs_sub (t * σ) (-x)
      rw [h3, abs_neg, sub_neg_eq_add, add_comm] at h4
      exact h4
    have h5 := norm_sub_norm_le ((x + t * σ : ℝ) : ℂ) (γ t)
    rw [norm_sub_rev] at h5
    linarith [min_le_right δ 1]
  set Q : Set Sph := pt '' (γ '' Ici 0) with hQ
  have pQ : IsPreconnected Q := (isPreconnected_Ici.image _ cγ.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  have hvQ : pt v ∈ Q := ⟨v, ⟨0, self_mem_Ici, by simp [hγ]⟩, rfl⟩
  have sQ : Q ⊆ half \ P := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨⟨_, show 0 < (γ t).im by rw [him]; exact hv', rfl⟩, fun h' => ?_⟩
    rcases le_or_gt t M with h1 | h1
    · refine disjoint_left.1 hδ (?_ : γ t ∈ Metric.thickening δ E) (Metric.self_subset_thickening δ0 _ h')
      exact Metric.mem_thickening_iff.2 ⟨_, ⟨t, ⟨ht, h1⟩, rfl⟩, by rw [dist_eq_norm]; exact (hnear t).trans_le (min_le_left _ _)⟩
    · exact hr _ (hfar t (by linarith)) h'
  have hcl : pole ∈ closure Q := by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨s, s0, hs⟩ := far_nhds hO
    set t := max s r + |x| + 2 with ht
    have h1 : r + |x| + 1 < t := by linarith [le_max_right s r]
    refine ⟨pt (γ t), hs _ ?_, ⟨_, ⟨t, show (0:ℝ) ≤ t by linarith [abs_nonneg x], rfl⟩, rfl⟩⟩
    have h2 := hnear t
    have h3 : ‖((x + t * σ : ℝ) : ℂ)‖ ≥ t - |x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h3 : |t * σ| = t := by rw [abs_mul, hσ, mul_one, abs_of_pos (by linarith [abs_nonneg x])]
      have h4 := abs_sub_abs_le_abs_sub (t * σ) (-x)
      rw [h3, abs_neg, sub_neg_eq_add, add_comm] at h4
      exact h4
    have h5 := norm_sub_norm_le ((x + t * σ : ℝ) : ℂ) (γ t)
    rw [norm_sub_rev] at h5
    linarith [min_le_right δ 1, le_max_left s r]
  unfold Sv activeRegion
  rw [ite_eq_right hpole]
  exact ⟨sQ hvQ, closure_mono (pQ.subset_connectedComponentIn hvQ sQ) hcl⟩

/-- **A filling with a chord as its projection.** -/
theorem chd_pair {Q : ℝ → ℝ} (h1 : A.start = pt 0) (h2 : A.finish = pole) (h3 : A.trace = closure half)
    (h4 : ∀ a b : I, a < b → ∃ t, a < t ∧ t < b ∧ A.run t ∈ half) (h5 : A.times (pt 0) = {0}) (h6 : A.times pole = {1})
    (P : Prj A b pole 1 Q) (hb : Chd b) : Chd A := by
  have hr : ∀ x : ℝ, realPt x ∈ A.trace := fun x => by rw [h3]; exact hb.sub (hb.real x)
  refine ⟨h3.subset, h1, h2, fun v hv e => ?_, fun v hv e => ?_, hr, fun s hs x y hxy hx => ?_, ?_⟩
  · have : v ∈ A.times (pt 0) := ⟨Ioc_subset_Icc_self hv, e⟩
    rw [h5] at this
    exact hv.1.ne' this
  · have : v ∈ A.times pole := ⟨Ico_subset_Icc_self hv, e⟩
    rw [h6] at this
    exact hv.2.ne this
  · by_contra hy
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => hy (by subst e; exact hr y)
    have hpA : pole ∉ Past A s := P.not_mem hs1
    have hpb : pole ∉ Past b (Q s) := fun h => hpA (P.past_sub hs h)
    have hyb : realPt y ∉ Past b (Q s) := fun h => hy (P.past_sub hs h)
    have x0 : x ≠ 0 := by rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [exact (h.trans h').ne'; exact (h.trans h').ne]
    obtain ⟨ε, ε0, hε⟩ := free_ray (isClosed_past b (Q s)) hpb (σ := SignType.sign x) (x := x) (by
      rcases x0.lt_or_gt with h | h <;> simp [h]) fun t ht h => hyb (hb.order (Q s) (P.mapsQ hs) _ y (by
        rcases hxy with ⟨h', h''⟩ | ⟨h', h''⟩
        · left; refine ⟨h', ?_⟩
          rw [sign_pos (h'.trans h''), SignType.coe_one, mul_one]; linarith
        · right; refine ⟨?_, h''⟩
          rw [sign_neg (h'.trans h''), SignType.coe_neg_one, mul_neg_one]; linarith) h)
    -- the curve is near `x` just before its visit
    obtain ⟨q, hq, e⟩ := hx
    have q0 : 0 < q := lt_of_le_of_ne hq.1 fun e' => by
      subst e'
      exact x0 (Complex.ofReal_injective (OnePoint.coe_injective (e.symm.trans h1)))
    have hO : pt '' Metric.ball (x : ℂ) ε ∈ 𝓝 (A.run q) := by
      rw [e]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨x, Metric.mem_ball_self ε0, rfl⟩
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ((N36_2Fin.cont A).continuousAt.eventually_mem hO)
    obtain ⟨t, t1, t2, t3⟩ := h4 ⟨max 0 (q - δ), le_max_left _ _, max_le zero_le_one (by linarith [hq.2, hs.2])⟩ ⟨q, hq.1, hq.2.trans hs.2⟩
      (Subtype.mk_lt_mk.2 (max_lt q0 (by linarith)))
    have t1' : max 0 (q - δ) < (t:ℝ) := t1
    have t2' : (t:ℝ) < q := t2
    obtain ⟨w, hw, ew⟩ := hδ (y := (t:ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (q-δ)])
    have hwH : w ∈ H := half_mem.1 (by rw [ew]; exact t3)
    have h7 := hε w hwH (by rwa [Metric.mem_ball, dist_eq_norm] at hw)
    rw [← P.sv s hs, ew] at h7
    unfold Sv activeRegion at h7
    rw [ite_eq_right hpA] at h7
    exact h7.1.2 ⟨t, ⟨t.2.1, (t2'.trans_le hq.2).le⟩, rfl⟩
  · obtain ⟨t, t1, t2, t3⟩ := h4 0 1 zero_lt_one
    exact ⟨t, ⟨t1, t2⟩, t3⟩

/-- The critical chord. -/
theorem chd_crit (hK : narrow K) : ∀ᵐ g ∂JJ K, Chd (graphPath K (criticalPair K) g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h2 := N38_4Fin.critical_facts hK
  have h3 : critical K = (paired K (criticalPair K)).map Prod.fst := (N15_6.paired_fst hK0 hw).symm
  rw [h3] at h2
  have hF := N15_6.fieldGraph_graphPath hK0 hw
  have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
    rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
    exact Measure.map_congr (hF.2.mono fun x h => h.symm)
  rw [h5] at h2
  exact (ae_of_ae_map hF.1.aemeasurable h2).mono fun g hg => N48_4Fin.chd_of_facts hg

/-- **The paired filling covers both rays in order**, almost surely. -/
theorem chd_cel (H : Inp K G) : ∀ᵐ g ∂JJ K, Chd (pairG K G g) := by
  obtain ⟨hK, hG, hC⟩ := H
  filter_upwards [pair_ae hK hG, endStep K G hK hG, hC.1, chd_crit hK, to_pair hK hG.shape] with g a1 a2 a3 a4 a5
  have hx : pole ∈ (pairG K G g).trace := by rw [a1.2.2.1]; exact N1_1.pole_mem_closure_half
  have h0 : pole ≠ (pairG K G g).start := by rw [a1.1]; exact OnePoint.infty_ne_coe _
  obtain ⟨Q, hQ⟩ := (projects_iff hx h0).1 a3.1
  rw [first_eq a2] at hQ
  refine chd_pair a1.1 a1.2.1 a1.2.2.1 a1.2.2.2 ?_ a2 hQ a4
  -- the start is visited once, since the filling is at infinity at its end only
  obtain ⟨e, he⟩ := pair_run a5
  have e0 : ((e 0 : I) : ℝ) = 0 := congrArg Subtype.val (map_bot e)
  refine Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨⟨le_rfl, zero_le_one⟩, a1.1⟩)
  obtain ⟨hrI, hr'⟩ := hr
  obtain ⟨q, hq⟩ := e.surjective ⟨r, hrI⟩
  have h3 := he q
  rw [hq] at h3
  have h4 : (G (reverseSigned K g)).run (1 - (q : ℝ)) = pole := by
    rw [← N3_2.exchange_exchange ((G (reverseSigned K g)).run _), ← h3]
    exact (congrArg exchange hr').trans N17_2Ends.exchange_pt_zero
  have h5 : (1 - (q : ℝ)) ∈ (G (reverseSigned K g)).times pole := ⟨⟨by linarith [q.2.2], by linarith [q.2.1]⟩, h4⟩
  rw [a5.2.2.1, mem_singleton_iff] at h5
  have h6 : q = 0 := Subtype.ext (by show (q : ℝ) = 0; linarith)
  rw [h6] at hq
  exact (congrArg Subtype.val hq).symm.trans e0

end IGBlueprint.Lib.N53_1Fin
