import IGBlueprint.Lib.N62_4CorRie
import IGBlueprint.Lib.N72_2FinFpB
import InteractingSLE.Foundations.Topology.SimplyConnected

/-!
# Node 72.5, `WalkStep`: the symmetric map onto the plane off a polygon

`exists_sym`: a conformal map of the disc onto a symmetric simply connected domain, real on the diameter (adapted from `N62_4Cor.exists_slitMap`).
`Om z l`: the component of `0` off the polygon `chain z l` and its reflection. `exists_om`: the map onto it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib.N5_2Fin InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N72_2Fin.Fo

/-- **The symmetric conformal map.** -/
theorem exists_sym {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) (hsc : IsSimplyConnected U) (hne : U ≠ univ) (h0' : (0 : ℂ) ∈ U)
    (hconj : ∀ z, conj z ∈ U ↔ z ∈ U) : ∃ Q, Sym 1 Q ∧ ∀ w, (∃ z ∈ ball (0 : ℂ) 1, Q z = w) ↔ w ∈ U := by
  obtain ⟨c, hc0⟩ : ∃ c : ℝ, c = 0 := ⟨0, rfl⟩
  have h0 : (c : ℂ) ∈ U := by rw [hc0]; simpa using h0'
  suffices h : ∃ Q, Sym 1 Q ∧ ∀ w, (∃ z ∈ ball (0 : ℂ) 1, (c : ℂ) + Q z = w) ↔ w ∈ U by
    simpa [hc0] using h
  obtain ⟨F, ⟨hF, hF0, hF'⟩, hG, hG0, hG'⟩ := exists_isConformalBijection_ball_and_inv hUo hUc hsc hne h0
  obtain ⟨hFre, hFim⟩ := Complex.pos_iff.1 hF'
  -- symmetry of `F`
  have hsym : ∀ w ∈ U, F (conj w) = conj (F w) := by
    set K : ℂ → ℂ := conj ∘ F ∘ conj with hK
    have hKb : IsConformalBijection K U (ball 0 1) := by
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw w' hw' h => ?_, fun v hv => ?_⟩
      · have hd : DifferentiableAt ℂ F (conj w) :=
          hF.1.differentiableAt (hUo.mem_nhds ((hconj _).2 hw))
        exact (differentiableAt_conj_conj_iff.2 hd).differentiableWithinAt
      · have := hF.2.mapsTo ((hconj _).2 hw)
        simp only [hK, Function.comp_apply, mem_ball_zero_iff, Complex.norm_conj] at this ⊢
        exact this
      · simp only [hK, Function.comp_apply] at h
        have := hF.2.injOn ((hconj _).2 hw) ((hconj _).2 hw')
          (by simpa using congrArg conj h)
        simpa using congrArg conj this
      · have hcu : conj v ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 hv
        obtain ⟨y, hy, hyu⟩ := hF.2.surjOn hcu
        refine ⟨conj y, (hconj _).2 hy, ?_⟩
        simp [hK, hyu]
    have hK0 : K c = 0 := by simp [hK, hF0]
    have hdK : deriv K c = conj (deriv F c) := by
      rw [hK, deriv_conj_conj]; simp
    have hEq := isConformalBijection_unique_of_deriv_pos hUo h0 hF hKb hF0 hK0 hFre hFim.symm
      (by rw [hdK, conj_re]; exact hFre) (by rw [hdK, conj_im, ← hFim, neg_zero])
    intro w hw
    have := hEq ((hconj _).2 hw)
    simp only [hK, Function.comp_apply, conj_conj] at this
    exact this
  set G := Function.invFunOn F U with hGd
  have hGF : ∀ z ∈ ball (0 : ℂ) 1, F (G z) = z := fun z hz =>
    Function.invFunOn_eq (hF.2.surjOn hz)
  have hGs : ∀ z ∈ ball (0 : ℂ) 1, G (conj z) = conj (G z) := fun z hz => by
    have hcz : conj z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 hz
    refine hF.2.injOn (hG.2.mapsTo hcz) ((hconj _).2 (hG.2.mapsTo hz)) ?_
    rw [hGF _ hcz, hsym _ (hG.2.mapsTo hz), hGF _ hz]
  have hGr : ∀ z ∈ ball (0 : ℂ) 1, (G z).im = 0 → z.im = 0 := fun z hz h => by
    have h1 : conj (G z) = G z := conj_eq_iff_im.2 h
    have h2 := hsym _ (hG.2.mapsTo hz)
    rw [h1, hGF z hz] at h2
    exact conj_eq_iff_im.1 h2.symm
  have hd0 : HasDerivAt G (deriv G 0) 0 :=
    (hG.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  obtain ⟨hre, -⟩ := Complex.pos_iff.1 hG'
  refine ⟨fun z => G z - c, ⟨one_pos, hG.1.sub_const _, fun z hz w hw h => ?_, fun x hx => ?_, ?_, ?_⟩, ?_⟩
  · exact hG.2.injOn hz hw (sub_left_injective h)
  · have := hGs x (Sym.mem_ball_real.2 hx)
    rw [conj_ofReal] at this
    simpa using conj_eq_iff_im.1 this.symm
  · -- the upper side
    obtain ⟨ε, hε, hεb, hεG⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : ℂ) * I ∈ ball (0 : ℂ) 1 ∧
        0 < (G ((ε : ℂ) * I)).im := by
      have h1 := hd0.tendsto_slope_zero
      have h2 : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝 0) (𝓝 ((0 : ℝ) * I)) :=
            (continuous_ofReal.mul continuous_const).tendsto 0
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hε)) I_ne_zero
      have h4 := ((Complex.continuous_re.tendsto _).comp (h1.comp h2)).eventually (lt_mem_nhds hre)
      have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) * I ∈ ball (0 : ℂ) 1 :=
        (h2.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      obtain ⟨ε, ⟨hε4, hε5⟩, hεpos⟩ := (h4.and h5).and self_mem_nhdsWithin |>.exists
      refine ⟨ε, hεpos, hε5, ?_⟩
      simp only [Function.comp_apply, zero_add, hG0, smul_eq_mul] at hε4
      have : ((ε : ℂ) * I)⁻¹ * (G ((ε : ℂ) * I) - c) =
          (G ((ε : ℂ) * I) - c) * (-I) * ((ε⁻¹ : ℝ) : ℂ) := by
        rw [mul_inv, Complex.inv_I, ofReal_inv]; ring
      rw [this] at hε4
      simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, sub_im, sub_re] at hε4
      have : 0 < (G ((ε : ℂ) * I)).im * ε⁻¹ := by linarith
      exact (mul_pos_iff_of_pos_right (inv_pos.2 hεpos)).1 this
    have hconn : IsPreconnected (ball (0 : ℂ) 1 ∩ {z | 0 < z.im}) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hsub : G '' (ball (0 : ℂ) 1 ∩ {z | 0 < z.im}) ⊆ {v : ℂ | 0 < v.im} ∪ {v : ℂ | v.im < 0} := by
      rintro _ ⟨w, ⟨hw, hwH⟩, rfl⟩
      rcases lt_trichotomy (G w).im 0 with h | h | h
      · exact Or.inr h
      · exact absurd (hGr w hw h) (ne_of_gt hwH)
      · exact Or.inl h
    have hdisj : Disjoint {v : ℂ | 0 < v.im} {v : ℂ | v.im < 0} := by
      rw [Set.disjoint_left]; intro v h1 h2; exact lt_asymm (show 0 < v.im from h1) h2
    have hεH : (ε : ℂ) * I ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im} := ⟨hεb, by simpa using hε⟩
    intro z hz hzi
    rcases (hconn.image G (hG.1.continuousOn.mono inter_subset_left)).subset_or_subset
        (isOpen_lt continuous_const continuous_im) (isOpen_lt continuous_im continuous_const)
        hdisj hsub with h | h
    · simpa using h ⟨z, ⟨hz, hzi⟩, rfl⟩
    · exact absurd (show (G ((ε : ℂ) * I)).im < 0 from h ⟨_, hεH, rfl⟩) (not_lt.2 hεG.le)
  · show G 0 - c = 0
    rw [hG0, sub_self]
  · intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show (c : ℂ) + (G z - c) ∈ U
      rw [add_sub_cancel]; exact hG.2.mapsTo hz
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hG.2.surjOn hw
      exact ⟨z, hz, by simp⟩


/-! ### The domain off a polygon -/

/-- The points off the polygon and its reflection. -/
def Wo (z : ℂ) (l : List ℂ) : Set ℂ := {w | w ∉ chain z l ∧ conj w ∉ chain z l}

/-- The component of `0`. -/
def Om (z : ℂ) (l : List ℂ) : Set ℂ := connectedComponentIn (Wo z l) 0

variable {z : ℂ} {l : List ℂ}

theorem isOpen_Wo (z : ℂ) (l : List ℂ) : IsOpen (Wo z l) :=
  (isClosed_chain z l).isOpen_compl.inter ((isClosed_chain z l).isOpen_compl.preimage continuous_conj)

theorem conj_Wo (w : ℂ) : conj w ∈ Wo z l ↔ w ∈ Wo z l := by
  simp only [Wo, mem_ofPred_eq, conj_conj]; exact and_comm

theorem real_Wo (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) (x : ℝ) : (x : ℂ) ∈ Wo z l :=
  ⟨fun h => by have := chain_H hz hl _ h; simp at this, fun h => by have := chain_H hz hl _ h; simp at this⟩

theorem zero_Wo (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) : (0 : ℂ) ∈ Wo z l := by simpa using real_Wo hz hl 0

theorem conj_comp {A : Set ℂ} (hA : ∀ w, conj w ∈ A ↔ w ∈ A) (h0 : (0 : ℂ) ∈ A) (w : ℂ) (h : w ∈ connectedComponentIn A 0) :
    conj w ∈ connectedComponentIn A 0 := by
  have h1 : (starRingEnd ℂ) '' connectedComponentIn A 0 ⊆ connectedComponentIn A 0 := by
    refine (isPreconnected_connectedComponentIn.image _ continuous_conj.continuousOn).subset_connectedComponentIn
      ⟨0, mem_connectedComponentIn h0, map_zero _⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hA v).2 (connectedComponentIn_subset _ _ hv)
  exact h1 ⟨w, h, rfl⟩

/-- Every component of the complement of a component of an open set contains a point of the complement of the set, or is unbounded. -/
theorem exists_out {A : Set ℂ} (hA : IsOpen A) {y a : ℂ} (hne : (Aᶜ).Nonempty) (ha : a ∉ connectedComponentIn A y) :
    ∃ b ∉ A, b ∈ connectedComponentIn (connectedComponentIn A y)ᶜ a := by
  set U := connectedComponentIn A y
  have hUo : IsOpen U := hA.connectedComponentIn
  by_cases haA : a ∈ A
  swap
  · exact ⟨a, haA, mem_connectedComponentIn ha⟩
  set U' := connectedComponentIn A a
  have hU'o : IsOpen U' := hA.connectedComponentIn
  have haU' : a ∈ U' := mem_connectedComponentIn haA
  have hdisj : Disjoint U U' := by
    rw [Set.disjoint_left]
    intro w hwU hwU'
    have e1 : U = connectedComponentIn A w := connectedComponentIn_eq hwU
    have e2 : U' = connectedComponentIn A w := connectedComponentIn_eq hwU'
    exact ha (by rw [e1, ← e2]; exact haU')
  have hU'ne : U' ≠ univ := fun h => by
    obtain ⟨b, hb⟩ := hne
    exact hb (connectedComponentIn_subset _ _ (h ▸ mem_univ b : b ∈ U'))
  obtain ⟨b, hb⟩ := nonempty_frontier_iff.2 ⟨⟨a, haU'⟩, hU'ne⟩
  have hbU' : b ∉ U' := fun h => by rw [frontier, hU'o.interior_eq] at hb; exact hb.2 h
  have hbF : b ∉ A := by
    intro hbA
    have hnb : connectedComponentIn A b ∈ 𝓝 b := hA.connectedComponentIn.mem_nhds (mem_connectedComponentIn hbA)
    obtain ⟨w, hwb, hwU'⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hb) _ hnb
    have e1 : connectedComponentIn A b = connectedComponentIn A w := connectedComponentIn_eq hwb
    have e2 : U' = connectedComponentIn A w := connectedComponentIn_eq hwU'
    exact hbU' (by rw [e2, ← e1]; exact mem_connectedComponentIn hbA)
  have hcl : closure U' ⊆ Uᶜ := fun z hz hzU => Set.disjoint_left.1 (hdisj.closure_right hUo) hzU hz
  exact ⟨b, hbF, (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn (subset_closure haU') hcl (frontier_subset_closure hb)⟩

theorem chain_unbdd (z : ℂ) (l : List ℂ) : ¬Bornology.IsBounded (chain z l) := fun hb => by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨w, hw, h⟩ := chain_far z l R
  exact absurd (hR w hw) (not_le.2 h)

theorem om_sc (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) : IsSimplyConnected (Om z l) := by
  have h0 := zero_Wo hz hl
  refine isSimplyConnected_of_forall_not_isBounded (isOpen_Wo z l).connectedComponentIn (isConnected_connectedComponentIn_iff.2 h0) fun a ha hb => ?_
  obtain ⟨b, h1, h2⟩ := exists_out (isOpen_Wo z l) ⟨z, fun h => h.1 (mem_chain z l)⟩ ha
  have hsub : ∀ B : Set ℂ, IsPreconnected B → B ⊆ (Wo z l)ᶜ → b ∈ B → ¬Bornology.IsBounded B → False := fun B hB hBs hbB hu => by
    refine hu (hb.subset ?_)
    show B ⊆ connectedComponentIn (connectedComponentIn (Wo z l) 0)ᶜ a
    rw [connectedComponentIn_eq h2]
    exact hB.subset_connectedComponentIn hbB (hBs.trans (compl_subset_compl.2 (connectedComponentIn_subset _ _)))
  by_cases h3 : b ∈ chain z l
  · exact hsub _ (isPreconnected_chain z l) (fun w hw h => h.1 hw) h3 (chain_unbdd z l)
  · have h4 : conj b ∈ chain z l := by by_contra h; exact h1 ⟨h3, h⟩
    refine hsub (conj '' chain z l) ((isPreconnected_chain z l).image _ continuous_conj.continuousOn) ?_ ⟨_, h4, conj_conj b⟩ fun hb' => ?_
    · rintro _ ⟨w, hw, rfl⟩ h; exact h.2 (by rw [conj_conj]; exact hw)
    · refine chain_unbdd z l ?_
      obtain ⟨R, hR⟩ := hb'.exists_norm_le
      exact isBounded_iff_forall_norm_le.2 ⟨R, fun w hw => by simpa using hR _ ⟨w, hw, rfl⟩⟩

/-- **The map onto the component of `0` off the polygon.** -/
theorem exists_om (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) : ∃ Q, Sym 1 Q ∧ ∀ w, (∃ v ∈ ball (0 : ℂ) 1, Q v = w) ↔ w ∈ Om z l := by
  have h0 := zero_Wo hz hl
  refine exists_sym (isOpen_Wo z l).connectedComponentIn (isConnected_connectedComponentIn_iff.2 h0) (om_sc hz hl) (fun h => ?_)
    (mem_connectedComponentIn h0) fun w => ⟨fun h => ?_, conj_comp conj_Wo h0 w⟩
  · have h1 : z ∈ Om z l := (show Om z l = univ from h) ▸ mem_univ z
    exact (connectedComponentIn_subset _ _ h1 : z ∈ Wo z l).1 (mem_chain z l)
  · have := conj_comp conj_Wo h0 _ h; rwa [conj_conj] at this

end IGBlueprint.Lib.N72_5Fin
