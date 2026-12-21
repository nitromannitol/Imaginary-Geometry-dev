import IGBlueprint.Lib.N4_1ItoPath

/-! Local reflected neighborhoods suffice for the moving-chart estimates.
On a stopped path, long time cells can be bounded using the stopped clock;
only sufficiently short cells require a common spatial chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 200000 in
theorem controlled_of_short_cells {T : ℝ≥0} {L : ℝ≥0 → ℝ} {C K E : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hL : ∀ u v, u ≤ v → 0 ≤ L v-L u ∧ L v-L u ≤ K)
    (hfL : ∀ u, L (min u T) = L u)
    (hfM : ∀ u, M (min u T) ω = M u ω) (hfQ : ∀ u, Q (min u T) ω = Q u ω)
    (hfD : ∀ u, D (min u T) ω = D u ω) (hfH : ∀ u, H (min u T) ω = H u ω)
    (hfG : ∀ u, G (min u T) ω = G u ω)
    (hb : ∀ u v, u ≤ v → |tradeError M Q D H G ω u v| ≤ E)
    (hs : ∀ e : ℝ, 0 < e → ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      |tradeError M Q D H G ω u v| ≤ C*|M v ω-M u ω|^3+e*(L v-L u)) :
    ∃ B : ℝ, 0 ≤ B ∧ ControlledTrades M Q D H G C B ω := by
  obtain ⟨δ,hδ,hd⟩ := hs 1 zero_lt_one
  let A := fun u => L u + ((min u T : ℝ≥0) : ℝ)
  let B := max (K+(T : ℝ)) (max 1 (E/δ))
  have hB : 0 ≤ B := zero_le_one.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBA : ∀ u v, u ≤ v → L v-L u ≤ A v-A u := by
    intro u v huv
    have hm : (min u T : ℝ≥0) ≤ min v T := min_le_min_right _ huv
    dsimp [A]; linarith [show ((min u T : ℝ≥0) : ℝ) ≤ min v T from hm]
  have hB1 : 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBE : E/δ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hB,⟨A,?_,?_,?_⟩⟩
  · intro u v huv
    have h := hL u v huv
    have hm : (min u T : ℝ≥0) ≤ min v T := min_le_min_right _ huv
    constructor
    · exact h.1.trans (hBA u v huv)
    · have hle : A v-A u ≤ K+T := by
        dsimp [A]
        linarith [show ((min v T : ℝ≥0) : ℝ) ≤ T from NNReal.coe_le_coe.2 (min_le_right _ _),
          (min u T).coe_nonneg,h.2]
      exact hle.trans (le_max_left _ _)
  · intro u v huv
    let a := min u T
    let b := min v T
    have hab : a ≤ b := min_le_min_right _ huv
    have hEq : tradeError M Q D H G ω a b = tradeError M Q D H G ω u v := by
      simp only [a,b,tradeError,hfM,hfQ,hfG,hfD,hfH]
    by_cases h : (b : ℝ)-a ≤ δ
    · have h' := hd a b hab h
      rw [hEq,show M b ω = M v ω from hfM v,show M a ω = M u ω from hfM u,
        show L b = L v from hfL v,show L a = L u from hfL u,one_mul] at h'
      exact h'.trans (add_le_add le_rfl ((hBA u v huv).trans (by
        simpa using mul_le_mul_of_nonneg_right hB1 ((hL u v huv).1.trans (hBA u v huv)))))
    · have hle : E ≤ B*(A v-A u) := by
        have hclock : δ ≤ A v-A u := by dsimp [A,a,b] at h ⊢; linarith [(hL u v huv).1]
        exact (div_le_iff₀ hδ).1 hBE |>.trans (mul_le_mul_of_nonneg_left hclock hB)
      exact (hb u v huv).trans (hle.trans (le_add_of_nonneg_left (mul_nonneg hC (pow_nonneg (abs_nonneg _) _))))
  · intro e he
    obtain ⟨ε,hε,h⟩ := hs e he
    exact ⟨ε,hε,fun u v huv hd => (h u v huv hd).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hBA u v huv) he.le))⟩

set_option maxHeartbeats 300000 in
theorem chart_short_cells {X B A J L : ℝ≥0 → ℝ} {Z : ℝ≥0 → ℝ≥0 → ℝ} {K C : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hx : ∀ u, X u = M u ω+B u) (hq : ∀ u, Q u ω=M u ω^2-A u)
    (hg : ∀ u, G u ω=Z u u-J u) (hh : ∀ u, |H u ω| ≤ K)
    (hl : ∀ u v, u ≤ v → |B v-B u| ≤ L v-L u)
    {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hR : ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ₀ → |Z u v-Z u u-D u ω*(X v-X u)-
      H u ω*(X v-X u)^2| ≤ C*|X v-X u|^3)
    (he : ∀ e : ℝ, 0 < e → ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      VariationEstimate X (M · ω) B A (D · ω) (H · ω) J L Z e u v) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v| ≤
        4*C*|M v ω-M u ω|^3+ε*(L v-L u) := by
  let f := fun e : ℝ => 4*C*e^2 + K*(e+e)+e
  intro ε hε
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hfc : Continuous f := by unfold f;fun_prop
    simpa [f] using (hfc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he',heε⟩ := (hp.and (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨δ,hδ',hδ''⟩ := he e he'
  refine ⟨min δ₀ δ,lt_min hδ hδ',?_⟩
  intro u v hu hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hδ'' u v hu (hd.trans (min_le_right _ _))
  have h₅ : X v-X u=M v ω-M u ω+(B v-B u) := by rw [hx v,hx u];ring
  have h₆ := moving_step_bound (M := M u ω) (y := Z v v-Z u u)
    (a := A v-A u) (j := J v-J u) (p := Z v v-Z u v)
    hc h₅ (hh u) h₁ h₂ h₃ (hl u v hu)
    (by rw [sub_sub_sub_cancel_left]; exact hR u v hu (hd.trans (min_le_left _ _))) h₄
  have heq : |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v| ≤
      4*C*|M v ω-M u ω|^3+f e*(L v-L u) := by
    unfold tradeError
    rw [hg v,hg u,hq v,hq u]
    refine le_trans (le_of_eq ?_) h₆
    congr 1
    ring
  exact heq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right heε.le ((abs_nonneg _).trans (hl u v hu))))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.controlled_of_short_cells
#print axioms IGBlueprint.Lib.N4_1.chart_short_cells
