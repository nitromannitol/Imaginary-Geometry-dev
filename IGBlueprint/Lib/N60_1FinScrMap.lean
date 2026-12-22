import IGBlueprint.Lib.N60_1FinScrLaw
import IGBlueprint.Lib.N47_2FinTipAsm
import IGBlueprint.Lib.N49_3FinStr
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N30_1ExteriorNormalization
import IGBlueprint.Lib.N19_1CorFill
import IGBlueprint.Lib.N5_4Mirror

/-!
# Node 60.1: the screen for the branches to boundary targets

`Screened` is kept by a homeomorphism which keeps the half-plane (`screened_map`). This gives the left side of the chord (mirror) and,
by the law of the target field, the branch to a boundary point `e` for every `x` outside a countable set (`screen_branch`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)
open IGBlueprint.Lib.N1_1 (cmap iso_mirror mirror_mirror measurable_cmap cmap_invol map_eq_cmap ae_map_invol)

theorem isComp_homeo (T : Sph ≃ₜ Sph) {S A : Set Sph} (hA : IsComp S A) : IsComp (T '' S) (T '' A) :=
  N30_1ExteriorNormalization.isComp_image_equiv hA T.toEquiv T.continuous.continuousOn T.symm.continuous.continuousOn

theorem screened_map (T : Sph ≃ₜ Sph) (hT : T '' half = half) {X : Curve} (hX : X.run 0 ≠ X.run 1) {x x' : ℝ} {e : Sph}
    (hx : T (realPt x) = realPt x') (h : Screened X x e) : Screened (X.map T) x' (T e) := by
  set F : ℝ → Sph := T ∘ X.run with hFd
  have hF : ContinuousOn F unitInterval := (T.continuous.comp (N17_2Window.continuous_run X)).continuousOn
  have e0 : X.map T = Curve.ofFun F := rfl
  have hL : 0 < Curve.clock (rawOf F) 1 := N6_3.clock_pos_of_ne (u := 1) (by
    show rawOf F 1 ≠ rawOf F 0
    rw [show rawOf F 1 = F (1 : unitInterval) from N1_2.ofFun_spec hF 1, show rawOf F 0 = F (0 : unitInterval) from N1_2.ofFun_spec hF 0]
    exact fun h => hX (T.injective h).symm)
  intro s hs t ht hst hsx hpt V hV hVp hVx
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (rawOf F) hL ⟨t, ht⟩
  obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj (rawOf F) hL ⟨s, hs⟩
  have hvu : v < u := by
    by_contra hn
    have h2 : (N4_3Rep.Phi (rawOf F) u : ℝ) ≤ N4_3Rep.Phi (rawOf F) v := N4_3Rep.Phi_mono _ (not_lt.1 hn)
    rw [hu, hv] at h2
    exact absurd hst (not_lt.2 h2)
  have hs' : X.run v = realPt x := by
    have h1 := run_Phi hF hL v
    rw [hv, ← e0, hsx, ← hx] at h1
    exact (T.injective h1).symm
  have hpart : ((X.map T).part 0 t).trace = T '' (X.part 0 u).trace := by
    have h1 := N47_2Fin.part_Phi0 hF hL u
    rw [hu] at h1
    rw [e0, h1, N15_1.trace_part X le_rfl u.2.1 u.2.2, N5_2.trace_ofFun, ← image_comp]
    · have h2 : (fun x : ℝ => (u : ℝ) * x) '' unitInterval = Icc (0 : ℝ) u := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨mul_nonneg u.2.1 hz.1, mul_le_of_le_one_right u.2.1 hz.2⟩
        · intro hy
          rcases (u.2.1 : (0 : ℝ) ≤ u).eq_or_lt with h0 | h0
          · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by have := hy.2; have := hy.1; simp only [mul_zero]; linarith⟩
          · exact ⟨y / u, ⟨div_nonneg hy.1 h0.le, (div_le_one h0).2 hy.2⟩, mul_div_cancel₀ _ h0.ne'⟩
      rw [← h2, ← image_comp]
      rfl
    · exact ((T.continuous.comp (N17_2Window.continuous_run X)).comp (continuous_const.mul continuous_id)).continuousOn
  rw [hpart] at hpt hV
  rw [← hT, ← image_sdiff T.injective] at hV
  have hV' := isComp_homeo T.symm hV
  have hinv : ∀ A : Set Sph, T.symm '' (T '' A) = A := fun A => T.toEquiv.symm_image_image A
  rw [hinv] at hV'
  have hcl : ∀ q, T q ∈ closure V → q ∈ closure (T.symm '' V) := fun q hq => by
    rw [← T.symm.image_closure]
    exact ⟨T q, hq, T.symm_apply_apply q⟩
  refine h v v.2 u u.2 hvu hs' (fun hm => hpt ⟨e, hm, rfl⟩) _ hV' (hcl _ hVp) (hcl _ ?_)
  rw [hx]; exact hVx

/-! ### Both sides of a chord -/

def mirrorHomeo : Sph ≃ₜ Sph where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  continuous_toFun := N3_2.continuous_mirror
  continuous_invFun := N3_2.continuous_mirror

theorem mirror_image : (mirrorHomeo : Sph → Sph) '' half = half := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (N5_4.mirror_mem_half_iff p).2 hp
  · intro hq
    exact ⟨mirror q, (N5_4.mirror_mem_half_iff q).2 hq, mirror_mirror q⟩

theorem legal_swap {w : Word} (hw : w.legal) : w.swap.legal := by
  refine ⟨N15_3.ordered_swap hw.1, fun s r hr => ?_⟩
  cases s with
  | right => rw [N15_3.cum_swap_right]; exact hw.2 _ r hr
  | left =>
    have h := N15_3.cum_swap_right w.swap r
    rw [N19_1Cor.swap_swap] at h
    rw [← h]; exact hw.2 _ r hr

/-- **A visited boundary point of a chord of a legal word is screened.** -/
theorem chord_screen {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) {x : ℝ} (hx0 : x ≠ 0) (hm : x ∉ w.marks) :
    ∀ᵐ c ∂chordal K w, Screened c x pole := by
  have hK0 : 0 < K := by linarith
  have hfin := N6_3.ae_finish_legal hK0 hw
  rcases lt_or_gt_of_ne hx0 with h | h
  · have hsw := N15_3.chordal_swap hK0 hw.1
    have hinv : ∀ c, cmap iso_mirror (cmap iso_mirror c) = c := cmap_invol iso_mirror mirror_mirror
    have hmm := measurable_cmap iso_mirror
    have hlg := legal_swap hw
    have h1 := chord_right hK hlg (N6_3.ae_finish_legal hK0 hlg) (neg_pos.2 h) (fun i hi => hm (by
      rw [N15_3.xR_swap, neg_inj] at hi
      rw [← hi]
      exact Set.mem_insert_of_mem _ (Or.inl ⟨_, rfl⟩)))
    have hback : chordal K w = (chordal K w.swap).map (cmap iso_mirror) := by
      rw [hsw, Measure.map_map hmm hmm]
      have e : cmap iso_mirror ∘ cmap iso_mirror = id := funext hinv
      rw [e, Measure.map_id]
    rw [hback]
    refine ae_map_invol hmm hinv ?_
    filter_upwards [h1, N15_1.ae_start_ready hK0 (N5_2.ready_of_legal hlg), N6_3.ae_finish_legal hK0 hlg] with c hc h2 h3
    rw [← map_eq_cmap iso_mirror]
    have h4 := screened_map mirrorHomeo mirror_image (X := c) (x := -x) (x' := x) (e := pole) (by
      show c.start ≠ c.finish
      rw [h2, h3]; exact fun h => OnePoint.coe_ne_infty _ h) (N15_3S.mirror_realPt x) hc
    exact h4
  · exact chord_right hK hw hfin h fun i hi => hm (hi ▸ Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))

/-! ### The branches -/

/-- **The path read from the field of a legal word is screened.** -/
theorem graph_screen {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) {x : ℝ} (hx0 : x ≠ 0) (hm : x ∉ w.marks) :
    ∀ᵐ g ∂w.field K, (graphPath K w g).run 0 ≠ (graphPath K w g).run 1 ∧ Screened (graphPath K w g) x pole := by
  have hK0 : 0 < K := by linarith
  have h := N15_6.fieldGraph_graphPath hK0 hw.1
  have h1 : ∀ᵐ c ∂chordal K w, c ∈ Scr x := by
    filter_upwards [chord_screen hK hw hx0 hm, N15_1.ae_poleEnd' hK0 hw.1] with c h1 h2 using scr_of_screened h1 h2
  rw [← N15_6.paired_fst hK0 hw.1] at h1
  have h3 : ∀ᵐ p ∂paired K w, graphPath K w p.2 ∈ Scr x := by
    filter_upwards [h.2, ae_of_ae_map measurable_fst.aemeasurable h1] with p h2 h3
    rw [h2]; exact h3
  have h4 : ∀ᵐ g ∂w.field K, graphPath K w g ∈ Scr x := by
    rw [← N37_3.paired_snd hK0 hw.1]
    exact (ae_map_iff measurable_snd.aemeasurable (h.1 (measurableSet_scr x))).2 h3
  filter_upwards [h4, N49_3Fin.graph_side hK0 hw] with g h5 h6
  refine ⟨?_, screened_of_scr h5⟩
  show (graphPath K w g).start ≠ (graphPath K w g).finish
  rw [h6.1, h6.2.1]
  exact fun h => OnePoint.coe_ne_infty _ h

def targetHomeo {e : ℝ} (he : e ≠ 0) : Sph ≃ₜ Sph where
  toFun := targetMap e
  invFun := targetMap (-e)
  left_inv := fun x => by have := N33_1Fin.targetMap_inv (neg_ne_zero.2 he) x; rwa [neg_neg] at this
  right_inv := N33_1Fin.targetMap_inv he
  continuous_toFun := N33_1Fin.continuous_targetMap he
  continuous_invFun := N33_1Fin.continuous_targetMap (neg_ne_zero.2 he)

theorem realPt_injective : Function.Injective realPt := fun a b h => by exact_mod_cast (OnePoint.coe_injective h : (a : ℂ) = b)

theorem screenStep : ScreenStep := by
  intro h35 K w hK hw e he
  have hK4 := hK.1
  have hb : realPt e ∈ frontier half := N17_2Far.pt_real_mem e
  have h0 : realPt e ≠ pt 0 := fun h => he (by exact_mod_cast (OnePoint.coe_injective h : (e : ℂ) = 0))
  have hp : realPt e ≠ pole := OnePoint.coe_ne_infty _
  obtain ⟨h1, h2, h3, h4, h5⟩ := N47_2FinTip.branch_facts h35 hK4 hw hb h0
  have hv : (value (realPt e)).re = e := rfl
  have e1 : N47_2FinTip.bw K w (realPt e) = w.retarget K e := by unfold N47_2FinTip.bw; rw [ite_eq_right hp, hv]
  have e2 : N47_2FinTip.bf K (realPt e) = targetField K e := by funext g; unfold N47_2FinTip.bf; rw [ite_eq_right hp, hv]
  have e3 : N47_2FinTip.bm (realPt e) = targetMap e := by unfold N47_2FinTip.bm; rw [ite_eq_right hp, hv]
  rw [e1] at h1 h3 h5
  rw [e2] at h2 h3 h5
  rw [e3] at h4 h5
  set a := w.retarget K e with ha
  have hmc : a.marks.Countable := ((Set.countable_range _).union (Set.countable_range _)).insert _
  refine ⟨realPt ⁻¹' ((fun y : ℝ => targetMap e (realPt y)) '' a.marks ∪ {pt 0, realPt e}),
    ((hmc.image _).union (Set.toFinite _).countable).preimage realPt_injective, fun x hx => ?_⟩
  simp only [mem_preimage, mem_union, not_or, mem_image, not_exists, not_and, mem_insert_iff, mem_singleton_iff] at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hxe : (x : ℂ) ≠ e := fun h => hx3 (congrArg OnePoint.some h)
  have hx0 : x ≠ 0 := fun h => hx2 (by rw [h]; simp [realPt])
  have hd : (-(e : ℂ) + x) ≠ 0 := fun h => hxe (by linear_combination h)
  set y : ℝ := -e * x / (-e + x) with hy
  have hyx : targetMap (-e) (realPt x) = realPt y := by
    have h6 : targetMap (-e) (realPt x) = pt (((-e : ℝ) : ℂ) * x / (((-e : ℝ) : ℂ) + x)) := ite_eq_right fun h => hxe (by
      rw [h]; push_cast; ring)
    rw [h6, hy]
    unfold realPt
    push_cast
    rfl
  have hyx' : targetHomeo he (realPt y) = realPt x := by
    rw [← hyx]; exact N33_1Fin.targetMap_inv he _
  have hy0 : y ≠ 0 := by
    have h7 : (-e + x : ℝ) ≠ 0 := by exact_mod_cast hd
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 he) hx0) h7
  have hym : y ∉ a.marks := fun h => hx1 y h hyx'
  have h8 := graph_screen hK4 h1 hy0 hym
  rw [← h3] at h8
  filter_upwards [ae_of_ae_map h2 h8] with g h9
  have h10 := screened_map (targetHomeo he) h4.image h9.1 hyx' h9.2
  show Screened (N47_2Fin.targetBranch K w (realPt e) g) x (realPt e)
  rw [h5]
  exact h10

end IGBlueprint.Lib.N60_1Fin
