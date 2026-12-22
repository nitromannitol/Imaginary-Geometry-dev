import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N43_4FinWrg
import IGBlueprint.Lib.N43_4FinRly
import IGBlueprint.Lib.N43_4FinShp
import IGBlueprint.Lib.N43_3Fin

/-!
# Node 43.4: rays follow the excursions of a full arm

`Pieces.map`: pieces under a symmetry. `launch_pieces`: the second stage of either colour, by the four symmetries. `helpStep_of`: the step
`HelpStep`, from the repaired 25.6, the field in the slit (`RestartStep`) and 43.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

variable {K : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ}

/-- **Pieces under a symmetry.** -/
theorem Pieces.map {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (hρ : Symm ρ r τ) {c : Curve} {d d' : ℕ → ℂ} {R R' : ℕ → Curve}
    (h : Pieces c d' R') (hd : ∀ i, ρ (pt (d' i)) = pt (d i)) (hR : ∀ i, R' i = (R i).map ρ) : Pieces (c.map ρ) d R := by
  intro r u v hr hru huv hv hin O hO
  have hin' : c.run '' Icc r v ⊆ half := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : ρ (c.run t) ∈ half := by rw [← hρ.run]; exact hin ⟨t, ht, rfl⟩
    rw [← hρ.invol (c.run t)]
    exact hρ.hmap _ h1
  have hO' : ρ ⁻¹' O ∈ 𝓝 (c.run r) := hρ.iso.continuous.continuousAt.preimage_mem_nhds (by rw [← hρ.run]; exact hO)
  obtain ⟨i, t, ht, q, q', h1, h2, h3, h4, h5⟩ := h r u v hr hru huv hv hin' _ hO'
  have e : ∀ x, ρ ((R' i).run x) = (R i).run x := fun x => by rw [hR, hρ.run, hρ.invol]
  refine ⟨i, t, ht, q, q', h1, h2, h3, by rw [← hd]; exact h4, by rw [hρ.run, h5.1, e], ?_⟩
  calc (c.map ρ).run '' Icc t v = ρ '' (c.run '' Icc t v) := by
        rw [image_image]; exact image_congr fun x _ => hρ.run c x
    _ = ρ '' ((R' i).run '' Icc q q') := by rw [h5.2]
    _ = _ := by rw [image_image]; exact image_congr fun x _ => e x

/-- The image of a dense list. -/
theorem dense_image {f : ℂ → ℂ} (hf : MapsTo f H H) (hi : ∀ x ∈ H, f (f x) = x) (hc : ContinuousOn f H) (hd : denseList hWin d) :
    denseList hWin fun i => f (d i) := by
  refine ⟨by rintro _ ⟨i, rfl⟩; exact hf (hd.1 ⟨i, rfl⟩), fun x hx => ?_⟩
  have h1 := (hc (f x) (hf hx)).mono hd.1
  have h2 := h1.mem_closure_image (hd.2 (hf hx))
  rw [hi x hx, ← range_comp] at h2
  exact h2

theorem dense_mirror (hd : denseList hWin d) : denseList hWin fun i => -star (d i) :=
  dense_image (f := fun z => -star z) (fun _ h => sigma_H h) (fun x _ => by simp) continuous_star.neg.continuousOn hd

theorem dense_exchange (hd : denseList hWin d) : denseList hWin fun i => -(d i)⁻¹ :=
  dense_image (f := fun z => -z⁻¹) (fun _ h => N7_1F.J_mem h) (fun x _ => by rw [inv_neg, neg_neg, inv_inv])
    (continuousOn_id.inv₀ fun x hx e => by have h1 : 0 < x.im := hx; rw [show x = 0 from e] at h1; simp at h1).neg hd

/-- The pieces of the positive colour in the frame of a word. -/
def Frame (K : ℝ) (v : Word) (u : ℂ) (d : ℕ → ℂ) (g : HField) : Prop :=
  Wrong (inp K v u g) → Pieces (two (inp K v u g)) d fun i => (inp K v (d i) g).first

/-- **The pieces of the second stage of either colour.** -/
theorem launch_pieces (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hd : denseList hWin d) :
    ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, Wrong (launch flip (inp K w z h) s) →
      Pieces ((two (launch flip (inp K w z h) s)).map (restore flip (inp K w z h) s)) d fun i => ray K w s (d i) h := by
  have hK0 := K_pos hK
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  have hc := compl_twoEnded hw
  have key : ∀ (v : Word) (u : ℂ) (e : ℕ → ℂ), v.twoEnded K → u ∈ H → denseList hWin e → ∀ᵐ g ∂(v.unsigned K).law, Frame K v u e g :=
    fun v u e hv hu he => wrong_pieces R hR hK hv hu he
  have h1 := key w z d hw hz hd
  have h2 := ae_pull meas_flip (law_swap hw.1.1) (key w.swap (-star z) _ (swap_twoEnded hw) (sigma_H hz) (dense_mirror hd))
  have h3 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (key (w.complement K) (-z⁻¹) _ hc hzJ (dense_exchange hd))
  have h4 := ae_pull (meas_exch (dual K)) (law_compl hK0 hw.1.1) (ae_pull meas_flip (law_swap hc.1.1)
    (key (w.complement K).swap (-star (-z⁻¹)) _ (swap_twoEnded hc) (sigma_H hzJ) (dense_mirror (dense_exchange hd))))
  have h5 : ∀ᵐ h ∂(w.unsigned K).law, ∀ i, Rays (inp K w (d i) h) := ae_all_iff.2 fun i =>
    ae_rays mirrorStep exchangeStep hK hw (hd.1 ⟨i, rfl⟩)
  have hne : ∀ i, d i ≠ 0 := fun i e => by
    have h1 : 0 < (d i).im := hd.1 ⟨i, rfl⟩
    rw [e] at h1; simp at h1
  have hexc : ∀ i, exchange (pt (-(d i)⁻¹)) = pt (d i) := fun i => by
    rw [N6_3.exchange_pt (neg_ne_zero.2 (inv_ne_zero (hne i))), inv_neg, neg_neg, inv_inv]
  filter_upwards [h1, h2, h3, h4, h5] with h a1 a2 a3 a4 a5 s hW
  set a := inp K w z h
  by_cases hL : Lg a s
  · have e : launch flip a s = mirrored flip (asLeft flip a s).reversed := if_pos hL
    have e2 : restore flip a s = ArmInput.flipMap s ∘ antiExchange := restore_pos hL
    rw [e] at hW ⊢
    rw [e2]
    cases s
    · have b := (a4 : Frame _ _ _ _ _) hW
      refine Pieces.map sym_anti b (fun i => ?_) fun i => ?_
      · show mirror (exchange (pt (-star (-(d i)⁻¹)))) = _
        rw [← N6_5Fin.mirror_exchange, N1_1.mirror_pt]
        simp only [star_neg, star_star, neg_neg]
        exact hexc i
      · show (mirrored flip (inp K w (d i) h).reversed).first = ((inp K w (d i) h).initial .left).map antiExchange
        rw [(a5 i).mirX, show (inp K w (d i) h).reversed.initial .right = _ from (a5 i).exch .left, map_comp N6_3.iso_exchange N1_1.iso_mirror]
        rfl
    · have e' : mirrored flip (asLeft flip a .right).reversed = a.reversed := by
        show mirrored flip (mirrored flip a).reversed = _
        rw [← mirrored_reversed, mirrored_mirrored]
      rw [e'] at hW ⊢
      rw [show ArmInput.flipMap .right ∘ antiExchange = exchange from funext mirror_anti]
      exact Pieces.map sym_exchange ((a3 : Frame _ _ _ _ _) hW) hexc fun i => (a5 i).exch .right
  · have e : launch flip a s = asLeft flip a s := if_neg hL
    have e2 : restore flip a s = ArmInput.flipMap s ∘ id := restore_neg hL
    rw [e] at hW ⊢
    rw [e2]
    cases s
    · exact Pieces.map sym_id ((a1 : Frame _ _ _ _ _) hW) (fun _ => rfl) fun i => (map_id _).symm
    · refine Pieces.map sym_mirror ((a2 : Frame _ _ _ _ _) hW) (fun i => ?_) fun i => (a5 i).mir
      rw [N1_1.mirror_pt]; simp

/-- **Rays follow the excursions of a full arm.** -/
theorem helpStep_of (R : R25.Repaired25_6) (hG : GapStep) (h43 : N43_3Fin.Statement N43_3Fin.flip) : HelpStep := by
  intro K w s z d hK hw hz hd
  have hk := dual_flowing hK
  have hR : RestartStep := restartStep_of R hG Rst.valueStep
  have hP : PositiveStep := positiveStep R hR
  filter_upwards [launch_pieces R hR hK hw hz hd, first_pieces (θ := s.θ) hk.1 hk.2 (steps_valid K w) hz hd,
    shapeStep h43 K w s z hK hw hz, ae_fam hK w s hd,
    ae_launch (frozen43_2 R) (vertexStep R) hG mirrorStep exchangeStep hK hw hz s, ae_second hP hK hw hz ∅,
    ae_rays mirrorStep exchangeStep hK hw hz] with h h1 h2 ⟨c1, c2, c3, c4⟩ ⟨f1, f2, f3⟩ h5 h6 h7
  have hfin : (full K w s z h).finish ∉ half := shore_not_half c3
  refine helped_of_same c1 hfin ?_ (fun i => ⟨(f1 i).1, by rw [(f1 i).2.1]; exact ⟨_, hd.1 ⟨i, rfl⟩, rfl⟩, (f1 i).2.2.1, (f1 i).2.2.2⟩) f3
  by_cases hs : (inp K w z h).land s ∈ s.ray
  · have e : full K w s z h = (inp K w z h).initial s := by
      show (arm flip (inp K w z h) s).path = _
      unfold arm; simp only []; rw [if_pos hs]
    rw [e]; exact h2
  · have hW := h5 hs
    obtain ⟨r, τ, hL⟩ := exists_launch hw.1.1 h7 s
    have e : full K w s z h = (two (launch flip (inp K w z h) s)).map (restore flip (inp K w z h) s) := by
      have e1 : full K w s z h = ((inp K w z h).initial s).join
          (((launch flip (inp K w z h) s).slit.tail (launch flip (inp K w z h) s)).map (restore flip (inp K w z h) s)) := by
        show (arm flip (inp K w z h) s).path = _
        unfold arm; simp only []; rw [if_neg hs]
      rw [e1, two, hL.sym.join (h6 s hW).start.symm, hL.first]
    rw [e]; exact h1 s hW

/-- `HelpStep` from the repaired 25.6 and 27.6. -/
theorem helpStep (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) : HelpStep :=
  helpStep_of h25 (gapStep h27) (n43_3_of h25 h27)

end IGBlueprint.Lib.N43_4Fin
