import IGBlueprint.Lib.N11_4SqhPsi

/-! # Node 11.4, the middle of a walk: the points of the new line

`now_nbr`, `sd_old`: off the end of the gate the new line is the old line. `bk_*`: the gate in the new chart. `sd_ord`: the order. `aff_*`: the same for a scaling. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqa (Lg Fr Sd arc bk closure_img stay_in)
open IGBlueprint.Lib.N14_1FinTrcFwd (Inv_spec)
open IGBlueprint.Lib.N9_3Fin (Cht)

variable {far : Bool} {G : ℂ → Sph} {ψ : SphereMap} {S : Set ℝ} {κ : ℝ → ℝ}

/-- A chart whose image is all of the half plane near a real value is a chart there. -/
theorem now_nbr (h : Cht ψ) {v x : ℝ} (e : ψ (realPt v) = realPt x) (hn : ψ '' half ∈ 𝓝[half] realPt x) : Now ψ v x := by
  refine ⟨e, fun N hN => ?_⟩
  obtain ⟨O, hO, hvO, hs⟩ := mem_nhdsWithin.1 hN
  have hc : IsClosed (ψ '' (closure half \ O)) :=
    ((isClosed_closure.sdiff hO).isCompact.image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
  have hx : realPt x ∉ ψ '' (closure half \ O) := by
    rintro ⟨q, hq, e'⟩
    exact hq.2 (h.inj hq.1 (real_cl v) (e'.trans e.symm) ▸ hvO)
  filter_upwards [hn, nhdsWithin_le_nhds (hc.isOpen_compl.mem_nhds hx)] with q h1 h2
  obtain ⟨p, hp, rfl⟩ := h1
  refine ⟨p, hs ⟨?_, hp⟩, rfl⟩
  by_contra k
  exact h2 ⟨p, ⟨subset_closure hp, k⟩, rfl⟩

/-- Off the crosscut the image of the chart is all of the half plane near a point of the line. -/
theorem sd_nbr {K : Set Sph} {c : Sph} (Q : Sd far K c ψ S κ) (hc : c ∈ K) (hK : IsClosed K) {v : ℝ} (hv : ψ (realPt v) ∉ K) : ψ '' half ∈ 𝓝[half] ψ (realPt v) := by
  obtain ⟨W, hW, hWn, hWc, hWh⟩ := half_local (q := ψ (realPt v)) (s := Kᶜ) (nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hv))
  refine mem_of_superset hWn (stay_in Q.cht (Q.bdry hc) hWc (fun w hw => ⟨hWh hw, hW hw⟩) ?_)
  have h1 : ψ (realPt v) ∈ closure (ψ '' half) := Q.cht.cont.image_closure ⟨_, real_cl v, rfl⟩
  have h2 : (𝓝[ψ '' half] ψ (realPt v)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
  have h3 : W ∈ 𝓝[ψ '' half] ψ (realPt v) := nhdsWithin_mono _ Q.cht.up.image_subset hWn
  exact h2.nonempty_of_mem (inter_mem h3 self_mem_nhdsWithin)

theorem sd_old {K : Set Sph} {c : Sph} (Q : Sd far K c ψ S κ) (hc : c ∈ K) (hK : IsClosed K) {v : ℝ} (hv : ψ (realPt v) ∉ K) : ∃ x, Old ψ v x := by
  have one : ∀ v : ℝ, ψ (realPt v) ∉ K → ∃ x, Now ψ v x := fun v hv => by
    rcases N7_3Fin.closed_cases (Q.cht.maps (real_cl v)) with k | k | ⟨x, k⟩
    · exact absurd (Q.bd v k) hv
    · exact absurd k (Q.nop v)
    · exact ⟨x, now_nbr Q.cht k (k ▸ sd_nbr Q hc hK hv)⟩
  obtain ⟨x, hx⟩ := one v hv
  refine ⟨x, hx, ?_⟩
  have h1 : Continuous fun v : ℝ => ψ (realPt v) := Q.cht.cont.comp_continuous rp_emb.continuous real_cl
  filter_upwards [h1.continuousAt.eventually (hK.isOpen_compl.mem_nhds hv)] with v' hv' using one v' hv'

theorem sd_ord {K : Set Sph} {c : Sph} (Q : Sd far K c ψ S κ) {v w x y : ℝ} (h : ψ (realPt v) = realPt x) (h' : ψ (realPt w) = realPt y) (hl : v < w) : x < y := by
  obtain ⟨h1, e1⟩ := Q.inv _ _ h
  obtain ⟨h2, e2⟩ := Q.inv _ _ h'
  by_contra k
  have := Q.mono h2 h1 (not_lt.1 k)
  rw [e1, e2] at this
  exact absurd hl (not_lt.2 this)

/-! ### The gate in the new chart -/

section
variable (L : Lg G) (Q : Sd far (G '' arc 4) (G ⟨4, 1/2⟩) ψ S κ) (im : ψ '' half = Fr G ∪ G '' rect)
include Q im

theorem bk_mem (L : Lg G) {z : ℂ} (hz : z ∈ long) : G z ∈ ψ '' closure half := by
  rw [← closure_img Q.cht]
  have h1 : G z ∈ closure (G '' rect) := ((L.cont z hz).mono N11_4Scw.rect_sub_long).mem_closure_image (N11_4Sqa.long_closure hz)
  exact closure_mono (by rw [im]; exact subset_union_right) h1

include L

theorem bk_cl {z : ℂ} (hz : z ∈ long) : bk ψ G z ∈ closure half := ((Inv_spec Q.cht).2 _ (bk_mem Q im L hz)).1
theorem bk_eq : EqOn (ψ ∘ bk ψ G) G long := fun _ hz => ((Inv_spec Q.cht).2 _ (bk_mem Q im L hz)).2
theorem bk_cont : ContinuousOn (bk ψ G) long := (Inv_spec Q.cht).1.comp L.cont fun _ hz => bk_mem Q im L hz
theorem bk_inj : InjOn (bk ψ G) long := fun x hx y hy e => L.inj hx hy (by
  rw [← bk_eq L Q im hx, ← bk_eq L Q im hy]; exact congrArg ψ e)

theorem bk_up : MapsTo (bk ψ G) rect half := fun z hz => by
  have h1 : G z ∈ ψ '' half := by rw [im]; exact .inr ⟨z, hz, rfl⟩
  obtain ⟨p, hp, e⟩ := h1
  have hl := N11_4Scw.rect_sub_long hz
  rw [Q.cht.inj (bk_cl L Q im hl) (subset_closure hp) ((bk_eq L Q im hl).trans e.symm)]
  exact hp

theorem bk_ne_zero {z : ℂ} (hz : z ∈ long) {v : ℝ} (e : bk ψ G z = realPt v) : v ≠ 0 := by
  rintro rfl
  have h := bk_eq L Q im hz
  rw [Function.comp_apply, e, ← zero_real, Q.zero] at h
  exact L.zero_not ⟨z, hz, h.symm⟩

theorem mid_long : (⟨4, 1/2⟩ : ℂ) ∈ long := ⟨N11_4Sqa.four_four, by norm_num⟩

theorem bk_far (h : far = true) : bk ψ G ⟨4, 1/2⟩ = pole :=
  Q.cht.inj (bk_cl L Q im (mid_long L Q im)) N4_5.pole_mem_closure_half ((bk_eq L Q im (mid_long L Q im)).trans (Q.topT h).symm)

/-- The rails and the end are on the line. -/
theorem bk_real {z : ℂ} (hz : z ∈ long) (hi : z.im = 0 ∨ z.im = 1 ∨ z.re = 4) (hn : far = true → z ≠ ⟨4, 1/2⟩) : ∃ v : ℝ, v ≠ 0 ∧ bk ψ G z = realPt v := by
  have e := bk_eq L Q im hz
  rcases N7_3Fin.closed_cases (bk_cl L Q im hz) with k | k | ⟨x, k⟩
  · exfalso
    have hu := Q.cht.up k
    rw [show ψ (bk ψ G z) = G z from e] at hu
    rcases hi with h1 | h1 | h1
    · obtain ⟨v, -, e'⟩ := L.line z hz (.inl h1)
      exact N7_3Fin.realPt_not_half v (e' ▸ hu)
    · obtain ⟨v, -, e'⟩ := L.line z hz (.inr h1)
      exact N7_3Fin.realPt_not_half v (e' ▸ hu)
    · exact disjoint_left.1 Q.off ⟨_, k, e⟩ ⟨z, ⟨h1, hz.2⟩, rfl⟩
  · exfalso
    rw [Function.comp_apply, k] at e
    cases h : far with
    | false => rw [Q.topF h] at e; exact L.pole_not ⟨z, hz, e.symm⟩
    | true => rw [Q.topT h] at e; exact hn h (L.inj hz (mid_long L Q im) e.symm)
  · exact ⟨x, bk_ne_zero L Q im hz k, k⟩

/-- A point over the end of the gate. -/
theorem bk_of {v : ℝ} (h : ψ (realPt v) ∈ G '' arc 4) : ∃ y ∈ Icc (0 : ℝ) 1, bk ψ G ⟨4, y⟩ = realPt v := by
  obtain ⟨z, ⟨h1, h2⟩, e⟩ := h
  have ez : z = ⟨4, z.im⟩ := Complex.ext h1 rfl
  refine ⟨z.im, h2, ?_⟩
  rw [← ez]
  have hz : z ∈ long := N11_4Sqa.arc_long N11_4Sqa.four_four ⟨h1, h2⟩
  exact Q.cht.inj (bk_cl L Q im hz) (real_cl v) ((bk_eq L Q im hz).trans e)

theorem bk_off {v : ℝ} (h : ψ (realPt v) ∉ G '' arc 4) : ∀ y ∈ Icc (0 : ℝ) 1, bk ψ G ⟨4, y⟩ ≠ realPt v := fun y hy e => by
  have h1 := bk_eq L Q im (fin_long hy)
  rw [Function.comp_apply, e] at h1
  exact h (h1 ▸ ⟨_, ⟨rfl, hy⟩, rfl⟩)

theorem bk_old (v : ℝ) : (∃ y ∈ Icc (0 : ℝ) 1, bk ψ G ⟨4, y⟩ = realPt v) ∨ ((∀ y ∈ Icc (0 : ℝ) 1, bk ψ G ⟨4, y⟩ ≠ realPt v) ∧ ∃ x, Old ψ v x) := by
  by_cases h : ψ (realPt v) ∈ G '' arc 4
  · exact .inl (bk_of L Q im h)
  · exact .inr ⟨bk_off L Q im h, sd_old Q (N11_4Sqa.mid_arc 4) (L.arcK N11_4Sqa.four_four) h⟩

end

/-! ### A scaling -/

theorem aff_real {r : ℝ} (v : ℝ) : N17_2Chart.aff r 0 (realPt v) = realPt (r * v) := by
  show N17_2Chart.aff r 0 (pt (v : ℂ)) = pt ((r * v : ℝ) : ℂ)
  rw [N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero, Complex.ofReal_mul]

theorem aff_img {r : ℝ} (hr : 0 < r) : N17_2Chart.aff r 0 '' half = half := by
  refine (N7_3Fin.Emb.aff hr 0).cht.up.image_subset.antisymm ?_
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨pt ((r⁻¹ : ℝ) * w), ⟨_, ?_, rfl⟩, ?_⟩
  · show 0 < (((r⁻¹ : ℝ) : ℂ) * w).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 hr) hw
  · rw [N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

theorem aff_old {r : ℝ} (hr : 0 < r) (v : ℝ) : Old (N17_2Chart.aff r 0) v (r * v) := by
  have h : ∀ v, Now (N17_2Chart.aff r 0) v (r * v) := fun v => now_nbr (N7_3Fin.Emb.aff hr 0).cht (aff_real v) (by rw [aff_img hr]; exact self_mem_nhdsWithin)
  exact ⟨h v, Eventually.of_forall fun v' => ⟨_, h v'⟩⟩

theorem aff_ord {r : ℝ} (hr : 0 < r) {v w x y : ℝ} (h : N17_2Chart.aff r 0 (realPt v) = realPt x) (h' : N17_2Chart.aff r 0 (realPt w) = realPt y) (hl : v < w) : x < y := by
  rw [aff_real] at h h'
  rw [← rp_inj h, ← rp_inj h']; exact mul_lt_mul_of_pos_left hl hr

end IGBlueprint.Lib.N11_4Sqh
