import IGBlueprint.Lib.N28_2P3ChaTip
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 28.2, piece P3a: the chart of a landing in the half-plane

`chart_goal`: at a return of the plane ray to its past `K` the chart `χ` of the landing is `phys K o ∘ G`, where `o` is an
opening at the tip with a rational position of the pole and `G` is an inlay of the half-plane. The map is
`G = o.inv ∘ j` with the exterior coordinate `j` of `χ` up to the base (`exists_edge`); the pole of `o` is on an arc of the circle
which the closed base of the smaller cap does not cover (`exists_pole`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2 IGBlueprint.Lib.N28_2P2b
open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)

namespace IGBlueprint.Lib.N28_2P3

theorem seat_im (r : ℝ) : 0 < (seat r).im := one_pos

/-- The pole of the opening is seen at the angle `r` from the tip. -/
theorem pole_opn (ρ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 fullTurn) (s : Side) (e : PlaneRay) (τ : ℝ) :
    (opn ρ r s e τ).poleImage = cis (-e.U τ + r) := by
  have hs : Real.sin (r / 2) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) ?_).ne'
    have := hr.2; unfold fullTurn at this; linarith
  have h0 : seat r ≠ 0 := fun h => by have := congrArg Complex.im h; exact one_ne_zero this
  have h1 : cis r * seat r = star (seat r) := by
    have h2 := Real.sin_sq_add_cos_sq (r / 2)
    have hc : Real.cos r = 2 * Real.cos (r / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
    have hsn : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by rw [← Real.sin_two_mul]; ring_nf
    have h3 : cis r = ⟨Real.cos r, Real.sin r⟩ := by
      unfold cis
      rw [Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [h3, hc, hsn]
    apply Complex.ext
    · show (2 * Real.cos (r / 2) ^ 2 - 1) * -(Real.cos (r / 2) / Real.sin (r / 2)) -
        2 * Real.sin (r / 2) * Real.cos (r / 2) * 1 = -(Real.cos (r / 2) / Real.sin (r / 2))
      field_simp
      linear_combination (-2 * Real.cos (r / 2)) * h2
    · show (2 * Real.cos (r / 2) ^ 2 - 1) * 1 +
        2 * Real.sin (r / 2) * Real.cos (r / 2) * -(Real.cos (r / 2) / Real.sin (r / 2)) = -1
      field_simp
      ring
  show cis (-e.U τ) * star (seat r) / seat r = _
  rw [← h1, N24_1Fin.cis_add']
  field_simp

/-- **A rational position of the pole** off a closed set which contains the tip but not the whole circle. -/
theorem exists_pole {a : ℝ} {v : ℂ} {S : Set ℂ} (hS : IsClosed S) (ha : cis a ∈ S) (hv : ‖v‖ = 1) (hvS : v ∉ S) :
    ∃ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn ∧ cis (a + r) ∉ S := by
  have hc0 : cis a ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖v / cis a‖ = 1 := by rw [norm_div, hv, N24_3Fin.norm_cis', div_one]
  have h1 : cis (v / cis a).arg = v / cis a := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (v / cis a)
    rw [hn, Complex.ofReal_one, one_mul] at h2
    exact h2
  have h2 : ∀ θ : ℝ, cis θ = v / cis a → cis (a + θ) = v := fun θ h => by
    rw [N24_1Fin.cis_add', h]; field_simp
  have h3 : (v / cis a).arg ≠ 0 := fun h => by
    have h4 := h2 _ h1
    rw [h, add_zero] at h4
    exact hvS (h4 ▸ ha)
  obtain ⟨θ, hθ, hθ1⟩ : ∃ θ ∈ Ioo (0 : ℝ) fullTurn, cis (a + θ) = v := by
    have hp := Real.pi_pos
    have h5 := Complex.arg_le_pi (v / cis a)
    have h6 := Complex.neg_pi_lt_arg (v / cis a)
    rcases h3.lt_or_gt with h | h
    · refine ⟨(v / cis a).arg + fullTurn, ⟨by unfold fullTurn; linarith, by linarith⟩, h2 _ ?_⟩
      rw [N24_1Fin.cis_add', h1]
      have h7 : cis fullTurn = 1 := by
        unfold cis fullTurn
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        exact Complex.exp_two_pi_mul_I
      rw [h7, mul_one]
    · exact ⟨_, ⟨h, by unfold fullTurn; linarith⟩, h2 _ h1⟩
  have hcc : Continuous fun θ : ℝ => cis (a + θ) := by unfold cis; fun_prop
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.inter (hS.isOpen_compl.preimage hcc))
    ⟨θ, hθ, show cis (a + θ) ∉ S from hθ1 ▸ hvS⟩
  exact ⟨r, hr.1, hr.2⟩

/-- **The component in the half-plane.** -/
theorem comp_bij {K D : Set ℂ} {u : ℂ} {o : Opening} {χ G : ℂ → ℂ} (hK : Hull K) (hz : 0 < o.z.im)
    (hb : BijOn χ H (cellOf D K u)) (h0 : χ Complex.I = u) (hc : ContinuousOn G H)
    (hG : ∀ z ∈ H, G z ∈ Hp o ∧ phys K o (G z) = χ z) :
    BijOn G H (connectedComponentIn (seen D K o) (G Complex.I)) := by
  have hI : Complex.I ∈ H := I_mem
  have hm : MapsTo G H (seen D K o) := fun z hz' =>
    ⟨(hG z hz').1, by rw [(hG z hz').2]; exact (connectedComponentIn_subset _ _ (hb.mapsTo hz')).1⟩
  have hH : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  refine ⟨fun z hz' => ?_, fun z hz' w hw h => ?_, fun w hw => ?_⟩
  · exact (hH.image _ hc).subset_connectedComponentIn (mem_image_of_mem _ hI) hm.image_subset
      (mem_image_of_mem _ hz')
  · exact hb.injOn hz' hw (by rw [← (hG z hz').2, ← (hG w hw).2, h])
  · have hs : connectedComponentIn (seen D K o) (G Complex.I) ⊆ seen D K o := connectedComponentIn_subset _ _
    have h1 : IsPreconnected (phys K o '' connectedComponentIn (seen D K o) (G Complex.I)) :=
      isPreconnected_connectedComponentIn.image _ ((phys_cont hK hz).mono fun z h => (hs h).1)
    have h2 : phys K o '' connectedComponentIn (seen D K o) (G Complex.I) ⊆ D \ K := by
      rintro _ ⟨z, h, rfl⟩
      exact ⟨(hs h).2, Hull.ext_disjoint (phys_ext hK hz (hs h).1)⟩
    have h3 : u ∈ phys K o '' connectedComponentIn (seen D K o) (G Complex.I) :=
      ⟨_, mem_connectedComponentIn (hm hI), by rw [(hG _ hI).2, h0]⟩
    obtain ⟨z, hz', h4⟩ := hb.surjOn (h1.subset_connectedComponentIn h3 h2 (mem_image_of_mem _ hw))
    refine ⟨z, hz', phys_injOn hK hz (hG z hz').1 (hs hw).1 ?_⟩
    rw [(hG z hz').2, h4]

/-- An injective holomorphic map of the half-plane has a lift. -/
theorem exists_liftH {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G H) (hi : InjOn G H) : ∃ β, Lift H G β := by
  have hne : ∀ z ∈ H, deriv G z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn N28_2FinPer.isOpen_H hd hi hz
  obtain ⟨ℓ, h1, h2⟩ := N29_5Fin.exists_log_convex (convex_halfSpace_im_gt 0) N28_2FinPer.isOpen_H ⟨Complex.I, I_mem⟩
    (hd.deriv N28_2FinPer.isOpen_H).continuousOn hne
  refine ⟨fun z => (ℓ z).im, Complex.continuous_im.comp_continuousOn h1, fun z hz => ⟨hne z hz, ?_⟩⟩
  rw [← h2 z hz, Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- **An inlay from its map**: the lift is normalized at the base. -/
theorem inlay_of {N : Nest} (hN : N.valid) {V : Set ℂ} {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G H)
    (hb : BijOn G H (connectedComponentIn V (G Complex.I))) (hm : MapsTo G H H)
    (hc : ContinuousOn G (closure (points N.outer.inside))) (hi : InjOn G (closure (points N.outer.inside)))
    (hr : ∀ x ∈ N.outer.flat, (G x).im = 0) (h0 : G 0 = 0) : ∃ β, Inlay N V (G Complex.I) G β := by
  obtain ⟨β, hβ⟩ := exists_liftH hd hb.injOn
  obtain ⟨j, hj⟩ := base_turn (fun x hx => flat_piece hN hd hm hc hi hr hx) hβ.1 hβ.2
  refine ⟨fun z => β z - j * fullTurn, hd, hb, rfl, hc, hi, hr, h0,
    ⟨hβ.1.sub continuousOn_const, fun z hz => argOf_turn (hβ.2 z hz) j⟩, fun x hx => ?_⟩
  have h5 := ((hj x hx).mono_left (nhdsWithin_mono _ (outer_subH hN))).sub_const ((j : ℝ) * fullTurn)
  rwa [sub_self] at h5

/-- The real points of the closed smaller cap do not fill the base. -/
theorem exists_gap {A B : Cap} (h : closure (points A.inside) ⊆ Hb B)
    (hA : {x : ℝ | (x : ℂ) ∈ closure (points A.inside)}.Nonempty) :
    IsCompact {x : ℝ | (x : ℂ) ∈ closure (points A.inside)} ∧
      {x : ℝ | (x : ℂ) ∈ closure (points A.inside)} ⊆ Ioo B.l B.r ∧
      ∃ x ∈ Ioo B.l B.r, (x : ℂ) ∉ closure (points A.inside) := by
  have h1 : {x : ℝ | (x : ℂ) ∈ closure (points A.inside)} ⊆ Ioo B.l B.r := fun x hx => by
    rcases h hx with h2 | ⟨y, hy, h2⟩
    · have h3 : 0 < (x : ℂ).im := h2
      simp at h3
    · rwa [← Complex.ofReal_injective h2]
  have h2 : IsCompact {x : ℝ | (x : ℂ) ∈ closure (points A.inside)} :=
    isCompact_Icc.of_isClosed_subset (isClosed_closure.preimage Complex.continuous_ofReal)
      (h1.trans Ioo_subset_Icc_self)
  obtain ⟨m, hm, hm1⟩ := h2.exists_isLeast hA
  have h3 := h1 hm
  refine ⟨h2, h1, (B.l + m) / 2, ⟨by linarith [h3.1], by linarith [h3.1, h3.2]⟩, fun h4 => ?_⟩
  have h5 := hm1 h4
  linarith [h3.1]

/-- **Step 1. The chart of a landing in the half-plane.** -/
theorem chart_goal : ChartGoal := by
  intro e T τ ρ s D u N A E χ hg hτ _ _ hN hNA hAN hL
  have hK := hull_trace hg hτ.le
  have hO := hN.2.2.1
  have hA : A.valid := hNA.2.2.1
  have hmx : MapsTo χ H (ext (e.trace τ)) := fun z hz => lands_ext hg hτ hL (hL.bij.mapsTo hz)
  obtain ⟨j, hjc, hj, hj1, hjF⟩ := exists_edge hK hO hL.holo hmx hL.cont hL.wall
  have hj0 := edge_zero hg hτ hN hL hjc hj
  have hχi := Hb_inj hO hmx hL.wall hL.bij.injOn hL.inj
  have hji : InjOn j (Hb N.outer) := fun z hz w hw h => hχi hz hw (by rw [← hjF z hz, ← hjF w hw, h])
  have hreal : ∀ x ∈ Ioo N.outer.l N.outer.r, (x : ℂ) ∈ Hb N.outer := fun x hx => Or.inr ⟨x, hx, rfl⟩
  have hjp : ∀ z ∈ H, j z ∈ (N21_3.puncDisc : Set ℂ) := fun z hz => by rw [hj hz]; exact hK.J_mem (hmx hz)
  have hz0 : (0 : ℝ) ∈ {x : ℝ | (x : ℂ) ∈ closure (points A.inside)} :=
    N37_3.mem_closure_points hA (Ioo_subset_Icc_self (zero_mem_Ioo hA))
  obtain ⟨hS, hSN, x', hx', hx'A⟩ := exists_gap hAN ⟨0, hz0⟩
  have hSc : IsCompact ((fun x : ℝ => j x) '' {x : ℝ | (x : ℂ) ∈ closure (points A.inside)}) :=
    hS.image_of_continuousOn (hjc.comp Complex.continuous_ofReal.continuousOn fun x hx => hreal x (hSN hx))
  obtain ⟨r, hr, hrS⟩ := exists_pole (a := -e.U τ) (v := j x') hSc.isClosed
    ⟨0, hz0, by show j ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero, hj0]⟩ (hj1 x' hx') (by
      rintro ⟨x, hx, h⟩
      have h1 := Complex.ofReal_injective (hji (hreal x (hSN hx)) (hreal x' hx') h)
      exact hx'A (h1 ▸ hx))
  refine ⟨r, hr, ?_⟩
  set o := opn ρ r s e τ with ho
  have hz : 0 < o.z.im := seat_im r
  have hpole : o.poleImage = cis (-e.U τ + r) := pole_opn ρ hr s e τ
  have hsub : Hb A ⊆ closure (points A.inside) ∪ H := by
    rintro z (h | ⟨x, hx, rfl⟩)
    · exact Or.inr h
    · exact Or.inl (N37_3.mem_closure_points hA (Ioo_subset_Icc_self hx))
  have hsub' : closure (points A.inside) ∪ H ⊆ Hb N.outer := union_subset hAN fun z h => Or.inl h
  -- off the pole
  have hne : ∀ z ∈ closure (points A.inside) ∪ H, j z ≠ o.poleImage := by
    intro z hz' h
    have hzN := hsub' hz'
    rcases hzN with h1 | ⟨x, hx, rfl⟩
    · have h2 := (N24_3Fin.mem_punc.1 (hjp z h1)).1
      rw [h, N24_1Fin.norm_pole hz] at h2
      exact lt_irrefl _ h2
    · rcases hz' with h1 | h1
      · exact hrS ⟨x, h1, by rw [← hpole]; exact h⟩
      · have h2 : 0 < (x : ℂ).im := h1
        simp at h2
  have hf : ∀ z ∈ closure (points A.inside) ∪ H, o.f (o.inv (j z)) = j z := fun z hz' => N24_1Fin.f_inv hz (hne z hz')
  have hphys : ∀ z ∈ closure (points A.inside) ∪ H, phys (e.trace τ) o (o.inv (j z)) = χ z := fun z hz' => by
    show F _ (o.f _) = _
    rw [hf z hz', hjF z (hsub' hz')]
  have hj00 : ∀ z ∈ Hb N.outer, j z ≠ 0 := by
    rintro z (h | ⟨x, hx, rfl⟩) h0
    · exact (N24_3Fin.mem_punc.1 (hjp z h)).2 h0
    · have := hj1 x hx; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hseat : ∀ z ∈ closure (points A.inside) ∪ H, o.inv (j z) ≠ o.z := fun z hz' h => by
    have h1 := hf z hz'
    rw [h, N24_1Fin.f_center] at h1
    exact hj00 z (hsub' hz') h1.symm
  have hd : DifferentiableOn ℂ (fun z => o.inv (j z)) H :=
    ((N27_1Fin.inv_diff o hz).comp (hK.J_diff.comp hL.holo hmx) fun z hz' => (hK.J_mem (hmx hz')).1).congr
      fun z hz' => by rw [hj hz']; rfl
  have hmH : MapsTo (fun z => o.inv (j z)) H H := fun z hz' => (N24_1Fin.f_inv_D hz (hjp z hz').1).2
  obtain ⟨β, hβ⟩ := inlay_of hNA (V := seen D (e.trace τ) o) (G := fun z => o.inv (j z)) hd
    (comp_bij hK hz hL.bij hL.base hd.continuousOn fun z hz' =>
      ⟨⟨hmH hz', hseat z (Or.inr hz')⟩, hphys z (Or.inr hz')⟩) hmH (by
        intro z hz'
        have h1 : j z - o.poleImage ≠ 0 := sub_ne_zero.2 (hne z (Or.inl hz'))
        have h2 : ContinuousWithinAt j (closure (points A.inside)) z := (hjc z (hAN hz')).mono hAN
        unfold Opening.inv
        exact ((h2.mul continuousWithinAt_const).sub continuousWithinAt_const).div (h2.sub continuousWithinAt_const) h1)
    (fun z hz' w hw h => hji (hAN hz') (hAN hw) (by
      rw [← hf z (Or.inl hz'), ← hf w (Or.inl hw)]; exact congrArg o.f h))
    (fun x hx => by
      have h1 : (x : ℂ) ∈ closure (points A.inside) := N37_3.mem_closure_points hA hx
      show (o.inv (j x)).im = 0
      rw [N24_1Fin.inv_eq o (hne _ (Or.inl h1))]
      exact N23_1.im_mob_eq_zero (N24_1Fin.norm_pole hz) (hj1 x (hSN h1)))
    (by
      show o.inv (j 0) = 0
      have h1 := N24_1Fin.f_zero hz
      rw [hj0, ← show o.f 0 = cis (-e.U τ) from h1]
      exact N24_1Fin.inv_f hz (by simp))
  exact ⟨_, β, hβ, fun z hz' => ⟨hseat z (hsub hz'), hphys z (hsub hz')⟩⟩

end IGBlueprint.Lib.N28_2P3
