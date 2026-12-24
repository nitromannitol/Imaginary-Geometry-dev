import IGBlueprint.Lib.N11_4TgdChr

/-! # Node 11.4, the readings of the alternative chord: the last visible point of the crossing

`link`: on each side of the tip there is a gate which starts at the last visible point of the crossing `C` on that side, and ends on the flank `T` of that side. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Rch (pt_half)

/-- Large real points are near the pole. -/
theorem big_pole {Q : Sph → Prop} (h : ∀ᶠ z in 𝓝 (pole : Sph), Q z) : ∃ R : ℝ, 0 < R ∧ ∀ y : ℝ, R < |y| → Q (realPt y) := by
  obtain ⟨R, hR, k⟩ := near_pole h
  exact ⟨R, hR, fun y hy => k y (by rwa [norm_real, Real.norm_eq_abs])⟩

theorem abs_sgn (s : Side) (x : ℝ) : |s.sign * x| = |x| := by
  rcases sgn s with k | k <;> rw [k] <;> simp

/-- The end of the middle of a gate. -/
theorem trans_end {w : ℂ} (hw : w ∈ transverse) (hr : w ∉ rect) : w = ⟨0, 0⟩ ∨ w = ⟨0, 1⟩ := by
  have h1 := hw.2
  have h2 := hw.1.2
  rcases h2.1.eq_or_lt with k | k
  · exact Or.inl (Complex.ext h1 k.symm)
  · rcases h2.2.eq_or_lt with k' | k'
    · exact Or.inr (Complex.ext h1 k')
    · exact absurd ⟨hw.1.1, k, k'⟩ hr

theorem end_trans {t : ℝ} (ht : t = 0 ∨ t = 1) : (⟨0, t⟩ : ℂ) ∈ transverse ∧ (⟨0, t⟩ : ℂ) ∉ rect := by
  refine ⟨⟨⟨by simp, ?_⟩, rfl⟩, fun k => ?_⟩
  · show t ∈ Icc (0 : ℝ) 1
    rcases ht with rfl | rfl <;> simp
  · have : t ∈ Ioo (0 : ℝ) 1 := k.2
    rcases ht with rfl | rfl <;> simp at this

namespace Ch
variable {f : SphereMap} {V : Region} {P g : Fin 2 → ℂ → Sph} {H C : Set Sph} {e : Sph} (h : Ch f V P g H C e)
include h

/-- **The link**: a gate from the crossing to the flank, on the side `s`. -/
theorem link {T : Set Sph} {s : Side} (hC : IsClosed C) (hT : IsClosed T) (CH : Disjoint C H) (CT : Disjoint C T)
    (see : ∀ r : ℝ, 0 < r → f (realPt (s.sign * r)) ∈ closure (Up V P H) → f (realPt (s.sign * r)) ∈ C ∪ T ∪ H) :
    ∃ i, P i '' Lo ⊆ Up V P H ∧ (∃ w ∈ transverse \ rect, ∃ r > 0, g i w = realPt (s.sign * r) ∧ P i w ∈ C) ∧
      ∃ w ∈ transverse \ rect, ∃ r > 0, g i w = realPt (s.sign * r) ∧ P i w ∈ T := by
  set Ũ : Set Sph := half ∩ f ⁻¹' Up V P H with hŨ
  have hŨc : ∀ {r : ℝ}, realPt (s.sign * r) ∈ closure Ũ → f (realPt (s.sign * r)) ∈ closure (Up V P H) := fun hr => h.f_vis hr
  have cφ : Continuous fun r : ℝ => f (realPt (s.sign * r)) :=
    (h.ext.2.comp_continuous rpc real_cl).comp (continuous_const.mul continuous_id)
  have cr : Continuous fun r : ℝ => realPt (s.sign * r) := rpc.comp (continuous_const.mul continuous_id)
  have evcl : ∀ r : ℝ, (∀ᶠ z in 𝓝[half] (realPt (s.sign * r)), f z ∈ Up V P H) → realPt (s.sign * r) ∈ closure Ũ := fun r hr => by
    have : (𝓝[half] (realPt (s.sign * r))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl _)
    rw [mem_closure_iff_frequently]
    exact ((hr.and self_mem_nhdsWithin).mono fun z hz => (⟨hz.2, hz.1⟩ : z ∈ Ũ)).frequently.filter_mono nhdsWithin_le_nhds
  have ev' : ∀ r : ℝ, (∀ᶠ z in 𝓝[half] (realPt (s.sign * r)), f z ∈ Up V P H) → ∀ᶠ r' in 𝓝 r, realPt (s.sign * r') ∈ closure Ũ := fun r hr => by
    have h1 := (continuous_const.mul continuous_id : Continuous fun r : ℝ => s.sign * r).continuousAt.eventually (ev_ev hr)
    exact h1.mono fun r' k => evcl r' k
  have evo : ∀ r : ℝ, f (realPt (s.sign * r)) ∈ C → ∀ᶠ r' in 𝓝 r, f (realPt (s.sign * r')) ∉ T ∪ H := fun r hr =>
    cφ.continuousAt.eventually ((hT.union h.clH).isOpen_compl.mem_nhds fun k => k.elim (disjoint_left.1 CT hr) (disjoint_left.1 CH hr))
  -- the visible points of the crossing
  set A : Set ℝ := {r | 0 ≤ r ∧ f (realPt (s.sign * r)) ∈ C ∧ realPt (s.sign * r) ∈ closure Ũ} with hA
  have stay : ∀ r r' : ℝ, 0 < r' → f (realPt (s.sign * r')) ∉ T ∪ H → realPt (s.sign * r') ∈ closure Ũ → r' ∈ A := fun r r' h0 h1 h2 => by
    rcases see r' h0 (hŨc h2) with (k | k) | k
    · exact ⟨h0.le, k, h2⟩
    · exact absurd (Or.inl k) h1
    · exact absurd (Or.inr k) h1
  obtain ⟨B, hB, hB'⟩ : ∃ B : ℝ, 0 < B ∧ ∀ r ∈ A, r ≤ B := by
    have h1 : ∀ᶠ z in 𝓝[closure half] pole, f z ∉ C :=
      (h.ext.2 _ N17_2Chart.pole_mem).eventually (hC.isOpen_compl.mem_nhds fun k => disjoint_left.1 CH k (h.pol ▸ h.eH))
    obtain ⟨B, hB, k⟩ := big_pole (eventually_nhdsWithin_iff.1 h1)
    refine ⟨B, hB, fun r hr => not_lt.1 fun k' => k _ ?_ (real_cl _) hr.2.1⟩
    rw [abs_sgn]; exact k'.trans_le (le_abs_self _)
  have cA : IsCompact A := by
    refine (isCompact_Icc (a := 0) (b := B)).of_isClosed_subset ?_ fun r hr => ⟨hr.1, hB' r hr⟩
    exact (isClosed_le continuous_const continuous_id).inter ((hC.preimage cφ).inter (isClosed_closure.preimage cr))
  obtain ⟨r₀, r₀0, hr₀⟩ : ∃ r > 0, r ∈ A := by
    have e0 : realPt (s.sign * 0) = pt 0 := by rw [mul_zero, rp0]
    have h1 := ev' 0 (by rw [e0]; exact h.near)
    have h2 := evo 0 (by rw [e0]; exact h.tip)
    obtain ⟨r, ⟨k1, k2⟩, k3⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, k3, stay 0 r k3 k2 k1⟩
  set R := sSup A with hR
  have RA : R ∈ A := cA.sSup_mem ⟨_, hr₀⟩
  have Rm : ∀ r ∈ A, r ≤ R := fun r hr => le_csSup cA.bddAbove hr
  have R0 : 0 < R := r₀0.trans_le (Rm _ hr₀)
  have star : ∀ᶠ r in 𝓝 R, R < r → realPt (s.sign * r) ∉ closure Ũ := by
    filter_upwards [evo R RA.2.1] with r h1 h2 h3
    exact absurd (Rm r (stay R r (R0.trans h2) h1 h3)) (not_le.2 h2)
  -- the last one is on a gate
  obtain ⟨i, w, hw, ew⟩ : ∃ i, ∃ w ∈ transverse, g i w = realPt (s.sign * R) := by
    by_contra k
    push Not at k
    have h1 := ev' R (h.vis RA.2.2 (fun j => by rintro ⟨w, hw, e⟩; exact k j w hw e) fun k' => disjoint_left.1 CH RA.2.1 k')
    obtain ⟨r, ⟨k1, k2⟩, k3⟩ := (((star.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi R))).exists
    exact k1 k3 k2
  have hwr : w ∉ rect := fun k => real_off _ (ew ▸ h.maps i k)
  have nb := gate_nbr (h.cont i) (h.inj i) (h.maps i) (h.gr i) (trans_sub hw)
  have hU : P i '' Lo ⊆ Up V P H := by
    obtain ⟨O, hO, hq, hs⟩ := mem_nhdsWithin.1 nb.1
    obtain ⟨q, q1, q2⟩ := _root_.mem_closure_iff.1 RA.2.2 O hO (ew ▸ hq)
    obtain ⟨z, hz, rfl⟩ := hs ⟨q1, q2.1⟩
    have h1 : P i z ∈ Up V P H := h.eq i z (rect_sub hz) ▸ q2.2
    exact h.lo_up ⟨hz, (h.sides i z hz).1 (up_wp h1)⟩ h1
  have Pw : P i w ∈ C := by rw [← h.eq i w (trans_sub hw), ew]; exact RA.2.1
  refine ⟨i, hU, ⟨w, ⟨hw, hwr⟩, R, R0, ew, Pw⟩, ?_⟩
  -- the other end
  obtain ⟨w', hw', ww'⟩ : ∃ w' ∈ transverse \ rect, w' ≠ w ∧ ∀ v ∈ transverse, v ∉ rect → v = w ∨ v = w' := by
    rcases trans_end hw hwr with rfl | rfl
    · refine ⟨⟨0, 1⟩, end_trans (Or.inr rfl), fun k => by simpa using congrArg Complex.im k, fun v h1 h2 => trans_end h1 h2⟩
    · refine ⟨⟨0, 0⟩, end_trans (Or.inl rfl), fun k => by simpa using congrArg Complex.im k, fun v h1 h2 => (trans_end h1 h2).symm⟩
  obtain ⟨y', -, ey'⟩ := h.rails i w' ⟨trans_sub hw'.1, hw'.2⟩
  set r' : ℝ := s.sign * y' with hr'
  have ew' : g i w' = realPt (s.sign * r') := by rw [ey', hr', sgn_sgn]
  have r'R : r' ≠ R := fun k => ww'.1 (h.inj i (trans_sub hw'.1) (trans_sub hw) (by rw [ew', k, ew]))
  have RR' : R < r' := by
    by_contra k
    have k : r' < R := lt_of_le_of_ne (not_lt.1 k) r'R
    -- a point of the rail between the ends
    obtain ⟨z, hz, z0, t, ht, tR, et⟩ : ∃ z ∈ withRails \ rect, z.re < 0 ∧ ∃ t, r' < t ∧ t < R ∧ g i z = realPt (s.sign * t) := by
      set c : ℝ → ℂ := fun ε => ⟨-ε, w.im⟩ with hc
      have cc : Continuous c := by
        have : c = fun t : ℝ => ((-t : ℝ) : ℂ) + (w.im : ℂ) * I := by funext t; apply Complex.ext <;> simp [hc]
        rw [this]; exact (Complex.continuous_ofReal.comp continuous_neg).add continuous_const
      have c0 : c 0 = w := Complex.ext (by show -0 = w.re; rw [hw.2, neg_zero]) rfl
      have cm : ∀ᶠ ε : ℝ in 𝓝[>] 0, c ε ∈ withRails \ rect ∧ (c ε).re < 0 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
        refine ⟨⟨⟨?_, hw.1.2⟩, fun k => hwr ⟨hw.1.1, k.2⟩⟩, neg_lt_zero.2 hε.1⟩
        show |-ε| < 4
        rw [abs_neg, abs_of_pos hε.1]; linarith [hε.2]
      have T1 : Tendsto (fun ε => g i (c ε)) (𝓝[>] 0) (𝓝 (realPt (s.sign * R))) := by
        rw [← ew, ← c0]
        have a1 := (h.cont i) (c 0) (by rw [c0]; exact trans_sub hw)
        refine Tendsto.comp a1 (tendsto_nhdsWithin_iff.2 ⟨(cc.tendsto 0).mono_left nhdsWithin_le_nhds, cm.mono fun ε k => k.1.1⟩)
      have T2 : Tendsto (fun ε => s.sign * (value (g i (c ε))).re) (𝓝[>] 0) (𝓝 R) := by
        have a1 : Tendsto value (𝓝 (realPt (s.sign * R))) (𝓝 (value (realPt (s.sign * R)))) := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
        have a2 := ((continuous_re.tendsto _).comp (a1.comp T1)).const_mul s.sign
        have a3 : s.sign * (value (realPt (s.sign * R))).re = R := by
          show s.sign * (s.sign * R : ℝ) = R; exact sgn_sgn s R
        rw [a3] at a2; exact a2
      obtain ⟨ε, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := ((cm.and (T2.eventually (Ioi_mem_nhds k))).and (T2.eventually star)).exists
      obtain ⟨y, ey⟩ := h.gr i _ a1
      have ey : g i (c ε) = realPt (s.sign * (s.sign * (value (g i (c ε))).re)) := by
        rw [sgn_sgn, ey]; rfl
      refine ⟨c ε, a1, a2, _, a3, lt_of_le_of_ne (not_lt.1 fun k' => a4 k' ?_) fun k' => ?_, ey⟩
      · rw [← ey]; exact h.vis_lo hU a1.1 a2.le
      · rw [k', ← ew] at ey
        have := h.inj i a1.1 (trans_sub hw) ey
        exact a2.ne (this ▸ hw.2)
    -- it is joined to the goal
    have W1 : ∀ᶠ q in 𝓝[half] (realPt (s.sign * t)), f q ∈ Wp V P := by
      rw [← et]
      refine (h.vis (h.vis_lo hU hz.1 z0.le) (fun j => h.off_lift hz.1 z0.ne j) fun k' => ?_).mono fun q hq => up_wp hq
      rw [h.eq i z hz.1] at k'
      exact disjoint_left.1 (h.offH i) ⟨z, hz.1, rfl⟩ k'
    obtain ⟨M, MR, W2⟩ : ∃ M, R < M ∧ ∀ᶠ q in 𝓝[half] (realPt (s.sign * M)), f q ∈ Wp V P := by
      obtain ⟨O, hO, hp, hs⟩ := mem_nhdsWithin.1 h.far
      obtain ⟨B', b1, b2⟩ := big_pole (hO.mem_nhds hp)
      refine ⟨R + B' + 1, by linarith, mem_nhdsWithin.2 ⟨O, hO, b2 _ ?_, hs⟩⟩
      rw [abs_sgn, abs_of_pos (by linarith)]; linarith
    have oW : IsOpen (Wp V P) := (h.ext.1.2.1.1.sdiff h.cut_closed).connectedComponentIn
    have sW : Wp V P ⊆ V \ cut P := connectedComponentIn_subset _ _
    obtain ⟨Z, c1, c2, c3, c4, c5⟩ := join_in (pre_open h.ext oW) (pre_conn h.ext isPreconnected_connectedComponentIn (sW.trans sdiff_subset)) inter_subset_left
      (by filter_upwards [W1, self_mem_nhdsWithin] with q a b using ⟨b, a⟩) (by filter_upwards [W2, self_mem_nhdsWithin] with q a b using ⟨b, a⟩)
    -- the middle of the gate
    have hp : pole ∉ {p : Sph | p ≠ pole} := fun k => k rfl
    have fin : ∀ v ∈ transverse, g i v ≠ pole := fun v hv => by
      by_cases k : v ∈ rect
      · exact half_fin (h.maps i k)
      · obtain ⟨y, k'⟩ := h.gr i v ⟨trans_sub hv, k⟩; rw [k']; exact OnePoint.coe_ne_infty _
    have cg : ContinuousOn (fun v => value (g i v)) transverse := (N10_8Fin.Wc.value_cont hp).comp ((h.cont i).mono trans_sub) fin
    have ct : IsPreconnected transverse := by
      have : transverse = {z : ℂ | |z.re| < 4 ∧ z.im ∈ Icc 0 1} ∩ {z | z.re = 0} := rfl
      have e1 : transverse = (fun t : ℝ => (⟨0, t⟩ : ℂ)) '' Icc 0 1 := by
        ext v; constructor
        · intro hv; exact ⟨v.im, hv.1.2, Complex.ext hv.2.symm rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨by simp, ht⟩, rfl⟩
      rw [e1]
      refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
      have : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) * I := by funext t; apply Complex.ext <;> simp
      rw [this]; exact Complex.continuous_ofReal.mul continuous_const
    obtain ⟨v, hv, ⟨u, hu, eu⟩⟩ := cross4 (s := s) ht tR MR (isCompact_transverse.image_of_continuousOn cg) (ct.image _ cg)
      ⟨w', hw'.1, by show value (g i w') = _; rw [ew']; rfl⟩ ⟨w, hw, by show value (g i w) = _; rw [ew]; rfl⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        by_cases k : u ∈ rect
        · exact Or.inr (Or.inr (half_im (h.maps i k)))
        · rcases ww'.2 u hu k with rfl | rfl
          · right; left; show value (g i u) = _; rw [ew]; rfl
          · left; show value (g i u) = _; rw [ew']; rfl) c1 c2 c3 c4 fun v hv => (c5 v hv).imp id fun k => k.imp id fun k => k.1
    have eu' : g i u = pt v := by rw [← eu]; exact (N17_2Chart.pt_value (fin u hu)).symm
    rcases c5 v hv with k' | k' | k'
    · rw [k'] at eu'
      exact z0.ne ((h.inj i (trans_sub hu) hz.1 (eu'.trans et.symm)) ▸ hu.2)
    · rw [k'] at eu'
      have hur : u ∉ rect := fun k'' => real_off (s.sign * M) (show pt ((s.sign * M : ℝ) : ℂ) ∈ half from eu' ▸ h.maps i k'')
      rcases ww'.2 u hu hur with rfl | rfl
      · have := rp_inj (ew.symm.trans eu')
        have := congrArg (s.sign * ·) this
        simp only [sgn_sgn] at this; linarith
      · have := rp_inj (ew'.symm.trans eu')
        have := congrArg (s.sign * ·) this
        simp only [sgn_sgn] at this; linarith
    · refine (sW k'.2.2).2 (mem_iUnion.2 ⟨i, u, hu, ?_⟩)
      rw [← h.eq i u (trans_sub hu), eu']
  have r'0 := R0.trans RR'
  have v' : realPt (s.sign * r') ∈ closure Ũ := by rw [← ew']; exact h.vis_lo hU (trans_sub hw'.1) hw'.1.2.le
  have Pw' : f (realPt (s.sign * r')) = P i w' := by rw [← ew', h.eq i w' (trans_sub hw'.1)]
  refine ⟨w', hw', r', r'0, ew', ?_⟩
  rcases see r' r'0 (hŨc v') with (k | k) | k
  · exact absurd (Rm r' ⟨r'0.le, k, v'⟩) (not_le.2 RR')
  · rwa [Pw'] at k
  · rw [Pw'] at k; exact absurd k (disjoint_left.1 (h.offH i) ⟨w', trans_sub hw'.1, rfl⟩)

end Ch

end IGBlueprint.Lib.N11_4Tgd
