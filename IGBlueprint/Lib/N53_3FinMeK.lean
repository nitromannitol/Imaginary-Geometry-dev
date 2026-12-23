import IGBlueprint.Lib.N53_3FinMeJ

/-!
# Node 53.3, `MeasStep`: the first mark is read from the past in the plane

`Sit.far`: at some time before the last change of the component of zero, the boundary is visited except near the driver. `Sit.free`: before this change some
boundary point is not visited. `Sit.full`: after it all are.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_1Fin (ck Phy Zc phy zc_sub zc_open zc_anti phy_closed zero_off)
open IGBlueprint.Lib.N53_2Fin (CCut Cell Contacts Raw Flank Fl lo up Pas imp imp_deck)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig sig_lt)
open IGBlueprint.Lib.N29_5Fin (pk lt lineArc lineArc_mid lineArc_one)

variable {c : ThinCut} {G : HGraph} {Ts : Set Lens} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {L : Lens} {x₀ l₀ h₀ : ℝ} {o : OuterView}
  {U : Window} {f : SphereMap} {s : ℝ}

/-- The boundary value from the impression. -/
theorem val_pole {x : ℝ} (e : imp f s x = pt 1) : f (cpt x) = pole := by
  by_contra h
  unfold imp at e
  rw [ite_eq_right h] at e
  exact N29_5Fin.one_notMem_Diam ((OnePoint.coe_injective e) ▸ N29_5Fin.pk_mem _)

theorem val_exp (hc : N45_1Fin.Chart U s f) {x : ℝ} {w : ℂ} (e : imp f s x = pt (pk w)) : f (cpt x) = pt (Complex.exp w) := by
  have h : f (cpt x) ≠ pole := fun h => by
    unfold imp at e
    rw [ite_eq_left h] at e
    exact N29_5Fin.one_notMem_Diam ((OnePoint.coe_injective e).symm ▸ N29_5Fin.pk_mem _)
  unfold imp at e
  rw [ite_eq_right h] at e
  have h1 := hc.lift_exp (z := (x : ℂ)) (by simp) (by rw [N45_1Fin.cis_eq]; exact h)
  rw [N45_1Fin.cis_eq, N29_5Fin.pk_injective (OnePoint.coe_injective e)] at h1
  exact h1.symm

theorem cpt_per (x : ℝ) (n : ℤ) : cpt (x + n * fullTurn) = cpt x := by
  show pt (cis _) = pt (cis _)
  unfold cis
  congr 1
  rw [show ((x + n * fullTurn : ℝ) : ℂ) * Complex.I = x * Complex.I + n * (2 * π * Complex.I) by push_cast [fullTurn]; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem mem_phy {w : ℂ} {y : ℝ} (h : w ∈ Pas S' (Real.sigmoid y)) : pt (Complex.exp w) ∈ Phy S' y := by
  rw [pas_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact .inr ⟨s, hs, rfl⟩

theorem Pas_mono {x y : ℝ} (h : x ≤ y) : Pas S' (Real.sigmoid x) ⊆ Pas S' (Real.sigmoid y) := by
  rw [pas_iff, pas_iff]; exact image_mono (Iic_subset_Iic.2 h)

/-- **Away from the first mark the boundary is visited early.** -/
theorem Sit.far (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) {ε : ℝ} (hε : 0 < ε) : ∃ y, ck Ts φ ψ q y < ck Ts φ ψ q x₀ ∧
    ∀ x ∈ Icc o.v (o.v + fullTurn), ε ≤ |x - o.w| → o.f (cpt x) ∈ Phy S y := by
  have hE := H.cfg.era
  have hst := H.stop
  obtain ⟨a, σ₁, τ₁, β, t⟩ := turn_of H.cell (⟨hv.2.2.1, hv.2.2.2.1⟩ : N45_1Fin.Chart (dom G c) o.time o.f)
  have hb := view_v H.cell H.con hv t
  have hw := view_w H.cell hv t
  have J := t.jo
  have R := H.cell.raw
  have h01 : c.newEdge .left ≤ c.newEdge .right := H.cell.flank.lt.le
  have hdr : driver c ∈ Icc (c.newEdge .left) (c.newEdge .right) := H.cell.cut.drv
  have hsl := sig_mem l₀
  have hsh := sig_mem h₀
  -- the flank
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (t.bd.cont (driver c) hdr) ε hε
  obtain ⟨t₁, ht₁, k1⟩ := H.late_flank δ0
  -- the lower wall
  obtain ⟨k, -, c2, c3, c4, c5⟩ := t.shD
  obtain ⟨t₂, ht₂, k2⟩ := H.late_shore (W := lo c) (m := l₀) (e := c.newEdge .left) (τ := τ₁) (X := a (c.newEdge .left) + 2 * π) (w := o.w + 2 * π) (k := k)
    R.hA.inj R.memA (fun t ht => by obtain ⟨l', h', R'⟩ := H.feet ht; exact ⟨l', R'.memA⟩) ⟨le_rfl, h01⟩ H.cell.flank.left J.t1.1 c2 c3
    (fun e => by rw [hw, e]) hε
  -- the upper wall
  obtain ⟨k', -, d2, d3, d4, d5⟩ := t.shU
  obtain ⟨t₃, ht₃, k3⟩ := H.late_shore (W := up c) (m := h₀) (e := c.newEdge .right) (τ := σ₁) (X := a (c.newEdge .right)) (w := o.w) (k := k')
    R.hP.inj R.memP (fun t ht => by obtain ⟨l', h', R'⟩ := H.feet ht; exact ⟨h', R'.memP⟩) ⟨h01, le_rfl⟩ H.cell.flank.right J.s1.1 d2 d3
    (fun e => by rw [hw, e]) hε
  set T := max t₁ (max t₂ t₃) with hT
  have hT0 : T ∈ Ioo 0 c.stop := ⟨lt_max_of_lt_left ht₁.1, max_lt ht₁.2 (max_lt ht₂.2 ht₃.2)⟩
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT0.1.le, hT0.2.le.trans hst.2.le⟩
  have hmm : ∀ {t}, 0 < t → t ≤ T → Pas S' (Real.sigmoid (ψ L t)) ⊆ Pas S' (Real.sigmoid (ψ L T)) := fun h0 h =>
    Pas_mono ((hE.two.mono L H.mem).monotoneOn ⟨h0.le, h.trans hTI.2⟩ hTI h)
  obtain ⟨y, hy⟩ := hE.toTwo.ck_surj (ψ L T)
  refine ⟨y, by rw [hy, H.now]; exact hE.two.mono L H.mem hTI (Ioo_subset_Icc_self hst) hT0.2, fun x hx hd => ?_⟩
  have key : o.f (cpt x) = pole ∨ ∃ w ∈ Pas S' (Real.sigmoid (ψ L T)), o.f (cpt x) = pt (Complex.exp w) := by
    rcases le_or_gt x (a (c.newEdge .left)) with h1 | h1
    · obtain ⟨r, hr, e⟩ := intermediate_value_Icc' J.t1.1 c2 (show x + 2 * π ∈ Icc (k τ₁) (k (Real.sigmoid l₀)) from by
        rw [c3, c4, ← hb]; exact ⟨by rw [ft_eq]; linarith [hx.1], by linarith⟩)
      have hx' : cpt x = cpt (x + 2 * π) := by have := cpt_per x 1; rw [Int.cast_one, one_mul, ft_eq] at this; exact this.symm
      have h3 := c5 r hr
      rw [e] at h3
      rw [hx']
      rcases (hr.2.trans J.t1.2).eq_or_lt with h2 | h2
      · exact .inl (val_pole (by rw [h3, h2, lineArc_one]))
      · have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hsl.1.trans_le hr.1, h2⟩
        rw [lineArc_mid hr1] at h3
        refine .inr ⟨_, hmm ht₂.1 (le_max_of_le_right (le_max_left _ _)) (k2 r hr h2 (by rw [e]; rwa [add_sub_add_right_eq_sub])), ?_⟩
        rw [val_exp t.ch h3]; exact congrArg pt (N53_1Fin.exp_deck' _ _)
    rcases le_or_gt x (a (c.newEdge .right)) with h2 | h2
    · obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc h01 t.bd.cont ⟨h1.le, h2⟩
      refine .inr ⟨_, hmm ht₁.1 (le_max_left _ _) (k1 r hr (not_lt.1 fun hlt => ?_)), val_exp t.ch (t.bd.val r hr)⟩
      have h3 := hδ hr (by rw [Real.dist_eq]; exact hlt)
      rw [Real.dist_eq, ← hw] at h3
      exact absurd h3 (not_lt.2 hd)
    · obtain ⟨r, hr, e⟩ := intermediate_value_Icc J.s1.1 d2 (show x ∈ Icc (k' (Real.sigmoid h₀)) (k' σ₁) from by
        rw [d3, d4, ← hb]; exact ⟨h2.le, hx.2⟩)
      have h3 := d5 r hr
      rw [e] at h3
      rcases (hr.2.trans J.s1.2).eq_or_lt with h4 | h4
      · exact .inl (val_pole (by rw [h3, h4, lineArc_one]))
      · have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hsh.1.trans_le hr.1, h4⟩
        rw [lineArc_mid hr1] at h3
        exact .inr ⟨_, hmm ht₃.1 (le_max_of_le_right (le_max_right _ _)) (k3 r hr h4 (by rw [e]; exact hd)), val_exp t.ch h3⟩
  refine hE.phy_le y ?_
  rw [hy]
  rcases key with h | ⟨w, hw, h⟩
  · rw [h]; exact .inl rfl
  · rw [h]; exact mem_phy hw

/-- **After the last change of the component of zero the whole boundary is visited.** -/
theorem Sit.full (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) {y : ℝ} (hy : ck Ts φ ψ q x₀ ≤ ck Ts φ ψ q y) (x : ℝ) : o.f (cpt x) ∈ Phy S y := by
  have hE := H.cfg.era
  have hc : N45_1Fin.Chart (dom G c) o.time o.f := ⟨hv.2.2.1, hv.2.2.2.1⟩
  obtain ⟨a, σ₁, τ₁, β, t⟩ := turn_of H.cell hc
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : (0 : ℝ) < 2 * π) x (β - 2 * π)
  rw [zsmul_eq_mul, sub_add_cancel, ← ft_eq] at hn
  have h1 := seen_turn H.cell t ⟨hn.1, hn.2.le⟩
  rw [← cpt_per x n]
  refine hE.phy_le y ?_
  have h2 : ψ L c.stop ≤ ck Ts φ ψ q y := H.now ▸ hy
  rcases H.cell.sub _ h1 with e | e | ⟨w, e⟩
  · exact absurd (e ▸ h1) H.cell.neg
  · rw [val_pole e]; exact .inl rfl
  · rw [e, H.cell.trc] at h1
    rw [val_exp hc e]; exact mem_phy (Pas_mono h2 h1)

/-- **Before it some boundary point is not visited.** -/
theorem Sit.free (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) {y : ℝ} (hy : ck Ts φ ψ q y < ck Ts φ ψ q x₀) :
    ∃ x ∈ Ioo o.v (o.v + fullTurn), o.f (cpt x) ∉ Phy S y := by
  have hE := H.cfg.era
  have hπ := Real.pi_pos
  have hc : N45_1Fin.Chart (dom G c) o.time o.f := ⟨hv.2.2.1, hv.2.2.2.1⟩
  have hyx : y < x₀ := hE.toTwo.ck_mono.reflect_lt hy
  set Z := Zc (Phy S y) with hZ
  set V := Zc (Phy S x₀) with hV
  have cy := phy_closed hE.one y
  have oV : IsOpen V := zc_open (phy_closed hE.one x₀)
  have oZ : IsOpen Z := zc_open cy
  have hne : V ≠ Z := by
    rw [hV, hZ, hE.zc_eq, hE.zc_eq]; exact (hE.zc_strict hy).symm
  have hVZ : V ⊆ Z := zc_anti (insert_subset_insert (image_mono (Iic_subset_Iic.2 hyx.le))) (zero_off S x₀)
  have h0 : pt 0 ∈ V := mem_connectedComponentIn (F := (Phy S x₀)ᶜ) (zero_off S x₀)
  -- a boundary point of `V` in `Z`
  obtain ⟨w, hwZ, hw1, hw2⟩ : ∃ w ∈ Z, w ∈ closure V ∧ w ∉ V := by
    by_contra hn
    push Not at hn
    refine hne (hVZ.antisymm ?_)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union oV isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun w hw => ?_) ⟨_, hVZ h0, h0⟩
    by_cases h : w ∈ closure V
    · exact .inl (hn w hw h)
    · exact .inr h
  -- it is a value on the circle
  have him : closure V ⊆ o.f '' (pt '' closedBall 0 1) := by
    have h1 : pt '' closedBall (0 : ℂ) 1 ⊆ closure disc := by
      rintro _ ⟨w, hw, rfl⟩
      exact N45_1Fin.pt_mem_cl (N45_1Fin.mem_cl_D.2 (mem_closedBall_zero_iff.1 hw))
    refine closure_minimal (fun w hw => ?_) (((isCompact_closedBall 0 1).image OnePoint.continuous_coe).image_of_continuousOn (hc.cont.mono h1)).isClosed
    rw [hV, H.past] at hw
    obtain ⟨u, hu, e⟩ := hc.norm.1.2.2.1.surjOn hw
    exact ⟨u, image_mono ball_subset_closedBall hu, e⟩
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := him hw1
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, ζ = cis x := by
    have h2 : ‖ζ‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun h => hw2 ?_)
      rw [← e, hV, H.past]
      exact hc.norm.1.2.2.1.mapsTo ⟨ζ, mem_ball_zero_iff.2 h, rfl⟩
    exact ⟨ζ.arg, by have := Complex.norm_mul_exp_arg_mul_I ζ; rw [h2, Complex.ofReal_one, one_mul] at this; exact this.symm⟩
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : (0 : ℝ) < 2 * π) x o.v
  rw [zsmul_eq_mul, ← ft_eq] at hn
  -- a neighbour inside the turn
  have hO : IsOpen {x : ℝ | o.f (cpt x) ∈ Z} := oZ.preimage (N53_2Fin.f_cont hc)
  have hm : x + n * fullTurn ∈ {x : ℝ | o.f (cpt x) ∈ Z} := by
    show o.f (cpt _) ∈ Z
    rw [cpt_per]; exact (show o.f (pt (cis x)) = w from e) ▸ hwZ
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 hO _ hm
  set r := min (ρ / 2) ((o.v + fullTurn - (x + n * fullTurn)) / 2) with hr
  have r0 : 0 < r := lt_min (by linarith) (by linarith [hn.2])
  refine ⟨x + n * fullTurn + r, ⟨by linarith [hn.1], ?_⟩, fun h => zc_sub _ (hρ (?_ : x + n * fullTurn + r ∈ _)) h⟩
  · have := min_le_right (ρ / 2) ((o.v + fullTurn - (x + n * fullTurn)) / 2); linarith [hn.2]
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos r0]; linarith [min_le_left (ρ / 2) ((o.v + fullTurn - (x + n * fullTurn)) / 2)]

end IGBlueprint.Lib.N53_3Fin.Me
