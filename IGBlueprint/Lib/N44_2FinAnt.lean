import IGBlueprint.Lib.N44_2FinCas

/-!
# Node 44.2, step `EdgeStep`: the value on the first arc, in all cases

`ArmGeo.west`: the hypotheses on the order of the landing points of `west_main` hold in the three cases: the first arc lands on its own
side, or on the other side at a point of negative, or of large, cumulative. In the last case the arcs are moved by `antiExchange`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Rst IGBlueprint.Lib.N43_5Fin
open QuantumZipper (Hbar)

/-! ### The anti-conformal exchange -/

/-- The chart moved by the exchange. -/
def anti (F : ℂ → ℂ) (w : ℂ) : ℂ := (star (F (-star w)))⁻¹

theorem anti_pt {w : ℂ} (hw : w ≠ 0) : antiExchange (pt w) = pt (star w)⁻¹ := by
  show mirror (exchange (pt w)) = _
  rw [N6_3.exchange_pt hw, N1_1.mirror_pt]
  congr 1
  rw [star_neg, neg_neg, star_inv₀]

theorem star_ne {w : ℂ} (hw : w ≠ 0) : star w ≠ 0 := star_ne_zero.2 hw

theorem nstar_H {w : ℂ} (h : w ∈ H) : -star w ∈ H := by
  have h1 : 0 < w.im := h
  show 0 < (-star w).im
  simpa using h1

theorem ne_H {w : ℂ} (h : w ∈ H) : w ≠ 0 := by
  rintro rfl
  have h1 : 0 < (0 : ℂ).im := h
  simp at h1

theorem inv_H {w : ℂ} (h : w ∈ H) : (star w)⁻¹ ∈ H := by
  have h1 : 0 < w.im := h
  show 0 < ((star w)⁻¹).im
  rw [Complex.inv_im]
  have h2 : (star w).im = -w.im := by simp
  rw [h2, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 (star_ne (ne_H h)))

theorem tendsto_nstar (y : ℝ) : Tendsto (fun w : ℂ => -star w) (𝓝[H] ((-y : ℝ) : ℂ)) (𝓝[H] (y : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using nstar_H hw⟩
  have h1 : Continuous fun w : ℂ => -star w := by fun_prop
  have h2 := (h1.tendsto ((-y : ℝ) : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
  have h3 : -star ((-y : ℝ) : ℂ) = (y : ℂ) := by rw [show star ((-y : ℝ) : ℂ) = _ from Complex.conj_ofReal _]; push_cast; ring
  rwa [h3] at h2

theorem tendsto_anti {F : ℂ → ℂ} {y : ℝ} {q : ℂ} (h : Tendsto F (𝓝[H] (y : ℂ)) (𝓝 q)) (hq : q ≠ 0) :
    Tendsto (anti F) (𝓝[H] ((-y : ℝ) : ℂ)) (𝓝 (star q)⁻¹) :=
  (((continuous_star.tendsto q).comp (h.comp (tendsto_nstar y))).inv₀ (star_ne hq))

theorem diff_anti {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H) (h0 : ∀ w ∈ H, F w ≠ 0) : DifferentiableOn ℂ (anti F) H := by
  intro w hw
  have h1 : DifferentiableAt ℂ (fun v => F (-v)) (star w) := by
    have h2 : DifferentiableAt ℂ F (-star w) := hF.differentiableAt (N1_1.isOpen_H.mem_nhds (nstar_H hw))
    exact h2.comp _ differentiableAt_id.neg
  have h3 : DifferentiableAt ℂ (fun v => star (F (-star v))) w := by
    have := h1.star_star
    rw [star_star] at this
    exact this
  exact (h3.inv (star_ne (h0 _ (nstar_H hw)))).differentiableWithinAt

/-! ### The value -/

/-- A chart of a part of the complement of the two arms, which touches the arc `c` at `u` and the real line at `v`. -/
structure View (L R c : Curve) (F : ℂ → ℂ) (u v : ℝ) (b : ℂ) (e : ℝ) : Prop where
  diff : DifferentiableOn ℂ F H
  inj : InjOn F H
  maps : MapsTo F H (off2 L R)
  uv : u < v
  nearu : ∀ᶠ y : ℝ in 𝓝 u, ∃ q ∈ c.finiteTrace, 0 < q.im ∧ Tendsto F (𝓝[H] (y : ℂ)) (𝓝 q)
  limu : Tendsto F (𝓝[H] (u : ℂ)) (𝓝 b)
  memb : b ∈ c.finiteTrace
  pos : 0 < b.im
  nearv : ∀ᶠ y : ℝ in 𝓝 v, ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∉ L.finiteTrace ∧ Tendsto F (𝓝[H] (y : ℂ)) (𝓝 (r : ℂ))
  limv : Tendsto F (𝓝[H] (v : ℂ)) (𝓝 (e : ℂ))
  offL : (e : ℂ) ∉ L.finiteTrace
  offR : (e : ℂ) ∉ R.finiteTrace

variable {a : ArmInput} {m : ℂ → ℝ} {F : ℂ → ℂ} {u v e : ℝ} {b : ℂ} {L R c : Curve} {p p' : ℝ}

theorem View.touch (h : View L R c F u v b e) (hc : c.trace ⊆ L.trace) {x : ℝ} (hx : c.finish = realPt x) : Touch c x F u v b e := by
  have hne : ∀ r : ℝ, (r : ℂ) ∉ L.finiteTrace → r ≠ x := fun r h1 h2 => h1 (hc (by rw [h2, show pt (x : ℂ) = _ from hx.symm]; exact finish_mem c))
  exact ⟨⟨h.diff, h.inj, fun w hw => ⟨(h.maps hw).1, fun h' => (h.maps hw).2 (.inl (hc h'))⟩⟩, h.uv.ne, h.nearu, h.limu, h.memb, h.pos,
    h.nearv.mono fun y ⟨r, _, h2, h3⟩ => ⟨r, hne r h2, h3⟩, h.limv, hne e h.offL⟩

theorem pt_anti {c c' : Curve} (h : ∀ q, q ∈ c'.trace ↔ antiExchange q ∈ c.trace) {q : ℂ} (hq : q ≠ 0) :
    (star q)⁻¹ ∈ c'.finiteTrace ↔ q ∈ c.finiteTrace := by
  show pt (star q)⁻¹ ∈ c'.trace ↔ pt q ∈ c.trace
  rw [h, anti_pt (inv_ne_zero (star_ne hq)), star_inv₀, star_star, inv_inv]

theorem im_anti {q : ℂ} (h : 0 < q.im) : 0 < ((star q)⁻¹).im := inv_H (w := q) h

theorem real_anti (r : ℝ) : (star (r : ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) := by
  rw [show star (r : ℂ) = _ from Complex.conj_ofReal r, Complex.ofReal_inv]

/-- The moved view. -/
theorem View.touch_anti (h : View L R c F u v b e) (hc : c.trace ⊆ L.trace) {x : ℝ} (hx : c.finish = realPt x) {c' : Curve} (he : e ≠ 0)
    (hc' : ∀ q, q ∈ c'.trace ↔ antiExchange q ∈ c.trace) : Touch c' x⁻¹ (anti F) (-u) (-v) (star b)⁻¹ e⁻¹ := by
  have hne : ∀ r : ℝ, (r : ℂ) ∉ L.finiteTrace → r ≠ x := fun r h1 h2 => h1 (hc (by rw [h2, show pt (x : ℂ) = _ from hx.symm]; exact finish_mem c))
  have hF : ∀ w ∈ H, F w ∈ H := fun w hw => (h.maps hw).1
  have hp : ∀ q : ℂ, 0 < q.im → q ≠ 0 := fun q h1 => ne_H h1
  have hnb : ∀ (y₀ : ℝ) {P : ℝ → Prop}, (∀ᶠ y in 𝓝 y₀, P y) → ∀ᶠ y in 𝓝 (-y₀), P (-y) := fun y₀ P h1 => by
    have h2 : Tendsto (fun y : ℝ => -y) (𝓝 (-y₀)) (𝓝 y₀) := by
      have := (continuous_neg (G := ℝ)).tendsto (-y₀); rwa [neg_neg] at this
    exact h2.eventually h1
  refine ⟨⟨diff_anti h.diff fun w hw => ne_H (hF w hw), fun w hw w' hw' e1 => ?_, fun w hw => ⟨inv_H (hF _ (nstar_H hw)), fun h' => ?_⟩⟩,
    fun e1 => h.uv.ne (neg_injective e1), ?_, tendsto_anti h.limu (hp b h.pos), (pt_anti hc' (hp b h.pos)).2 h.memb, im_anti h.pos, ?_, ?_, fun e1 => ?_⟩
  · have h1 := star_injective (inv_injective e1)
    exact star_injective (neg_injective (h.inj (nstar_H hw) (nstar_H hw') h1))
  · exact (h.maps (nstar_H hw)).2 (.inl (hc ((pt_anti hc' (ne_H (hF _ (nstar_H hw)))).1 h')))
  · filter_upwards [hnb u h.nearu] with y ⟨q, h1, h2, h3⟩
    refine ⟨(star q)⁻¹, (pt_anti hc' (hp q h2)).2 h1, im_anti h2, ?_⟩
    have := tendsto_anti h3 (hp q h2)
    rwa [neg_neg] at this
  · filter_upwards [hnb v h.nearv] with y ⟨r, h1, h2, h3⟩
    refine ⟨r⁻¹, fun e1 => hne r h2 (inv_injective e1), ?_⟩
    have := tendsto_anti h3 (by exact_mod_cast h1)
    rwa [neg_neg, real_anti] at this
  · have := tendsto_anti h.limv (by exact_mod_cast he)
    rwa [real_anti] at this
  · exact hne e h.offL (inv_injective e1)

/-- The first arc is a part of the arm. -/
theorem ArmGeo.first_sub (G : ArmGeo a L R p p') : a.first.trace ⊆ L.trace := by
  rcases G.reg.side .left with h1 | h1
  · rw [G.path, Reg.arm_right h1]; exact subset_rfl
  · have hj : (a.initial .left).finish = (((launch flip a .left).slit.tail (launch flip a .left)).map (restore flip a .left)).start := by
      obtain ⟨r', τ', hLa⟩ := exists_launch (a := a) G.reg.ends.1.1 G.rays .left
      obtain ⟨-, hS, -⟩ := G.second (G.reg.launch_wrong hLa G.rays h1)
      rw [hLa.sym.start, hS.start, ← hLa.sym.finish, hLa.first]
    rw [G.path, Reg.arm_wrong h1, N7_3Fin.trace_join hj]
    exact subset_union_left

/-- **The value on the first arc of the left arm.** -/
theorem ArmGeo.west (G : ArmGeo a L R p p') (hr : Run a.z (a.incoming .left) a.first a.x) (hP : Post a.k a.b a.z (a.incoming .left) a.first m)
    (h : View L R a.first F u v b e) (hb : b ≠ a.z) (he : e < p ∨ p' < e) {Θ : ℂ → ℝ} (hΘ : Lift H F Θ)
    (hl : Tendsto Θ (𝓝[H] (v : ℂ)) (𝓝 (2 * sg e))) : Tendsto (fun w => m (F w) - chi a.k * Θ w) (𝓝[H] (u : ℂ)) (𝓝 (lam a.K)) := by
  have hp := G.pneg
  have hp' := G.ppos
  have hfin : a.first.finish = realPt a.x := G.reg.real .left
  have h0 : e ≠ 0 := by rcases he with h | h <;> [exact (h.trans hp).ne; exact (hp'.trans h).ne']
  have hRc : R.trace ⊆ closure half \ {pole} := fun q hq => ⟨(arcs_right G.arcs hq).1, (arcs_right G.arcs hq).2.1⟩
  have main : a.first.trace ⊆ L.trace → ∀ {j : ℤ}, (psg a).terminalIndex a.x j →
      ((j = 1 ∧ a.x < p' ∧ (e < a.x ∧ e < 0 ∨ p' < e)) ∨ (j = 0 ∧ p' < e ∧ e < a.x)) →
        Tendsto (fun w => m (F w) - chi a.k * Θ w) (𝓝[H] (u : ℂ)) (𝓝 (lam a.K)) := fun hs j hj hc =>
    west_main G.reg hr hP hRc G.arcs.startR G.footR (fun w h1 h2 => by
      have h3 : pt w ∈ L.trace ∩ R.trace := ⟨hs h2, h1⟩
      rw [G.arcs.meet] at h3; exact OnePoint.coe_injective h3) (h.touch hs hfin) h.uv hb
      (fun w hw h1 => (h.maps hw).2 (.inr h1)) h.offR hΘ hl hj hp' hc
  have hx0 : a.x ≠ 0 := G.reg.ne .left
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · obtain ⟨h1, h2⟩ := G.own hx
    refine main (h1 ▸ subset_rfl) (index_own G.reg hx) (.inl ⟨rfl, hx.trans hp', ?_⟩)
    exact he.imp (fun h3 => ⟨h2 ▸ h3, h3.trans hp⟩) id
  have hside := G.reg.sides .left (by show 0 < (1 : ℝ) * a.x; linarith)
  change a.w.cum .right |a.x| < 0 ∨ crit a.K < a.w.cum .right |a.x| at hside
  rw [abs_of_pos hx] at hside
  by_cases hL : Lg a .left
  · -- large cumulative
    have hρ : restore flip a .left = antiExchange := restore_pos hL
    obtain ⟨b', Φ, τ, op, sd, ot, s, T, -, e0, e1, e2, e3, e4, e5, hA, P, hO, hT, hT', hbx, hrp⟩ :=
      G.frame hx hρ (r := fun y => y⁻¹) fun y hy => sym_anti.real y hy
    have hs := G.first_sub
    have hTa : Touch b'.first b'.x (anti F) (-u) (-v) (star b)⁻¹ e⁻¹ := by rw [e4]; exact h.touch_anti hs hfin h0 e3
    obtain ⟨u', hu', v', k1, k2, hAt⟩ := hTa.exists_at P hA
    have hJ : ∀ q : ℂ, q ≠ 0 → ((star q)⁻¹ ∈ (R.map antiExchange).finiteTrace ↔ q ∈ R.finiteTrace) := fun q hq =>
      pt_anti (fun y => by rw [sym_anti.trace]; exact ⟨fun ⟨x, hx, h1⟩ => by rw [← h1, sym_anti.invol]; exact hx, fun h1 => ⟨_, h1, sym_anti.invol y⟩⟩) hq
    have hbz : (star b)⁻¹ ≠ b'.z := fun h1 => hb (by
      have h2 : pt (star b)⁻¹ = antiExchange (pt a.z) := by rw [h1]; exact e5
      rw [anti_pt (ne_H G.reg.up)] at h2
      exact star_injective (inv_injective (OnePoint.coe_injective h2)))
    have hmem : (star b)⁻¹ ∈ b'.first.finiteTrace := hTa.memb
    obtain ⟨N, hN, hNv⟩ := hTa.reach P k1 k2 hAt (J := (R.map antiExchange).finiteTrace)
      (fun w hw h1 => (h.maps (nstar_H hw)).2 (.inr ((hJ _ (ne_H (h.maps (nstar_H hw)).1)).1 h1)))
      (fun h1 => hbz (hO.meet _ h1 hmem)) (fun h1 => h.offR ((hJ _ (by exact_mod_cast h0)).1 (by rw [real_anti]; exact h1)))
    have hTN : ∀ y ∈ T, y ∉ N := fun y hy hy' => by
      obtain ⟨h1, h2⟩ := hT' y hy
      rcases hNv y hy' with h3 | h3 | ⟨w, hw, h3⟩
      · have h4 := h2 (by rw [h3]; exact hmem)
        rw [h4] at h3
        have h5 := hTa.pos
        rw [← h3] at h5; simp at h5
      · rw [h3, ← real_anti, anti_pt (inv_ne_zero (star_ne (by exact_mod_cast h0))), star_inv₀, star_star, inv_inv] at h1
        exact h.offL h1
      · have h4 := ne_H (h.maps (nstar_H hw)).1
        rw [h3, show anti F w = (star (F (-star w)))⁻¹ from rfl, anti_pt (inv_ne_zero (star_ne h4)), star_inv₀, star_star, inv_inv] at h1
        exact (h.maps (nstar_H hw)).2 (.inl h1)
    obtain ⟨-, h1, h2⟩ := side_two P hA hO hN hT hTN (hrp.trans (inv_pos.2 hp')) hu'
    have hsd : u' ≠ sd := fun h3 => by rw [h3, P.atS] at k1; exact hbz k1.symm
    have h3 : b'.x < e⁻¹ ∧ e⁻¹ < p'⁻¹ := by
      refine h2 (lt_of_le_of_ne (not_lt.1 fun h3 => ?_) hsd.symm)
      rcases he with h4 | h4
      · have h5 : p⁻¹ < e⁻¹ := (inv_lt_inv_of_neg hp (h4.trans hp)).2 h4
        have h6 : e⁻¹ < 0 := inv_lt_zero.2 (h4.trans hp)
        rcases h1 h3 with h7 | h7 <;> linarith [inv_pos.2 hp']
      · have h5 : e⁻¹ < p'⁻¹ := (inv_lt_inv₀ (hp'.trans h4) hp').2 h4
        have h6 : 0 < e⁻¹ := inv_pos.2 (hp'.trans h4)
        rcases h1 h3 with h7 | h7 <;> linarith
    have he0 : 0 < e := inv_pos.1 (hbx.trans h3.1)
    rw [e4] at h3
    refine main hs (index_big G.reg hx hL) (.inr ⟨rfl, (inv_lt_inv₀ he0 hp').1 h3.2, (inv_lt_inv₀ hx he0).1 h3.1⟩)
  · -- negative cumulative
    have hneg : a.w.cum .right a.x < 0 := hside.resolve_right hL
    have hρ : restore flip a .left = id := restore_neg hL
    obtain ⟨b', Φ, τ, op, sd, ot, s, T, h1, e0, e1, e2, e3, e4, e5, hA, P, hO, hT, hT', hbx, hrp⟩ :=
      G.frame hx hρ (r := fun y => y) fun y hy => rfl
    have h2 := stage_lt P hA hO hT (hp.trans hp')
    rw [e4] at h2
    have hs := G.first_sub
    refine main hs (index_neg G.reg hx hneg) (.inl ⟨rfl, h2, ?_⟩)
    exact he.imp (fun h3 => ⟨h3.trans (hp.trans hx), h3.trans hp⟩) id

end IGBlueprint.Lib.N44_2Fin
