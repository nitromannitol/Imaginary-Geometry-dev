import IGBlueprint.Lib.N69_2FinBnkGrf
import IGBlueprint.Lib.N69_2FinStaGrm
import IGBlueprint.Lib.N69_2FinResB

/-!
# Node 69.2, `GoStep`: two samples at a common tip in two planes

`wall_mov`: a real conformal map `M` near `0` keeps the wall. **`rigid_mov`**: a sample in the coordinate `0` and a sample in a chart with the tip `M 0`, whose fields are the same through `M`,
have paths which start with a common piece (`rigid_tips` for two planes). `agree_co`: a common start as common outgoing paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N59_1Fin (Tip zone zone_open zone_zero zone_symm zone_up ray_of real_mem real_of H_sub upWin part_param arc_simple)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open QuantumZipper (Hbar)

variable {k ρ r' : ℝ} {M : ℂ → ℂ} {η : ℂ → ℝ} {σ : Side} {T' : Set ℂ} {fB : ℂ → ℂ} {θB : ℂ → ℝ} {gA gB : HField} {C : Set Sample} {w₁ w₂ : Word} {c₁ c₂ : Curve}
  {F₁ F₂ F : SphereMap}

/-- **The map keeps the wall.** -/
theorem wall_mov (hM : Mov M η 0 ρ) {z : ℂ} (hz : z ∈ ball ((0 : ℝ) : ℂ) ρ) : z ∈ wall σ 0 ↔ M z ∈ wall σ (M ((0 : ℝ) : ℂ)).re := by
  have h0 : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ := mem_ball_self (pos_of_mem_ball hz)
  have him : (M z).im = 0 → z.im = 0 := fun h => by
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · exact absurd (hM.low hz (show 0 ≤ (M z).im from h.ge)) (not_le.2 h1)
    · exact h1
    · have : 0 < (M z).im := hM.up z hz h1
      exact absurd h this.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have e := real_of h1
    rw [e] at hz ⊢
    refine ⟨hM.real _ hz, not_lt.1 fun h3 => ?_⟩
    rcases h2.eq_or_lt with h4 | h4
    · have h5 : z.re = 0 := by have := mul_left_cancel₀ (N7_3Fin.sign_ne σ) (h4.trans (mul_zero _).symm); linarith
      rw [h5, sub_self, mul_zero] at h3; exact lt_irrefl _ h3
    · have := hM.side (σ := σ) h0 hz (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    have h1 := him h1
    have e := real_of h1
    rw [e] at hz h2
    refine ⟨h1, not_lt.1 fun h3 => ?_⟩
    exact absurd h2 (not_le.2 (hM.side (σ := σ) hz h0 h3))

/-- **Two samples at a common tip in two planes.** -/
theorem rigid_mov (hk : 0 < k) (hR : Rigid k C) (hC : ∀ p ∈ C, Reads k p.1 p.2.2) (hρ : 0 < ρ) (hM : Mov M η 0 ρ) (tB : Tip r' σ T' (M ((0 : ℝ) : ℂ)).re fB θB)
    (hT : ∀ z ∈ ball ((0 : ℝ) : ℂ) ρ, z ∈ wall σ 0 ↔ M z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ → 0 < σ.sign * ((M v).re - r')) (hg : Seen k M η 0 ρ gA gB)
    (h₁ : (w₁, (c₁, gA)) ∈ C) (h₂ : (w₂, (c₂, coordField hWin fB θB (chi k) gB)) ∈ C) (hc0 : c₁.start = pt 0) (hs₁ : c₁.trace ⊆ closure half) (hs₂ : c₂.trace ⊆ closure half)
    (hc₁ : ContinuousOn F₁ (closure half)) (hc₂ : ContinuousOn F₂ (closure half))
    (he : ∀ z ∈ ball ((0 : ℝ) : ℂ) ρ, z ∈ Hbar → ∀ w ∈ Hbar, fB w = M z → F₁ (pt z) = F₂ (pt w))
    (hi : ∀ z ∈ ball ((0 : ℝ) : ℂ) ρ, z ∈ Hbar → F₁ (pt z) = F₁ (pt 0) → z = 0) : (c₁.map F₁).initialAgreement (c₂.map F₂) := by
  have hid := N28_2P2.plate_id
  have h0 : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ := mem_ball_self hρ
  have tA : Tip (-σ.sign) σ (wall σ 0) 0 (fun z => z) (fun _ => 0) :=
    { plate := hid
      closed := wall_closed σ 0
      disj := fun z hz h => absurd h.1 (show 0 < z.im from hz).ne'
      tip := Complex.ofReal_zero.symm
      mem := ⟨by simp, by simp⟩
      bd := fun s x hx => by
        by_cases h : σ.sign * (x - 0) ≤ 0
        · exact Or.inl ⟨by simp, by simpa using h⟩
        · refine Or.inr ⟨by simp, ?_⟩
          have hx : 0 < s.sign * x := hx
          rw [not_le, sub_zero] at h
          obtain rfl : s = σ := N59_1Fin.side_unique hx h
          rw [Complex.ofReal_re]
          cases s <;> simp only [Side.sign] at hx ⊢ <;> linarith
      flat := fun x _ _ => tendsto_const_nhds
      side := by cases σ <;> simp [Side.sign]
      free := fun x hx h => by
        have hx : 0 < σ.sign * x := hx
        have := h.2
        rw [Complex.ofReal_re, sub_zero] at this
        exact absurd hx (not_lt.2 this) }
  have hO := mov_over hM tA tB h0 hT
  have hL := hM.loc (ρ := ρ) tA.plate
  have hP := mov_crs hM tA tB h0 hT hr
  have hl := loc_lift hL tB.plate hO
  set P := N59_1Fin.trans (M ∘ fun z => z) fB with hPd
  set U := zone (fun z : ℂ => z) 0 ρ with hU
  have hUo : IsOpen U := zone_open tA.plate
  have h0U : (0 : ℂ) ∈ U := zone_zero (by rw [← Complex.ofReal_zero]; exact h0)
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto (fun z => η z + 0 - θB (P z)) (𝓝[H] (w : ℂ)) (𝓝 0) := by
    intro V hV h0V
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hV.inter hUo) 0 ⟨h0V, h0U⟩
    have hs0 : 0 < δ / 2 := by positivity
    obtain ⟨hwV, hwU⟩ := hb (show ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ ball 0 δ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    exact ⟨_, hwV, mov_flat hM tA tB h0 hT hr (ray_of σ hs0) hwU⟩
  have hf := mov_field hM tA.plate tB.plate hO hg
  rw [self_coord] at hf
  have hW := N67_1Fin.opening_cross hk hUo h0U hP.diff hP.zero (Complex.pos_iff.1 hP.pos).1 hP.symm (fun z hz => zone_symm hz) hP.up hP.inj hl hG (hC _ h₁) (hC _ h₂) hf
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hUo 0 h0U
  have hb' : ball ((0 : ℝ) : ℂ) δ ⊆ U := by rwa [Complex.ofReal_zero]
  have hcp : points (hCap δ) = ball ((0 : ℝ) : ℂ) δ ∩ H := cap_ball δ
  have hsub : points (hCap δ) ⊆ U ∩ H := by rw [hcp]; exact inter_subset_inter_left _ hb'
  have hle : hCap δ ≤ upWin hUo := fun z hz => hsub hz
  have hre : ∀ x : ℝ, (x : ℂ) ∈ U → (P x).im = 0 := fun x hx => loc_real hL tB.plate hO hx
  obtain ⟨t, ht, s, s0, sc, sm, sI, hrun, hne⟩ := germ_go hR hC h₁ h₂ hW hδ (P := P)
    ⟨hP.diff.mono fun z hz => hb' hz.2, hP.diff.continuousOn.mono fun z hz => hb' hz.2, fun z hz h => by rw [real_of h] at hz ⊢; exact hre _ (hb' hz),
      fun z hz => hP.up z (hb' hz.2) hz.1, hP.inj.mono fun z hz => hb' hz.2⟩ hP.zero (α := fun z => η z + 0 - θB (P z)) (e := 0)
    ⟨hl.1.mono hsub, fun z hz => hl.2 z (hsub hz)⟩ (by
      have h1 := congrArg (restrictField (hCap δ)) hf
      rw [N21_2.restrictField_trans hle (fun z hz => hz.2)] at h1
      rw [N25_2Pin.shift_zero, h1]
      exact N21_2.restrictField_pullAdd (U := hWin) hle (hP.diff.mono fun z (hz : z ∈ U ∩ H) => hz.1) (hP.inj.mono fun z (hz : z ∈ U ∩ H) => hz.1)
        (fun z hz => hP.up z hz.1 hz.2) (continuousOn_const.mul hl.1) _)
  have hin : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < δ → z ∈ U ∧ z ∈ ball ((0 : ℝ) : ℂ) ρ := fun z h1 h2 => by
    have h3 : z ∈ U := hb (mem_ball_zero_iff.2 h2)
    exact ⟨h3, zone_up h3 h1⟩
  refine agree_clock (hc₁.mono hs₁) (hc₂.mono hs₂) ht s0 sc sm sI (fun v hv => ?_) fun h => ?_
  · obtain ⟨z, h1, h2, h3, h4⟩ := hrun v hv
    obtain ⟨h5, h6⟩ := hin z h1 h2
    rw [h3, h4]
    exact he z h6 h1 _ (hP.bar z h5 h1) (hP.eq z h5 h1)
  · obtain ⟨z, h1, h2, h3, -⟩ := hrun t ⟨ht.1.le, le_rfl⟩
    rw [h3, show c₁.run 0 = pt 0 from hc0] at h
    exact hne (by rw [h3, hi z (hin z h1 h2).2 h1 h])

/-! ### Common starts -/

theorem agree_symm {X Y : Curve} (h : X.initialAgreement Y) : Y.initialAgreement X := by
  obtain ⟨b, h1, h2, h3⟩ := h; exact ⟨b, h1, h3, h2⟩

theorem agree_trans {X Y Z : Curve} (h : X.initialAgreement Y) (h' : Y.initialAgreement Z) : X.initialAgreement Z := by
  obtain ⟨b, h1, h2, h3⟩ := h
  exact N69_4Fin.agree_up (N69_4Fin.agree_down h' h3 h1) h2

/-- **A common start gives common outgoing paths.** -/
theorem agree_co {A W : Curve} {t v q p : ℝ} (hA : A.Simple) (ht : t ∈ Ico (0 : ℝ) 1) (hq : q ∈ Ioc t 1) (hv : 0 ≤ v) (hp : p ∈ Ioc v 1)
    (hF : ContinuousOn F (W.part v p).trace) (hi : InjOn (fun x => F (W.run x)) (Icc v p)) (hn : ∀ x ∈ Icc v p, F (W.run x) ≠ pole) (h0 : A.run t = F (W.run v))
    (h : (A.part t q).initialAgreement ((W.part v p).map F)) : Co (fun x => value (A.run x)) (fun x => value (F (W.run x))) t v := by
  obtain ⟨b, hb, ⟨x, hx, e1⟩, ⟨y, hy, e2⟩⟩ := h
  have htr : (W.part v p).trace = W.run '' Icc v p := N47_3Fin.trace_part W hv hp.1.le hp.2
  have hsA := arc_simple hA ht.1 hq.1 hq.2
  have hx0 : 0 < x := hx.1.lt_of_ne fun h => by
    obtain ⟨a, ha, a', ha', hne⟩ := hb
    rw [← e1, ← h, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at ha ha'
    exact hne (ha.trans ha'.symm)
  obtain ⟨φ, hφ⟩ := part_param hA ht.1 hq.1 hq.2
  have h1 := hφ.part hA hsA ht.1 hq.2 le_rfl hx0 hx.2
  rw [hφ.zero] at h1
  have h2 : t < φ x := hφ.zero ▸ hφ.mono ⟨le_rfl, zero_le_one⟩ hx hx0
  have h3 : φ x ≤ 1 := (hφ.one ▸ hφ.mono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2).trans hq.2
  have him : A.run '' Icc t (φ x) ⊆ (fun x => F (W.run x)) '' Icc v p := by
    rw [← N47_3Fin.trace_part A ht.1 h2.le h3, ← h1, e1, ← e2]
    refine (N67_1Fin.part_sub le_rfl hy.1 hy.2).trans ?_
    rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl hF).2.2, htr, image_image]
  have hc : ∀ x ∈ Icc v p, ContinuousWithinAt (fun x => value (F (W.run x))) (Icc v p) x := fun x hx =>
    (N4_5.continuousAt_value (hn x hx)).comp_continuousWithinAt (f := fun x => F (W.run x))
      ((hF _ (htr ▸ mem_image_of_mem _ hx)).comp (N17_2Window.continuous_run W).continuousWithinAt fun y hy => htr ▸ mem_image_of_mem _ hy)
  have hnA : ∀ y ∈ Icc t (φ x), A.run y ≠ pole := fun y hy => by
    obtain ⟨z, hz, e⟩ := him ⟨y, hy, rfl⟩
    exact e ▸ hn z hz
  exact co_arcs (α := A.run) (β := fun x => F (W.run x)) h2 hp.1 (fun y hy => (val_cont A (hnA y hy)).continuousWithinAt) hc hnA hn
    (fun y hy z hz e => hA ⟨ht.1.trans hy.1, hy.2.trans h3⟩ ⟨ht.1.trans hz.1, hz.2.trans h3⟩ e) hi h0 him

end IGBlueprint.Lib.N69_2Fin
