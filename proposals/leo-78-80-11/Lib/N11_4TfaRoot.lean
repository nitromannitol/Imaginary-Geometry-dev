import IGBlueprint.Lib.N11_4TfaDefs

/-! # Node 11.4, the third gate: assembly

`farGateStep_of`: `FarGateStep κ` from the six parts of `N11_4TfaDefs`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

theorem rails_full : withRails ⊆ full := fun _ h => ⟨h.1.le, h.2⟩

theorem rect_rails : rect ⊆ withRails := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩

theorem mid_rails {t : ℝ} (ht : |t| < 4) : (⟨t, 1/2⟩ : ℂ) ∈ withRails := ⟨ht, by norm_num, by norm_num⟩

theorem center_rect : rCenter ∈ rect := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rCenter]; norm_num

/-- `FarGate` sees the gate on the rectangle with its rails only. -/
theorem farGate_congr {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {G G' : ℂ → Sph} (h : FarGate J₀ J₁ κ x G) (e : EqOn G' G withRails) :
    FarGate J₀ J₁ κ x G' := by
  have e1 : G' '' withRails = G '' withRails := image_congr e
  have e2 : G' '' rect = G '' rect := image_congr (e.mono rect_rails)
  have e3 : G' '' transverse = G '' transverse := image_congr (e.mono fun _ hz => hz.1)
  have e4 : G' ⟨-2, 1/2⟩ = G ⟨-2, 1/2⟩ := e (mid_rails (by norm_num))
  have e5 : G' ⟨2, 1/2⟩ = G ⟨2, 1/2⟩ := e (mid_rails (by norm_num))
  have e6 : offGate x G' = offGate x G := by unfold offGate; rw [e3]
  refine ⟨h.cont.congr e, h.inj.congr e.symm, e2 ▸ h.inside, fun w hw => ?_, e1 ▸ h.level, e1 ▸ h.off, ?_, ?_, ?_, h.late, fun m hm => ?_⟩
  · rw [e hw.1]; exact h.rails w hw
  · rw [e6, e4]; exact h.closes
  · rw [e6, e5]; exact h.cap
  · rw [e4]; exact h.seat
  · rw [e1]; exact h.arcs m hm

theorem value_up (J : Junction) (D : ℝ) (p : Sph) : value (up J D p) = ((Real.exp (J.e.sign * J.deep D) : ℝ) : ℂ) * value p := by
  induction p using OnePoint.rec with
  | infty => show (0 : ℂ) = _ * 0; rw [mul_zero]
  | coe z => rfl

theorem meas_up (J : Junction) : Measurable fun p : ℝ × Sph => up J p.1 p.2 := by
  classical
  let _ : BorelSpace Sph := ⟨rfl⟩
  have h : (fun p : ℝ × Sph => up J p.1 p.2) = fun p => if p.2 = pole then pole else
      pt (((Real.exp (J.e.sign * J.deep p.1) : ℝ) : ℂ) * value p.2) := by
    funext ⟨D, p⟩
    induction p using OnePoint.rec with
    | infty => exact (ite_eq_left rfl).symm
    | coe z => exact (ite_eq_right (OnePoint.coe_ne_infty z)).symm
  rw [h]
  refine Measurable.ite (measurable_snd (isClosed_singleton (x := pole)).measurableSet) measurable_const ?_
  refine (OnePoint.continuous_coe.measurable).comp (Measurable.mul ?_ (N1_1.measurable_value.comp measurable_snd))
  unfold Junction.deep
  fun_prop

/-- The chart of a pair of flanks goes into the half plane. -/
theorem nrm_half {J : Junction} {N : Set Sph} {g : Side → Curve} {f : SphereMap} (h : Nrm J N g f) {p : Sph} (hp : p ∈ half) : f p ∈ half := by
  have h1 : f p ∈ dom J N g := h.normal.1.1.2.2.1.mapsTo hp
  have h2 := connectedComponentIn_subset _ _ h1
  by_contra h3
  exact h2 (Or.inl (Or.inl h3))

theorem level_up (J : Junction) (D : ℝ) {p : Sph} (hp : p ∈ half) : level (up J D p) = J.e.sign * J.deep D + level p := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  show Real.log ‖value (up J D (pt z))‖ = _ + Real.log ‖z‖
  rw [value_up, show value (pt z) = z from rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_pos_iff.2 hz0).ne', Real.log_exp]

theorem abs_sign (e : End) : |e.sign| = 1 := by cases e <;> simp [End.sign]

/-- **The third gate from the six parts.** -/
theorem farGateStep_of {κ : Shape} (P1 : SetStep κ) (P2 : SideStep κ) (P3 : ChartStep) (P4 : RoomStep) (P5 : PickStep) (P6 : ReadStep κ) :
    FarGateStep κ := by
  intro J₀ J₁ hE ha₀ ha₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have hL : 0 < J₁.L := hE.ok₁.pos
  obtain ⟨N, Q, ε, hF, hε, hR⟩ := P1 J₀ J₁ hE ha₀ ha₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have hS := P2 J₀ J₁ hE ha₀ ha₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N Q ε hF hε
  have hT := P6 J₀ J₁ hE ha₀ ha₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N Q ε hF hε
  obtain ⟨δ, H, γ, a, b, hδ, hδ1, hA, hroom⟩ := P4 J₁ hL N Q ε hF hε
  obtain ⟨hrec, h5⟩ := P5 J₁ hL
  obtain ⟨pick, hpm, hpick⟩ := h5 N Q ε hF hε δ H γ a b hA
  set pic : (ℝ × ℝ) × Key → ℂ → Sph := fun z w => up J₁ z.1.2 (pick (recArcs J₁ z) w) with hpic
  -- the picked gate of one chord, on the key and on the record
  have one : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → ∃ (f : SphereMap) (n : ℕ), Nrm J₁ N (keyArcs J₁ x) f ∧
      Test J₁ N ε δ H (keyArcs J₁ x) f (γ n) (a n) (b n) ∧ EqOn (pick (keyArcs J₁ x)) (f ∘ γ n) full ∧
      EqOn (pick (recArcs J₁ (trim J₀ J₁ κ x))) (pick (keyArcs J₁ x)) full ∧ FarGate J₀ J₁ κ x (up J₁ x.D₁ ∘ f ∘ γ n) := by
    intro x hx hh
    have R := hR x hx hh
    obtain ⟨hm, hi⟩ := hS x hx hh R
    obtain ⟨f, p, q, C⟩ := P3 J₁ hL N Q ε hF hε _ R.flk hm
    obtain ⟨⟨n, h1, h2⟩, h3⟩ := hpick _ f C.toNrm (hroom _ f p q R.flk hm C)
    exact ⟨f, n, C.toNrm, h1, h2, h3 _ R.record, hT x hx hh R hm hi f p q C δ H (γ n) (a n) (b n) hδ (hA n) h1⟩
  set G : (ℝ × ℝ) × Key × Key → ℂ → Sph := fun k w => up J₁ k.1.2 (pick k.2.2.1 w) with hG
  have hGx : ∀ x : MidChord, G (x.key J₀ J₁ κ) = fun w => up J₁ x.D₁ (pick (keyArcs J₁ x) w) := fun _ => rfl
  refine ⟨G, pic, ?_, ⟨δ, hδ, hδ1, ?_⟩, ⟨J₁.L + H, ?_⟩, fun x hx hh => ?_⟩
  · have h1 : Measurable fun z : (ℝ × ℝ) × Key => recArcs J₁ z := measurable_pi_iff.2 hrec
    exact (meas_up J₁).comp ((measurable_fst.fst.snd).prodMk (hpm.comp ((h1.comp measurable_fst).prodMk measurable_snd)))
  · rintro _ ⟨x, hx, hh, rfl⟩ -
    obtain ⟨f, n, hN, hTe, he, -, -⟩ := one x hx hh
    obtain ⟨α, hα, hd, hb⟩ := hTe.bound
    have hα0 : 0 < α := hδ.trans_le hα.1
    set c : ℂ := ((Real.exp (J₁.e.sign * J₁.deep x.D₁) : ℝ) : ℂ) with hc
    have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hs : ∀ z ∈ rectA α, stretch α z ∈ full := fun z hz => by
      refine ⟨?_, hz.2.1.le, hz.2.2.le⟩
      show |z.re / α| ≤ 4
      rw [abs_div, abs_of_pos hα0, div_le_iff₀ hα0]
      exact hz.1.le
    have e : EqOn (value ∘ G (x.key J₀ J₁ κ) ∘ stretch α) (fun z => c * (value ∘ (f ∘ γ n) ∘ stretch α) z) (rectA α) := fun z hz => by
      show value (up J₁ x.D₁ (pick (keyArcs J₁ x) (stretch α z))) = _
      rw [value_up, he (hs z hz)]
      rfl
    have ho : IsOpen (rectA α) := (isOpen_lt Complex.continuous_re.abs continuous_const).inter (isOpen_Ioo.preimage Complex.continuous_im)
    have hm : rectA α ∈ 𝓝 rCenter := ho.mem_nhds (rCenter_rectA hα0)
    refine ⟨α, hα, (hd.const_mul c).congr e, ?_⟩
    show δ ≤ ‖deriv (value ∘ G (x.key J₀ J₁ κ) ∘ stretch α) rCenter‖ / ‖(value ∘ G (x.key J₀ J₁ κ) ∘ stretch α) rCenter‖
    rw [(e.eventuallyEq_of_mem hm).deriv_eq, e (mem_of_mem_nhds hm), deriv_const_mul _ (hd.differentiableAt hm), norm_mul, norm_mul,
      mul_div_mul_left _ _ (norm_pos_iff.2 hc0).ne']
    exact hb
  · rintro _ ⟨x, hx, hh, rfl⟩ -
    obtain ⟨f, n, hN, hTe, he, -, -⟩ := one x hx hh
    refine Or.inr ?_
    have hr : rCenter ∈ full := rails_full (rect_rails center_rect)
    have hγ : γ n rCenter ∈ half := (hA n).maps _ hr center_rect.2
    show |level (up J₁ x.D₁ (pick (keyArcs J₁ x) rCenter)) - J₁.e.sign * x.D₁| ≤ _
    rw [he hr]
    show |level (up J₁ x.D₁ (f (γ n rCenter))) - J₁.e.sign * x.D₁| ≤ _
    rw [level_up J₁ _ (nrm_half hN hγ), show J₁.e.sign * J₁.deep x.D₁ + level (f (γ n rCenter)) - J₁.e.sign * x.D₁ =
      J₁.e.sign * (((max J₁.a J₁.b : ℕ) : ℝ) * J₁.L) + level (f (γ n rCenter)) by unfold Junction.deep; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hTe.level)
    have hab : ((max J₁.a J₁.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hE.ok₁.small.1 hE.ok₁.small.2.1
    rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (by positivity)]
    nlinarith
  · obtain ⟨f, n, hN, hTe, he, hre, hfar⟩ := one x hx hh
    refine ⟨fun w hw => ?_, farGate_congr hfar fun w hw => ?_⟩
    · show up J₁ x.D₁ (pick (recArcs J₁ (trim J₀ J₁ κ x)) w) = up J₁ x.D₁ (pick (keyArcs J₁ x) w)
      rw [hre (rails_full hw)]
    · show up J₁ x.D₁ (pick (keyArcs J₁ x) w) = up J₁ x.D₁ (f (γ n w))
      rw [he (rails_full hw)]
      rfl

/-- The assembly of `N11_4TfgRoot` over the six parts. -/
theorem trimFrames_ofA {κ : Shape} (hA : FirstGatesF κ) (hroom : ∀ J : Junction, J.OK → J.LabelRoom κ)
    (P1 : SetStep κ) (P2 : SideStep κ) (P3 : ChartStep) (P4 : RoomStep) (P5 : PickStep)
    (P6 : ReadStep κ) (h2 : LiftStep) (h3 : CoreStep) (h4 : RailStep κ) (h5 : FrameStep κ) : TrimFrames κ :=
  trimFrames_of hA hroom (farGateStep_of P1 P2 P3 P4 P5 P6) h2 h3 h4 h5

end IGBlueprint.Lib.N11_4Tfa
