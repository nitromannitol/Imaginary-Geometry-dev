import IGBlueprint.Lib.N11_4TfaRoot
import IGBlueprint.Lib.N11_4TfaWrd
import IGBlueprint.Lib.N11_4TfaRlw
import IGBlueprint.Lib.N11_4TfaFfin
import IGBlueprint.Lib.N11_4Tfb
import IGBlueprint.Lib.N11_4LrcWrd

/-! # Node 11.4, the third gate: assembly with the corrected texts

`farGateStepW_of`: the third gate from the six parts. `trimFramesW_of`: the frames (proof of `N11_4TfgRoot`). `trimFrames_rem`: what remains. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- `FarGate` sees the gate on the rectangle with its rails only. -/
theorem farGateW_congr {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {G G' : ℂ → Sph} (h : FarGateW J₀ J₁ κ x G) (e : EqOn G' G withRails) :
    FarGateW J₀ J₁ κ x G' := by
  have e1 : G' '' withRails = G '' withRails := image_congr e
  have e2 : G' '' rect = G '' rect := image_congr (e.mono rect_rails)
  have e3 : G' '' transverse = G '' transverse := image_congr (e.mono fun _ hz => hz.1)
  have e4 : G' ⟨-2, 1/2⟩ = G ⟨-2, 1/2⟩ := e (mid_rails (by norm_num))
  have e5 : G' ⟨2, 1/2⟩ = G ⟨2, 1/2⟩ := e (mid_rails (by norm_num))
  have e6 : offGate x G' = offGate x G := by unfold offGate; rw [e3]
  refine ⟨h.cont.congr e, h.inj.congr e.symm, e2 ▸ h.inside, fun w hw => ?_, e1 ▸ h.level, e1 ▸ h.off, ?_, ?_, ?_, ?_, h.late, fun m hm => ?_⟩
  · rw [e hw.1]; exact h.rails w hw
  · rw [e6, e4]; exact h.closes
  · rw [e6, e5]; exact h.cap
  · rw [e4]; exact h.seat
  · exact h.boxOff
  · rw [e1]; exact h.arcs m hm

/-- **The third gate from the six parts.** -/
theorem farGateStepW_of {κ : Shape} (P1 : SetStepW κ) (P2 : SideStepW κ) (P3 : ChartStep) (P4 : RoomStep) (P5 : PickStep) (P6 : ReadStepW κ) :
    FarGateStepW κ := by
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
      EqOn (pick (recArcs J₁ (trim J₀ J₁ κ x))) (pick (keyArcs J₁ x)) full ∧ FarGateW J₀ J₁ κ x (up J₁ x.D₁ ∘ f ∘ γ n) := by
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
    refine ⟨fun w hw => ?_, farGateW_congr hfar fun w hw => ?_⟩
    · show up J₁ x.D₁ (pick (recArcs J₁ (trim J₀ J₁ κ x)) w) = up J₁ x.D₁ (pick (keyArcs J₁ x) w)
      rw [hre (rails_full hw)]
    · show up J₁ x.D₁ (pick (keyArcs J₁ x) w) = up J₁ x.D₁ (f (γ n w))
      rw [he (rails_full hw)]
      rfl

variable {κ : Shape}

/-- **The frames from the corrected first gates and the five parts.** -/
theorem trimFramesW_of (hA : FirstGatesF κ) (h1 : FarGateStepW κ) (h2 : LiftStep) (h3 : CoreStep) (h4 : RailStepW κ) (h5 : FrameStepW κ) :
    N11_4Lrc.TrimFramesL κ := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀ hL₀ hL₁
  obtain ⟨N, B, hB, alt, phys, g₀, g₁, m1, m2, m3, ⟨R, mR, hR, cR⟩, l1, l2, b1, b2, hx⟩ :=
    hA J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀ hL₀ hL₁
  obtain ⟨G, pic, mp, b1', b2', hG⟩ := h1 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀
  obtain ⟨γ, R₂, mγ, mR₂, sR₂, cγ, hγ⟩ := h2 ((ℝ × ℝ) × Key) (fun z => (alt z).f) pic R m2 mp mR fun z hz => ⟨(cR z hz).1, (cR z hz).2.1⟩
  have m3' : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => trio (g₁ p.1) (γ p.1) i p.2 := by
    intro i
    fin_cases i
    · exact m3 0
    · exact m3 1
    · exact mγ
  have cg : ∀ z ∈ R₂, ∀ i, ContinuousOn (trio (g₁ z) (γ z) i) withRails := fun z hz =>
    trio_all (p := fun g : Gate => ContinuousOn g withRails) (cR z (sR₂ hz)).2.2 (cγ z hz)
  obtain ⟨core, R₃, mc, mR₃, sR₃, cc, hcore⟩ := h3 ((ℝ × ℝ) × Key) (fun z => trio (g₁ z) (γ z)) R₂ m3' mR₂ cg
  -- the facts at one chord
  have key : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R₃ ∧
      ∃ (c₀ : SphereMap) (h₀ : Fin 3 → Gate), TrimFrameAt J₀ J₁ κ
        ⟨alt, core, fun z => trio (g₁ z) (γ z), fun _ => c₀, fun _ => h₀, fun k => trio (phys k) (G k)⟩ x N B := fun x ok hs => by
    obtain ⟨hpic, hfar⟩ := hG x ok hs
    obtain ⟨⟨g, hg⟩, hc⟩ := h4 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀ N B alt phys g₀ g₁ G x ok hs (hx x ok hs) hfar
    obtain ⟨z2, hl⟩ := hγ _ (hR x ok hs) ⟨g, hg.cont, hg.maps, fun w hw => (hg.eq hw).trans (hpic hw).symm⟩
    have hl' : Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) (γ (trim J₀ J₁ κ x)) :=
      ⟨hl.cont, hl.maps, fun w hw => (hl.eq hw).trans (hpic hw)⟩
    have hcr := hc _ hl'
    obtain ⟨z3, hst⟩ := hcore _ z2 hcr
    exact ⟨z3, h5 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀ N B alt phys g₀ g₁ G x ok hs (hx x ok hs) hfar core γ hl' hcr hst⟩
  classical
  choose! c₀ h₀ hF using fun x (h : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ ∧ HalfFlanks x) => (key x h.1 h.2).2
  refine ⟨N, B, hB, ⟨alt, core, fun z => trio (g₁ z) (γ z), c₀, h₀, fun k => trio (phys k) (G k)⟩, ?_, bounds_trio b1 b1', levels_trio b2 b2',
    fun x ok hs => ?_⟩
  · refine ⟨m1, m2, mc, m2.comp (measurable_fst.prodMk mc), m3', ⟨R₃, mR₃, fun x ok hs => (key x ok hs).1, fun z hz => ?_⟩, l1, l2⟩
    have hz2 := sR₃ hz
    have hzR := cR z (sR₂ hz2)
    have hm := cc z hz
    exact ⟨hzR.1.comp hm.cont hm.closed, hzR.2.1.comp (hm.inj.mono subset_closure) hm.maps, hm.cont, hm.inj, cg z hz2⟩
  · have h := hF x ⟨ok, hs⟩
    exact ⟨h.part₀, h.part₁, h.enclosed₀, h.enclosed₁, h.common, h.boundary, h.goalSide, h.place₀, h.place₁, h.rails, h.arcs, h.short⟩

/-- **What remains of the frames**: the first gates and the six parts of the third gate. -/
theorem trimFrames_rem (hA : FirstGatesF κ) (P1 : SetStepW κ) (P2 : SideStepW κ) (P3 : ChartStep) (P4 : RoomStep) (P5 : PickStep) (P6 : ReadStepW κ) :
    N11_4Lrc.TrimFramesL κ :=
  trimFramesW_of hA (farGateStepW_of P1 P2 P3 P4 P5 P6) N11_4Tfb.liftStep N11_4Tfb.coreStep (N11_4TfaR.railStepW κ) (N11_4TfaF.frameStepW κ)

end IGBlueprint.Lib.N11_4Tfa
