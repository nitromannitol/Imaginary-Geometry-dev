import IGBlueprint.Lib.N5_3RoundPocketLift
import IGBlueprint.Lib.N5_3BankClock
import IGBlueprint.Lib.N5_3LiftOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region N4_2 N5_3LiftBase N5_3LiftArc N5_3LiftEdge

def roundCurve (c : Curve) (t : ℝ) : ℂ := sphereRound (c.run t)

theorem roundCurve_facts {c : Curve} (hc : c.Simple ∧ halfChord c) :
    ContinuousOn (roundCurve c) (Icc 0 1) ∧ InjOn (roundCurve c) (Icc 0 1) ∧
      roundCurve c 0 = -1 ∧ roundCurve c 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖roundCurve c t‖ ≤ 1 := by
  have h (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : c.run t ∈ closure half := hc.2.2.2 (N9_8.run_mem_trace c t)
  refine ⟨sphereRound_cont.comp (N17_2Window.continuous_run c).continuousOn h,
    sphereRound_inj.comp hc.1 h,?_,?_,?_⟩
  · change sphereRound c.start = -1
    rw [hc.2.1,sphereRound_zero]
  · change sphereRound c.finish = 1
    rw [hc.2.2.1,sphereRound_pole]
  · intro t ht
    have hz : roundCurve c t ∈ closedBall 0 1 := sphereRound_image_closed ▸ mem_image_of_mem _ (h t ht)
    simpa only [mem_closedBall,dist_zero_right] using hz

theorem roundCurve_re (c : Curve) (t : ℝ) : (roundCurve c t).re = 2*heightOf (c.run t)-1 := by
  simp [roundCurve,sphereRound,heightOf,Complex.mul_re]
  ring

theorem sphereRound_shore_norm {s : Side} {z : Sph} (hz : z ∈ sideShore s) : ‖sphereRound z‖ = 1 := by
  rcases shore_cases hz with rfl | ⟨x,_,rfl⟩
  · rw [sphereRound_pole,norm_one]
  · rw [show realPt x = pt (x : ℂ) from rfl,
      sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))]
    exact N4_5.norm_cayley_ofReal x

def roundBank (c : Curve) (p : Pocket) (t : ℝ) : ℂ :=
  sphereRound (InverseOn p.chart (closure half) (c.run t))

private theorem roundBank_inv_spec {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c)
    {t : ℝ} (ht : t ∈ Icc p.first p.last) :
    InverseOn p.chart (closure half) (c.run t) ∈ closure half ∧
      p.chart (InverseOn p.chart (closure half) (c.run t)) = c.run t := by
  have hcl := (run_mem hp hc (Icc_subset_Icc hp.1 hp.2.2.1 ht)).2 ht
  rw [←N6_6Branch.closed_image hp] at hcl
  exact N14_1.inverseOn_spec hcl

theorem roundBank_facts {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c) :
    ContinuousOn (roundBank c p) (Icc p.first p.last) ∧
    StrictMonoOn (fun t => (roundBank c p t).re) (Icc p.first p.last) ∧
    roundBank c p p.first = -1 ∧ roundBank c p p.last = 1 ∧
    MapsTo (roundBank c p) (Icc p.first p.last) (closedBall 0 1) ∧
    EqOn (roundPocket p ∘ roundBank c p) (roundCurve c) (Icc p.first p.last) := by
  have hK := fun t ht => roundBank_inv_spec hc hp (t := t) ht
  have hI : ContinuousOn (InverseOn p.chart (closure half) ∘ c.run) (Icc p.first p.last) :=
    (N6_6Branch.inverse_continuous hp).comp (N17_2Window.continuous_run c).continuousOn
      (fun t ht => (run_mem hp hc (Icc_subset_Icc hp.1 hp.2.2.1 ht)).2 ht)
  have hR (t : ℝ) : (roundBank c p t).re = 2*pocketBankHeight c p t-1 := by
    simp [roundBank,sphereRound,pocketBankHeight,heightOf,Complex.mul_re]
    ring
  refine ⟨sphereRound_cont.comp hI (fun t ht => (hK t ht).1),?_,?_,?_,?_,?_⟩
  · intro s hs t ht hst
    change (roundBank c p s).re < (roundBank c p t).re
    rw [hR,hR]
    linarith [pocket_bank_height_mono hc hp hs ht hst]
  · rw [roundBank,←hp.2.2.2.2.1.1.2.1,N6_6Branch.inverse_at hp N6_6.pt_zero_mem_closure_half,
      sphereRound_zero]
  · rw [roundBank,←hp.2.2.2.2.1.1.2.2,N6_6Branch.inverse_at hp N4_5.pole_mem_closure_half,
      sphereRound_pole]
  · intro t ht
    rw [←sphereRound_image_closed]
    exact mem_image_of_mem _ (hK t ht).1
  · intro t ht
    change sphereRound (p.chart (roundSphere (sphereRound (InverseOn p.chart (closure half) (c.run t))))) =
      sphereRound (c.run t)
    rw [roundSphere_at (hK t ht).1,(hK t ht).2]

/-- The calibrated round inclusion transports the global secant lift to
the holder bank with its principal source secants, at every ordered pair
of actual points on the bank. -/
theorem round_bank_secant_transport {c : Curve} (hc : c.Simple ∧ halfChord c) {p : Pocket}
    (hp : p.ofChord c) {A : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A orderedTriangle) (hA' : ∀ q ∈ orderedTriangle, ArgOf (A q) (secant (roundCurve c) q))
    (hA₀ : A (0,1) = 0) {B : ℂ × ℂ → ℝ}
    (hB : ContinuousOn B (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (hB' : ∀ q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, ArgOf (B q) (dd (roundPocket p) q.1 q.2))
    (hBend : extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B ((-1 : ℂ),1) =
      arg (roundPocket p 1-roundPocket p (-1))) {s t : ℝ}
    (hs : s ∈ Icc p.first p.last) (ht : t ∈ Icc p.first p.last) (hst : s < t) :
    A (s,t) = arg (roundBank c p t-roundBank c p s) +
      extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B (roundBank c p s,roundBank c p t) := by
  obtain ⟨hγ,hγi,h₀,h₁,hγD⟩ := roundCurve_facts hc
  obtain ⟨hbank,hmono,hstart,hend,hbankD,hcomm⟩ := roundBank_facts hc.1 hp
  let τ (u : ℝ) := p.first+(p.last-p.first)*u
  have hτ (u : ℝ) (hu : u ∈ Icc 0 1) : τ u ∈ Icc p.first p.last := by
    have hpos := sub_pos.mpr hp.2.1
    exact ⟨by dsimp [τ]; linarith [mul_nonneg hpos.le hu.1],
      by dsimp [τ]; nlinarith [mul_le_mul_of_nonneg_left hu.2 hpos.le]⟩
  have hτm : StrictMono τ := by
    intro s t hst
    change p.first+(p.last-p.first)*s < p.first+(p.last-p.first)*t
    linarith [mul_lt_mul_of_pos_left hst (sub_pos.mpr hp.2.1)]
  have hτc : Continuous τ := by unfold τ; fun_prop
  have hT (u : ℝ) (hu : u ∈ Icc 0 1) : τ u ∈ Icc 0 1 :=
    Icc_subset_Icc hp.1 hp.2.2.1 (hτ u hu)
  let γ := roundBank c p ∘ τ
  let a := fun q : ℝ × ℝ => A (τ q.1,τ q.2)
  let b := fun q : ℝ × ℝ => arg (secant γ q)
  have hsrc : ContinuousOn γ (Icc 0 1) := hbank.comp hτc.continuousOn hτ
  have hsrcmono : StrictMonoOn (fun t => (γ t).re) (Icc 0 1) :=
    fun u hu v hv huv => hmono (hτ u hu) (hτ v hv) (hτm huv)
  have hsrci : InjOn γ (Icc 0 1) := fun u hu v hv he => hsrcmono.injOn hu hv (congrArg Complex.re he)
  have htria (q : ℝ × ℝ) (hq : q ∈ orderedTriangle) : (τ q.1,τ q.2) ∈ orderedTriangle :=
    ⟨(hT _ ⟨hq.1,hq.2.1.le.trans hq.2.2⟩).1,hτm hq.2.1,(hT _ ⟨hq.1.trans hq.2.1.le,hq.2.2⟩).2⟩
  have hac : ContinuousOn a orderedTriangle :=
    hA.comp ((hτc.comp continuous_fst).prodMk (hτc.comp continuous_snd)).continuousOn htria
  have ha' (q : ℝ × ℝ) (hq : q ∈ orderedTriangle) : ArgOf (a q) (secant (roundPocket p ∘ γ) q) := by
    have h := hA' _ (htria q hq)
    change ArgOf (a q) (roundPocket p (roundBank c p (τ q.2))-roundPocket p (roundBank c p (τ q.1)))
    rw [show roundPocket p (roundBank c p (τ q.2)) = roundCurve c (τ q.2) from hcomm (hτ _ ⟨hq.1.trans hq.2.1.le,hq.2.2⟩),
      show roundPocket p (roundBank c p (τ q.1)) = roundCurve c (τ q.1) from hcomm (hτ _ ⟨hq.1,hq.2.1.le.trans hq.2.2⟩)]
    exact h
  obtain ⟨hb,hb'⟩ := increasing_arc_principal hsrc hsrcmono
  have hDcl : closure (ball (0:ℂ) 1) = closedBall (0:ℂ) 1 := closure_ball _ (by norm_num)
  obtain ⟨hRd,hRi,_⟩ := roundPocket_facts hp
  have hτ₀ : τ 0 = p.first := by simp [τ]
  have hτ₁ : τ 1 = p.last := by dsimp [τ]; ring
  have hendpair : A (p.first,p.last) = arg (roundCurve c p.last-roundCurve c p.first) := by
    have hcontact := side_contacts hp rfl
    refine principal_from_boundary hγ hγi h₀ h₁ hγD hA hA' hA₀
      ⟨hp.1,hp.2.1.trans_le hp.2.2.1⟩ ⟨hp.2.1,hp.2.2.1⟩
      (sphereRound_shore_norm hcontact.1.2) ?_
    rw [roundCurve_re,roundCurve_re]
    have h := side_contact_order hc hcontact.1 hcontact.2 hp.2.1
    change heightOf (c.run p.first) < heightOf (c.run p.last) at h
    linarith
  have hpin : a (0,1) = b (0,1) +
      extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B (γ 0,γ 1) := by
    unfold a b γ secant
    simp only [Function.comp_apply,hτ₀,hτ₁,hstart,hend]
    rw [hendpair,hBend,roundPocket_ends hp |>.1,roundPocket_ends hp |>.2]
    have he : arg ((1:ℂ)-(-1))=0 := by rw [show (1:ℂ)-(-1)=((2:ℝ):ℂ) by norm_num,Complex.arg_ofReal_of_nonneg (by norm_num)]
    rw [he,zero_add]
    rfl
  have he := secant_transport_chart (convex_ball (0:ℂ) 1) isOpen_ball
    (roundPocket_differentiable hp) (hDcl.symm ▸ hRd) (hDcl.symm ▸ hRi) hB hB'
    hsrc (fun u hu => hDcl.symm ▸ hbankD (hτ u hu)) hsrci hb hac hb' ha'
    (show ((0:ℝ),1) ∈ orderedTriangle from ⟨le_rfl,zero_lt_one,le_rfl⟩) hpin
  let u := (s-p.first)/(p.last-p.first)
  let v := (t-p.first)/(p.last-p.first)
  have hpos := sub_pos.mpr hp.2.1
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos.le,(div_le_one hpos).2 (by linarith [hs.2])⟩
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le,(div_le_one hpos).2 (by linarith [ht.2])⟩
  have huv : u < v := (div_lt_div_iff_of_pos_right hpos).2 (sub_lt_sub_right hst _)
  have heU : τ u = s := by dsimp [τ,u]; field_simp [hpos.ne']; ring
  have heV : τ v = t := by dsimp [τ,v]; field_simp [hpos.ne']; ring
  have h := he (show (u,v) ∈ orderedTriangle from ⟨hu.1,huv,hv.2⟩)
  simpa only [a,b,γ,secant,Function.comp_apply,heU,heV] using h

end IGBlueprint.Lib.N5_3
