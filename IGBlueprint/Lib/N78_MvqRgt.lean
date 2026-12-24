import IGBlueprint.Lib.N78_MvqSid
import IGBlueprint.Lib.N78_MvqFld
import IGBlueprint.Lib.N78_MvqLft

/-!
# Node 78.1, `CornerStep`: the chart on the right side of the line `L`

`RS`: a chart of a component of the complement of a line, near a point `p` of the line which is passed once. `exists_rs`: it exists. `RS.seen`: a map into the
component which tends to `p` has boundary values in the coordinates of this chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

local notation "I" => unitInterval

structure RS (V : Set ℂ) (p : ℂ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  bij : BijOn F H V
  out : p ∉ V
  lim : ∀ (G : ℂ → ℂ) (x : ℝ), ContinuousOn G H → MapsTo G H V → Tendsto G (𝓝[H] (x : ℂ)) (𝓝 p) →
    ∃ y : ℝ, F y = p ∧ Tendsto (fun w => invFunOn F H (G w)) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))
  near : ∀ y : ℝ, F y = p → ∃ r > 0, ContinuousOn F (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (y - r) (y + r)) ∧ ∀ x ∈ Ioo (y - r) (y + r), F (x : ℂ) ∈ H

theorem pt_cl {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := by
  constructor
  · intro h
    by_contra h1
    have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨w, ⟨v, hv, e⟩, hw⟩ := mem_closure_iff.1 h _ ho ⟨z, not_le.1 h1, rfl⟩
    have h2 : 0 < v.im := N6_6.mem_of_pt_mem_half (e ▸ hw)
    exact absurd (show v.im < 0 from hv) (not_lt.2 h2.le)
  · intro h
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, N29_7Fin.H_mem_closure h, rfl⟩

theorem exists_rs {L : Curve} {t : ℝ} {V : Set ℂ} {p : ℂ} (hout : L.run 0 ∉ half ∨ L.run 1 ∉ half) (ht : t ∈ I) (hp : L.run t = pt p) (hpH : p ∈ H)
    (honce : ∀ v ∈ I, L.run v = L.run t → v = t) (hV : IsComp (H \ L.finiteTrace) V) : ∃ F, RS V p F := by
  have hph : pt p ∈ half := mem_image_of_mem pt hpH
  obtain ⟨f, hf, hpole, hfin⟩ := half_chart hout ht hp hph (fun v hv e => honce v hv (e.trans hp.symm)) hV
  obtain ⟨⟨-, -, hb, -, hd⟩, hfc⟩ := id hf
  have p0 : p ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) (show 0 < (0 : ℂ).im from hpH)
  have hpV : p ∉ V := by
    obtain ⟨z, hz, rfl⟩ := hV
    intro hw
    exact (connectedComponentIn_subset _ _ hw).2 (show pt p ∈ L.trace from hp ▸ ⟨t, ht, rfl⟩)
  have h1 : ∀ z ∈ H, ∃ v ∈ V, f (pt z) = pt v := fun z hz => by
    obtain ⟨v, hv, e⟩ := hb.mapsTo (mem_image_of_mem pt hz); exact ⟨v, hv, e.symm⟩
  have h2 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨v, -, e⟩ := h1 z hz
    show _ = pt (value (f (pt z)))
    rw [e]; rfl
  have h3 : ∀ z ∈ H, localCoord f z ∈ V := fun z hz => by
    obtain ⟨v, hv, e⟩ := h1 z hz
    rw [h2 z hz] at e
    exact OnePoint.coe_injective e ▸ hv
  have hFd : DifferentiableOn ℂ (localCoord f) H := fun z hz => (hd z (mem_image_of_mem pt hz) (by rw [h2 z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hFb : BijOn (localCoord f) H V := by
    refine ⟨h3, fun z hz z' hz' e => ?_, fun v hv => ?_⟩
    · refine OnePoint.coe_injective (hb.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') ?_)
      show f (pt z) = f (pt z')
      rw [h2 z hz, h2 z' hz', e]
    · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (mem_image_of_mem pt hv)
      exact ⟨z, hz, OnePoint.coe_injective ((h2 z hz).symm.trans e)⟩
  have hVo : IsOpen V := by
    obtain ⟨z, hz, rfl⟩ := hV
    exact (QuantumZipper.isOpen_H.sdiff ((N43_5Fin.isClosed_trace' L).preimage OnePoint.continuous_coe)).connectedComponentIn
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H (⟨hFd, hFb⟩ : IsConformalBijection (localCoord f) H V)
  refine ⟨localCoord f, hFd, hFb, hpV, fun G x hG hGV hl => ?_, fun y hy => ?_⟩
  · obtain ⟨w, hw, e, l⟩ := lim_of_fibre (K := closure half) isClosed_closure.isCompact (f := f) (fun w hw => hfc w hw) (p := pt p) hfin
      (μ := fun w => pt (invFunOn (localCoord f) H (G w))) (OnePoint.continuous_coe.comp_continuousOn (hinv.1.continuousOn.comp hG hGV))
      (fun w hw => subset_closure (mem_image_of_mem pt (hinv.2.mapsTo (hGV hw)))) (x := x)
      (((OnePoint.continuous_coe.tendsto p).comp hl).congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (congrArg pt (hFb.surjOn.rightInvOn_invFunOn (hGV hw)).symm).trans (h2 _ (hinv.2.mapsTo (hGV hw))).symm))
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, pt z = w := by
      induction w using OnePoint.rec with
      | infty => exact absurd e hpole
      | coe z => exact ⟨z, rfl⟩
    have him : z.im = 0 := by
      refine le_antisymm (not_lt.1 fun h => hpV ?_) (pt_cl.1 hw)
      have : pt p = pt (localCoord f z) := e.symm.trans (h2 z h)
      exact OnePoint.coe_injective this ▸ h3 z h
    have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    refine ⟨z.re, ?_, ?_⟩
    · rw [← ez]; show value (f (pt z)) = p
      rw [e]; rfl
    · rw [← ez]; exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 l
  · have e : f (pt y) = pt p := by
      have h4 : value (f (pt (y : ℂ))) = p := hy
      revert h4
      generalize f (pt (y : ℂ)) = w
      induction w using OnePoint.rec with
      | infty => intro h4; exact absurd h4.symm p0
      | coe z => intro h4; exact congrArg pt h4
    have hyc : pt (y : ℂ) ∈ closure half := pt_cl.2 (by simp)
    have h5 : ∀ᶠ z in 𝓝 (y : ℂ), pt z ∈ closure half → f (pt z) ∈ half := by
      have h6 := (hfc _ hyc).eventually (show ∀ᶠ w in 𝓝 (f (pt (y : ℂ))), w ∈ half from by
        rw [e]; exact N1_1.isOpen_half.mem_nhds hph)
      exact (OnePoint.continuous_coe.tendsto (y : ℂ)).eventually (eventually_nhdsWithin_iff.1 h6)
    obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    have h7 : ∀ x ∈ Ioo (y - r) (y + r), f (pt (x : ℂ)) ∈ half := fun x hx => by
      refine h6 _ ?_ (pt_cl.2 (by simp))
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨r, hr, ?_, fun x hx => ?_⟩
    · have hs : H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (y - r) (y + r) ⊆ {z : ℂ | pt z ∈ closure half} := by
        rintro z (hz | ⟨x, -, rfl⟩)
        · exact subset_closure (mem_image_of_mem pt hz)
        · exact pt_cl.2 (by simp)
      have key : ∀ z : ℂ, pt z ∈ closure half → f (pt z) ∈ half → ContinuousWithinAt (localCoord f) (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (y - r) (y + r)) z := by
        intro z hz hz'
        obtain ⟨v, -, hv⟩ := hz'
        have c1 : ContinuousAt value (f (pt z)) := by rw [← hv]; exact N4_5.continuousAt_value (OnePoint.coe_ne_infty v)
        have c2 : ContinuousWithinAt (fun w : ℂ => f (pt w)) (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (y - r) (y + r)) z :=
          (hfc _ hz).comp OnePoint.continuous_coe.continuousWithinAt hs
        exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => f (pt w)) c1 c2
      rintro z (hz | ⟨x, hx, rfl⟩)
      · refine key z (subset_closure (mem_image_of_mem pt hz)) ?_
        rw [h2 z hz]
        have : localCoord f z ∈ H := by
          obtain ⟨z', hz', rfl⟩ := hV
          exact (connectedComponentIn_subset _ _ (h3 z hz)).1
        exact mem_image_of_mem pt this
      · exact key _ (pt_cl.2 (by simp)) (h7 x hx)
    · obtain ⟨v, hv, h8⟩ := h7 x hx
      show value (f (pt (x : ℂ))) ∈ H
      rw [← h8]; exact hv

variable {V : Set ℂ} {p : ℂ} {F G : ℂ → ℂ} {s e x₀ : ℝ}

/-- **The boundary values seen from the right side.** -/
theorem RS.seen (R : RS V p F) (hVo : IsOpen V) (hG : Mp G s e) (hGV : MapsTo G H V) (hx : x₀ ∈ Ioo s e) (h0 : G x₀ = p) :
    ∃ y : ℝ, F y = p ∧ Tendsto (fun w => invFunOn F H (G w)) (𝓝[H] (x₀ : ℂ)) (𝓝 (y : ℂ)) ∧ ∀ r > 0, ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo s e ∧ 
      (∀ c d : ℝ, c < d → Ioo c d ⊆ Ioo (x₀ - δ) (x₀ + δ) → (x₀ = c ∨ x₀ = d) → (∀ x ∈ Ioo c d, G x ∉ V) →
      (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), x ∉ Ioo c d → x ≠ x₀ → G x ∈ V) →
      ∃ T : ℝ → ℂ, T x₀ = y ∧ (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Tendsto (fun w => invFunOn F H (G w)) (𝓝[H] (x : ℂ)) (𝓝 (T x)) ∧ ‖T x - y‖ < r) ∧
        (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), G x ∈ V → T x = invFunOn F H (G x)) ∧ (∀ x ∈ Ioo c d, (T x).im = 0) ∧
        StrictMonoOn (fun x => (T x).re) (Ioo c d) ∧ ContinuousOn T (Ioo (x₀ - δ) (x₀ + δ))) := by
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H (⟨R.diff, R.bij⟩ : IsConformalBijection F H V)
  set μ : ℂ → ℂ := fun w => invFunOn F H (G w) with hμ
  have hμd : DifferentiableOn ℂ μ H := hinv.1.comp hG.diff hGV
  have hμm : MapsTo μ H H := fun w hw => hinv.2.mapsTo (hGV hw)
  have hμi : InjOn μ H := hinv.2.injOn.comp hG.inj hGV
  have hFμ : ∀ w ∈ H, F (μ w) = G w := fun w hw => R.bij.surjOn.rightInvOn_invFunOn (hGV hw)
  obtain ⟨C, hC⟩ := lift_H hμd hμi
  obtain ⟨y, hy, hl⟩ := R.lim G x₀ hG.diff.continuousOn hGV (h0 ▸ hG.lim hx)
  refine ⟨y, hy, hl, fun r hr => ?_⟩
  obtain ⟨δ₀, hδ₀, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hl.eventually (closedBall_mem_nhds _ (half_pos hr)))
  set δ := min δ₀ (min (x₀ - s) (e - x₀)) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have d1 : δ ≤ δ₀ := min_le_left _ _
  have d2 : δ ≤ x₀ - s := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ e - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo s e := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨δ, hδ0, hsub, fun c d hcd hcs hend hout hin => ?_⟩
  set K : Set ℂ := closedBall (y : ℂ) (r / 2) ∩ {w | 0 ≤ w.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hev : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ∀ᶠ w in 𝓝[H] (x : ℂ), μ w ∈ K := fun x hxx => by
    have hb : (x : ℂ) ∈ ball (x₀ : ℂ) δ₀ := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)] with w hw hw'
    exact ⟨h1 ⟨hw', hw⟩, (show 0 < (μ w).im from hμm hw).le⟩
  have hGl : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Tendsto (fun w => F (μ w)) (𝓝[H] (x : ℂ)) (𝓝 (G x)) := fun x hxx =>
    (hG.lim (hsub hxx)).congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hFμ w hw).symm)
  obtain ⟨-, m, hm, -, hml, -, -⟩ := wall_lift hμd hμm hμi hC hcd fun x hxx =>
    lim_im hKc (fun z hz => hz.2) R.diff.continuousOn R.bij.mapsTo (hout x hxx) (hev x (hcs hxx)) (hGl x (hcs hxx))
  have key : ∀ x : ℝ, ∃ w : ℂ, x ∈ Ioo (x₀ - δ) (x₀ + δ) → Tendsto μ (𝓝[H] (x : ℂ)) (𝓝 w) := fun x => by
    by_cases h2 : x ∈ Ioo (x₀ - δ) (x₀ + δ)
    · by_cases h3 : x ∈ Ioo c d
      · exact ⟨_, fun _ => (hml x h3).mono_right nhdsWithin_le_nhds⟩
      · by_cases h4 : x = x₀
        · subst h4; exact ⟨_, fun _ => hl⟩
        · exact ⟨_, fun _ => (hinv.1.continuousOn.continuousAt (hVo.mem_nhds (hin x h2 h3 h4))).tendsto.comp (hG.lim (hsub h2))⟩
    · exact ⟨0, fun h => absurd h h2⟩
  choose T hT using key
  have hx0 : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hTm : ∀ x ∈ Ioo c d, T x = ((m x : ℝ) : ℂ) := fun x hxx => by
    have hnb := bot_real' x
    exact tendsto_nhds_unique (hT x (hcs hxx)) ((hml x hxx).mono_right nhdsWithin_le_nhds)
  refine ⟨T, ?_, fun x hxx => ⟨hT x hxx, ?_⟩, fun x hxx hV => ?_, fun x hxx => by rw [hTm x hxx]; simp, fun x hxx x' hx' h => ?_, ?_⟩
  · have hnb := bot_real' x₀
    exact tendsto_nhds_unique (hT x₀ hx0) hl
  · have hnb := bot_real' x
    have := hKc.isClosed.mem_of_tendsto (hT x hxx) (hev x hxx)
    exact (mem_closedBall_iff_norm.1 this.1).trans_lt (half_lt_self hr)
  · have hnb := bot_real' x
    exact tendsto_nhds_unique (hT x hxx) ((hinv.1.continuousOn.continuousAt (hVo.mem_nhds hV)).tendsto.comp (hG.lim (hsub hxx)))
  · simp only [hTm x hxx, hTm x' hx', Complex.ofReal_re]; exact hm hxx hx' h
  · obtain ⟨h', -, e2, e3⟩ := extend (s := x₀ - δ) (t := x₀ + δ) hμd.continuousOn hT
    exact (e3.comp Complex.continuous_ofReal.continuousOn fun x hx => .inr ⟨x, hx, rfl⟩).congr fun x hx => (e2 x hx).symm

end IGBlueprint.Lib.N78_Mvq
