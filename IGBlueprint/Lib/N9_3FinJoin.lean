import IGBlueprint.Lib.N9_3FinCut

/-!
# Node 9.3: the part of a piece near an outside point

`Cht Φ`: an injective chart of a part of the half-plane which may send a boundary point to the pole.
`joining`: in the logarithmic coordinate of the source, every point mapped near a real point `x` can be
joined, through points mapped near `x`, to the bank that is not kept away from `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

/-- An injective chart of a part of the half-plane. -/
structure Cht (Φ : SphereMap) : Prop where
  cont : ContinuousOn Φ (closure half)
  inj : InjOn Φ (closure half)
  up : MapsTo Φ half half
  diff : DifferentiableOn ℂ (localCoord Φ) H

theorem _root_.IGBlueprint.Lib.N7_3Fin.Emb.cht {f : SphereMap} (h : Emb f) : Cht f :=
  ⟨h.cont, h.inj, h.up, h.diff⟩

namespace Cht

variable {Φ Ψ : SphereMap}

theorem maps (h : Cht Φ) : MapsTo Φ (closure half) (closure half) := fun p hp =>
  closure_mono h.up.image_subset (h.cont.image_closure ⟨p, hp, rfl⟩)

theorem pt_eq (h : Cht Φ) {z : ℂ} (hz : z ∈ H) : Φ (pt z) = pt (localCoord Φ z) := by
  refine (N17_2Chart.pt_value fun e => ?_).symm
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [e] at h1
  obtain ⟨w, -, hw⟩ := h1
  exact OnePoint.coe_ne_infty w hw

theorem mapsH (h : Cht Φ) : MapsTo (localCoord Φ) H H := by
  intro z hz
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [h.pt_eq hz] at h1
  exact N17_2Chart.mem_half.1 h1

theorem injH (h : Cht Φ) : InjOn (localCoord Φ) H := by
  intro z hz w hw e
  have h1 : Φ (pt z) = Φ (pt w) := by rw [h.pt_eq hz, h.pt_eq hw, e]
  exact OnePoint.coe_injective (h.inj (subset_closure ⟨z, hz, rfl⟩)
    (subset_closure ⟨w, hw, rfl⟩) h1)

theorem comp (h : Cht Φ) (h' : Cht Ψ) : Cht (Φ ∘ Ψ) where
  cont := h.cont.comp h'.cont h'.maps
  inj := h.inj.comp h'.inj h'.maps
  up := h.up.comp h'.up
  diff := by
    refine (h.diff.comp h'.diff h'.mapsH).congr fun z hz => ?_
    show value (Φ (Ψ (pt z))) = value (Φ (pt (localCoord Ψ z)))
    rw [h'.pt_eq hz]

theorem isOpen_image (h : Cht Φ) : IsOpen (Φ '' half) := by
  have e : Φ '' half = pt '' (localCoord Φ '' H) := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (h.pt_eq hz).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, ⟨z, hz, rfl⟩, h.pt_eq hz⟩
  rw [e]
  exact OnePoint.isOpenMap_coe _ (N3_2.open_upper_image h.diff h.injH)

end Cht

/-! ### The logarithmic coordinate -/

theorem tendsto_pt_pole_norm : Tendsto pt (comap (fun z : ℂ => ‖z‖) atTop) (𝓝 pole) := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rwa [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← comap_norm_atTop] at h

theorem im_nonneg_of_mem {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  rcases closed_cases h with h | h | ⟨x, h⟩
  · exact (N17_2Chart.mem_half.1 h).le
  · exact (OnePoint.coe_ne_infty z h).elim
  · rw [OnePoint.coe_injective h, Complex.ofReal_im]

theorem im_exp_nonneg {z : ℂ} (hz : z ∈ Sclosed) : 0 ≤ (Complex.exp z).im := by
  rw [Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)

theorem logPoint_mem {z : ℂ} (hz : z ∈ Sclosed) : logPoint z ∈ closure half :=
  N14_1.mem_closure_half_of_im (im_exp_nonneg hz)

theorem logPoint_half {z : ℂ} (hz : z ∈ Sopen) : Complex.exp z ∈ H := by
  show 0 < (Complex.exp z).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

theorem continuous_logPoint : Continuous logPoint :=
  OnePoint.continuous_coe.comp Complex.continuous_exp

/-- The point of a bank. -/
theorem exp_bank {s : Side} {z : ℂ} (hz : z.im = bankCoord s) :
    Complex.exp z = ((s.sign * Real.exp z.re : ℝ) : ℂ) := by
  have h1 : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [h1, hz, Complex.exp_add]
  cases s
  · simp [bankCoord, Side.select, Side.sign, Complex.exp_pi_mul_I]
  · simp [bankCoord, Side.select, Side.sign]

theorem logPoint_bank {s : Side} {z : ℂ} (hz : z.im = bankCoord s) :
    logPoint z ∈ s.physicalRay := by
  refine ⟨s.sign * Real.exp z.re, ?_, ?_⟩
  · show 0 < s.sign * (s.sign * Real.exp z.re)
    rw [← mul_assoc, sign_sq, one_mul]
    exact Real.exp_pos _
  · show pt _ = pt _
    rw [exp_bank hz]

/-- The logarithmic coordinate of a point. -/
def lg (p : Sph) : ℂ := Complex.log (value p)

theorem lg_spec {p : Sph} (hp : p ∈ closure half) (h0 : p ≠ pt 0) (h1 : p ≠ pole) :
    lg p ∈ Sclosed ∧ logPoint (lg p) = p := by
  have h2 : pt (value p) = p := N17_2Chart.pt_value h1
  have h3 : value p ≠ 0 := fun e => h0 (by rw [← h2, e])
  have h4 : 0 ≤ (value p).im := by
    rw [← h2] at hp
    exact im_nonneg_of_mem hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold lg
    rw [Complex.log_im]
    exact Complex.arg_nonneg_iff.2 h4
  · unfold lg
    rw [Complex.log_im]
    exact Complex.arg_le_pi _
  · show pt (Complex.exp (Complex.log (value p))) = p
    rw [Complex.exp_log h3, h2]

theorem lg_logPoint {z : ℂ} (hz : z ∈ Sclosed) : lg (logPoint z) = z := by
  show Complex.log (Complex.exp z) = z
  exact Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2

theorem lg_bank {s : Side} {t : ℝ} (ht : 0 < s.sign * t) : (lg (realPt t)).im = bankCoord s := by
  show (Complex.log (t : ℂ)).im = _
  rw [Complex.log_im]
  cases s
  · have h : t < 0 := by simpa [Side.sign] using ht
    rw [Complex.arg_ofReal_of_neg h]
    simp [bankCoord, Side.select]
  · have h : 0 < t := by simpa [Side.sign] using ht
    rw [Complex.arg_ofReal_of_nonneg h.le]
    simp [bankCoord, Side.select]

theorem continuousOn_lg : ContinuousOn lg (closure half \ {pt 0, pole}) := by
  rintro p ⟨hp, hn⟩
  have h1 : p ≠ pole := fun e => hn (Or.inr e)
  have h2 : pt (value p) = p := N17_2Chart.pt_value h1
  have h3 : value p ≠ 0 := fun e => hn (Or.inl (by rw [← h2, e]))
  have hv : ContinuousAt value p := by
    rw [← h2]
    exact SphereRiemann.continuousAt_value _
  have hl : ContinuousWithinAt Complex.log {z : ℂ | 0 ≤ z.im} (value p) := by
    by_cases hs : value p ∈ Complex.slitPlane
    · exact (continuousAt_clog hs).continuousWithinAt
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine Complex.continuousWithinAt_log_of_re_neg_of_im_zero (lt_of_le_of_ne hs.1 fun e => h3 ?_)
        hs.2
      exact Complex.ext e hs.2
  refine hl.comp hv.continuousWithinAt ?_
  rintro q ⟨hq, hqn⟩
  have h4 : pt (value q) = q := N17_2Chart.pt_value fun e => hqn (Or.inr e)
  rw [← h4] at hq
  exact im_nonneg_of_mem hq

/-- The points of the strip that the chart sends near `x`. -/
def nearArea (Φ : SphereMap) (x v : ℝ) : Set ℂ :=
  {z ∈ Sclosed | Φ (logPoint z) ∈ pt '' closedBall (x : ℂ) v}

theorem isClosed_Sclosed : IsClosed Sclosed :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le Complex.continuous_im continuous_const)

theorem continuousOn_read {Φ : SphereMap} (h : Cht Φ) :
    ContinuousOn (fun z => Φ (logPoint z)) Sclosed :=
  h.cont.comp continuous_logPoint.continuousOn fun _ hz => logPoint_mem hz

theorem isClosed_nearArea {Φ : SphereMap} (h : Cht Φ) (x v : ℝ) : IsClosed (nearArea Φ x v) := by
  have h1 : IsClosed (pt '' closedBall (x : ℂ) v) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  exact (continuousOn_read h).preimage_isClosed_of_isClosed isClosed_Sclosed h1

/-- **The joining clause.** -/
theorem joining {Φ : SphereMap} (h : Cht Φ) {s : Side} {x v r : ℝ} (hvr : v < r)
    (hout : ∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) → Φ p ∉ pt '' ball (x : ℂ) r) :
    ∀ z ∈ nearArea Φ x v, ∃ y ∈ nearArea Φ x v, y.im = bankCoord s.opp ∧
      y ∈ connectedComponentIn (nearArea Φ x v) z := by
  have hsub : pt '' closedBall (x : ℂ) v ⊆ pt '' ball (x : ℂ) r :=
    image_mono (closedBall_subset_ball hvr)
  rintro z ⟨hzS, hz⟩
  by_cases hb : z.im = bankCoord s
  · exact (hout _ (logPoint_mem hzS) (Or.inr (Or.inr (logPoint_bank hb))) (hsub hz)).elim
  by_cases hb' : z.im = bankCoord s.opp
  · exact ⟨z, ⟨hzS, hz⟩, hb', mem_connectedComponentIn ⟨hzS, hz⟩⟩
  have hzo : z ∈ Sopen := by
    have h0 : z.im ≠ 0 ∧ z.im ≠ π := by
      cases s <;> simp only [bankCoord, Side.select, Side.opp, reduceCtorEq, ite_true, ite_false] at hb hb'
      · exact ⟨hb', hb⟩
      · exact ⟨hb, hb'⟩
    exact ⟨lt_of_le_of_ne hzS.1 h0.1.symm, lt_of_le_of_ne hzS.2 h0.2⟩
  obtain ⟨ζ, hζ, hζe⟩ := hz
  have hph : logPoint z ∈ half := ⟨_, logPoint_half hzo, rfl⟩
  set γ : ℝ → ℂ := fun t => ζ + (t : ℂ) * ((x : ℂ) - ζ) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (x : ℂ) v := fun t ht => by
    rw [mem_closedBall, dist_eq_norm] at hζ ⊢
    have e : γ t - x = ((1 - t : ℝ) : ℂ) * (ζ - x) := by simp only [hγ]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    nlinarith [norm_nonneg (ζ - (x : ℂ)), ht.1, ht.2]
  set V := Φ '' half with hV
  set A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | pt (γ t) ∉ V} with hA
  have hAc : IsClosed A := by
    have h1 : IsClosed {t | pt (γ t) ∉ V} :=
      (h.isOpen_image.isClosed_compl).preimage (OnePoint.continuous_coe.comp hγc)
    exact isClosed_Icc.inter h1
  have hA1 : (1 : ℝ) ∈ A := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun hm => ?_⟩
    have e : γ 1 = (x : ℂ) := by simp only [hγ]; push_cast; ring
    rw [e] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have := h.up hq
    rw [hqe] at this
    exact realPt_not_half x this
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf A with hT
  have hTA : T ∈ A := hAc.csInf_mem ⟨1, hA1⟩ hAb
  have hlt : ∀ t ∈ Ico 0 T, pt (γ t) ∈ V := fun t ht => by
    by_contra hn
    exact absurd (csInf_le hAb (show t ∈ A from ⟨⟨ht.1, ht.2.le.trans hTA.1.2⟩, hn⟩))
      (not_le.2 ht.2)
  have h0V : pt (γ 0) ∈ V := by
    have e : γ 0 = ζ := by simp [hγ]
    rw [e, show pt ζ = Φ (logPoint z) from hζe]
    exact ⟨_, hph, rfl⟩
  have hT0 : 0 < T := lt_of_le_of_ne hTA.1.1 fun e => hTA.2 (e ▸ h0V)
  set K := Φ '' closure half with hK
  have hKc : IsClosed K := (isClosed_closure.isCompact.image_of_continuousOn h.cont).isClosed
  have hin : ∀ t ∈ Icc 0 T, pt (γ t) ∈ K := by
    have h1 : closure (Ico 0 T) ⊆ {t | pt (γ t) ∈ K} :=
      closure_minimal (fun t ht => image_mono subset_closure (hlt t ht))
        (hKc.preimage (OnePoint.continuous_coe.comp hγc))
    rw [closure_Ico hT0.ne] at h1
    exact h1
  set β : ℝ → Sph := fun t => InverseOn Φ (closure half) (pt (γ t)) with hβ
  have hβs : ∀ t ∈ Icc 0 T, β t ∈ closure half ∧ Φ (β t) = pt (γ t) := fun t ht =>
    N14_1.inverseOn_spec (hin t ht)
  have hβc : ContinuousOn β (Icc 0 T) :=
    (N14_1.continuousOn_inverseOn isClosed_closure.isCompact h.cont h.inj).comp
      (OnePoint.continuous_coe.comp hγc).continuousOn hin
  have hbb : ∀ t ∈ Icc 0 T, Φ (β t) ∈ pt '' closedBall (x : ℂ) v := fun t ht => by
    rw [(hβs t ht).2]
    exact ⟨_, hγb t ⟨ht.1, ht.2.trans hTA.1.2⟩, rfl⟩
  have hne : ∀ t ∈ Icc 0 T, β t ≠ pt 0 ∧ β t ≠ pole := fun t ht =>
    ⟨fun e => hout _ (hβs t ht).1 (Or.inl e) (hsub (hbb t ht)),
      fun e => hout _ (hβs t ht).1 (Or.inr (Or.inl e)) (hsub (hbb t ht))⟩
  have hlgs : ∀ t ∈ Icc 0 T, lg (β t) ∈ Sclosed ∧ logPoint (lg (β t)) = β t := fun t ht =>
    lg_spec (hβs t ht).1 (hne t ht).1 (hne t ht).2
  have hZc : ContinuousOn (fun t => lg (β t)) (Icc 0 T) :=
    continuousOn_lg.comp hβc fun t ht => ⟨(hβs t ht).1, by
      rintro (e | e)
      · exact (hne t ht).1 e
      · exact (hne t ht).2 e⟩
  have hZp : IsPreconnected ((fun t => lg (β t)) '' Icc 0 T) := isPreconnected_Icc.image _ hZc
  have hZs : (fun t => lg (β t)) '' Icc 0 T ⊆ nearArea Φ x v := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(hlgs t ht).1, ?_⟩
    show Φ (logPoint (lg (β t))) ∈ _
    rw [(hlgs t ht).2]
    exact hbb t ht
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
  have hz0 : lg (β 0) = z := by
    have e : β 0 = logPoint z := by
      refine h.inj (hβs 0 h0T).1 (logPoint_mem hzS) ?_
      rw [(hβs 0 h0T).2, ← hζe]
      simp [hγ, pt]
    rw [e, lg_logPoint hzS]
  refine ⟨lg (β T), hZs ⟨T, hTT, rfl⟩, ?_, ?_⟩
  · have h1 : β T ∉ half := fun hm => hTA.2 (by rw [← (hβs T hTT).2]; exact ⟨_, hm, rfl⟩)
    rcases closed_cases (hβs T hTT).1 with h2 | h2 | ⟨t, h2⟩
    · exact absurd h2 h1
    · exact absurd h2 (hne T hTT).2
    · rw [h2]
      refine lg_bank ?_
      have h3 : t ≠ 0 := fun e => (hne T hTT).1 (by rw [h2, e, realPt_zero])
      rw [sign_opp, neg_mul, neg_pos]
      refine lt_of_le_of_ne (not_lt.1 fun h4 => ?_) (mul_ne_zero (by cases s <;> norm_num [Side.sign]) h3)
      exact hout _ (hβs T hTT).1 (Or.inr (Or.inr (h2 ▸ ⟨t, h4, rfl⟩))) (hsub (hbb T hTT))
  · exact hZp.subset_connectedComponentIn ⟨0, h0T, hz0⟩ hZs ⟨T, hTT, rfl⟩

end IGBlueprint.Lib.N9_3Fin
