import IGBlueprint.Lib.N36_3Time
import IGBlueprint.Lib.N36_3Change
import IGBlueprint.Lib.N36_3GapField
import IGBlueprint.Lib.N36_3Agree
import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N7_4PassChart
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N24_1SurvivorCond

/-!
Two probes read one branch until one of them is cut off (the hypothesis `PairAgree`). The curves
agree by 35.3, so one path is a time change of the other (`timeChange_of_agree`); the gap ends then
agree by the change of the target in the radial flow (`change_of_target`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadGen
open IGBlueprint.Lib.ChartPath (GapOn kg)

/-! ### The Cayley maps of a target -/

def cay (u z : ℂ) : ℂ := (u - z * (starRingEnd ℂ) u) / (1 - z)

def icay (u m : ℂ) : ℂ := (m - u) / (m - (starRingEnd ℂ) u)

theorem diskToHalf_pt (u z : ℂ) :
    diskToHalf u (pt z) = if z = 1 then pole else pt (cay u z) := rfl

theorem one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h, norm_one] at hz
  exact lt_irrefl _ hz

theorem ne_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : z ≠ 1 := fun h => by
  rw [h, norm_one] at hz
  exact lt_irrefl _ hz

theorem sub_star_ne {u m : ℂ} (hu : 0 < u.im) (hm : 0 < m.im) : m - (starRingEnd ℂ) u ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem sub_self_star_ne {u : ℂ} (hu : 0 < u.im) : u - (starRingEnd ℂ) u ≠ 0 :=
  sub_star_ne hu hu

theorem cay_im_pos {u z : ℂ} (hu : 0 < u.im) (hz : ‖z‖ < 1) : 0 < (cay u z).im := by
  have h1 := one_sub_ne hz
  have hn : 0 < normSq (1 - z) := normSq_pos.2 h1
  have hz1 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have e : (cay u z).im = u.im * (1 - normSq z) / normSq (1 - z) := by
    rw [cay, div_im, div_sub_div_same]
    congr 1
    simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im, normSq_apply]
    ring
  rw [e]
  exact div_pos (mul_pos hu (by linarith)) hn

theorem icay_norm_lt {u m : ℂ} (hu : 0 < u.im) (hm : 0 < m.im) : ‖icay u m‖ < 1 := by
  have h0 := sub_star_ne hu hm
  rw [icay, norm_div, div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, conj_re, conj_im]
  nlinarith [mul_pos hu hm]

theorem icay_cay {u z : ℂ} (hu : 0 < u.im) (hz : z ≠ 1) : icay u (cay u z) = z := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
  have hd := sub_self_star_ne hu
  have a : cay u z - u = z * (u - (starRingEnd ℂ) u) / (1 - z) := by
    rw [cay, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
  have b : cay u z - (starRingEnd ℂ) u = (u - (starRingEnd ℂ) u) / (1 - z) := by
    rw [cay, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
  rw [icay, a, b, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ hd]

theorem cay_icay {u m : ℂ} (hu : 0 < u.im) (hm : m - (starRingEnd ℂ) u ≠ 0) :
    cay u (icay u m) = m := by
  have hd := sub_self_star_ne hu
  have a : 1 - icay u m = (u - (starRingEnd ℂ) u) / (m - (starRingEnd ℂ) u) := by
    rw [icay, eq_div_iff hm, sub_mul, div_mul_cancel₀ _ hm]; ring
  have b : u - icay u m * (starRingEnd ℂ) u =
      m * (u - (starRingEnd ℂ) u) / (m - (starRingEnd ℂ) u) := by
    rw [icay, eq_div_iff hm, sub_mul, mul_right_comm, div_mul_cancel₀ _ hm]; ring
  rw [cay, a, b, div_div_div_cancel_right₀ hm, mul_div_cancel_right₀ _ hd]

theorem differentiableOn_cay (u : ℂ) : DifferentiableOn ℂ (cay u) IGBlueprint.D := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa [IGBlueprint.D] using hz
  exact ((((differentiableAt_const u).sub (differentiableAt_id.mul_const _)).div
    ((differentiableAt_const _).sub differentiableAt_id) (one_sub_ne hz1))).differentiableWithinAt

theorem differentiableOn_icay {u : ℂ} (hu : 0 < u.im) :
    DifferentiableOn ℂ (icay u) {m | 0 < m.im} := by
  intro m hm
  exact ((differentiableAt_id.sub_const u).div (differentiableAt_id.sub_const _)
    (sub_star_ne hu hm)).differentiableWithinAt

theorem diskToHalf_pt_inj {u y z : ℂ} (hu : 0 < u.im)
    (h : diskToHalf u (pt y) = diskToHalf u (pt z)) : y = z := by
  rw [diskToHalf_pt, diskToHalf_pt] at h
  split_ifs at h with hy hz hz
  · rw [hy, hz]
  · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact absurd h (OnePoint.coe_ne_infty _)
  · have e : cay u y = cay u z := OnePoint.coe_injective h
    have := congrArg (icay u) e
    rwa [icay_cay hu hy, icay_cay hu hz] at this

/-! ### Components -/

theorem image_cc_of_invOn {f g : ℂ → ℂ} {A B : Set ℂ} (hf : ContinuousOn f A)
    (hg : ContinuousOn g B) (hfAB : MapsTo f A B) (hgBA : MapsTo g B A)
    (hgf : ∀ a ∈ A, g (f a) = a) (hfg : ∀ b ∈ B, f (g b) = b) {x : ℂ} (hx : x ∈ A) :
    f '' connectedComponentIn A x = connectedComponentIn B (f x) := by
  refine Subset.antisymm ?_ fun b hb => ?_
  · refine (isPreconnected_connectedComponentIn.image f
      (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_
    exact image_subset_iff.2 fun a ha => hfAB (connectedComponentIn_subset _ _ ha)
  · have hC : g '' connectedComponentIn B (f x) ⊆ connectedComponentIn A x := by
      refine (isPreconnected_connectedComponentIn.image g
        (hg.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
        ⟨f x, mem_connectedComponentIn (hfAB hx), hgf x hx⟩ ?_
      exact image_subset_iff.2 fun a ha => hgBA (connectedComponentIn_subset _ _ ha)
    exact ⟨g b, hC ⟨b, hb, rfl⟩, hfg b (connectedComponentIn_subset _ _ hb)⟩

theorem cc_image_pt {S : Set ℂ} {x : ℂ} (hx : x ∈ S) :
    connectedComponentIn (pt '' S) (pt x) = pt '' connectedComponentIn S x := by
  have hinj : Function.Injective pt := OnePoint.coe_injective
  refine Subset.antisymm ?_ ?_
  · set C := connectedComponentIn (pt '' S) (pt x) with hC
    have hCS : C ⊆ pt '' S := connectedComponentIn_subset _ _
    have himg : pt '' (pt ⁻¹' C) = C :=
      image_preimage_eq_of_subset (hCS.trans (image_subset_range _ _))
    have hpre : IsPreconnected (pt ⁻¹' C) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
      change IsPreconnected (pt '' (pt ⁻¹' C))
      rw [himg]
      exact isPreconnected_connectedComponentIn
    have hsub : pt ⁻¹' C ⊆ connectedComponentIn S x := by
      refine hpre.subset_connectedComponentIn
        (mem_connectedComponentIn (mem_image_of_mem pt hx)) fun z hz => ?_
      obtain ⟨y, hy, e⟩ := hCS hz
      exact hinj e ▸ hy
    rw [← himg]
    exact image_mono hsub
  · exact (isPreconnected_connectedComponentIn.image pt
      OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ (image_mono (connectedComponentIn_subset _ _))

/-! ### The branch of one probe -/

/-- What holds almost surely for the radial branch of the probe `u`. -/
structure GoodBranch (a : CircleWord) (j : a.Idx) (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  tip : Tendsto r.tip atTop (𝓝 0)
  W : Continuous r.W
  V : Continuous (r.V j.val)
  W0 : r.W 0 = a.w
  V0 : r.V j.val 0 = a.v j
  gap : ∀ T : ℝ≥0, GapOn (fun s => r.W s.toNNReal) (fun s => r.gap a j s.toNNReal) T

theorem ae_goodBranch {K : ℝ} (hK : 0 < K) {w : Word} {u : ℂ} (hG : interiorGraph K w u)
    (j : (w.circular K u).Idx) :
    ∀ᵐ h ∂w.field K, GoodBranch (w.circular K u) j (radialTarget K w u h) := by
  have hr := N24_1.ae_radial_solves_all (μ := 0) hK hG.1
  have hlaw := radialTarget_law hK hG
  rw [HasLawOn] at hlaw
  rw [← hlaw.2] at hr
  filter_upwards [ae_of_ae_map hlaw.1 hr, hG.2.2.2.2.2] with h hh hl
  exact ⟨hl.1, hl.2.1, hl.2.2, hh.2.1, hh.2.2.1 _, hh.2.2.2.1, hh.2.2.2.2.1 j,
    fun T => hh.2.2.2.2.2 j T (by rw [hl.1]; exact le_top)⟩

theorem GoodBranch.tip_continuous {a : CircleWord} {j : a.Idx} {r : Radial}
    (h : GoodBranch a j r) : Continuous r.tip := by
  rw [← continuousOn_univ]
  refine h.valid.1.mono fun t _ => ?_
  show (t : ℝ≥0∞) < r.life
  rw [h.life]
  exact ENNReal.coe_lt_top

theorem GoodBranch.domain {a : CircleWord} {j : a.Idx} {r : Radial} (h : GoodBranch a j r)
    (s : ℝ≥0) :
    radialDomain r.W s = connectedComponentIn (IGBlueprint.D \ radialTip r.W '' Icc 0 s) 0 :=
  (h.valid.2 s (by rw [h.life]; exact ENNReal.coe_lt_top)).2.2.2.2.2

/-- The branch of the probe `u`, exchanged. -/
def exPos (K : ℝ) (w : Word) (h : HField) (u : ℂ) (s : ℝ≥0) : Sph := exchange (pos K w h u s)

def exchangeHomeo : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := N3_2.exchange_exchange
  right_inv := N3_2.exchange_exchange
  continuous_toFun := N17_2Rev.continuous_exchange
  continuous_invFun := N17_2Rev.continuous_exchange

theorem exchange_inj : Function.Injective exchange := exchangeHomeo.injective

theorem exchange_image_half : exchange '' half = half :=
  N7_4.stripChart_exchange.1.1.1.2.2.1.image_eq

section Branch

variable {K : ℝ} {w : Word} {h : HField} {u : ℂ} {a : CircleWord} {j : a.Idx}

theorem continuous_exPos (hu : 0 < u.im) (hg : GoodBranch a j (radialTarget K w u h)) :
    Continuous (exPos K w h u) :=
  N17_2Rev.continuous_exchange.comp
    ((N59_2.diskToHalf_continuous hu).comp (OnePoint.continuous_coe.comp hg.tip_continuous))

theorem diskToHalf_pt_zero (u : ℂ) : diskToHalf u (pt 0) = pt u := by
  rw [diskToHalf_pt, if_neg zero_ne_one]
  simp [cay]

theorem tendsto_exPos (hu : 0 < u.im) (hg : GoodBranch a j (radialTarget K w u h)) :
    Tendsto (exPos K w h u) atTop (𝓝 (exchange (pt u))) := by
  have hc : Continuous fun z : ℂ => exchange (diskToHalf u (pt z)) :=
    N17_2Rev.continuous_exchange.comp
      ((N59_2.diskToHalf_continuous hu).comp OnePoint.continuous_coe)
  have := (hc.tendsto 0).comp hg.tip
  rwa [diskToHalf_pt_zero] at this

theorem exPos_not_const (hu : 0 < u.im) (hg : GoodBranch a j (radialTarget K w u h))
    (s t : ℝ≥0) (hst : s < t) : ∃ x ∈ Icc s t, exPos K w h u x ≠ exPos K w h u s := by
  obtain ⟨x, hx, hne⟩ := tip_not_const hg.life hg.valid hst
  exact ⟨x, hx, fun e => hne (diskToHalf_pt_inj hu (exchange_inj e))⟩

theorem branch_curve (hu : 0 < u.im) (hg : GoodBranch a j (radialTarget K w u h)) :
    (targetBranch K w (pt u) h).map exchange =
      Curve.ofFun (squeeze (exPos K w h u) (exchange (pt u))) := by
  have h0 : pt u ≠ pt 0 := fun e => by
    have : u = 0 := OnePoint.coe_injective e
    rw [this] at hu
    exact lt_irrefl _ hu
  have h1 : pt u ≠ pole := OnePoint.coe_ne_infty _
  have h2 : pt u ∈ half := mem_image_of_mem pt hu
  have h3 : targetBranch K w (pt u) h = interiorTarget K w u h := by
    rw [targetBranch, if_neg h0, if_neg h1, if_pos h2]
    rfl
  set r := radialTarget K w u h with hr
  have hc : ContinuousOn (squeeze (fun s => pt (r.tip s)) (pt 0)) unitInterval :=
    continuousOn_squeeze (OnePoint.continuous_coe.comp hg.tip_continuous)
      ((OnePoint.continuous_coe.tendsto _).comp hg.tip)
  have hd := N59_2.diskToHalf_continuous (show u ∈ IGBlueprint.H from hu)
  have hpath : r.path = Curve.ofFun (squeeze (fun s => pt (r.tip s)) (pt 0)) := rfl
  rw [h3, interiorTarget, ← hr, hpath, N5_2.map_ofFun hc hd,
    N5_2.map_ofFun (F := diskToHalf u ∘ squeeze (fun s => pt (r.tip s)) (pt 0))
      (hd.comp_continuousOn hc) N17_2Rev.continuous_exchange]
  congr 1
  funext x
  simp only [Function.comp_apply, squeeze]
  split_ifs
  · rfl
  · rw [diskToHalf_pt_zero]

end Branch

/-! ### The pair -/

theorem cis_two_pi : cis (2 * π) = 1 := by
  rw [cis]
  push_cast
  exact exp_two_pi_mul_I

theorem cay_domain {x : ℂ} (hx : 0 < x.im) {r : Radial} {Pu : Set Sph} {τ : ℝ≥0}
    (himgr : (fun q : ℝ≥0 => diskToHalf x (pt (r.tip q))) '' Icc 0 τ = Pu) (hxP : pt x ∉ Pu)
    (hdomr : radialDomain r.W τ =
      connectedComponentIn (IGBlueprint.D \ radialTip r.W '' Icc 0 τ) 0) :
    cay x '' radialDomain r.W τ = connectedComponentIn {m : ℂ | 0 < m.im ∧ pt m ∉ Pu} x ∧
      radialDomain r.W τ ⊆ IGBlueprint.D := by
  have hD : ∀ z : ℂ, z ∈ IGBlueprint.D ↔ ‖z‖ < 1 := fun z => by simp [IGBlueprint.D]
  set Ω : Set ℂ := {m | 0 < m.im ∧ pt m ∉ Pu} with hΩ
  set A := IGBlueprint.D \ radialTip r.W '' Icc 0 τ with hA'
  have hfAB : MapsTo (cay x) A Ω := by
    intro z hz
    have hz1 := (hD z).1 hz.1
    refine ⟨cay_im_pos hx hz1, fun hm => hz.2 ?_⟩
    rw [← himgr] at hm
    obtain ⟨q, hq, e⟩ := hm
    have e' : diskToHalf x (pt (r.tip q)) = diskToHalf x (pt z) := by
      refine e.trans ?_
      rw [diskToHalf_pt x z, if_neg (ne_one_of_norm_lt hz1)]
    exact ⟨q, hq, diskToHalf_pt_inj hx e'⟩
  have hgBA : MapsTo (icay x) Ω A := by
    intro m hm
    have hn := icay_norm_lt hx hm.1
    refine ⟨(hD _).2 hn, fun hmem' => hm.2 ?_⟩
    obtain ⟨q, hq, e⟩ := hmem'
    rw [← himgr]
    refine ⟨q, hq, ?_⟩
    change diskToHalf x (pt (radialTip r.W q)) = pt m
    rw [e, diskToHalf_pt, if_neg (ne_one_of_norm_lt hn),
      cay_icay hx (sub_star_ne hx hm.1)]
  have h0A : (0 : ℂ) ∈ A := by
    refine ⟨(hD _).2 (by simp), fun h0 => hxP ?_⟩
    obtain ⟨q, hq, e⟩ := h0
    rw [← himgr]
    refine ⟨q, hq, ?_⟩
    change diskToHalf x (pt (radialTip r.W q)) = pt x
    rw [e, diskToHalf_pt_zero]
  have hcay0 : cay x 0 = x := by simp [cay]
  have himage := image_cc_of_invOn (f := cay x) (g := icay x) (A := A) (B := Ω)
    ((differentiableOn_cay x).continuousOn.mono diff_subset)
    ((differentiableOn_icay hx).continuousOn.mono fun m hm => hm.1)
    hfAB hgBA
    (fun z hz => icay_cay hx (ne_one_of_norm_lt ((hD z).1 hz.1)))
    (fun m hm => cay_icay hx (sub_star_ne hx hm.1)) h0A
  rw [hcay0] at himage
  rw [hdomr]
  exact ⟨himage, (connectedComponentIn_subset _ _).trans diff_subset⟩

theorem half_diff_eq (Pu : Set Sph) : half \ Pu = pt '' {m : ℂ | 0 < m.im ∧ pt m ∉ Pu} := by
  ext p
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hp⟩
    exact ⟨m, ⟨hm, hp⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm.1, rfl⟩, hm.2⟩

/-- The component of the target in the half plane is the Cayley image of the radial domain. -/
theorem cc_half {x : ℂ} (hx : 0 < x.im) {r : Radial} {Pu : Set Sph} {τ : ℝ≥0}
    (himgr : (fun q : ℝ≥0 => diskToHalf x (pt (r.tip q))) '' Icc 0 τ = Pu) (hxP : pt x ∉ Pu)
    (hdomr : radialDomain r.W τ =
      connectedComponentIn (IGBlueprint.D \ radialTip r.W '' Icc 0 τ) 0) :
    connectedComponentIn (half \ Pu) (pt x) = pt '' (cay x '' radialDomain r.W τ) := by
  have hxΩ : x ∈ {m : ℂ | 0 < m.im ∧ pt m ∉ Pu} := ⟨hx, hxP⟩
  rw [half_diff_eq, cc_image_pt hxΩ, (cay_domain hx himgr hxP hdomr).1]

theorem pairData_of_good {K : ℝ} {w : Word} {i : ℕ} {h : HField} {u v : ℂ}
    (hu : 0 < u.im) (hv : 0 < v.im) {a b : CircleWord} {ja : a.Idx} {jb : b.Idx}
    (hja : ja.val = i) (hjb : jb.val = i) (hta : a.turns ja = 0) (htb : b.turns jb = 0)
    (hgu : GoodBranch a ja (radialTarget K w u h)) (hgv : GoodBranch b jb (radialTarget K w v h))
    (hinit : (a.v ja - a.w = 2 * π ∧ b.v jb - b.w = 2 * π) ∨
      ((a.v ja = 2 * π ∧ a.v ja - a.w ∈ Ioo 0 (2 * π)) ∧
        (b.v jb = 2 * π ∧ b.v jb - b.w ∈ Ioo 0 (2 * π))))
    (hA : agreeToSplit half (exchange (pt u)) (exchange (pt v))
      ((targetBranch K w (pt u) h).map exchange) ((targetBranch K w (pt v) h).map exchange))
    (t : ℝ≥0)
    (hmem : pt v ∈ connectedComponentIn (half \ pos K w h u '' Icc 0 t) (pt u)) :
    ∃ σ : ℝ≥0 → ℝ≥0, ContinuousOn σ (Icc 0 t) ∧ MonotoneOn σ (Icc 0 t) ∧ σ 0 = 0 ∧
      (∀ s ≤ t, pos K w h u s = pos K w h v (σ s) ∧
        (gapAt (radialTarget K w u h) i s = 0 ↔ gapAt (radialTarget K w v h) i (σ s) = 0) ∧
        (gapAt (radialTarget K w u h) i s = fullTurn ↔
          gapAt (radialTarget K w v h) i (σ s) = fullTurn) ∧
        (gapAt (radialTarget K w u h) i s ∈ Ioo 0 fullTurn ↔
          gapAt (radialTarget K w v h) i (σ s) ∈ Ioo 0 fullTurn)) ∧
      (0 < t → ∀ s ≤ t, ∃ l α : ℂ, ‖l‖ = 1 ∧ ‖α‖ < 1 ∧
        (∀ z ∈ radialDomain (radialTarget K w u h).W s,
          icay v (cay u z) ∈ radialDomain (radialTarget K w v h).W (σ s) ∧
          radialMap (radialTarget K w v h).W (σ s) (icay v (cay u z)) =
            l * diskMob α (radialMap (radialTarget K w u h).W s z)) ∧
        cis ((radialTarget K w v h).W (σ s) + (radialTarget K w v h).gap b jb (σ s)) =
          l * diskMob α (cis ((radialTarget K w u h).W s +
            (radialTarget K w u h).gap a ja s))) := by
  set r1 := radialTarget K w u h with hr1
  set r2 := radialTarget K w v h with hr2
  set P := pos K w h u '' Icc 0 t with hP
  have hne : (connectedComponentIn (half \ P) (pt u)).Nonempty := ⟨_, hmem⟩
  have huP : pt u ∈ half \ P := connectedComponentIn_nonempty_iff.1 hne
  have hvP : pt v ∈ half \ P := connectedComponentIn_subset _ _ hmem
  have himg : exPos K w h u '' Icc 0 t = exchange '' P := by
    rw [hP, image_image]
    rfl
  have hdiff : half \ exchange '' P = exchange '' (half \ P) := by
    rw [image_diff exchange_inj, exchange_image_half]
  rw [branch_curve hu hgu, branch_curve hv hgv] at hA
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ :=
    timeChange_of_agree (continuous_exPos hu hgu) (continuous_exPos hv hgv)
      (tendsto_exPos hu hgu) (tendsto_exPos hv hgv)
      (exPos_not_const hu hgu) (exPos_not_const hv hgv) hA t
      (by rw [himg, exchange_inj.mem_set_image]; exact huP.2)
      (by rw [himg, exchange_inj.mem_set_image]; exact hvP.2)
      (by
        refine ⟨exchange '' connectedComponentIn (half \ P) (pt u),
          ⟨exchange (pt u), ?_, ?_⟩, ?_, ?_⟩
        · rw [himg, hdiff]; exact mem_image_of_mem _ huP
        · rw [himg, hdiff]
          exact exchangeHomeo.image_connectedComponentIn huP
        · exact subset_closure (mem_image_of_mem _ (mem_connectedComponentIn huP))
        · exact subset_closure (mem_image_of_mem _ hmem))
  have hpos : ∀ s ≤ t, pos K w h u s = pos K w h v (σ s) := fun s hs =>
    exchange_inj (hσ s hs)
  -- the change of the target
  set μ : ℂ → ℂ := fun z => icay v (cay u z) with hμ
  set ν : ℂ → ℂ := fun z => icay u (cay v z) with hν
  have hD : ∀ z : ℂ, z ∈ IGBlueprint.D ↔ ‖z‖ < 1 := fun z => by simp [IGBlueprint.D]
  have hmapD : ∀ {x y : ℂ}, 0 < x.im → 0 < y.im →
      MapsTo (fun z => icay y (cay x z)) IGBlueprint.D IGBlueprint.D := fun hx hy z hz =>
    (hD _).2 (icay_norm_lt hy (cay_im_pos hx ((hD z).1 hz)))
  have hinv : ∀ {x y : ℂ}, 0 < x.im → 0 < y.im → ∀ z ∈ IGBlueprint.D,
      icay x (cay y (icay y (cay x z))) = z := by
    intro x y hx hy z hz
    have hz1 := (hD z).1 hz
    rw [cay_icay hy (sub_star_ne hy (cay_im_pos hx hz1)), icay_cay hx (ne_one_of_norm_lt hz1)]
  have hμD : BijOn μ IGBlueprint.D IGBlueprint.D :=
    InvOn.bijOn (f' := ν) ⟨fun z hz => hinv hu hv z hz, fun z hz => hinv hv hu z hz⟩
      (hmapD hu hv) (hmapD hv hu)
  have hμd : DifferentiableOn ℂ μ IGBlueprint.D :=
    (differentiableOn_icay hv).comp (differentiableOn_cay u) fun z hz =>
      cay_im_pos hu ((hD z).1 hz)
  have hdom : ∀ s ≤ t, BijOn μ (radialDomain r1.W s) (radialDomain r2.W (σ s)) := by
    intro s hs
    set Pu := pos K w h u '' Icc 0 s with hPu
    have hPuP : Pu ⊆ P := image_mono (Icc_subset_Icc le_rfl hs)
    have hσs : σ '' Icc 0 s = Icc 0 (σ s) := by
      have h0 := ContinuousOn.image_Icc_of_monotoneOn (zero_le : (0 : ℝ≥0) ≤ s)
        (hσc.mono (Icc_subset_Icc le_rfl hs)) (hσm.mono (Icc_subset_Icc le_rfl hs))
      rwa [hσ0] at h0
    have hPv : pos K w h v '' Icc 0 (σ s) = Pu := by
      rw [← hσs, image_image, hPu]
      exact image_congr fun x hx => (hpos x (hx.2.trans hs)).symm
    set Ω : Set ℂ := {m | 0 < m.im ∧ pt m ∉ Pu} with hΩ
    have h1 := cay_domain hu (r := r1) (Pu := Pu) (τ := s) rfl (fun hm => huP.2 (hPuP hm))
      (hgu.domain s)
    have h2 := cay_domain hv (r := r2) hPv (fun hm => hvP.2 (hPuP hm)) (hgv.domain (σ s))
    have hvΩ : v ∈ connectedComponentIn Ω u := by
      have huΩ : u ∈ Ω := ⟨hu, fun hm => huP.2 (hPuP hm)⟩
      have h3 : pt v ∈ connectedComponentIn (half \ Pu) (pt u) :=
        connectedComponentIn_mono _ (diff_subset_diff_right hPuP) hmem
      rw [half_diff_eq, cc_image_pt huΩ] at h3
      obtain ⟨y, hy, e⟩ := h3
      have : y = v := OnePoint.coe_injective e
      rwa [this] at hy
    have hcc : connectedComponentIn Ω u = connectedComponentIn Ω v :=
      connectedComponentIn_eq hvΩ
    have himage : μ '' radialDomain r1.W s = radialDomain r2.W (σ s) := by
      have e : μ '' radialDomain r1.W s = icay v '' (cay u '' radialDomain r1.W s) := by
        rw [image_image]
      rw [e, h1.1, hcc, ← h2.1, image_image]
      refine (image_congr fun z hz => ?_).trans (image_id _)
      exact icay_cay hv (ne_one_of_norm_lt ((hD z).1 (h2.2 hz)))
    rw [← himage]
    exact (hμD.injOn.mono h1.2).bijOn_image
  -- the gaps
  have hX : ∀ {c : CircleWord} {j : c.Idx} {r : Radial}, c.turns j = 0 → GoodBranch c j r →
      (∀ s, r.gap c j s = r.V j.val s - r.W s) ∧ Continuous (r.gap c j) := by
    intro c j r htj hg
    have e : ∀ s, r.gap c j s = r.V j.val s - r.W s := fun s => by
      simp [Radial.gap, CircleWord.offset, htj]
    exact ⟨e, by rw [funext e]; exact hg.V.sub hg.W⟩
  have hsol : ∀ {c : CircleWord} {j : c.Idx} {r : Radial}, GoodBranch c j r → ∀ T : ℝ≥0,
      (∀ s ≤ T, r.W s + r.gap c j s = (r.W 0 + r.gap c j 0) + cotInt (r.gap c j) s) ∧
        (∀ᵐ x ∂volume.restrict (Icc 0 (T : ℝ)), r.gap c j x.toNNReal ∈ Ioo 0 (2 * π)) ∧
        IntervalIntegrable (fun x : ℝ => Real.cot (r.gap c j x.toNNReal / 2)) volume 0 T := by
    intro c j r hg T
    have hG := hg.gap T
    refine ⟨fun s hs => ?_, (ae_restrict_iff' measurableSet_Icc).2 hG.ae, hG.kint⟩
    have h1 := hG.eq (s : ℝ) ⟨s.2, hs⟩
    simp only [kg, Real.toNNReal_coe, Real.toNNReal_zero] at h1
    have h2 : cotInt (r.gap c j) s =
        ∫ x in (0 : ℝ)..s, Real.cot (r.gap c j x.toNNReal / 2) := rfl
    rw [h2, h1]
    ring
  have hXa := hX hta hgu
  have hXb := hX htb hgv
  have h01 : r1.gap a ja 0 = a.v ja - a.w := by rw [hXa.1, hgu.V0, hgu.W0]
  have h02 : r2.gap b jb 0 = b.v jb - b.w := by rw [hXb.1, hgv.V0, hgv.W0]
  have hμ1 : Tendsto μ (𝓝[IGBlueprint.D] 1) (𝓝 1) := by
    set F : ℂ → ℂ := fun z => ((u - v) - z * ((starRingEnd ℂ) u - v)) /
      ((u - (starRingEnd ℂ) v) - z * ((starRingEnd ℂ) u - (starRingEnd ℂ) v)) with hF
    have hden : (u - (starRingEnd ℂ) v) - 1 * ((starRingEnd ℂ) u - (starRingEnd ℂ) v) =
        u - (starRingEnd ℂ) u := by ring
    have hFc : ContinuousAt F 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      rw [hden]
      exact sub_self_star_ne hu
    have hF1 : F 1 = 1 := by
      have hnum : (u - v) - 1 * ((starRingEnd ℂ) u - v) = u - (starRingEnd ℂ) u := by ring
      simp only [hF]
      rw [hden, hnum, div_self (sub_self_star_ne hu)]
    have h1 := hFc.tendsto.mono_left (nhdsWithin_le_nhds (s := IGBlueprint.D))
    rw [hF1] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 := (hD z).1 hz
    have h1z := one_sub_ne hz1
    have e1 : cay u z - v = ((u - v) - z * ((starRingEnd ℂ) u - v)) / (1 - z) := by
      rw [cay, eq_div_iff h1z, sub_mul, div_mul_cancel₀ _ h1z]; ring
    have e2 : cay u z - (starRingEnd ℂ) v = ((u - (starRingEnd ℂ) v) -
        z * ((starRingEnd ℂ) u - (starRingEnd ℂ) v)) / (1 - z) := by
      rw [cay, eq_div_iff h1z, sub_mul, div_mul_cancel₀ _ h1z]; ring
    simp only [hμ, hF, icay]
    rw [e1, e2, div_div_div_cancel_right₀ h1z]
  have hmain := change_of_target (W1 := r1.W) (W2 := r2.W) (X1 := r1.gap a ja)
    (X2 := r2.gap b jb) (t := t) (σ := σ) (μ := μ) (c1 := r1.W 0 + r1.gap a ja 0)
    (c2 := r2.W 0 + r2.gap b jb 0) hgu.W hgv.W hXa.2 hXb.2 hσc hσm hσ0 hμd hμD hdom
    (hsol hgu t).1 (hsol hgu t).2 (hsol hgv (σ t)).1 (hsol hgv (σ t)).2 (by
      rcases hinit with ⟨h1, h2⟩ | ⟨⟨h1, h1'⟩, h2, h2'⟩
      · exact Or.inl ⟨by rw [h01, h02, h1, h2], Or.inr (by rw [h01, h1])⟩
      · refine Or.inr ⟨?_, by rwa [h01], by rwa [h02]⟩
        have e1 : r1.W 0 + r1.gap a ja 0 = 2 * π := by
          rw [h01, hgu.W0, ← h1]; ring
        have e2 : r2.W 0 + r2.gap b jb 0 = 2 * π := by
          rw [h02, hgv.W0, ← h2]; ring
        rw [e1, e2, cis_two_pi]
        exact hμ1)
  refine ⟨σ, hσc, hσm, hσ0, fun s hs => ⟨hpos s hs, ?_⟩, fun ht s hs => ?_⟩
  swap
  · obtain ⟨l, α, hl, hα, hmap, hforce⟩ := hmain.2 ht s hs
    exact ⟨l, α, hl, hα, fun z hz => ⟨(hdom s hs).mapsTo hz, hmap z hz⟩, hforce⟩
  have hm := hmain.1 s hs
  have g1 : gapAt r1 i s = 2 * π - r1.gap a ja s := by
    rw [hXa.1, gapAt, fullTurn, hja]; ring
  have g2 : gapAt r2 i (σ s) = 2 * π - r2.gap b jb (σ s) := by
    rw [hXb.1, gapAt, fullTurn, hjb]; ring
  have hft : fullTurn = 2 * π := rfl
  rw [g1, g2, hft]
  have z1 : ∀ x : ℝ, 2 * π - x = 0 ↔ x = 2 * π := fun x =>
    ⟨fun e => by linarith, fun e => by linarith⟩
  have z2 : ∀ x : ℝ, 2 * π - x = 2 * π ↔ x = 0 := fun x =>
    ⟨fun e => by linarith, fun e => by linarith⟩
  have z3 : ∀ x : ℝ, 2 * π - x ∈ Ioo 0 (2 * π) ↔ x ∈ Ioo 0 (2 * π) := fun x =>
    ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩,
      fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
  simp only [z1, z2, z3]
  exact ⟨hm.2.1, hm.1, hm.2.2⟩

theorem pairAgree_of_good {K : ℝ} {w : Word} {i : ℕ} {h : HField} {u v : ℂ}
    (hu : 0 < u.im) (hv : 0 < v.im) {a b : CircleWord} {ja : a.Idx} {jb : b.Idx}
    (hja : ja.val = i) (hjb : jb.val = i) (hta : a.turns ja = 0) (htb : b.turns jb = 0)
    (hgu : GoodBranch a ja (radialTarget K w u h)) (hgv : GoodBranch b jb (radialTarget K w v h))
    (hinit : (a.v ja - a.w = 2 * π ∧ b.v jb - b.w = 2 * π) ∨
      ((a.v ja = 2 * π ∧ a.v ja - a.w ∈ Ioo 0 (2 * π)) ∧
        (b.v jb = 2 * π ∧ b.v jb - b.w ∈ Ioo 0 (2 * π))))
    (hA : agreeToSplit half (exchange (pt u)) (exchange (pt v))
      ((targetBranch K w (pt u) h).map exchange) ((targetBranch K w (pt v) h).map exchange)) :
    PairAgree K w i h u v := by
  intro t hmem
  obtain ⟨σ, h1, h2, h3, h4, -⟩ :=
    pairData_of_good hu hv hja hjb hta htb hgu hgv hinit hA t hmem
  exact ⟨σ, h1, h2, h3, h4⟩

theorem ae_pairAgree {K : ℝ} (hK : 0 < K) (w : Word) (i : ℕ) {u v : ℂ} (hu : 0 < u.im)
    (hv : 0 < v.im) (huv : u ≠ v) (hGu : interiorGraph K w u) (hGv : interiorGraph K w v)
    (hagree : ∀ v' ∈ closure half, ∀ u' ∈ closure half, u' ≠ v' →
      ∀ᵐ h ∂w.field K, agreeToSplit half (exchange v') (exchange u')
        ((targetBranch K w v' h).map exchange) ((targetBranch K w u' h).map exchange))
    (hi : (∀ x : ℂ, 0 < x.im → ∃ j : (w.circular K x).Idx, j.val = i ∧
        (w.circular K x).turns j = 0 ∧ (w.circular K x).v j - (w.circular K x).w = 2 * π) ∨
      (∀ x : ℂ, 0 < x.im → ∃ j : (w.circular K x).Idx, j.val = i ∧
        (w.circular K x).turns j = 0 ∧ (w.circular K x).v j = 2 * π ∧
          (w.circular K x).v j - (w.circular K x).w ∈ Ioo 0 (2 * π))) :
    ∀ᵐ h ∂w.field K, PairAgree K w i h u v := by
  have hcl : ∀ x : ℂ, 0 < x.im → pt x ∈ closure half := fun x hx =>
    subset_closure (mem_image_of_mem pt hx)
  have hA := hagree (pt u) (hcl u hu) (pt v) (hcl v hv)
    (fun e => huv (OnePoint.coe_injective e).symm)
  rcases hi with hi | hi
  · obtain ⟨ja, h1, h2, h3⟩ := hi u hu
    obtain ⟨jb, k1, k2, k3⟩ := hi v hv
    filter_upwards [ae_goodBranch hK hGu ja, ae_goodBranch hK hGv jb, hA] with h hgu hgv hAh
    exact pairAgree_of_good hu hv h1 k1 h2 k2 hgu hgv (Or.inl ⟨h3, k3⟩) hAh
  · obtain ⟨ja, h1, h2, h3⟩ := hi u hu
    obtain ⟨jb, k1, k2, k3⟩ := hi v hv
    filter_upwards [ae_goodBranch hK hGu ja, ae_goodBranch hK hGv jb, hA] with h hgu hgv hAh
    exact pairAgree_of_good hu hv h1 k1 h2 k2 hgu hgv (Or.inr ⟨h3, k3⟩) hAh

theorem bare_pair_agree {K : ℝ} (hK4 : 4 < K) (z : SeedList) (hz : ∀ q, 0 < (z q).im)
    (hG : ∀ q, interiorGraph K .bare (z q))
    (hagree : ∀ v' ∈ closure half, ∀ u' ∈ closure half, u' ≠ v' →
      ∀ᵐ h ∂Word.bare.field K, agreeToSplit half (exchange v') (exchange u')
        ((targetBranch K .bare v' h).map exchange) ((targetBranch K .bare u' h).map exchange)) :
    ∀ᵐ h ∂Word.bare.field K, ∀ p q, z p ≠ z q → PairAgree K .bare 1 h (z p) (z q) := by
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
  by_cases hpq : z p = z q
  · exact Eventually.of_forall fun h hne => absurd hpq hne
  refine (ae_pairAgree (by linarith) .bare 1 (hz p) (hz q) hpq (hG p) (hG q) hagree
    (Or.inr fun x hx => ?_)).mono fun h hh _ => hh
  have hlen : (Word.bare.circular K x).data.length = 3 := rfl
  refine ⟨⟨1, by omega⟩, rfl, rfl, rfl, ?_⟩
  have e : (Word.bare.circular K x).v ⟨1, by omega⟩ - (Word.bare.circular K x).w =
      2 * π - 2 * x.arg := by
    change fullTurn - 2 * (x - ((0 : ℝ) : ℂ)).arg = 2 * π - 2 * x.arg
    rw [ofReal_zero, sub_zero, fullTurn]
  have h1 : 0 < x.arg := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 hx.le) fun h0 => ?_
    exact hx.ne' (arg_eq_zero_iff.1 h0.symm).2
  have h2 : x.arg < π := arg_lt_pi_iff.2 (Or.inr hx.ne')
  rw [e]
  exact ⟨by linarith, by linarith⟩

/-- Two fixed probes of the usual tree read one branch until one of them is cut off. -/
theorem ae_pairAgree_cle {K : ℝ} (hK4 : 4 < K) {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im)
    (huv : u ≠ v) (hGu : interiorGraph K (cleWord K) u) (hGv : interiorGraph K (cleWord K) v)
    (hagree : ∀ v' ∈ closure half, ∀ u' ∈ closure half, u' ≠ v' →
      ∀ᵐ h ∂(cleWord K).field K, agreeToSplit half (exchange v') (exchange u')
        ((targetBranch K (cleWord K) v' h).map exchange)
        ((targetBranch K (cleWord K) u' h).map exchange)) :
    ∀ᵐ h ∂(cleWord K).field K, PairAgree K (cleWord K) 2 h u v := by
  refine ae_pairAgree (by linarith) (cleWord K) 2 hu hv huv hGu hGv hagree
    (Or.inl fun x _ => ?_)
  have hlen : ((cleWord K).circular K x).data.length = 4 := rfl
  refine ⟨⟨2, by omega⟩, rfl, rfl, ?_⟩
  change (2 * (x - ((0 : ℝ) : ℂ)).arg + fullTurn) - 2 * (x - ((0 : ℝ) : ℂ)).arg = 2 * π
  rw [fullTurn]
  ring

theorem usual_pair_agree {K : ℝ} (hK4 : 4 < K) (z : SeedList) (hz : ∀ q, 0 < (z q).im)
    (hG : ∀ q, interiorGraph K (cleWord K) (z q))
    (hagree : ∀ v' ∈ closure half, ∀ u' ∈ closure half, u' ≠ v' →
      ∀ᵐ h ∂(cleWord K).field K, agreeToSplit half (exchange v') (exchange u')
        ((targetBranch K (cleWord K) v' h).map exchange)
        ((targetBranch K (cleWord K) u' h).map exchange)) :
    ∀ᵐ h ∂(cleWord K).field K, ∀ p q, z p ≠ z q →
      PairAgree K (cleWord K) 2 h (z p) (z q) := by
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
  by_cases hpq : z p = z q
  · exact Eventually.of_forall fun h hne => absurd hpq hne
  exact (ae_pairAgree_cle hK4 (hz p) (hz q) hpq (hG p) (hG q) hagree).mono fun h hh _ => hh

end IGBlueprint.Lib.N36_3
