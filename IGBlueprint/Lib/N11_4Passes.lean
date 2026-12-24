import IGBlueprint.Lib.N11_4Track
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N4_5B

/-!
# Node 11.4: a simple curve which follows the real line of a box passes the box

`Follows F d` says that `d` runs along the real line of the coordinates `F` from `-9` to `9`, up to an error
`1/10`, and is nowhere else in the disc of radius eight.  Such a simple curve leaves the outside, crosses
from `v` to `w` within `|im| ≤ 1/2`, and goes on straight to the center.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4P
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist

local notation "I" => unitInterval

def Follows (F : ℂ → Sph) (d : Curve) : Prop :=
  ∃ τ : ℝ → ℝ, StrictMonoOn τ (Icc (-9) 9) ∧ ContinuousOn τ (Icc (-9) 9) ∧ MapsTo τ (Icc (-9) 9) I ∧
    (∀ x ∈ Icc (-9 : ℝ) 9, ∃ ζ, d.run (τ x) = F ζ ∧ ‖ζ - x‖ < 1 / 10) ∧
    ∀ t ∈ I, ∀ ζ ∈ closedBall (0 : ℂ) 8, d.run t = F ζ → ∃ x ∈ Icc (-9 : ℝ) 9, t = τ x ∧ ‖ζ - x‖ < 1 / 10

/-- A curve whose image under `g` follows `F` follows `g ∘ F`, for an involution `g`. -/
theorem follows_of_map {F : ℂ → Sph} {d : Curve} (hd : d.Simple) {g : Sph → Sph} (hg : Continuous g)
    (hgg : ∀ p, g (g p) = p) (h : Follows F (d.map g)) : Follows (fun z => g (F z)) d := by
  have hgi : Function.Injective g := Function.LeftInverse.injective hgg
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj (γ := g ∘ d.run)
    (hg.comp_continuousOn (N11_3Fin.run_cont d)) (hgi.comp_injOn hd)
  change N43_4Fin.Clock (d.map g) (g ∘ d.run) φ at hφ
  have hmem : ∀ s : I, φ s ∈ I := fun s => hφ.mem s.2
  set Φ : I → I := fun s => ⟨φ s, hmem s⟩ with hΦ
  have hΦm : StrictMono Φ := by
    intro a b hab
    refine lt_of_le_of_ne (hφ.mono hab.le) fun he => ?_
    have h1 : φ a = φ b := congrArg Subtype.val he
    have h2 : g (d.run a) = g (d.run b) := by
      have ha := hφ.run a a.2
      have hb := hφ.run b b.2
      rw [h1] at ha
      exact ha.symm.trans hb
    exact hab.ne (Subtype.ext (hd a.2 b.2 (hgi h2)))
  have hΦs : Function.Surjective Φ := by
    intro y
    have := intermediate_value_Icc (zero_le_one' ℝ) hφ.cont.continuousOn
      (show (y : ℝ) ∈ Icc (φ 0) (φ 1) by rw [hφ.zero, hφ.one]; exact y.2)
    obtain ⟨x, hx, he⟩ := this
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  set e := hΦm.orderIsoOfSurjective Φ hΦs with he
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h
  set τ' : ℝ → ℝ := fun x => (e.symm (projIcc (0 : ℝ) 1 zero_le_one (τ x)) : ℝ) with hτ'
  have hrun : ∀ x ∈ Icc (-9 : ℝ) 9, g (d.run (τ' x)) = (d.map g).run (τ x) := by
    intro x hx
    have ha := hφ.run (τ' x) (e.symm _).2
    have hb : Φ (e.symm (projIcc (0 : ℝ) 1 zero_le_one (τ x))) =
        projIcc (0 : ℝ) 1 zero_le_one (τ x) := e.apply_symm_apply _
    have hc : φ (τ' x) = τ x := by
      have := congrArg Subtype.val hb
      simp only [projIcc_of_mem zero_le_one (h3 hx)] at this
      simp only [hτ', projIcc_of_mem zero_le_one (h3 hx)]
      exact this
    rw [hc] at ha
    exact ha.symm
  refine ⟨τ', ?_, ?_, fun x _ => (e.symm _).2, ?_, ?_⟩
  · intro x hx y hy hxy
    refine e.symm.strictMono ?_
    rw [projIcc_of_mem zero_le_one (h3 hx), projIcc_of_mem zero_le_one (h3 hy)]
    exact h1 hx hy hxy
  · exact continuous_subtype_val.comp_continuousOn
      ((e.symm.continuous.comp continuous_projIcc).comp_continuousOn h2)
  · intro x hx
    obtain ⟨ζ, hζ, hb⟩ := h4 x hx
    refine ⟨ζ, ?_, hb⟩
    change d.run (τ' x) = g (F ζ)
    rw [← hζ, ← hrun x hx, hgg]
  · intro t ht ζ hζ hdt
    have hrt : (d.map g).run (φ t) = F ζ := by
      rw [hφ.run t ht]
      change g (d.run t) = F ζ
      rw [hdt, hgg]
    obtain ⟨x, hx, hux, hb⟩ := h5 (φ t) (hφ.mem ht) ζ hζ hrt
    refine ⟨x, hx, ?_, hb⟩
    have h6 : e ⟨t, ht⟩ = projIcc (0 : ℝ) 1 zero_le_one (τ x) := by
      rw [projIcc_of_mem zero_le_one (h3 hx)]
      exact Subtype.ext hux
    have h7 := congrArg e.symm h6
    rw [e.symm_apply_apply] at h7
    exact congrArg Subtype.val h7

theorem mem_frame_norm {z : ℂ} (hz : z ∈ EndBox.frame) : z ∈ closedBall (0 : ℂ) 8 := by
  rw [mem_closedBall_zero_iff]
  have h1 : |z.re| ≤ 5 := abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩
  have h2 := hz.2
  have h3 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have h4 := abs_le.1 h1
  have h5 := abs_le.1 h2
  nlinarith [norm_nonneg z]

variable (H : ℂ ≃ₜ ℂ) {g : Sph → Sph}

/-- What a follower does at the box: it passes it, its crossing stays within `|im| ≤ 1/2`, and after its
last visit of `v` it runs straight to the center. -/
structure Passing (B : EndBox) (d : Curve) : Prop where
  passes : B.passes d
  thin : (B.crossing d).trace ⊆ B.F '' {z ∈ EndBox.frame | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1 / 2}
  forward : ∃ u ∈ I, (B.fromV d).run u ∈ B.line 4 ∧
    ∀ v ∈ Icc 0 u, (B.fromV d).run v ∈ B.F '' {z ∈ EndBox.frame | |z.im| < 1}
  away : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → (B.fromV d).run u ∈ B.line (9 / 4) →
    (B.fromV d).run v ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}

theorem passing_of_follows {B : EndBox} (hB : B.valid) (hg : Continuous g) (hgg : ∀ p, g (g p) = p)
    (hF : B.F = fun z => g (OnePoint.some (H z))) {d : Curve} (hd : d.Simple) (hf : Follows B.F d) :
    Passing B d := by
  have hgi : Function.Injective g := Function.LeftInverse.injective hgg
  have hFi : Function.Injective B.F := by
    rw [hF]
    exact fun a b h => H.injective (OnePoint.coe_injective (hgi h))
  obtain ⟨τ, hτm, hτc, hτI, h4, h5⟩ := hf
  -- the frame coordinate along the curve
  set ζ : ℝ → ℂ := fun x => H.symm (value (g (d.run (τ x)))) with hζ
  have hval : ∀ (w : ℂ), H.symm (value (g (B.F w))) = w := by
    intro w
    rw [hF]
    change H.symm (value (g (g (OnePoint.some (H w))))) = w
    rw [hgg]
    exact H.symm_apply_apply w
  have hζ1 : ∀ x ∈ Icc (-9 : ℝ) 9, d.run (τ x) = B.F (ζ x) ∧ ‖ζ x - x‖ < 1 / 10 := by
    intro x hx
    obtain ⟨w, hw, hb⟩ := h4 x hx
    have : ζ x = w := by
      change H.symm (value (g (d.run (τ x)))) = w
      rw [hw, hval]
    rw [this]
    exact ⟨hw, hb⟩
  have hζc : ContinuousOn ζ (Icc (-9) 9) := by
    have h1 : ContinuousOn value (range (OnePoint.some : ℂ → Sph)) := by
      rintro _ ⟨w, rfl⟩
      exact (OnePoint.continuousAt_coe.2 (continuousAt_id.congr
        (Eventually.of_forall fun _ => rfl))).continuousWithinAt
    refine H.symm.continuous.comp_continuousOn (h1.comp
      (hg.comp_continuousOn ((N11_3Fin.run_cont d).comp hτc hτI)) fun x hx => ?_)
    refine ⟨H (ζ x), ?_⟩
    rw [(hζ1 x hx).1, hF]
    exact (hgg _).symm
  have hre : ∀ x ∈ Icc (-9 : ℝ) 9, |(ζ x).re - x| < 1 / 10 ∧ |(ζ x).im| < 1 / 10 := by
    intro x hx
    have h := (hζ1 x hx).2
    have h1 := (Complex.abs_re_le_norm (ζ x - x)).trans_lt h
    have h2 := (Complex.abs_im_le_norm (ζ x - x)).trans_lt h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have huniq : ∀ t ∈ I, ∀ w ∈ EndBox.frame, d.run t = B.F w →
      ∃ x ∈ Icc (-9 : ℝ) 9, t = τ x ∧ w = ζ x := by
    intro t ht w hw he
    obtain ⟨x, hx, htx, -⟩ := h5 t ht w (mem_frame_norm hw) he
    refine ⟨x, hx, htx, hFi ?_⟩
    rw [← he, htx]
    exact (hζ1 x hx).1
  have hframe : ∀ x ∈ Icc (-4 + 1 / 10 : ℝ) (5 - 1 / 10), ζ x ∈ EndBox.frame := by
    intro x hx
    have h9 : x ∈ Icc (-9 : ℝ) 9 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := hre x h9
    have h1 := abs_lt.1 h.1
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [h.2]⟩
  -- the parameter at which the frame coordinate has a given real part
  have hcross : ∀ r : ℝ, r ∈ Icc (-1 : ℝ) 8 → ∃ x ∈ Icc (r - 1 / 10) (r + 1 / 10), (ζ x).re = r := by
    intro r hr
    have hsub : Icc (r - 1 / 10) (r + 1 / 10) ⊆ Icc (-9 : ℝ) 9 := by
      intro x hx
      exact ⟨by linarith [hx.1, hr.1], by linarith [hx.2, hr.2]⟩
    have h1 := abs_lt.1 (hre _ (hsub (left_mem_Icc.2 (by linarith)))).1
    have h2 := abs_lt.1 (hre _ (hsub (right_mem_Icc.2 (by linarith)))).1
    exact intermediate_value_Icc (by linarith)
      (Complex.continuous_re.comp_continuousOn (hζc.mono hsub))
      ⟨show (ζ (r - 1 / 10)).re ≤ r by linarith [h1.2],
        show r ≤ (ζ (r + 1 / 10)).re by linarith [h2.1]⟩
  have hbetween : ∀ a ∈ Icc (-9 : ℝ) 9, ∀ b ∈ Icc (-9 : ℝ) 9, a ≤ b → ∀ t ∈ Icc (τ a) (τ b),
      ∃ x ∈ Icc a b, τ x = t := by
    intro a ha b hb hab t ht
    have hsub : Icc a b ⊆ Icc (-9 : ℝ) 9 := Icc_subset_Icc ha.1 hb.2
    exact intermediate_value_Icc hab (hτc.mono hsub) ht
  -- the cut of the curve
  obtain ⟨T, σ, c, hTw, hσv⟩ := N11_3Fin.exists_cut hB d
  obtain ⟨y2, hy2, hr2⟩ := hcross 2 ⟨by norm_num, by norm_num⟩
  have hy29 : y2 ∈ Icc (-9 : ℝ) 9 := ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
  have hw2 : d.run (τ y2) ∈ B.w := by
    refine ⟨ζ y2, ⟨hframe y2 ⟨by linarith [hy2.1], by linarith [hy2.2]⟩, hr2⟩, ?_⟩
    exact ((hζ1 y2 hy29).1).symm
  have hTle : T ≤ τ y2 := not_lt.1 fun h => c.w_off _ (hτI hy29) h hw2
  have hTmem : d.run T ∈ B.w := by
    rcases c.T_mem.2.eq_or_lt with h | h
    · have : τ y2 = T := le_antisymm (h ▸ (hτI hy29).2) hTle
      rwa [this] at hw2
    · exact hTw h
  obtain ⟨wT, ⟨hwTf, hwT⟩, hwTe⟩ := hTmem
  obtain ⟨xT, hxT, hTx, hwTz⟩ := huniq T c.T_mem wT hwTf hwTe.symm
  have hxTb : 19 / 10 ≤ xT ∧ xT ≤ 21 / 10 := by
    have h := abs_lt.1 (hre xT hxT).1
    rw [← hwTz, hwT] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨y0, hy0, hr0⟩ := hcross 0 ⟨by norm_num, by norm_num⟩
  have hy09 : y0 ∈ Icc (-9 : ℝ) 9 := ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
  have hv0 : d.run (τ y0) ∈ B.v := by
    refine ⟨ζ y0, ⟨hframe y0 ⟨by linarith [hy0.1], by linarith [hy0.2]⟩, hr0⟩, ?_⟩
    exact ((hζ1 y0 hy09).1).symm
  have h0T : τ y0 < T := by
    rw [hTx]
    exact hτm hy09 hxT (by linarith [hy0.2, hxTb.1])
  have h0σ : τ y0 ≤ σ := not_lt.1 fun h => c.v_off _ (hτI hy09) h h0T.le hv0
  have hσI : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hσmem : d.run σ ∈ B.v := by
    rcases c.σ_mem.1.eq_or_lt with h | h
    · have : τ y0 = σ := le_antisymm h0σ (h ▸ (hτI hy09).1)
      rwa [this] at hv0
    · exact hσv h
  obtain ⟨wσ, ⟨hwσf, hwσ⟩, hwσe⟩ := hσmem
  obtain ⟨xσ, hxσ, hσx, hwσz⟩ := huniq σ hσI wσ hwσf hwσe.symm
  have hxσb : -(1 / 10) ≤ xσ ∧ xσ ≤ 1 / 10 := by
    have h := abs_lt.1 (hre xσ hxσ).1
    rw [← hwσz, hwσ] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hσT : σ < T := by
    rw [hσx, hTx]
    exact hτm hxσ hxT (by linarith [hxσb.2, hxTb.1])
  -- the real part stays strictly between `0` and `2` on the crossing
  have hstrip : ∀ x ∈ Icc xσ xT, (ζ x).re ∈ Icc (0 : ℝ) 2 := by
    intro x hx
    have hx9 : x ∈ Icc (-9 : ℝ) 9 := ⟨le_trans hxσ.1 hx.1, le_trans hx.2 hxT.2⟩
    have hr0' : (ζ xσ).re = 0 := by rw [← hwσz]; exact hwσ
    have hr2' : (ζ xT).re = 2 := by rw [← hwTz]; exact hwT
    have inframe : ∀ y ∈ Icc xσ xT, ζ y ∈ EndBox.frame := fun y hy =>
      hframe y ⟨by linarith [hy.1, hxσb.1], by linarith [hy.2, hxTb.2]⟩
    have h9 : ∀ y ∈ Icc xσ xT, y ∈ Icc (-9 : ℝ) 9 := fun y hy =>
      ⟨le_trans hxσ.1 hy.1, le_trans hy.2 hxT.2⟩
    constructor
    · by_contra hc
      rw [not_le] at hc
      have hsub : Icc x xT ⊆ Icc (-9 : ℝ) 9 := Icc_subset_Icc hx9.1 hxT.2
      obtain ⟨y, hy, hy0'⟩ := intermediate_value_Icc hx.2
        (Complex.continuous_re.comp_continuousOn (hζc.mono hsub))
        (show (0 : ℝ) ∈ Icc (ζ x).re (ζ xT).re from ⟨hc.le, by rw [hr2']; norm_num⟩)
      change (ζ y).re = 0 at hy0'
      have hy' : y ∈ Icc xσ xT := ⟨hx.1.trans hy.1, hy.2⟩
      have hxy : x < y := lt_of_le_of_ne hy.1 fun h => by rw [h] at hc; linarith
      have hyT : y < xT := lt_of_le_of_ne hy.2 fun h => by rw [h, hr2'] at hy0'; norm_num at hy0'
      refine c.v_off (τ y) (hτI (h9 y hy')) ?_ (hTx ▸ (hτm (h9 y hy') hxT hyT).le)
        ⟨ζ y, ⟨inframe y hy', hy0'⟩, ((hζ1 y (h9 y hy')).1).symm⟩
      rw [hσx]
      exact hτm hxσ (h9 y hy') (hx.1.trans_lt hxy)
    · by_contra hc
      rw [not_le] at hc
      have hsub : Icc xσ x ⊆ Icc (-9 : ℝ) 9 := Icc_subset_Icc hxσ.1 hx9.2
      obtain ⟨y, hy, hy2'⟩ := intermediate_value_Icc hx.1
        (Complex.continuous_re.comp_continuousOn (hζc.mono hsub))
        (show (2 : ℝ) ∈ Icc (ζ xσ).re (ζ x).re from ⟨by rw [hr0']; norm_num, hc.le⟩)
      change (ζ y).re = 2 at hy2'
      have hy' : y ∈ Icc xσ xT := ⟨hy.1, hy.2.trans hx.2⟩
      have hyx : y < x := lt_of_le_of_ne hy.2 fun h => by rw [← h] at hc; linarith
      refine c.w_off (τ y) (hτI (h9 y hy')) ?_
        ⟨ζ y, ⟨inframe y hy', hy2'⟩, ((hζ1 y (h9 y hy')).1).symm⟩
      rw [hTx]
      exact hτm (h9 y hy') hxT (hyx.trans_le hx.2)
  have hmid : ∀ t ∈ Icc σ T, ∃ x ∈ Icc xσ xT, t = τ x := by
    intro t ht
    have hle : xσ ≤ xT := by linarith [hxσb.2, hxTb.1]
    obtain ⟨x, hx, he⟩ := hbetween xσ hxσ xT hxT hle t (by rw [← hσx, ← hTx]; exact ht)
    exact ⟨x, hx, he.symm⟩
  -- the three pieces
  have hrc := N11_3Fin.run_cont d
  have hthin : (B.crossing d).trace ⊆
      B.F '' {z ∈ EndBox.frame | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1 / 2} := by
    rw [c.cross, N11_3Fin.seg_trace hrc hσI c.T_mem, uIcc_of_le hσT.le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hmid t ht
    have hx9 : x ∈ Icc (-9 : ℝ) 9 := ⟨le_trans hxσ.1 hx.1, le_trans hx.2 hxT.2⟩
    refine ⟨ζ x, ⟨hframe x ⟨by linarith [hx.1, hxσb.1], by linarith [hx.2, hxTb.2]⟩,
      hstrip x hx, ?_⟩, ((hζ1 x hx9).1).symm⟩
    linarith [(hre x hx9).2]
  have hsimp : (B.crossing d).Simple := by
    rw [c.cross]
    exact N4_5B.simple_part hd hσI.1 hσT c.T_mem.2
  have hends := N11_3Fin.seg_ends hrc hσI c.T_mem
  have hacross : B.across (B.crossing d) := by
    refine ⟨hsimp, ?_, ?_, hthin.trans (image_mono ?_), ?_⟩
    · rw [c.cross, hends.1]
      exact ⟨wσ, ⟨hwσf, hwσ⟩, hwσe⟩
    · rw [c.cross, hends.2]
      exact ⟨wT, ⟨hwTf, hwT⟩, hwTe⟩
    · exact fun z hz => ⟨⟨hz.1, hz.2.2.trans_lt (by norm_num)⟩, hz.2.1⟩
    · rw [disjoint_left]
      rintro p ⟨s, hs, rfl⟩ hp
      have hsI : s ∈ I := Ioo_subset_Icc_self hs
      have hne0 : (B.crossing d).run s ≠ (B.crossing d).start := fun h =>
        hs.1.ne' (hsimp hsI N11_3Fin.I0 h)
      have hne1 : (B.crossing d).run s ≠ (B.crossing d).finish := fun h =>
        hs.2.ne (hsimp hsI N11_3Fin.I1 h)
      have hmem : (B.crossing d).run s ∈ d.run '' Icc σ T := by
        rw [← uIcc_of_le hσT.le, ← N11_3Fin.seg_trace hrc hσI c.T_mem, ← c.cross]
        exact mem_image_of_mem _ hsI
      obtain ⟨t, ht, hte⟩ := hmem
      have htI : t ∈ I := ⟨hσI.1.trans ht.1, ht.2.trans c.T_mem.2⟩
      have htσ : σ < t := lt_of_le_of_ne ht.1 fun h => hne0 (by
        rw [← hte, ← h, c.cross, hends.1])
      have htT : t < T := lt_of_le_of_ne ht.2 fun h => hne1 (by
        rw [← hte, h, c.cross, hends.2])
      rw [← hte] at hp
      rcases hp with hp | hp
      · exact c.v_off t htI htσ htT.le hp
      · exact c.w_off t htI htT hp
  have hext : B.exterior (B.toV d) := by
    have he := N11_3Fin.seg_ends hrc N11_3Fin.I0 hσI
    refine ⟨?_, ?_⟩
    · rw [c.toV, he.2]
      exact ⟨wσ, ⟨hwσf, hwσ⟩, hwσe⟩
    · rw [c.toV, N11_3Fin.seg_trace hrc N11_3Fin.I0 hσI, uIcc_of_le hσI.1, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨w, ⟨hwf, hw1, -⟩, hwe⟩
      have htI : t ∈ I := ⟨ht.1, ht.2.trans hσI.2⟩
      obtain ⟨x, hx, htx, hwx⟩ := huniq t htI w hwf hwe.symm
      have hxle : x ≤ xσ := (hτm.le_iff_le hx hxσ).1 (by rw [← htx, ← hσx]; exact ht.2)
      have h := abs_lt.1 (hre x hx).1
      rw [← hwx] at h
      linarith [h.2, hxσb.2]
  have hfar : ∀ t ∈ Icc T 1, ∀ w ∈ EndBox.frame, d.run t = B.F w → 9 / 5 ≤ w.re := by
    intro t ht w hwf hwe
    have htI : t ∈ I := ⟨c.T_mem.1.trans ht.1, ht.2⟩
    obtain ⟨x, hx, htx, hwx⟩ := huniq t htI w hwf hwe
    have hxle : xT ≤ x := (hτm.le_iff_le hxT hx).1 (by rw [← htx, ← hTx]; exact ht.1)
    have h := abs_lt.1 (hre x hx).1
    rw [← hwx] at h
    linarith [h.1, hxTb.1]
  have hcen : B.center (B.fromW d) ∧ Disjoint (B.fromW d).trace B.v := by
    have he := N11_3Fin.seg_ends hrc c.T_mem N11_3Fin.I1
    have htr : (B.fromW d).trace = d.run '' Icc T 1 := by
      rw [c.fromW, N11_3Fin.seg_trace hrc c.T_mem N11_3Fin.I1, uIcc_of_le c.T_mem.2]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [c.fromW, he.1]
      exact ⟨wT, ⟨hwTf, hwT⟩, hwTe⟩
    · rw [htr, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨w, ⟨hwf, hw1, -⟩, hwe⟩
      linarith [hfar t ht w hwf hwe.symm]
    · rw [htr, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨w, ⟨hwf, hw1⟩, hwe⟩
      linarith [hfar t ht w hwf hwe.symm]
  -- what follows the last visit of `v`
  have hfromV : B.fromV d = N11_3Fin.seg d.run σ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := d.run) hrc N11_3Fin.I0 N11_3Fin.I1 hσI
    rw [← N11_3Fin.seg_run d, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
    exact h
  have hσ1 : σ < 1 := hσT.trans_le c.T_mem.2
  set γ : ℝ → Sph := fun x => d.run (σ + (1 - σ) * x) with hγ
  have hγI : ∀ x ∈ I, σ + (1 - σ) * x ∈ I := fun x hx => N11_3Fin.mid_mem hσI N11_3Fin.I1 hx
  have hγi : InjOn γ I := by
    intro a ha b hb h
    have := hd (hγI a ha) (hγI b hb) h
    exact mul_left_cancel₀ (by linarith : (1 - σ) ≠ 0) (by linarith)
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj (γ := γ) (N11_3Fin.seg_cont hrc hσI N11_3Fin.I1) hγi
  have hrunV : ∀ x ∈ I, (B.fromV d).run (φ x) = d.run (σ + (1 - σ) * x) := by
    intro x hx
    rw [hfromV]
    exact hφ.run x hx
  have hφs : ∀ u ∈ I, ∃ x ∈ I, φ x = u := by
    intro u hu
    exact intermediate_value_Icc (zero_le_one' ℝ) hφ.cont.continuousOn
      (show u ∈ Icc (φ 0) (φ 1) by rw [hφ.zero, hφ.one]; exact hu)
  have hparam : ∀ t ∈ Icc σ 1, ∃ x ∈ I, σ + (1 - σ) * x = t := by
    intro t ht
    have h1σ : 0 < 1 - σ := by linarith
    refine ⟨(t - σ) / (1 - σ), ⟨div_nonneg (by linarith [ht.1]) h1σ.le,
      (div_le_one h1σ).2 (by linarith [ht.2])⟩, ?_⟩
    rw [mul_div_cancel₀ _ h1σ.ne']
    ring
  refine ⟨⟨hext, hacross, hcen⟩, hthin, ?_, ?_⟩
  · obtain ⟨y4, hy4, hr4⟩ := hcross 4 ⟨by norm_num, by norm_num⟩
    have hy49 : y4 ∈ Icc (-9 : ℝ) 9 := ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
    have hσ4 : σ ≤ τ y4 := by
      rw [hσx]
      exact (hτm hxσ hy49 (by linarith [hy4.1, hxσb.2])).le
    obtain ⟨x4, hx4, he4⟩ := hparam (τ y4) ⟨hσ4, (hτI hy49).2⟩
    refine ⟨φ x4, hφ.mem hx4, ?_, fun v hv => ?_⟩
    · rw [hrunV x4 hx4, he4]
      exact ⟨ζ y4, ⟨hframe y4 ⟨by linarith [hy4.1], by linarith [hy4.2]⟩, hr4⟩,
        ((hζ1 y4 hy49).1).symm⟩
    · have hvI : v ∈ I := ⟨hv.1, hv.2.trans (hφ.mem hx4).2⟩
      obtain ⟨y, hy, hyv⟩ := hφs v hvI
      obtain ⟨y', hy', hy'v, hy'le⟩ : ∃ y' ∈ I, φ y' = v ∧ y' ≤ x4 := by
        rcases le_total y x4 with h | h
        · exact ⟨y, hy, hyv, h⟩
        · refine ⟨x4, hx4, le_antisymm ?_ hv.2, le_rfl⟩
          rw [← hyv]
          exact hφ.mono h
      have ht : σ + (1 - σ) * y' ∈ Icc (τ xσ) (τ y4) := by
        refine ⟨?_, ?_⟩
        · rw [← hσx]
          have := mul_nonneg (by linarith : 0 ≤ 1 - σ) hy'.1
          linarith
        · rw [← he4]
          have := mul_le_mul_of_nonneg_left hy'le (by linarith : 0 ≤ 1 - σ)
          linarith
      obtain ⟨x, hx, hxe⟩ := hbetween xσ hxσ y4 hy49 (by linarith [hy4.1, hxσb.2]) _ ht
      have hx9 : x ∈ Icc (-9 : ℝ) 9 := ⟨le_trans hxσ.1 hx.1, le_trans hx.2 hy49.2⟩
      rw [← hy'v, hrunV y' hy', ← hxe]
      refine ⟨ζ x, ⟨hframe x ⟨by linarith [hx.1, hxσb.1], by linarith [hx.2, hy4.2]⟩, ?_⟩,
        ((hζ1 x hx9).1).symm⟩
      linarith [(hre x hx9).2]
  · intro u hu v hv huv h94 hcon
    obtain ⟨a, ha, hau⟩ := hφs u hu
    obtain ⟨b, hb, hbv⟩ := hφs v hv
    obtain ⟨b', hb', hb'v, hab⟩ : ∃ b' ∈ I, φ b' = v ∧ a ≤ b' := by
      rcases le_total a b with h | h
      · exact ⟨b, hb, hbv, h⟩
      · refine ⟨a, ha, le_antisymm (hau ▸ huv) ?_, le_rfl⟩
        rw [← hbv]
        exact hφ.mono h
    rw [← hau, hrunV a ha] at h94
    rw [← hb'v, hrunV b' hb'] at hcon
    obtain ⟨w, ⟨hwf, hwre⟩, hwe⟩ := h94
    obtain ⟨w', ⟨hwf', hwre', -⟩, hwe'⟩ := hcon
    obtain ⟨x1, hx1, h1x, h1w⟩ := huniq _ (hγI a ha) w hwf hwe.symm
    obtain ⟨x2, hx2, h2x, h2w⟩ := huniq _ (hγI b' hb') w' hwf' hwe'.symm
    have h12 : x1 ≤ x2 := by
      refine (hτm.le_iff_le hx1 hx2).1 ?_
      rw [← h1x, ← h2x]
      have := mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ 1 - σ)
      linarith
    have r1 := abs_lt.1 (hre x1 hx1).1
    have r2 := abs_lt.1 (hre x2 hx2).1
    rw [← h1w, hwre] at r1
    rw [← h2w] at r2
    linarith [r1.1, r1.2, r2.1, r2.2]

end IGBlueprint.Lib.N11_4P
