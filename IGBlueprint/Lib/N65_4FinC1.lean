import IGBlueprint.Lib.N65_4FinICon
import IGBlueprint.Lib.N65_4FinPNew

/-!
# Node 65.4, `ContactStep`: a contact of a flow stage

`read_gt`: a tested strand which is at the real point `x` before its end has a reading above `-2` there, if `x` is no mark. Shortly before this time it lands close to `x`,
and the weights at a landing are the reading (`N62_8Fin.landing_facts`). `stage_at`: a clock of a curve `Y` along the image of the path of a tested strand gives `StageAt`
at each inner time at which `Y` is a real point off the stem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N64_5Fin (Trk)
open QuantumZipper (Hbar)

variable {k φ : ℝ} {C : Set Sample} {W : Word} {X : Stage} {G g : HField} {σ : Side} {x : ℝ}

/-- **The reading at a visit** before the end of the strand is above `-2`. -/
theorem read_gt (h : Tested k C W X G) {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) < X.life) (hx : x ∈ σ.ray) (he : X.η T = (x : ℂ)) (hm : x ∉ W.marks) :
    -2 < W.cum σ |x| := by
  have hv := h.ready.1
  have h3 : ∀ᶠ z in 𝓝 x, z ∈ σ.ray ∧ z ∉ W.marks ∧ W.cum σ |z| = W.cum σ |x| := by
    have h4 : ∀ᶠ z in 𝓝 x, z ∈ σ.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
    have h5 : ∀ᶠ z in 𝓝 x, z ∉ W.marks := (N7_1H.finite_marks W).isClosed.isOpen_compl.mem_nhds hm
    filter_upwards [h4, h5, N42_1Fin.heights_near 1 W hm] with z h6 h7 h8
    exact ⟨h6, h7, by rw [N42_1Fin.cum_heights one_pos hv h6 h7, N42_1Fin.cum_heights one_pos hv hx hm, h8]⟩
  have hre : ContinuousAt (fun s : ℝ≥0 => (X.η s).re) T := (Complex.continuous_re.comp h.reg.cont).continuousAt
  have hret : (X.η T).re = x := by rw [he, Complex.ofReal_re]
  rw [← hret] at h3
  obtain ⟨S, hS, hSs⟩ := exists_Ioc_subset_of_mem_nhds (hre.eventually h3) ⟨0, h0⟩
  obtain ⟨u, hu1, hu2, hu⟩ := h.leaves S T hS hT
  -- the first real point after the time `u`
  set Z : Set ℝ≥0 := Icc u T ∩ {s | (X.η s).im = 0} with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq (Complex.continuous_im.comp h.reg.cont) continuous_const)
  obtain ⟨t, ⟨htI, ht0⟩, htm⟩ := hZc.exists_isLeast ⟨T, ⟨hu2.le, le_rfl⟩, by show (X.η T).im = 0; rw [he, Complex.ofReal_im]⟩
  have hut : u < t := lt_of_le_of_ne htI.1 fun e => by
    have h5 : 0 < (X.η u).im := hu
    rw [e] at h5; exact h5.ne' ht0
  have htl : (t : ℝ≥0∞) < X.life := (ENNReal.coe_le_coe.2 htI.2).trans_lt hT
  obtain ⟨a1, a2, a3⟩ := hSs ⟨hu1.trans hut, htI.2⟩
  have hl : X.landingEnd W σ (W.cum σ |(X.η t).re|) t := by
    refine ⟨htl, new_record h.reg htl.le a1 (real_of ht0), a2, rfl, u, hut, fun s hs h5 => ?_⟩
    exact absurd (htm ⟨⟨hs.1.le, hs.2.le.trans htI.2⟩, h5⟩) (not_le.2 hs.2)
  obtain ⟨-, -, b1, -⟩ := h.land σ _ t hl
  have b2 := (N62_8Fin.landing_facts hv h.reg.gen h.reg.fr.1 h.reg.zero h.reg.tr hl).1.1
  have b3 := (N42_1Fin.ready_iff.1 b1).2 σ
  rw [b2, a3, hret] at b3
  exact b3

/-- **A contact of the image of a tested strand.** -/
theorem stage_at {E : Set (Word × (Stage × HField))} {Y : Curve} {t y r v a b a' b' : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {F : SphereMap} {T : Set Sph} {ψ : ℝ → ℝ}
    (self : (W, (X, coordField hWin f θ (chi k) (shift g (φ * chi k)))) ∈ E) (hP : Plate f θ)
    (hT : Tested k C W X (coordField hWin f θ (chi k) (shift g (φ * chi k)))) (hF : Hull F T) (heq : ∀ z ∈ Hbar, pt (f z) = translate (r : ℂ) (F (pt z)))
    (hi : InjOn (translate (r : ℂ) ∘ F) X.path.trace) (hFv : F (realPt v) = realPt (y - r)) (hfree : realPt (y - r) ∉ T) (hv : v ∈ σ.ray) (hvm : v ∉ W.marks)
    (hψ : Trk (translate (r : ℂ) ∘ F) X.path a b Y a' b' ψ) (ht : t ∈ Ioo a' b') (hy : Y.run t = realPt y) :
    ∃ r₁ ε κ, StageAt E k φ g Y σ t y W X (coordField hWin f θ (chi k) (shift g (φ * chi k))) f θ v r₁ ε κ := by
  have hX := hT.reg
  have hsub := N4_1.trace_path_subset hX.gen
  have hS := reg_simple hX hT.life
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hT.life 0
  -- the clock of the strand along `Y`
  have h0 : Trk id X.path a b X.path a b id := ⟨hψ.lt, hψ.hu, hψ.hv, hψ.hu, hψ.hv, continuousOn_id, strictMonoOn_id, rfl, rfl, fun _ _ => rfl⟩
  have hinv : ∀ p ∈ X.path.trace, Function.invFunOn (translate (r : ℂ) ∘ F) X.path.trace ((translate (r : ℂ) ∘ F) p) = p := fun p hp => hi.leftInvOn_invFunOn hp
  obtain ⟨κ, hκ⟩ := trk_div (J := Function.invFunOn (translate (r : ℂ) ∘ F) X.path.trace) h0 hψ fun s hs =>
    (hinv _ ⟨s, hψ.inI hs, rfl⟩).symm
  have hκr : ∀ s ∈ Icc a' b', Y.run s = translate (r : ℂ) (F (X.path.run (κ s))) := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := hψ.surj hs
    rw [hκ.run _ hs, hψ.run u hu, hinv _ ⟨u, hψ.inI hu, rfl⟩]; rfl
  have hfin : ∀ s ∈ Ioo a' b', ∃ z ∈ Hbar, X.path.run (κ s) = pt z ∧ Y.run s = pt (f z) := fun s hs => by
    have h1 := hκ.mapsO hs
    have h2 : κ s ∈ Ico (0 : ℝ) 1 := ⟨hψ.hu.1.trans h1.1.le, h1.2.trans_le hψ.hv.2⟩
    have h3 : X.η (τ (κ s)) ∈ Hbar := hX.gen.2.1 _ (R.lt _ h2).le
    refine ⟨_, h3, hrun _ h2, ?_⟩
    rw [hκr s (Ioo_subset_Icc_self hs), hrun _ h2, heq _ h3]
  have htI := Ioo_subset_Icc_self ht
  have hr₁ := hκ.mapsO ht
  have hr₁I : κ t ∈ Ioo (0 : ℝ) 1 := ⟨hψ.hu.1.trans_lt hr₁.1, hr₁.2.trans_le hψ.hv.2⟩
  -- the strand is at `v`
  have hbr : translate (r : ℂ) (realPt (y - r)) = realPt y := by rw [translate_real, sub_add_cancel]
  have hrv : X.path.run (κ t) = realPt v := by
    have h1 : F (X.path.run (κ t)) = realPt (y - r) := N5_2L.translate_injective (r : ℂ) (by rw [← hκr t htI, hy, hbr])
    exact hF.inj_free (hsub ⟨κ t, Ioo_subset_Icc_self hr₁I, rfl⟩) (closure_real v) (h1.trans hFv.symm) (by rw [h1]; exact hfree)
  have hrT : X.η (τ (κ t)) = (v : ℂ) := OnePoint.coe_injective ((hrun _ ⟨hr₁I.1.le, hr₁I.2⟩).symm.trans hrv)
  have hτ0 : 0 < τ (κ t) := by
    refine lt_of_le_of_ne bot_le fun h1 => N7_2Fin.ray_ne hv ?_
    have h2 : X.η 0 = 0 := hX.gen.1.1
    rw [← h1, h2] at hrT; exact_mod_cast hrT.symm
  -- the chart is real close to `v`
  have hreal : ∀ᶠ x : ℝ in 𝓝 v, (f (x : ℂ)).im = 0 := by
    have h1 : ContinuousAt (fun x : ℝ => F (realPt x)) v := (hF.cont.comp_continuous
      N8_1Fin.continuous_realPt closure_real).continuousAt
    have h2 : ∀ᶠ x in 𝓝 v, F (realPt x) ∉ T := h1.eventually (hF.closed.isOpen_compl.mem_nhds (by show F (realPt v) ∉ T; rw [hFv]; exact hfree))
    have h3 : ∀ᶠ x in 𝓝 v, x ∈ σ.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hv
    filter_upwards [h2, h3] with x h4 h5
    obtain ⟨z, -, h6⟩ := (hF.bd σ x h5).resolve_left h4
    have h7 := heq (x : ℂ) (real_mem x)
    rw [show pt (x : ℂ) = realPt x from rfl, h6, translate_real] at h7
    rw [show f x = ((z + r : ℝ) : ℂ) from OnePoint.coe_injective h7, Complex.ofReal_im]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hreal
  set ε := min (t - a') (b' - t) / 2 with hε
  have hε0 : 0 < min (t - a') (b' - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hIo : Icc (t - ε) (t + ε) ⊆ Ioo a' b' := fun s hs =>
    ⟨by linarith [hs.1, min_le_left (t - a') (b' - t)], by linarith [hs.2, min_le_right (t - a') (b' - t)]⟩
  have hIc := hIo.trans Ioo_subset_Icc_self
  refine ⟨κ t, ε, κ, self, hP, rfl, ⟨δ, hδ, fun x hx => hδ' (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)⟩, ?_, hv, hvm,
    read_gt hT hτ0 (R.lt _ ⟨hr₁I.1.le, hr₁I.2⟩) hv hrT hvm, hr₁I, hrv, by rw [hε]; linarith, hκ.cont.mono hIc, hκ.mono.mono hIc, rfl,
    fun s hs => hκ.mem (hIc hs), fun s hs => hfin s (hIo hs)⟩
  refine OnePoint.coe_injective ((heq _ (real_mem v)).trans ?_)
  rw [show pt (v : ℂ) = realPt v from rfl, hFv, hbr]; rfl

end IGBlueprint.Lib.N65_4Fin
