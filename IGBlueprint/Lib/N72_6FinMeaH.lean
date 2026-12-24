import IGBlueprint.Lib.N72_6FinMeaG

/-!
# Node 72.6, `MeanStep`: the frame of a cell at an observed time

`Tvs.lim`: the values between the edges of the mean given the past, in the frame of the half path. `Gdc`: the facts on one path of the fibre. `Gdc.frm`: at an observed
time inside of the disk the facts `Frm` hold.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin.Gra IGBlueprint.Lib.N72_6Fin.Fib
open IGBlueprint.Lib.N66_3Fin (rh rh_conf rh_pt Lm Ta dA lift_G Od rad_comp)
open IGBlueprint.Lib.N33_1Fin (dh dh_mem trn)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N51_1Fin.Krn (ldW)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)
open IGBlueprint.Lib.N29_4Fin (Kf)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf)
open IGBlueprint.Lib.N43_5Fin (word Grows)

variable {p : ConeProfile} {Z : BankPair} {C : Chamber} {d : RoundCell} {r : Radial} {W : ℝ≥0 → ℝ}

/-- The values `Qv` written out. -/
theorem qv_eq (hA : AllGen r.W) (s : ℝ≥0) {P : ℂ} (hP : P ∈ D) : Qv p r s P = (r.atCut (markedWord p) s).harmonic p.K p.C (-P) +
    p.circular.strength p.K * (-logRatio D (radialInv r.W s) (-(s:ℝ)) (-P)).im - chi p.K * (-ldW r.W s (-P)).im + (-p.b) * (-logRatio D (radialInv r.W s) (-(s:ℝ)) (-P)).re +
    chi p.K * trn (-radialInv r.W s (-P)) := by
  have hP' : -P ∈ D := neg_D.2 hP
  have e1 : r.g s (radialInv r.W s (-P)) = -P := (RadGen.invOn_radial (RadSew.contW hA.cont s)).1 hP'
  have e2 : logDeriv (r.dom s) (r.g s) s (radialInv r.W s (-P)) = -ldW r.W s (-P) := N21_1Pair.radial_logDeriv_inverse_cancel hA.cont s hP'
  have e3 : logRatio (r.dom s) (r.g s) s (radialInv r.W s (-P)) = -logRatio D (radialInv r.W s) (-(s:ℝ)) (-P) := N21_1Pair.radial_logRatio_inverse_cancel hA.cont s hP'
  have e4 : (markedWord p).strength p.K = p.circular.strength p.K := by
    rw [N72_6Fin.Gen.str_eq]; unfold CircleWord.strength; rw [N72_3Fin.total_marked]
  unfold Qv Radial.survivorMean
  simp only [e1, e2, e3, e4]

/-- The part of the disc which the turned past leaves open. -/
theorem res_tr (hA : AllGen r.W) (s : ℝ≥0) : (tr r).residual s = (fun z => -z) ⁻¹' r.residual s := by
  have e : ∀ t, (tr r).tip t = -r.tip t := fun t => by rw [tr_tip hA, cis_pi, neg_one_mul]
  have key : ∀ z, z ∈ (tr r).trace s ↔ -z ∈ r.trace s := fun z => by
    constructor
    · rintro ⟨t, ht, h1⟩; exact ⟨t, ht, by rw [← h1, e, neg_neg]⟩
    · rintro ⟨t, ht, h1⟩; exact ⟨t, ht, by rw [e, h1, neg_neg]⟩
  ext z
  exact ⟨fun h => ⟨neg_D.2 h.1, fun h1 => h.2 ((key z).2 h1)⟩, fun h => ⟨neg_D.1 h.1, fun h1 => h.2 ((key z).1 h1)⟩⟩

theorem marked_some (p : ConeProfile) : Nonempty (markedWord p).Idx := ⟨⟨0, by simp [markedWord]⟩⟩

/-- **The mean given the past between the edges.** -/
theorem Tvs.lim (h : Tvs p Z C d r W) (hK : 0 < p.K) (hχ : chi p.K ≠ 0) {N : ℝ≥0 → DiskField} (hM : r.sealedMeans (markedWord p) p.K (-p.b) p.C N)
    (hF : ∀ k : (markedWord p).Idx, ForceEq r.W (r.gap (markedWord p) k)) {t : ℝ≥0} (h0 : 0 < t)
    (hg : ∀ k : (markedWord p).Idx, r.gap (markedWord p) k (globalTime (jj d r C) t) ∈ Ioo 0 (2 * π)) :
    ∃ n : ℤ, Lm p.K (word (rh d Complex.I ∘ Fi (hatX (jj d r C)) t) (Ta (hatX (jj d r C)) t (aa p d)) (chi p.K) (Eh p.K (N (globalTime (jj d r C) t))))
      (edge (jj d r C) .left t) (edge (jj d r C) .right t) (W t) n := by
  obtain ⟨x, hx⟩ := h.shp
  set j := jj d r C with hj
  set s := globalTime j t with hs
  have hA := h.gen
  have hB := h.trw.gen
  have hl := h.grd.loc
  have hFc := Fi_conf h.trw.hval t
  have hck : Ck Complex.I (tr r).W s := ⟨I_H, hB.cont, hB.gen0 s⟩
  have hoff := N72_3Fin.all_offset (p := p)
  -- a lift of the angle of the inclusion
  have hal : Lift H (rh d Complex.I ∘ Fi (hatX j) t) (Ta (hatX j) t (aL d)) :=
    N6_4Fin.lift_comp QuantumZipper.isOpen_H (rh_conf I_H (cell_cht hx h.mem h.fits)).hol hFc.1 (fun y hy => h.fi_mem t hy) (al_lift hx h.mem h.fits h.arg)
      (N66_3Fin.fi_lift h.trw.hval t)
  have hG := lift_G hck hal (hl.diff t) (hl.inD t) fun y hy => h.incl t hy
  set β : ℂ → ℝ := fun y => Ta (hatX j) t (aL d) y - dA (tr r).W s (Gi j t y) - π with hβd
  have hβ : Lift H (fun y => -Gi j t y) β := by
    refine ⟨hG.1.sub continuousOn_const, fun y hy => ?_⟩
    have a1 : ArgOf (-π) (-1 : ℂ) := ⟨by simp, by rw [cis_neg_pi]; simp⟩
    have a2 := N4_5X.argOf_mul (hG.2 y hy) a1
    have e : deriv (fun y => -Gi j t y) y = deriv (Gi j t) y * -1 := by rw [deriv.fun_neg]; ring
    rw [e]; exact a2
  have hw : (r.atCut (markedWord p) s).w = r.W s := rfl
  refine lim_cone (p := p) (d := r.atCut (markedWord p) s) (G := fun y => -Gi j t y) (η := eta d r C t) (β := β)
    (f := word (rh d Complex.I ∘ Fi (hatX j) t) (Ta (hatX j) t (aa p d)) (chi p.K) (Eh p.K (N s))) (L := edge j .left t) (R := edge j .right t) (W := W t)
    (α := p.circular.strength p.K) (b := p.b) hK (by rw [N21_1Pair.cutWord_total, N72_3Fin.total_marked]) (by
      obtain ⟨k⟩ := marked_some p; exact ⟨N21_1Pair.cutLabel r _ s k⟩) (fun i => ?_) (N72_6Fin.Gen.str_eq p) (hl.cont t).neg (hl.diff t).neg (fun y hy => h.gi_mem t hy) hβ
      (h.eta_cont t) (fun y hy => h.eta_exp t hy) (by rw [hw]; exact h.eta_lim t) (fun y hy => ?_) (fun y hy => ?_) (hl.mid t) ?_ (fun i y hy => ?_)
  · obtain ⟨k, rfl⟩ := (N21_1Pair.cutLabel r (markedWord p) s).surjective i
    have h1 := hg k
    have h2 : r.gap (markedWord p) k s = r.V k.val s + 0 - r.W s := by rw [← hoff k]; rfl
    rw [h2] at h1
    rw [N21_1Pair.cutLabel_v]
    exact ⟨by rw [hw]; linarith [h1.1], by rw [hw]; linarith [h1.2]⟩
  · -- the identity of the mean
    have hD := hl.inD t hy
    have hD' : -Gi j t y ∈ D := neg_D.2 hD
    have e1 : hvalue (Eh p.K (N s)) (rh d Complex.I (Fi (hatX j) t y)) = Qv p r s (Gi j t y) := by
      rw [h.incl t hy]; exact rad_val hA (by have := h.trw.whole.life; exact this) hM hD
    have e2 : dA (tr r).W s (Gi j t y) = (ldW r.W s (-Gi j t y)).im + trn (-radialInv r.W s (-Gi j t y)) := by
      have e3 := ldW_turn hA π hD (s := s)
      rw [cis_neg_pi, neg_one_mul] at e3
      show (ldW (tr r).W s (Gi j t y)).im + (π / 2 - 2 * (1 - radialInv (tr r).W s (Gi j t y)).arg) = _
      rw [show ldW (tr r).W s (Gi j t y) = _ from e3, inv_tr hA (subset_closure hD)]; rfl
    have e4 : chi p.K * ae p d (Fi (hatX j) t y) = -chi p.K * π - (p.circular.strength p.K * (lgc d (hatX j) t y).im - p.b * (lgc d (hatX j) t y).re) := by
      unfold ae lgc; field_simp
    have i1 : ∀ a : ℂ, (-Complex.I * a).re = a.im := fun a => by simp
    have i2 : ∀ a : ℂ, (-Complex.I * a).im = -a.re := fun a => by simp
    have e5 : (eta d r C t y).re = (lgc d (hatX j) t y - logRatio D (radialInv r.W s) (-(s:ℝ)) (-Gi j t y)).im := i1 _
    have e6 : (eta d r C t y).im = -(lgc d (hatX j) t y - logRatio D (radialInv r.W s) (-(s:ℝ)) (-Gi j t y)).re := i2 _
    show hvalue (Eh p.K (N s)) (rh d Complex.I (Fi (hatX j) t y)) - chi p.K * (aL d (Fi (hatX j) t y) + ae p d (Fi (hatX j) t y) + -N29_8Fin.al (hatX j) t y) =
      _ + _ + _ - chi p.K * (aL d (Fi (hatX j) t y) + -N29_8Fin.al (hatX j) t y - dA (tr r).W s (Gi j t y) - π)
    rw [e1, e2, e5, e6, qv_eq hA s hD]
    simp only [Complex.sub_im, Complex.sub_re, Complex.neg_im, Complex.neg_re]
    linear_combination (-1 : ℝ) * e4
  · have := hl.circ t y hy
    exact mem_sphere_zero_iff_norm.2 (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.1 this)
  · show -Gi j t (W t) = cis (r.W s)
    rw [hl.tip t]
    show -cis (π + r.W s) = _
    rw [N21_2.cis_add, cis_pi]; ring
  · obtain ⟨k, rfl⟩ := (N21_1Pair.cutLabel r (markedWord p) s).surjective i
    have h1 := N66_2Fin.coreStep _ _ _ _ _ _ hl _ (force_turn (hF k) π) t h0 y hy
    rw [N21_1Pair.cutLabel_v]
    intro e
    refine h1 ?_
    have h2 : (tr r).W s + r.gap (markedWord p) k s = π + r.V k.val s := by
      have : r.gap (markedWord p) k s = r.V k.val s + (markedWord p).offset k - r.W s := rfl
      show π + r.W s + _ = _
      rw [this, hoff]; ring
    show Gi j t y = cis ((tr r).W s + r.gap (markedWord p) k s)
    rw [h2, N21_2.cis_add, cis_pi, ← e]; ring

/-- **The facts on one path of the fibre in one disk.** -/
structure Gdc (p : ConeProfile) (Z : BankPair) (C : Chamber) (d : RoundCell) (r : Radial) (W : ℝ≥0 → ℝ) (T₀ : HField) (N : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0)
    (M : ℕ → HField) : Prop where
  tvs : Tvs p Z C d r W
  past : Past p N r
  gap : ∀ i, ∀ k : (markedWord p).Idx, r.gap (markedWord p) k (s i) ∈ Ioo 0 (2 * π)
  harT : HarmonicDist T₀ (Ao Z)
  hgt : coordField hWin (rh d Complex.I) (aa p d) (chi p.K) T₀ = regular hWin ((d.b.innerWord p.K).mean p.K)
  ker : ∀ i, IsOpen (Ao Z ∩ Or r (s i)) ∧ HarmonicDist (M i) (Ao Z ∩ Or r (s i)) ∧ inheritsOn (Ao Z) (Ao Z ∩ Or r (s i)) T₀ (M i) ∧
    inheritsOn (Or r (s i)) (Ao Z ∩ Or r (s i)) (Eh p.K (N r (s i))) (M i) ∧ ∃ S : Set ℂ, H \ S = Ao Z ∩ Or r (s i) ∧ Grows S (M i)

/-- **The frame of a good path at an observed time.** -/
theorem Gdc.frm {T₀ : HField} {N : Radial → ℝ≥0 → DiskField} {s : ℕ → ℝ≥0} {M : ℕ → HField} (h : Gdc p Z C d r W T₀ N s M) (hK : 0 < p.K) (hχ : chi p.K ≠ 0)
    (hv : (d.b.innerWord p.K).legal) {i : ℕ} {t : ℝ≥0} (h0 : 0 < t) (hti : globalTime (jj d r C) t = s i) :
    ∃ S : Set ℂ, H \ S = Ao Z ∩ Or r (s i) ∧ Frm p.K (d.b.innerWord p.K) Complex.I (rh d Complex.I) (aa p d) (aL d) (ae p d) (Ao Z) (Or r (s i)) S (Qv p r (s i)) (tr r).W (s i) T₀
      (Eh p.K (N r (s i))) (M i) (hatX (jj d r C)) t (Gi (jj d r C) t) (W t) := by
  obtain ⟨x, hx⟩ := h.tvs.shp
  have T := h.tvs
  have hcht := cell_cht hx T.mem T.fits
  have hconf := rh_conf I_H hcht
  have hlift := al_lift hx T.mem T.fits T.arg
  have hae : Harmonic H (ae p d) := ae_harm hx T.mem T.fits
  have hang : Ang (rh d Complex.I) (aa p d) := ⟨fun z hz => (hlift.2 z hz).1, (N43_3Fin.Rst.lift_harm hconf.hol hlift).add hae⟩
  have hcomp := ao_comp hx T.mem T.fits
  have hst : ((s i : ℝ≥0) : ℝ≥0∞) < (tr r).life := (show (tr r).life = ⊤ from h.past.tame.life) ▸ ENNReal.coe_lt_top
  have hWh := T.trw.whole
  have hres := (N21_1Pair.radial_residual_open hWh.valid hst).1
  have hFc := Fi_conf T.trw.hval t
  obtain ⟨-, k2, k3, k4, S, k5, k6⟩ := h.ker i
  have hP : ∀ z ∈ H, (jj d r C).P ((jj d r C).F (pt z)) = pt (rh d Complex.I z) := fun z hz => rh_pt hcht hz
  have hU : (jj d r C).P '' (jj d r C).C.U = pt '' (rh d Complex.I '' H) := by
    have e1 : (jj d r C).C.U = (jj d r C).F '' half := (N38_1Fin.frontier_strip T.chart).2.2
    rw [e1, image_image]
    show (fun x => (jj d r C).P ((jj d r C).F x)) '' (pt '' H) = _
    rw [image_image, image_image]
    exact image_congr hP
  refine ⟨S, k5, ?_⟩
  refine
    { pos := hK, leg := hv, conf := hconf, lift := hlift, split := fun _ => rfl, eharm := hae, ebd := ae_bd hx T.mem T.fits T.arg hFc.1 hFc.2.injOn (fun y hy => T.fi_mem t hy)
        (N66_3Fin.fi_lift T.trw.hval t),
      openA := ao_open hx, subA := sdiff_subset, comp := hcomp, openO := N66_3Fin.ed_open I_H hres sdiff_subset,
      subO := ?_, compO := rad_comp I_H hWh.valid hWh.life hWh.cont (s i), offS := k5, harmT := h.harT, harmR := ?_, harmM := k5 ▸ k2, grow := k6, oddT := k5 ▸ k3, oddR := k5 ▸ k4,
      bdry := bank_heights hconf hang (ao_open hx) sdiff_subset (SphereTopology.isComp_subset hcomp) h.harT h.hgt, ck := ⟨I_H, hWh.cont, hWh.valid.2 _ hst⟩,
      rad := fun P hP => rad_val T.gen h.past.tame.life h.past.mean hP, val := T.trw.hval, open' := ?_, mem := ?_, cont := T.grd.loc.cont t, diff := T.grd.loc.diff t,
      maps := T.grd.loc.inD t, incl := fun y hy => ?_, circ := fun y hy => ?_, lim := ?_ }
  · rintro _ ⟨q, hq, rfl⟩; exact dh_mem I_H hq.1
  · have h1 := rad_harm (p := p) (s := s i) h.past.tame.life h.past.mean (by
      have e : r.residual (s i) = (fun z => -z) ⁻¹' (tr r).residual (s i) := by rw [res_tr T.gen]; ext z; simp
      rw [e]; exact hres.preimage continuous_neg)
    unfold Gra.Or; rw [res_tr T.gen (s i)]; exact h1
  · have h1 := T.grd.reg t
    rw [hU, hti, image_image, image_image] at h1
    have h2 : (fun x => (jj d r C).P ((jj d r C).F (pt x))) '' (H \ Kf (hatX (jj d r C)) t) = pt '' (rh d Complex.I '' (H \ Kf (hatX (jj d r C)) t)) := by
      rw [image_image]; exact image_congr fun z hz => hP z hz.1
    rw [h2, ← image_inter (f := (pt : ℂ → Sph)) fun _ _ h => OnePoint.coe_injective h] at h1
    rw [inter_comm]
    exact image_injective.2 (fun _ _ h => OnePoint.coe_injective h) h1
  · have h1 := T.grd.loc.mid t
    rwa [← T.grd.edg, ← T.grd.edg] at h1
  · have h1 := T.incl t hy; rwa [hti] at h1
  · rw [T.grd.edg, T.grd.edg] at hy; exact T.grd.loc.circ t y hy
  · have h1 := T.lim hK hχ h.past.mean h.past.force h0 (by rw [hti]; exact h.gap i)
    rw [hti] at h1
    rwa [T.grd.edg, T.grd.edg]

end IGBlueprint.Lib.N72_6Fin.Mea
