import IGBlueprint.Lib.N63_6FinTpf
import IGBlueprint.Lib.N62_1FinOut
import IGBlueprint.Lib.N62_2FinChr

/-!
# Node 63.6: the field seen from one corner of a slit

`slit_lift`, `slit_out`: the argument of the hydrodynamic chart is a lift, with limit `0` at infinity and beyond the corners. `viewed_eq`:
the field seen from a corner is one reading of the (mirrored) angle field; `bs_lift`, `bs_out`: its argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin IGBlueprint.Lib.N29_4Fin
open InteractingSLE (IsHPHull fillH)
open InteractingSLE.HalfPlaneSep
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)
open IGBlueprint.Lib.N62_7Fin (Slit viewed)
open IGBlueprint.Lib.N43_3Fin (flip)

local notation "QH" => QuantumZipper.H

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ}

theorem slit_near (S : Slit A z x e p) : NearId (hf A) := by
  obtain ⟨M, hM⟩ := S.bdd
  exact ⟨(conf_at S.hy).1, S.bij.injOn, S.cont, max M 1, by positivity, fun v hv => (hM v hv).trans (le_max_left _ _)⟩

/-- The argument is a lift, with limit `0` at infinity. -/
theorem slit_lift (S : Slit A z x e p) : Lift H (hf A) A.hydroArg ∧ Tendsto A.hydroArg (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
  have ha := S.hy
  have hbij : BijOn (hf A) QH (QH \ Kf A.halfCut 1) := (conf_at ha).2
  have hd : DifferentiableOn ℂ (hf A) QH := (conf_at ha).1
  have hθ : ∀ w ∈ QH, A.hydroArg w = -(Lf A.halfCut 1 (hf A w)).im := fun w hw => by
    show -A.halfCut.argDeriv 1 (hf A w) = _
    rw [argDeriv_eq_at ha (hbij.mapsTo hw)]
  have hLc : ContinuousOn (fun w => (Lf A.halfCut 1 w).im) (QH \ Kf A.halfCut 1) :=
    Complex.continuous_im.comp_continuousOn (canon_at ha).1.1.continuousOn
  refine ⟨⟨((hLc.comp hd.continuousOn hbij.mapsTo).neg).congr hθ, fun w hw => ?_⟩, ?_⟩
  · rw [hθ w hw]
    have h1 := argOf_canon ha (hbij.mapsTo hw)
    have h2 := ((mapOut_at ha).1.1.differentiableAt (ha.hull.isOpen.mem_nhds (hbij.mapsTo hw))).hasDerivAt
    have h3 := (hd.differentiableAt (isOpen_uh.mem_nhds hw)).hasDerivAt
    have h4 : HasDerivAt (fun w => w) (deriv (Gf A.halfCut 1) (hf A w) * deriv (hf A) w) w := by
      refine (h2.comp w h3).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_uh.mem_nhds hw] with v hv using (Gf_f ha hv).symm
    have h5 := h4.unique (hasDerivAt_id' w)
    have h6 : deriv (hf A) w = (deriv (Gf A.halfCut 1) (hf A w))⁻¹ := eq_inv_of_mul_eq_one_right h5
    rw [h6]
    exact N25_6Fin.argOf_inv h1
  · have h1 := (Complex.continuous_im.tendsto _).comp (canon_tendsto_zero ha.hull (mapOut_at ha) (canon_at ha))
    have h2 : Tendsto (hf A) (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ ⊓ 𝓟 (QH \ Kf A.halfCut 1)) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · obtain ⟨M, -, hM⟩ := (slit_near S).near
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have h3 : Tendsto (fun w : ℂ => ‖w‖ - M) (Bornology.cobounded ℂ ⊓ 𝓟 H) atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
        refine tendsto_atTop_mono' _ ?_ h3
        filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw
        have h4 := hM w (le_of_lt hw)
        have h5 := norm_sub_norm_le w (hf A w)
        rw [norm_sub_rev] at h5; linarith
      · filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw using hbij.mapsTo hw
    have h3 := (h1.comp h2).neg
    simp only [Complex.zero_im, neg_zero] at h3
    refine h3.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw
    rw [hθ w hw]; rfl

/-- Beyond the corners the argument tends to `0`. -/
theorem slit_out (S : Slit A z x e p) {t : ℝ} (ht : t ∉ Icc (e .left) (e .right)) : Tendsto A.hydroArg (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨Λ, hΛ⟩ := (slit_near S).exists_secArg
  have hup : MapsTo (hf A) QH QH := fun w hw => (S.ext_sub_H (S.bij.mapsTo hw)).1
  have him : ∀ s : ℝ, s ∉ Icc (e .left) (e .right) → (hf A s).im = 0 := fun s hs => by rw [(S.out_real hs).2]; exact ofReal_im _
  have key : Tendsto (fun y => Λ (y, y)) (𝓝[QH] (t : ℂ)) (𝓝 0) := by
    rcases not_and_or.1 ht with ht | ht
    · have ht := not_le.1 ht
      exact (N43_3Fin.Rst.outer (slit_near S) hup hΛ (a := t - 1) (b := e .left) fun s hs => him s fun h => absurd h.1 (not_le.2 hs.2)).2 t
        ⟨by linarith, ht⟩
    · have ht := not_le.1 ht
      exact (N43_3Fin.Rst.outer (slit_near S) hup hΛ (a := e .right) (b := t + 1) fun s hs => him s fun h => absurd h.2 (not_le.2 hs.1)).2 t
        ⟨ht, by linarith⟩
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact N43_3Fin.Rst.diag_eq hΛ (slit_lift S).1 (slit_lift S).2 y hy

/-- The argument of the chart seen from the corner `P`. -/
def bs (A : Curve) (s : Side) (P : ℝ) (v : ℂ) : ℝ := s.sign * A.hydroArg (P + sg s v)

theorem mv_H (s : Side) (P : ℝ) {v : ℂ} : (P:ℂ) + sg s v ∈ H ↔ v ∈ H := by
  show 0 < ((P:ℂ) + sg s v).im ↔ 0 < v.im; rw [arg_mem_iff]

theorem sh_diff (S : Slit A z x e p) (P : ℝ) : DifferentiableOn ℂ (fun w => hf A (P + w)) H :=
  (conf_at S.hy).1.comp (by fun_prop) fun v hv => by
    have hv' : 0 < v.im := hv
    show 0 < ((P:ℂ) + v).im; simpa using hv'

theorem sh_lift (S : Slit A z x e p) (P : ℝ) : Lift H (fun w => hf A (P + w)) (fun w => A.hydroArg (P + w)) := by
  have hm : MapsTo (fun w : ℂ => (P:ℂ) + w) H H := fun v hv => by
    have hv' : 0 < v.im := hv
    show 0 < ((P:ℂ) + v).im; simpa using hv'
  refine ⟨(slit_lift S).1.1.comp (by fun_prop) hm, fun v hv => ?_⟩
  have h1 := (slit_lift S).1.2 _ (hm hv)
  rwa [← deriv_comp_const_add (f := hf A) (P:ℂ) v] at h1

theorem bs_lift (S : Slit A z x e p) (s : Side) (P : ℝ) : Lift H (fs A s P) (bs A s P) :=
  sg_lift s QuantumZipper.isOpen_H (fun v hv => by show 0 < (sg s v).im; rw [sg_im]; exact hv) (sh_diff S P) (sh_lift S P)

theorem bs_out (S : Slit A z x e p) (s : Side) {P t : ℝ} (ht : P + s.sign * t ∉ Icc (e .left) (e .right)) :
    Tendsto (bs A s P) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have h1 := slit_out S ht
  have h2 : Tendsto (fun v : ℂ => (P:ℂ) + sg s v) (𝓝[H] (t : ℂ)) (𝓝[H] ((P + s.sign * t : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun v : ℂ => (P:ℂ) + sg s v := continuous_const.add (sg_cont s)
      have h4 := h3.tendsto (t:ℂ)
      rw [sg_real, ← ofReal_add] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv using (mv_H s P).2 hv
  have h3 := (h1.comp h2).const_mul s.sign
  rwa [mul_zero] at h3

/-- **The field seen from a corner.** -/
theorem viewed_eq {a : Arrival} (S : Slit a.stem z x e p) (s : Side) :
    viewed flip a s = coordField hWin (fs a.stem s (a.port s)) (bs a.stem s (a.port s)) (chi a.k) (flp s a.angleField) := by
  have hc := conf_at S.hy
  have hH : MapsTo (hf a.stem) H H := fun w hw => (S.ext_sub_H (S.bij.mapsTo hw)).1
  have hm : MapsTo (fun w : ℂ => (a.port s:ℂ) + w) H H := fun v hv => by
    have hv' : 0 < v.im := hv
    show 0 < ((a.port s:ℂ) + v).im; simpa using hv'
  have hu : a.unzipped = coordField hWin (hf a.stem) a.stem.hydroArg (chi a.k) a.angleField := rfl
  have h1 : moveField hWin (a.port s) 0 a.unzipped =
      coordField hWin (fun w => hf a.stem (a.port s + w)) (fun w => a.stem.hydroArg (a.port s + w)) (chi a.k) a.angleField := by
    have h2 : moveField hWin (a.port s) 0 a.unzipped = coordField hWin (fun w => (a.port s:ℂ) + w) (fun _ => 0) (chi a.k) a.unzipped := by
      unfold moveField coordField
      congr 1
      · funext w; exact add_comm _ _
      · funext w; simp
    rw [h2, hu]
    exact N14_1.coordField_comp_on (chi a.k) hc.1 S.bij.injOn hH (slit_lift S).1.1 (by fun_prop) (fun u _ v _ h => add_left_cancel h) hm
      continuousOn_const (fun _ _ => rfl) (fun _ _ => add_zero _) _
  have h3 := flp_read s (sh_diff S (a.port s)) (fun u hu v hv h => add_left_cancel (S.bij.injOn (hm hu) (hm hv) h)) (fun v hv => hH (hm hv))
    (sh_lift S (a.port s)).1 (chi a.k) a.angleField
  exact (congrArg (flp s) h1).trans h3

end IGBlueprint.Lib.N63_6Fin
