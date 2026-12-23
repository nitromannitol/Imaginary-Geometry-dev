import IGBlueprint.Lib.N7_4FinZSC
import IGBlueprint.Lib.N7_4FinAY

/-!
# Node 7.4: the balance identity for walls with zero steps

`walks_nz`: the walks in the pocket of a line along a wall and along the wall without its zero steps have the
same law. `core_of_nz`: the balance identity for walls without zero steps gives it for all walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Side1 realPt_mem seen)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

theorem seen_nz (s : Side) (u : Wall) (f : SphereMap) (y : ℝ) : seen s (nzw u) f y = seen s u f y := by
  unfold N7_3Fin.seen
  rw [nzw_val]

/-- The wall that remains in the pocket does not see the zero steps. -/
theorem rem_nz {M : Curve} (h : Side1 s.opp M (incident M s.sign)) (hu : u.valid) {p : Pass} (hp : p.good)
    (hs : p.side = s) (hd : p.data = (nzw u).inSide (incident M s.sign)) :
    N7_3Fin.rem s (u, bk ((incident M s.sign).chart ∘ ret s p.arc)) =
      N7_3Fin.rem s (nzw u, bk ((incident M s.sign).chart ∘ ret s p.arc)) := by
  subst hs
  have hS := (N7_3Fin.side1_incident (s := p.side) (A := p.arc)
    ⟨hp.2.1.1, hp.2.1.2.2, hp.2.2.2.1⟩ hp.2.2.1 hp.2.1.2.1).2
  have hd1 : p.describes p.remaining := hp.2.2.2.2.2.2.1
  rw [← (rem_pocket h (nzw_valid hu) hp rfl hd).1]
  refine (N7_3Fin.rem_of (h.emb.comp hS.emb) hd1.1 hd1.2.1 (hd1.2.2.mono fun r hr => ?_)).symm
  rw [hr.trans (N7_3Fin.exposed_eq p r), hd]
  exact (seen_comp h (nzw_valid hu) (fun y => hS.emb.maps (realPt_mem y)) _).trans (seen_nz _ _ _ _)

/-- **The walks in the pocket of a line do not see the zero steps.** -/
theorem walks_nz (hk : ordinary k) (hu : u.valid) {M : Curve} (hM : Line M) (hg : M ∈ Gd s) :
    bufferedWalks k s u M = bufferedWalks k s (nzw u) M := by
  have h1 : Side1 s.opp M (incident M s.sign) := side1_pk hM hg
  have hu0 := nzw_valid hu
  obtain ⟨hv, -, -⟩ := inSide_facts h1 hu
  obtain ⟨hv0, -, -⟩ := inSide_facts h1 hu0
  have hvv := nzw_inSide u (incident M s.sign)
  set χ := (incident M s.sign).chart with hχ
  set v := u.inSide (incident M s.sign) with hvd
  set v0 := (nzw u).inSide (incident M s.sign) with hvd0
  have hc : ContinuousOn χ (closure half) := h1.emb.cont
  have hP : (Curve.const (pt 0)).finish = χ (pt 0) := by
    rw [show χ (pt 0) = pt 0 from h1.ends.1]; exact (N8_4Fin.const_ends _).2
  refine Measure.ext fun B hB => ?_
  have hΦ : Measurable fun q : Curve × WalkPair => B.indicator (fun _ => (1 : ℝ≥0∞)) q.2 :=
    (measurable_const.indicator hB).comp measurable_snd
  have e1 : ∀ ν : Measure WalkPair, ν B = ∫⁻ x, (fun q : Curve × WalkPair => B.indicator (fun _ => (1 : ℝ≥0∞)) q.2) (M, x) ∂ν :=
    fun ν => by
      show _ = ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν
      rw [lintegral_indicator_const hB, one_mul]
  rw [e1, e1, buf_sup hk hu hΦ hM hg, buf_sup hk hu0 hΦ hM hg]
  set Φ : Curve × WalkPair → ℝ≥0∞ := fun q => B.indicator (fun _ => (1 : ℝ≥0∞)) q.2
  refine iSup_congr fun m => ?_
  have hpl : ∀ w : Wall, Measurable (pull (Curve.const (pt 0)) χ (Dp k s w Φ m)) := fun w =>
    measurable_pull (measurable_Dp hΦ m)
  have e2 : ∀ (w w' : Wall) (_ : (w'.inSide (incident M s.sign)).valid) (n : ℕ),
      VV k s (Dp k s w Φ m) n (M, uini k s w' M) = val k s (fun A => pull (Curve.const (pt 0)) χ (Dp k s w Φ m) (M, A)) n
        (st0 (passWord k s (w'.inSide (incident M s.sign)))) := fun w w' hw' n => by
    unfold uini
    rw [VV_pre hk (measurable_Dp hΦ m) hc hP n M (inw_ini hk hw'), VV_inw hk (hpl w) n M (inw_ini hk hw')]
  simp only [e2 u u hv, e2 (nzw u) (nzw u) hv0]
  rw [sup_zero hk hv, ← hvv]
  refine iSup_congr fun n => ?_
  have hD : Dbl k s v0 := dbl_of (base_of (fun k s u hk hu => IGBlueprint.n7_3 k s u hk hu) hk hv0)
  have hmm : ∀ w : Wall, Measurable fun A => pull (Curve.const (pt 0)) χ (Dp k s w Φ m) (M, A) := fun w =>
    (hpl w).comp (measurable_const.prodMk measurable_id)
  refine ((up_gen hk hD (hmm u) n).2.trans ?_).trans (up_gen hk hD (hmm (nzw u)) n).2.symm
  refine lintegral_congr_ae ?_
  filter_upwards [N7_3Fin.two_good (s := s) hk hv0] with h ⟨hh, _, _⟩
  refine if_congr Iff.rfl ?_ rfl
  set A := (upPass k s v0 h).arc with hAd
  have hS : Side1 s A (incident A s.opp.sign) := (N7_3Fin.side1_incident (s := s) (A := A)
    ⟨hh.2.1.1, hh.2.1.2.2, hh.2.2.2.1⟩ hh.2.2.1 hh.2.1.2.1).2
  have hjoin : (Curve.const (pt 0)).join (imgB (bk χ, A)) = A.map χ := by
    rw [imgB_bk hc hS.walk.sub]
    have h2 := N7_3Fin.const_join (N7_3Fin.simple_map hS.simple hS.walk.sub hc h1.emb.inj)
    rwa [(N7_3Fin.map_facts hS.walk.sub hc).1, hS.walk.start, show χ (pt 0) = pt 0 from h1.ends.1] at h2
  have hr := rem_nz h1 hu hh rfl rfl
  unfold pull Dp dwd
  rw [hjoin, gB_eq hM hg hS]
  exact congrArg (fun r => VV k s.opp (GP s Φ) m ((M, A.map χ), st0 (passWord k s.opp (N7_3Fin.flM r)))) hr

/-! ### The profile -/

/-- The profile without the zero steps of its walls. -/
def nzp (q : Profile) : Profile := ⟨fun s => nzw (q.wall s), q.one, q.r⟩

variable {q : Profile}

theorem nzp_valid (hq : q.valid) : (nzp q).valid := ⟨fun s => nzw_valid (hq.1 s), hq.2⟩

theorem nzp_ends (he : q.endsOK) : (nzp q).endsOK := fun s hs => nzw_ends (he s hs)

/-- The restricted law does not see the zero steps. -/
theorem nzp_restricted (hk : ordinary k) (hq : q.valid) : (nzp q).restricted k = q.restricted k := by
  have h : chordal k ((nzp q).actual k) = chordal k (q.actual k) := by
    refine N14_1.chordal_eq_of_cum hk.1 (N9_1Fin.ordered_wordFor (nzp_valid hq) k id)
      (N9_1Fin.ordered_wordFor hq k id) fun d r hr => ?_
    unfold Profile.actual
    by_cases hd : q.required d
    · rw [N9_1Fin.cum_required (p := nzp q) hd (nzw_valid (hq.1 d)) k id hr, N9_1Fin.cum_required hd (hq.1 d) k id hr]
      exact congrArg (avoid k + ·) (nzw_val _ _)
    · rw [N9_1Fin.cum_free (p := nzp q) hd k id hr, N9_1Fin.cum_free hd k id hr]
      rfl
  unfold Profile.restricted
  rw [h]
  rfl

/-- The walks do not see the zero steps. -/
theorem nzp_K (hk : ordinary k) (hq : q.valid) (he : q.endsOK) :
    ∀ᵐ M ∂q.restricted k, q.K k M = (nzp q).K k M := by
  filter_upwards [ae_res hk hq he] with M hM
  have h : ∀ d, q.sideKernel k d M = (nzp q).sideKernel k d M := fun d => by
    by_cases hd : q.required d
    · exact (ite_eq_left hd).trans ((walks_nz hk (hq.1 d) hM.1 (hM.2 d hd)).trans
        (ite_eq_left (show (nzp q).required d from hd)).symm)
    · exact (ite_eq_right hd).trans (ite_eq_right (show ¬ (nzp q).required d from hd)).symm
  unfold Profile.K
  rw [h, h]

/-- **The balance identity for walls without zero steps gives it for all walls.** -/
theorem core_of_nz {k : ℝ} {q : Profile} (hk : ordinary k)
    (h : ∀ q' : Profile, q'.valid → q'.endsOK → (∀ d, q'.required d → ∀ i, (q'.wall d).diff i ≠ 0) → Core k q')
    (hq : q.valid) (he : q.endsOK) : Core k q := by
  obtain ⟨D, Λ, hR, hK, hD, hBI⟩ := h (nzp q) (nzp_valid hq) (nzp_ends he) fun d _ => nzw_diff _
  rw [nzp_restricted hk hq] at hK hD hBI
  have hKK := nzp_K hk hq he
  refine ⟨D, Λ, ⟨hR.meas, hR.fin, hR.left, hR.right, hR.eq⟩, hK.congr (hKK.mono fun _ h => h.symm), ?_, fun G hG => ?_⟩
  · filter_upwards [hD, hKK] with M h1 h2
    rw [h2]
    exact h1
  · have e : ∀ F : Curve × Walks → ℝ≥0∞, ∫⁻ M, ∫⁻ W, F (M, W) ∂q.K k M ∂q.restricted k =
        ∫⁻ M, ∫⁻ W, F (M, W) ∂(nzp q).K k M ∂q.restricted k := fun F =>
      lintegral_congr_ae (hKK.mono fun M h => by beta_reduce; rw [h])
    rw [e, e]
    exact hBI G hG

end IGBlueprint.Lib.N7_4Fin
