import IGBlueprint.Lib.N6_5FinPin

/-!
# Node 6.5: the first case

`pin_rev`: the reversal statement for the words `pin σ b m ρ` with `-2 < b < 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)

variable {k b m ρ : ℝ}

/-- Beside a typical left curve, the reversed law of the right curve is the weighted resampling
law of the reversed word. -/
theorem beside (h32 : H32) (hY : PairStatement) (hB : OneSided) (hk : flowing k) (hb : -2 < b)
    (hb0 : b < 0) (hm : -2 < m) (hρ : -2 < m + ρ) :
    ∀ᵐ c ∂chordal k (wC b m ρ), ∃ D : ℝ≥0∞, D ≠ 0 ∧ D ≠ ∞ ∧
      (sample k (wY m ρ) b .right c).map changeEnds =
        D • (sample k (wY m ρ).check b .left (changeEnds c)).withDensity
          fun y => ENNReal.ofReal (Tv k (wY m ρ).right y) := by
  have ho := flow_ordinary hk
  have me := N17_2Rev.measurable_changeEnds
  have mee := me.prodMap me
  have lY := wY_legal hm hρ
  have lC := wC_legal hb hb0 hm hρ
  have lY' := N7_1K.legal_check lY
  have lC' := N7_1K.legal_check lC
  have i1 := prob_chordal hk.1 lY
  have i2 := prob_chordal hk.1 lC
  have i3 := prob_chordal hk.1 lY'
  have i4 := prob_chordal hk.1 lC'
  have i5 := prob_reverse hk.1 lY
  have i6 := prob_reverse hk.1 lC
  -- the pair and the pair with the reversed words
  obtain ⟨J, ⟨κ, hκ, J1, κ1⟩, ⟨η, hη, J2, η1⟩⟩ := exists_pair hY hk hb lC lY
    (fun r hr => by rw [(wC_cum b m ρ hr).1, (wY_cum m ρ hr).1]; ring)
    (fun r hr => by rw [(wC_cum b m ρ hr).2, (wY_cum m ρ hr).2]; ring)
  obtain ⟨J', ⟨κ', hκ', J1', κ1'⟩, ⟨η', hη', J2', η1'⟩⟩ := exists_pair hY hk hb lY' lC'
    (fun r hr => check_shift (s := .right) (d := b + 2) (fun r hr => by
      rw [(wC_cum b m ρ hr).2, (wY_cum m ρ hr).2]; ring) hr)
    (fun r hr => by
      have := check_shift (u := wY m ρ) (v := wC b m ρ) (s := .left) (d := b + 2) (fun r hr => by
        rw [(wC_cum b m ρ hr).1, (wY_cum m ρ hr).1]; ring) hr
      have e : (wY m ρ).check.cum .right r = (wC b m ρ).check.cum .right r + (b + 2) := this
      rw [e]; ring)
  obtain ⟨K, K0, K1, hK⟩ := wY_rev hB hk hm hρ
  set T : Curve → ℝ≥0∞ := fun y => ENNReal.ofReal (Tv k (wY m ρ).right y) with hT
  have mT : Measurable T := (measurable_Tv _ _).ennreal_ofReal
  have T0 : ∀ y, T y ≠ 0 := fun y => (ENNReal.ofReal_pos.2 (Tv_pos _ _ _)).ne'
  have T1 : ∀ y, T y ≠ ∞ := fun y => ENNReal.ofReal_ne_top
  have hacY : reverseLaw (chordal k (wY m ρ)) ≪ chordal k (wY m ρ).check := by
    rw [hK]
    exact (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  -- the reversed pair in the two orders
  set Λ := J.map (Prod.map changeEnds changeEnds) with hΛ
  have Λ1 : Λ = reverseLaw (chordal k (wC b m ρ)) ⊗ₘ ((κ.comap changeEnds me).map changeEnds) := by
    rw [hΛ, J1]; exact compProd_invol me me changeEnds_invol κ
  have Λ2 : Λ.map Prod.swap =
      reverseLaw (chordal k (wY m ρ)) ⊗ₘ ((η.comap changeEnds me).map changeEnds) := by
    have e : Λ.map Prod.swap = (J.map Prod.swap).map (Prod.map changeEnds changeEnds) := by
      rw [hΛ, Measure.map_map measurable_swap mee, Measure.map_map mee measurable_swap]
      rfl
    rw [e, J2]; exact compProd_invol me me changeEnds_invol η
  have mk1 : IsMarkovKernel ((κ.comap changeEnds me).map changeEnds) :=
    Kernel.IsMarkovKernel.map _ me
  have mk2 : IsMarkovKernel ((η.comap changeEnds me).map changeEnds) :=
    Kernel.IsMarkovKernel.map _ me
  have k1 : ∀ᵐ x ∂reverseLaw (chordal k (wY m ρ)),
      ((η.comap changeEnds me).map changeEnds) x = κ' x := by
    have h1 : ∀ᵐ x ∂reverseLaw (chordal k (wY m ρ)),
        κ' x = sample k (wC b m ρ).check b .right x :=
      hacY.ae_le (sample_of ho lC' hb (legal_good ho lY') κ1')
    have h2 : ∀ᵐ x ∂reverseLaw (chordal k (wY m ρ)),
        ((η.comap changeEnds me).map changeEnds) x = sample k (wC b m ρ).check b .right x := by
      refine AeFactor.ae_map_of_ae me ?_
      filter_upwards [sample_of ho lC hb (legal_good ho lY) η1, ae_fine ho lY (wC b m ρ),
        ae_fine ho lY (flipMarks (wC b m ρ))] with y h3 h4 h5
      have h3' : η y = sample k (wC b m ρ) b .left y := h3
      rw [Kernel.map_apply _ me, Kernel.comap_apply, changeEnds_invol, h3']
      exact flip_none (σ := .left) h32 hk hb lC (by simp [wC, Word.atSide, Side.select]) h4.good
        (h4.thin .left) (h5.changeEnds.thin .right)
    filter_upwards [h1, h2] with x a1 a2 using a2.trans a1.symm
  have Λ3 : Λ = K • (chordal k (wC b m ρ).check ⊗ₘ η').withDensity fun p => T p.2 := by
    have e1 : Λ.map Prod.swap = K • J'.withDensity fun p => T p.1 := by
      rw [Λ2, Measure.compProd_congr k1, hK, Measure.compProd_smul_left,
        Measure.withDensity_compProd mT, ← J1']
    have m1 : Measurable fun p : Curve × Curve => T p.1 := mT.comp measurable_fst
    have h3 := swap_withDensity (μ := J') m1
    rw [← swap_swap Λ, e1, Measure.map_smul _ measurable_swap.aemeasurable, h3, J2']
    rfl
  obtain ⟨hac, hD⟩ := tilt_kernel mT T0 T1 (Λ1.symm.trans Λ3)
  have h1 : ∀ᵐ x ∂reverseLaw (chordal k (wC b m ρ)),
      η' x = sample k (wY m ρ).check b .left x :=
    hac.ae_le (sample_of ho lY' hb (legal_good ho lC') η1')
  filter_upwards [ae_of_ae_map me.aemeasurable (h1.and hD), sample_of ho lY hb (legal_good ho lC) κ1]
    with c h2 h3
  obtain ⟨h4, D, D0, D1, h5⟩ := h2
  refine ⟨D, D0, D1, ?_⟩
  rw [Kernel.map_apply _ me, Kernel.comap_apply, changeEnds_invol, h3, h4] at h5
  exact h5

/-- **The first case, mark on the right.** -/
theorem pin_right (h32 : H32) (hY : PairStatement) (hB : OneSided) (hk : flowing k) (hb : -2 < b)
    (hb0 : b < 0) (hm : -2 < m) (hρ : -2 < m + ρ) : Rev k (pin .right b m ρ) := by
  have ho := flow_ordinary hk
  have lY := wY_legal hm hρ
  have lC := wC_legal hb hb0 hm hρ
  have i2 := prob_chordal hk.1 lC
  obtain ⟨c, ⟨D, D0, D1, hD⟩, f1, f2⟩ := ((beside h32 hY hB hk hb hb0 hm hρ).and
    ((ae_fine ho lC (wY m ρ)).and (ae_fine ho lC (flipMarks (wY m ρ))))).exists
  have hc := f1.good
  have hside : (wY m ρ).atSide .right = [(0, m), (1, ρ)] := rfl
  have hone : ∀ n ∈ (wY m ρ).atSide .right, n.1 = 0 ∨ n.1 = 1 := by
    rw [hside]; simp
  have el : low ((wY m ρ).atSide .right) = m := by rw [hside]; simp [low]
  have eh : high ((wY m ρ).atSide .right) = ρ := by rw [hside]; simp [high]
  have hmiss : realPt 1 ∉ c.trace := by simpa using f1.rat 1 one_ne_zero
  obtain ⟨p, q, hM⟩ := exists_mate hc one_ne_zero hmiss
  have hs : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hM.fst) (by simp [Side.sign])
  have hread := reads_pin (b := b) (v := wY m ρ) one_ne_zero hone hM.fst hs
  rw [el, eh] at hread
  have lP := pin_legal (σ := .right) hb hm hρ
  obtain ⟨g1, g2, g3⟩ := one_branch ho hc lY hb (f1.thin .right) (f2.changeEnds.thin .left) hM hs
    ⟨lP, hread⟩
  have hq : q.side = .left := by rw [hM.side, hs]; rfl
  set A := Tv k ((wY m ρ).atSide .right) (changeEnds c) with hA
  have A0 : 0 < A := Tv_pos _ _ _
  have mG : Measurable fun z => ENNReal.ofReal (Gv k (pin .right b m ρ) z) :=
    (measurable_Gv _ _).ennreal_ofReal
  have hfin : ∀ᵐ y ∂sample k (wY m ρ).check b .left (changeEnds c),
      Fine (pin .right b m ρ) (q.branch y) :=
    ae_of_ae_map g2.1 (by rw [g2.2]; exact ae_fine ho (N7_1K.legal_check lP) _)
  have e : (sample k (wY m ρ).check b .left (changeEnds c)).withDensity
      (fun y => ENNReal.ofReal (Tv k (wY m ρ).right y)) =
      (sample k (wY m ρ).check b .left (changeEnds c)).withDensity
        fun y => ENNReal.ofReal A * ENNReal.ofReal (Gv k (pin .right b m ρ) (q.branch y)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [g3, hfin] with y h1 h2
    have h3 := mark_factor (k := k) (b := b) (m := m) (σ := .right) one_ne_zero hone hc hM hq h1 h2
    rw [eh] at h3
    show ENNReal.ofReal (Tv k ((wY m ρ).atSide .right) y) = _
    rw [h3, ENNReal.ofReal_mul A0.le]
  refine ⟨D * ENNReal.ofReal A, mul_ne_zero D0 (ENNReal.ofReal_pos.2 A0).ne',
    ENNReal.mul_ne_top D1 ENNReal.ofReal_ne_top, ?_⟩
  have m2 : Measurable fun z => ENNReal.ofReal A * ENNReal.ofReal (Gv k (pin .right b m ρ) z) :=
    mG.const_mul _
  have g2' : (sample k (wY m ρ).check b .left (changeEnds c)).map q.branch =
      chordal k (pin .right b m ρ).check := g2.2
  have hbr : AEMeasurable q.branch (sample k (wY m ρ).check b .left (changeEnds c)) := g2.1
  have hbr' : AEMeasurable q.branch ((sample k (wY m ρ).check b .left (changeEnds c)).withDensity
      fun y => ENNReal.ofReal A * ENNReal.ofReal (Gv k (pin .right b m ρ) (q.branch y))) :=
    hbr.mono_ac (withDensity_absolutelyContinuous _ _)
  have h4 := map_density hbr m2
  rw [← g1, hD, e, Measure.map_smul _ hbr', h4, g2', mul_smul]
  congr 1
  exact withDensity_smul _ mG

/-- **The first case.** -/
theorem pin_rev (h32 : H32) (hY : PairStatement) (hB : OneSided) (hk : flowing k) (hb : -2 < b)
    (hb0 : b < 0) (σ : Side) (hm : -2 < m) (hρ : -2 < m + ρ) : Rev k (pin σ b m ρ) := by
  cases σ
  · refine rev_swap hk (pin_legal hb hm hρ) ?_
    have e : (pin .left b m ρ).swap = pin .right b m ρ := by
      simp [pin, Word.swap, Side.select]
    rw [e]
    exact pin_right h32 hY hB hk hb hb0 hm hρ
  · exact pin_right h32 hY hB hk hb hb0 hm hρ

end IGBlueprint.Lib.N6_5Fin
