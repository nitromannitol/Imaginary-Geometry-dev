import IGBlueprint.Lib.N50_2FinRad
import IGBlueprint.Lib.N57_2FinCov
import IGBlueprint.Lib.N50_2FinMon
import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N36_2FinBra

/-!
# Node 50.2: a first part of the lifted path

`lift_det`: if the radial path up to some time is, on a clock `ν`, the image of a path `G` of the cover which starts at `∞` and never visits `0`, and
`G` visits its end only at the end, then the lifted path begins with `G`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N57_2Fin (liftF liftC liftF_cont liftF_cover liftF_zero liftF_one liftF_ne wp wp_wc cover_wp lift_ok)
open IGBlueprint.Lib.N59_2Fin (wc wc_pole continuousAt_wc)
open IGBlueprint.Lib.N60_2Fin (cis_ne)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_run map_ofFun)

local notation "I" => unitInterval

/-- The clock of the path in the half-plane. -/
theorem half_clock {r : Radial} (h : Whole r) {q : ℂ} (hq : q ∈ H) : ∃ φ : ℝ → ℝ, Mon φ 0 1 0 1 ∧ StrictMonoOn φ (Icc 0 1) ∧
    ∀ s ∈ I, (r.path.map (diskToHalf q)).run (φ s) = diskToHalf q (pathF r s) := by
  obtain ⟨E, hE⟩ := N36_2Fin.branch_clock (r := r) ⟨h.life, h.valid, h.lim, h.cont⟩ hq
  have e : ∀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1), ((E (projIcc 0 1 zero_le_one x) : unitInterval) : ℝ) = E ⟨x, hx⟩ := fun hx => by rw [projIcc_of_mem _ hx]
  refine ⟨fun x => E (projIcc 0 1 zero_le_one x), ⟨fun x hx y hy hxy => ?_, fun x _ => (E _).2, fun y hy => ⟨E.symm ⟨y, hy⟩, (E.symm _).2, ?_⟩⟩,
    fun x hx y hy hxy => ?_, fun s hs => ?_⟩
  · exact Subtype.coe_le_coe.2 (E.monotone (monotone_projIcc _ hxy))
  · show ((E (projIcc 0 1 zero_le_one ((E.symm ⟨y, hy⟩ : unitInterval) : ℝ)) : unitInterval) : ℝ) = y
    rw [projIcc_val, E.apply_symm_apply]
  · show ((E _ : unitInterval) : ℝ) < E _
    rw [e hx, e hy]; exact Subtype.coe_lt_coe.2 (E.strictMono (show (⟨x, hx⟩ : unitInterval) < ⟨y, hy⟩ from hxy))
  · show (r.path.map (diskToHalf q)).run (E _) = _
    rw [e hs]; exact hE ⟨s, hs⟩

/-- **A first part of the lifted path.** -/
theorem lift_det {r : Radial} {q : ℂ} (R : Rgd q r) (hq : q ∈ H) {G : ℝ → Sph} (hG : ContinuousOn G I) (hne : ∀ u ∈ I, G u ≠ pt 0)
    (h0 : G 0 = pole) (h1 : ∀ u ∈ I, u < 1 → G u ≠ G 1) (h1' : G 1 ≠ pole) {ν : ℝ → ℝ} {m' : ℝ} (hν : Mon ν 0 1 0 m') (hm : m' < 1)
    (e : ∀ u ∈ I, (r.path.map (diskToHalf q)).run (ν u) = diskToHalf q (coverDisk q (G u))) :
    (liftC r).firstTime {pole} = 0 ∧ 0 < (liftC r).firstTime {G 1} ∧ (liftC r).firstTime {G 1} < 1 ∧
      (liftC r).part 0 ((liftC r).firstTime {G 1}) = Curve.ofFun G := by
  have hA := R.gen
  have hs0 := R.start
  obtain ⟨φ, P1, P2, P3⟩ := half_clock R.whole hq
  obtain ⟨ι, J1, J2, J3⟩ := P1.inv P2
  have hm0 : 0 ≤ m' := (hν.maps 0 ⟨le_rfl, zero_le_one⟩).1.trans (hν.maps 0 ⟨le_rfl, zero_le_one⟩).2
  have hι1 : ι 1 = 1 := J1.right zero_le_one
  set v := ι m' with hv
  have hv1 : v < 1 := by rw [← hι1]; exact J2 ⟨hm0, hm.le⟩ ⟨zero_le_one, le_rfl⟩ hm
  set lam : ℝ → ℝ := ι ∘ ν with hlam
  have hνI : ∀ u ∈ I, ν u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨(hν.maps u hu).1, (hν.maps u hu).2.trans hm.le⟩
  have hφι : ∀ t ∈ Icc (0:ℝ) 1, φ (ι t) = t := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := P1.surj t ht
    rw [J3 x hx]
  have L1 : Mon lam 0 1 0 v := by
    have h2 : Mon ι 0 m' (ι 0) (ι m') := Mon.of_cont (J1.mono.mono (Icc_subset_Icc_right hm.le)) (J1.cont.mono (Icc_subset_Icc_right hm.le)) hm0
    rw [J1.left zero_le_one] at h2
    exact hν.comp h2
  have hlam1 : ∀ u ∈ I, lam u < 1 := fun u hu => (L1.maps u hu).2.trans_lt hv1
  have hlamI : ∀ u ∈ I, lam u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨(L1.maps u hu).1, (hlam1 u hu).le⟩
  have hkey : ∀ u ∈ I, coverDisk q (G u) = pathF r (lam u) := fun u hu => by
    have h2 := P3 (lam u) (hlamI u hu)
    rw [show φ (lam u) = ν u from hφι _ (hνI u hu), e u hu] at h2
    exact N36_2Fin.inj_toHalf hq h2
  have hFc := liftF_cont R.whole hA
  have hrun : ∀ u ∈ I, liftF r (lam u) = G u := by
    have hE : ContinuousOn (fun t => wc (liftF r (lam t))) (Icc 0 1) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (g := wc) (f := liftF r ∘ lam) (continuousAt_wc (liftF_ne (hlam1 t ht))) ((hFc.comp L1.cont hlamI) t ht)
    have hW : ContinuousOn (fun t => wc (G t)) (Icc 0 1) := fun t ht => (continuousAt_wc (hne t ht)).comp_continuousWithinAt (hG t ht)
    intro u hu
    have h2 := N49_3Fin.lift_const (θ := fun t => Complex.I * wc (G t)) (θ' := fun t => Complex.I * wc (liftF r (lam t))) (t := u) hu.1
      (continuousOn_const.mul (hW.mono (Icc_subset_Icc_right hu.2))) (continuousOn_const.mul (hE.mono (Icc_subset_Icc_right hu.2)))
      (fun t ht => by
        have ht' : t ∈ I := ⟨ht.1, ht.2.trans hu.2⟩
        have h3 := (hkey t ht').trans (liftF_cover hA q hs0 _).symm
        rw [← wp_wc (hne t ht'), ← wp_wc (liftF_ne (hlam1 t ht')), cover_wp, cover_wp] at h3
        exact mul_left_cancel₀ (cis_ne _) (OnePoint.coe_injective h3)) ⟨hu.1, le_rfl⟩
    have e0 : lam 0 = 0 := L1.left zero_le_one
    rw [e0, h0, liftF_zero hA, sub_self] at h2
    have h3 : wc (liftF r (lam u)) = wc (G u) := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
    rw [← wp_wc (hne u hu), ← wp_wc (liftF_ne (hlam1 u hu)), h3]
  -- the first visit of the end
  obtain ⟨χ, X⟩ := exists_clocked hFc
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨(L1.maps 0 ⟨le_rfl, zero_le_one⟩).1.trans (L1.maps 0 ⟨le_rfl, zero_le_one⟩).2, hv1.le⟩
  have hlast : lam 1 = v := L1.right zero_le_one
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hvG : liftF r v = G 1 := by rw [← hlast]; exact hrun 1 h1I
  have hbef : ∀ s ∈ Icc (0:ℝ) 1, s < v → liftF r s ≠ G 1 := fun s hs hsv => by
    obtain ⟨u, hu, rfl⟩ := L1.surj s ⟨hs.1, hsv.le⟩
    rw [hrun u hu]
    exact h1 u hu (lt_of_le_of_ne hu.2 fun h => by rw [h, hlast] at hsv; exact lt_irrefl _ hsv)
  have hfirst : (liftC r).firstTime {G 1} = χ v := by
    have a1 : (liftC r).run (χ v) = G 1 := (X.run v hvI).trans hvG
    refine le_antisymm (N16_1Fin.firstTime_le (X.maps hvI) a1) ?_
    obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec (c := liftC r) (z := G 1) ⟨χ v, X.maps hvI, a1⟩
    obtain ⟨s, hs, b3⟩ := X.surj b1
    rw [← b3]
    refine X.mono hvI hs (not_lt.1 fun h => hbef s hs h ?_)
    rw [← X.run s hs, b3]; exact b2
  have hχv := X.maps hvI
  have hst : (liftC r).run 0 = pole := (lift_ok R.whole hA q hs0).2.2.2.1
  have hfin : (liftC r).run 1 = pt 0 := (lift_ok R.whole hA q hs0).2.1
  have a1 : (liftC r).run (χ v) = G 1 := (X.run v hvI).trans hvG
  have hpos : 0 < χ v := lt_of_le_of_ne hχv.1 fun h => h1' (by rw [← a1, ← h, hst])
  refine ⟨le_antisymm (N16_1Fin.firstTime_le ⟨le_rfl, zero_le_one⟩ hst) ?_, by rw [hfirst]; exact hpos, ?_, ?_⟩
  · exact (N17_2Step.firstTime_spec (c := liftC r) (z := pole) ⟨0, ⟨le_rfl, zero_le_one⟩, hst⟩).1.1
  · rw [hfirst]
    exact lt_of_le_of_ne hχv.2 fun h => hne 1 h1I (by rw [← a1, h, hfin])
  · rw [hfirst]
    have hχm : MonotoneOn χ (Icc 0 v) := X.mono.mono (Icc_subset_Icc_right hv1.le)
    have hχM : Mon χ 0 v 0 (χ v) := by
      have := Mon.of_cont hχm (X.toClk.cont.mono (Icc_subset_Icc_right hv1.le)) hvI.1
      rwa [X.toClk.zero] at this
    have M := L1.comp hχM
    show Curve.ofFun (fun s => (liftC r).run (0 + (χ v - 0) * s)) = _
    refine (ofFun_reparam (φ := fun u => χ (lam u) / χ v) ?_ ⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun y hy => ?_⟩ fun u hu => ?_).symm
    · exact ((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn
    · exact div_le_div_of_nonneg_right (M.mono hx hy hxy) hpos.le
    · exact ⟨div_nonneg (M.maps x hx).1 hpos.le, (div_le_one hpos).2 (M.maps x hx).2⟩
    · obtain ⟨x, hx, e2⟩ := M.surj (χ v * y) ⟨mul_nonneg hpos.le hy.1, mul_le_of_le_one_right hpos.le hy.2⟩
      refine ⟨x, hx, ?_⟩
      show χ (lam x) / χ v = y
      rw [show χ (lam x) = χ v * y from e2]; field_simp
    · show (liftC r).run (0 + (χ v - 0) * (χ (lam u) / χ v)) = G u
      rw [show 0 + (χ v - 0) * (χ (lam u) / χ v) = χ (lam u) by field_simp; ring]
      exact (X.run _ (hlamI u hu)).trans (hrun u hu)

end IGBlueprint.Lib.N50_2Fin
