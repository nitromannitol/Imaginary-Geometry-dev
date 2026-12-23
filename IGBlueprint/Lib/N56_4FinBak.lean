import IGBlueprint.Lib.N56_4FinAsm
import IGBlueprint.Lib.N56_6FinBak
import IGBlueprint.Lib.N56_6FinTrn

/-!
# Node 56.4: from early restarts to the whole path (`BackStep`), and the drift (`DriftStep`)

`BackStep`: a point is missed for a while, so its visits are the visits of one point of the circle in the chart at an early restart; for the local
dimensions the chart extends by reflection to a univalent map near this point (`N56_6Fin.exists_arc`, `lv_chart`). `DriftStep` is proved in the files
of 56.6 (`N56_6Fin.driftStep`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis cis_mul tip_zero tip_split pull exists_miss)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N56_1Fin (Col)
open IGBlueprint.Lib.N56_6Fin (an_open exists_arc lv_chart)

/-- **Step 9.** -/
theorem driftStep : DriftStep := N56_6Fin.driftStep

variable {W : Angle}

/-- The local dimensions in the angle. -/
theorem dl_angle {D : ℝ} {j : ℕ} (h : ∀ U : Set ℂ, IsOpen U → (Lv W j ∩ U).Nonempty → dimH (Lv W j ∩ U) = ENNReal.ofReal D) {J : Set ℝ} (hJ : IsOpen J) :
    dimH {x ∈ J | cis x ∈ Lv W j} ≤ ENNReal.ofReal (D) ∧
      ({x ∈ J | cis x ∈ Lv W j}.Nonempty → dimH {x ∈ J | cis x ∈ Lv W j} = ENNReal.ofReal (D)) := by
  have hpi := Real.pi_gt_three
  have key : ∀ p q : ℝ, q - p ≤ 1 → {x ∈ Ioo p q | cis x ∈ Lv W j}.Nonempty →
      dimH {x ∈ Ioo p q | cis x ∈ Lv W j} = ENNReal.ofReal (D) := fun p q hpq hne => by
    have hO : IsOpen (An '' (Complex.re ⁻¹' Ioo p q)) := an_open _ (isOpen_Ioo.preimage Complex.continuous_re)
    have e : cis '' {x ∈ Ioo p q | cis x ∈ Lv W j} = Lv W j ∩ An '' (Complex.re ⁻¹' Ioo p q) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨hy, x, hx, an_real x⟩
      · rintro ⟨hy, w, hw, rfl⟩
        have h3 := mem_sphere_zero_iff_norm.1 hy.1
        rw [an_norm, Real.exp_eq_one_iff, neg_eq_zero] at h3
        have h4 : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using h3)
        rw [h4, an_real] at hy ⊢
        exact ⟨w.re, ⟨hw, hy⟩, rfl⟩
    rw [← dim_cis (p := p) (q := q) (fun x hx => hx.1) (by linarith), e]
    exact h _ hO (e ▸ hne.image cis)
  have hloc : ∀ x ∈ J, ∃ p q : ℚ, x ∈ Ioo (p:ℝ) q ∧ Ioo (p:ℝ) q ⊆ J ∧ (q:ℝ) - p ≤ 1 := fun x hx => by
    obtain ⟨l, u, h3, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (hJ.mem_nhds hx) (Ioo_mem_nhds (a := x - 1/2) (b := x + 1/2) (by linarith) (by linarith)))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h3.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3.2
    have h5 : ∀ y ∈ Ioo (p:ℝ) q, y ∈ J ∩ Ioo (x - 1/2) (x + 1/2) := fun y hy => h4 ⟨hp1.trans hy.1, hy.2.trans hq2⟩
    refine ⟨p, q, ⟨hp2, hq1⟩, fun y hy => (h5 y hy).1, ?_⟩
    by_contra hc
    have hc := not_le.1 hc
    have h6 := (h5 (p + (q - p - 1) / 4) ⟨by linarith, by linarith⟩).2.1
    have h7 := (h5 (q - (q - p - 1) / 4) ⟨by linarith, by linarith⟩).2.2
    linarith
  have hup : dimH {x ∈ J | cis x ∈ Lv W j} ≤ ENNReal.ofReal (D) := by
    have h3 : {x ∈ J | cis x ∈ Lv W j} ⊆ ⋃ i ∈ {i : ℚ × ℚ | dimH {x ∈ Ioo (i.1:ℝ) i.2 | cis x ∈ Lv W j} ≤ ENNReal.ofReal (D)},
        {x ∈ Ioo (i.1:ℝ) i.2 | cis x ∈ Lv W j} := fun x hx => by
      obtain ⟨p, q, h4, -, h5⟩ := hloc x hx.1
      exact mem_iUnion₂.2 ⟨(p, q), (key p q h5 ⟨x, h4, hx.2⟩).le, h4, hx.2⟩
    refine (dimH_mono h3).trans ?_
    rw [dimH_bUnion (to_countable _)]
    exact iSup₂_le fun i hi => hi
  refine ⟨hup, fun ⟨x, hx⟩ => le_antisymm hup ?_⟩
  obtain ⟨p, q, h4, h6, h5⟩ := hloc x hx.1
  exact (key p q h5 ⟨x, h4, hx.2⟩) ▸ dimH_mono fun y hy => ⟨h6 hy.1, hy.2⟩

/-- **Step 7.** -/
theorem backStep : BackStep := by
  intro K ρ r hA h
  set W := r.W with hW
  have hr : ∀ τ, (r.rest τ).W = shiftW W τ := fun τ => rfl
  refine ⟨fun t ht => ?_, fun j h1 h2 U hU hne => ?_⟩
  · obtain ⟨ε, hε, hmiss⟩ := exists_miss hA ht.2.1
    obtain ⟨τ, hτ, hD⟩ := h ε hε
    have hle : τ ≤ t := by
      by_contra hc
      exact hmiss t ((not_le.1 hc).trans hτ) rfl
    obtain ⟨z', h3, -, h4, h5⟩ := N38_6Fin.vis_pull hA (fun s hs => hmiss s (hs.trans_lt hτ)) (k := 1) ht.2.2
    have h6 : radialTip (shiftW W τ) (t - τ) = z' := by
      obtain ⟨s, hs, hst⟩ := ht.2.2
      obtain ⟨s', -, hst'⟩ := h5
      have b1 := (pull hA (fun s hs => hmiss s (hs.trans_lt hτ)) (t := t) (t' := τ + s' 0) rfl (by
        rw [tip_split hA le_self_add, add_tsub_cancel_left, hst' 0, h3])).1
      rw [b1, add_tsub_cancel_left, hst' 0]
    have h7 : (r.rest τ).tip (t - τ) ∈ Lv (r.rest τ).W 2 := by
      show radialTip (shiftW W τ) (t - τ) ∈ Lv (shiftW W τ) 2
      rw [h6]
      refine ⟨h4 ht.1, fun e => hmiss τ hτ ?_, h5⟩
      rw [← h3, e]
      simp [radialTip, shiftW]
    have h8 := hD.col _ h7
    have h9 : τ + (t - τ) = t := add_tsub_cancel_of_le hle
    unfold Col at h8 ⊢
    change cis (r.V 0 (τ + (t - τ))) = cis (r.W (τ + (t - τ))) at h8
    rwa [h9] at h8
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    refine dim_of (fun z hz => ?_) hU hne
    obtain ⟨ε, hε, hmiss⟩ := exists_miss hA hz.2.1
    obtain ⟨τ, hτ, hD⟩ := h ε hε
    obtain ⟨z', hz', -, hc', -⟩ := N38_6Fin.vis_pull hA (fun s hs => hmiss s (hs.trans_lt hτ)) hz.2.2
    have a1 : cis z.arg = z := (N45_1Fin.eq_cis_arg (mem_sphere_zero_iff_norm.1 hz.1)).symm
    have a2 : cis z'.arg = z' := (N45_1Fin.eq_cis_arg (mem_sphere_zero_iff_norm.1 (hc' hz.1))).symm
    have hm : cis z.arg ∉ radialTip W '' Icc 0 τ := by
      rw [a1]; rintro ⟨s, hs, he⟩; exact hmiss s (hs.2.trans_lt hτ) he
    obtain ⟨r, hr, F, hFd, hFi, hF0, hFr, hF⟩ := exists_arc hA (x₀ := z'.arg) (θ₀ := z.arg) (by rw [a1, a2, hz']) hm
    have hFo : IsOpen (F '' ball (z'.arg:ℂ) r) := (QuantumZipper.CA.univalentOPH isOpen_ball hFd hFi).open_target
    obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hFo z.arg ⟨_, mem_ball_self hr, hF0⟩
    refine ⟨z.arg, Ioo (z.arg - ρ') (z.arg + ρ'), isOpen_Ioo, ⟨by linarith, by linarith⟩, a1, fun I' hI' hIo => ?_⟩
    let J : Set ℝ := {y | (y:ℂ) ∈ ball (z'.arg:ℂ) r ∩ F ⁻¹' (Complex.re ⁻¹' I')}
    have hJ : IsOpen J := (hFd.continuousOn.isOpen_inter_preimage isOpen_ball (hIo.preimage Complex.continuous_re)).preimage Complex.continuous_ofReal
    have hreal : ∀ y : ℝ, (y:ℂ) ∈ ball (z'.arg:ℂ) r → F y = ((F y).re : ℂ) := fun y hy =>
      Complex.ext (by simp) (by simpa using (hFr y hy).2 (Complex.ofReal_im y))
    have e : F '' ((fun x : ℝ => (x:ℂ)) '' {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)}) = (fun x : ℝ => (x:ℂ)) '' {x ∈ I' | cis x ∈ Lv W (i + 1)} := by
      have hiff : ∀ y : ℝ, (y:ℂ) ∈ ball (z'.arg:ℂ) r → (cis y ∈ Lv (shiftW W τ) (i + 1) ↔ cis (F y).re ∈ Lv W (i + 1)) := fun y hy => by
        rw [← (hF y hy).1]; exact lv_chart hA (mem_sphere_zero_iff_norm.2 (norm_cis y)) (hF y hy).2
      ext v
      constructor
      · rintro ⟨_, ⟨y, ⟨hy, hyL⟩, rfl⟩, rfl⟩
        exact ⟨(F y).re, ⟨hy.2, (hiff y hy.1).1 hyL⟩, (hreal y hy.1).symm⟩
      · rintro ⟨x, ⟨hx, hxL⟩, rfl⟩
        have h3 := hI' hx
        obtain ⟨w, hw, he⟩ := hball (show (x:ℂ) ∈ ball (z.arg:ℂ) ρ' by
          rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]; constructor <;> simp <;> linarith [h3.1, h3.2])
        have h4 : w.im = 0 := (hFr w hw).1 (by rw [he]; exact Complex.ofReal_im x)
        have h5 : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using h4)
        rw [h5] at hw he
        have h6 : (F w.re).re = x := by rw [he]; exact Complex.ofReal_re x
        exact ⟨_, ⟨w.re, ⟨⟨hw, by show (F w.re).re ∈ I'; rw [h6]; exact hx⟩, (hiff _ hw).2 (by rw [h6]; exact hxL)⟩, rfl⟩, he⟩
    have hsub : (fun x : ℝ => (x:ℂ)) '' {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)} ⊆ ball (z'.arg:ℂ) r := by
      rintro _ ⟨y, hy, rfl⟩; exact hy.1.1
    have hdim : dimH {x ∈ I' | cis x ∈ Lv W (i + 1)} = dimH {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)} := by
      rw [← N56_3Fin.dimH_real, ← N56_3Fin.dimH_real {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)}, ← e]
      exact le_antisymm (InteractingSLE.Dimension.dimH_image_le_of_differentiableOn isOpen_ball hFd hsub) (N52_1Fin.le_dimH_image isOpen_ball hFd hFi hsub)
    obtain ⟨h5, h6⟩ := dl_angle (W := shiftW W τ) (hD.dim _ h1 h2) hJ
    rw [hdim]
    refine ⟨h5, fun hn => h6 ?_⟩
    have h7 := hn.image (fun x : ℝ => (x:ℂ))
    rw [← e] at h7
    exact h7.of_image.of_image

end IGBlueprint.Lib.N56_4Fin
