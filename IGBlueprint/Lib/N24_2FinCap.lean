import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N24_2FinClass
import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N24_5I
import InteractingSLE.Foundations.Complex.RiemannMap

/-!
# Node 24.2: the opened path determines the radial path

`maps_eq`: two generated tip images which agree as sets have the same capacity time and the same
inverse map. `driver_eq`: equal inverse maps up to a time give equal drivers. `cut_inj`: two good
paths with the same opened path have the same exit time and agree up to it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N21_1Pair (radialMap_conformal)

local notation "I" => unitInterval

variable {W W' : Angle}

theorem contW₀ (hW : Continuous W) (T : ℝ≥0) :
    ContinuousOn (fun s : ℝ => W s.toNNReal) (Icc 0 (T : ℝ)) :=
  (hW.comp continuous_real_toNNReal).continuousOn

/-- **The tip image determines the capacity time and the maps.** -/
theorem maps_eq (hW : Continuous W) (hW' : Continuous W') {t t' : ℝ≥0} (hg : diskGenerated W t)
    (hg' : diskGenerated W' t') (h : radialTip W '' Icc 0 t = radialTip W' '' Icc 0 t') :
    t = t' ∧ EqOn (radialInv W t) (radialInv W' t') D := by
  have hU : radialDomain W t = radialDomain W' t' := by
    rw [hg.2.2.2.2.2, hg'.2.2.2.2.2, h]
  have hc := contW₀ hW t
  have hc' := contW₀ hW' t'
  have ho := RadGen.isOpen_radialDomain hc
  have h0 := RadGen.zero_mem_radialDomain hc
  have hd := RadGen.deriv_radialMap_zero hc
  have hd' := RadGen.deriv_radialMap_zero hc'
  have hE : EqOn (radialMap W t) (radialMap W' t') (radialDomain W t) := by
    refine InteractingSLE.isConformalBijection_unique_of_deriv_pos ho h0 (radialMap_conformal hc) ?_
      (RadGen.radialMap_zero hc) (RadGen.radialMap_zero hc') ?_ ?_ ?_ ?_
    · rw [hU]; exact radialMap_conformal hc'
    · rw [hd, Complex.ofReal_re]; exact Real.exp_pos _
    · rw [hd, Complex.ofReal_im]
    · rw [hd', Complex.ofReal_re]; exact Real.exp_pos _
    · rw [hd', Complex.ofReal_im]
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 : deriv (radialMap W t) 0 = deriv (radialMap W' t') 0 :=
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (ho.mem_nhds h0) fun y hy => hE hy)
    rw [hd, hd'] at h1
    exact NNReal.coe_injective (Real.exp_injective (Complex.ofReal_injective h1))
  · have h1 : radialInv W t x ∈ radialDomain W t := (RadGen.bijOn_radialInv hc).mapsTo hx
    have h2 : radialInv W' t' x ∈ radialDomain W t := by
      rw [hU]; exact (RadGen.bijOn_radialInv hc').mapsTo hx
    refine (radialMap_conformal hc).2.injOn h1 h2 ?_
    rw [hE h2]
    exact ((RadGen.invOn_radial hc).1 hx).trans ((RadGen.invOn_radial hc').1 hx).symm

/-- The radial flow sees the driver at every time. -/
theorem cis_eq_at (hW : Continuous W) (hW' : Continuous W') {T : ℝ≥0} (hT : 0 < T)
    (hg : ∀ t ≤ T, diskGenerated W t) (hg' : ∀ t ≤ T, diskGenerated W' t)
    (h : ∀ t ≤ T, EqOn (radialInv W t) (radialInv W' t) D) {u : ℝ≥0} (hu : u ≤ T) :
    cis (-W u) = cis (-W' u) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W T, z ≠ 0 := by
    have hc := contW₀ hW T
    have h2 : (1/2 : ℂ) ∈ D := by
      show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    refine ⟨radialInv W T (1/2), (RadGen.bijOn_radialInv hc).mapsTo h2, fun h' => ?_⟩
    have := (RadGen.bijOn_radialInv hc).injOn h2 (Metric.mem_ball_self one_pos)
      (h'.trans (radialInv_zero hc).symm)
    norm_num at this
  obtain ⟨y, hy⟩ := hz
  obtain ⟨y', hy'⟩ := (N24_5.radialMap_eq_of_inv (hg T le_rfl) (hg' T le_rfl) (h T le_rfl) ⟨y, hy⟩).1
  have hyy : EqOn y y' (Icc 0 (T : ℝ)) := by
    intro v hv
    set t : ℝ≥0 := ⟨v, hv.1⟩
    have ht : t ≤ T := by show v ≤ (T : ℝ); exact hv.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (N24_5.radialMap_eq_of_inv (hg t ht) (hg' t ht) (h t ht)
      ⟨y, N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (u : ℝ) ∈ Icc 0 (T : ℝ) := ⟨u.coe_nonneg, by exact_mod_cast hu⟩
  have d1 := hy.2.2 u hmem
  have d2 := (hy'.2.2 u hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (T : ℝ)) u :=
    uniqueDiffOn_Icc (show (0 : ℝ) < (T : ℝ) by exact_mod_cast hT) u hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, Real.toNNReal_coe] at heq
  -- the solution never reaches the origin
  have hyu : y u ≠ 0 := by
    have hu' := N21_3.radialMap_eq_of_le hy hu
    have hcu := contW₀ hW u
    have hzu : z ∈ radialDomain W u := ⟨y, N21_3.diskSol_restrict hy hu⟩
    intro h0
    rw [h0, ← RadGen.radialMap_zero hcu] at hu'
    exact hz0 ((radialMap_conformal hcu).2.injOn hzu (RadGen.zero_mem_radialDomain hcu) hu')
  have hq := mul_left_cancel₀ hyu heq
  have hyD : ‖y u‖ < 1 := by
    have : y u ∈ Metric.ball (0 : ℂ) 1 := hy.2.1 hmem
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖y u * cis (-W u)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hyD
  have hc2 : ‖y u * cis (-W' u)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hyD
  exact mul_left_cancel₀ hyu
    (N24_5.radQ_inj (N24_5.ne_one_of_mem_D hc1) (N24_5.ne_one_of_mem_D hc2) hq)

/-- **Equal maps up to `T` give equal drivers up to `T`.** -/
theorem driver_eq (hW : Continuous W) (hW' : Continuous W') {T : ℝ≥0} (hT : 0 < T)
    (hg : ∀ t ≤ T, diskGenerated W t) (hg' : ∀ t ≤ T, diskGenerated W' t)
    (h : ∀ t ≤ T, EqOn (radialInv W t) (radialInv W' t) D) (h0 : W 0 = W' 0) {u : ℝ≥0}
    (hu : u ≤ T) : W u = W' u := by
  have hm : Continuous fun x : ℝ => min x.toNNReal T := continuous_real_toNNReal.min continuous_const
  have key := N24_5.eq_of_cis_comp (f := fun x : ℝ => -W (min x.toNNReal T))
    (g := fun x : ℝ => -W' (min x.toNNReal T)) (hW.comp hm).neg (hW'.comp hm).neg
    (fun x => cis_eq_at hW hW' hT hg hg' h (min_le_right _ _)) (by simp [h0])
  have h1 := congrFun key (u : ℝ)
  simp only [Real.toNNReal_coe, min_eq_left hu] at h1
  exact neg_injective h1

/-! ### The opened path -/

variable {o : Opening} {r r' : Radial}

/-- The raw opened path. -/
def rawCut (h : Reg o r) (g : Geo o) : RawCurve := ⟨_, continuous_open h g⟩

theorem cut_eq (h : Reg o r) (g : Geo o) : o.cut r = Curve.ofRaw (rawCut h g) :=
  N17_2Chart.ofFun_eq fun _ => rfl

theorem image_rawCut (h : Reg o r) (g : Geo o) (v : I) :
    rawCut h g '' Iic v = (fun z => pt (o.inv z)) '' (radialTip r.W '' Icc 0 (o.time r * (v : ℝ).toNNReal)) := by
  have e : ∀ x : I, ((o.time r : ℝ) * x).toNNReal = o.time r * (x : ℝ).toNNReal := fun x => by
    rw [Real.toNNReal_mul (o.time r).coe_nonneg, Real.toNNReal_coe]
  have ht : 0 < o.time r := (h.exit_spec g.z_big g.R_pos).1
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨_, ⟨zero_le, ?_⟩, rfl⟩, rfl⟩
    rw [e]
    exact mul_le_mul_right (Real.toNNReal_le_toNNReal hx) _
  · rintro ⟨_, ⟨s, ⟨-, hs⟩, rfl⟩, rfl⟩
    have hs1 : s / o.time r ≤ (v : ℝ).toNNReal := by
      rw [div_le_iff₀ ht, mul_comm]; exact hs
    have hs2 : ((s / o.time r : ℝ≥0) : ℝ) ≤ v := by
      have := NNReal.coe_le_coe.2 hs1
      rwa [Real.coe_toNNReal _ v.2.1] at this
    refine ⟨⟨((s / o.time r : ℝ≥0) : ℝ), NNReal.coe_nonneg _, hs2.trans v.2.2⟩, hs2, ?_⟩
    show pt (o.inv (radialTip r.W _)) = _
    rw [e, Real.toNNReal_coe, mul_div_cancel₀ _ ht.ne']

theorem tips_of_image (g : Geo o) {A B : Set ℂ} (hA : ∀ z ∈ A, z ≠ o.poleImage)
    (hB : ∀ z ∈ B, z ≠ o.poleImage)
    (h : (fun z => pt (o.inv z)) '' A = (fun z => pt (o.inv z)) '' B) : A = B := by
  have key : ∀ {A B : Set ℂ}, (∀ z ∈ A, z ≠ o.poleImage) → (∀ z ∈ B, z ≠ o.poleImage) →
      (fun z => pt (o.inv z)) '' A = (fun z => pt (o.inv z)) '' B → A ⊆ B := by
    intro A B hA hB h z hz
    obtain ⟨w, hw, hwz⟩ := h.subset (mem_image_of_mem _ hz)
    have h1 : o.inv w = o.inv z := OnePoint.coe_injective hwz
    rw [← f_inv g.z_pos (hA z hz), ← h1, f_inv g.z_pos (hB w hw)]
    exact hw
  exact (key hA hB h).antisymm (key hB hA h.symm)

/-- One comparison of prefixes. -/
theorem prefix_match (h : Reg o r) (h' : Reg o r') (g : Geo o) (hc : o.cut r = o.cut r') {t : ℝ≥0}
    (ht : t ≤ o.time r) : t ≤ o.time r' ∧ EqOn (radialInv r.W t) (radialInv r'.W t) D := by
  have ht0 : 0 < o.time r := (h.exit_spec g.z_big g.R_pos).1
  have hm : matchCost (rawCut h g) (rawCut h' g) = 0 := N24_5.matchCost_zero_of_eq (by
    rw [← cut_eq, ← cut_eq, hc])
  have hu : t / o.time r ≤ 1 := (div_le_one₀ ht0).2 ht
  obtain ⟨v, -, himg⟩ := N24_5.exists_match hm
    ⟨((t / o.time r : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by exact_mod_cast hu⟩
  rw [image_rawCut, image_rawCut] at himg
  simp only [Real.toNNReal_coe, mul_div_cancel₀ _ ht0.ne'] at himg
  have hv : o.time r' * (v : ℝ).toNNReal ≤ o.time r' :=
    mul_le_of_le_one_right zero_le (Real.toNNReal_le_one.2 v.2.2)
  have hAB := tips_of_image g (by
      rintro _ ⟨s, hs, rfl⟩; exact (h.exit_spec g.z_big g.R_pos).2.2.2 s (hs.2.trans ht)) (by
      rintro _ ⟨s, hs, rfl⟩; exact (h'.exit_spec g.z_big g.R_pos).2.2.2 s (hs.2.trans hv)) himg
  obtain ⟨h1, h2⟩ := maps_eq h.cont h'.cont (h.gen _) (h'.gen _) hAB
  rw [← h1] at h2 hv
  exact ⟨hv, h2⟩

/-- **The opened path determines the path up to the exit.** -/
theorem cut_inj (h : Reg o r) (h' : Reg o r') (g : Geo o) (hc : o.cut r = o.cut r') :
    ∀ t ≤ o.time r, r.W t = r'.W t := by
  have ht0 : 0 < o.time r := (h.exit_spec g.z_big g.R_pos).1
  exact fun t ht => driver_eq h.cont h'.cont ht0 (fun s _ => h.gen s) (fun s _ => h'.gen s)
    (fun s hs => (prefix_match h h' g hc hs).2) (h.zero.trans h'.zero.symm) ht

end IGBlueprint.Lib.N24_2Fin
