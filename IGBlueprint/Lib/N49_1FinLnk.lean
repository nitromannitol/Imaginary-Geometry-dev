import IGBlueprint.Lib.N49_1FinClk
import IGBlueprint.Lib.N49_1FinSur
import IGBlueprint.Lib.N49_1FinDrv

/-!
# Node 49.1, change of the target: the driver

`cz u v` is the coordinate of `v` in the disk of `u`, `ang u v` the angle such that `Mb (ang u v) (cz u v)` is the change of the disk
(`toHalf_Mb`). `dom_new`: the domain of the new driver is the same in the half-plane. `drv_link`: **the driver of the branch to `v` is the
new driver** as long as `v` survives.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem diskToHalf_pt sub_star_ne sub_star_ne' hd_dh dh_hd one_sub_ne)

variable {u v : ℂ}

def cz (u v : ℂ) : ℂ := hd u v
def ang (u v : ℂ) : ℝ := -(2 * (1 - cz u v).arg)

theorem cz_lt (hu : u ∈ H) (hv : v ∈ H) : ‖cz u v‖ < 1 := N47_2Fin.norm_hd_lt hu hv
theorem cz_mem (hu : u ∈ H) (hv : v ∈ H) : cz u v ∈ D := mem_ball_zero_iff.2 (cz_lt hu hv)

theorem toHalf_cz (hu : u ∈ H) (hv : v ∈ H) : diskToHalf u (pt (cz u v)) = pt v :=
  N47_2Fin.dth_hd hu (show (0:ℝ) < v.im from hv).le

theorem cis_ang (hu : u ∈ H) (hv : v ∈ H) : cis (ang u v) = (v - star u) / (u - star v) := by
  have h1 := ne_one (cz_lt hu hv)
  have h2 := sub_star_ne' hu (subset_closure hv)
  have h3 := sub_star_ne' hv (subset_closure hu)
  have h4 := sub_star_ne hu
  have e1 : 1 - cz u v = (u - star u) / (v - star u) := by unfold cz hd; field_simp; ring
  have e2 : conj (1 - cz u v) = (u - star u) / (u - star v) := by
    rw [e1, map_div₀]
    simp only [map_sub, Complex.star_def, Complex.conj_conj]
    rw [← neg_sub u, ← neg_sub u, neg_div_neg_eq]
  unfold ang
  rw [cis_neg, cis_two_arg h1, e2, e1, inv_div]
  field_simp

/-- **The change of the disk.** -/
theorem toHalf_Mb (hu : u ∈ H) (hv : v ∈ H) {z : ℂ} (hz : ‖z‖ < 1) :
    diskToHalf v (pt (Mb (ang u v) (cz u v) z)) = diskToHalf u (pt z) := by
  have hz' : z ∈ D := mem_ball_zero_iff.2 hz
  have h1 := ne_one hz
  have h2 := sub_star_ne' hu (subset_closure hv)
  have h3 := sub_star_ne' hv (subset_closure hu)
  have h5 : dh u z ∈ H := dh_mem hu hz'
  have h6 := sub_star_ne' hv (subset_closure h5)
  have key : Mb (ang u v) (cz u v) z = hd v (dh u z) := by
    have e1 : conj (cz u v) = (star v - star u) / (star v - u) := by
      unfold cz hd; rw [map_div₀]; simp only [map_sub, Complex.star_def, Complex.conj_conj]
    have h7 : 1 - conj (cz u v) * z ≠ 0 := ne_one (by
      rw [norm_mul, Complex.norm_conj]; exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt (cz_lt hu hv))
    have h8 : star v - u ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h3
    unfold Mb
    rw [cis_ang hu hv, div_eq_iff h7, e1]
    have h9 : dh u z - star v = ((u - star v) - z * (star u - star v)) / (1 - z) := by unfold dh; field_simp; ring
    have h10 : dh u z - v = ((u - v) - z * (star u - v)) / (1 - z) := by unfold dh; field_simp; ring
    have h11 : (u - star v) - z * (star u - star v) ≠ 0 := fun e => h6 (by rw [h9, e, zero_div])
    unfold hd
    rw [h9, h10]
    unfold cz hd
    have h12 : (u - v - z * (star u - v)) / (1 - z) / ((u - star v - z * (star u - star v)) / (1 - z)) =
        (u - v - z * (star u - v)) / (u - star v - z * (star u - star v)) := by field_simp
    rw [h12]
    have h13 : 1 - (star v - star u) / (star v - u) * z = (u - star v - z * (star u - star v)) / (u - star v) := by
      field_simp; ring
    have h14 : (v - star u) * (z - (v - u) / (v - star u)) = (u - v - z * (star u - v)) := by field_simp; ring
    rw [h13, div_mul_eq_mul_div, h14, div_mul_div_comm, mul_comm (_ - z * (star u - star v)) (u - star v), mul_div_mul_right _ _ h11]
  have h15 : hd v (dh u z) ≠ 1 := fun e => by
    have h16 := N47_2Fin.norm_hd_lt hv h5
    rw [e, norm_one] at h16; exact lt_irrefl _ h16
  rw [key, diskToHalf_pt h15, dh_hd hv h6, diskToHalf_pt fun e => h1 (by rw [e, sub_self])]

theorem mm_two_pi (u v : ℂ) : mm (ang u v) (cz u v) (2 * π) = 2 * π := by
  have h0 : mm (ang u v) (cz u v) 0 = 0 := by
    unfold mm ang; rw [neg_zero, show cis 0 = 1 by simp [cis], mul_one]; ring
  have := mm_add (ang u v) (cz u v) 0
  rwa [zero_add, h0, zero_add] at this

/-- The new driver starts at the right angle. -/
theorem mm_start (hu : u ∈ H) (hv : v ∈ H) : mm (ang u v) (cz u v) (2 * u.arg) = 2 * v.arg := by
  have ha := cz_lt hu hv
  have harg : ∀ {z : ℂ}, z ∈ H → z.arg ∈ Ioo 0 π := fun {z} hz => by
    have h : (0:ℝ) < z.im := hz
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun e => ?_, lt_of_le_of_ne (Complex.arg_le_pi z) fun e => ?_⟩
    · exact h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · exact h.ne' (Complex.arg_eq_pi_iff.1 e).2
  have h0 : mm (ang u v) (cz u v) 0 = 0 := by
    unfold mm ang; rw [neg_zero, show cis 0 = 1 by simp [cis], mul_one]; ring
  have h2 := mm_two_pi u v
  have m1 := mm_strict ha (ang u v) (show 0 < 2 * u.arg by linarith [(harg hu).1])
  have m2 := mm_strict ha (ang u v) (show 2 * u.arg < 2 * π by linarith [(harg hu).2])
  rw [h0] at m1; rw [h2] at m2
  have hu0 : u ≠ 0 := fun e => by rw [e] at hu; exact lt_irrefl (0:ℝ) hu
  have hv0 : v ≠ 0 := fun e => by rw [e] at hv; exact lt_irrefl (0:ℝ) hv
  have hc : cis (mm (ang u v) (cz u v) (2 * u.arg)) = cis (2 * v.arg) := by
    rw [cis_mm ha, cis_two_arg hu0, cis_two_arg hv0]
    have g1 := sub_star_ne' hu (subset_closure hv)
    have g2 := sub_star_ne' hv (subset_closure hu)
    have g3 : conj u ≠ 0 := (map_ne_zero _).2 hu0
    have g4 : conj v ≠ 0 := (map_ne_zero _).2 hv0
    have e1 : conj (cz u v) = (star v - star u) / (star v - u) := by
      unfold cz hd; rw [map_div₀]; simp only [map_sub, Complex.star_def, Complex.conj_conj]
    have h8 : star v - u ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 g2
    unfold Mb
    rw [cis_ang hu hv, e1]
    unfold cz hd
    simp only [Complex.star_def] at *
    have g5 := sub_star_ne hu
    simp only [Complex.star_def] at g5
    have k1 : 1 - (conj v - conj u) / (conj v - u) * (u / conj u) = conj v * (conj u - u) / ((conj v - u) * conj u) := by
      field_simp; ring
    have k2 : u / conj u - (v - u) / (v - conj u) = v * (u - conj u) / ((v - conj u) * conj u) := by
      field_simp; ring
    have g6 : conj u - u ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 g5
    rw [k1, k2]
    field_simp
    ring
  rw [show cis = fun x : ℝ => Complex.exp ((x:ℂ) * Complex.I) from rfl] at hc
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
  have hn' : mm (ang u v) (cz u v) (2 * u.arg) = 2 * v.arg + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hp := Real.pi_pos
  have b1 : (n:ℝ) < 1 := by
    by_contra h; nlinarith [(harg hv).1, not_lt.1 h]
  have b2 : (-1:ℝ) < n := by
    by_contra h; nlinarith [(harg hv).2, not_lt.1 h]
  have b3 : n = 0 := by
    have c1 : n < 1 := by exact_mod_cast b1
    have c2 : -1 < n := by exact_mod_cast b2
    omega
  rw [hn', b3]; simp

/-! ### The new driver and the branch to the new target -/

theorem mob_alg {a c q : ℂ} (h1 : 1 + c * q ≠ 0) (h2 : 1 - c * a ≠ 0) :
    ((q + a) / (1 + c * q) - a) / (1 - c * ((q + a) / (1 + c * q))) = q := by
  have e1 : 1 - c * ((q + a) / (1 + c * q)) = (1 - c * a) / (1 + c * q) := by
    rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
  have e2 : (q + a) / (1 + c * q) - a = q * (1 - c * a) / (1 + c * q) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h2]

theorem Mb_surj {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) (b : ℝ) : ∃ z, ‖z‖ < 1 ∧ Mb b a z = w := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hw' : ‖w * cis (-b)‖ < 1 := norm_mul_cis hw _
  refine ⟨Mb 0 (-a) (w * cis (-b)), maps_Mb ha' hw' 0, ?_⟩
  set q := w * cis (-b) with hq
  have h1 : 1 + conj a * q ≠ 0 := by
    have := ne_one (p := conj (-a) * q) (by
      rw [norm_mul, Complex.norm_conj]; exact (mul_le_of_le_one_right (norm_nonneg _) hw'.le).trans_lt ha')
    rwa [map_neg, neg_mul, sub_neg_eq_add] at this
  have h2 : 1 - conj a * a ≠ 0 := ne_one (by
    rw [norm_mul, Complex.norm_conj]; exact (mul_le_of_le_one_right (norm_nonneg _) ha.le).trans_lt ha)
  have h3 : w = cis b * q := by rw [hq, mul_comm w, ← mul_assoc, cis_mul_neg, one_mul]
  have e0 : Mb 0 (-a) q = (q + a) / (1 + conj a * q) := by
    unfold Mb; rw [show cis 0 = 1 by simp [cis], one_mul, sub_neg_eq_add, map_neg, neg_mul, sub_neg_eq_add]
  rw [e0, h3]
  unfold Mb
  rw [mul_div_assoc, mob_alg h1 h2]

variable {W : Angle} {T : ℝ≥0} {ζ : ℂ} {y : ℝ → ℂ} {b₀ : ℝ}

/-- **The domain of the new driver.** -/
theorem Old.dom_new (h : Old W T ζ y) {s : ℝ≥0} (hs : s ≤ T) :
    radialDomain (Wn W T y b₀) (rho W T y s).toNNReal = Mb b₀ ζ '' radialDomain W s := by
  have hr0 := h.rho_nonneg s.coe_nonneg
  have hsT : (s:ℝ) ∈ Icc (0:ℝ) T := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
  apply Subset.antisymm
  · rintro x ⟨X, hX⟩
    have h1 : ‖X (rho W T y s).toNNReal‖ < 1 := mem_ball_zero_iff.1 (hX.2.1 ⟨NNReal.coe_nonneg _, le_rfl⟩)
    obtain ⟨p, hp, hp'⟩ := Mb_surj (h.y_lt hsT) h1 (bet W T y b₀ s)
    have hc := RadSew.contW h.cont s
    have h2 := (RadGen.bijOn_radialInv hc).mapsTo (mem_ball_zero_iff.2 hp)
    have h3 := (RadGen.invOn_radial hc).1 (mem_ball_zero_iff.2 hp)
    obtain ⟨Z, hZ⟩ := h2
    have h4 := h.sol_new (b₀ := b₀) hs hZ
    have h5 : Z s = p := by rw [← radialMap_eq hZ]; exact h3
    refine ⟨_, ⟨Z, hZ⟩, ?_⟩
    have h6 := diskSol_inj hX h4 (by
      show _ = Mb _ _ _
      rw [Real.coe_toNNReal _ hr0, h.th_rho, h5, hp', Real.coe_toNNReal _ hr0])
    have h7 := h6 ⟨le_rfl, NNReal.coe_nonneg _⟩
    rw [hX.1, h4.1] at h7
    exact h7.symm
  · rintro _ ⟨z, ⟨x, hx⟩, rfl⟩
    exact ⟨_, h.sol_new hs hx⟩

theorem Ur_inj (hu : u ∈ H) {A B : Set ℂ} (h : diskToHalf u '' (pt '' A) = diskToHalf u '' (pt '' B)) : A = B := by
  rw [image_image, image_image] at h
  exact (isEmb hu).injective.image_injective h

/-- **The driver of the branch to `v` is the new driver.** -/
theorem drv_link {r r' : Radial} (hr : Whole r) (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H) {A : Curve} (h0 : A.start = pt 0)
    (htr : A.trace = closure half) (hp : A.projectsTo half (pt u) (r.path.map (diskToHalf u)))
    (hq : A.projectsTo half (pt v) (r'.path.map (diskToHalf v))) (hs : r.W 0 = 2 * u.arg) (hs' : r'.W 0 = 2 * v.arg)
    (h : Old r.W T (cz u v) y) {s : ℝ≥0} (hsT : s ≤ T) :
    Ur v r' (rho r.W T y s).toNNReal = Ur u r s ∧ r'.dom (rho r.W T y s).toNNReal = Mb (ang u v) (cz u v) '' r.dom s ∧
      r'.W (rho r.W T y s).toNNReal = mm (bet r.W T y (ang u v) s) (y s) (r.W s) := by
  have key : ∀ s : ℝ≥0, s ≤ T → Ur v r' (rho r.W T y s).toNNReal = Ur u r s ∧
      radialDomain (Wn r.W T y (ang u v)) (rho r.W T y s).toNNReal = radialDomain r'.W (rho r.W T y s).toNNReal := by
    intro s hs
    have hm : pt v ∈ Ur u r s := ⟨_, ⟨_, ⟨y, N21_3.diskSol_restrict h.sol hs⟩, rfl⟩, toHalf_cz hu hv⟩
    obtain ⟨t', ht'⟩ := other hr hu hr' hv h0 htr hp hq hm
    have h1 : diskToHalf v '' (pt '' radialDomain (Wn r.W T y (ang u v)) (rho r.W T y s).toNNReal) = Ur u r s := by
      rw [h.dom_new hs, image_image, image_image]
      unfold Ur
      rw [image_image]
      refine image_congr fun z hz => ?_
      exact toHalf_Mb hu hv (mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hz))
    have h2 := Ur_inj hv (h1.trans ht'.symm)
    obtain ⟨h3, -⟩ := dom_maps h.Wn_cont hr'.cont h2
    rw [← h3] at h2 ht'
    exact ⟨ht', h2⟩
  have hsI : (s:ℝ) ∈ Icc (0:ℝ) T := ⟨s.coe_nonneg, by exact_mod_cast hsT⟩
  refine ⟨(key s hsT).1, (key s hsT).2.symm.trans (h.dom_new hsT), ?_⟩
  have h5 : Wn r.W T y (ang u v) 0 = r'.W 0 := by
    have := h.Wn_rho (b₀ := ang u v) (s := 0) ⟨le_rfl, T.coe_nonneg⟩
    rw [rho_zero, bet_zero, Real.toNNReal_zero, h.sol.1, hs, mm_start hu hv] at this
    rw [this, hs']
  have h6 := drv_eq (T := (rho r.W T y s).toNNReal) h.Wn_cont hr'.cont h5 (fun t ht => ?_) le_rfl
  · rw [← h6, h.Wn_rho hsI, Real.toNNReal_coe]
  · have ht' : (t:ℝ) ∈ Icc 0 (rho r.W T y s) := ⟨t.coe_nonneg, by
      have := NNReal.coe_le_coe.2 ht; rwa [Real.coe_toNNReal _ (h.rho_nonneg hsI.1)] at this⟩
    have h7 := h.th_mem ht'
    have h8 := (key ⟨_, h7.1⟩ (by exact_mod_cast h7.2.trans hsI.2)).2
    have e : (rho r.W T y (th r.W T y t)).toNNReal = t := by rw [h.rho_th, Real.toNNReal_coe]
    have h9 : radialDomain (Wn r.W T y (ang u v)) (rho r.W T y (th r.W T y t)).toNNReal =
      radialDomain r'.W (rho r.W T y (th r.W T y t)).toNNReal := h8
    rwa [e] at h9

end IGBlueprint.Lib.N49_1Fin
