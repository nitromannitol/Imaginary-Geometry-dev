import IGBlueprint.Lib.N57_2FinOcc
import IGBlueprint.Lib.N57_2FinFld
import IGBlueprint.Lib.N49_1FinTot

/-!
# Node 63.7: the chart of a cut in the outward half-plane

`Fo c` is the chart of the cut `c` in the coordinate `-1/z`, `fo c` the same as a function of `z`. `Fo_cov`: it is the lifted chart under the covers.
`Fo_inj`: it identifies two points only on the past path `Pst c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem hd_dh)
open IGBlueprint.Lib.N49_1Fin (Cu FF ff tot)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.N57_2Fin (Ph ph Ph_mem Ph_inj Ph_ne Ph_zero wp wp_wc wc_wp wp_ne wc_im Str cov_wp cov_ph cover_wp lc lc_exp cut_arg)
open IGBlueprint.Lib.N59_2Fin (wc)

/-- The chart of the cut in the coordinate `-1/z`. -/
def Fo (c : OneCut) : SphereMap := exchange ∘ c.f ∘ exchange

/-- The past path in the coordinate `-1/z`. -/
def Pst (c : OneCut) : Set Sph := {x | ∃ t ≤ c.t, x = toOut c.u (pt (c.r.tip t))}

/-! ### The cover on the boundary -/

section Cover

variable {W : Angle} {T : ℝ≥0} (hA : AllGen W) {v v' : ℂ} (h0 : W 0 = 2 * v.arg)
include hA h0

/-- **The cover separates two points after the chart if it does so before**, off the past path. -/
theorem cov_inj' {x y : Sph} (hx : x ∈ closure half) (hx0 : x ≠ pt 0) (hy : y ∈ closure half) (hy0 : y ≠ pt 0) (hq : ph W T (wc x) ∉ Str W T)
    (h : coverDisk v (Ph W T x) = coverDisk v (Ph W T y)) : coverDisk v' x = coverDisk v' y := by
  have h3 := wc_im hx0 hx
  have h4 := wc_im hy0 hy
  have hs := radialCoverInv_spec hA.cont (hA.gen0 T)
  have hP : ∀ {x : Sph}, x ≠ pt 0 → Ph W T x = wp (ph W T (wc x)) := fun hx => ite_eq_right hx
  have h' := h
  rw [hP hx0, hP hy0, cov_wp hA h0 h3, cov_wp hA h0 h4] at h'
  have e := OnePoint.coe_injective h'
  rw [← hs.2.2.2.2.2.1 _ (by simpa using h3), ← hs.2.2.2.2.2.1 _ (by simpa using h4)] at e
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e
  rw [← hs.2.2.2.2.2.2] at hn
  have h5 : (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) := by push_cast; ring
  have h6 : 0 ≤ (wc y + 2 * π * n : ℂ).im := by rw [h5]; simpa using h4
  have h7 : ph W T (wc x) = ph W T (wc y + 2 * π * n) := by
    unfold ph
    rw [show (wc y + 2 * π * n + W T : ℂ) = wc y + W T + 2 * π * n by ring, hn]
  have h8 : x = wp (wc y + 2 * π * n) := by
    refine Ph_inj hA hx (N57_2Fin.wp_closure h6) ?_ fun _ => hq
    rw [hP hx0, hP (wp_ne _), wc_wp, h7]
  rw [h8, ← wp_wc hy0, cover_wp, cover_wp, wc_wp, show Complex.I * (wc y + 2 * π * n) = Complex.I * wc y + (n : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Cover

/-- The points of the closed disk. -/
theorem cdisc_pt {d : Sph} (h : d ∈ closure disc) : ∃ p : ℂ, ‖p‖ ≤ 1 ∧ d = pt p := by
  induction d using OnePoint.rec with
  | infty => exact absurd h N47_2Fin.pole_cdisc
  | coe p => exact ⟨p, N47_2Fin.mem_cdisc.1 h, rfl⟩

/-- The points of the closed half-plane come from the closed disk. -/
theorem out_disc {v : ℂ} (hv : v ∈ H) {y : Sph} (hy : y ∈ closure half) : ∃ p : ℂ, ‖p‖ ≤ 1 ∧ toOut v (pt p) = y := by
  obtain ⟨h2, h3⟩ := N47_2Fin.dth_roundIn hv (N3_2.mapsTo_exchange hy)
  obtain ⟨p, hp, hd⟩ := cdisc_pt h2
  refine ⟨p, hp, ?_⟩
  rw [hd] at h3
  show exchange (diskToHalf v (pt p)) = y
  rw [h3, N3_2.exchange_exchange]

theorem out_inj {v : ℂ} (hv : v ∈ H) {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : toOut v (pt p) = toOut v (pt q)) : p = q := by
  have h1 := congrArg exchange h
  have h2 : diskToHalf v (pt p) = diskToHalf v (pt q) := by
    have e : ∀ x, exchange (toOut v x) = diskToHalf v x := fun x => N3_2.exchange_exchange _
    rwa [e, e] at h1
  exact OnePoint.coe_injective (N47_2Fin.injOn_dth hv (N47_2Fin.mem_cdisc.2 hp) (N47_2Fin.mem_cdisc.2 hq) h2)

/-- The cover on the closed half-plane has values in the closed disk. -/
theorem cov_le (v : ℂ) {x : Sph} (hx : x ∈ closure half) : ∃ p : ℂ, ‖p‖ ≤ 1 ∧ coverDisk v x = pt p := by
  by_cases h0 : x = pt 0
  · exact ⟨0, by simp, by rw [h0, N57_2Fin.cov_zero]⟩
  · refine ⟨cis (2 * v.arg) * Complex.exp (Complex.I * wc x), ?_, by rw [← cover_wp, wp_wc h0]⟩
    have h1 := wc_im h0 hx
    rw [norm_mul, N57_2Fin.ncis, one_mul, Complex.norm_exp]
    simpa using h1

/-- Each point of the closed half-plane is covered. -/
theorem cover_surj {v : ℂ} (hv : v ∈ H) {y : Sph} (hy : y ∈ closure half) : ∃ x ∈ closure half, coverOut v x = y := by
  obtain ⟨p, hp, rfl⟩ := out_disc hv hy
  by_cases h0 : p = 0
  · refine ⟨pt 0, N47_2Fin.mem_chalf.2 (by simp), ?_⟩
    show toOut v (coverDisk v (pt 0)) = _
    rw [N57_2Fin.cov_zero, h0]
  · have h1 : p / cis (2 * v.arg) ≠ 0 := div_ne_zero h0 (Complex.exp_ne_zero _)
    refine ⟨wp (-Complex.I * Complex.log (p / cis (2 * v.arg))), N57_2Fin.wp_closure ?_, ?_⟩
    · have h2 : ‖p / cis (2 * v.arg)‖ ≤ 1 := by rwa [norm_div, N57_2Fin.ncis, div_one]
      have : (-Complex.I * Complex.log (p / cis (2 * v.arg))).im = -Real.log ‖p / cis (2 * v.arg)‖ := by
        simp [Complex.log_re]
      rw [this]
      linarith [Real.log_nonpos (norm_nonneg _) h2]
    · show toOut v (coverDisk v (wp _)) = _
      rw [cover_wp, show Complex.I * (-Complex.I * Complex.log (p / cis (2 * v.arg))) = Complex.log (p / cis (2 * v.arg)) by
        linear_combination -(Complex.log (p / cis (2 * v.arg))) * Complex.I_sq, Complex.exp_log h1,
        mul_div_cancel₀ _ (show cis (2 * v.arg) ≠ 0 from Complex.exp_ne_zero _)]

section Cut

variable {c : OneCut} (hc : Cu c)
include hc

/-- The chart on the disk. -/
theorem Fo_out {p : ℂ} (hp : ‖p‖ ≤ 1) : Fo c (toOut c.v (pt p)) = toOut c.u (pt (c.r.inv c.t (cis c.V * p))) := by
  have h1 : roundIn c.v (diskToHalf c.v (pt p)) = pt p := by
    have h2 := N47_2Fin.dth_roundIn hc.v_mem (N47_2Fin.dth_mem hc.v_mem hp)
    exact N47_2Fin.injOn_dth hc.v_mem h2.1 (N47_2Fin.mem_cdisc.2 hp) h2.2
  show exchange (c.f (exchange (exchange (diskToHalf c.v (pt p))))) = _
  rw [N3_2.exchange_exchange]
  show exchange (diskToHalf c.u (atInfinity (c.r.inv c.t) (atInfinity (fun z => cis c.V * z) (roundIn c.v (diskToHalf c.v (pt p)))))) = _
  rw [h1]; rfl

theorem Fo_cont : ContinuousOn (Fo c) (closure half) :=
  N17_2Rev.continuous_exchange.comp_continuousOn (hc.f_cont.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)

variable (hA : AllGen c.r.W) (h0 : c.r.W 0 = 2 * c.u.arg)
include hA h0

/-- **The chart under the covers.** -/
theorem Fo_cov {x : Sph} (hx : x ∈ closure half) : Fo c (coverOut c.v x) = coverOut c.u (Ph c.r.W c.t x) := by
  obtain ⟨p, hp, he⟩ := cov_le c.v hx
  show Fo c (toOut c.v (coverDisk c.v x)) = toOut c.u (coverDisk c.u (Ph c.r.W c.t x))
  rw [cov_ph hA (v' := c.v) h0 x hx, he, Fo_out hc hp]
  have : cis c.V = cis (c.r.W c.t - 2 * c.v.arg) := by
    have h1 : c.r.W c.t - 2 * c.v.arg = c.V - 2 * π := by have := cut_arg hc.sep; have e : c.W = c.r.W c.t := rfl; linarith
    rw [h1, show c.V - 2 * π = c.V + (-(2 * π)) by ring, N57_2Fin.cis_ad]
    have : cis (-(2 * π)) = 1 := by
      unfold cis; push_cast
      rw [show (-(2 * π) : ℂ) * Complex.I = -(2 * π * Complex.I) by ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [this, mul_one]
  rw [this]; rfl

/-- **The chart identifies two points only on the past path.** -/
theorem Fo_inj {x y : Sph} (hx : x ∈ closure half) (hy : y ∈ closure half) (h : Fo c x = Fo c y) (hq : Fo c x ∉ Pst c) : x = y := by
  obtain ⟨a, ha, rfl⟩ := cover_surj hc.v_mem hx
  obtain ⟨b, hb, rfl⟩ := cover_surj hc.v_mem hy
  rw [Fo_cov hc hA h0 ha, Fo_cov hc hA h0 hb] at h
  rw [Fo_cov hc hA h0 ha] at hq
  have h1 : coverDisk c.u (Ph c.r.W c.t a) = coverDisk c.u (Ph c.r.W c.t b) := by
    obtain ⟨p, hp, e⟩ := cov_le c.u (Ph_mem hA ha (T := c.t))
    obtain ⟨q, hq, e'⟩ := cov_le c.u (Ph_mem hA hb (T := c.t))
    change toOut c.u (coverDisk _ _) = toOut c.u (coverDisk _ _) at h
    rw [e, e'] at h ⊢
    rw [out_inj hc.u hp hq h]
  have hz : ∀ x, coverDisk c.u (Ph c.r.W c.t x) = pt 0 → x = pt 0 := fun x h => by
    by_contra hn
    exact N57_2Fin.cov_ne c.u (fun e => hn (Ph_ne.1 e)) h
  by_cases ha0 : a = pt 0
  · have : b = pt 0 := hz b (by rw [← h1, ha0, Ph_zero, N57_2Fin.cov_zero])
    rw [ha0, this]
  · have hb0 : b ≠ pt 0 := fun e => ha0 (hz a (by rw [h1, e, Ph_zero, N57_2Fin.cov_zero]))
    show toOut c.v (coverDisk c.v a) = toOut c.v (coverDisk c.v b)
    rw [cov_inj' hA h0 (v' := c.v) ha ha0 hb hb0 ?_ h1]
    rintro ⟨t, ht, j, e⟩
    refine hq ⟨t, ht, ?_⟩
    show toOut c.u (coverDisk c.u _) = _
    have e1 : Ph c.r.W c.t a = wp (lc c.r t + 2 * π * j) := by
      unfold Ph; rw [ite_eq_right ha0, e]; rfl
    rw [e1, cover_wp, show Complex.I * (lc c.r t + 2 * π * j) = Complex.I * lc c.r t + (j : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, lc_exp hA c.u h0]

end Cut

end IGBlueprint.Lib.N63_7Fin
