import IGBlueprint.Lib.N72_8FinTtlRun
import IGBlueprint.Lib.N14_1FinTrcTrfOri
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N66_1FinRWal
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N46_3FinAsm

/-!
# Node 72.8, `SideStep`: the weights at the root

`cum_open`: a weight on an interval at the root is the opening weight. `clean_cum`: a clean word has no weight on the right. `low_right`: the weight of the lowered word there.
`q_eq`: **the reading `q` of the base ahead is `d / λ - 2`**, from the boundary values of the field on the base behind.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Ttl (Nice Clean)
open IGBlueprint.Lib.N72_8Fin.Tsn (CapSlit)

theorem cum_open {w : Word} {s : Side} {ε q : ℝ} (hε : 0 < ε) (h : ∀ y ∈ Ioo 0 ε, w.cum s y = q) : w.cum s 0 = q := by
  have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), w.cum s y = w.cum s 0 ∧ y ∈ Ioo 0 ε := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (N14_1FinTrc.cum_near w s), Ioo_mem_nhdsGT hε] with y h2 h3 using ⟨h2 h3.1.le, h3⟩
  obtain ⟨y, h2, h3⟩ := h1.exists
  rw [← h2, h y h3]

theorem clean_cum {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) (h : Clean k v) {y : ℝ} (hy : 0 < y) : v.cum .right y = 0 := by
  obtain ⟨h1, h2⟩ := h y hy
  have hl := N46_3Fin.lam_pos hk
  rw [N42_1Fin.heights_cum hv (s := .right) (show 0 < (1 : ℝ) * y by linarith) h1, abs_of_pos hy] at h2
  have h3 : lam k * v.cum .right y = 0 := by
    have : (1 : ℝ) * lam k * (1 + v.cum .right y) = lam k := h2
    linarith
  exact (mul_eq_zero.1 h3).resolve_left hl.ne'

theorem low_right {k d : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) (h : Clean k v) {y : ℝ} (hy : 0 < y) : (Tsn.low k d v).cum .right y = -(d / lam k) := by
  have h1 := clean_cum hk hv h hy
  rw [N14_1.cum_list'] at h1 ⊢
  show (((0, -(d / lam k)) :: v.right).map _).sum = _
  rw [List.map_cons, List.sum_cons]
  have h2 : ((v.right).map fun p => if |p.1| ≤ y then p.2 else 0).sum = 0 := h1
  rw [h2]; simp [hy.le]

/-- **The reading of the base ahead.** -/
theorem q_eq {k d : ℝ} (hk : 0 < k) {v w : Word} {XL Y : Stage} {h' g : HField} (nY : Nice k w Y g) (nL : Nice k v XL h') (hv : v.ordered) (hcl : Clean k v) {ℋ : Set ℝ}
    {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r q T₁ t t₁ y₀ : ℝ} {ν : ℝ → ℝ} (hC : CapSlit k d ℋ v XL h' w Y g Γ a r q T₁ t t₁ y₀ ν) : q = d / lam k - 2 := by
  have hr := hC.rad
  have hl := N46_3Fin.lam_pos hk
  -- the two boundary values
  have b1 : boundaryValue (shift h' (-d)) (Ioi 0) (lam k + -d) := by
    have h1 := nL.reads .right (Ioi 0) 0 ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => show 0 < (1 : ℝ) * x by linarith [show 0 < x from hx], fun x hx => by
      rw [abs_of_pos hx]; exact clean_cum hk hv hcl hx⟩
    have e : (Side.right.sign : ℝ) * lam k * (1 + 0) = lam k := by show (1 : ℝ) * lam k * (1 + 0) = lam k; ring
    rw [e] at h1; exact N62_8Fin.bv_shift h1
  have b2 : boundaryValue g (Ioo 0 r) (Side.right.sign * lam k * (1 + (-2 - q))) := nY.reads .right _ _ hC.back
  set x := r / 2 with hx
  have hx0 : 0 < x := by linarith
  have tc : Continuous fun z : ℂ => z + x := by fun_prop
  have td : ∀ {U : Set ℂ}, DifferentiableOn ℂ (fun z : ℂ => z + x) U := by intro U; fun_prop
  have ti : ∀ {U : Set ℂ}, InjOn (fun z : ℂ => z + x) U := by intro U z _ z' _ e; exact add_right_cancel e
  have hn : ∀ {z : ℂ}, ‖z‖ < x → ‖z + x‖ < r := fun {z} hz => by
    have h1 := norm_add_le z (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] at h1
    linarith
  have m1 : MapsTo (fun z : ℂ => z + x) (N62_8Fin.base x) {z | 0 ≤ z.im ∧ ‖z‖ < r} := fun z hz => ⟨by have : 0 ≤ z.im := hz.1; simpa using this, hn hz.2⟩
  have m2 : MapsTo (fun z : ℂ => z + x) (halfDisk x) (halfDisk r) := fun z hz => ⟨by have h : 0 < z.im := hz.1; show 0 < (z + x).im; simpa using h, by
    rw [mem_ball_zero_iff]; exact hn (by simpa using hz.2)⟩
  have hreal : ∀ y ∈ Ioo (-x) x, y + x ∈ Ioo 0 r := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcast : ∀ y : ℝ, ((y : ℂ) + (x : ℂ)) = ((y + x : ℝ) : ℂ) := fun y => by push_cast; ring
  have h0x : (0 : ℝ) ∈ Ioo (-x) x := ⟨by linarith, hx0⟩
  have l0 : Lift (halfDisk x) (fun z : ℂ => z + x) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
    rw [deriv_add_const, deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩⟩
  have l1 : Lift (halfDisk x) (fun z : ℂ => Γ (z + x)) fun z => a (z + x) := ⟨hC.lift.1.comp tc.continuousOn m2, fun z hz => by
    rw [deriv_comp_add_const]; exact hC.lift.2 _ (m2 hz)⟩
  have lim : Tendsto (fun z : ℂ => a (z + x)) (𝓝[halfDisk x] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    refine (hC.behind x ⟨hx0, by linarith⟩).2.2.1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 := tc.tendsto ((0 : ℝ) : ℂ)
      rw [Complex.ofReal_zero, zero_add] at h1
      rw [Complex.ofReal_zero]; exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using (m2 hz).1
  obtain ⟨r1, hr1, c1⟩ := N66_1Fin.flat_read (χ := chi k) (Ξ := fun z : ℂ => Γ (z + x)) (α := fun z => a (z + x)) isOpen_Ioi b1 hx0 (hC.cont.comp tc.continuousOn m1) (hC.diff.comp td m2)
    (fun z hz z' hz' e => ti (mem_univ z) (mem_univ z') (hC.inj (N72_8Fin.Ttl.half_sub (m2 hz)) (N72_8Fin.Ttl.half_sub (m2 hz')) e)) (hC.maps.comp m2)
    (fun y hy => by simp only [hcast]; exact (hC.behind _ (hreal y hy)).1)
    (by simp only [hcast]; exact (hC.behind _ (hreal 0 h0x)).2.1) l1 lim
  obtain ⟨r2, hr2, c2⟩ := N66_1Fin.flat_read (χ := chi k) (Ξ := fun z : ℂ => z + x) (α := fun _ => 0) isOpen_Ioo b2 hx0 tc.continuousOn td ti
    (fun z hz => (m2 hz).1) (fun y hy => by simp) (by simpa using (⟨hx0, by linarith⟩ : 0 < x ∧ x < r)) l0 tendsto_const_nhds
  -- on a common half disc
  set ρ := min r1 r2 with hρ
  have hρ0 : 0 < ρ := lt_min hr1.1 hr2.1
  have hpt : ∀ s : ℝ, points (hCap s) = halfDisk s := fun s => (QuantumZipper.isOpen_H.inter isOpen_ball).interior_eq
  have hle : ∀ {s : ℝ}, ρ ≤ s → hCap ρ ≤ hCap s := fun {s} hs z hz => by
    have hz' : z ∈ halfDisk ρ := by rw [← hpt]; exact hz
    show z ∈ points (hCap s); rw [hpt]; exact ⟨hz'.1, ball_subset_ball hs hz'.2⟩
  have hsub : ∀ {s : ℝ}, s ≤ x → points (hCap s) ⊆ halfDisk x := fun {s} hs => by rw [hpt]; exact inter_subset_inter_right _ (ball_subset_ball hs)
  have hbl : points (hCap ρ) = ball (((0 : ℝ) : ℂ)) ρ ∩ H := by rw [hpt, inter_comm, Complex.ofReal_zero]; rfl
  have hI : ∀ y ∈ Ioo (-ρ) ρ, y ∈ Ioo (0 - ρ) (0 + ρ) := fun y hy => by simpa using hy
  have d1 := N62_8Fin.bv_restrict (hle (min_le_left _ _)) hbl c1 (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)) hI
  have d2 := N62_8Fin.bv_restrict (hle (min_le_right _ _)) hbl c2 (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)) hI
  have hxr : ρ ≤ x := (min_le_left _ _).trans hr1.2
  have f1 : restrictField (hCap ρ) (coordField (hCap r1) (fun z : ℂ => Γ (z + x)) (fun z => a (z + x)) (chi k) (shift h' (-d))) =
      coordField (hCap ρ) (fun z : ℂ => Γ (z + x)) (fun z => a (z + x)) (chi k) (shift h' (-d)) :=
    N21_2.restrictField_pullAdd (U := hWin) (hle (min_le_left _ _)) ((hC.diff.comp td m2).mono (hsub hr1.2))
      (fun z hz z' hz' e => ti (mem_univ z) (mem_univ z') (hC.inj (N72_8Fin.Ttl.half_sub (m2 (hsub hr1.2 hz))) (N72_8Fin.Ttl.half_sub (m2 (hsub hr1.2 hz'))) e))
      (fun z hz => hC.maps (m2 (hsub hr1.2 hz))) (continuousOn_const.mul (l1.1.mono (hsub hr1.2))) _
  have f2 : restrictField (hCap ρ) (coordField (hCap r2) (fun z : ℂ => z + x) (fun _ => 0) (chi k) g) = coordField (hCap ρ) (fun z : ℂ => z + x) (fun _ => 0) (chi k) g :=
    N21_2.restrictField_pullAdd (U := hWin) (hle (min_le_right _ _)) td ti (fun z hz => (m2 (hsub hr2.2 hz)).1) (continuousOn_const.mul continuousOn_const) _
  have m3 : MapsTo (fun z : ℂ => z + x) (points (hCap ρ)) (points (hCap r)) := fun z hz => by rw [hpt]; exact m2 (hsub hxr hz)
  have f3 : coordField (hCap ρ) (fun z : ℂ => z + x) (fun _ => 0) (chi k) g = coordField (hCap ρ) (fun z : ℂ => Γ (z + x)) (fun z => a (z + x)) (chi k) (shift h' (-d)) := by
    rw [← N14_1.coordField_restrict_ambient (M := hCap r) (fun z hz => by
      have h1 : z ∈ halfDisk r := by rw [← hpt]; exact hz
      exact h1.1) (chi k) td ti m3 continuousOn_const g, hC.fld]
    refine N14_1.coordField_comp_on (chi k) (by rw [hpt]; exact hC.diff) (by rw [hpt]; exact hC.inj.mono N72_8Fin.Ttl.half_sub) (by rw [hpt]; exact fun z hz => hC.maps hz)
      (by rw [hpt]; exact hC.lift.1) td ti m3 continuousOn_const (fun z _ => rfl) (fun z _ => ?_) _
    exact add_zero _
  rw [f1] at d1
  rw [f2, f3] at d2
  have h3 := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨0, by linarith, hρ0⟩ d1 d2
  have h4 : lam k + -d = (1 : ℝ) * lam k * (1 + (-2 - q)) := h3
  field_simp
  linarith

end IGBlueprint.Lib.N72_8Fin.Tsd
