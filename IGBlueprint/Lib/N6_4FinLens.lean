import IGBlueprint.Lib.N6_4FinIncl

/-!
# Node 6.4: circular lenses

`lens a b s` maps the closed half-plane onto the points from which the interval `[a, b]` is seen under
an angle at most `s π`. It is an `Incl`. As `s → 1` the lenses exhaust the closed half-plane off
`[a, b]` (`lens_cover`), as `s → 0` they shrink to the real line off `(a, b)` (`lens_thin`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint

/-- The second end of the source interval of a lens. -/
def lensQ (a b s : ℝ) : ℝ := a * (b / a) ^ (1 / s)

/-- The lens map. -/
def lens (a b s : ℝ) : SphereMap := fun x => mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 x))

/-- The angle under which `[a, b]` is seen. -/
def ar (a b : ℝ) (y : Sph) : ℝ := (value (mb a (b - a) 1 y)).arg

variable {a b s : ℝ}

theorem lt_lensQ (ha : 0 < a) (hab : a < b) (hs : 0 < s) : a < lensQ a b s := by
  have h1 : 1 < b / a := (one_lt_div ha).2 hab
  have h2 : 1 < (b / a) ^ (1 / s) := Real.one_lt_rpow h1 (by positivity)
  unfold lensQ
  nlinarith

theorem im_of_mem {y : Sph} (hy : y ∈ closure half) (hne : y ≠ pole) :
    0 ≤ (value y).im := im_of_closure (by rwa [N4_5.pt_value' hne])

theorem mb_ne_pole {p c d : ℝ} (hc : c ≠ 0) {y : Sph} (hy : y ≠ realPt p) : mb p c d y ≠ pole :=
  fun h => hy (mb_inj hc (h.trans mb_self.symm))

/-- The positive reals other than `1` correspond to the reals off `[a, b]`. -/
theorem out_pos (hab : a < b) {u : ℝ} (hu : 0 < u) (hu1 : u ≠ 1) :
    a - (b - a) / (u - 1) ∉ Icc a b := by
  rcases lt_or_gt_of_ne hu1 with h | h
  · have h1 : 0 < 1 - u := by linarith
    have h2 : b - a < (b - a) / (1 - u) := by
      rw [lt_div_iff₀ h1]; nlinarith
    have h3 : (b - a) / (u - 1) = -((b - a) / (1 - u)) := by
      rw [show u - 1 = -(1 - u) by ring, div_neg]
    exact fun h' => by have := h'.2; linarith
  · have : 0 < (b - a) / (u - 1) := div_pos (by linarith) (by linarith)
    exact fun h' => by have := h'.1; linarith

theorem pos_of_out (hab : a < b) {x : ℝ} (hx : x ∉ Icc a b) :
    0 < 1 - (b - a) / (x - a) ∧ 1 - (b - a) / (x - a) ≠ 1 ∧ x ≠ a := by
  have hne : x ≠ a := fun h => hx ⟨h.ge, by linarith⟩
  have h0 : x - a ≠ 0 := sub_ne_zero.2 hne
  have h1 : (b - a) / (x - a) ≠ 0 := div_ne_zero (by linarith) h0
  refine ⟨?_, fun h => h1 (by linarith), hne⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have : (b - a) / (x - a) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · have h2 : b < x := by
      by_contra h2
      exact hx ⟨h.le, not_lt.1 h2⟩
    have : (b - a) / (x - a) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith

theorem lens_real (ha : 0 < a) (hab : a < b) (hs : 0 < s) {x : ℝ}
    (hx : x ∉ Icc a (lensQ a b s)) :
    ∃ y : ℝ, y ∉ Icc a b ∧ lens a b s (realPt x) = realPt y := by
  have hq := lt_lensQ ha hab hs
  obtain ⟨h1, h2, h3⟩ := pos_of_out hq hx
  set r := 1 - (lensQ a b s - a) / (x - a)
  have h4 : r ^ s ≠ 1 := fun h => h2 (by
    have h5 := congrArg (fun u : ℝ => u ^ (1 / s)) h
    simpa [← Real.rpow_mul h1.le, hs.ne'] using h5)
  refine ⟨_, out_pos hab (Real.rpow_pos_of_pos h1 s) h4, ?_⟩
  show mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 (realPt x))) = _
  rw [mb_real h3]
  show mb 1 (b - a) a (pt (((r : ℝ) : ℂ) ^ (s : ℂ))) = _
  rw [cpow_real h1.le]
  exact mb_real h4

theorem lens_gap (hab : a < b) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) {j : ℝ}
    (hj : j ∈ Ioo a b) : realPt j ∉ lens a b s '' closure half := by
  rintro ⟨x, hx, h⟩
  have hc : b - a ≠ 0 := by linarith
  have hq := lt_lensQ ha hab hs
  have h1 : pw s (mb a (lensQ a b s - a) 1 x) = realPt (1 - (b - a) / (j - a)) := by
    have := congrArg (mb a (b - a) 1) h
    rwa [show mb a (b - a) 1 (lens a b s x) = pw s (mb a (lensQ a b s - a) 1 x) from mb_mb hc _,
      mb_real (by linarith [hj.1] : j ≠ a)] at this
  have hr : 1 - (b - a) / (j - a) < 0 := by
    have : 1 < (b - a) / (j - a) := by rw [one_lt_div (by linarith [hj.1])]; linarith [hj.2]
    linarith
  have hx' : mb a (lensQ a b s - a) 1 x ∈ closure half := mb_closure (by linarith) hx
  rcases N5_2Fin.closure_half_cases hx' with h2 | ⟨z, hz, h2⟩
  · rw [h2, pw_pole] at h1
    exact pt_ne_pole _ h1.symm
  · rw [h2, pw_pt] at h1
    have h3 : z ^ (s : ℂ) = ((1 - (b - a) / (j - a) : ℝ) : ℂ) := OnePoint.coe_injective h1
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Complex.zero_cpow (by exact_mod_cast hs.ne')] at h3
      exact hr.ne (by exact_mod_cast h3.symm)
    have h4 := arg_cpow hs hs1.le hz0 hz
    rw [h3, Complex.arg_ofReal_of_neg hr] at h4
    have h5 := Complex.arg_le_pi z
    nlinarith [Real.pi_pos]

theorem lens_incl (ha : 0 < a) (hab : a < b) (hs : 0 < s) (hs1 : s < 1) :
    Incl (lens a b s) a (lensQ a b s) := by
  have hq := lt_lensQ ha hab hs
  have hc : 0 < b - a := by linarith
  have hc' : 0 < lensQ a b s - a := by linarith
  have hm1 : MapsTo (fun x => pw s (mb a (lensQ a b s - a) 1 x)) half half :=
    (pw_half hs hs1.le).comp (mb_half hc')
  refine ⟨ha, hq, ?_, ?_, (mb_half hc).comp hm1, ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · exact (continuous_mb hc.ne').comp_continuousOn
      ((continuousOn_pw hs).comp (continuous_mb hc'.ne').continuousOn (mb_closure hc'))
  · exact (mb_inj hc.ne').comp_injOn
      ((pw_injOn hs hs1.le).comp (mb_inj hc'.ne').injOn (mb_closure hc'))
  · have h1 : MapsTo (mc a (lensQ a b s - a) 1) H H := fun z hz => mc_im_pos hc' hz
    have h2 : MapsTo (fun z : ℂ => (mc a (lensQ a b s - a) 1 z) ^ (s : ℂ)) H H := fun z hz =>
      cpow_im_pos hs hs1.le (h1 hz)
    refine ((diff_mc (p := 1) (c := b - a) (d := a)).comp (diff_cpow.comp diff_mc h1) h2).congr fun z hz => ?_
    show value (mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 (pt z)))) = _
    rw [mb_pt (ne_real_of_im hz a), pw_pt, mb_pt (ne_real_of_im (h2 hz) 1)]
    rfl
  · show mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 (pt 0))) = _
    rw [show pt 0 = realPt 0 by simp [realPt], mb_real ha.ne]
    have e1 : 1 - (lensQ a b s - a) / (0 - a) = (b / a) ^ (1 / s) := by
      unfold lensQ
      rw [zero_sub, div_neg, sub_neg_eq_add, sub_div, mul_div_cancel_left₀ _ ha.ne', div_self ha.ne']
      ring
    have h0 : 0 < b / a := div_pos (ha.trans hab) ha
    rw [e1]
    show mb 1 (b - a) a (pt ((((b / a) ^ (1 / s) : ℝ) : ℂ) ^ (s : ℂ))) = _
    rw [cpow_real (Real.rpow_nonneg h0.le _), ← Real.rpow_mul h0.le, one_div,
      inv_mul_cancel₀ hs.ne', Real.rpow_one]
    show mb 1 (b - a) a (realPt (b / a)) = _
    have h1 : 1 < b / a := (one_lt_div ha).2 hab
    rw [mb_real h1.ne']
    congr 1
    have h2 : b / a - 1 = (b - a) / a := by field_simp
    rw [h2, div_div_cancel₀ hc.ne']
    ring
  · show mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 pole)) = _
    rw [mb_pole, pw_pt]
    have : (((1 : ℝ) : ℂ)) ^ (s : ℂ) = ((1 : ℝ) : ℂ) := by simp
    rw [this]
    exact mb_self
  · obtain ⟨y, -, hy⟩ := lens_real ha hab hs hx
    exact ⟨y, hy⟩
  · obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
    exact ⟨j, lens_gap hab hs hs1 ha hj⟩

theorem ar_mem (hab : a < b) {y : Sph} (hy : y ∈ closure half) (hya : y ≠ realPt a) :
    ar a b y ∈ Icc 0 π :=
  ⟨Complex.arg_nonneg_iff.2 (im_of_mem (mb_closure (by linarith) hy) (mb_ne_pole (by linarith) hya)),
    Complex.arg_le_pi _⟩

theorem ar_cont (hab : a < b) :
    ContinuousOn (ar a b) (closure half \ {realPt a, realPt b}) := by
  rintro y ⟨hy, hn⟩
  have hc : b - a ≠ 0 := by linarith
  have hya : y ≠ realPt a := fun h => hn (Or.inl h)
  have hyb : y ≠ realPt b := fun h => hn (Or.inr h)
  have h0 := mb_ne_pole (d := 1) hc hya
  have hv : ContinuousAt (fun y => value (mb a (b - a) 1 y)) y :=
    (N4_5.continuousAt_value h0).comp (continuous_mb hc).continuousAt
  have hne : value (mb a (b - a) 1 y) ≠ 0 := by
    intro h
    refine hyb (mb_inj (p := a) (c := b - a) (d := 1) hc ?_)
    rw [← N4_5.pt_value' h0, h, mb_real (by linarith : b ≠ a), div_self hc]
    simp [realPt]
  refine (continuousWithinAt_arg hne).comp (t := {w : ℂ | 0 ≤ w.im}) hv.continuousWithinAt
    fun z hz => ?_
  exact im_of_mem (mb_closure (by linarith) hz.1) (mb_ne_pole hc fun h => hz.2 (Or.inl h))

theorem real_of_value {y : Sph} (hc : 0 < b - a) (hya : y ≠ realPt a) {r : ℝ}
    (h : value (mb a (b - a) 1 y) = r) : y = mb 1 (b - a) a (realPt r) := by
  have h0 := mb_ne_pole (d := 1) hc.ne' hya
  rw [show realPt r = pt (value (mb a (b - a) 1 y)) from congrArg pt h.symm, N4_5.pt_value' h0]
  exact (mb_mb hc.ne' y).symm

theorem ar_lt (hab : a < b) {y : Sph} (hya : y ≠ realPt a)
    (h : ∀ x ∈ Ioo a b, y ≠ realPt x) : ar a b y < π := by
  refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h1 => ?_
  obtain ⟨h2, h3⟩ := Complex.arg_eq_pi_iff.1 h1
  set r := (value (mb a (b - a) 1 y)).re
  have h4 := real_of_value (b := b) (by linarith) hya (r := r) (Complex.ext rfl (by simpa using h3))
  rw [mb_real (by linarith : r ≠ 1)] at h4
  refine h _ ?_ h4
  have e : (b - a) / (r - 1) = -((b - a) / (1 - r)) := by
    rw [show r - 1 = -(1 - r) by ring, div_neg]
  have h5 : 0 < (b - a) / (1 - r) := div_pos (by linarith) (by linarith)
  have h6 : (b - a) / (1 - r) < b - a := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  constructor <;> linarith

theorem ar_pos (hab : a < b) {y : Sph} (hy : y ∈ closure half) (hya : y ≠ realPt a)
    (h : ∀ x, x ∉ Ioo a b → y ≠ realPt x) (hp : y ≠ pole) : 0 < ar a b y := by
  refine lt_of_le_of_ne (ar_mem hab hy hya).1 fun h1 => ?_
  obtain ⟨h2, h3⟩ := Complex.arg_eq_zero_iff.1 h1.symm
  set r := (value (mb a (b - a) 1 y)).re
  have h4 := real_of_value (b := b) (by linarith) hya (r := r) (Complex.ext rfl (by simpa using h3))
  by_cases hr1 : r = 1
  · rw [hr1] at h4
    exact hp (h4.trans mb_self)
  · rw [mb_real hr1] at h4
    rcases h2.lt_or_eq with h2 | h2
    · exact h _ (fun h' => out_pos hab h2 hr1 (Ioo_subset_Icc_self h')) h4
    · refine h b (fun h' => lt_irrefl _ h'.2) (h4.trans (congrArg realPt ?_))
      rw [← h2]
      ring

/-- The points seen under a smaller angle are in the lens. -/
theorem mem_lens (ha : 0 < a) (hab : a < b) (hs : 0 < s) {y : Sph}
    (hy : y ∈ closure half) (hyi : y ∉ realPt '' Icc a b) (h : ar a b y < s * π) :
    ∃ x ∈ closure half, x ∉ realPt '' Icc a (lensQ a b s) ∧ lens a b s x = y := by
  have hq := lt_lensQ ha hab hs
  have hc : b - a ≠ 0 := by linarith
  have hc' : 0 < lensQ a b s - a := by linarith
  have hya : y ≠ realPt a := fun h' => hyi ⟨a, ⟨le_rfl, hab.le⟩, h'.symm⟩
  have h0 := mb_ne_pole (d := 1) hc hya
  have hw0 := im_of_mem (mb_closure (by linarith) hy) h0
  have hne : value (mb a (b - a) 1 y) ≠ 0 := by
    intro h'
    have := real_of_value (b := b) (by linarith) hya (r := 0) (by simpa using h')
    rw [mb_real (by norm_num)] at this
    exact hyi ⟨b, ⟨hab.le, le_rfl⟩, by rw [this]; congr 1; ring⟩
  obtain ⟨z, hz, hzi, hza, he⟩ := exists_cpow hs hne hw0 h.le
  set x := mb 1 (lensQ a b s - a) a (pt z)
  have hx : mb a (lensQ a b s - a) 1 x = pt z := mb_mb hc'.ne' _
  refine ⟨x, mb_closure hc' (N4_5.pt_mem_closure_half hzi), ?_, ?_⟩
  · rintro ⟨t, ht, htx⟩
    rcases ht.1.lt_or_eq with h1 | h1
    · rw [← htx, mb_real h1.ne'] at hx
      have h2 : z = ((1 - (lensQ a b s - a) / (t - a) : ℝ) : ℂ) := (OnePoint.coe_injective hx).symm
      have h3 : 1 - (lensQ a b s - a) / (t - a) ≤ 0 := by
        have : 1 ≤ (lensQ a b s - a) / (t - a) := by
          rw [one_le_div (by linarith)]; linarith [ht.2]
        linarith
      have h4 : 1 - (lensQ a b s - a) / (t - a) < 0 := lt_of_le_of_ne h3 fun h5 => hz (by
        rw [h2, h5]; simp)
      rw [h2, Complex.arg_ofReal_of_neg h4] at hza
      have : ar a b y = s * π := by
        rw [eq_div_iff hs.ne'] at hza
        show (value (mb a (b - a) 1 y)).arg = _
        linarith
      linarith
    · rw [← htx, ← h1] at hx
      exact pt_ne_pole z (hx.symm.trans mb_self)
  · show mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 x)) = y
    rw [hx, pw_pt, he, N4_5.pt_value' h0]
    exact mb_mb hc y

/-- **Exhaustion.** -/
theorem lens_cover (ha : 0 < a) (hab : a < b) {K : Set Sph} (hK : IsCompact K)
    (hKh : K ⊆ closure half) (hKi : Disjoint K (realPt '' Icc a b)) :
    ∃ s₀ < 1, ∀ s ∈ Ioo s₀ 1, 0 < s → ∀ y ∈ K, ∃ x ∈ closure half,
      x ∉ realPt '' Icc a (lensQ a b s) ∧ lens a b s x = y := by
  have hn : ∀ y ∈ K, y ∉ realPt '' Icc a b := fun y hy h => disjoint_left.1 hKi hy h
  have hsub : K ⊆ closure half \ {realPt a, realPt b} := fun y hy => ⟨hKh hy, by
    rintro (h | h)
    · exact hn y hy ⟨a, ⟨le_rfl, hab.le⟩, h.symm⟩
    · exact hn y hy ⟨b, ⟨hab.le, le_rfl⟩, h.symm⟩⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, fun _ _ _ y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne ((ar_cont hab).mono hsub)
  have h1 : ar a b y₀ < π := ar_lt hab (fun h => (hsub hy₀).2 (Or.inl h)) fun x hx h =>
    hn y₀ hy₀ ⟨x, Ioo_subset_Icc_self hx, h.symm⟩
  refine ⟨ar a b y₀ / π, (div_lt_one Real.pi_pos).2 h1, fun s hs hs0 y hy => ?_⟩
  refine mem_lens ha hab hs0 (hKh hy) (hn y hy) ((hmax hy).trans_lt ?_)
  exact (div_lt_iff₀ Real.pi_pos).1 hs.1

theorem ar_lens (ha : 0 < a) (hab : a < b) (hs : 0 < s) (hs1 : s < 1) {x : Sph}
    (hx : x ∈ closure half) :
    lens a b s x = realPt a ∨ lens a b s x = realPt b ∨ ar a b (lens a b s x) ≤ s * π := by
  have hq := lt_lensQ ha hab hs
  have hc : b - a ≠ 0 := by linarith
  have h1 : mb a (b - a) 1 (lens a b s x) = pw s (mb a (lensQ a b s - a) 1 x) := mb_mb hc _
  rcases N5_2Fin.closure_half_cases (mb_closure (p := a) (d := 1)
    (show 0 < lensQ a b s - a by linarith) hx) with h2 | ⟨z, hz, h2⟩
  · left
    show mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 x)) = _
    rw [h2, pw_pole, mb_pole]
    rfl
  · right
    by_cases hz0 : z = 0
    · left
      show mb 1 (b - a) a (pw s (mb a (lensQ a b s - a) 1 x)) = _
      rw [h2, hz0, pw_pt, Complex.zero_cpow (by exact_mod_cast hs.ne'),
        show pt 0 = realPt 0 by simp [realPt], mb_real (by norm_num)]
      congr 1
      ring
    · right
      unfold ar
      rw [h1, h2, pw_pt]
      show (z ^ (s : ℂ)).arg ≤ _
      rw [arg_cpow hs hs1.le hz0 hz]
      exact mul_le_mul_of_nonneg_left (Complex.arg_le_pi z) hs.le

/-- **Thin lenses.** -/
theorem lens_thin (ha : 0 < a) (hab : a < b) {U : Set Sph} (hU : IsOpen U) (hp : pole ∈ U)
    (hr : ∀ x, x ∉ Ioo a b → realPt x ∈ U) :
    ∃ s₀ > 0, ∀ s ∈ Ioo 0 s₀, s < 1 → lens a b s '' closure half ⊆ U := by
  set K := closure half \ U
  have hK : IsCompact K := (isClosed_closure.sdiff hU).isCompact
  have haU : realPt a ∈ U := hr a fun h => lt_irrefl _ h.1
  have hbU : realPt b ∈ U := hr b fun h => lt_irrefl _ h.2
  have hsub : K ⊆ closure half \ {realPt a, realPt b} := fun y hy => ⟨hy.1, by
    rintro (h | h)
    · exact hy.2 (h ▸ haU)
    · exact hy.2 (h ▸ hbU)⟩
  have key : ∃ m > 0, ∀ y ∈ K, m ≤ ar a b y := by
    rcases K.eq_empty_or_nonempty with h | hne
    · exact ⟨1, one_pos, fun y hy => absurd (h ▸ hy) (notMem_empty y)⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne ((ar_cont hab).mono hsub)
    refine ⟨ar a b y₀, ar_pos hab hy₀.1 (fun h => (hsub hy₀).2 (Or.inl h)) (fun x hx h =>
      hy₀.2 (h ▸ hr x hx)) (fun h => hy₀.2 (h ▸ hp)), fun y hy => hmin hy⟩
  obtain ⟨m, hm, hmin⟩ := key
  refine ⟨m / π, by positivity, fun s hs hs1 => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hn
  have hI := lens_incl ha hab hs.1 hs1
  rcases ar_lens ha hab hs.1 hs1 hx with h | h | h
  · exact hn (h ▸ haU)
  · exact hn (h ▸ hbU)
  · have h1 := hmin _ ⟨hI.mapsCl hx, hn⟩
    have h2 := (lt_div_iff₀ Real.pi_pos).1 hs.2
    linarith

end IGBlueprint.Lib.N6_4Fin
