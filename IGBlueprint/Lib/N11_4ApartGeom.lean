import IGBlueprint.CutRecords
import IGBlueprint.S10TestData
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N29_5Chart
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 11.4: the margin of the band test keeps the labels apart

`Far μ h R c d`: in the levels within `R` of `h` the two curves are `μ` apart in the logarithmic
coordinate. A good view of a band test gives this for the middle and the shields (`far_of_good`).
`Hugs ρ Λ f h c S`: after the dilation by `exp f` the set `S` stays within the relative distance `ρ`
of `c`, in the levels within `Λ` of `h`. Two sets hugging far curves are disjoint and apart, when
`ρ` is small against `μ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Apart

open IGBlueprint IGBlueprint.Lib

/-! ### Dilations -/

theorem dil_dil (a b : ℝ) (p : Sph) : dilation a (dilation b p) = dilation (a * b) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * ((b : ℂ) * z)) = pt (((a * b : ℝ) : ℂ) * z)
    push_cast; rw [mul_assoc]

theorem dil_exp (a b : ℝ) (p : Sph) :
    dilation (Real.exp a) (dilation (Real.exp b) p) = dilation (Real.exp (a + b)) p := by
  rw [dil_dil, Real.exp_add]

theorem dil_exp_image (a b : ℝ) (S : Set Sph) :
    dilation (Real.exp a) '' (dilation (Real.exp b) '' S) = dilation (Real.exp (a + b)) '' S := by
  rw [image_image]; exact image_congr fun p _ => dil_exp a b p

theorem dil_cont (a : ℝ) : Continuous (dilation (Real.exp a)) :=
  N17_2Rev.continuous_dilation (Real.exp_pos a)

theorem dil_inj (a : ℝ) : Function.Injective (dilation (Real.exp a)) :=
  (N14_2.dilationHomeo (Real.exp_pos a)).injective

theorem dil_closure (a : ℝ) (S : Set Sph) :
    closure (dilation (Real.exp a) '' S) = dilation (Real.exp a) '' closure S :=
  ((N14_2.dilationHomeo (Real.exp_pos a)).image_closure S).symm

theorem dil_pt_exp (a : ℝ) (w : ℂ) : dilation (Real.exp a) (pt w) = pt ((Real.exp a : ℂ) * w) :=
  rfl

theorem move_trace (g : ℝ) (c : Curve) :
    (moveHeight g c).trace = dilation (Real.exp (-g)) '' c.trace :=
  N30_2Trace.trace_map c (dil_cont _)

theorem move_zero (c : Curve) : moveHeight 0 c = c := by
  have e : dilation (Real.exp (-0)) = id := funext fun q => by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((Real.exp (-0) : ℝ) : ℂ) * z) = pt z; simp
  unfold moveHeight
  rw [e]
  exact N42_1Fin.ofFun_run c

theorem log_norm_exp_mul (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Real.log ‖(Real.exp a : ℂ) * w‖ = a + Real.log ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos a).le,
    Real.log_mul (Real.exp_pos a).ne' (norm_ne_zero_iff.2 hw), Real.log_exp]

theorem pt_inj {v w : ℂ} (h : pt v = pt w) : v = w := OnePoint.coe_injective h

theorem im_nonneg_of_mem {c : Curve} (hc : c.trace ⊆ closure half) {w : ℂ} (hw : pt w ∈ c.trace) :
    0 ≤ w.im := by
  have h := hc hw
  rw [N29_5.closure_half] at h
  rcases h with h | ⟨z, hz, h⟩
  · exact absurd h (OnePoint.coe_ne_infty w)
  · rw [pt_inj h] at hz; exact hz

/-! ### Far curves -/

/-- In the levels within `R` of `h` the two curves are `μ` apart in the logarithmic coordinate. -/
def Far (μ h R : ℝ) (c d : Curve) : Prop :=
  ∀ v w : ℂ, v ≠ 0 → w ≠ 0 → 0 ≤ v.im → 0 ≤ w.im → pt v ∈ c.trace → pt w ∈ d.trace →
    |Real.log ‖v‖ - h| ≤ R → |Real.log ‖w‖ - h| ≤ R → μ ≤ ‖Complex.log v - Complex.log w‖

theorem Far.symm {μ h R : ℝ} {c d : Curve} (H : Far μ h R c d) : Far μ h R d c :=
  fun v w hv hw hvi hwi mv mw lv lw => by
    rw [norm_sub_rev]; exact H w v hw hv hwi hvi mw mv lw lv

theorem far_of_sep {b δ h : ℝ} {c d : Curve}
    (hs : separation (inBand b (moveHeight h c)) (inBand b (moveHeight h d)) δ) : Far δ h b c d := by
  intro v w hv hw hvi hwi mv mw lv lw
  have key : ∀ {c : Curve} {v : ℂ}, v ≠ 0 → 0 ≤ v.im → pt v ∈ c.trace →
      |Real.log ‖v‖ - h| ≤ b → Complex.log v - (h : ℂ) ∈ inBand b (moveHeight h c) := by
    intro c v hv hvi mv lv
    have him : (Complex.log v - (h : ℂ)).im = v.arg := by simp [Complex.log_im]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [him]; exact Complex.arg_nonneg_iff.2 hvi
    · rw [him]; exact Complex.arg_le_pi v
    · show pt (Complex.exp (Complex.log v - (h : ℂ))) ∈ (moveHeight h c).trace
      rw [move_trace]
      refine ⟨pt v, mv, ?_⟩
      rw [dil_pt_exp, Complex.exp_sub, Complex.exp_log hv]
      congr 1
      rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg, div_eq_inv_mul]
    · show |(Complex.log v - (h : ℂ)).re| ≤ b
      rwa [Complex.sub_re, Complex.log_re, Complex.ofReal_re]
  have := hs _ (key hv hvi mv lv) _ (key hw hwi mw lw)
  rwa [sub_sub_sub_cancel_right] at this

/-- A good view keeps the middles and the shields apart, in the levels of its zoom. -/
theorem far_of_good {T : BandTests} {p : Profile} {e : End} {b L x : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hT : T.valid p e b L a) {u v l r : Curve} (hu : halfChord u) (hv : halfChord v)
    (hl : halfChord l) (hr : halfChord r) (hg : Labels.good T e x (u, (l, r), v)) :
    Far T.margin (e.sign * x) (b * L) u l ∧ Far T.margin (e.sign * x) (b * L) u r ∧
      Far T.margin (e.sign * x) (b * L) v l ∧ Far T.margin (e.sign * x) (b * L) v r ∧
      Far T.margin (e.sign * x) (b * L) l r := by
  set V : Visible := (u, (l, r), v) with hV
  have view : (Visible.map (moveHeight (e.sign * x)) V).localView 0 T.view =
      V.localView (e.sign * x) T.view := by
    simp only [Visible.localView, Visible.map, move_zero]
  have half' : ∀ c : Curve, halfChord c → halfChord (moveHeight (e.sign * x) c) :=
    fun c h => N6_5.halfChord_map_dilation h (Real.exp_pos _)
  have reg := hT.2.2.2.2.2.2.2.2 (Visible.map (moveHeight (e.sign * x)) V) (by
      intro c hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact half' _ hu
      · exact half' _ hl
      · exact half' _ hr
      · exact half' _ hv) (by rw [view]; exact hg)
  obtain ⟨s1, s2⟩ := reg.1
  have m := s2 (moveHeight (e.sign * x) u) (Or.inl rfl)
  have k := s2 (moveHeight (e.sign * x) v) (Or.inr rfl)
  exact ⟨far_of_sep fun z hz w hw => m.1 z hz w (Or.inl hw),
    far_of_sep fun z hz w hw => m.1 z hz w (Or.inr hw),
    far_of_sep fun z hz w hw => k.1 z hz w (Or.inl hw),
    far_of_sep fun z hz w hw => k.1 z hz w (Or.inr hw), far_of_sep s1⟩

/-! ### Near sets -/

/-- The points with level within `Λ` of `h` which are within the relative distance `ρ` of `c`. -/
def Nb (ρ Λ h : ℝ) (c : Curve) : Set Sph :=
  {z | ∃ w w' : ℂ, z = pt w ∧ w ≠ 0 ∧ |Real.log ‖w‖ - h| ≤ Λ ∧ pt w' ∈ c.trace ∧
    ‖w' - w‖ ≤ ρ * ‖w‖}

theorem isClosed_Nb (ρ Λ h : ℝ) (c : Curve) : IsClosed (Nb ρ Λ h c) := by
  have htr : IsCompact c.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)
  have hpt : Continuous pt := OnePoint.continuous_coe
  set K : Set (ℂ × ℂ) := {q | (Real.exp (h - Λ) ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ Real.exp (h + Λ)) ∧
    pt q.2 ∈ c.trace ∧ ‖q.2 - q.1‖ ≤ ρ * ‖q.1‖} with hK
  have hKc : IsCompact K := by
    have hclosed : IsClosed K := by
      have n1 : Continuous fun q : ℂ × ℂ => ‖q.1‖ := continuous_fst.norm
      have n2 : Continuous fun q : ℂ × ℂ => ‖q.2 - q.1‖ := (continuous_snd.sub continuous_fst).norm
      have t : IsClosed {q : ℂ × ℂ | pt q.2 ∈ c.trace} :=
        htr.isClosed.preimage (hpt.comp continuous_snd)
      exact ((isClosed_le continuous_const n1).inter (isClosed_le n1 continuous_const)).inter
        (t.inter (isClosed_le n2 (continuous_const.mul n1)))
    refine ((isCompact_closedBall (0 : ℂ) (Real.exp (h + Λ))).prod
      (isCompact_closedBall (0 : ℂ) ((1 + |ρ|) * Real.exp (h + Λ)))).of_isClosed_subset hclosed ?_
    rintro ⟨v, w⟩ ⟨⟨-, h2⟩, -, h4⟩
    refine ⟨by simpa using h2, mem_closedBall_zero_iff.2 ?_⟩
    have h5 : ρ * ‖v‖ ≤ |ρ| * Real.exp (h + Λ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self ρ) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have h6 := norm_le_norm_add_norm_sub' w v
    linarith
  have img : Nb ρ Λ h c = (fun q : ℂ × ℂ => pt q.1) '' K := by
    ext z
    constructor
    · rintro ⟨w, w', rfl, hw, hl, hm, hd⟩
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      rw [abs_le] at hl
      exact ⟨(w, w'), ⟨⟨(Real.le_log_iff_exp_le hn).1 (by linarith),
        (Real.log_le_iff_le_exp hn).1 (by linarith)⟩, hm, hd⟩, rfl⟩
    · rintro ⟨⟨w, w'⟩, ⟨⟨h1, h2⟩, hm, hd⟩, rfl⟩
      have hn : 0 < ‖w‖ := (Real.exp_pos _).trans_le h1
      have l1 := (Real.le_log_iff_exp_le hn).2 h1
      have l2 := (Real.log_le_iff_le_exp hn).2 h2
      exact ⟨w, w', rfl, norm_pos_iff.1 hn, abs_le.2 ⟨by linarith, by linarith⟩, hm, hd⟩
  rw [img]
  exact (hKc.image (hpt.comp continuous_fst)).isClosed

/-! ### The estimate -/

theorem log_close {v w : ℂ} (hv : v ≠ 0) (hvi : 0 ≤ v.im) (hwi : 0 ≤ w.im) {η : ℝ}
    (hη : η ≤ 1 / 2) (h : ‖w - v‖ ≤ η * ‖v‖) : ‖Complex.log w - Complex.log v‖ ≤ 3 / 2 * η := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set q := w / v with hq
  have h1 : ‖q - 1‖ ≤ η := by
    rw [hq, div_sub_one hv, norm_div, div_le_iff₀ hn]; exact h
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at h1; norm_num at h1; linarith
  have hw : w ≠ 0 := fun h0 => hq0 (by rw [hq, h0, zero_div])
  have h2 : ‖Complex.log q‖ ≤ 3 / 2 * η := by
    have := Complex.norm_log_one_add_half_le_self (z := q - 1) (h1.trans hη)
    rw [add_sub_cancel] at this
    exact this.trans (by linarith)
  have h3 : Complex.exp (Complex.log w - Complex.log v - Complex.log q) = 1 := by
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hw, Complex.exp_log hv,
      Complex.exp_log hq0, ← hq, div_self hq0]
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 h3
  have him : w.arg - v.arg - (Complex.log q).im = n * (2 * π) := by
    have := congrArg Complex.im hn'
    simpa [Complex.log_im] using this
  have hn0 : n = 0 := by
    have b1 := Complex.arg_nonneg_iff.2 hwi
    have b2 := Complex.arg_le_pi w
    have b3 := Complex.arg_nonneg_iff.2 hvi
    have b4 := Complex.arg_le_pi v
    have b5 := abs_le.1 ((Complex.abs_im_le_norm (Complex.log q)).trans h2)
    have pi3 := Real.pi_gt_three
    have c1 : (n : ℝ) < 1 := by
      by_contra hc
      have : (1 : ℝ) * (2 * π) ≤ n * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 hc) (by positivity)
      linarith [b5.1]
    have c2 : (-1 : ℝ) < n := by
      by_contra hc
      have : (n : ℝ) * (2 * π) ≤ (-1) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 hc) (by positivity)
      linarith [b5.2]
    have d1 : n < 1 := by exact_mod_cast c1
    have d2 : -1 < n := by exact_mod_cast c2
    omega
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn'
  rw [hn']; exact h2

theorem abs_log_sub_le {v w : ℂ} (hv : v ≠ 0) {ρ : ℝ} (hρ : ρ ≤ 1 / 16) (h : ‖w - v‖ ≤ ρ * ‖v‖) :
    w ≠ 0 ∧ 15 / 16 * ‖v‖ ≤ ‖w‖ ∧ |Real.log ‖w‖ - Real.log ‖v‖| ≤ 1 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : ‖w - v‖ ≤ 1 / 16 * ‖v‖ := h.trans (mul_le_mul_of_nonneg_right hρ hn.le)
  have lo := norm_le_norm_add_norm_sub w v
  have hi := norm_le_norm_add_norm_sub' w v
  have lo' : 15 / 16 * ‖v‖ ≤ ‖w‖ := by linarith
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) lo'
  refine ⟨norm_pos_iff.1 hw, lo', ?_⟩
  rw [← Real.log_div hw.ne' hn.ne']
  have r1 : 15 / 16 ≤ ‖w‖ / ‖v‖ := (le_div_iff₀ hn).2 lo'
  have r2 : ‖w‖ / ‖v‖ ≤ 17 / 16 := (div_le_iff₀ hn).2 (by linarith)
  have rp : 0 < ‖w‖ / ‖v‖ := div_pos hw hn
  have u := Real.log_le_sub_one_of_pos rp
  have l := Real.one_sub_inv_le_log_of_pos rp
  have inv : (‖w‖ / ‖v‖)⁻¹ ≤ (15 / 16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) r1
  rw [abs_le]
  rw [show (15 / 16 : ℝ)⁻¹ = 16 / 15 by norm_num] at inv
  constructor <;> linarith

/-- Two points close to one another cannot be near two far curves. -/
theorem apart {ρ Λ h R μ h1 h2 : ℝ} {c d : Curve} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16)
    (hρμ : ρ ≤ μ / 16) (hμ : 0 < μ) (hfar : Far μ h R c d) (hc : c.trace ⊆ closure half)
    (hd : d.trace ⊆ closure half) (r1 : |h1 - h| + Λ + 1 ≤ R) (r2 : |h2 - h| + Λ + 1 ≤ R)
    {q1 q2 : ℂ} (m1 : pt q1 ∈ Nb ρ Λ h1 c) (m2 : pt q2 ∈ Nb ρ Λ h2 d)
    (hq : ‖q2 - q1‖ ≤ ρ * ‖q1‖) : False := by
  obtain ⟨w, w', ew, hw, lw, mw, dw⟩ := m1
  obtain ⟨y, y', ey, hy, ly, my, dy⟩ := m2
  obtain rfl := pt_inj ew
  obtain rfl := pt_inj ey
  obtain ⟨hw', lo, lw'⟩ := abs_log_sub_le hw hρ dw
  obtain ⟨hy', -, ly'⟩ := abs_log_sub_le hy hρ dy
  have hn : 0 ≤ ‖q1‖ := norm_nonneg _
  have n2 : ‖q2‖ ≤ (1 + ρ) * ‖q1‖ := by
    have := norm_le_norm_add_norm_sub' q2 q1
    linarith
  have d2 : ‖y' - w'‖ ≤ 4 * ρ * ‖w'‖ := by
    have t : ‖y' - w'‖ ≤ ‖y' - q2‖ + ‖q2 - q1‖ + ‖q1 - w'‖ := by
      have e : y' - w' = (y' - q2) + (q2 - q1) + (q1 - w') := by ring
      rw [e]; exact norm_add₃_le
    rw [norm_sub_rev q1 w'] at t
    have a1 : ‖y' - q2‖ ≤ ρ * ((1 + ρ) * ‖q1‖) := dy.trans (mul_le_mul_of_nonneg_left n2 hρ0)
    have a2 : ρ * ((1 + ρ) * ‖q1‖) ≤ ρ * (17 / 16 * ‖q1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hn) hρ0
    have a3 : 4 * ρ * (15 / 16 * ‖q1‖) ≤ 4 * ρ * ‖w'‖ :=
      mul_le_mul_of_nonneg_left lo (by positivity)
    have a4 : 0 ≤ ρ * ‖q1‖ := mul_nonneg hρ0 hn
    linarith
  have vi := im_nonneg_of_mem hc mw
  have wi := im_nonneg_of_mem hd my
  have close := log_close hw' vi wi (η := 4 * ρ) (by linarith) d2
  have level : ∀ {a b : ℝ} {k : ℝ}, |a - b| ≤ 1 → |b - k| ≤ Λ → |k - h| + Λ + 1 ≤ R →
      |a - h| ≤ R := by
    intro a b k x1 x2 x3
    have t1 := abs_sub_le a b h
    have t2 := abs_sub_le b k h
    linarith
  have := hfar w' y' hw' hy' vi wi mw my (level lw' lw r1) (level ly' ly r2)
  rw [norm_sub_rev] at this
  linarith

/-! ### Sets which hug a curve -/

/-- After the dilation by `exp f` the set stays within the relative distance `ρ` of `c`, in the
levels within `Λ` of `h`. -/
def Hugs (ρ Λ f h : ℝ) (c : Curve) (S : Set Sph) : Prop :=
  ∀ z ∈ S, dilation (Real.exp f) z ∈ Nb ρ Λ h c

theorem Hugs.mono {ρ Λ f h : ℝ} {c : Curve} {S T : Set Sph} (H : Hugs ρ Λ f h c T) (hs : S ⊆ T) :
    Hugs ρ Λ f h c S := fun z hz => H z (hs hz)

theorem Hugs.closure {ρ Λ f h : ℝ} {c : Curve} {S : Set Sph} (H : Hugs ρ Λ f h c S) :
    Hugs ρ Λ f h c (closure S) := fun _ hz =>
  closure_minimal (t := dilation (Real.exp f) ⁻¹' Nb ρ Λ h c) H
    ((isClosed_Nb _ _ _ _).preimage (dil_cont f)) hz

theorem Hugs.frame {ρ Λ f h : ℝ} {c : Curve} {S : Set Sph} (H : Hugs ρ Λ f h c S) (g f' : ℝ)
    (e : f' + g = f) : Hugs ρ Λ f' h c (dilation (Real.exp g) '' S) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [dil_exp, e]; exact H z hz

/-- A set near the curve moved by `g` hugs the curve. -/
theorem hugs_of_near {ρ Λ g : ℝ} {c : Curve} {S : Set Sph}
    (hS : ∀ z ∈ S, z ≠ pt 0 ∧ z ≠ pole ∧ |level z| < Λ ∧ ∃ z' ∈ (moveHeight g c).trace,
      z' ≠ pt 0 ∧ z' ≠ pole ∧ ‖value z' - value z‖ < ρ * ‖value z‖) : Hugs ρ Λ g g c S := by
  intro z hz
  obtain ⟨h0, h1, h2, z', hz', -, h4, h5⟩ := hS z hz
  rw [move_trace] at hz'
  obtain ⟨p, hp, rfl⟩ := hz'
  induction z using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe w =>
    induction p using OnePoint.rec with
    | infty => exact absurd rfl h4
    | coe y =>
      have hw : w ≠ 0 := fun e => h0 (by rw [e]; rfl)
      refine ⟨(Real.exp g : ℂ) * w, y, rfl, mul_ne_zero (by simp) hw, ?_, hp, ?_⟩
      · rw [log_norm_exp_mul g hw, add_sub_cancel_left]; exact h2.le
      · have h6 : ‖(Real.exp (-g) : ℂ) * y - w‖ < ρ * ‖w‖ := h5
        have e : y - (Real.exp g : ℂ) * w =
            (Real.exp g : ℂ) * ((Real.exp (-g) : ℂ) * y - w) := by
          rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, Complex.ofReal_one, one_mul]
        have n : ‖(Real.exp g : ℂ)‖ = Real.exp g := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos g).le]
        rw [e, norm_mul, norm_mul, n, mul_left_comm]
        exact mul_le_mul_of_nonneg_left h6.le (Real.exp_pos g).le

/-- What is needed to tell two hugging sets apart. -/
structure Setting (ρ Λ h R μ : ℝ) (c d : Curve) : Prop where
  nonneg : 0 ≤ ρ
  small : ρ ≤ 1 / 16
  margin : ρ ≤ μ / 16
  pos : 0 < μ
  far : Far μ h R c d
  left : c.trace ⊆ closure half
  right : d.trace ⊆ closure half

theorem Setting.disjoint {ρ Λ h R μ f h1 h2 : ℝ} {c d : Curve} {A B : Set Sph}
    (K : Setting ρ Λ h R μ c d) (hA : Hugs ρ Λ f h1 c A) (hB : Hugs ρ Λ f h2 d B)
    (r1 : |h1 - h| + Λ + 1 ≤ R) (r2 : |h2 - h| + Λ + 1 ≤ R) : Disjoint A B := by
  rw [Set.disjoint_left]
  intro z za zb
  have m1 := hA z za
  have m2 := hB z zb
  obtain ⟨w, -, ew, -⟩ := id m1
  rw [ew] at m1 m2
  exact apart K.nonneg K.small K.margin K.pos K.far K.left K.right r1 r2 m1 m2
    (by rw [sub_self, norm_zero]; exact mul_nonneg K.nonneg (norm_nonneg _))

theorem Setting.separation {ρ Λ h R μ f h1 h2 b : ℝ} {c d x y : Curve}
    (K : Setting ρ Λ h R μ c d) (hA : Hugs ρ Λ f h1 c x.trace) (hB : Hugs ρ Λ f h2 d y.trace)
    (r1 : |h1 - h| + Λ + 1 ≤ R) (r2 : |h2 - h| + Λ + 1 ≤ R) :
    IGBlueprint.separation (inBand b x) (inBand b y) (ρ / 2) := by
  intro z hz w hw
  by_contra hlt
  rw [not_le] at hlt
  have m1 := hA _ hz.1.2
  have m2 := hB _ hw.1.2
  set q1 : ℂ := (Real.exp f : ℂ) * Complex.exp z with hq1
  set q2 : ℂ := (Real.exp f : ℂ) * Complex.exp w with hq2
  have e : q2 - q1 = q1 * (Complex.exp (w - z) - 1) := by
    have : Complex.exp w = Complex.exp z * Complex.exp (w - z) := by
      rw [← Complex.exp_add, add_sub_cancel]
    rw [hq1, hq2, this]; ring
  have hs : ‖w - z‖ < ρ / 2 := by rwa [norm_sub_rev]
  have hρ1 : ρ / 2 ≤ 1 := by linarith [K.small]
  have h2 : ‖Complex.exp (w - z) - 1‖ ≤ ρ := by
    have := Complex.norm_exp_sub_one_le (x := w - z) (hs.le.trans hρ1)
    linarith
  refine apart K.nonneg K.small K.margin K.pos K.far K.left K.right r1 r2
    (q1 := q1) (q2 := q2) m1 m2 ?_
  rw [e, norm_mul, mul_comm ρ]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-! ### The last patches and the boxes -/

/-- A set below the signed level `d` is away from the closure of the neighbourhood `near d`. -/
theorem disjoint_closure_near {e : End} {d : ℝ} {A B : Set Sph} (hA : A ⊆ e.near d)
    (hB : ∀ z ∈ B, ∃ w : ℂ, z = pt w ∧ w ≠ 0 ∧ e.sign * Real.log ‖w‖ < d) :
    Disjoint (closure A) B := by
  set W : Set ℂ := {w | w ≠ 0 ∧ e.sign * Real.log ‖w‖ < d} with hW
  have op : IsOpen W := by
    have cont : ContinuousOn (fun w : ℂ => e.sign * Real.log ‖w‖) {0}ᶜ :=
      continuousOn_const.mul (continuous_norm.continuousOn.log fun w hw => norm_ne_zero_iff.2 hw)
    exact cont.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio
  have op' : IsOpen (pt '' W) := OnePoint.isOpenEmbedding_coe.isOpenMap _ op
  have dis : Disjoint A (pt '' W) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨w, ⟨hw, hl⟩, rfl⟩
    have h := hA hz
    have hp : pt w ≠ pt 0 := fun h => hw (pt_inj h)
    cases e with
    | bottom =>
      have h' : low (-d) (pt w) := h
      rcases h' with h' | ⟨-, h'⟩
      · exact hp h'
      · have h'' : Real.log ‖w‖ < -d := h'
        simp only [End.sign] at hl
        linarith
    | top =>
      have ex : End.top.turn (pt w) = pt (-w⁻¹) := by
        show dilation (-1) (invert (pt w)) = _
        have : invert (pt w) = pt w⁻¹ := ite_eq_right hw
        rw [this]
        show pt ((((-1 : ℝ)) : ℂ) * w⁻¹) = _
        simp
      have h' : low (-d) (End.top.turn (pt w)) := h
      rw [ex] at h'
      rcases h' with h' | ⟨-, h'⟩
      · exact inv_ne_zero hw (neg_eq_zero.1 (pt_inj h'))
      · have h'' : Real.log ‖-w⁻¹‖ < -d := h'
        rw [norm_neg, norm_inv, Real.log_inv] at h''
        simp only [End.sign] at hl
        linarith
  refine Disjoint.mono_right (fun z hz => ?_) (dis.closure_left op')
  obtain ⟨w, rfl, hw, hl⟩ := hB z hz
  exact ⟨w, ⟨hw, hl⟩, rfl⟩

theorem sign_sq (e : End) : e.sign * e.sign = 1 := by cases e <;> norm_num [End.sign]

/-- The signed levels of a moved box. -/
theorem box_levels {e : End} {r t : ℝ} {S : Set Sph} (hS : S ⊆ band 0 r) :
    ∀ z ∈ dilation (Real.exp (e.sign * t)) '' S, ∃ w : ℂ, z = pt w ∧ w ≠ 0 ∧
      e.sign * Real.log ‖w‖ ≤ r + t := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2⟩ := hS hp
  induction p using OnePoint.rec with
  | infty => exact absurd (Or.inl rfl) h1
  | coe w =>
    have hw : w ≠ 0 := fun e => h2 (Or.inl (by rw [e]; rfl))
    have a1 : ¬ (0 + r < Real.log ‖w‖) := fun h =>
      h1 (Or.inr ⟨fun e => hw (pt_inj e), h⟩)
    have a2 : ¬ (Real.log ‖w‖ < 0 - r) := fun h =>
      h2 (Or.inr ⟨OnePoint.coe_ne_infty w, h⟩)
    refine ⟨_, rfl, mul_ne_zero (by simp) hw, ?_⟩
    rw [log_norm_exp_mul _ hw, mul_add, ← mul_assoc, sign_sq, one_mul, add_comm]
    have : e.sign * Real.log ‖w‖ ≤ r := by
      cases e <;> simp only [End.sign] <;> linarith
    linarith

end IGBlueprint.Lib.N11_4Apart

end
