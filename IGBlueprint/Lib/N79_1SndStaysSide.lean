import IGBlueprint.Lib.N79_1SndStaysLifts

/-!
# Line 2 stays in the closure of the image

The points between the two lines and on the right of the cut through the new force point are read in the new region.
Suppose one of them is not.  The image of the inner edge of the new strip is then homotopic, away from the point, to the
image of the outer edge, so it winds as a vertical line on its right.  It also winds as the cut, since its lower half and
the lower arm lie on one side of a proper line which misses the point, and likewise the upper halves.  Far on the right
the cut winds the other way.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Stays

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open InteractingSLE.Foundations.Schoenflies InteractingSLE.Foundations.ThetaCurve
open scoped Real Classical
open IGBlueprint.Root79Pass

/-! ### Logarithms which vanish at both ends -/

def NullLog (q : ℝ → ℂ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t, Complex.exp (L t) = q t) ∧ Tendsto L (cocompact ℝ) (𝓝 0)

theorem NullLog.mul {p q : ℝ → ℂ} (hp : NullLog p) (hq : NullLog q) : NullLog fun t => p t * q t := by
  obtain ⟨a, ac, ae, al⟩ := hp
  obtain ⟨b, bc, be, bl⟩ := hq
  exact ⟨fun t => a t + b t, ac.add bc, fun t => by rw [Complex.exp_add, ae, be], by simpa using al.add bl⟩

theorem NullLog.div {p q : ℝ → ℂ} (hp : NullLog p) (hq : NullLog q) : NullLog fun t => p t / q t := by
  obtain ⟨a, ac, ae, al⟩ := hp
  obtain ⟨b, bc, be, bl⟩ := hq
  exact ⟨fun t => a t - b t, ac.sub bc, fun t => by rw [Complex.exp_sub, ae, be], by simpa using al.sub bl⟩

theorem nullLog_near {q : ℝ → ℂ} (qc : Continuous q) (h : ∀ t, ‖q t - 1‖ < 1) (l : Tendsto q (cocompact ℝ) (𝓝 1)) :
    NullLog q := by
  have sp : ∀ t, q t ∈ slitPlane := fun t => by
    refine Or.inl ?_
    have h1 := (Complex.abs_re_le_norm (q t - 1)).trans_lt (h t)
    rw [sub_re, one_re, abs_lt] at h1
    linarith [h1.1]
  refine ⟨fun t => Complex.log (q t), qc.clog sp, fun t => Complex.exp_log (slitPlane_ne_zero (sp t)), ?_⟩
  have := (continuousAt_clog one_mem_slitPlane).tendsto.comp l
  rwa [Complex.log_one] at this

theorem nullLog_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {H : X → ℝ → ℂ}
    (hc : Continuous fun p : X × ℝ => H p.1 p.2) (h0 : ∀ x t, H x t ≠ 0)
    (hu : ∀ x, Tendsto (fun p : X × ℝ => H p.1 p.2) (𝓝 x ×ˢ cocompact ℝ) (𝓝 1)) (x y : X) :
    NullLog (H x) ↔ NullLog (H y) := by
  have cont : ∀ x, Continuous (H x) := fun x => hc.comp (continuous_const.prodMk continuous_id)
  have lim : ∀ x, Tendsto (H x) (cocompact ℝ) (𝓝 1) := fun x =>
    (hu x).comp ((tendsto_const_pure.mono_right (pure_le_nhds x)).prodMk tendsto_id)
  have loc : ∀ a, ∀ᶠ y in 𝓝 a, (NullLog (H y) ↔ NullLog (H a)) := by
    intro a
    have tl : Tendsto (fun p : X × ℝ => H p.1 p.2 / H a p.2) (𝓝 a ×ˢ cocompact ℝ) (𝓝 1) := by
      have h2 : Tendsto (fun p : X × ℝ => H a p.2) (𝓝 a ×ˢ cocompact ℝ) (𝓝 1) := (lim a).comp tendsto_snd
      have h3 := (hu a).div h2 one_ne_zero
      rwa [div_one] at h3
    have far : ∀ᶠ p in 𝓝 a ×ˢ cocompact ℝ, ‖H p.1 p.2 / H a p.2 - 1‖ < 1 := by
      have := Metric.tendsto_nhds.1 tl 1 one_pos
      simpa only [dist_eq_norm] using this
    obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.1 far
    obtain ⟨K, Kc, Ks⟩ := mem_cocompact.1 hQ
    have near : ∀ᶠ y in 𝓝 a, ∀ t ∈ K, ‖H y t / H a t - 1‖ < 1 := by
      refine Kc.eventually_forall_of_forall_eventually fun t _ => ?_
      have cq : ContinuousAt (fun p : X × ℝ => H p.1 p.2 / H a p.2) (a, t) :=
        hc.continuousAt.div ((cont a).comp continuous_snd).continuousAt (h0 a t)
      have := Metric.tendsto_nhds.1 cq 1 one_pos
      simpa only [dist_eq_norm, div_self (h0 a t)] using this
    filter_upwards [hP, near] with y y1 y2
    have q : NullLog fun t => H y t / H a t := by
      refine nullLog_near ((cont y).div (cont a) (h0 a)) (fun t => ?_) ?_
      · by_cases ht : t ∈ K
        · exact y2 t ht
        · exact h y1 (Ks ht)
      · have h3 := (lim y).div (lim a) one_ne_zero
        rwa [div_one] at h3
    constructor
    · intro hy
      have := hy.div q
      have e : (fun t => H y t / (H y t / H a t)) = H a := by
        funext t; rw [div_div_cancel₀ (h0 y t)]
      rwa [e] at this
    · intro ha
      have := q.mul ha
      have e : (fun t => H y t / H a t * H a t) = H y := by
        funext t; rw [div_mul_cancel₀ _ (h0 a t)]
      rwa [e] at this
  have : IsLocallyConstant fun x => NullLog (H x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun a => (loc a).mono fun y h => propext h
  exact Iff.of_eq (this.apply_eq_of_preconnectedSpace x y)

/-! ### Directions -/

def dir (w : ℂ) : ℂ := w / (‖w‖ : ℂ)

theorem dir_ne {w : ℂ} (h : w ≠ 0) : dir w ≠ 0 := div_ne_zero h (by simpa using h)

theorem dir_contAt {α : Type*} [TopologicalSpace α] {f : α → ℂ} {a : α} (fc : ContinuousAt f a) (h : f a ≠ 0) :
    ContinuousAt (fun x => dir (f x)) a :=
  fc.div (Complex.continuous_ofReal.continuousAt.comp fc.norm) (by simpa using h)

theorem dir_cont {α : Type*} [TopologicalSpace α] {f : α → ℂ} (fc : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous fun x => dir (f x) :=
  continuous_iff_continuousAt.2 fun x => dir_contAt fc.continuousAt (h x)

theorem dir_exp {w : ℂ} (h : w ≠ 0) : Complex.exp (w.arg * Complex.I) = dir w := by
  unfold dir
  rw [eq_div_iff (by simpa using h), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

theorem arg_dir {w : ℂ} (h : w ≠ 0) : (dir w).arg = w.arg := by
  have : dir w = ((‖w‖⁻¹ : ℝ) : ℂ) * w := by
    unfold dir; push_cast; ring
  rw [this, Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 h))]

theorem dir_neg (w : ℂ) : dir (-w) = -dir w := by
  unfold dir; rw [norm_neg, neg_div]

theorem dir_est {w : ℂ} (h : w.im < 0) : ‖dir w + Complex.I‖ ≤ 2 * |w.re| / |w.im| := by
  have w0 : w ≠ 0 := fun e => by rw [e] at h; simp at h
  have n0 : 0 < ‖w‖ := norm_pos_iff.2 w0
  have i0 : 0 < |w.im| := abs_pos.2 h.ne
  have le1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have le2 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  have e : dir w + Complex.I = (w + (‖w‖ : ℂ) * Complex.I) / (‖w‖ : ℂ) := by
    unfold dir
    have : (‖w‖ : ℂ) ≠ 0 := by simpa using w0
    field_simp
  have top : ‖w + (‖w‖ : ℂ) * Complex.I‖ ≤ 2 * |w.re| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have r : (w + (‖w‖ : ℂ) * Complex.I).re = w.re := by simp
    have i : (w + (‖w‖ : ℂ) * Complex.I).im = w.im + ‖w‖ := by simp
    have ai : |w.im| = -w.im := abs_of_neg h
    rw [r, i, abs_of_nonneg (by linarith : 0 ≤ w.im + ‖w‖)]
    linarith
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos n0]
  exact div_le_div₀ (by positivity) top i0 le1

theorem dir_bot {α : Type*} {F : Filter α} {w : α → ℂ} (C : ℝ) (hr : ∀ᶠ p in F, |(w p).re| ≤ C)
    (hi : Tendsto (fun p => (w p).im) F atBot) : Tendsto (fun p => dir (w p)) F (𝓝 (-Complex.I)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (g := fun p => 2 * C * (-(w p).im)⁻¹) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
  · filter_upwards [hr, hi.eventually_lt_atBot 0] with p h1 h2
    rw [sub_neg_eq_add]
    refine (dir_est h2).trans ?_
    rw [abs_of_neg h2, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (by linarith))
  · have := ((tendsto_neg_atBot_atTop.comp hi).inv_tendsto_atTop).const_mul (2 * C)
    rw [mul_zero] at this
    exact this

theorem dir_top {α : Type*} {F : Filter α} {w : α → ℂ} (C : ℝ) (hr : ∀ᶠ p in F, |(w p).re| ≤ C)
    (hi : Tendsto (fun p => (w p).im) F atTop) : Tendsto (fun p => dir (w p)) F (𝓝 Complex.I) := by
  have h := dir_bot (w := fun p => -w p) (F := F) C (by simpa using hr)
    (by simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp hi)
  have := h.neg
  simpa [dir_neg] using this

/-- A line which runs from far below to far above in a bounded strip. -/
structure Vert (c : ℝ → ℂ) : Prop where
  cont : Continuous c
  bdd : ∃ C : ℝ, ∀ t, |(c t).re| ≤ C
  bot : Tendsto (fun t => (c t).im) atBot atBot
  top : Tendsto (fun t => (c t).im) atTop atTop

theorem vert_bot {X : Type*} [TopologicalSpace X] {c : ℝ → ℂ} (hc : Vert c) {f : X → ℂ} (fc : Continuous f) (x : X) :
    Tendsto (fun p : X × ℝ => dir (c p.2 - f p.1)) (𝓝 x ×ˢ atBot) (𝓝 (-Complex.I)) := by
  obtain ⟨C, hC⟩ := hc.bdd
  have ff : Tendsto (fun p : X × ℝ => f p.1) (𝓝 x ×ˢ atBot) (𝓝 (f x)) := (fc.tendsto x).comp tendsto_fst
  refine dir_bot (C + (|(f x).re| + 1)) ?_ ?_
  · have : Tendsto (fun p : X × ℝ => |(f p.1).re|) (𝓝 x ×ˢ atBot) (𝓝 |(f x).re|) :=
      ((Complex.continuous_re.tendsto _).comp ff).abs
    filter_upwards [this.eventually_le_const (lt_add_one _)] with p hp
    rw [sub_re]
    exact (abs_sub _ _).trans (add_le_add (hC _) hp)
  · have h1 : Tendsto (fun p : X × ℝ => (c p.2).im) (𝓝 x ×ˢ atBot) atBot := hc.bot.comp tendsto_snd
    have h2 := h1.atBot_add ((Complex.continuous_im.tendsto _).comp ff).neg
    exact h2.congr fun p => by rw [sub_im, sub_eq_add_neg]; rfl

theorem vert_top {X : Type*} [TopologicalSpace X] {c : ℝ → ℂ} (hc : Vert c) {f : X → ℂ} (fc : Continuous f) (x : X) :
    Tendsto (fun p : X × ℝ => dir (c p.2 - f p.1)) (𝓝 x ×ˢ atTop) (𝓝 Complex.I) := by
  obtain ⟨C, hC⟩ := hc.bdd
  have ff : Tendsto (fun p : X × ℝ => f p.1) (𝓝 x ×ˢ atTop) (𝓝 (f x)) := (fc.tendsto x).comp tendsto_fst
  refine dir_top (C + (|(f x).re| + 1)) ?_ ?_
  · have : Tendsto (fun p : X × ℝ => |(f p.1).re|) (𝓝 x ×ˢ atTop) (𝓝 |(f x).re|) :=
      ((Complex.continuous_re.tendsto _).comp ff).abs
    filter_upwards [this.eventually_le_const (lt_add_one _)] with p hp
    rw [sub_re]
    exact (abs_sub _ _).trans (add_le_add (hC _) hp)
  · have h1 : Tendsto (fun p : X × ℝ => (c p.2).im) (𝓝 x ×ˢ atTop) atTop := hc.top.comp tendsto_snd
    have h2 := h1.atTop_add ((Complex.continuous_im.tendsto _).comp ff).neg
    exact h2.congr fun p => by rw [sub_im, sub_eq_add_neg]; rfl

theorem unit_div {α : Type*} {F : Filter α} {p q : α → ℂ} {a : ℂ} (ha : a ≠ 0) (hp : Tendsto p F (𝓝 a))
    (hq : Tendsto q F (𝓝 a)) : Tendsto (fun x => p x / q x) F (𝓝 1) := by
  have := hp.div hq ha
  rwa [div_self ha] at this

/-! ### A proper line bent at its left end -/

def bend (L : ℝ → ℂ) (s F : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 0 then ((min (t + 1) 0 : ℝ) : ℂ) + ((s + min (-t) 1 * (F - s) : ℝ) : ℂ) * Complex.I else L t

/-- `L` starts horizontally at height `s` and does not meet the base between `s` and `F` afterwards. -/
structure Bent (L : ℝ → ℂ) (s F : ℝ) : Prop where
  line : ProperLine L
  left : ∀ t ≤ (0 : ℝ), L t = t + s * Complex.I
  up : s < F
  right : ∀ t, 0 < t → 0 ≤ (L t).re ∧ ((L t).re = 0 → (L t).im ∉ Icc s F)

namespace Bent
variable {L : ℝ → ℂ} {s F : ℝ}

theorem le0 (t : ℝ) (ht : t ≤ 0) : (bend L s F t).re = min (t + 1) 0 ∧ (bend L s F t).im = s + min (-t) 1 * (F - s) := by
  unfold bend; rw [if_pos ht]; simp

theorem gt0 (t : ℝ) (ht : 0 < t) : bend L s F t = L t := if_neg (not_le.2 ht)

theorem cut_im (h : Bent L s F) (t : ℝ) (ht : t ≤ 0) : (bend L s F t).im ∈ Icc s F := by
  rw [(le0 t ht).2]
  have m0 : 0 ≤ min (-t) 1 := le_min (by linarith) zero_le_one
  have m1 : min (-t) 1 ≤ 1 := min_le_right _ _
  have := h.up
  constructor <;> nlinarith

theorem at0 (h : Bent L s F) : bend L s F 0 = L 0 := by
  rw [h.left 0 le_rfl]
  apply Complex.ext <;> simp [bend]

theorem corner : bend L s F (-1) = (F : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [bend]

theorem proper (h : Bent L s F) : ProperLine (bend L s F) := by
  have sF := h.up
  have cutre : ∀ t ≤ (0 : ℝ), (bend L s F t).re ≤ 0 := fun t ht => by rw [(le0 t ht).1]; exact min_le_right _ _
  have far : ∀ t ≤ (-1 : ℝ), (bend L s F t).re = t + 1 ∧ (bend L s F t).im = F := by
    intro t ht
    have t0 : t ≤ 0 := by linarith
    rw [(le0 t t0).1, (le0 t t0).2, min_eq_left (by linarith : t + 1 ≤ 0), min_eq_right (by linarith : (1 : ℝ) ≤ -t)]
    exact ⟨rfl, by ring⟩
  have mid : ∀ t ∈ Icc (-1 : ℝ) 0, (bend L s F t).re = 0 ∧ (bend L s F t).im = s + -t * (F - s) := by
    intro t ht
    rw [(le0 t ht.2).1, (le0 t ht.2).2, min_eq_right (by linarith [ht.1] : (0 : ℝ) ≤ t + 1),
      min_eq_left (by linarith [ht.1] : -t ≤ 1)]
    exact ⟨rfl, rfl⟩
  have kind : ∀ t, (t < -1 ∧ (bend L s F t).re < 0) ∨ (t ∈ Icc (-1 : ℝ) 0 ∧ (bend L s F t).re = 0) ∨
      (0 < t ∧ bend L s F t = L t ∧ 0 ≤ (bend L s F t).re) := by
    intro t
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl ⟨h1, by rw [(far t h1.le).1]; linarith⟩
    rcases le_or_gt t 0 with h2 | h2
    · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, (mid t ⟨h1, h2⟩).1⟩)
    · exact Or.inr (Or.inr ⟨h2, gt0 t h2, by rw [gt0 t h2]; exact (h.right t h2).1⟩)
  have mixed : ∀ a ∈ Icc (-1 : ℝ) 0, ∀ b, 0 < b → bend L s F a ≠ L b := by
    intro a ha b hb e
    have r : (L b).re = 0 := by rw [← e]; exact (mid a ha).1
    exact (h.right b hb).2 r (e ▸ h.cut_im a ha.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bend
    refine Continuous.if_le (by fun_prop) h.line.cont continuous_id continuous_const fun t ht => ?_
    subst ht
    rw [h.left 0 le_rfl]
    apply Complex.ext <;> simp
  · intro a b e
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    rcases kind a with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
      rcases kind b with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · rw [(far a a1.le).1, (far b b1.le).1] at er; linarith
    · linarith
    · linarith
    · linarith
    · rw [(mid a a1).2, (mid b b1).2] at ei
      have : -a * (F - s) = -b * (F - s) := by linarith
      have := mul_right_cancel₀ (sub_ne_zero.2 sF.ne') this
      linarith
    · exact absurd (e.trans b2) (mixed a a1 b b1)
    · linarith
    · exact absurd (e.symm.trans a2) (mixed b b1 a a1)
    · rw [a2, b2] at e; exact h.line.inj e
  · refine Tendsto.congr' ?_ (tendsto_atBot_add_const_right _ 1 tendsto_id)
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
    exact ((far t ht).1).symm
  · refine h.line.hi.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    show (L t).re = (bend L s F t).re
    rw [gt0 t ht]

theorem low (h : Bent L s F) {w : ℂ} (wr : w.re < 0) (wi : w.im < F) : w ∈ downSet (bend L s F) := by
  refine h.proper.mem_downSet_of_ray fun u u0 ⟨t, e⟩ => ?_
  have er : (bend L s F t).re = w.re := by rw [e]; simp
  have ei : (bend L s F t).im = w.im - u := by rw [e]; simp
  rcases le_or_gt t 0 with ht | ht
  · rw [(le0 t ht).1] at er
    rw [(le0 t ht).2] at ei
    have : t + 1 < 0 := by
      by_contra hh
      rw [min_eq_right (not_lt.1 hh)] at er
      linarith
    rw [min_eq_right (by linarith : (1 : ℝ) ≤ -t)] at ei
    linarith
  · rw [gt0 t ht] at er
    linarith [(h.right t ht).1]

theorem high (h : Bent L s F) {w : ℂ} (wr : w.re < 0) (wi : F < w.im) : w ∈ upSet (bend L s F) := by
  refine h.proper.mem_upSet_of_ray fun u u0 ⟨t, e⟩ => ?_
  have er : (bend L s F t).re = w.re := by rw [e]; simp
  have ei : (bend L s F t).im = w.im + u := by rw [e]; simp
  rcases le_or_gt t 0 with ht | ht
  · have := (h.cut_im t ht).2
    linarith
  · rw [gt0 t ht] at er
    linarith [(h.right t ht).1]

theorem leftClose (w : ℂ) (wr : w.re = 0) (S : Set ℂ) (hS : ∀ d : ℝ, 0 < d → w - d ∈ S) : w ∈ closure S := by
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun d : ℝ => w - d) ?_
    (eventually_mem_nhdsWithin.mono fun d hd => hS d hd)
  have : Tendsto (fun d : ℝ => w - d) (𝓝 0) (𝓝 (w - ((0 : ℝ) : ℂ))) :=
    (continuous_const.sub Complex.continuous_ofReal).tendsto _
  rw [ofReal_zero, sub_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem base (h : Bent L s F) {w : ℂ} (wr : w.re = 0) (wi : w.im ≤ F) : w ∉ upSet (bend L s F) := by
  intro hw
  obtain ⟨hU, hD, hdis, hcov, -⟩ := h.proper.sides
  have off : w ∉ range (bend L s F) := by
    have : w ∈ upSet (bend L s F) ∪ downSet (bend L s F) := Or.inl hw
    rwa [hcov] at this
  have lt : w.im < F := by
    refine lt_of_le_of_ne wi fun e => off ⟨-1, ?_⟩
    rw [corner]
    apply Complex.ext <;> simp [wr, e]
  have : w ∈ closure (downSet (bend L s F)) :=
    leftClose w wr _ fun d d0 => h.low (by simp [wr, d0]) (by simpa using lt)
  exact Set.disjoint_left.1 hdis hw (mem_down h.proper this off)

theorem sub (h : Bent L s F) : upSet (bend L s F) ⊆ upSet L := by
  obtain ⟨hU, hD, hdis, hcov, upc, -, ⟨Y, hY⟩, -⟩ := h.proper.sides
  obtain ⟨hU', hD', hdis', hcov', -, -, ⟨Y', hY'⟩, -⟩ := h.line.sides
  have miss : upSet (bend L s F) ⊆ upSet L ∪ downSet L := by
    intro w hw
    rw [hcov']
    rintro ⟨t, e⟩
    have off : w ∈ (range (bend L s F))ᶜ := by rw [← hcov]; exact Or.inl hw
    rcases lt_trichotomy t 0 with ht | ht | ht
    · rw [h.left t ht.le] at e
      have : w ∈ downSet (bend L s F) := h.low (by rw [← e]; simpa using ht) (by rw [← e]; simpa using h.up)
      exact Set.disjoint_left.1 hdis hw this
    · exact off ⟨0, by rw [h.at0, ← ht, e]⟩
    · exact off ⟨t, by rw [gt0 t ht, e]⟩
  refine upc.subset_left_of_subset_union hU' hD' hdis' miss ⟨(max Y Y' : ℝ) * Complex.I, ?_, ?_⟩
  · exact hY _ (le_max_left _ _)
  · exact hY' _ (le_max_right _ _)

theorem near (h : Bent L s F) {y : ℝ} (y1 : s < y) (y2 : y ≤ F) :
    ∃ δ > 0, ∀ w ∈ ball ((y : ℂ) * Complex.I) δ, 0 < w.re → w ∈ upSet (bend L s F) := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := h.proper.sides
  obtain ⟨hU', hD', -, hcov', -⟩ := h.line.sides
  set S : Set ℂ := (fun v : ℝ => (v : ℂ) * Complex.I) '' Icc y F with hS
  have Sc : IsCompact S := isCompact_Icc.image (by fun_prop)
  have Sv : Convex ℝ S := by
    have := (convex_Icc y F).linear_image (Complex.ofRealLI.toLinearMap.smulRight Complex.I)
    simpa [S, Complex.real_smul] using this
  have op : IsOpen (range L)ᶜ := by rw [← hcov']; exact hU'.union hD'
  have SL : S ⊆ (range L)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨t, e⟩
    have er : (L t).re = 0 := by rw [e]; simp
    have ei : (L t).im = v := by rw [e]; simp
    rcases le_or_gt t 0 with ht | ht
    · rw [h.left t ht] at ei
      simp at ei
      linarith [hv.1]
    · exact (h.right t ht).2 er (ei ▸ ⟨by linarith [hv.1], hv.2⟩)
  obtain ⟨δ, δ0, hδ⟩ := Sc.exists_thickening_subset_open op SL
  have Th : Convex ℝ (thickening δ S) := Sv.thickening δ
  refine ⟨δ, δ0, fun w hw wr => ?_⟩
  set C1 : Set ℂ := thickening δ S ∩ {w | 0 < w.re} with hC1
  set p : ℂ := ((δ / 4 : ℝ) : ℂ) + ((F + δ / 4 : ℝ) : ℂ) * Complex.I with hp
  set q : ℂ := ((-(δ / 4) : ℝ) : ℂ) + ((F + δ / 4 : ℝ) : ℂ) * Complex.I with hq
  have FS : (F : ℂ) * Complex.I ∈ S := ⟨F, ⟨y2, le_rfl⟩, rfl⟩
  have close : ∀ a : ℝ, |a| = δ / 4 → (a : ℂ) + ((F + δ / 4 : ℝ) : ℂ) * Complex.I ∈ thickening δ S := by
    intro a ha
    refine mem_thickening_iff.2 ⟨_, FS, ?_⟩
    have e : (a : ℂ) + ((F + δ / 4 : ℝ) : ℂ) * Complex.I - (F : ℂ) * Complex.I = (a : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [dist_eq_norm, e]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have r : ((a : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I).re = a := by simp
    have i : ((a : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I).im = δ / 4 := by simp
    rw [r, i, ha, abs_of_pos (by linarith : 0 < δ / 4)]
    linarith
  have pT : p ∈ thickening δ S := close _ (abs_of_pos (by linarith))
  have qT : q ∈ thickening δ S := close _ (by rw [abs_neg, abs_of_pos (by linarith : 0 < δ / 4)])
  have p1 : p ∈ C1 := ⟨pT, by show 0 < p.re; simp [p]; linarith⟩
  set C : Set ℂ := C1 ∪ segment ℝ p q with hC
  have Cc : IsPreconnected C :=
    IsPreconnected.union p p1 (left_mem_segment ℝ p q)
      (Th.inter (convex_halfSpace_re_gt 0)).isPreconnected (convex_segment p q).isPreconnected
  have segim : ∀ v ∈ segment ℝ p q, v.im = F + δ / 4 := by
    have : segment ℝ p q ⊆ {v : ℂ | v.im = F + δ / 4} :=
      (convex_hyperplane Complex.imLm.isLinear _).segment_subset (by simp [p]) (by simp [q])
    exact fun v hv => this hv
  have Coff : C ⊆ (range (bend L s F))ᶜ := by
    rintro v hv ⟨t, e⟩
    have vT : v ∈ thickening δ S := hv.elim (·.1) (fun hv => Th.segment_subset pT qT hv)
    rcases le_or_gt t 0 with ht | ht
    · rcases hv with hv | hv
      · have : (bend L s F t).re ≤ 0 := by rw [(le0 t ht).1]; exact min_le_right _ _
        rw [e] at this
        exact absurd hv.2 (not_lt.2 this)
      · have := (h.cut_im t ht).2
        rw [e, segim v hv] at this
        linarith
    · rw [gt0 t ht] at e
      exact hδ vT ⟨t, e⟩
  have CU : C ⊆ upSet (bend L s F) := by
    refine Cc.subset_left_of_subset_union hU hD hdis (fun v hv => by rw [hcov]; exact Coff hv)
      ⟨q, Or.inr (right_mem_segment ℝ p q), h.high (by simp [q]; linarith) (by simp [q]; linarith)⟩
  refine CU (Or.inl ⟨mem_thickening_iff.2 ⟨_, ⟨y, ⟨le_rfl, y2⟩, rfl⟩, hw⟩, wr⟩)

theorem into (h : Bent L s F) {z : ℂ} (zr : 0 < z.re) (hz : z ∈ upSet L) : z ∈ upSet (bend L s F) := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := h.proper.sides
  obtain ⟨hU', hD', hdis', hcov', upc, -, ⟨Y, hY⟩, -⟩ := h.line.sides
  have offL : ∀ w ∈ upSet L, w ∉ range L := fun w hw => by
    have : w ∈ upSet L ∪ downSet L := Or.inl hw
    rwa [hcov'] at this
  have offb : ∀ w ∈ upSet L, 0 < w.re → w ∉ range (bend L s F) := by
    rintro w hw wr ⟨t, e⟩
    rcases le_or_gt t 0 with ht | ht
    · have : (bend L s F t).re ≤ 0 := by rw [(le0 t ht).1]; exact min_le_right _ _
      rw [e] at this
      linarith
    · rw [gt0 t ht] at e
      exact offL w hw ⟨t, e⟩
  by_contra zn
  have zd : z ∈ downSet (bend L s F) := by
    have : z ∈ upSet (bend L s F) ∪ downSet (bend L s F) := by rw [hcov]; exact offb z hz zr
    exact this.resolve_left zn
  set A : Set ℂ := upSet L ∩ {w | 0 < w.re} ∩ downSet (bend L s F) with hA
  have Ao : IsOpen A := (hU'.inter (isOpen_lt continuous_const Complex.continuous_re)).inter hD
  have cov : upSet L ⊆ A ∪ (closure A)ᶜ := by
    intro w hw
    by_cases wc : w ∈ closure A
    swap
    · exact Or.inr wc
    refine Or.inl ?_
    have wre : 0 ≤ w.re :=
      closure_minimal (t := {w : ℂ | 0 ≤ w.re}) (fun v hv => le_of_lt (show 0 < v.re from hv.1.2))
        (isClosed_le continuous_const Complex.continuous_re) wc
    have wd : w ∈ closure (downSet (bend L s F)) := closure_mono (show A ⊆ downSet (bend L s F) from fun v hv => hv.2) wc
    rcases wre.lt_or_eq with wp | w0
    · exact ⟨⟨hw, wp⟩, mem_down h.proper wd (offb w hw wp)⟩
    exfalso
    have wr : w.re = 0 := w0.symm
    have ne : w.im ≠ s := fun e => offL w hw ⟨0, by
      rw [h.left 0 le_rfl]; apply Complex.ext <;> simp [wr, e]⟩
    rcases ne.lt_or_gt with lt | gt
    · have : w ∈ closure (downSet L) := by
        refine leftClose w wr _ fun d d0 => h.line.mem_downSet_of_ray fun u u0 ⟨t, e⟩ => ?_
        have er : (L t).re = -d := by rw [e]; simp [wr]
        have ei : (L t).im = w.im - u := by rw [e]; simp
        rcases le_or_gt t 0 with ht | ht
        · rw [h.left t ht] at ei
          simp at ei
          linarith
        · linarith [(h.right t ht).1]
      exact Set.disjoint_left.1 hdis' hw (mem_down h.line this (offL w hw))
    rcases le_or_gt w.im F with le | gtF
    · obtain ⟨δ, δ0, hδ⟩ := h.near gt le
      have e : ((w.im : ℝ) : ℂ) * Complex.I = w := by apply Complex.ext <;> simp [wr]
      obtain ⟨v, v1, v2⟩ := mem_closure_iff.1 wc _ isOpen_ball (mem_ball_self (x := w) δ0)
      have := hδ v (by rw [e]; exact v1) v2.1.2
      exact Set.disjoint_left.1 hdis this v2.2
    · have off : w ∉ range (bend L s F) := by
        rintro ⟨t, e⟩
        rcases le_or_gt t 0 with ht | ht
        · have := (h.cut_im t ht).2
          rw [e] at this
          linarith
        · rw [gt0 t ht] at e
          exact offL w hw ⟨t, e⟩
      have : w ∈ closure (upSet (bend L s F)) :=
        leftClose w wr _ fun d d0 => h.high (by simp [wr, d0]) (by simpa using gtF)
      have wu := mem_up h.proper this off
      obtain ⟨v, v1, v2⟩ := mem_closure_iff.1 wd _ hU wu
      exact Set.disjoint_left.1 hdis v1 v2
  have dis : Disjoint A (closure A)ᶜ := Set.disjoint_left.2 fun v hv hv' => hv' (subset_closure hv)
  have all : upSet L ⊆ A :=
    upc.subset_left_of_subset_union Ao isClosed_closure.isOpen_compl dis cov ⟨z, hz, ⟨hz, zr⟩, zd⟩
  have := (all (hY ((Y : ℂ) * Complex.I |>.im) (by simp))).1.2
  simp at this

end Bent

/-! ### Mirroring -/

theorem mirror_up (f : ℝ → ℂ) {z : ℂ} (h : z ∈ upSet (fun t => (starRingEnd ℂ) (f t))) :
    (starRingEnd ℂ) z ∈ downSet f := by
  refine (tendsto_neg_atBot_atTop.eventually h).mono fun y hy => ?_
  have h0 := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
  refine (isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h0, by simp⟩ ?_ ⟨z, hy, rfl⟩
  rintro _ ⟨v, hv, rfl⟩ ⟨t, e⟩
  exact connectedComponentIn_subset _ _ hv ⟨t, by show (starRingEnd ℂ) (f t) = v; rw [e]; simp⟩

theorem mirror_down (f : ℝ → ℂ) {z : ℂ} (h : z ∈ downSet (fun t => (starRingEnd ℂ) (f t))) :
    (starRingEnd ℂ) z ∈ upSet f := by
  refine (tendsto_neg_atTop_atBot.eventually h).mono fun y hy => ?_
  have h0 := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
  refine (isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h0, by simp⟩ ?_ ⟨z, hy, rfl⟩
  rintro _ ⟨v, hv, rfl⟩ ⟨t, e⟩
  exact connectedComponentIn_subset _ _ hv ⟨t, by show (starRingEnd ℂ) (f t) = v; rw [e]; simp⟩

theorem mirror_proper {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine fun t => (starRingEnd ℂ) (f t) := by
  refine ⟨Complex.continuous_conj.comp hf.cont, fun a b e => hf.inj ((starRingEnd ℂ).injective e), ?_, ?_⟩
  · simpa [Function.comp_def] using hf.lo
  · simpa [Function.comp_def] using hf.hi

/-! ### Two helpers -/

theorem bdd_left (f : ℝ → ℝ) (fc : Continuous f) (h : Tendsto f atBot atBot) : ∃ B, ∀ t ≤ (0 : ℝ), f t ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 (h.eventually_le_atBot 0)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := N) (b := 0)).image fc).bddAbove
  refine ⟨max B 0, fun t ht => ?_⟩
  rcases le_total t N with h' | h'
  · exact (hN t h').trans (le_max_right _ _)
  · exact (hB ⟨t, ⟨h', ht⟩, rfl⟩).trans (le_max_left _ _)

/-- One half of the comparison of two paths, carried from a far point. -/
theorem half_null {p q : ℝ → ℂ} (pc : Continuous p) (qc : Continuous q) {K : Set ℂ} (Kc : IsPreconnected K)
    {cl : ℝ → ℝ} (clc : Continuous cl) {l l' : Filter ℝ} (ll : cocompact ℝ = l ⊔ l') (hl : ∀ᶠ t in l, cl t = t)
    (hl' : ∀ᶠ t in l', cl t = 0) (pq : p 0 = q 0) (pK : ∀ w ∈ K, ∀ t, p (cl t) - w ≠ 0)
    (qK : ∀ w ∈ K, ∀ t, q (cl t) - w ≠ 0) {e : ℂ} (e0 : e.im ≠ 0)
    (pl : ∀ w : K, Tendsto (fun x : K × ℝ => dir (p x.2 - (x.1 : ℂ))) (𝓝 w ×ˢ l) (𝓝 e))
    (ql : ∀ w : K, Tendsto (fun x : K × ℝ => dir (q x.2 - (x.1 : ℂ))) (𝓝 w ×ˢ l) (𝓝 e))
    {w0 : ℂ} (hw0 : w0 ∈ K) (pim : ∀ t, (p (cl t) - w0).im ≠ 0) (qim : ∀ t, (q (cl t) - w0).im ≠ 0)
    (z : ℂ) (hz : z ∈ K) : NullLog fun t => dir (p (cl t) - z) / dir (q (cl t) - z) := by
  have ee : e ≠ 0 := fun h => e0 (by rw [h]; rfl)
  have E : PreconnectedSpace K := Subtype.preconnectedSpace Kc
  have pc' : Continuous fun x : K × ℝ => p (cl x.2) - (x.1 : ℂ) :=
    (pc.comp (clc.comp continuous_snd)).sub (continuous_subtype_val.comp continuous_fst)
  have qc' : Continuous fun x : K × ℝ => q (cl x.2) - (x.1 : ℂ) :=
    (qc.comp (clc.comp continuous_snd)).sub (continuous_subtype_val.comp continuous_fst)
  have key := nullLog_const (H := fun (w : K) t => dir (p (cl t) - (w : ℂ)) / dir (q (cl t) - (w : ℂ)))
    ((dir_cont pc' fun x => pK _ x.1.2 _).div (dir_cont qc' fun x => qK _ x.1.2 _) fun x => dir_ne (qK _ x.1.2 _))
    (fun w t => div_ne_zero (dir_ne (pK _ w.2 _)) (dir_ne (qK _ w.2 _))) (fun w => by
      rw [ll, prod_sup, tendsto_sup]
      constructor
      · refine (unit_div ee (pl w) (ql w)).congr' ?_
        filter_upwards [tendsto_snd.eventually hl] with x hx
        rw [hx]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_snd.eventually hl'] with x hx
        rw [hx, pq]
        have h := qK _ x.1.2 x.2
        rw [hx] at h
        exact (div_self (dir_ne h)).symm)
    ⟨w0, hw0⟩ ⟨z, hz⟩
  refine key.1 ?_
  refine ⟨fun t => (((p (cl t) - w0).arg - (q (cl t) - w0).arg : ℝ) : ℂ) * Complex.I, ?_, fun t => ?_, ?_⟩
  · have h : ∀ r : ℝ → ℂ, Continuous r → (∀ t, (r (cl t) - w0).im ≠ 0) → Continuous fun t => (r (cl t) - w0).arg :=
      fun r rc ri => continuous_iff_continuousAt.2 fun t =>
        (Complex.continuousAt_arg (Or.inr (ri t))).comp (f := fun t => r (cl t) - w0)
          ((rc.comp clc).sub continuous_const).continuousAt
    exact (Complex.continuous_ofReal.comp ((h p pc pim).sub (h q qc qim))).mul continuous_const
  · have a : p (cl t) - w0 ≠ 0 := pK _ hw0 t
    have b : q (cl t) - w0 ≠ 0 := qK _ hw0 t
    show Complex.exp _ = dir (p (cl t) - w0) / dir (q (cl t) - w0)
    rw [← dir_exp a, ← dir_exp b, ← Complex.exp_sub]
    congr 1; push_cast; ring
  · rw [ll, tendsto_sup]
    constructor
    · have h : ∀ r : ℝ → ℂ, (∀ t, r (cl t) - w0 ≠ 0) →
          (∀ w : K, Tendsto (fun x : K × ℝ => dir (r x.2 - (x.1 : ℂ))) (𝓝 w ×ˢ l) (𝓝 e)) →
            Tendsto (fun t => (r (cl t) - w0).arg) l (𝓝 e.arg) := by
        intro r r0 rl
        have h1 : Tendsto (fun t => dir (r t - w0)) l (𝓝 e) :=
          (rl ⟨w0, hw0⟩).comp ((tendsto_const_pure.mono_right (pure_le_nhds (⟨w0, hw0⟩ : K))).prodMk tendsto_id)
        refine ((Complex.continuousAt_arg (Or.inr e0)).tendsto.comp h1).congr' ?_
        filter_upwards [hl] with t ht
        have n := r0 t
        rw [ht] at n
        show (dir (r t - w0)).arg = (r (cl t) - w0).arg
        rw [arg_dir n, ht]
      have := (Complex.continuous_ofReal.tendsto _).comp ((h p (pK _ hw0) pl).sub (h q (qK _ hw0) ql))
      have := this.mul_const Complex.I
      rw [sub_self, ofReal_zero, zero_mul] at this
      exact this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hl'] with t ht
      rw [ht, pq, sub_self, ofReal_zero, zero_mul]

/-- Two paths which point to opposite half planes and turn opposite ways have no common logarithm. -/
theorem opposite {A B : ℝ → ℂ} (Ac : Continuous A) (Bc : Continuous B) (Ar : ∀ t, 0 < (A t).re) (Br : ∀ t, 0 < (B t).re)
    (A1 : Tendsto (fun t => dir (A t)) atBot (𝓝 (-Complex.I))) (A2 : Tendsto (fun t => dir (A t)) atTop (𝓝 Complex.I))
    (B1 : Tendsto (fun t => dir (B t)) atBot (𝓝 Complex.I)) (B2 : Tendsto (fun t => dir (B t)) atTop (𝓝 (-Complex.I)))
    (h : NullLog fun t => dir (A t) / -dir (B t)) : False := by
  obtain ⟨L, Lc, Le, Ll⟩ := h
  have A0 : ∀ t, A t ≠ 0 := fun t e => by have := Ar t; rw [e] at this; simp at this
  have B0 : ∀ t, B t ≠ 0 := fun t e => by have := Br t; rw [e] at this; simp at this
  have argc : ∀ r : ℝ → ℂ, Continuous r → (∀ t, 0 < (r t).re) → Continuous fun t => (r t).arg :=
    fun r rc rr => continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (Or.inl (rr t))).comp (f := r) rc.continuousAt
  set D : ℝ → ℝ := fun t => (L t).im - ((A t).arg - (B t).arg) - π with hD
  have Dc : Continuous D :=
    ((Complex.continuous_im.comp Lc).sub ((argc A Ac Ar).sub (argc B Bc Br))).sub continuous_const
  have Dn : ∀ t, D t ≠ -π := by
    intro t e
    have h1 : Complex.exp (L t - (((A t).arg - (B t).arg : ℝ) : ℂ) * Complex.I - π * Complex.I) = 1 := by
      have e1 : Complex.exp ((((A t).arg - (B t).arg : ℝ) : ℂ) * Complex.I) = dir (A t) / dir (B t) := by
        rw [← dir_exp (A0 t), ← dir_exp (B0 t), ← Complex.exp_sub]
        congr 1; push_cast; ring
      rw [Complex.exp_sub, Complex.exp_sub, Le, e1, Complex.exp_pi_mul_I]
      have a := dir_ne (A0 t)
      have b := dir_ne (B0 t)
      field_simp
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have := congrArg Complex.im hn
    simp at this
    have e2 : (n : ℝ) * (2 * π) = -π := by
      rw [← this]; exact e
    have e3 : ((2 * n + 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
    rcases mul_eq_zero.1 e3 with h | h
    · have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h
      omega
    · exact Real.pi_ne_zero h
  have lim : ∀ (l : Filter ℝ), l ≤ cocompact ℝ → ∀ a b : ℂ, a.im ≠ 0 → b.im ≠ 0 →
      Tendsto (fun t => dir (A t)) l (𝓝 a) → Tendsto (fun t => dir (B t)) l (𝓝 b) →
        Tendsto D l (𝓝 (0 - (a.arg - b.arg) - π)) := by
    intro l hl a b a0 b0 ha hb
    have h1 : Tendsto (fun t => (A t).arg) l (𝓝 a.arg) :=
      ((Complex.continuousAt_arg (Or.inr a0)).tendsto.comp ha).congr fun t => arg_dir (A0 t)
    have h2 : Tendsto (fun t => (B t).arg) l (𝓝 b.arg) :=
      ((Complex.continuousAt_arg (Or.inr b0)).tendsto.comp hb).congr fun t => arg_dir (B0 t)
    have h3 : Tendsto (fun t => (L t).im) l (𝓝 0) := by
      have := (Complex.continuous_im.tendsto _).comp (Ll.mono_left hl)
      rwa [Complex.zero_im] at this
    exact (h3.sub (h1.sub h2)).sub_const π
  have bot := lim atBot atBot_le_cocompact (-Complex.I) Complex.I (by simp) (by simp) A1 B1
  have top := lim atTop atTop_le_cocompact Complex.I (-Complex.I) (by simp) (by simp) A2 B2
  rw [Complex.arg_neg_I, Complex.arg_I] at bot top
  have e1 : (0 : ℝ) - (-(π / 2) - π / 2) - π = 0 := by ring
  have e2 : (0 : ℝ) - (π / 2 - -(π / 2)) - π = -(2 * π) := by ring
  rw [e1] at bot
  rw [e2] at top
  have π0 := Real.pi_pos
  obtain ⟨t1, h1⟩ := (bot.eventually_const_lt (show -π < 0 by linarith)).exists
  obtain ⟨t2, h2⟩ := (top.eventually_lt_const (show -(2 * π) < -π by linarith)).exists
  obtain ⟨t, ht⟩ := intermediate_value_univ t2 t1 Dc ⟨h2.le, h1.le⟩
  exact Dn t ht

/-! ### The arms of the inner edge -/

theorem arm_sets {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) :
    (∀ y ∈ Icc J.driver J.force, (∃ s ∈ Icc I.driver I.force, Φc (y * Complex.I) = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, Φc (y * Complex.I) = value ((A.part 0 T).run u)) ∧
      ∀ y ∈ Icc J.force (J.driver + fullTurn),
        (∃ s ∈ Icc I.force (I.driver + 2 * Real.pi), Φc (y * Complex.I) = s * Complex.I) ∨
          ∃ u ∈ Icc (0 : ℝ) 1, Φc (y * Complex.I) = value ((A.part 0 T).run u) + τ := by
  have hI := g.markI
  have hJ := g.markJ
  obtain ⟨-, -, hpt, -, -, -, hBstart, -, -, -⟩ := line_facts I J A T hI g.line g.time g.stub
  set B := A.part 0 T with hB
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hdf : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (B.run u)
    rw [e]; rfl
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * Real.pi), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have lim : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot ∧
      Tendsto Φ (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (Φc (y * Complex.I))) := by
    intro y
    set x : ℂ := (y : ℂ) * Complex.I with hx
    have xm : x ∈ closedStrip J.modulus := by
      show x.re ∈ Icc 0 J.modulus
      have : x.re = 0 := by simp [hx]
      rw [this]; exact ⟨le_rfl, mJ.le⟩
    refine ⟨mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε ε0 => ?_), closes_lim hc xm⟩
    set e : ℝ := min (ε / 2) (J.modulus / 2) with he
    have e0 : 0 < e := lt_min (by linarith) (by linarith)
    have e1 : e ≤ ε / 2 := min_le_left _ _
    have e2 : e ≤ J.modulus / 2 := min_le_right _ _
    refine ⟨x + (e : ℂ), ?_, ?_⟩
    · show (x + (e : ℂ)).re ∈ Ioo 0 J.modulus
      have : (x + (e : ℂ)).re = e := by simp [hx]
      rw [this]; exact ⟨e0, by linarith⟩
    · rw [dist_self_add_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos e0]
      linarith
  obtain ⟨-, -, -, -, h1, h2⟩ := g.reads
  constructor
  · intro y hy
    obtain ⟨z, m, t⟩ := h1 y hy
    obtain ⟨ne, l⟩ := lim y
    have q : z = Φc (y * Complex.I) := tendsto_nhds_unique t l
    rw [q] at m
    exact arm1 _ m
  · intro y hy
    obtain ⟨z, m, t⟩ := h2 y hy
    obtain ⟨ne, l⟩ := lim y
    have q : z = Φc (y * Complex.I) := tendsto_nhds_unique t l
    rw [q] at m
    exact arm2 _ m

/-! ### The winding of the inner edge -/

theorem rightOfCut : RightOfCut := by
  intro I J A B G T Φ Φc g hc h2 hB ho hfin _ hm hp R hmc hpc _ _ hm0 hp0 hml hpl hbd hmi hpi Rc hmR Rfar z zR zu zd zre
  have sI := strip_facts I g.markI
  have sJ := strip_facts J g.markJ
  have hr := g.reads
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have π0 := Real.pi_pos
  have ft : fullTurn = 2 * π := rfl
  obtain ⟨-, -, -, -, hre, -, -, -, -, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  set d : ℝ := I.driver with hd
  set F : ℝ := I.force with hF
  set d' : ℝ := J.driver with hd'
  set F' : ℝ := J.force with hF'
  have dF : d < F ∧ F < d + 2 * π := by
    have h1 := g.sepI.1
    have h2 := g.sepI.2
    rw [ft] at h2
    exact ⟨by linarith, by linarith⟩
  have dF' : d' < F' ∧ F' < d' + 2 * π := by
    have h1 := g.sepJ.1
    have h2 := g.sepJ.2
    rw [ft] at h2
    exact ⟨by linarith, by linarith⟩
  -- line 1
  have bb := ho.1 false
  simp only [Bool.false_eq_true, if_false] at bb
  obtain ⟨Bsimple, Bstart, Bfinish, Btrace, -, -⟩ := bb
  set BT := A.part 0 T with hBT
  set α : ℝ → ℂ := fun u => value (BT.run u) with hα
  set β : ℝ → ℂ := fun t => value (B.run t) with hβ
  have img : α '' Icc 0 1 ⊆ β '' Icc 0 1 := by
    have p1 : BT.Prefix B := IGBlueprint.Lib.StrongMarkov.prefix_trans
      (show BT.Prefix A from ⟨T, ⟨g.time.1.le, g.time.2.le⟩, rfl⟩) hB
    obtain ⟨S, hS, eS⟩ := p1
    have t1 : BT.trace = B.run '' Icc 0 S := by
      rw [← eS]
      exact IGBlueprint.Lib.N15_1.trace_part B le_rfl hS.1 hS.2
    have img : α '' Icc 0 1 = β '' Icc 0 S := by
      have := congrArg (fun s => value '' s) t1
      simp only [Curve.trace, image_image] at this
      exact this
    rw [img]; exact image_mono (Icc_subset_Icc_right hS.2)
  have pa : ProperLine (I.extendedLine B).pos := properLine_ext g.markI Bsimple Bstart Bfinish Btrace hfin
  set a : ℝ → ℂ := (I.extendedLine B).pos with ha
  have pc : ProperLine ((I.extendedLine B).translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck pa 1
  set c : ℝ → ℂ := ((I.extendedLine B).translate 1).pos with hcd
  have tr : ∀ (j : ℤ) t, ((I.extendedLine B).translate j).pos t = a t + j * τ := fun j t => by
    show deck j (a t) = a t + j * τ
    simp [deck, fullTurn, τ]; ring
  have ca : ∀ t, c t = a t + τ := fun t => by rw [hcd, tr 1 t]; simp
  have vB : value B.start = (d : ℂ) * Complex.I := by rw [Bstart]; rfl
  have a1 : ∀ t ≤ (0 : ℝ), a t = t + d * Complex.I := by
    intro t ht
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rcases ht.lt_or_eq with h | h
    · rw [if_pos h, vB, add_comm]
    · subst h
      rw [if_neg (lt_irrefl _), if_pos zero_le_one]
      show value B.start = _
      rw [vB]; simp
  have a2 : ∀ t ∈ Icc (0 : ℝ) 1, a t = β t := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have vfin : (value B.finish).re = I.modulus := by
    obtain ⟨w, hw, e⟩ := Bfinish
    have : value B.finish = w := by rw [← e]; rfl
    rw [this]; exact hw
  have aright : ∀ t, 0 < t → 0 ≤ (a t).re ∧ ((a t).re = 0 → (a t).im ∉ Icc (F - 2 * π) F) := by
    intro t t0
    rcases le_or_gt t 1 with t1 | t1
    swap
    · have e : (a t).re = I.modulus + (t - 1) := by
        have : a t = value B.finish + ((t - 1 : ℝ) : ℂ) := by
          show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
          rw [if_neg (not_lt.2 t0.le), if_neg (not_le.2 t1)]
        rw [this, add_re, ofReal_re, vfin]
      exact ⟨by rw [e]; linarith, fun h => by rw [e] at h; linarith⟩
    have ti : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1⟩
    have eb : a t = β t := a2 t ti
    have pb : B.run t = pt (β t) := hfin t ti
    refine ⟨?_, fun h0 h => ?_⟩
    · have h1 : B.run t ∈ closure I.strip := Btrace ⟨t, ti, rfl⟩
      rw [pb] at h1
      rw [eb]; exact (re_of_closure h1).1
    · rw [eb] at h0 h
      have m : B.run t ∈ B.trace \ {B.start} := by
        refine ⟨⟨t, ti, rfl⟩, fun e => t0.ne' ?_⟩
        exact Bsimple ti (left_mem_Icc.2 zero_le_one) e
      refine Set.disjoint_left.1 ho.2.1 m ?_
      rw [pb]
      refine mem_image_of_mem _ ⟨(β t).im, ?_, ?_⟩
      · rw [ft]; exact h
      · apply Complex.ext <;> simp [h0]
  -- the two bent lines
  have b1 : Bent a d F := by
    refine ⟨pa, a1, dF.1, fun t t0 => ⟨(aright t t0).1, fun h0 h => (aright t t0).2 h0 ?_⟩⟩
    exact ⟨by linarith [h.1, dF.2], h.2⟩
  have b2 : Bent (fun t => (starRingEnd ℂ) (c t)) (-(d + 2 * π)) (-F) := by
    refine ⟨mirror_proper pc, fun t ht => ?_, by linarith [dF.2], fun t t0 => ?_⟩
    · rw [ca, a1 t ht]
      apply Complex.ext <;> simp [τ]
      ring
    have r : ((starRingEnd ℂ) (c t)).re = (a t).re := by rw [ca]; simp [τ]
    have i : ((starRingEnd ℂ) (c t)).im = -((a t).im + 2 * π) := by rw [ca]; simp [τ]; ring
    refine ⟨r ▸ (aright t t0).1, fun h0 h => ?_⟩
    rw [r] at h0
    rw [i] at h
    exact (aright t t0).2 h0 ⟨by linarith [h.2], by linarith [h.1, dF.1]⟩
  have cc : (fun t => (starRingEnd ℂ) ((starRingEnd ℂ) (c t))) = c := by funext t; simp
  set l1 : ℝ → ℂ := bend a d F with hl1
  set l2 : ℝ → ℂ := bend (fun t => (starRingEnd ℂ) (c t)) (-(d + 2 * π)) (-F) with hl2
  set K1 : Set ℂ := upSet l1 with hK1
  set K2 : Set ℂ := (starRingEnd ℂ) '' upSet l2 with hK2
  have mem2 : ∀ w, w ∈ K2 ↔ (starRingEnd ℂ) w ∈ upSet l2 := fun w =>
    ⟨by rintro ⟨v, hv, rfl⟩; simpa using hv, fun h => ⟨_, h, by simp⟩⟩
  obtain ⟨U1, D1, dis1, cov1, pre1, -, ⟨Y1, hY1⟩, -⟩ := b1.proper.sides
  obtain ⟨U2, D2, dis2, cov2, pre2, -, ⟨Y2, hY2⟩, -⟩ := b2.proper.sides
  obtain ⟨aU, aD, aUD, -⟩ := pa.sides
  obtain ⟨cU, cD, cUD, -⟩ := pc.sides
  have zK1 : z ∈ K1 := b1.into zre.1 zu
  have zK2 : z ∈ K2 := by
    refine (mem2 z).2 (b2.into (by simpa using zre.1) (mirror_down (fun t => (starRingEnd ℂ) (c t)) ?_))
    rw [cc]; exact zd
  -- the translates of line 1
  set aj : ℤ → ℝ → ℂ := fun j => ((I.extendedLine B).translate j).pos with haj
  have aj0 : aj 0 = a := by funext t; rw [haj]; simp only; rw [tr 0 t]; simp
  have aj1 : aj 1 = c := rfl
  have step : ∀ j : ℤ, downSet (aj j) ⊆ downSet (aj (j + 1)) ∧ upSet (aj (j + 1)) ⊆ upSet (aj j) ∧
      range (aj j) ⊆ closure (downSet (aj (j + 1))) ∧ range (aj (j + 1)) ⊆ closure (upSet (aj j)) := by
    intro j
    obtain ⟨⟨p1, p2, p3, -⟩, ⟨q1, q2, -, q4⟩, -, -⟩ := ho.2.2 j
    exact ⟨p1.trans q1, q2.trans p2, p3.trans (closure_mono q1), q4.trans (closure_mono p2)⟩
  have dnmono : ∀ n : ℕ, downSet (aj (-(n : ℤ))) ⊆ downSet a := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, neg_zero, aj0]
    | succ n ih =>
      have h := (step (-((n + 1 : ℕ) : ℤ))).1
      have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rw [e] at h
      exact h.trans ih
  have upmono : ∀ n : ℕ, upSet (aj (1 + (n : ℤ))) ⊆ upSet c := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, add_zero, aj1]
    | succ n ih =>
      have h := (step (1 + (n : ℤ))).2.1
      have e : 1 + (n : ℤ) + 1 = 1 + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e] at h
      exact h.trans ih
  have lowl : ∀ (n : ℕ) t, a t + ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * τ ∉ upSet a := by
    intro n t h
    have m : aj (-((n + 1 : ℕ) : ℤ)) t ∈ closure (downSet a) := by
      have h1 := (step (-((n + 1 : ℕ) : ℤ))).2.2.1 (mem_range_self t)
      have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rw [e] at h1
      exact closure_mono (dnmono n) h1
    have e : aj (-((n + 1 : ℕ) : ℤ)) t = a t + ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * τ := tr _ t
    rw [e] at m
    exact Set.disjoint_left.1 (aUD.symm.closure_left aU) m h
  have upl : ∀ (n : ℕ) t, a t + (((n + 2 : ℕ) : ℤ) : ℂ) * τ ∉ downSet c := by
    intro n t h
    have m : aj ((n + 2 : ℕ) : ℤ) t ∈ closure (upSet c) := by
      have h1 := (step (1 + (n : ℤ))).2.2.2
      have e : 1 + (n : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e] at h1
      exact closure_mono (upmono n) (h1 (mem_range_self t))
    have e : aj ((n + 2 : ℕ) : ℤ) t = a t + (((n + 2 : ℕ) : ℤ) : ℂ) * τ := tr _ t
    rw [e] at m
    exact Set.disjoint_left.1 (cUD.closure_left cD) m h
  -- the inner edge
  set γ : ℝ → ℂ := fun y => Φc ((y : ℂ) * Complex.I) with hγ
  have axis : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ closedStrip J.modulus := fun y => by
    have : ((y : ℂ) * Complex.I).re = 0 := by simp
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    rw [this]; exact ⟨le_rfl, mJ.le⟩
  have shiftm : ∀ w ∈ closedStrip J.modulus, ∀ n : ℤ, w + n * τ ∈ closedStrip J.modulus := fun w hw n => by
    have : (w + n * τ).re = w.re := by simp [τ]
    show (w + n * τ).re ∈ Icc 0 J.modulus
    rw [this]; exact hw
  have per : ∀ w ∈ closedStrip J.modulus, ∀ n : ℤ, Φc (w + n * τ) = Φc w + n * τ := by
    intro w hw n
    have sub : J.openStrip ⊆ closedStrip J.modulus := fun v hv => ⟨hv.1.le, hv.2.le⟩
    have cl : closedStrip J.modulus ⊆ closure J.openStrip := by
      have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo mJ.ne]
      exact fun v hv => hv
    have eq : EqOn (fun v => Φc (v + n * τ)) (fun v => Φc v + n * τ) J.openStrip := by
      intro v hv
      have hv' : v ∈ strip J.modulus := hv
      have hv2 : v + n * τ ∈ J.openStrip := add_int_mem hv' n
      show Φc (v + n * τ) = Φc v + n * τ
      rw [hc.eq hv2, hc.eq hv, shift_one g hc v hv' n]
    exact eq.of_subset_closure (hc.cont.comp (by fun_prop) fun v hv => shiftm v hv n)
      (hc.cont.add continuousOn_const) sub cl hw
  have γper : ∀ (y : ℝ) (n : ℤ), γ (y + 2 * π * n) = γ y + n * τ := by
    intro y n
    have e : (((y + 2 * π * n : ℝ)) : ℂ) * Complex.I = (y : ℂ) * Complex.I + n * τ := by
      simp only [τ]; push_cast; ring
    show Φc _ = Φc _ + _
    rw [e]; exact per _ (axis y) n
  obtain ⟨h1, h2⟩ := arm_sets g hc
  have lo0 : ∀ y ∈ Icc (F' - 2 * π) F', (∃ s ≤ F, γ y = (s : ℂ) * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, γ y = α u := by
    intro y hy
    rcases le_or_gt y d' with h | h
    swap
    · rcases h1 y ⟨h.le, hy.2⟩ with ⟨s, hs, e⟩ | ⟨u, hu, e⟩
      · exact Or.inl ⟨s, hs.2, e⟩
      · exact Or.inr ⟨u, hu, e⟩
    have p := γper y 1
    rw [Int.cast_one, mul_one, Int.cast_one, one_mul] at p
    have m : y + 2 * π ∈ Icc F' (d' + fullTurn) := by
      rw [ft]; exact ⟨by linarith [hy.1], by linarith⟩
    rcases h2 _ m with ⟨s, hs, e⟩ | ⟨u, hu, e⟩
    · refine Or.inl ⟨s - 2 * π, by linarith [hs.2, dF.1], ?_⟩
      have e' : γ (y + 2 * π) = (s : ℂ) * Complex.I := e
      rw [p] at e'
      rw [eq_sub_of_add_eq e']; simp only [τ]; push_cast; ring
    · have e' : γ (y + 2 * π) = α u + τ := e
      rw [p] at e'
      exact Or.inr ⟨u, hu, add_right_cancel e'⟩
  have hi0 : ∀ y ∈ Icc F' (F' + 2 * π), (∃ s, F ≤ s ∧ γ y = (s : ℂ) * Complex.I) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, γ y = α u + τ := by
    intro y hy
    rcases le_or_gt y (d' + 2 * π) with h | h
    · rcases h2 y ⟨hy.1, by rw [ft]; exact h⟩ with ⟨s, hs, e⟩ | ⟨u, hu, e⟩
      · exact Or.inl ⟨s, hs.1, e⟩
      · exact Or.inr ⟨u, hu, e⟩
    have p := γper (y - 2 * π) 1
    rw [Int.cast_one, mul_one, Int.cast_one, one_mul, sub_add_cancel] at p
    have m : y - 2 * π ∈ Icc d' F' := ⟨by linarith, by linarith [hy.2]⟩
    rcases h1 _ m with ⟨s, hs, e⟩ | ⟨u, hu, e⟩
    · have e' : γ (y - 2 * π) = (s : ℂ) * Complex.I := e
      refine Or.inl ⟨s + 2 * π, by linarith [hs.1, dF.2], ?_⟩
      rw [p, e']; simp only [τ]; push_cast; ring
    · have e' : γ (y - 2 * π) = α u := e
      exact Or.inr ⟨u, hu, by rw [p, e']⟩
  have onB : ∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, α u = a t := by
    intro u hu
    obtain ⟨t, ht, e⟩ := img (mem_image_of_mem α hu)
    exact ⟨t, ht, by rw [a2 t ht, e]⟩
  have offr1 : ∀ t, 0 ≤ t → a t ∉ K1 := by
    intro t t0 h
    have m : a t ∈ range l1 := by
      rcases t0.lt_or_eq with h' | h'
      · exact ⟨t, Bent.gt0 t h'⟩
      · exact ⟨0, by rw [← h']; exact b1.at0⟩
    have : a t ∈ upSet l1 ∪ downSet l1 := Or.inl h
    rw [cov1] at this
    exact this m
  have offr2 : ∀ t, 0 ≤ t → (starRingEnd ℂ) (c t) ∉ upSet l2 := by
    intro t t0 h
    have m : (starRingEnd ℂ) (c t) ∈ range l2 := by
      rcases t0.lt_or_eq with h' | h'
      · exact ⟨t, Bent.gt0 t h'⟩
      · exact ⟨0, by rw [← h']; exact b2.at0⟩
    have : (starRingEnd ℂ) (c t) ∈ upSet l2 ∪ downSet l2 := Or.inl h
    rw [cov2] at this
    exact this m
  have lower : ∀ y ≤ F', γ y ∉ K1 := by
    intro y hy
    set n : ℕ := ⌊(F' - y) / (2 * π)⌋₊ with hn
    have q0 : 0 ≤ (F' - y) / (2 * π) := div_nonneg (by linarith) (by positivity)
    have n1 : (n : ℝ) * (2 * π) ≤ F' - y := (le_div_iff₀ (by positivity)).1 (Nat.floor_le q0)
    have n2 : F' - y < (n + 1) * (2 * π) := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
    set y0 : ℝ := y + 2 * π * n with hy0
    have m : y0 ∈ Icc (F' - 2 * π) F' := ⟨by rw [hy0]; nlinarith, by rw [hy0]; nlinarith⟩
    have e : γ y = γ y0 + ((-(n : ℤ) : ℤ) : ℂ) * τ := by
      have := γper y0 (-(n : ℤ))
      have e0 : y0 + 2 * π * ((-(n : ℤ) : ℤ) : ℝ) = y := by rw [hy0]; push_cast; ring
      rwa [e0] at this
    rcases lo0 y0 m with ⟨s, hs, es⟩ | ⟨u, hu, eu⟩
    · have e2 : γ y = ((s - 2 * π * n : ℝ) : ℂ) * Complex.I := by
        rw [e, es]; simp only [τ]; push_cast; ring
      rw [e2]
      refine b1.base (by simp) ?_
      have : (0 : ℝ) ≤ 2 * π * n := by positivity
      simp; linarith
    · obtain ⟨t, ht, et⟩ := onB u hu
      rw [e, eu, et]
      rcases Nat.eq_zero_or_pos n with n0 | n0
      · rw [n0]; simpa using offr1 t ht.1
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      intro h
      rw [hk] at h
      exact lowl k t (b1.sub h)
  have upper : ∀ y, F' ≤ y → (starRingEnd ℂ) (γ y) ∉ upSet l2 := by
    intro y hy
    set n : ℕ := ⌊(y - F') / (2 * π)⌋₊ with hn
    have q0 : 0 ≤ (y - F') / (2 * π) := div_nonneg (by linarith) (by positivity)
    have n1 : (n : ℝ) * (2 * π) ≤ y - F' := (le_div_iff₀ (by positivity)).1 (Nat.floor_le q0)
    have n2 : y - F' < (n + 1) * (2 * π) := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
    set y0 : ℝ := y - 2 * π * n with hy0
    have m : y0 ∈ Icc F' (F' + 2 * π) := ⟨by rw [hy0]; nlinarith, by rw [hy0]; nlinarith⟩
    have e : γ y = γ y0 + ((n : ℤ) : ℂ) * τ := by
      have := γper y0 (n : ℤ)
      have e0 : y0 + 2 * π * ((n : ℤ) : ℝ) = y := by rw [hy0]; push_cast; ring
      rwa [e0] at this
    rcases hi0 y0 m with ⟨s, hs, es⟩ | ⟨u, hu, eu⟩
    · have e2 : γ y = ((s + 2 * π * n : ℝ) : ℂ) * Complex.I := by
        rw [e, es]; simp only [τ]; push_cast; ring
      rw [e2]
      refine b2.base (by simp) ?_
      have : (0 : ℝ) ≤ 2 * π * n := by positivity
      simp; linarith
    · obtain ⟨t, ht, et⟩ := onB u hu
      rcases Nat.eq_zero_or_pos n with n0 | n0
      · have e2 : γ y = c t := by rw [e, eu, et, n0, ca]; simp
        rw [e2]; exact offr2 t ht.1
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      intro h
      have h' := mirror_up c (b2.sub h)
      rw [Complex.conj_conj] at h'
      have e2 : γ y = a t + (((k + 2 : ℕ) : ℤ) : ℂ) * τ := by
        rw [e, eu, et, hk]; push_cast; ring
      rw [e2] at h'
      exact upl k t h'
  -- the cut
  have x0 : Φc ((F' : ℂ) * Complex.I) = γ F' := rfl
  have hmK : ∀ t ≤ (0 : ℝ), hm t ∉ K1 := by
    intro t ht h
    rcases ht.lt_or_eq with t0 | t0
    swap
    · rw [t0, hm0, x0] at h
      exact lower F' le_rfl h
    rcases hml t t0 with h' | ⟨r, i, x⟩
    · exact Set.disjoint_left.1 aUD (b1.sub h) h'
    · exact Set.disjoint_left.1 dis1 h (b1.low r (lt_of_le_of_lt i x))
  have hpK : ∀ t ≤ (0 : ℝ), (starRingEnd ℂ) (hp t) ∉ upSet l2 := by
    intro t ht h
    rcases ht.lt_or_eq with t0 | t0
    swap
    · rw [t0, hp0, x0] at h
      exact upper F' le_rfl h
    rcases hpl t t0 with h' | ⟨r, i, x⟩
    · have h'' := mirror_up c (b2.sub h)
      rw [Complex.conj_conj] at h''
      exact Set.disjoint_left.1 cUD h' h''
    · refine Set.disjoint_left.1 dis2 h (b2.low (by simpa using r) ?_)
      simp; linarith
  set c1 : ℝ → ℂ := fun t => γ (F' + t) with hc1
  set M : ℝ → ℂ := fun t => if t ≤ 0 then hm t else hp (-t) with hM
  have Mle : ∀ t ≤ (0 : ℝ), M t = hm t := fun t ht => if_pos ht
  have Mge : ∀ t, (0 : ℝ) ≤ t → M t = hp (-t) := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [← h, Mle 0 le_rfl, neg_zero, hm0, hp0]
  have c1M : c1 0 = M 0 := by
    rw [Mle 0 le_rfl, hm0, x0]; show γ (F' + 0) = _; rw [add_zero]
  obtain ⟨M0, hM0⟩ := hc.near
  have γre : ∀ w ∈ closedStrip J.modulus, |(Φc w).re| ≤ I.modulus := fun w hw => by
    have := hc.maps w hw
    rw [abs_of_nonneg this.1]; exact this.2
  have γim : ∀ w ∈ closedStrip J.modulus, w.im - M0 ≤ (Φc w).im ∧ (Φc w).im ≤ w.im + M0 := fun w hw => by
    have := abs_le.1 (hM0 w hw)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have γc : Continuous γ := hc.cont.comp_continuous (by fun_prop) axis
  have V1 : Vert c1 := by
    refine ⟨γc.comp (by fun_prop), ⟨I.modulus, fun t => γre _ (axis _)⟩, ?_, ?_⟩
    · refine tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_left atBot (F' + M0) tendsto_id)
      have := (γim _ (axis (F' + t))).2
      have e : (((F' + t : ℝ) : ℂ) * Complex.I).im = F' + t := by simp
      rw [e] at this
      show (Φc _).im ≤ F' + M0 + t
      linarith
    · refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_left atTop (F' - M0) tendsto_id)
      have := (γim _ (axis (F' + t))).1
      have e : (((F' + t : ℝ) : ℂ) * Complex.I).im = F' + t := by simp
      rw [e] at this
      show F' - M0 + t ≤ (Φc _).im
      linarith
  obtain ⟨Cm, hCm⟩ := hbd
  have Mre : ∀ t, |(M t).re| ≤ Cm := by
    intro t
    rcases le_total t 0 with h | h
    · rw [Mle t h]; exact (hCm t h).1
    · rw [Mge t h]; exact (hCm (-t) (by linarith)).2
  have VM : Vert M := by
    refine ⟨?_, ⟨Cm, Mre⟩, ?_, ?_⟩
    · exact Continuous.if_le hmc (hpc.comp continuous_neg) continuous_id continuous_const fun t ht => by
        rw [ht, neg_zero, hm0, hp0]
    · refine hmi.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      rw [Mle t ht]
    · refine (hpi.comp tendsto_neg_atTop_atBot).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Mge t ht]; rfl
  have MR : ∀ t, M t ∉ R := by
    intro t
    rcases le_total t 0 with h | h
    · rw [Mle t h]; exact (hmR t h).1
    · rw [Mge t h]; exact (hmR (-t) (by linarith)).2
  have c1K1 : ∀ t ≤ (0 : ℝ), c1 t ∉ K1 := fun t ht => lower _ (by linarith)
  have c1K2 : ∀ t, (0 : ℝ) ≤ t → c1 t ∉ K2 := fun t ht h => upper _ (by linarith) ((mem2 _).1 h)
  have MK1 : ∀ t ≤ (0 : ℝ), M t ∉ K1 := fun t ht => by rw [Mle t ht]; exact hmK t ht
  have MK2 : ∀ t, (0 : ℝ) ≤ t → M t ∉ K2 := fun t ht h => by
    rw [Mge t ht] at h
    exact hpK (-t) (by linarith) ((mem2 _).1 h)
  have ne_of : ∀ {v w : ℂ} {S : Set ℂ}, v ∉ S → w ∈ S → v - w ≠ 0 := fun hv hw e => hv (sub_eq_zero.1 e ▸ hw)
  -- the two halves
  obtain ⟨b11, hb11⟩ := bdd_left (fun t => (c1 t).im) (Complex.continuous_im.comp V1.cont) V1.bot
  obtain ⟨b12, hb12⟩ := bdd_left (fun t => (M t).im) (Complex.continuous_im.comp VM.cont) VM.bot
  obtain ⟨b21, hb21⟩ := bdd_left (fun t => -(c1 (-t)).im) (Complex.continuous_im.comp (V1.cont.comp continuous_neg)).neg
    (tendsto_neg_atTop_atBot.comp (V1.top.comp tendsto_neg_atBot_atTop))
  obtain ⟨b22, hb22⟩ := bdd_left (fun t => -(M (-t)).im) (Complex.continuous_im.comp (VM.cont.comp continuous_neg)).neg
    (tendsto_neg_atTop_atBot.comp (VM.top.comp tendsto_neg_atBot_atTop))
  have N1 : NullLog fun t => dir (c1 (min t 0) - z) / dir (M (min t 0) - z) := by
    set Y : ℝ := max Y1 (max b11 b12) + 1 with hY
    have w0 : (Y : ℂ) * Complex.I ∈ K1 := hY1 Y (by have := le_max_left Y1 (max b11 b12); linarith)
    have i0 : ((Y : ℂ) * Complex.I).im = Y := by simp
    have big : b11 < Y ∧ b12 < Y := by
      have h1 := le_max_right Y1 (max b11 b12)
      have h2 := le_max_left b11 b12
      have h3 := le_max_right b11 b12
      exact ⟨by linarith, by linarith⟩
    refine half_null (p := c1) (q := M) V1.cont VM.cont pre1 (cl := fun t => min t 0) (by fun_prop)
      (l := atBot) (l' := atTop) cocompact_eq_atBot_atTop ?_ ?_ c1M
      (fun w hw t => ne_of (c1K1 _ (min_le_right _ _)) hw) (fun w hw t => ne_of (MK1 _ (min_le_right _ _)) hw)
      (e := -Complex.I) (by simp) (fun w => vert_bot V1 continuous_subtype_val w)
      (fun w => vert_bot VM continuous_subtype_val w) w0 (fun t => ?_) (fun t => ?_) z zK1
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht; exact min_eq_left ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact min_eq_right ht
    · rw [sub_im, i0]
      have := hb11 (min t 0) (min_le_right _ _)
      exact (by linarith [big.1] : (c1 (min t 0)).im - Y < 0).ne
    · rw [sub_im, i0]
      have := hb12 (min t 0) (min_le_right _ _)
      exact (by linarith [big.2] : (M (min t 0)).im - Y < 0).ne
  have N2 : NullLog fun t => dir (c1 (max t 0) - z) / dir (M (max t 0) - z) := by
    set Y : ℝ := max Y2 (max b21 b22) + 1 with hY
    have w0 : ((-Y : ℝ) : ℂ) * Complex.I ∈ K2 := by
      refine (mem2 _).2 ?_
      have e : (starRingEnd ℂ) (((-Y : ℝ) : ℂ) * Complex.I) = (Y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [e]
      exact hY2 Y (by have := le_max_left Y2 (max b21 b22); linarith)
    have i0 : (((-Y : ℝ) : ℂ) * Complex.I).im = -Y := by simp
    have big : b21 < Y ∧ b22 < Y := by
      have h1 := le_max_right Y2 (max b21 b22)
      have h2 := le_max_left b21 b22
      have h3 := le_max_right b21 b22
      exact ⟨by linarith, by linarith⟩
    refine half_null (p := c1) (q := M) V1.cont VM.cont (pre2.image _ Complex.continuous_conj.continuousOn)
      (cl := fun t => max t 0) (by fun_prop) (l := atTop) (l' := atBot)
      (by rw [sup_comm]; exact cocompact_eq_atBot_atTop) ?_ ?_ c1M
      (fun w hw t => ne_of (c1K2 _ (le_max_right _ _)) hw) (fun w hw t => ne_of (MK2 _ (le_max_right _ _)) hw)
      (e := Complex.I) (by simp) (fun w => vert_top V1 continuous_subtype_val w)
      (fun w => vert_top VM continuous_subtype_val w) w0 (fun t => ?_) (fun t => ?_) z zK2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact max_eq_left ht
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht; exact max_eq_right ht
    · rw [sub_im, i0]
      have := hb21 (-(max t 0)) (by have := le_max_right t 0; linarith)
      simp only [neg_neg] at this
      exact (by linarith [big.1] : 0 < (c1 (max t 0)).im - -Y).ne'
    · rw [sub_im, i0]
      have := hb22 (-(max t 0)) (by have := le_max_right t 0; linarith)
      simp only [neg_neg] at this
      exact (by linarith [big.2] : 0 < (M (max t 0)).im - -Y).ne'
  have c1z : ∀ t, c1 t - z ≠ 0 := fun t => by
    rcases le_total t 0 with h | h
    · exact ne_of (c1K1 t h) zK1
    · exact ne_of (c1K2 t h) zK2
  have Mz : ∀ t, M t - z ≠ 0 := fun t => ne_of (MR t) zR
  have N : NullLog fun t => dir (c1 t - z) / dir (M t - z) := by
    have e : (fun t => dir (c1 t - z) / dir (M t - z)) = fun t =>
        dir (c1 (min t 0) - z) / dir (M (min t 0) - z) * (dir (c1 (max t 0) - z) / dir (M (max t 0) - z)) := by
      funext t
      have one : dir (c1 0 - z) / dir (M 0 - z) = 1 := by
        rw [c1M]; exact div_self (dir_ne (Mz 0))
      rcases le_total t 0 with h | h
      · rw [min_eq_left h, max_eq_right h, one, mul_one]
      · rw [min_eq_right h, max_eq_left h, one, one_mul]
    rw [e]; exact N1.mul N2
  -- the point is in the image of the closed strip
  have hit : z ∈ Φc '' closedStrip J.modulus := by
    by_contra miss
    set W : unitInterval → ℝ → ℂ := fun s t => (((s : ℝ) * J.modulus : ℝ) : ℂ) + ((F' + t : ℝ) : ℂ) * Complex.I with hW
    have Wre : ∀ s t, (W s t).re = (s : ℝ) * J.modulus := fun s t => by simp [W]
    have Wim : ∀ s t, (W s t).im = F' + t := fun s t => by simp [W]
    have Wm : ∀ s t, W s t ∈ closedStrip J.modulus := fun s t => by
      show (W s t).re ∈ Icc 0 J.modulus
      rw [Wre]
      exact ⟨mul_nonneg s.2.1 mJ.le, by nlinarith [s.2.2]⟩
    have Wz : ∀ s t, Φc (W s t) - z ≠ 0 := fun s t e => miss ⟨_, Wm s t, sub_eq_zero.1 e⟩
    have Wc : Continuous fun p : unitInterval × ℝ => Φc (W p.1 p.2) - z :=
      (hc.cont.comp_continuous (f := fun p : unitInterval × ℝ => W p.1 p.2) (by simp only [W]; fun_prop)
        fun p => Wm p.1 p.2).sub continuous_const
    have bnd : ∀ s t, |(Φc (W s t) - z).re| ≤ I.modulus + |z.re| := fun s t => by
      rw [sub_re]; exact (abs_sub _ _).trans (add_le_add (γre _ (Wm s t)) le_rfl)
    have E : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
    have key := nullLog_const (H := fun (s : unitInterval) t => dir (Φc (W s t) - z) / dir (M t - z))
      ((dir_cont Wc fun p => Wz p.1 p.2).div (dir_cont (f := fun p : unitInterval × ℝ => M p.2 - z)
        ((VM.cont.comp continuous_snd).sub continuous_const) fun p => Mz p.2) fun p => dir_ne (Mz p.2))
      (fun s t => div_ne_zero (dir_ne (Wz s t)) (dir_ne (Mz t))) (fun s => by
        rw [cocompact_eq_atBot_atTop, prod_sup, tendsto_sup]
        constructor
        · refine unit_div (a := -Complex.I) (by simp) (dir_bot _ (Eventually.of_forall fun p => bnd p.1 p.2) ?_)
            (vert_bot VM continuous_const s)
          have h : Tendsto (fun p : unitInterval × ℝ => F' + M0 - z.im + p.2) (𝓝 s ×ˢ atBot) atBot :=
            (tendsto_atBot_add_const_left atBot (F' + M0 - z.im) tendsto_id).comp tendsto_snd
          refine tendsto_atBot_mono (fun p => ?_) h
          have := (γim _ (Wm p.1 p.2)).2
          rw [Wim] at this
          rw [sub_im]; linarith
        · refine unit_div (a := Complex.I) (by simp) (dir_top _ (Eventually.of_forall fun p => bnd p.1 p.2) ?_)
            (vert_top VM continuous_const s)
          have h : Tendsto (fun p : unitInterval × ℝ => F' - M0 - z.im + p.2) (𝓝 s ×ˢ atTop) atTop :=
            (tendsto_atTop_add_const_left atTop (F' - M0 - z.im) tendsto_id).comp tendsto_snd
          refine tendsto_atTop_mono (fun p => ?_) h
          have := (γim _ (Wm p.1 p.2)).1
          rw [Wim] at this
          rw [sub_im]; linarith) 0 1
    have E0 : (fun t => dir (Φc (W 0 t) - z) / dir (M t - z)) = fun t => dir (c1 t - z) / dir (M t - z) := by
      funext t
      have e : W 0 t = ((F' + t : ℝ) : ℂ) * Complex.I := by simp [W]
      rw [e]
    have N3 : NullLog fun t => dir (Φc (W 1 t) - z) / dir (M t - z) := key.1 (E0 ▸ N)
    -- far on the right the cut winds the other way
    obtain ⟨C0, hC0⟩ := Rfar
    set X : ℝ := max C0 (max Cm I.modulus) + 1 with hX
    have X1 : C0 < X := by have := le_max_left C0 (max Cm I.modulus); linarith
    have X2 : Cm < X := by
      have := le_max_right C0 (max Cm I.modulus); have := le_max_left Cm I.modulus; linarith
    have z' : (X : ℂ) ∈ R := hC0 _ (by simpa using X1)
    have Mz' : ∀ t, M t - (X : ℂ) ≠ 0 := fun t => ne_of (MR t) z'
    have F2 : PreconnectedSpace R := Subtype.preconnectedSpace Rc
    have key2 := nullLog_const (H := fun (w : R) t => dir (M t - (w : ℂ)) / dir (M t - z))
      ((dir_cont (f := fun p : R × ℝ => M p.2 - (p.1 : ℂ))
        ((VM.cont.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst))
        fun p => ne_of (MR p.2) p.1.2).div (dir_cont (f := fun p : R × ℝ => M p.2 - z)
        ((VM.cont.comp continuous_snd).sub continuous_const) fun p => Mz p.2) fun p => dir_ne (Mz p.2))
      (fun w t => div_ne_zero (dir_ne (ne_of (MR t) w.2)) (dir_ne (Mz t))) (fun w => by
        rw [cocompact_eq_atBot_atTop, prod_sup, tendsto_sup]
        exact ⟨unit_div (a := -Complex.I) (by simp) (vert_bot VM continuous_subtype_val w) (vert_bot VM continuous_const w),
          unit_div (a := Complex.I) (by simp) (vert_top VM continuous_subtype_val w) (vert_top VM continuous_const w)⟩)
      ⟨z, zR⟩ ⟨X, z'⟩
    have N4 : NullLog fun t => dir (M t - (X : ℂ)) / dir (M t - z) := by
      refine key2.1 ⟨0, continuous_const, fun t => ?_, tendsto_const_nhds⟩
      rw [Pi.zero_apply, Complex.exp_zero]
      exact (div_self (dir_ne (Mz t))).symm
    have N5 := N3.div N4
    set e : ℝ → ℂ := fun t => Φc (W 1 t) with he
    have ere : ∀ t, (e t).re = I.modulus := fun t => by
      refine (hc.edge _ (Wm 1 t)).1 ?_
      rw [Wre]; simp
    have ec : Continuous e := hc.cont.comp_continuous (f := fun t => W 1 t) (by simp only [W]; fun_prop) fun t => Wm 1 t
    have N6 : NullLog fun t => dir (e t - z) / -dir ((X : ℂ) - M t) := by
      have h : (fun t => dir (Φc (W 1 t) - z) / dir (M t - z) / (dir (M t - (X : ℂ)) / dir (M t - z))) =
          fun t => dir (e t - z) / -dir ((X : ℂ) - M t) := by
        funext t
        rw [div_div_div_cancel_right₀ (dir_ne (Mz t)), ← dir_neg, neg_sub]
      rwa [h] at N5
    have ei : ∀ t, F' + t - M0 ≤ (e t).im ∧ (e t).im ≤ F' + t + M0 := fun t => by
      have := γim _ (Wm 1 t)
      rwa [Wim] at this
    have eb : ∀ t, |(e t - z).re| ≤ I.modulus + |z.re| := fun t => bnd 1 t
    have Mb : ∀ t, |((X : ℂ) - M t).re| ≤ X + Cm := fun t => by
      rw [sub_re, ofReal_re]
      refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_nonneg ?_)) (Mre t))
      have := (abs_nonneg _).trans (Mre t)
      linarith
    refine opposite (A := fun t => e t - z) (B := fun t => (X : ℂ) - M t) (ec.sub continuous_const)
      (continuous_const.sub VM.cont) (fun t => ?_) (fun t => ?_) ?_ ?_ ?_ ?_ N6
    · rw [sub_re, ere]; linarith [zre.2]
    · have := (abs_le.1 (Mre t)).2
      rw [sub_re, ofReal_re]; linarith
    · refine dir_bot _ (Eventually.of_forall eb) ?_
      refine tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_left atBot (F' + M0 - z.im) tendsto_id)
      show (e t - z).im ≤ F' + M0 - z.im + t
      rw [sub_im]; linarith [(ei t).2]
    · refine dir_top _ (Eventually.of_forall eb) ?_
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_left atTop (F' - M0 - z.im) tendsto_id)
      show F' - M0 - z.im + t ≤ (e t - z).im
      rw [sub_im]; linarith [(ei t).1]
    · refine dir_top _ (Eventually.of_forall Mb) ?_
      have h := tendsto_neg_atBot_atTop.comp VM.bot
      refine h.congr' (Eventually.of_forall fun t => ?_)
      simp
    · refine dir_bot _ (Eventually.of_forall Mb) ?_
      have h := tendsto_neg_atTop_atBot.comp VM.top
      refine h.congr' (Eventually.of_forall fun t => ?_)
      simp
  obtain ⟨w, hw, ew⟩ := hit
  have w0 : 0 < w.re := by
    refine lt_of_le_of_ne hw.1 fun h => ?_
    have e : w = ((w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [← h]
    have ez : γ w.im = z := by show Φc _ = z; rw [← e, ew]
    rcases le_total w.im F' with h' | h'
    · exact lower _ h' (ez ▸ zK1)
    · exact upper _ h' ((mem2 _).1 (ez ▸ zK2))
  have w1 : w.re < J.modulus := by
    refine lt_of_le_of_ne hw.2 fun h => ?_
    have := (hc.edge w hw).1 h
    rw [ew] at this
    linarith [zre.2]
  have wo : w ∈ J.openStrip := ⟨w0, w1⟩
  have e : Φ w = z := by rw [← hc.eq wo, ew]
  rw [← e, (hr.2.1 w wo).2]
  exact sJ.mem w wo

/-- Line 2 stays in the closure of the image. -/
theorem staysImage : StaysImage := staysImage_of (noPinch_of (noPinchJoin_of liftsApart)) rightOfCut

end IGBlueprint.Root79Stays

#check (IGBlueprint.Root79Stays.staysImage : IGBlueprint.Root79XCover.StaysImage)
