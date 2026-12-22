import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N27_1FinComp
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N5_3FinField

/-!
# Node 27.3, piece K3: the field read through a chart is comparable with the reference gate

* `Rg s r n`: growing star-shaped regions whose closure meets the real line only in `[-r, r]` and `[s - r, s + r]`;
* `law_word`: the field of step data is the field of their word at the root `0`;
* `mean_near`: near a free root the mean of step data has the boundary behaviour of `heights`;
* `gate_comparison`: the comparison (node 4.1 along the corridor `H` from `0` to `s`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K3

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

/-! ### The regions -/

/-- A truncated cone over `[c - r, c + r]`, opening with `n`. -/
def cone (c r : ℝ) (n : ℕ) : Set ℂ := {z | 0 < z.im ∧ z.im < n + 2 ∧ |z.re - c| < r + (n + 1) * z.im}

def Rg (s r : ℝ) (n : ℕ) : Set ℂ := cone 0 r n ∪ cone s r n

theorem isOpen_cone (c r : ℝ) (n : ℕ) : IsOpen (cone c r n) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | z.im < n + 2} := isOpen_lt Complex.continuous_im continuous_const
  have h3 : IsOpen {z : ℂ | |z.re - c| < r + (n + 1) * z.im} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem isOpen_Rg (s r : ℝ) (n : ℕ) : IsOpen (Rg s r n) := (isOpen_cone _ _ _).union (isOpen_cone _ _ _)

theorem points_win_Rg (s r : ℝ) (n : ℕ) : points (win (Rg s r n)) = Rg s r n := (isOpen_Rg s r n).interior_eq

/-- The cone without the condition of the half-plane. -/
theorem isOpen_wide (c r : ℝ) (n : ℕ) : IsOpen {z : ℂ | z.im < n + 2 ∧ |z.re - c| < r + (n + 1) * z.im} := by
  have h2 : IsOpen {z : ℂ | z.im < n + 2} := isOpen_lt Complex.continuous_im continuous_const
  have h3 : IsOpen {z : ℂ | |z.re - c| < r + (n + 1) * z.im} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h2.inter h3

theorem Rg_sub {s r : ℝ} {n : ℕ} : Rg s r n ⊆ H := by rintro z (h | h) <;> exact h.1

theorem convex_cone (c r : ℝ) (n : ℕ) : Convex ℝ (cone c r n) := by
  have h1 : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have h2 : Convex ℝ {z : ℂ | z.im < n + 2} := convex_halfSpace_im_lt _
  have h3 : Convex ℝ {z : ℂ | z.re - (n + 1) * z.im < r + c} :=
    convex_halfSpace_lt (f := fun z : ℂ => z.re - (n + 1) * z.im)
      ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
        fun a x => by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩ _
  have h4 : Convex ℝ {z : ℂ | -z.re - (n + 1) * z.im < r - c} :=
    convex_halfSpace_lt (f := fun z : ℂ => -z.re - (n + 1) * z.im)
      ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
        fun a x => by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩ _
  have e : cone c r n = {z : ℂ | 0 < z.im} ∩ ({z : ℂ | z.im < n + 2} ∩
      ({z : ℂ | z.re - (n + 1) * z.im < r + c} ∩ {z : ℂ | -z.re - (n + 1) * z.im < r - c})) := by
    ext z
    simp only [cone, mem_ofPred_eq, mem_inter_iff, abs_lt]
    constructor
    · rintro ⟨a1, a2, a3, a4⟩; exact ⟨a1, a2, by linarith, by linarith⟩
    · rintro ⟨a1, a2, a3, a4⟩; exact ⟨a1, a2, by linarith, by linarith⟩
  rw [e]; exact h1.inter (h2.inter (h3.inter h4))

theorem cone_mono (c r : ℝ) (n : ℕ) : cone c r n ⊆ cone c r (n + 1) := by
  rintro z ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; nlinarith

theorem Rg_mono (s r : ℝ) : Monotone (Rg s r) :=
  monotone_nat_of_le_succ fun n => union_subset_union (cone_mono _ _ n) (cone_mono _ _ n)

section Region

variable {s r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r)
include hs hr

theorem centre_mem (n : ℕ) : (((s / 2 : ℝ) : ℂ) + Complex.I) ∈ cone 0 r n ∧
    (((s / 2 : ℝ) : ℂ) + Complex.I) ∈ cone s r n := by
  have e1 : (((s / 2 : ℝ) : ℂ) + Complex.I).im = 1 := by simp
  have e2 : (((s / 2 : ℝ) : ℂ) + Complex.I).re = s / 2 := by simp
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  constructor <;> refine ⟨by rw [e1]; norm_num, by rw [e1]; linarith, ?_⟩ <;> rw [e1, e2, abs_lt] <;>
    rcases hs with rfl | rfl <;> constructor <;> linarith

theorem connected_Rg (n : ℕ) : IsConnected (Rg s r n) :=
  ⟨⟨_, Or.inl (centre_mem hs hr n).1⟩, (convex_cone 0 r n).isPreconnected.union _ (centre_mem hs hr n).1
    (centre_mem hs hr n).2 (convex_cone s r n).isPreconnected⟩

omit hr in
theorem isBounded_Rg (n : ℕ) : Bornology.IsBounded (Rg s r n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have key : ∀ c : ℝ, |c| ≤ 1 → ∀ z ∈ cone c r n, ‖z‖ ≤ 1 + (r + (n + 1) * (n + 2)) + (n + 2) := by
    rintro c hc z ⟨h1, h2, h3⟩
    have h4 : |z.re| ≤ |z.re - c| + |c| := by simpa using abs_add_le (z.re - c) c
    have h5 : (n + 1) * z.im ≤ (n + 1) * ((n : ℝ) + 2) := by gcongr
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos h1]; linarith
  refine (isBounded_iff_forall_norm_le).2 ⟨1 + (r + (n + 1) * (n + 2)) + (n + 2), ?_⟩
  rintro z (h | h)
  · exact key 0 (by simp) z h
  · exact key s (by rcases hs with rfl | rfl <;> simp) z h

omit hs hr in
theorem closure_Rg_real {n : ℕ} {x : ℝ} (hx : (x : ℂ) ∈ closure (Rg s r n)) : |x| ≤ r ∨ |x - s| ≤ r := by
  have key : ∀ c : ℝ, (x : ℂ) ∈ closure (cone c r n) → |x - c| ≤ r := fun c h => by
    have h0 : IsClosed {z : ℂ | |z.re - c| ≤ r + (n + 1) * z.im} := isClosed_le (by fun_prop) (by fun_prop)
    have h1 : |(x : ℂ).re - c| ≤ r + (n + 1) * (x : ℂ).im :=
      closure_minimal (fun z (hz : z ∈ cone c r n) => hz.2.2.le) h0 h
    simpa using h1
  rw [Rg, closure_union] at hx
  rcases hx with hx | hx
  · left; simpa using key 0 hx
  · exact Or.inr (key s hx)

omit hs hr in
/-- The real points near the centres are contacts. -/
theorem closure_near {n : ℕ} {x : ℝ} (hx : |x| < r ∨ |x - s| < r) : (x : ℂ) ∈ closure (Rg s r n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have key : ∀ c : ℝ, |x - c| < r → (x : ℂ) ∈ closure (cone c r n) := fun c hc => by
    have h1 : (x : ℂ) ∈ closure H := by
      rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
      simp
    have h2 : (x : ℂ) ∈ {z : ℂ | z.im < n + 2 ∧ |z.re - c| < r + (n + 1) * z.im} :=
      ⟨by simp only [Complex.ofReal_im]; linarith, by simpa using hc⟩
    refine closure_mono ?_ ((isOpen_wide c r n).inter_closure ⟨h2, h1⟩)
    rintro z ⟨h3, h4⟩
    exact ⟨h4, h3.1, h3.2⟩
  rcases hx with hx | hx
  · exact closure_mono subset_union_left (key 0 (by simpa using hx))
  · exact closure_mono subset_union_right (key s hx)

omit hs in
/-- The regions exhaust the half-plane with the two real intervals. -/
theorem exhaust {L : Set ℂ} (hL : IsCompact L)
    (h : ∀ w ∈ L, 0 < w.im ∨ ∃ x : ℝ, w = x ∧ (|x| < r ∨ |x - s| < r)) : ∃ n, L ∩ H ⊆ Rg s r n := by
  refine hL.induction_on (p := fun S => ∃ n, S ∩ H ⊆ Rg s r n) ⟨0, by simp⟩ ?_ ?_ fun w hw => ?_
  · rintro A B hAB ⟨n, hn⟩
    exact ⟨n, (inter_subset_inter_left _ hAB).trans hn⟩
  · rintro A B ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, ?_⟩
    rw [union_inter_distrib_right]
    exact union_subset (hn.trans (Rg_mono s r (le_max_left n m))) (hm.trans (Rg_mono s r (le_max_right n m)))
  · rcases h w hw with h1 | ⟨x, rfl, hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (max w.im (|w.re| / w.im))
      have h2 := (le_max_left _ _).trans_lt hn
      have h3 := (div_lt_iff₀ h1).1 ((le_max_right _ _).trans_lt hn)
      have hm : w ∈ Rg s r n := Or.inl ⟨h1, by linarith, by rw [sub_zero]; nlinarith⟩
      exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_Rg s r n).mem_nhds hm), n, inter_subset_left⟩
    · have key : ∀ c : ℝ, |x - c| < r → ∃ t ∈ 𝓝[L] (x : ℂ), t ∩ H ⊆ cone c r 0 := fun c hc => by
        have h2 : (x : ℂ) ∈ {z : ℂ | z.im < (0 : ℕ) + 2 ∧ |z.re - c| < r + ((0 : ℕ) + 1) * z.im} :=
          ⟨by simp, by simpa using hc⟩
        exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_wide c r 0).mem_nhds h2), fun z hz => ⟨hz.2, hz.1.1, hz.1.2⟩⟩
      rcases hx with hx | hx
      · obtain ⟨t, ht, hs⟩ := key 0 (by simpa using hx)
        exact ⟨t, ht, 0, hs.trans subset_union_left⟩
      · obtain ⟨t, ht, hs⟩ := key s hx
        exact ⟨t, ht, 0, hs.trans subset_union_right⟩

end Region

/-! ### The mean of step data -/

/-- **The field of step data is the field of their word at the root `0`.** -/
theorem law_word {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) : b.law = (b.word k 0 0).field k := by
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have h := N5_3Fin.gffLaw_of_ext (v := b.word k 0 0) (k := k) b.changes.finite_toSet
    ((N5_3.marks_finite (b.word k 0 0)).union b.changes.finite_toSet) (N27_4Fin.gff_law hb)
    (N25_6Fin.mean_spec hb) fun x hx => by
      rw [N5_2Fin.word_heights hk.1 hb 0 0 fun h => hx (Or.inl h), zero_mul, add_zero, add_zero,
        (N5_2Fin.lim_eq_of_notMem hb fun h => hx (Or.inr h)).2]
  rwa [Measure.map_id] at h

theorem mean_word {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) :
    EqOn b.mean ((b.word k 0 0).mean k) QuantumZipper.H :=
  N5_3Fin.ext_unique b.changes.finite_toSet (N5_3.marks_finite _) (N25_6Fin.mean_spec hb)
    (N7_1F.mean_spec k _) ((N5_3.marks_finite (b.word k 0 0)).union b.changes.finite_toSet) fun x hx => by
      rw [N5_2Fin.word_heights hk.1 hb 0 0 fun h => hx (Or.inl h), zero_mul, add_zero, add_zero,
        (N5_2Fin.lim_eq_of_notMem hb fun h => hx (Or.inr h)).2]

/-- **Near a free root the mean has the boundary behaviour of `heights`.** -/
theorem mean_near {k c x ρ : ℝ} {b : Steps} (hb : b.valid)
    (hf : ∀ t : ℝ, |t - x| < ρ → t ≠ x → t ∉ b.changes ∧
      b.value t = (if t < x then -lam k else lam k) + c) {t : ℝ} (ht : |t - x| < ρ) :
    Tendsto (fun u => heights k c x u - b.mean u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hπ := Real.pi_pos
  have hm := N25_6Fin.mean_spec hb
  have him : ∀ u : ℂ, (u - (x : ℂ)).im = u.im := fun u => by simp
  have harg : ∀ u ∈ H, 0 ≤ (u - (x : ℂ)).arg ∧ (u - (x : ℂ)).arg ≤ π := fun u hu =>
    ⟨Complex.arg_nonneg_iff.2 (by rw [him]; exact le_of_lt (show 0 < u.im from hu)), Complex.arg_le_pi _⟩
  obtain ⟨B, hB⟩ := hm.2.1
  have hharm : InnerProductSpace.HarmonicOnNhd (fun u : ℂ => heights k c x u - b.mean u) H := fun u hu => by
    have hu0 : 0 < u.im := hu
    have h0 : AnalyticAt ℂ (fun z : ℂ => Complex.log (z - (x : ℂ))) u :=
      (analyticAt_id.sub analyticAt_const).clog
        (Complex.mem_slitPlane_iff.2 (Or.inr (show (u - (x : ℂ)).im ≠ 0 by rw [him]; exact hu0.ne')))
    have h1 : InnerProductSpace.HarmonicAt (fun z : ℂ => (Complex.log (z - (x : ℂ))).im) u := h0.harmonicAt_im
    have h2 : InnerProductSpace.HarmonicAt (fun _ : ℂ => c + lam k) u :=
      analyticAt_const.harmonicAt_re (f := fun _ => ((c + lam k : ℝ) : ℂ))
    have h3 := (h2.sub (h1.const_smul (c := 2 * lam k / π))).sub (hm.1 u hu)
    convert h3 using 1
    funext z
    show _ = c + lam k - 2 * lam k / π * (Complex.log (z - (x : ℂ))).im - b.mean z
    rw [Complex.log_im]; rfl
  refine HarmRemovable.tendsto_zero_of_finite (x := x) (ρ := ρ) (finite_singleton x)
    (hharm.mono inter_subset_right) (fun t _ _ => ⟨1, one_pos, |c + lam k| + 2 * |lam k| + B, fun z hz => ?_⟩)
    (fun y hy hyx => ?_) t (by have := abs_lt.1 ht; exact ⟨by linarith, by linarith⟩)
  · obtain ⟨a1, a2⟩ := harg z hz.2
    have b1 := hB z hz.2
    have b2 : |2 * lam k / π * (z - (x : ℂ)).arg| ≤ 2 * |lam k| := by
      rw [abs_mul, abs_div, abs_mul, abs_two, abs_of_pos hπ, abs_of_nonneg a1]
      calc 2 * |lam k| / π * (z - (x : ℂ)).arg ≤ 2 * |lam k| / π * π := by gcongr
        _ = _ := by field_simp
    calc |c + lam k - 2 * lam k / π * (z - (x : ℂ)).arg - b.mean z|
        ≤ |c + lam k - 2 * lam k / π * (z - (x : ℂ)).arg| + |b.mean z| := abs_sub _ _
      _ ≤ |c + lam k| + |2 * lam k / π * (z - (x : ℂ)).arg| + |b.mean z| := by
          linarith [abs_sub (c + lam k) (2 * lam k / π * (z - (x : ℂ)).arg)]
      _ ≤ _ := by linarith
  · have hyx' : y ≠ x := hyx
    obtain ⟨h1, h2⟩ := hf y (by rw [abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩) hyx'
    have h3 := hm.2.2 y h1
    have hsub : Tendsto (fun u : ℂ => u - (x : ℂ)) (𝓝[H] (y : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] ((y - x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [Complex.ofReal_sub]
        exact ((continuous_id.sub continuous_const).tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        show 0 ≤ (u - (x : ℂ)).im
        rw [him]; exact le_of_lt (show 0 < u.im from hu)
    have h4 : Tendsto (fun u : ℂ => (u - (x : ℂ)).arg) (𝓝[H] (y : ℂ)) (𝓝 (if y < x then π else 0)) := by
      split_ifs with h5
      · exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := ((y - x : ℝ) : ℂ))
          (by simpa using h5) (by simp)).comp hsub
      · have h5' : 0 < y - x := sub_pos.2 (lt_of_le_of_ne (not_lt.1 h5) hyx'.symm)
        have h6 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h5')).tendsto
        rw [Complex.arg_ofReal_of_nonneg h5'.le] at h6
        exact h6.comp (hsub.mono_right nhdsWithin_le_nhds)
    have h5 := ((tendsto_const_nhds (x := c + lam k)).sub (h4.const_mul (2 * lam k / π))).sub h3
    have e : c + lam k - 2 * lam k / π * (if y < x then π else 0) - b.value y = 0 := by
      rw [h2]; split_ifs
      · field_simp; ring
      · ring
    rw [e] at h5
    exact h5

/-- The data of the gate near its two roots. -/
theorem gate_near {k s α β : ℝ} (hs : s = 1 ∨ s = -1) :
    (∀ t : ℝ, |t - 0| < 1 / 4 → t ≠ 0 → t ∉ (gateOf k 0 s α β).steps.changes ∧
      (gateOf k 0 s α β).steps.value t = (if t < 0 then -lam k else lam k) + -α * chi k) ∧
    (∀ t : ℝ, |t - s| < 1 / 4 → t ≠ s → t ∉ (gateOf k 0 s α β).steps.changes ∧
      (gateOf k 0 s α β).steps.value t = (if t < s then -lam k else lam k) + -β * chi k) := by
  constructor
  · intro t ht h0
    have h1 := abs_lt.1 ht
    have h2 : ¬ 0 < (t - (0 + s) / 2) * (s - 0) := by rcases hs with rfl | rfl <;> linarith [h1.1, h1.2]
    refine ⟨?_, ?_⟩
    · simp only [gateOf, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨h0, ?_, ?_⟩ <;> rintro rfl <;> rcases hs with rfl | rfl <;> linarith [h1.1, h1.2]
    · simp only [gateOf, h2, ite_false]; ring
  · intro t ht h0
    have h1 := abs_lt.1 ht
    have h2 : 0 < (t - (0 + s) / 2) * (s - 0) := by rcases hs with rfl | rfl <;> linarith [h1.1, h1.2]
    refine ⟨?_, ?_⟩
    · simp only [gateOf, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, h0⟩ <;> rintro rfl <;> rcases hs with rfl | rfl <;> linarith [h1.1, h1.2]
    · simp only [gateOf, h2, ite_true]; ring

/-! ### The corridor -/

/-- The half-plane as a corridor from `0` to `s`, observed on `Rg s r n`. -/
def corr (s r : ℝ) (n : ℕ) (f : ℂ → ℂ) (a : ℂ → ℝ) : Corridor := ⟨hWin, win (Rg s r n), 0, s, f, a⟩

theorem contacts_cases {s r : ℝ} {n : ℕ} {f : ℂ → ℂ} {a : ℂ → ℝ} {x : ℝ}
    (hx : x ∈ (corr s r n f a).contacts) : |x| ≤ r ∨ |x - s| ≤ r :=
  closure_Rg_real (by
    have : (x : ℂ) ∈ closure (points (win (Rg s r n))) := hx
    rwa [points_win_Rg] at this)

theorem corr_fits {s r δ : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) (hrδ : r < δ) (n : ℕ) {V : Window} {f : ℂ → ℂ}
    {a : ℂ → ℝ} (hV : Greenian V) (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H (points V))
    (ha : Lift H f a) (hl : ∀ t : ℝ, |t| < δ ∨ |t - s| < δ → ∀ L ⊆ points V, IsCompact L →
      ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L) : (corr s r n f a).fits V := by
  have hsub : ∀ c : ℝ, (c = 0 ∨ c = s) → c ∈ interior (corr s r n f a).contacts := fun c hc => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [Ioo_mem_nhds (show c - r < c by linarith) (show c < c + r by linarith)] with x hx
    show (x : ℂ) ∈ closure (points (win (Rg s r n)))
    rw [points_win_Rg]
    have h1 : |x - c| < r := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine closure_near ?_
    rcases hc with rfl | rfl
    · left; simpa using h1
    · exact Or.inr h1
  refine ⟨hV, ⟨QuantumZipper.isOpen_H, (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩⟩,
    subset_rfl, ?_, ?_, inter_subset_right, ?_, ?_, hsub 0 (Or.inl rfl), hsub s (Or.inr rfl), hd, hi, hm, ha,
    fun x hx => ⟨δ - r, by linarith, inter_subset_right, fun t ht => hl t ?_⟩⟩
  · show IsRegion (points (win (Rg s r n)))
    rw [points_win_Rg]; exact ⟨isOpen_Rg s r n, connected_Rg hs hr n⟩
  · show IsCompact (closure (points (win (Rg s r n))))
    rw [points_win_Rg]; exact (isBounded_Rg hs n).isCompact_closure
  · show points (win (Rg s r n)) ⊆ H
    rw [points_win_Rg]; exact Rg_sub
  · show (0 : ℝ) ≠ s
    rcases hs with rfl | rfl <;> norm_num
  · rcases contacts_cases hx with h | h
    · have := abs_le.1 h
      exact Or.inl (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · have := abs_le.1 h
      exact Or.inr (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- **The field read through a chart is comparable with the field of the reference gate.** -/
theorem gate_comparison {k : ℝ} (hk : flowing k) {s : ℝ} (hs : s = 1 ∨ s = -1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ Ob : ℕ → Window,
      (∀ n, points (Ob n) ⊆ H ∧ IsConnected (points (Ob n)) ∧ points (Ob n) ⊆ points (Ob (n + 1))) ∧
      (∀ L : Set ℂ, IsCompact L → (∀ w ∈ L, 0 < w.im ∨ ∃ x : ℝ, w = x ∧ (|x| < δ / 2 ∨ |x - s| < δ / 2)) →
        ∃ n, L ∩ H ⊆ points (Ob n)) ∧
      ∀ (V : Window) (f : ℂ → ℂ) (a g : ℂ → ℝ) (α β : ℝ), Greenian V → Harmonic (points V) g →
        DifferentiableOn ℂ f H → InjOn f H → MapsTo f H (points V) → Lift H f a →
        (∀ t : ℝ, |t| < δ ∨ |t - s| < δ → ∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L) →
        (∀ t : ℝ, |t| < δ → Tendsto (fun u => g (f u) - chi k * a u - heights k (-α * chi k) 0 u)
          (𝓝[H] (t : ℂ)) (𝓝 0)) →
        (∀ t : ℝ, |t - s| < δ → Tendsto (fun u => g (f u) - chi k * a u - heights k (-β * chi k) s u)
          (𝓝[H] (t : ℂ)) (𝓝 0)) →
        ∀ n, Equivalent ((gffLaw V g).map (coordField (Ob n) f a (chi k)))
          ((gateOf k 0 s α β).steps.law.map (restrictField (Ob n))) := by
  have hr : 0 < 3 * δ / 4 := by linarith
  refine ⟨fun n => win (Rg s (3 * δ / 4) n), fun n => ?_, fun L hL h => ?_, ?_⟩
  · simp only [points_win_Rg]
    exact ⟨Rg_sub, connected_Rg hs hr n, Rg_mono s _ n.le_succ⟩
  · simp only [points_win_Rg]
    refine exhaust hr hL fun w hw => (h w hw).imp_right ?_
    rintro ⟨x, hx, h1 | h1⟩
    · exact ⟨x, hx, Or.inl (by linarith)⟩
    · exact ⟨x, hx, Or.inr (by linarith)⟩
  intro V f a g α β hV hg hd hi hm ha hl h0 h1 n
  have hv : (gateOf k 0 s α β).steps.valid :=
    (gateOf_valid (k := k) (α := α) (β := β) (show (0 : ℝ) ≠ s by rcases hs with rfl | rfl <;> norm_num)).1
  have hw := mean_word hk hv
  obtain ⟨n0, n1⟩ := gate_near (k := k) (α := α) (β := β) hs
  rw [law_word hk hv]
  refine N25_6Fin.corridors k hk (corr s (3 * δ / 4) n f a) V ((gateOf k 0 s α β).steps.word k 0 0) g
    (corr_fits hs hr (by linarith) n hV hd hi hm ha hl) (N5_2.word_ordered _ k 0 0) hg fun x hx => ?_
  refine ⟨δ / 4, by linarith, fun t ht => ?_⟩
  have key : ∀ (c : ℝ) (y : ℝ), Tendsto (fun u => g (f u) - chi k * a u - heights k c y u) (𝓝[H] (t : ℂ)) (𝓝 0) →
      Tendsto (fun u => heights k c y u - (gateOf k 0 s α β).steps.mean u) (𝓝[H] (t : ℂ)) (𝓝 0) →
      Tendsto (fun z => g (f z) - chi k * a z - ((gateOf k 0 s α β).steps.word k 0 0).mean k z)
        (𝓝[H] (t : ℂ)) (𝓝 0) := fun c y a1 a2 => by
    have a3 := a1.add a2
    rw [add_zero] at a3
    refine a3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← hw hu]; ring
  rcases contacts_cases hx with h | h
  · have h' := abs_le.1 h
    have t1 : |t| < δ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact key _ _ (h0 t t1) (mean_near hv n0 (by rw [sub_zero]; linarith))
  · have h' := abs_le.1 h
    have t1 : |t - s| < δ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact key _ _ (h1 t t1) (mean_near hv n1 (by linarith))

end IGBlueprint.Lib.N27_3K3
