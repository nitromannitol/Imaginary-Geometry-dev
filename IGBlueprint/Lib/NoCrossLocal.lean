import IGBlueprint.Lib.NoCrossDefs
import IGBlueprint.Lib.NoCrossLocalForm
import IGBlueprint.Lib.IGBLiftSegments

/-!
# Local facts at one meeting of two strands
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

variable {P g : ℝ} {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e e' : Side} {D D' : ℤ}

theorem exp_deck (m : ℤ) (w : ℂ) : Complex.exp (deck m w) = Complex.exp w := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  simp only [deck, fullTurn]
  push_cast
  ring

theorem up_zero (a : ℝ → ℂ) : up 0 a = a := by
  funext s
  simp [up, deck]

theorem up_up (m n : ℤ) (a : ℝ → ℂ) : up n (up m a) = up (m + n) a := by
  funext s
  simp only [up, deck]
  push_cast
  ring

/-! ### Inverses of increasing times -/

private theorem inv_mono {τ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hc : ContinuousOn τ (Icc c d))
    (hm : StrictMonoOn τ (Icc c d)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc (τ c) (τ d)) ∧ StrictMonoOn σ (Icc (τ c) (τ d)) ∧
      (∀ v ∈ Icc (τ c) (τ d), σ v ∈ Icc c d ∧ τ (σ v) = v) ∧ ∀ u ∈ Icc c d, σ (τ u) = u := by
  set σ := Function.invFunOn τ (Icc c d) with hσ
  have hsur : ∀ v ∈ Icc (τ c) (τ d), σ v ∈ Icc c d ∧ τ (σ v) = v := fun v hv => by
    have h : ∃ u ∈ Icc c d, τ u = v := intermediate_value_Icc hcd hc hv
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hmem : ∀ u ∈ Icc c d, τ u ∈ Icc (τ c) (τ d) := fun u hu =>
    ⟨hm.monotoneOn (left_mem_Icc.2 hcd) hu hu.1, hm.monotoneOn hu (right_mem_Icc.2 hcd) hu.2⟩
  have hleft : ∀ u ∈ Icc c d, σ (τ u) = u := fun u hu =>
    hm.injOn (hsur _ (hmem u hu)).1 hu (hsur _ (hmem u hu)).2
  refine ⟨σ, ?_, ?_, hsur, hleft⟩
  · refine continuousOn_iff_isClosed.2 fun K hK => ⟨τ '' (K ∩ Icc c d), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left hK).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed
    · ext v
      constructor
      · rintro ⟨hv, hvI⟩
        exact ⟨⟨σ v, ⟨hv, (hsur v hvI).1⟩, (hsur v hvI).2⟩, hvI⟩
      · rintro ⟨⟨u, hu, rfl⟩, hvI⟩
        refine ⟨?_, hvI⟩
        show σ (τ u) ∈ K
        rw [hleft u hu.2]
        exact hu.1
  · intro v1 h1 v2 h2 h12
    by_contra hn
    have := hm.monotoneOn (hsur v2 h2).1 (hsur v1 h1).1 (not_lt.1 hn)
    rw [(hsur v2 h2).2, (hsur v1 h1).2] at this
    exact absurd h12 (not_lt.2 this)

private theorem bef_swap (h : Bef a b s t) : Bef b a t s := by
  obtain ⟨w, τ, hw, hc, hm, hτ, hb⟩ := h
  have hcd : t - w ≤ t := by linarith
  obtain ⟨σ, h1, h2, h3, h4⟩ := inv_mono hcd hc hm
  have hlt : τ (t - w) < τ t := hm (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) (by linarith)
  rw [hτ] at h1 h2 h3 hlt
  have e : s - (s - τ (t - w)) = τ (t - w) := by ring
  refine ⟨s - τ (t - w), σ, by linarith, ?_, ?_, ?_, ?_⟩
  · rwa [e]
  · rwa [e]
  · rw [← hτ]
    exact h4 t (right_mem_Icc.2 hcd)
  · intro v hv
    rw [e] at hv
    rw [hb _ (h3 v hv).1, (h3 v hv).2]

private theorem aft_swap (h : Aft a b s t) : Aft b a t s := by
  obtain ⟨w, τ, hw, hc, hm, hτ, hb⟩ := h
  have hcd : t ≤ t + w := by linarith
  obtain ⟨σ, h1, h2, h3, h4⟩ := inv_mono hcd hc hm
  have hlt : τ t < τ (t + w) := hm (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) (by linarith)
  rw [hτ] at h1 h2 h3 hlt
  have e : s + (τ (t + w) - s) = τ (t + w) := by ring
  refine ⟨τ (t + w) - s, σ, by linarith, ?_, ?_, ?_, ?_⟩
  · rwa [e]
  · rwa [e]
  · rw [← hτ]
    exact h4 t (left_mem_Icc.2 hcd)
  · intro v hv
    rw [e] at hv
    rw [hb _ (h3 v hv).1, (h3 v hv).2]

private theorem befD_swap (h : BefD a b Sa Sb s t D) : BefD b a Sb Sa t s (-D) := by
  obtain ⟨w, τ, hw, hc, hm, hτ, hb, hS⟩ := h
  have hcd : t - w ≤ t := by linarith
  obtain ⟨σ, h1, h2, h3, h4⟩ := inv_mono hcd hc hm
  have hlt : τ (t - w) < τ t := hm (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) (by linarith)
  have hσs : σ s = t := by
    rw [← hτ]
    exact h4 t (right_mem_Icc.2 hcd)
  rw [hτ] at h1 h2 h3 hlt
  have e : s - (s - τ (t - w)) = τ (t - w) := by ring
  refine ⟨s - τ (t - w), σ, by linarith, ?_, ?_, hσs, ?_, ?_⟩
  · rwa [e]
  · rwa [e]
  · intro v hv
    rw [e] at hv
    rw [hb _ (h3 v hv).1, (h3 v hv).2]
  · intro v hv
    rw [e] at hv
    have hv' : v ∈ Icc (τ (t - w)) s := Ico_subset_Icc_self hv
    have hσ : σ v < t := by
      rw [← hσs]
      exact h2 hv' (right_mem_Icc.2 hlt.le) hv.2
    have := hS (σ v) ⟨(h3 v hv').1.1, hσ⟩
    rw [(h3 v hv').2] at this
    rw [this]
    push_cast
    ring

/-- A common arc before the meeting, seen from the other strand. -/
theorem bef_symm : Bef a b s t ↔ Bef b a t s := by
  exact ⟨bef_swap, bef_swap⟩

/-- An arrival from a side has no common arc before it. -/
theorem arr_nb (_h : a s = b t) (hA : Arr a b Sa Sb s t e D) : ¬Bef a b s t := by
  rintro ⟨w, τ, hw, hc, -, hτ, hb⟩
  obtain ⟨f, ⟨-, -, N, hN, -, him⟩, -, hfr, -⟩ := hA
  have hle : 𝓝[<] t ≤ 𝓝[Icc (t - w) t] t := by
    rw [nhdsWithin_Icc_eq_nhdsLE (by linarith : t - w < t)]
    exact nhdsWithin_mono _ Iio_subset_Iic_self
  have htend : Tendsto τ (𝓝[<] t) (𝓝 s) := by
    rw [← hτ]
    exact (hc t ⟨by linarith, le_rfl⟩).mono_left hle
  have hev : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo (t - w) t := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨u, hu, huN, huI⟩ := (hfr.and_eventually ((htend.eventually_mem hN).and hev)).exists
  rw [ht, hb u (Ioo_subset_Icc_self huI), him _ huN, mul_zero] at hu
  exact lt_irrefl _ hu

/-- A crossing has no common arc before it, because after a common arc the two strands go on together. -/
theorem crs_fresh (hs : 0 < s) (ht : 0 < t) (hO : Obeys P a b Sa Sb g) (h : a s = b t)
    (hC : Crs a b s t e) : ¬Bef a b s t := by
  intro hb
  obtain ⟨w, τ, hw, hc, -, hτ, hbu⟩ := ((hO s t hs ht h).1 hb).1
  obtain ⟨f, ⟨-, -, N, hN, -, him⟩, -, hfr⟩ := hC
  have hle : 𝓝[>] t ≤ 𝓝[Icc t (t + w)] t := by
    rw [nhdsWithin_Icc_eq_nhdsGE (by linarith : t < t + w)]
    exact nhdsWithin_mono _ Ioi_subset_Ici_self
  have htend : Tendsto τ (𝓝[>] t) (𝓝 s) := by
    rw [← hτ]
    exact (hc t ⟨le_rfl, by linarith⟩).mono_left hle
  have hev : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t (t + w) := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨u, hu, huN, huI⟩ := (hfr.and_eventually ((htend.eventually_mem hN).and hev)).exists
  rw [NoCross.ht, hbu u (Ioo_subset_Icc_self huI), him _ huN, mul_zero] at hu
  exact lt_irrefl _ hu

/-- Both strands moved by the same number of turns: the same points in every chart. -/
theorem crs_up (m : ℤ) : Crs (up m a) (up m b) s t e ↔ Crs a b s t e := by
  simp only [Crs, Str, ht, up, exp_deck]

theorem sec_up (m : ℤ) (h : Sec a Sa s) : Sec (up m a) Sa s := by
  obtain ⟨w, hw, hc, hi, hS, hA⟩ := h
  refine ⟨w, hw, ?_, ?_, hS, fun u v h1 h2 h3 => ?_⟩
  · exact hc.add continuousOn_const
  · intro u hu v hv huv
    exact hi hu hv (add_right_cancel huv)
  · have := hA u v h1 h2 h3
    simpa [up, deck] using this

/-! ### Both strands moved by the same number of turns -/

private theorem up_cancel (m : ℤ) (a : ℝ → ℂ) : up (-m) (up m a) = a := by
  rw [up_up, add_neg_cancel, up_zero]

private theorem expTurn_deck (m : ℤ) (u v : ℂ) :
    expTurn (deck m u) (deck m v) = expTurn u v + m * fullTurn := by
  have h1 : (deck m u = deck m v) = (u = v) := propext (by simp [deck])
  have h2 : deck m v - deck m u = v - u := by
    unfold deck
    ring
  have h3 : (deck m u).im = u.im + m * fullTurn := by
    simp [deck, mul_comm]
  unfold expTurn
  rw [h2, h3]
  simp only [h1]
  ring

private theorem lam_deck (f : Flattening) (m : ℤ) (u v : ℂ) :
    Lam f (deck m u) (deck m v) = Lam f u v + m * fullTurn := by
  unfold Lam
  rw [exp_deck, exp_deck, expTurn_deck]
  ring

private theorem bef_up (m : ℤ) : Bef (up m a) (up m b) s t ↔ Bef a b s t := by
  simp only [Bef, up, deck, add_left_inj]

private theorem aft_up (m : ℤ) : Aft (up m a) (up m b) s t ↔ Aft a b s t := by
  simp only [Aft, up, deck, add_left_inj]

private theorem befD_up (m : ℤ) : BefD (up m a) (up m b) Sa Sb s t D ↔ BefD a b Sa Sb s t D := by
  simp only [BefD, up, deck, add_left_inj]

private theorem free_up (m : ℤ) : Free (up m a) (up m b) s t ↔ Free a b s t := by
  simp only [Free, aft_up]

private theorem onS_up (m : ℤ) : OnS (up m a) (up m b) s t e ↔ OnS a b s t e := by
  simp only [OnS, Str, ht, up, exp_deck]

private theorem arr_up_of (m : ℤ) (h : Arr a b Sa Sb s t e D) :
    Arr (up m a) (up m b) Sa Sb s t e D := by
  obtain ⟨f, hs, h1, h2, k, n, hD, hk, hn⟩ := h
  refine ⟨f, ?_, ?_, ?_, k + m, n + m, by omega, ?_, ?_⟩
  · simpa only [Str, up, exp_deck] using hs
  · simpa only [ht, up, exp_deck] using h1
  · simpa only [ht, up, exp_deck] using h2
  · refine hk.mono fun u hu => ?_
    simp only [up]
    rw [lam_deck]
    push_cast
    linarith
  · refine hn.mono fun u hu => ?_
    simp only [up]
    rw [lam_deck, exp_deck]
    push_cast
    linarith

private theorem arr_up (m : ℤ) : Arr (up m a) (up m b) Sa Sb s t e D ↔ Arr a b Sa Sb s t e D := by
  refine ⟨fun h => ?_, arr_up_of m⟩
  have := arr_up_of (-m) h
  rwa [up_cancel, up_cancel] at this

private theorem rule_up (m : ℤ) (h : MeetRule P a b Sa Sb g s t) :
    MeetRule P (up m a) (up m b) Sa Sb g s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, D, hA⟩ := h.ex
    exact ⟨e, D, (arr_up m).2 hA⟩
  · exact fun e D hA => h.low e D ((arr_up m).1 hA)
  · exact fun e D hA hd => (crs_up m).2 (h.neg e D ((arr_up m).1 hA) hd)
  · exact fun e D hA hd => (aft_up m).2 (h.zero e D ((arr_up m).1 hA) hd)
  · intro e D hA hd
    have := h.pos e D ((arr_up m).1 hA) hd
    exact ⟨(onS_up m).2 this.1, (free_up m).2 this.2⟩
  · intro e hC
    obtain ⟨D, hA, hd⟩ := h.crs e ((crs_up m).1 hC)
    exact ⟨D, (arr_up m).2 hA, hd⟩

/-- One order of a meeting, both strands moved by the same number of turns. -/
theorem oneWay_up (m : ℤ) (h : OneWay P a b Sa Sb g s t) : OneWay P (up m a) (up m b) Sa Sb g s t := by
  refine ⟨fun hb => ?_, fun hn => rule_up m (h.2 fun hb => hn ((bef_up m).2 hb))⟩
  obtain ⟨h1, D, h2, h3⟩ := h.1 ((bef_up m).1 hb)
  exact ⟨(aft_up m).2 h1, D, (befD_up m).2 h2, h3⟩

theorem obeys_mk (h1 : ∀ s t, 0 < s → 0 < t → a s = b t → OneWay P a b Sa Sb g s t)
    (h2 : ∀ s t, 0 < s → 0 < t → a s = b t → OneWay P b a Sb Sa (-g) t s) : Obeys P a b Sa Sb g :=
  fun s t hs ht h => ⟨(h1 s t hs ht h).1, fun hn =>
    ⟨(h1 s t hs ht h).2 hn, (h2 s t hs ht h).2 fun hb => hn (bef_symm.2 hb)⟩⟩

/-- The other order. -/
theorem obeys_symm (h : Obeys P a b Sa Sb g) : Obeys P b a Sb Sa (-g) := by
  intro s t hs ht hm
  have H := h t s ht hs hm.symm
  refine ⟨fun hb => ?_, fun hn => ?_⟩
  · obtain ⟨h1, D, h2, h3⟩ := H.1 (bef_swap hb)
    refine ⟨aft_swap h1, -D, befD_swap h2, ?_⟩
    push_cast
    linarith
  · have R := H.2 fun hb => hn (bef_swap hb)
    exact ⟨R.2, by rw [neg_neg]; exact R.1⟩

/-- Both strands moved by the same number of turns. -/
theorem obeys_up (m : ℤ) (h : Obeys P a b Sa Sb g) : Obeys P (up m a) (up m b) Sa Sb g := by
  intro s t hs ht hm
  have hm' : a s = b t := by
    simpa only [up, deck, add_left_inj] using hm
  have H := h s t hs ht hm'
  refine ⟨fun hb => ?_, fun hn => ?_⟩
  · obtain ⟨h1, D, h2, h3⟩ := H.1 ((bef_up m).1 hb)
    exact ⟨(aft_up m).2 h1, D, (befD_up m).2 h2, h3⟩
  · have R := H.2 fun hb => hn ((bef_up m).2 hb)
    exact ⟨rule_up m R.1, rule_up m R.2⟩

/-- Every two strands of two lines, on admissible lifts. -/
theorem obeys_all {β c : ℝ} {x y : ℝ → ℂ} {Sx Sy : ℝ → ℝ → ℝ} (h : Lines P β c x y Sx Sy) (i j : Bool × ℤ)
    (hij : Adm β (i.2 - j.2)) :
    Obeys P (cv x y i) (cv x y j) (sl Sx Sy i) (sl Sx Sy j) (hgt P β c j - hgt P β c i) := by
  obtain ⟨bi, m⟩ := i
  obtain ⟨bj, n⟩ := j
  change Adm β (m - n) at hij
  have hmn : m - n + n = m := sub_add_cancel m n
  cases bi <;> cases bj <;> simp only [cv, sl, hgt, Bool.false_eq_true, ite_false, ite_true]
  · have H := obeys_up n (h.lx.rule (m - n) hij)
    rw [up_up, hmn] at H
    have e : (0 - (n : ℝ) * (P + β)) - (0 - (m : ℝ) * (P + β)) = ((m - n : ℤ) : ℝ) * (P + β) := by
      push_cast
      ring
    rw [e]
    exact H
  · have H := obeys_up n (h.rule (m - n) hij)
    rw [up_up, hmn] at H
    have e : (c - (n : ℝ) * (P + β)) - (0 - (m : ℝ) * (P + β)) =
        c + ((m - n : ℤ) : ℝ) * (P + β) := by
      push_cast
      ring
    rw [e]
    exact H
  · have hij' : Adm β (n - m) := hij.imp (fun h0 => by omega) id
    have H := obeys_up m (h.rule (n - m) hij')
    rw [up_up, sub_add_cancel] at H
    have e : (0 - (n : ℝ) * (P + β)) - (c - (m : ℝ) * (P + β)) =
        -(c + ((n - m : ℤ) : ℝ) * (P + β)) := by
      push_cast
      ring
    rw [e]
    exact obeys_symm H
  · have H := obeys_up n (h.ly.rule (m - n) hij)
    rw [up_up, hmn] at H
    have e : (c - (n : ℝ) * (P + β)) - (c - (m : ℝ) * (P + β)) = ((m - n : ℤ) : ℝ) * (P + β) := by
      push_cast
      ring
    rw [e]
    exact H

/-- The two lines in the other order. -/
theorem lines_symm {β c : ℝ} {x y : ℝ → ℂ} {Sx Sy : ℝ → ℝ → ℝ} (h : Lines P β c x y Sx Sy) :
    Lines P β (-c) y x Sy Sx := by
  have hdeck : ∀ (k : ℤ) (z z' : ℂ), deck k z = z' → deck (-k) z' = z := by
    intro k z z' hz
    rw [← hz]
    unfold deck
    push_cast
    ring
  refine ⟨h.pos, h.ly, h.lx, fun m hm => ?_, fun m t ht he => ?_, fun m s hs he => ?_⟩
  · have H := obeys_all h (true, m) (false, 0) (by simpa using hm)
    simp only [cv, sl, hgt, Bool.false_eq_true, ite_false, ite_true, up_zero] at H
    have e : (0 - ((0 : ℤ) : ℝ) * (P + β)) - (c - (m : ℝ) * (P + β)) = -c + m * (P + β) := by
      push_cast
      ring
    rw [e] at H
    exact H
  · exact h.starty (-m) t ht (hdeck m _ _ he)
  · exact h.startx (-m) s hs (hdeck m _ _ he)




theorem opp_sign (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

/-! ### Changing the chart -/

private theorem exp_near {z z' : ℂ} (h : Complex.exp z = Complex.exp z') (hn : ‖z - z'‖ < 1) : z = z' := by
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e1 : z - z' = n * (2 * π * Complex.I) := by rw [hn']; ring
  have e2 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
    rw [norm_mul, Complex.norm_intCast]
    simp [abs_of_pos Real.pi_pos]
  rw [e1, e2] at hn
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith [Real.pi_gt_three]
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn', h2]
  simp

private theorem argOf_inv' {y : ℝ} {c : ℂ} (hc : ArgOf y c) : ArgOf (-y) c⁻¹ := by
  have hn : cis (-y) = (cis y)⁻¹ := by
    unfold cis
    push_cast
    rw [neg_mul, Complex.exp_neg]
  refine ⟨inv_ne_zero hc.1, ?_⟩
  calc c⁻¹ = ((‖c‖ : ℂ) * cis y)⁻¹ := congrArg (·⁻¹) hc.2
    _ = (‖c⁻¹‖ : ℂ) * cis (-y) := by rw [mul_inv, hn, norm_inv, Complex.ofReal_inv]

private theorem argOf_div' {x y : ℝ} {z c : ℂ} (hz : ArgOf x z) (hc : ArgOf y c) : ArgOf (x - y) (z / c) := by
  have := IGBlueprint.Lib.N27_3Fin.argOf_mul hz (argOf_inv' hc)
  rwa [← sub_eq_add_neg, ← div_eq_mul_inv] at this

private theorem icc_of {s : ℝ} {p : ℝ → Prop} (h : ∀ᶠ u in 𝓝 s, p u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, s - δ ≤ u → u ≤ s + δ → p u := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, by positivity, fun u h1 h2 => H ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Along the straightened strand the chart is real, negative before and positive after the time `s`. -/
private theorem str_near {f : Flattening} (hf : Str f a s) :
    ∀ᶠ u in 𝓝 s, (f.F (Complex.exp (a u))).im = 0 ∧ (s < u → 0 < (f.F (Complex.exp (a u))).re) ∧
      (u < s → (f.F (Complex.exp (a u))).re < 0) := by
  obtain ⟨-, h0, N, hN, hm, hi⟩ := hf
  filter_upwards [hN] with u hu
  have hs : s ∈ N := mem_of_mem_nhds hN
  have z : (f.F (Complex.exp (a s))).re = 0 := by rw [h0, Complex.zero_re]
  exact ⟨hi u hu, fun h => z ▸ hm hs hu h, fun h => z ▸ hm hu hs h⟩

private theorem side_sign (e : Side) {x y : ℝ} (h1 : 0 < x → 0 < y) (h2 : x < 0 → y < 0) (h3 : x = 0 → y = 0) :
    (0 ≤ -e.sign * x → 0 ≤ -e.sign * y) ∧ (0 < -e.sign * x → 0 < -e.sign * y) := by
  rcases lt_trichotomy x 0 with h | h | h
  · have := h2 h
    cases e <;> simp only [Side.sign] <;> constructor <;> intro k <;> linarith
  · have := h3 h
    cases e <;> simp only [Side.sign] <;> constructor <;> intro k <;> linarith
  · have := h1 h
    cases e <;> simp only [Side.sign] <;> constructor <;> intro k <;> linarith

/-- Two charts which straighten one strand at one time: near the point they have the same sides, and their lifts
differ by the difference of the half plane arguments and a constant. -/
private theorem chart_change (hac : ∃ δ : ℝ, 0 < δ ∧ ContinuousOn a (Icc (s - δ) (s + δ))) {f0 f : Flattening}
    (h0 : Str f0 a s) (h1 : Str f a s) :
    ∃ r : ℝ, 0 < r ∧ ∃ k : ℤ,
      (∀ w : ℂ, ‖w‖ < r → (0 < w.im → 0 < (f.F (f0.F.symm w)).im) ∧ (w.im < 0 → (f.F (f0.F.symm w)).im < 0) ∧
        (w.im = 0 → (f.F (f0.F.symm w)).im = 0)) ∧
      ∀ (e : Side) (w : ℂ), ‖w‖ < r → w ≠ 0 → 0 ≤ -(e.sign * w.im) →
        f.L (Complex.exp (a s)) (f0.F.symm w) - f0.L (Complex.exp (a s)) (f0.F.symm w) =
          Flattening.halfArg e (-(f.F (f0.F.symm w))) - Flattening.halfArg e (-w) + k * fullTurn := by
  set p := Complex.exp (a s) with hp
  set T : ℂ → ℂ := fun w => f.F (f0.F.symm w) with hT
  have Tc : Continuous T := f.F.continuous.comp f0.F.symm.continuous
  have q0 : f0.F.symm 0 = p := by
    rw [← h0.2.1]
    exact f0.F.symm_apply_apply p
  have T0 : T 0 = 0 := by
    show f.F (f0.F.symm 0) = 0
    rw [q0]
    exact h1.2.1
  have Tinj : Function.Injective T := f.F.injective.comp f0.F.symm.injective
  have qne : ∀ w : ℂ, w ≠ 0 → p ≠ f0.F.symm w := fun w hw h => hw (f0.F.symm.injective (h.symm.trans q0.symm))
  -- the real arc
  obtain ⟨δ, hδ, hcont⟩ := hac
  obtain ⟨δ0, hδ0, H0⟩ := icc_of (str_near h0)
  obtain ⟨δ1, hδ1, H1⟩ := icc_of (str_near h1)
  set η := min δ (min δ0 δ1) with hη
  have hη0 : 0 < η := lt_min hδ (lt_min hδ0 hδ1)
  have le0 : η ≤ δ := min_le_left _ _
  have le1 : η ≤ δ0 := (min_le_right _ _).trans (min_le_left _ _)
  have le2 : η ≤ δ1 := (min_le_right _ _).trans (min_le_right _ _)
  have Ic : ContinuousOn a (Icc (s - η) (s + η)) := hcont.mono (Icc_subset_Icc (by linarith) (by linarith))
  have Zc : ∀ g : Flattening, ContinuousOn (fun u => (g.F (Complex.exp (a u))).re) (Icc (s - η) (s + η)) :=
    fun g => Complex.continuous_re.comp_continuousOn
      (g.F.continuous.comp_continuousOn (Complex.continuous_exp.comp_continuousOn Ic))
  have K0 : ∀ u, s - η ≤ u → u ≤ s + η → _ := fun u h h' => H0 u (by linarith) (by linarith)
  have K1 : ∀ u, s - η ≤ u → u ≤ s + η → _ := fun u h h' => H1 u (by linarith) (by linarith)
  have l0 := (K0 (s - η) le_rfl (by linarith)).2.2 (by linarith)
  have r0 := (K0 (s + η) (by linarith) le_rfl).2.1 (by linarith)
  have l1 := (K1 (s - η) le_rfl (by linarith)).2.2 (by linarith)
  have r1 := (K1 (s + η) (by linarith) le_rfl).2.1 (by linarith)
  set ρ0 := min (min (-(f0.F (Complex.exp (a (s - η)))).re) (f0.F (Complex.exp (a (s + η)))).re)
    (min (-(f.F (Complex.exp (a (s - η)))).re) (f.F (Complex.exp (a (s + η)))).re) with hρ0
  have ρ00 : 0 < ρ0 := lt_min (lt_min (by linarith) r0) (lt_min (by linarith) r1)
  have onto : ∀ g : Flattening, (∀ u, s - η ≤ u → u ≤ s + η → (g.F (Complex.exp (a u))).im = 0) →
      ρ0 ≤ -(g.F (Complex.exp (a (s - η)))).re → ρ0 ≤ (g.F (Complex.exp (a (s + η)))).re →
      ∀ z : ℂ, z.im = 0 → ‖z‖ < ρ0 → ∃ u, s - η ≤ u ∧ u ≤ s + η ∧ g.F (Complex.exp (a u)) = z := by
    intro g hi hl hr z hz hn
    have hz' := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm z) hn)
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith : s - η ≤ s + η) (Zc g)
      (show z.re ∈ Icc _ _ from ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
    refine ⟨u, hu.1, hu.2, Complex.ext hue ?_⟩
    rw [hi u hu.1 hu.2, hz]
  have onto0 := onto f0 (fun u h h' => (K0 u h h').1) ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
  have onto1 := onto f (fun u h h' => (K1 u h h').1) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  have TZ : ∀ u, T (f0.F (Complex.exp (a u))) = f.F (Complex.exp (a u)) := fun u => by
    show f.F (f0.F.symm (f0.F _)) = _
    rw [f0.F.symm_apply_apply]
  obtain ⟨r1', hr1, Hr⟩ : ∃ r1' : ℝ, 0 < r1' ∧ ∀ w : ℂ, ‖w‖ < r1' → ‖T w‖ < ρ0 := by
    obtain ⟨ε, hε, H⟩ := Metric.continuousAt_iff.1 (Tc.continuousAt (x := 0)) ρ0 ρ00
    refine ⟨ε, hε, fun w hw => ?_⟩
    have := H (show dist w 0 < ε by rwa [dist_zero_right])
    rwa [T0, dist_zero_right] at this
  set r := min r1' ρ0 with hr
  have r00 : 0 < r := lt_min hr1 ρ00
  have rr : r ≤ r1' := min_le_left _ _
  have rρ : r ≤ ρ0 := min_le_right _ _
  have real_real : ∀ w : ℂ, ‖w‖ < r → w.im = 0 → (T w).im = 0 ∧ (0 < w.re → 0 < (T w).re) ∧
      (w.re < 0 → (T w).re < 0) := by
    intro w hw hi
    obtain ⟨u, hu1, hu2, hue⟩ := onto0 w hi (lt_of_lt_of_le hw rρ)
    have e : T w = f.F (Complex.exp (a u)) := by rw [← hue, TZ]
    have z0 : (f0.F (Complex.exp (a s))).re = 0 := by
      show (f0.F p).re = 0
      rw [h0.2.1, Complex.zero_re]
    refine ⟨by rw [e]; exact (K1 u hu1 hu2).1, fun h => ?_, fun h => ?_⟩
    · have : s < u := by
        by_contra hc
        rcases lt_or_eq_of_le (not_lt.1 hc) with h' | h'
        · have := (K0 u hu1 hu2).2.2 h'
          rw [hue] at this
          linarith
        · have : w.re = 0 := by
            rw [← hue, h']
            exact z0
          linarith
      rw [e]
      exact (K1 u hu1 hu2).2.1 this
    · have : u < s := by
        by_contra hc
        rcases lt_or_eq_of_le (not_lt.1 hc) with h' | h'
        · have := (K0 u hu1 hu2).2.1 h'
          rw [hue] at this
          linarith
        · have : w.re = 0 := by
            rw [← hue, ← h']
            exact z0
          linarith
      rw [e]
      exact (K1 u hu1 hu2).2.2 this
  have im_iff : ∀ w : ℂ, ‖w‖ < r → (T w).im = 0 → w.im = 0 := by
    intro w hw hi
    obtain ⟨u, h1', h2', hue⟩ := onto1 (T w) hi (Hr w (lt_of_lt_of_le hw rr))
    rw [← TZ] at hue
    rw [← Tinj hue]
    exact (K0 u h1' h2').1
  -- the difference of the two lifts
  set d : ℂ → ℝ := fun w => f.L p (f0.F.symm w) - f0.L p (f0.F.symm w) with hd
  have dArg : ∀ w : ℂ, w ≠ 0 → ArgOf (d w) (T w / w) := by
    intro w hw
    have hq := qne w hw
    have a1 := (h1.1.2 p (mem_univ _) (f0.F.symm w) (mem_univ _) hq).1
    have a0 := (h0.1.2 p (mem_univ _) (f0.F.symm w) (mem_univ _) hq).1
    rw [h1.2.1, sub_zero] at a1
    rw [h0.2.1, sub_zero, f0.F.apply_symm_apply] at a0
    have := argOf_div' a1 a0
    rwa [div_div_div_cancel_right₀ (sub_ne_zero.2 hq.symm)] at this
  have Lc : ∀ g : Flattening, PairLift univ g.F g.L → ContinuousOn (fun w => g.L p (f0.F.symm w)) {w : ℂ | w ≠ 0} := by
    intro g hg
    exact hg.1.comp (f := fun w : ℂ => (p, f0.F.symm w)) (continuousOn_const.prodMk f0.F.symm.continuous.continuousOn)
      fun w hw => ⟨mem_univ _, mem_univ _, qne w hw⟩
  have dc : ContinuousOn d {w : ℂ | w ≠ 0} := (Lc f h1.1).sub (Lc f0 h0.1)
  -- a half circle
  set ρ := r / 2 with hρ
  have ρp : 0 < ρ := half_pos r00
  have ρr : ρ < r := half_lt_self r00
  set c : ℝ → ℂ := fun θ => (ρ : ℂ) * cis θ with hc
  have cc : Continuous c := by
    simp only [hc, cis]
    fun_prop
  have cn : ∀ θ, ‖c θ‖ = ρ := fun θ => by
    simp [hc, cis, Complex.norm_exp_ofReal_mul_I, abs_of_pos ρp]
  have c0 : ∀ θ, c θ ≠ 0 := fun θ h => by
    have := cn θ
    rw [h, norm_zero] at this
    exact ρp.ne this
  have cim : ∀ θ, (c θ).im = ρ * Real.sin θ := fun θ => by
    simp [hc, cis, Complex.exp_mul_I, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im]
  have cre : (c 0) = (ρ : ℂ) := by simp [hc, cis]
  have cpi : c π = ((-ρ : ℝ) : ℂ) := by simp [hc, cis, Complex.exp_pi_mul_I]
  have cmpi : c (-π) = ((-ρ : ℝ) : ℂ) := by
    simp [hc, cis, Complex.exp_neg, Complex.exp_pi_mul_I]
  set H : ℝ → ℝ := fun θ => d (c θ) + θ with hH
  have Hc : Continuous H := (dc.comp_continuous cc c0).add continuous_id
  have HA : ∀ θ, ArgOf (H θ) (T (c θ)) := fun θ => by
    have hθ : ArgOf θ (c θ) := ⟨c0 θ, by rw [cn θ]; try rfl⟩
    have := IGBlueprint.Lib.N27_3Fin.argOf_mul (dArg _ (c0 θ)) hθ
    rwa [div_mul_cancel₀ _ (c0 θ)] at this
  have sgn : ∀ S : Set ℂ, IsPreconnected S → (∀ w ∈ S, (T w).im ≠ 0) → ∀ w1 ∈ S, ∀ w2 ∈ S,
      0 < (T w1).im → 0 < (T w2).im := by
    intro S hS hne w1 hw1 w2 hw2 h
    by_contra hcon
    have h2 : (T w2).im < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hne w2 hw2)
    obtain ⟨w, hw, he⟩ := hS.intermediate_value hw2 hw1
      ((Complex.continuous_im.comp Tc).continuousOn) (show (0 : ℝ) ∈ Icc _ _ from ⟨h2.le, h.le⟩)
    exact hne w hw he
  -- each open half disc goes to one side
  have half : ∀ S : Set ℂ, IsPreconnected S → (∀ w ∈ S, ‖w‖ < r ∧ w.im ≠ 0) → ∀ w0 ∈ S,
      ∃ e : Side, ∀ w ∈ S, 0 < e.sign * (T w).im := by
    intro S hS hSm w0 hw0
    have hne : ∀ w ∈ S, (T w).im ≠ 0 := fun w hw h => (hSm w hw).2 (im_iff w (hSm w hw).1 h)
    rcases lt_or_gt_of_ne (hne w0 hw0) with h | h
    · refine ⟨Side.left, fun w hw => ?_⟩
      have : (T w).im < 0 := by
        rcases lt_or_gt_of_ne (hne w hw) with h' | h'
        · exact h'
        · exact absurd (sgn S hS hne w hw w0 hw0 h') (not_lt.2 h.le)
      simp only [Side.sign]
      linarith
    · refine ⟨Side.right, fun w hw => ?_⟩
      have := sgn S hS hne w0 hw0 w hw h
      simp only [Side.sign]
      linarith
  have Uc : IsPreconnected {w : ℂ | ‖w‖ < r ∧ 0 < w.im} := by
    have : {w : ℂ | ‖w‖ < r ∧ 0 < w.im} = Metric.ball 0 r ∩ {w : ℂ | 0 < w.im} := by
      ext w
      simp
    rw [this]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have Dc : IsPreconnected {w : ℂ | ‖w‖ < r ∧ w.im < 0} := by
    have : {w : ℂ | ‖w‖ < r ∧ w.im < 0} = Metric.ball 0 r ∩ {w : ℂ | w.im < 0} := by
      ext w
      simp
    rw [this]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hsin : 0 < ρ * Real.sin (π / 2) := by simpa using ρp
  obtain ⟨eu, Eu⟩ := half _ Uc (fun w hw => ⟨hw.1, hw.2.ne'⟩) (c (π / 2))
    ⟨by rw [cn]; exact ρr, by rw [cim]; exact hsin⟩
  obtain ⟨el, El⟩ := half _ Dc (fun w hw => ⟨hw.1, hw.2.ne⟩) (c (-(π / 2)))
    ⟨by rw [cn]; exact ρr, by rw [cim, Real.sin_neg]; linarith⟩
  have Tρ := real_real (ρ : ℂ) (by simpa [abs_of_pos ρp] using ρr) (by simp)
  have Tmρ := real_real ((-ρ : ℝ) : ℂ) (by simpa [abs_of_pos ρp] using ρr) (Complex.ofReal_im _)
  have Tρp : 0 < (T (ρ : ℂ)).re := Tρ.2.1 (by simpa using ρp)
  have Tmn : (T ((-ρ : ℝ) : ℂ)).re < 0 := Tmρ.2.2 (by rw [Complex.ofReal_re]; linarith)
  have eρ : T (ρ : ℂ) = (((T (ρ : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [Tρ.1])
  have emρ : T ((-ρ : ℝ) : ℂ) = (((T ((-ρ : ℝ) : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact Tmρ.1)
  have arc : ∀ (e : Side) (θ1 θ2 : ℝ), θ1 ≤ θ2 → (∀ θ ∈ Icc θ1 θ2, 0 ≤ e.sign * (T (c θ)).im) →
      H θ2 - H θ1 = Flattening.halfArg e (T (c θ2)) - Flattening.halfArg e (T (c θ1)) := by
    intro e θ1 θ2 h12 hs
    have hcA : ContinuousOn (fun θ => Flattening.halfArg e (T (c θ))) (Icc θ1 θ2) :=
      (IGBlueprint.Lib.N27_5Fin.halfArg_contOn e).comp (f := fun θ => T (c θ)) (Tc.comp cc).continuousOn
        fun θ hθ => ⟨hs θ hθ, (HA θ).1⟩
    have := IGBlueprint.LiftSegments.diff_const (w := fun θ => T (c θ)) isPreconnected_Icc Hc.continuousOn hcA
      (fun θ _ => HA θ) (fun θ _ => IGBlueprint.Lib.N27_5Fin.argOf_halfArg e (HA θ).1)
      (right_mem_Icc.2 h12) (left_mem_Icc.2 h12)
    linarith
  have up_side : ∀ θ ∈ Icc (0 : ℝ) π, 0 ≤ eu.sign * (T (c θ)).im := by
    intro θ hθ
    rcases (Real.sin_nonneg_of_mem_Icc hθ).lt_or_eq with h | h
    · exact (Eu _ ⟨by rw [cn]; exact ρr, by rw [cim]; exact mul_pos ρp h⟩).le
    · have := (real_real (c θ) (by rw [cn]; exact ρr) (by rw [cim, ← h, mul_zero])).1
      rw [this, mul_zero]
  have down_side : ∀ θ ∈ Icc (-π) (0 : ℝ), 0 ≤ el.sign * (T (c θ)).im := by
    intro θ hθ
    have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1
    rcases hs.lt_or_eq with h | h
    · exact (El _ ⟨by rw [cn]; exact ρr, by rw [cim]; exact mul_neg_of_pos_of_neg ρp h⟩).le
    · have := (real_real (c θ) (by rw [cn]; exact ρr) (by rw [cim, h, mul_zero])).1
      rw [this, mul_zero]
  have A1 := arc eu 0 π Real.pi_pos.le up_side
  have A2 := arc el (-π) 0 (by linarith [Real.pi_pos]) down_side
  have pos0 : ∀ e : Side, Flattening.halfArg e (T (ρ : ℂ)) = 0 := fun e => by
    rw [eρ]
    exact IGBlueprint.LiftSegments.halfArg_of_pos e Tρp
  have neg0 : ∀ e : Side, Flattening.halfArg e (T ((-ρ : ℝ) : ℂ)) = e.sign * π := fun e => by
    rw [emρ]
    exact IGBlueprint.LiftSegments.halfArg_of_neg e Tmn
  rw [cpi, cre, neg0, pos0] at A1
  rw [cmpi, cre, neg0, pos0] at A2
  have loop : H π - H (-π) = 2 * π := by
    simp only [hH, cpi, cmpi]
    ring
  have both : (eu.sign - el.sign) * π = 2 * π := by linear_combination loop - A1 - A2
  have both' : eu.sign - el.sign = 2 := mul_right_cancel₀ Real.pi_ne_zero both
  have heu : eu = Side.right ∧ el = Side.left := by
    revert both'
    cases eu <;> cases el <;> norm_num [Side.sign]
  have signs : ∀ w : ℂ, ‖w‖ < r → (0 < w.im → 0 < (T w).im) ∧ (w.im < 0 → (T w).im < 0) ∧
      (w.im = 0 → (T w).im = 0) := by
    intro w hw
    refine ⟨fun h => ?_, fun h => ?_, fun h => (real_real w hw h).1⟩
    · have := Eu w ⟨hw, h⟩
      rw [heu.1] at this
      simpa [Side.sign] using this
    · have := El w ⟨hw, h⟩
      rw [heu.2] at this
      simpa [Side.sign] using this
  -- the constant
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d (ρ : ℂ) = k * fullTurn := by
    have hpos : T (ρ : ℂ) / (ρ : ℂ) = (((T (ρ : ℂ)).re / ρ : ℝ) : ℂ) := by
      exact (congrArg (· / (ρ : ℂ)) eρ).trans (Complex.ofReal_div _ _).symm
    have a1 := dArg (ρ : ℂ) (Complex.ofReal_ne_zero.2 ρp.ne')
    have a2 := IGBlueprint.Lib.N27_3Fin.argOf_arg a1.1
    rw [show (T (ρ : ℂ) / (ρ : ℂ)).arg = 0 by
      rw [hpos]; exact Complex.arg_ofReal_of_nonneg (div_pos Tρp ρp).le] at a2
    obtain ⟨k, hk⟩ := IGBlueprint.Lib.N27_3Fin.argOf_diff a1 a2
    exact ⟨k, by rwa [sub_zero] at hk⟩
  refine ⟨r, r00, k, signs, fun e w hw hw0 hs => ?_⟩
  set I : Set ℝ := e.select (Icc 0 π) (Icc (-π) 0) with hI
  set V : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) * cis q.2) '' (Ioo 0 r ×ˢ I) with hV
  have Vc : IsPreconnected V := by
    refine IsPreconnected.image (isPreconnected_Ioo.prod ?_) _ (by unfold cis; fun_prop)
    cases e
    exacts [show IsPreconnected (Icc (0 : ℝ) π) from isPreconnected_Icc,
      show IsPreconnected (Icc (-π) (0 : ℝ)) from isPreconnected_Icc]
  have Vm : ∀ z ∈ V, ‖z‖ < r ∧ z ≠ 0 ∧ 0 ≤ -(e.sign * z.im) := by
    rintro z ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩
    dsimp only
    have hn : ‖(x : ℂ) * cis θ‖ = x := by
      simp [cis, Complex.norm_exp_ofReal_mul_I, abs_of_pos hx.1]
    have him : ((x : ℂ) * cis θ).im = x * Real.sin θ := by
      simp [cis, Complex.exp_mul_I, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im]
    refine ⟨by rw [hn]; exact hx.2, fun h => ?_, ?_⟩
    · rw [h, norm_zero] at hn
      exact hx.1.ne hn
    · rw [him]
      cases e
      · have h : (0 : ℝ) ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
        have := mul_nonneg hx.1.le h
        simp only [Side.sign]
        linarith
      · have hθ' : θ ∈ Icc (-π) (0 : ℝ) := hθ
        have h : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ'.2 hθ'.1
        have := mul_nonpos_of_nonneg_of_nonpos hx.1.le h
        simp only [Side.sign]
        linarith
  have mem : ∀ z : ℂ, ‖z‖ < r → z ≠ 0 → 0 ≤ -(e.sign * z.im) → z ∈ V := by
    intro z hz hz0 hzs
    refine ⟨(‖z‖, Flattening.halfArg e.opp z), ⟨⟨norm_pos_iff.2 hz0, hz⟩, ?_⟩, ?_⟩
    · cases e
      · have h : (0 : ℝ) ≤ z.im := by simpa [Side.sign] using hzs
        show z.arg ∈ Icc (0 : ℝ) π
        exact ⟨Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi z⟩
      · have h : z.im ≤ 0 := by simpa [Side.sign] using hzs
        have h' : 0 ≤ (star z).im := by
          show 0 ≤ (starRingEnd ℂ z).im
          rw [Complex.conj_im]
          linarith
        show -(star z).arg ∈ Icc (-π) (0 : ℝ)
        exact ⟨neg_le_neg (Complex.arg_le_pi _), neg_nonpos.2 (Complex.arg_nonneg_iff.2 h')⟩
    · exact (IGBlueprint.Lib.N27_5Fin.argOf_halfArg e.opp hz0).2.symm
  have Ts : ∀ z ∈ V, 0 ≤ -(e.sign * (T z).im) := by
    intro z hz
    obtain ⟨hzr, -, hzs⟩ := Vm z hz
    have k1 := signs z hzr
    have := (side_sign e k1.1 k1.2.1 k1.2.2).1 (by rw [neg_mul]; exact hzs)
    rwa [neg_mul] at this
  have c1 : ContinuousOn (fun z => Flattening.halfArg e (-(T z))) V :=
    (IGBlueprint.Lib.N27_5Fin.halfArg_contOn e).comp (f := fun z => -(T z)) Tc.neg.continuousOn fun z hz =>
      ⟨by rw [Complex.neg_im, mul_neg]; exact Ts z hz,
        neg_ne_zero.2 fun h => (Vm z hz).2.1 (Tinj (h.trans T0.symm))⟩
  have c2 : ContinuousOn (fun z : ℂ => Flattening.halfArg e (-z)) V :=
    (IGBlueprint.Lib.N27_5Fin.halfArg_contOn e).comp (f := fun z : ℂ => -z) continuous_neg.continuousOn fun z hz =>
      ⟨by rw [Complex.neg_im, mul_neg]; exact (Vm z hz).2.2, neg_ne_zero.2 (Vm z hz).2.1⟩
  have ρV : (ρ : ℂ) ∈ V := mem _ (by simpa [abs_of_pos ρp] using ρr) (Complex.ofReal_ne_zero.2 ρp.ne') (by simp)
  have := IGBlueprint.LiftSegments.diff_const (w := fun z => T z / z) Vc (dc.mono fun z hz => (Vm z hz).2.1)
    (c1.sub c2) (fun z hz => dArg z (Vm z hz).2.1) (fun z hz => by
      have hz0 := (Vm z hz).2.1
      have t0 : T z ≠ 0 := fun h => hz0 (Tinj (h.trans T0.symm))
      have q := argOf_div' (IGBlueprint.Lib.N27_5Fin.argOf_halfArg e (neg_ne_zero.2 t0))
        (IGBlueprint.Lib.N27_5Fin.argOf_halfArg e (neg_ne_zero.2 hz0))
      rwa [neg_div_neg_eq] at q) (mem w hw hw0 hs) ρV
  have v1 : Flattening.halfArg e (-(T (ρ : ℂ))) = e.sign * π := by
    rw [eρ, ← Complex.ofReal_neg]
    exact IGBlueprint.LiftSegments.halfArg_of_neg e (neg_neg_of_pos Tρp)
  have v2 : Flattening.halfArg e (-(ρ : ℂ)) = e.sign * π := by
    rw [← Complex.ofReal_neg]
    exact IGBlueprint.LiftSegments.halfArg_of_neg e (neg_neg_of_pos ρp)
  simp only [Pi.sub_apply, v1, v2, sub_self, sub_zero, hk] at this
  show d w = Flattening.halfArg e (-(T w)) - Flattening.halfArg e (-w) + k * fullTurn
  linarith

/-- The heights keep their signs when the chart is changed, near the time `t`. -/
private theorem ht_change (hac : ∃ δ : ℝ, 0 < δ ∧ ContinuousOn a (Icc (s - δ) (s + δ))) (hbc : ContinuousAt b t)
    (h : a s = b t) {f0 f : Flattening} (h0 : Str f0 a s) (h1 : Str f a s) :
    ∀ᶠ u in 𝓝 t, ∀ e : Side, (0 ≤ ht f0 e b u → 0 ≤ ht f e b u) ∧ (0 < ht f0 e b u → 0 < ht f e b u) := by
  obtain ⟨r, hr, k, hsg, -⟩ := chart_change hac h0 h1
  have hz : Tendsto (fun u => f0.F (Complex.exp (b u))) (𝓝 t) (𝓝 0) := by
    have := (f0.F.continuous.comp Complex.continuous_exp).continuousAt.comp hbc
    have e : f0.F (Complex.exp (b t)) = 0 := by rw [← h]; exact h0.2.1
    rw [← e]
    exact this
  filter_upwards [hz.eventually (Metric.ball_mem_nhds 0 hr)] with u hu e
  simp only [dist_zero_right] at hu
  have k1 := hsg _ hu
  rw [f0.F.symm_apply_apply] at k1
  exact side_sign e k1.1 k1.2.1 k1.2.2

private theorem sec_cont (ha : Sec a Sa s) : ∃ δ : ℝ, 0 < δ ∧ ContinuousOn a (Icc (s - δ) (s + δ)) := by
  obtain ⟨w, hw, hc, -⟩ := ha
  exact ⟨w, hw, hc⟩

private theorem sec_contAt (ha : Sec a Sa s) : ContinuousAt a s := by
  obtain ⟨w, hw, hc, -⟩ := ha
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Near the time `t`, but not at it, an injective strand is not above the point `exp (b t)`. -/
private theorem sec_ne (hb : Sec b Sb t) : ∀ᶠ u in 𝓝 t, u ≠ t → Complex.exp (b u) ≠ Complex.exp (b t) := by
  have hc := sec_contAt hb
  obtain ⟨w, hw, -, hi, -⟩ := hb
  filter_upwards [Icc_mem_nhds (by linarith : t - w < t) (by linarith : t < t + w),
    hc.eventually (Metric.ball_mem_nhds (b t) one_pos)] with u hu hn hne he
  simp only [dist_eq_norm] at hn
  exact hne (hi hu ⟨by linarith, by linarith⟩ (exp_near he hn))

private theorem L_symm {f : Flattening} (h : PairLift univ f.F f.L) {z w : ℂ} (hzw : z ≠ w) : f.L z w = f.L w z :=
  (h.2 z (mem_univ _) w (mem_univ _) hzw).2

/-- An arrival is the same in every straight chart. -/
theorem arr_chart (ha : Sec a Sa s) (hb : Sec b Sb t) (h : a s = b t) (hA : Arr a b Sa Sb s t e D) {f : Flattening}
    (hf : Str f a s) : ArrIn f a b Sa Sb s t e D := by
  obtain ⟨f0, h0, h1, h2, m, n, hD, hm, hn⟩ := hA
  obtain ⟨r, hr, k, -, hform⟩ := chart_change (sec_cont ha) h0 hf
  have hside := ht_change (sec_cont ha) (sec_contAt hb) h h0 hf
  have hac := sec_contAt ha
  have hbc := sec_contAt hb
  have p0 : f0.F (Complex.exp (b t)) = 0 := by rw [← h]; exact h0.2.1
  have small : ∀ (c : ℝ → ℂ) (v : ℝ), ContinuousAt c v → f0.F (Complex.exp (c v)) = 0 →
      ∀ᶠ u in 𝓝 v, ‖f0.F (Complex.exp (c u))‖ < r := by
    intro c v hc h0'
    have := (f0.F.continuous.comp Complex.continuous_exp).continuousAt.comp hc
    have := this.eventually (Metric.ball_mem_nhds _ hr)
    filter_upwards [this] with u hu
    simpa [Function.comp, h0'] using hu
  refine ⟨hf, ?_, ?_, m + k, n + k, by omega, ?_, ?_⟩
  · filter_upwards [h1, nhdsWithin_le_nhds hside] with u hu hs
    exact (hs e).1 hu
  · exact (h2.and_eventually (nhdsWithin_le_nhds hside)).mono fun u hu => (hu.2 e).2 hu.1
  · have ne := sec_ne ha
    filter_upwards [hm, nhdsWithin_le_nhds (str_near h0), nhdsWithin_le_nhds (str_near hf),
      nhdsWithin_le_nhds (small a s hac h0.2.1), nhdsWithin_le_nhds ne, self_mem_nhdsWithin]
      with u hu k0 k1 ks hne hsu
    have hsu' : s < u := hsu
    set z := f0.F (Complex.exp (a u)) with hz
    have hq : f0.F.symm z = Complex.exp (a u) := f0.F.symm_apply_apply _
    have zr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [k0.1])
    have zp : 0 < z.re := k0.2.1 hsu'
    have z0 : z ≠ 0 := fun e0 => by rw [e0] at zp; exact lt_irrefl _ zp
    have F := hform e z ks z0 (le_of_eq (by rw [k0.1, mul_zero, neg_zero]))
    rw [hq] at F
    have v1 : Flattening.halfArg e (-(f.F (Complex.exp (a u)))) = e.sign * π := by
      have w : f.F (Complex.exp (a u)) = (((f.F (Complex.exp (a u))).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [k1.1])
      rw [w, ← Complex.ofReal_neg]
      exact IGBlueprint.LiftSegments.halfArg_of_neg e (neg_neg_of_pos (k1.2.1 hsu'))
    have v2 : Flattening.halfArg e (-z) = e.sign * π := by
      rw [zr, ← Complex.ofReal_neg]
      exact IGBlueprint.LiftSegments.halfArg_of_neg e (neg_neg_of_pos zp)
    rw [v1, v2, sub_self, zero_add] at F
    unfold Lam at hu ⊢
    push_cast
    linear_combination hu + F
  · have ne := sec_ne hb
    filter_upwards [hn, h1, nhdsWithin_le_nhds (small b t hbc p0), nhdsWithin_le_nhds ne, self_mem_nhdsWithin]
      with u hu hh ks hne hut
    have hne' : Complex.exp (b u) ≠ Complex.exp (b t) := hne (ne_of_lt hut)
    set z := f0.F (Complex.exp (b u)) with hz
    have hq : f0.F.symm z = Complex.exp (b u) := f0.F.symm_apply_apply _
    have z0 : z ≠ 0 := fun e0 => hne' (f0.F.injective (e0.trans p0.symm))
    have F := hform e z ks z0 (by unfold NoCross.ht at hh; rw [neg_mul] at hh; exact hh)
    rw [hq, h] at F
    unfold Lam at hu ⊢
    rw [L_symm hf.1 hne']
    rw [L_symm h0.1 hne'] at hu
    push_cast
    linear_combination hu + F

/-- The side of a contact is the same in every straight chart, and at the times near it. -/
theorem onS_chart (ha : Sec a Sa s) (hb : Sec b Sb t) (h : a s = b t) (hA : OnS a b s t e) {f : Flattening}
    (hf : Str f a s) : ∀ᶠ u in 𝓝 t, 0 ≤ ht f e b u := by
  obtain ⟨f0, h0, h1⟩ := hA
  filter_upwards [h1, ht_change (sec_cont ha) (sec_contAt hb) h h0 hf] with u hu hs
  exact (hs e).1 hu

/-- Both orders of the two strands: at a meeting without a common arc before it, and none which ends just before, the strands are parallel. -/
theorem meet_of (_hP : 0 < P) (hs : 0 < s) (ht : 0 < t) (ha : Sec a Sa s) (hb : Sec b Sb t) (hO : Obeys P a b Sa Sb g)
    (h : a s = b t) (hn : ¬Bef a b s t) (hl : Low a b s t) (hA : Arr a b Sa Sb s t e D) : Meet a b Sa Sb s t e D := by
  obtain ⟨w, hw, hW⟩ := hl
  have hg : ∃ w : ℝ, 0 < w ∧ Grid a b s t w (Iic t) :=
    grid hs ht ha hb hO h (Iic t) (Or.inl rfl) ⟨w, hw, fun u v h1 h2 h3 => hW u v h1 h2 (Or.inr h3)⟩
  have hg' : ∃ w : ℝ, 0 < w ∧ Grid b a t s w (Iic s) :=
    grid ht hs hb ha (obeys_symm hO) h.symm (Iic s) (Or.inl rfl)
      ⟨w, hw, fun u v h1 h2 h3 he hb' => hW v u h2 h1 (Or.inl h3) he.symm (bef_symm.1 hb')⟩
  have R := (hO s t hs ht h).2 hn
  have toF := arrF_of_arr ha hb h hg hA
  obtain ⟨e', D', hA'⟩ := R.2.ex
  have backF := arrF_of_arr hb ha h.symm hg' hA'
  have key : e' = e.opp ∧ D' = -D := by
    obtain ⟨w1, hw1, G1, F, X⟩ := toF
    obtain ⟨w2, hw2, -, F', Y⟩ := backF
    set v := min w1 w2 with hv
    have v0 : 0 < v := lt_min hw1 hw2
    have v1 : v ≤ w1 := min_le_left _ _
    have v2 : v ≤ w2 := min_le_right _ _
    set Q : Set (ℝ × ℝ) := {p | p ∈ Icc (s - v) s ×ˢ Icc (t - v) t ∧ a p.1 ≠ b p.2} with hQ
    have Qc : IsPreconnected Q := G1 (s - v) s (t - v) t (by linarith) (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) Icc_subset_Iic_self
    have FQ : Q ⊆ {p | p ∈ Icc (s - w1) (s + w1) ×ˢ (Icc (t - w1) (t + w1) ∩ Iic t) ∧ a p.1 ≠ b p.2} := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
      exact ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hy.2⟩, hne⟩
    have GQ : MapsTo (fun p : ℝ × ℝ => (p.2, p.1)) Q
        {p | p ∈ Icc (t - w2) (t + w2) ×ˢ (Icc (s - w2) (s + w2) ∩ Iic s) ∧ b p.1 ≠ a p.2} := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
      exact ⟨⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx.2⟩, hne.symm⟩
    have Fc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) Q := X.lift.1.mono FQ
    have Gc : ContinuousOn (fun p : ℝ × ℝ => F' p.2 p.1 + π) Q :=
      (Y.lift.1.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (continuous_snd.prodMk continuous_fst).continuousOn GQ).add
        continuousOn_const
    have FA : ∀ p ∈ Q, ArgOf (F p.1 p.2) (a p.1 - b p.2) := fun p hp => X.lift.2 _ _ (FQ hp).1 hp.2
    have GA : ∀ p ∈ Q, ArgOf (F' p.2 p.1 + π) (a p.1 - b p.2) := fun p hp => by
      have := IGBlueprint.Lib.N27_3Fin.argOf_neg (Y.lift.2 _ _ (GQ hp).1 (GQ hp).2)
      rwa [neg_sub] at this
    have l1 := X.left (s - v) ⟨by linarith, by linarith⟩
    have b1 := X.before (t - v) ⟨by linarith, by linarith⟩
    have l2 := Y.left (t - v) ⟨by linarith, by linarith⟩
    have b2 := Y.before (s - v) ⟨by linarith, by linarith⟩
    have m1 : (s - v, t) ∈ Q := ⟨⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩, l1.1⟩
    have m2 : (s, t - v) ∈ Q := ⟨⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩, b1.1⟩
    have E := IGBlueprint.LiftSegments.diff_const (w := fun p : ℝ × ℝ => a p.1 - b p.2) Qc Fc Gc FA GA m1 m2
    simp only [l1.2, b1.2, l2.2, b2.2] at E
    have E' : (e.sign + 2 * D + 2 * D' + e'.sign) * π = 0 := by
      unfold fullTurn at E
      linear_combination E
    have E'' : e.sign + 2 * D + 2 * D' + e'.sign = 0 := (mul_eq_zero.1 E').resolve_right Real.pi_ne_zero
    have low1 := R.1.low e D hA
    have low2 := R.2.low e' D' hA'
    have flip : e' = e.opp := by
      by_contra hne
      have ee : e' = e := by
        revert hne
        cases e <;> cases e' <;> simp [Side.opp]
      rw [ee] at E'' low2
      have Dv : (D' : ℝ) = -D - e.sign := by linarith
      rw [Dv] at low2
      have sq : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
      have : e.sign * (-g + P * (-D - e.sign)) = -(e.sign * (g + P * D)) - P := by
        linear_combination (-P) * sq
      linarith
    refine ⟨flip, ?_⟩
    rw [flip, opp_sign] at E''
    have : (D' : ℝ) = -D := by linarith
    exact_mod_cast this
  obtain ⟨k1, k2⟩ := key
  rw [k1, k2] at hA' backF
  exact ⟨h, hA, hA', toF, backF⟩

private theorem opp_opp' (e : Side) : e.opp.opp = e := by cases e <;> rfl

/-- The form of a contact, from a chart in which `b` stays on one side and the form of the other order. -/
private theorem tch_of (ha : Sec a Sa s) (hb : Sec b Sb t) (h : a s = b t) {f : Flattening} (hf : Str f a s)
    (hon : ∀ᶠ v in 𝓝 t, 0 ≤ NoCross.ht f e b v) (hA : Arr a b Sa Sb s t e D) {w0 : ℝ} (hw0 : 0 < w0)
    (hg : Grid a b s t w0 univ) (hB : ArrF b a Sb Sa t s e.opp (-D)) : TchF a b Sa Sb s t e D := by
  obtain ⟨-, -, -, m, n, hD, hm, hn⟩ := arr_chart ha hb h hA hf
  obtain ⟨w1, hw1, -, F2, Y⟩ := hB
  have c := IGBlueprint.LiftSegments.chart_of_pairLift hf.1
  have hac := sec_contAt ha
  have hbc := sec_contAt hb
  have hbne := sec_ne hb
  obtain ⟨wa, hwa, ac, aI, aS, aA⟩ := ha
  obtain ⟨wb, hwb, bc, -⟩ := hb
  have E1 : ∀ᶠ u in 𝓝 s, ((f.F (Complex.exp (a u))).im = 0 ∧ (s < u → 0 < (f.F (Complex.exp (a u))).re) ∧
      (u < s → (f.F (Complex.exp (a u))).re < 0)) ∧ ‖a u - a s‖ < 1 / 2 ∧
      (s < u → Sa s u + Lam f (a s) (a u) = fullTurn * m) := by
    have n1 := hac.eventually (Metric.ball_mem_nhds (a s) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [str_near hf, n1, eventually_nhdsWithin_iff.1 hm] with u h1 h2 h3
    exact ⟨h1, by simpa [dist_eq_norm] using h2, h3⟩
  have E2 : ∀ᶠ v in 𝓝 t, 0 ≤ NoCross.ht f e b v ∧ ‖b v - b t‖ < 1 / 2 ∧
      (v ≠ t → Complex.exp (b v) ≠ Complex.exp (b t)) ∧
      (v < t → Sb v t + Lam f (b v) (b t) =
        Flattening.halfArg e (-f.F (Complex.exp (b v))) + fullTurn * n) := by
    have n1 := hbc.eventually (Metric.ball_mem_nhds (b t) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hon, n1, hbne, eventually_nhdsWithin_iff.1 hn] with v h1 h2 h3 h4
    exact ⟨h1, by simpa [dist_eq_norm] using h2, h3, h4⟩
  obtain ⟨d1, hd1, G1⟩ := icc_of E1
  obtain ⟨d2, hd2, G2⟩ := icc_of E2
  obtain ⟨δ, δ0, l1, l2, l3, l4, l5, l6⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ d1 ∧ δ ≤ d2 ∧ δ ≤ w0 ∧ δ ≤ w1 ∧ δ ≤ wa ∧ δ ≤ wb := by
    refine ⟨min (min d1 d2) (min (min w0 w1) (min wa wb)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hd1 hd2) (lt_min (lt_min hw0 hw1) (lt_min hwa hwb))
    all_goals simp only [min_le_iff, le_refl, true_or, or_true]
  have A : ∀ u, s - δ ≤ u → u ≤ s + δ → _ := fun u h h' => G1 u (by linarith) (by linarith)
  have B : ∀ v, t - δ ≤ v → v ≤ t + δ → _ := fun v h h' => G2 v (by linarith) (by linarith)
  set phi : ℂ → ℂ := fun z => f.F (Complex.exp z) with hphi
  have near : ∀ u v, s - δ ≤ u → u ≤ s + δ → t - δ ≤ v → v ≤ t + δ → ‖a u - b v‖ < 1 := by
    intro u v h1 h2 h3 h4
    have p := (A u h1 h2).2.1
    have q := (B v h3 h4).2.1
    rw [← h] at q
    have := norm_sub_le (a u - a s) (b v - a s)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have s0 : phi (a s) = 0 := hf.2.1
  have t0 : phi (b t) = 0 := by rw [← h]; exact hf.2.1
  -- the count along `a`
  set J := Icc (s - δ) (s + δ) with hJ
  have Ja : J ⊆ Icc (s - wa) (s + wa) := Icc_subset_Icc (by linarith) (by linarith)
  have JA : ∀ u ∈ J, ‖a u - a s‖ < 1 / 2 := fun u hu => (A u hu.1 hu.2).2.1
  obtain ⟨m', hm'⟩ := IGBlueprint.LiftSegments.count_const c (x := a) (A := Sa) (J := J) (convex_Icc _ _)
    (ac.mono Ja)
    (aS.mono fun p hp => ⟨(Ja hp.1).1, hp.2.2, (Ja hp.2.1).2⟩)
    (fun u hu v hv huv => aA u v (Ja hu).1 huv (Ja hv).2)
    (fun u hu v hv => by
      have := norm_sub_le (a v - a s) (a u - a s)
      rw [sub_sub_sub_cancel_right] at this
      linarith [JA u hu, JA v hv])
    (fun u hu => (A u hu.1 hu.2).1.1)
    (fun u hu v hv huv => by
      have su : s ∈ J := ⟨by linarith, by linarith⟩
      have mono := hf.2.2
      obtain ⟨N, hN, hmono, -⟩ := mono
      have P1 := A u hu.1 hu.2
      have P2 := A v hv.1 hv.2
      show (f.F (Complex.exp (a u))).re < (f.F (Complex.exp (a v))).re
      have inj : StrictMonoOn (fun x => (f.F (Complex.exp (a x))).re) J := by
        have cont : ContinuousOn (fun x => (f.F (Complex.exp (a x))).re) J :=
          Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn
            (Complex.continuous_exp.comp_continuousOn (ac.mono Ja)))
        have io : InjOn (fun x => (f.F (Complex.exp (a x))).re) J := by
          intro x hx y hy hxy
          have X := A x hx.1 hx.2
          have Z := A y hy.1 hy.2
          have ee : f.F (Complex.exp (a x)) = f.F (Complex.exp (a y)) :=
            Complex.ext hxy (by rw [X.1.1, Z.1.1])
          have nn : ‖a x - a y‖ < 1 := by
            have := norm_sub_le (a x - a s) (a y - a s)
            rw [sub_sub_sub_cancel_right] at this
            linarith [X.2.1, Z.2.1]
          have axy := exp_near (f.F.injective ee) nn
          exact aI (Ja hx) (Ja hy) axy
        refine cont.strictMonoOn_of_injOn_Icc (by linarith) ?_ io
        have r := (A (s + δ) (by linarith) le_rfl).1.2.1 (by linarith)
        have z : (f.F (Complex.exp (a s))).re = 0 := by rw [hf.2.1]; rfl
        have mz := (A (s - δ) le_rfl (by linarith)).1.2.2 (by linarith)
        show (f.F (Complex.exp (a (s - δ)))).re ≤ (f.F (Complex.exp (a (s + δ)))).re
        linarith
      exact inj hu hv huv)
  have mm : m' = m := by
    have k1 := hm' s ⟨by linarith, by linarith⟩ (s + δ) ⟨by linarith, le_rfl⟩ (by linarith)
    have k2 := (A (s + δ) (by linarith) le_rfl).2.2 (by linarith)
    have : (m' : ℝ) * fullTurn = m * fullTurn := by
      rw [← k1]
      unfold Lam at k2
      linear_combination k2
    have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
    exact_mod_cast mul_right_cancel₀ hT this
  set F : ℝ → ℝ → ℝ := IGBlueprint.LiftSegments.chartK phi (Lam f) a b e m with hF
  have Fa : ∀ u v, F u v = Flattening.halfArg e (phi (a u) - phi (b v)) - Lam f (b v) (a u) + m * fullTurn :=
    fun _ _ => rfl
  have FA : ∀ u v, s - δ ≤ u → u ≤ s + δ → t - δ ≤ v → v ≤ t + δ → a u ≠ b v → ArgOf (F u v) (a u - b v) :=
    fun u v h1 h2 h3 h4 hne => IGBlueprint.LiftSegments.chart_lift c e m hne (near u v h1 h2 h3 h4)
  have left : ∀ u ∈ Ico (s - δ) s, a u ≠ b t ∧ F u t = Sa u s + e.sign * π := by
    intro u hu
    have P1 := A u hu.1 (by linarith [hu.2])
    have zr : phi (a u) = (((phi (a u)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hphi, P1.1.1])
    have zn : (phi (a u)).re < 0 := P1.1.2.2 hu.2
    have ne : a u ≠ b t := fun e1 => by
      rw [e1, t0] at zn
      exact lt_irrefl _ zn
    refine ⟨ne, ?_⟩
    have n1 : ‖a u - a s‖ < 1 := by linarith [P1.2.1]
    have sym : Lam f (b t) (a u) = Lam f (a u) (a s) := by
      rw [← h]
      exact c.symm (a s) (a u) (fun e1 => ne (by rw [← e1, h])) n1
    have k1 := hm' u ⟨hu.1, by linarith [hu.2]⟩ s ⟨by linarith, by linarith⟩ hu.2
    rw [mm] at k1
    have v1 : Flattening.halfArg e (phi (a u) - phi (b t)) = e.sign * π := by
      rw [t0, sub_zero, zr]
      exact IGBlueprint.LiftSegments.halfArg_of_neg e zn
    rw [Fa, v1, sym]
    unfold Lam
    linear_combination -k1
  have before : ∀ v ∈ Ico (t - δ) t, a s ≠ b v ∧ F s v = Sb v t - fullTurn * D := by
    intro v hv
    have P2 := B v hv.1 (by linarith [hv.2])
    have ne : a s ≠ b v := fun e1 => P2.2.2.1 (ne_of_lt hv.2) (by rw [← e1, h])
    refine ⟨ne, ?_⟩
    have k := P2.2.2.2 hv.2
    rw [← h] at k
    have v1 : Flattening.halfArg e (phi (a s) - phi (b v)) = Flattening.halfArg e (-f.F (Complex.exp (b v))) := by
      rw [s0, zero_sub]
      try rfl
    have DD : (D : ℝ) = n - m := by exact_mod_cast hD
    rw [Fa, v1, DD]
    linear_combination -k
  refine ⟨δ, δ0, ?_, F, ⟨⟨?_, ?_⟩, ?_, left, before, ?_⟩⟩
  · intro s1 s2 t1 t2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact hg s1 s2 t1 t2 (by linarith) h2 h3 (by linarith) h5 (by linarith) h7 h8 (by linarith) h10 h11
  · have box : ∀ p : ℝ × ℝ, p ∈ Icc (s - δ) (s + δ) ×ˢ (Icc (t - δ) (t + δ) ∩ univ) →
        p.1 ∈ J ∧ p.2 ∈ Icc (t - δ) (t + δ) := fun p hp => ⟨hp.1, hp.2.1⟩
    have Jb : Icc (t - δ) (t + δ) ⊆ Icc (t - wb) (t + wb) := Icc_subset_Icc (by linarith) (by linarith)
    set Q : Set (ℝ × ℝ) := {p | p ∈ Icc (s - δ) (s + δ) ×ˢ (Icc (t - δ) (t + δ) ∩ univ) ∧ a p.1 ≠ b p.2} with hQ
    have a1 : ContinuousOn (fun p : ℝ × ℝ => a p.1) Q :=
      (ac.mono Ja).comp continuousOn_fst fun p hp => (box p hp.1).1
    have b1 : ContinuousOn (fun p : ℝ × ℝ => b p.2) Q :=
      (bc.mono Jb).comp continuousOn_snd fun p hp => (box p hp.1).2
    have pc : Continuous phi := f.F.continuous.comp Complex.continuous_exp
    have H1 : ContinuousOn (fun p : ℝ × ℝ => Flattening.halfArg e (phi (a p.1) - phi (b p.2))) Q := by
      refine (IGBlueprint.Lib.N27_5Fin.halfArg_contOn e).comp (f := fun p : ℝ × ℝ => phi (a p.1) - phi (b p.2))
        ((pc.comp_continuousOn a1).sub (pc.comp_continuousOn b1)) fun p hp => ⟨?_, ?_⟩
      · have x := box p hp.1
        have P1 := (A _ x.1.1 x.1.2).1.1
        have P2 := (B _ x.2.1 x.2.2).1
        show 0 ≤ e.sign * (phi (a p.1) - phi (b p.2)).im
        rw [Complex.sub_im, show (phi (a p.1)).im = 0 from P1, zero_sub, mul_neg, ← neg_mul]
        exact P2
      · have x := box p hp.1
        exact (c.arg (b p.2) (a p.1) _ (near _ _ x.1.1 x.1.2 x.2.1 x.2.2)
          (IGBlueprint.Lib.N27_3Fin.argOf_arg (sub_ne_zero.2 hp.2))).1
    have H2 : ContinuousOn (fun p : ℝ × ℝ => Lam f (b p.2) (a p.1)) Q := by
      refine c.cont.comp (f := fun p : ℝ × ℝ => (b p.2, a p.1)) (b1.prodMk a1) fun p hp => ?_
      have x := box p hp.1
      exact ⟨Ne.symm hp.2, near _ _ x.1.1 x.1.2 x.2.1 x.2.2⟩
    exact (H1.sub H2).add continuousOn_const
  · intro u v huv hne
    exact FA u v huv.1.1 huv.1.2 huv.2.1.1 huv.2.1.2 hne
  · intro u hu
    have P1 := A u (by linarith [hu.1]) hu.2
    have zr : phi (a u) = (((phi (a u)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hphi, P1.1.1])
    have zp : 0 < (phi (a u)).re := P1.1.2.1 hu.1
    have ne : a u ≠ b t := fun e1 => by
      rw [e1, t0] at zp
      exact lt_irrefl _ zp
    refine ⟨ne, ?_⟩
    have k := P1.2.2 hu.1
    have v1 : Flattening.halfArg e (phi (a u) - phi (b t)) = 0 := by
      rw [t0, sub_zero, zr]
      exact IGBlueprint.LiftSegments.halfArg_of_pos e zp
    rw [Fa, v1, ← h]
    linear_combination -k
  · intro v hv _
    have r2 := Y.right v ⟨hv.1, by linarith [hv.2]⟩
    refine ⟨Ne.symm r2.1, ?_⟩
    set Q : Set (ℝ × ℝ) := {p | p ∈ Icc (s - δ) s ×ˢ Icc (t - δ) (t + δ) ∧ a p.1 ≠ b p.2} with hQ
    have Qc : IsPreconnected Q := hg (s - δ) s (t - δ) (t + δ) (by linarith) (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (subset_univ _)
    have GQ : MapsTo (fun p : ℝ × ℝ => (p.2, p.1)) Q
        {p | p ∈ Icc (t - w1) (t + w1) ×ˢ (Icc (s - w1) (s + w1) ∩ Iic s) ∧ b p.1 ≠ a p.2} := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
      exact ⟨⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx.2⟩, hne.symm⟩
    have FQ : Q ⊆ {p | p ∈ Icc (s - δ) (s + δ) ×ˢ (Icc (t - δ) (t + δ) ∩ univ) ∧ a p.1 ≠ b p.2} := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
      exact ⟨⟨⟨hx.1, by linarith [hx.2]⟩, hy, mem_univ _⟩, hne⟩
    have Fc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) Q := by
      refine ContinuousOn.mono ?_ FQ
      have Jb : Icc (t - δ) (t + δ) ⊆ Icc (t - wb) (t + wb) := Icc_subset_Icc (by linarith) (by linarith)
      set Q' : Set (ℝ × ℝ) := {p | p ∈ Icc (s - δ) (s + δ) ×ˢ (Icc (t - δ) (t + δ) ∩ univ) ∧ a p.1 ≠ b p.2}
        with hQ'
      have a1 : ContinuousOn (fun p : ℝ × ℝ => a p.1) Q' :=
        (ac.mono Ja).comp continuousOn_fst fun p hp => hp.1.1
      have b1 : ContinuousOn (fun p : ℝ × ℝ => b p.2) Q' :=
        (bc.mono Jb).comp continuousOn_snd fun p hp => hp.1.2.1
      have pc : Continuous phi := f.F.continuous.comp Complex.continuous_exp
      have H1 : ContinuousOn (fun p : ℝ × ℝ => Flattening.halfArg e (phi (a p.1) - phi (b p.2))) Q' := by
        refine (IGBlueprint.Lib.N27_5Fin.halfArg_contOn e).comp (f := fun p : ℝ × ℝ => phi (a p.1) - phi (b p.2))
          ((pc.comp_continuousOn a1).sub (pc.comp_continuousOn b1)) fun p hp => ⟨?_, ?_⟩
        · have P1 := (A _ hp.1.1.1 hp.1.1.2).1.1
          have P2 := (B _ hp.1.2.1.1 hp.1.2.1.2).1
          show 0 ≤ e.sign * (phi (a p.1) - phi (b p.2)).im
          rw [Complex.sub_im, show (phi (a p.1)).im = 0 from P1, zero_sub, mul_neg, ← neg_mul]
          exact P2
        · exact (c.arg (b p.2) (a p.1) _ (near _ _ hp.1.1.1 hp.1.1.2 hp.1.2.1.1 hp.1.2.1.2)
            (IGBlueprint.Lib.N27_3Fin.argOf_arg (sub_ne_zero.2 hp.2))).1
      have H2 : ContinuousOn (fun p : ℝ × ℝ => Lam f (b p.2) (a p.1)) Q' := by
        refine c.cont.comp (f := fun p : ℝ × ℝ => (b p.2, a p.1)) (b1.prodMk a1) fun p hp => ?_
        exact ⟨Ne.symm hp.2, near _ _ hp.1.1.1 hp.1.1.2 hp.1.2.1.1 hp.1.2.1.2⟩
      exact (H1.sub H2).add continuousOn_const
    have Gc : ContinuousOn (fun p : ℝ × ℝ => F2 p.2 p.1 + π) Q :=
      (Y.lift.1.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (continuous_snd.prodMk continuous_fst).continuousOn GQ).add
        continuousOn_const
    have FQA : ∀ p ∈ Q, ArgOf (F p.1 p.2) (a p.1 - b p.2) := fun p hp =>
      FA _ _ (FQ hp).1.1.1 (FQ hp).1.1.2 (FQ hp).1.2.1.1 (FQ hp).1.2.1.2 hp.2
    have GA : ∀ p ∈ Q, ArgOf (F2 p.2 p.1 + π) (a p.1 - b p.2) := fun p hp => by
      have := IGBlueprint.Lib.N27_3Fin.argOf_neg (Y.lift.2 _ _ (GQ hp).1 (GQ hp).2)
      rwa [neg_sub] at this
    have l1 := left (s - δ) ⟨le_rfl, by linarith⟩
    have b2 := Y.before (s - δ) ⟨by linarith, by linarith⟩
    have m1 : (s - δ, t) ∈ Q := ⟨⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩⟩, l1.1⟩
    have m2 : (s, v) ∈ Q := ⟨⟨⟨by linarith, le_rfl⟩, ⟨by linarith [hv.1], hv.2⟩⟩, Ne.symm r2.1⟩
    have E := IGBlueprint.LiftSegments.diff_const (w := fun p : ℝ × ℝ => a p.1 - b p.2) Qc Fc Gc FQA GA m1 m2
    simp only [l1.2, b2.2, r2.2] at E
    rw [Int.cast_neg] at E
    linear_combination -E

/-- No common arc ends near a meeting near which none begins. -/
private theorem nb_of_free (hs : 0 < s) (ht : 0 < t) (hO : Obeys P a b Sa Sb g) (hf : Free a b s t) :
    ∃ w : ℝ, 0 < w ∧ ∀ u v, |u - s| ≤ w → |v - t| ≤ w → a u = b v → ¬Bef a b u v := by
  obtain ⟨w, hw, H⟩ := hf
  obtain ⟨v, v0, v1, v2, v3⟩ : ∃ v : ℝ, 0 < v ∧ v < w ∧ v < s ∧ v < t := by
    have m : 0 < min w (min s t) := lt_min hw (lt_min hs ht)
    refine ⟨min w (min s t) / 2, half_pos m, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le (half_lt_self m) (min_le_left _ _)
    · exact lt_of_lt_of_le (half_lt_self m) ((min_le_right _ _).trans (min_le_left _ _))
    · exact lt_of_lt_of_le (half_lt_self m) ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨v, v0, fun x y hx hy he hb => ?_⟩
  have px : 0 < x := by linarith [(abs_le.1 hx).1]
  have py : 0 < y := by linarith [(abs_le.1 hy).1]
  exact H x y (lt_of_le_of_lt hx v1) (lt_of_le_of_lt hy v1) ((hO x y px py he).1 hb).1

/-- A positive gap gives a contact, seen from both strands. -/
theorem touch_of (hP : 0 < P) (hs : 0 < s) (ht : 0 < t) (ha : Sec a Sa s) (hb : Sec b Sb t) (hO : Obeys P a b Sa Sb g)
    (h : a s = b t) (hn : ¬Bef a b s t) (hA : Arr a b Sa Sb s t e D) (hd : 0 < e.sign * (g + P * D)) :
    Touch a b Sa Sb s t e D := by
  have R := (hO s t hs ht h).2 hn
  obtain ⟨hon, hfree⟩ := R.1.pos e D hA hd
  obtain ⟨w, hw, hW⟩ := nb_of_free hs ht hO hfree
  have hl : Low a b s t := ⟨w, hw, fun u v h1 h2 _ => hW u v h1 h2⟩
  have M := meet_of hP hs ht ha hb hO h hn hl hA
  have hd' : 0 < e.opp.sign * (-g + P * ((-D : ℤ) : ℝ)) := by
    have : e.opp.sign * (-g + P * ((-D : ℤ) : ℝ)) = e.sign * (g + P * D) := by
      rw [opp_sign]; push_cast; ring
    rwa [this]
  obtain ⟨honb, -⟩ := R.2.pos e.opp (-D) M.back hd'
  obtain ⟨w1, hw1, G1⟩ := grid hs ht ha hb hO h univ (Or.inr rfl) ⟨w, hw, fun u v h1 h2 _ => hW u v h1 h2⟩
  obtain ⟨w2, hw2, G2⟩ := grid ht hs hb ha (obeys_symm hO) h.symm univ (Or.inr rfl)
    ⟨w, hw, fun u v h1 h2 _ he hb' => hW v u h2 h1 he.symm (bef_symm.1 hb')⟩
  have hon' := hon
  have honb' := honb
  obtain ⟨f, hf, F1⟩ := hon'
  obtain ⟨f', hf', F2⟩ := honb'
  have c1 := tch_of ha hb h hf F1 hA hw1 G1 M.backF
  have c2 := tch_of hb ha h.symm hf' F2 M.back hw2 G2 (by rw [opp_opp', neg_neg]; exact M.toF)
  exact { M with tch := c1, tchb := c2, on := hon, onb := honb }

/-- Near a contact there is neither a common arc nor a crossing; every meeting near it is a contact. -/
theorem near_touch (_hP : 0 < P) (hs : 0 < s) (ht : 0 < t) (ha : Sec a Sa s) (hb : Sec b Sb t) (hO : Obeys P a b Sa Sb g)
    (h : a s = b t) (hn : ¬Bef a b s t) (hA : Arr a b Sa Sb s t e D) (hd : 0 < e.sign * (g + P * D)) :
    ∃ w : ℝ, 0 < w ∧ ∀ u v, |u - s| < w → |v - t| < w → a u = b v → ¬Bef a b u v ∧
      ∀ e' D', Arr a b Sa Sb u v e' D' → 0 < e'.sign * (g + P * D') := by
  have R := (hO s t hs ht h).2 hn
  obtain ⟨⟨f, hf, F1⟩, hfree⟩ := R.1.pos e D hA hd
  obtain ⟨w, hw, hW⟩ := nb_of_free hs ht hO hfree
  have ha' := ha
  have hb' := hb
  obtain ⟨wa, hwa, ac, -⟩ := ha'
  obtain ⟨wb, hwb, bc, -⟩ := hb'
  obtain ⟨wf, hwf, H⟩ := hfree
  obtain ⟨-, -, N, hN, hmono, hreal⟩ := id hf
  obtain ⟨dn, hdn, GN⟩ := icc_of (eventually_mem_set.2 hN)
  obtain ⟨d2, hd2, G2⟩ := icc_of F1
  obtain ⟨δ, δ0, l1, l2, l3, l4, l5, l6, l7, l8⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ w ∧ δ ≤ wf ∧ δ ≤ wa / 2 ∧ δ ≤ wb / 2 ∧
      δ ≤ dn / 2 ∧ δ ≤ d2 / 2 ∧ δ ≤ s / 2 ∧ δ ≤ t / 2 := by
    refine ⟨min (min (min w wf) (min (wa / 2) (wb / 2))) (min (min (dn / 2) (d2 / 2)) (min (s / 2) (t / 2))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min (lt_min hw hwf) (lt_min (half_pos hwa) (half_pos hwb)))
        (lt_min (lt_min (half_pos hdn) (half_pos hd2)) (lt_min (half_pos hs) (half_pos ht)))
    all_goals simp only [min_le_iff, le_refl, true_or, or_true]
  refine ⟨δ, δ0, fun u v hu hv he => ?_⟩
  have U := abs_lt.1 hu
  have V := abs_lt.1 hv
  have pu : 0 < u := by linarith [U.1]
  have pv : 0 < v := by linarith [V.1]
  have hnb : ¬Bef a b u v := hW u v (hu.le.trans l1) (hv.le.trans l1) he
  refine ⟨hnb, fun e' D' hA' => ?_⟩
  have R' := (hO u v pu pv he).2 hnb
  rcases lt_trichotomy (e'.sign * (g + P * D')) 0 with neg | zero | pos
  · exfalso
    obtain ⟨f0, h0, C1, C2⟩ := R'.1.neg e' D' hA' neg
    have uN : u ∈ N := GN u (by linarith [U.1]) (by linarith [U.2])
    set z := f.F (Complex.exp (a u)) with hz
    have zim : z.im = 0 := hreal u uN
    set f' : Flattening := ⟨f.F.trans (Homeomorph.addRight (-z)), f.L⟩ with hf'
    have app : ∀ y, f'.F y = f.F y + -z := fun _ => rfl
    have S' : Str f' a u := by
      refine ⟨⟨hf.1.1, fun p hp q hq hpq => ?_⟩, ?_, Icc (s - dn) (s + dn), ?_, ?_, ?_⟩
      · have := hf.1.2 p hp q hq hpq
        have e1 : f'.F q - f'.F p = f.F q - f.F p := by rw [app, app]; ring
        rw [e1]
        exact this
      · rw [app, ← hz, add_neg_cancel]
      · exact Icc_mem_nhds (by linarith [U.1]) (by linarith [U.2])
      · intro x hx y hy hxy
        have m := hmono (GN x hx.1 hx.2) (GN y hy.1 hy.2) hxy
        show (f'.F (Complex.exp (a x))).re < (f'.F (Complex.exp (a y))).re
        rw [app, app, Complex.add_re, Complex.add_re]
        exact add_lt_add_of_lt_of_le m le_rfl
      · intro x hx
        rw [app, Complex.add_im, Complex.neg_im, zim, neg_zero, add_zero]
        exact hreal x (GN x hx.1 hx.2)
    have ac' : ∃ d : ℝ, 0 < d ∧ ContinuousOn a (Icc (u - d) (u + d)) :=
      ⟨wa / 2, half_pos hwa, ac.mono (Icc_subset_Icc (by linarith [U.1]) (by linarith [U.2]))⟩
    have bc' : ContinuousAt b v :=
      bc.continuousAt (Icc_mem_nhds (by linarith [V.1]) (by linarith [V.2]))
    have side := ht_change ac' bc' he h0 S'
    have same : ∀ (e2 : Side) (x : ℝ), NoCross.ht f' e2 b x = NoCross.ht f e2 b x := fun e2 x => by
      unfold NoCross.ht
      rw [app, Complex.add_im, Complex.neg_im, zim, neg_zero, add_zero]
    have honv : ∀ᶠ x in 𝓝 v, 0 ≤ NoCross.ht f e b x := by
      filter_upwards [Icc_mem_nhds (by linarith [V.1] : t - d2 < v) (by linarith [V.2] : v < t + d2)] with x hx
      exact G2 x hx.1 hx.2
    have opp : ∀ x, NoCross.ht f e.opp b x = -NoCross.ht f e b x := fun x => by
      unfold NoCross.ht
      rw [opp_sign]
      ring
    have bad : ∀ (l : Filter ℝ), l ≤ 𝓝 v → (∃ᶠ x in l, 0 < NoCross.ht f e.opp b x) → False := by
      intro l hl hfr
      obtain ⟨x, h1, h2⟩ := (hfr.and_eventually (honv.filter_mono hl)).exists
      rw [opp] at h1
      linarith
    have D1 : ∃ᶠ x in 𝓝[<] v, 0 < NoCross.ht f e' b x :=
      (C1.and_eventually (nhdsWithin_le_nhds side)).mono fun x hx => by
        have := (hx.2 e').2 hx.1
        rwa [same] at this
    have D2 : ∃ᶠ x in 𝓝[>] v, 0 < NoCross.ht f e'.opp b x :=
      (C2.and_eventually (nhdsWithin_le_nhds side)).mono fun x hx => by
        have := (hx.2 e'.opp).2 hx.1
        rwa [same] at this
    have cases2 : e' = e.opp ∨ e'.opp = e.opp := by
      cases e <;> cases e' <;> simp [Side.opp]
    rcases cases2 with k | k
    · rw [k] at D1
      exact bad _ nhdsWithin_le_nhds D1
    · rw [k] at D2
      exact bad _ nhdsWithin_le_nhds D2
  · exact absurd (R'.1.zero e' D' hA' zero)
      (H u v (lt_of_lt_of_le hu l2) (lt_of_lt_of_le hv l2))
  · exact pos

theorem Meet.symm (h : Meet a b Sa Sb s t e D) : Meet b a Sb Sa t s e.opp (-D) := by
  have e2 : e.opp.opp = e := by cases e <;> rfl
  exact ⟨h.here.symm, h.back, by rw [e2, neg_neg]; exact h.arr, h.backF, by rw [e2, neg_neg]; exact h.toF⟩

theorem Touch.symm (h : Touch a b Sa Sb s t e D) : Touch b a Sb Sa t s e.opp (-D) := by
  have e2 : e.opp.opp = e := by cases e <;> rfl
  exact { h.toMeet.symm with
    tch := h.tchb
    tchb := by rw [e2, neg_neg]; exact h.tch
    on := h.onb
    onb := by rw [e2]; exact h.on }

/-- A crossing is a crossing in the other order. -/
theorem crs_swap (hP : 0 < P) (hs : 0 < s) (ht : 0 < t) (ha : Sec a Sa s) (hb : Sec b Sb t) (hO : Obeys P a b Sa Sb g)
    (h : a s = b t) (hn : ¬Bef a b s t) (hl : Low a b s t) (hC : Crs a b s t e) : Crs b a t s e.opp := by
  obtain ⟨R1, R2⟩ := (hO s t hs ht h).2 hn
  obtain ⟨D, hA, hD⟩ := R1.crs e hC
  refine R2.neg _ _ (meet_of hP hs ht ha hb hO h hn hl hA).back ?_
  rw [opp_sign]
  push_cast
  linarith

end IGBlueprint.NoCross
