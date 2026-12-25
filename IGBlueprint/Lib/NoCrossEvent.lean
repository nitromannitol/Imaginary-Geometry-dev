import IGBlueprint.Lib.NoCrossSelf

/-!
# The first event after a contact

If there is a crossing after the contact, there is a first time of the second line at which a gap at a meeting with one
of the lifts of the first line is no longer positive (`first_event`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

variable {P β c : ℝ} {x y : ℝ → ℂ} {Sx Sy : ℝ → ℝ → ℝ} {s0 t0 : ℝ} {e0 : Side} {D0 : ℤ}

private theorem ev_deck_deck (k l : ℤ) (w : ℂ) : deck k (deck l w) = deck (k + l) w := by
  unfold deck; push_cast; ring

private theorem ev_deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]

private theorem ev_deck_inj (k : ℤ) {u v : ℂ} : deck k u = deck k v ↔ u = v := by
  unfold deck; exact add_left_inj _

private theorem ev_deck_re (k : ℤ) (w : ℂ) : (deck k w).re = w.re := by
  simp [deck, Complex.mul_re, Complex.mul_im]

private theorem ev_deck_im (k : ℤ) (w : ℂ) : (deck k w).im = w.im + fullTurn * k := by
  simp [deck, Complex.mul_re, Complex.mul_im]

private theorem ev_deck_cont (k : ℤ) : Continuous (deck k) := by
  show Continuous (fun w : ℂ => w + fullTurn * k * Complex.I)
  exact continuous_id.add continuous_const

private theorem ev_adm_neg {m : ℤ} (h : Adm β m) : Adm β (-m) :=
  h.imp (fun hm => by rw [hm, neg_zero]) id

private theorem ev_adm_sub {m n : ℤ} (hm : Adm β m) (hn : Adm β n) : Adm β (m - n) := by
  rcases hm with hm | hm
  · rcases hn with hn | hn
    · exact Or.inl (by rw [hm, hn, sub_zero])
    · exact Or.inr hn
  · exact Or.inr hm

private theorem ev_expTurn_deck (k : ℤ) (u v : ℂ) :
    expTurn (deck k u) (deck k v) = expTurn u v + fullTurn * k := by
  have h1 : deck k v - deck k u = v - u := by unfold deck; ring
  by_cases h : u = v
  · subst h
    simp [expTurn, ev_deck_im]
  · have h' : deck k u ≠ deck k v := fun hh => h ((ev_deck_inj k).1 hh)
    rw [expTurn, expTurn, ite_eq_right h, ite_eq_right h', h1, ev_deck_im]
    ring

private theorem ev_Lam_deck (f : Flattening) (k : ℤ) (z w : ℂ) :
    Lam f (deck k z) (deck k w) = Lam f z w + fullTurn * k := by
  unfold Lam
  rw [exp_deck, exp_deck, ev_expTurn_deck]
  ring

private theorem ev_arr_up {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e : Side} {D : ℤ} (k : ℤ)
    (h : Arr a b Sa Sb s t e D) : Arr (up k a) (up k b) Sa Sb s t e D := by
  obtain ⟨f, hs, h1, h2, m, n, hD, h3, h4⟩ := h
  refine ⟨f, ?_, ?_, ?_, m + k, n + k, by omega, ?_, ?_⟩
  · simpa only [Str, up, exp_deck] using hs
  · simpa only [ht, up, exp_deck] using h1
  · simpa only [ht, up, exp_deck] using h2
  · filter_upwards [h3] with u hu
    rw [show up k a s = deck k (a s) from rfl, show up k a u = deck k (a u) from rfl, ev_Lam_deck]
    push_cast
    linear_combination hu
  · filter_upwards [h4] with u hu
    rw [show up k b u = deck k (b u) from rfl, show up k b t = deck k (b t) from rfl, ev_Lam_deck, exp_deck]
    push_cast
    linear_combination hu

private theorem ev_bef_up {a b : ℝ → ℂ} {s t : ℝ} (k : ℤ) (h : Bef a b s t) : Bef (up k a) (up k b) s t := by
  obtain ⟨w, τ, hw, hc, hm, ht', he⟩ := h
  refine ⟨w, τ, hw, hc, hm, ht', fun u hu => ?_⟩
  show deck k (b u) = deck k (a (τ u))
  rw [he u hu]

private theorem ev_cvF (n : ℤ) : cv x y (false, n) = up n x := rfl
private theorem ev_cvT (n : ℤ) : cv x y (true, n) = up n y := rfl
private theorem ev_slF (n : ℤ) : sl Sx Sy (false, n) = Sx := rfl
private theorem ev_slT (n : ℤ) : sl Sx Sy (true, n) = Sy := rfl
private theorem ev_hgtF (n : ℤ) : hgt P β c (false, n) = -((n : ℝ) * (P + β)) := by simp [hgt]
private theorem ev_hgtT (n : ℤ) : hgt P β c (true, n) = c - (n : ℝ) * (P + β) := by simp [hgt]

private theorem ev_sec (h : Lines P β c x y Sx Sy) (i : Bool × ℤ) {s : ℝ} (hs : 0 < s) :
    Sec (cv x y i) (sl Sx Sy i) s := by
  obtain ⟨b, n⟩ := i
  cases b
  · exact sec_up n (h.lx.sec s hs)
  · exact sec_up n (h.ly.sec s hs)

private theorem ev_meet (h : Lines P β c x y Sx Sy) {i j : Bool × ℤ} (hij : Adm β (i.2 - j.2)) {s t : ℝ} (hs : 0 < s)
    (ht' : 0 < t) (hst : cv x y i s = cv x y j t) (hn : ¬Bef (cv x y i) (cv x y j) s t) {e : Side} {D : ℤ}
    (hA : Arr (cv x y i) (cv x y j) (sl Sx Sy i) (sl Sx Sy j) s t e D) :
    Meet (cv x y i) (cv x y j) (sl Sx Sy i) (sl Sx Sy j) s t e D :=
  meet_of h.pos hs ht' (ev_sec h i hs) (ev_sec h j ht') (obeys_all h i j hij) hst hn (low_of h hij hs ht' hst hn) hA

private theorem ev_low (h : Lines P β c x y Sx Sy) {n : ℤ} (hn : Adm β n) {s t : ℝ} (hs : 0 < s) (ht' : 0 < t)
    (hst : up n x s = y t) (hb : ¬Bef (up n x) y s t) : Low (up n x) y s t := by
  have := low_of h (i := (false, n)) (j := (true, 0)) (s := s) (t := t) (by simpa using hn) hs ht'
    (by simpa only [ev_cvF, ev_cvT, up_zero] using hst) (by simpa only [ev_cvF, ev_cvT, up_zero] using hb)
  simpa only [ev_cvF, ev_cvT, up_zero] using this

/-- A function of time which is increasing just before `t` carries left neighbourhoods of `t` to left neighbourhoods. -/
private theorem ev_left {τ : ℝ → ℝ} {t s w : ℝ} (hw : 0 < w) (hc : ContinuousOn τ (Icc (t - w) t))
    (hm : StrictMonoOn τ (Icc (t - w) t)) (hτ : τ t = s) :
    Tendsto τ (𝓝[<] t) (𝓝[<] s) ∧
      ∀ p : ℝ → Prop, (∀ᶠ u in 𝓝[<] t, p (τ u)) → ∀ᶠ v in 𝓝[<] s, p v := by
  have hmem : Icc (t - w) t ∈ 𝓝[<] t := Icc_mem_nhdsLT (by linarith)
  have htt : t ∈ Icc (t - w) t := ⟨by linarith, le_rfl⟩
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto τ (𝓝[Icc (t - w) t] t) (𝓝 (τ t)) := hc t htt
      rw [hτ] at h1
      exact h1.mono_left (nhdsWithin_le_of_mem hmem)
    · filter_upwards [hmem, self_mem_nhdsWithin] with u hu hlt
      show τ u < s
      rw [← hτ]
      exact hm hu htt hlt
  · intro p hp
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem hp hmem)
    have h1 : max l (t - w) < t := max_lt hl (by linarith)
    obtain ⟨u1, h2, h3⟩ : ∃ u1, max l (t - w) < u1 ∧ u1 < t := exists_between h1
    have hu1 : u1 ∈ Icc (t - w) t := ⟨((le_max_right _ _).trans_lt h2).le, h3.le⟩
    have hlt : τ u1 < s := hτ ▸ hm hu1 htt h3
    filter_upwards [Ioo_mem_nhdsLT hlt] with v hv
    have hv' : v ∈ τ '' Icc u1 t :=
      intermediate_value_Icc h3.le (hc.mono (Icc_subset_Icc hu1.1 le_rfl)) ⟨hv.1.le, by rw [hτ]; exact hv.2.le⟩
    obtain ⟨u, hu, rfl⟩ := hv'
    have hut : u < t := lt_of_le_of_ne hu.2 (fun hh => by
      have := hv.2
      rw [hh, hτ] at this
      exact lt_irrefl _ this)
    exact (hl' ⟨(le_max_left _ _).trans_lt (h2.trans_le hu.1), hut⟩).1

/-- After a common arc with `x` moved by `n`, the arrival of `y` at `x` is an arrival of the moved copy. -/
private theorem ev_transfer {n : ℤ} {s : ℝ} {e : Side} {D D' : ℤ} (hB : BefD (up n x) y Sx Sy s t0 D)
    (hA : Arr x y Sx Sy s0 t0 e D') : Arr x (up n x) Sx Sx s0 s e (D' - D) := by
  obtain ⟨w, τ, hw, hc, hm, hτ, hy, hS⟩ := hB
  obtain ⟨f, hstr, h1, h2, m, q, hD, h3, h4⟩ := hA
  have hmem : Icc (t0 - w) t0 ∈ 𝓝[<] t0 := Icc_mem_nhdsLT (by linarith)
  have key := ev_left hw hc hm hτ
  have hht : ∀ u ∈ Icc (t0 - w) t0, ht f e (up n x) (τ u) = ht f e y u := by
    intro u hu
    unfold ht
    rw [hy u hu]
  refine ⟨f, hstr, key.2 (fun v => 0 ≤ ht f e (up n x) v) ?_, ?_, m, q - D, by omega, h3,
    key.2 (fun v => Sx v s + Lam f (up n x v) (up n x s) =
      Flattening.halfArg e (-f.F (Complex.exp (up n x v))) + fullTurn * ((q - D : ℤ) : ℝ)) ?_⟩
  · filter_upwards [h1, hmem] with u hu hu'
    show 0 ≤ ht f e (up n x) (τ u)
    rw [hht u hu']
    exact hu
  · have h5 : ∃ᶠ u in 𝓝[<] t0, 0 < ht f e (up n x) (τ u) := by
      refine (h2.and_eventually hmem).mono fun u hu => ?_
      rw [hht u hu.2]
      exact hu.1
    exact key.1.frequently h5
  · filter_upwards [h4, hmem, self_mem_nhdsWithin] with u hu hu' hlt
    have e1 : y u = up n x (τ u) := hy u hu'
    have e2 : y t0 = up n x s := by rw [hy t0 ⟨by linarith, le_rfl⟩, hτ]
    rw [e1, e2, hS u ⟨hu'.1, hlt⟩] at hu
    push_cast
    linear_combination hu

private theorem ev_sum_pos (e e1 e2 : Side) {U V p : ℝ} (hp : 0 < p) (h1 : p ≤ e1.sign * U) (h2 : 0 < e2.sign * V)
    (h3 : e2.sign * V ≤ p / 2) (h4 : -(p / 2) < e.sign * (U + V)) : 0 < e.sign * (U + V) := by
  cases e <;> cases e1 <;> cases e2 <;> simp only [Side.sign] at * <;> linarith

/-- 3.1: every meeting at the time of the contact is a contact. -/
theorem at_start (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {n : ℤ} (hn : Adm β n) {s : ℝ}
    (hs : 0 < s) (hst : deck n (x s) = y t0) : ¬Bef (up n x) y s t0 ∧
      ∀ e D, Arr (up n x) y Sx Sy s t0 e D → 0 < e.sign * (c + n * (P + β) + P * D) := by
  have hP := h.pos
  have hO := h.rule n hn
  have hx0 : deck n (x s) = x s0 := by rw [hst, h0.meet]
  have hQy : up n x s = y t0 := hst
  have hO0 : Obeys P x y Sx Sy c := by
    have := h.rule 0 (Or.inl rfl)
    simpa only [up_zero, Int.cast_zero, zero_mul, add_zero] using this
  have hl0 : Low x y s0 t0 := by
    have h00 : up 0 x s0 = y t0 := by rw [up_zero]; exact h0.meet
    have hb0 : ¬Bef (up 0 x) y s0 t0 := by rw [up_zero]; exact h0.nb
    have := ev_low h (n := 0) (Or.inl rfl) h0.hs h0.ht h00 hb0
    rwa [up_zero] at this
  have m0 : Meet x y Sx Sy s0 t0 e0 D0 :=
    meet_of hP h0.hs h0.ht (h.lx.sec s0 h0.hs) (h.ly.sec t0 h0.ht) hO0 h0.meet h0.nb hl0 h0.arr
  by_cases hQ : n = 0 ∧ s = s0
  · rw [hQ.1, hQ.2, up_zero]
    simp only [Int.cast_zero, zero_mul, add_zero]
    refine ⟨h0.nb, fun e D hA => ?_⟩
    have m1 : Meet x y Sx Sy s0 t0 e D :=
      meet_of hP h0.hs h0.ht (h.lx.sec s0 h0.hs) (h.ly.sec t0 h0.ht) hO0 h0.meet h0.nb hl0 hA
    obtain ⟨he, hD⟩ := arrF_unique m1.toF m0.toF
    rw [he, hD]
    exact h0.pos
  have hne : n ≠ 0 ∨ s ≠ s0 := by
    by_cases hn0 : n = 0
    · exact Or.inr (fun hh => hQ ⟨hn0, hh⟩)
    · exact Or.inl hn0
  obtain ⟨e1, D1, hT, -⟩ := self_touch hP h.lx hn hs h0.hs hne hx0
  have hnb : ¬Bef (up n x) y s t0 := by
    intro hB
    obtain ⟨-, D, hBD, hgap⟩ := (hO s t0 hs h0.ht hQy).1 hB
    have hA' : Arr x (up n x) Sx Sx s0 s e0 (D0 - D) := ev_transfer hBD h0.arr
    have hA2 : Arr (up (-n) x) x Sx Sx s0 s e0 (D0 - D) := by
      have := ev_arr_up (-n) hA'
      rwa [up_up, add_neg_cancel, up_zero] at this
    have hx1 : deck (-n) (x s0) = x s := by rw [← hx0, ev_deck_deck, neg_add_cancel, ev_deck_zero]
    have hne' : -n ≠ 0 ∨ s0 ≠ s := hne.imp (fun hh => neg_ne_zero.2 hh) Ne.symm
    have hg := self_gap hP h.lx (ev_adm_neg hn) h0.hs hs hne' hx1 hA2
    have : e0.sign * (((-n : ℤ) : ℝ) * (P + β) + P * ((D0 - D : ℤ) : ℝ)) = e0.sign * (c + P * D0) := by
      push_cast
      linear_combination (-e0.sign) * hgap
    rw [this] at hg
    linarith [h0.small]
  refine ⟨hnb, fun e D hA => ?_⟩
  have mQy : Meet (up n x) y Sx Sy s t0 e D :=
    meet_of hP hs h0.ht (sec_up n (h.lx.sec s hs)) (h.ly.sec t0 h0.ht) hO hQy hnb (ev_low h hn hs h0.ht hQy hnb) hA
  have h3 := three (sec_up n (h.lx.sec s hs)) (h.lx.sec s0 h0.hs) (h.ly.sec t0 h0.ht) hT.toMeet m0 mQy (Or.inl hT)
  have hg1 := self_gap hP h.lx hn hs h0.hs hne hx0 hT.arr
  have hlow := ((hO s t0 hs h0.ht hQy).2 hnb).1.low e D hA
  have hsum : c + n * (P + β) + P * D = (n * (P + β) + P * D1) + (c + P * D0) := by
    rw [h3.1]; push_cast; ring
  rw [hsum] at hlow ⊢
  exact ev_sum_pos e e1 e0 hP hg1 h0.pos h0.small hlow

/-- The common arc before a meeting has a first point; there the two strands merge, with gap zero. -/
private theorem ev_back (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {m : ℤ} (hm : Adm β m)
    {s t : ℝ} (hs : 0 < s) (ht' : t0 < t) (hB : Bef (up m x) y s t) :
    ∃ s' t' : ℝ, 0 < s' ∧ t0 < t' ∧ t' < t ∧ deck m (x s') = y t' ∧ ¬Bef (up m x) y s' t' ∧
      ∃ e D, Arr (up m x) y Sx Sy s' t' e D ∧ e.sign * (c + m * (P + β) + P * D) = 0 := by
  have hP := h.pos
  have htpos : 0 < t := h0.ht.trans ht'
  let Good : ℝ → (ℝ → ℝ) → Prop := fun a τ => ContinuousOn τ (Icc a t) ∧ StrictMonoOn τ (Icc a t) ∧ τ t = s ∧
    ∀ u ∈ Icc a t, 0 < τ u ∧ y u = deck m (x (τ u))
  have hshrink : ∀ (τ : ℝ → ℝ) (b w r : ℝ), 0 < w → 0 < b → ContinuousOn τ (Icc (b - w) b) → τ b = r → 0 < r →
      ∃ d : ℝ, 0 < d ∧ d ≤ w ∧ d < b ∧ ∀ u ∈ Icc (b - d) b, 0 < τ u := by
    intro τ b w r hw hb hc hr hr0
    have hbb : b ∈ Icc (b - w) b := ⟨by linarith, le_rfl⟩
    have h1 : ∀ᶠ u in 𝓝[Icc (b - w) b] b, 0 < τ u := (hc b hbb).eventually (lt_mem_nhds (by rw [hr]; exact hr0))
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hd : 0 < min (min w (ε / 2)) (b / 2) := lt_min (lt_min hw (by linarith)) (by linarith)
    have hdw : min (min w (ε / 2)) (b / 2) ≤ w := (min_le_left _ _).trans (min_le_left _ _)
    have hdε : min (min w (ε / 2)) (b / 2) ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hdb : min (min w (ε / 2)) (b / 2) ≤ b / 2 := min_le_right _ _
    refine ⟨_, hd, hdw, by linarith, fun u hu => h2 ⟨?_, ⟨by linarith [hu.1], hu.2⟩⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have huniq : ∀ (a : ℝ) (τ1 τ2 : ℝ → ℝ), Good a τ1 → Good a τ2 → ∀ u ∈ Icc a t, τ1 u = τ2 u := by
    intro a τ1 τ2 g1 g2 u hu
    have : PreconnectedSpace (Icc a t) := Subtype.preconnectedSpace isPreconnected_Icc
    have c1 : Continuous (fun v : Icc a t => τ1 v) := g1.1.domRestrict
    have c2 : Continuous (fun v : Icc a t => τ2 v) := g2.1.domRestrict
    have hclosed : IsClosed {v : Icc a t | τ1 v = τ2 v} := isClosed_eq c1 c2
    have hopen : IsOpen {v : Icc a t | τ1 v = τ2 v} := by
      refine isOpen_iff_mem_nhds.2 fun v hv => ?_
      have hv' : τ1 v = τ2 v := hv
      have hσ : 0 < τ1 v := (g1.2.2.2 v v.2).1
      obtain ⟨w, hw, -, hinj, -, -⟩ := h.lx.sec _ hσ
      have hn : Ioo (τ1 v - w) (τ1 v + w) ∈ 𝓝 (τ1 v) := Ioo_mem_nhds (by linarith) (by linarith)
      have e1 : ∀ᶠ z : Icc a t in 𝓝 v, τ1 z ∈ Ioo (τ1 v - w) (τ1 v + w) := c1.continuousAt.preimage_mem_nhds hn
      have e2 : ∀ᶠ z : Icc a t in 𝓝 v, τ2 z ∈ Ioo (τ1 v - w) (τ1 v + w) :=
        c2.continuousAt.preimage_mem_nhds (by rw [← hv']; exact hn)
      filter_upwards [e1, e2] with z h1 h2
      have hz : deck m (x (τ1 z)) = deck m (x (τ2 z)) :=
        (g1.2.2.2 z z.2).2.symm.trans (g2.2.2.2 z z.2).2
      exact hinj (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) ((ev_deck_inj m).1 hz)
    have hat : a ≤ t := hu.1.trans hu.2
    have hne : {v : Icc a t | τ1 v = τ2 v}.Nonempty :=
      ⟨⟨t, hat, le_rfl⟩, by show τ1 t = τ2 t; rw [g1.2.2.1, g2.2.2.1]⟩
    have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
    have : (⟨u, hu⟩ : Icc a t) ∈ {v : Icc a t | τ1 v = τ2 v} := by rw [hall]; trivial
    exact this
  have hrestr : ∀ (a b : ℝ) (τ : ℝ → ℝ), Good a τ → a ≤ b → Good b τ := by
    intro a b τ g hab
    have hsub : Icc b t ⊆ Icc a t := Icc_subset_Icc hab le_rfl
    exact ⟨g.1.mono hsub, g.2.1.mono hsub, g.2.2.1, fun u hu => g.2.2.2 u (hsub hu)⟩
  let G : Set ℝ := {a | 0 ≤ a ∧ a < t ∧ ∃ τ, Good a τ}
  have hGne : G.Nonempty := by
    obtain ⟨w, τ, hw, hc, hmo, hτ, he⟩ := hB
    obtain ⟨d, hd, hdw, hdt, hpos⟩ := hshrink τ t w s hw htpos hc hτ hs
    have hsub : Icc (t - d) t ⊆ Icc (t - w) t := Icc_subset_Icc (by linarith) le_rfl
    exact ⟨t - d, by linarith, by linarith, τ, hc.mono hsub, hmo.mono hsub, hτ,
      fun u hu => ⟨hpos u hu, he u (hsub hu)⟩⟩
  have hGbdd : BddBelow G := ⟨0, fun a ha => ha.1⟩
  obtain ⟨a, ha⟩ : ∃ a, a = sInf G := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact le_csInf hGne fun b hb => hb.1
  have hat : a < t := by
    obtain ⟨b, hb⟩ := hGne
    have : a ≤ b := by
      rw [ha]
      exact csInf_le hGbdd hb
    exact this.trans_lt hb.2.1
  have hbelow : ∀ u, a < u → ∃ b ∈ G, b < u := fun u hu => exists_lt_of_csInf_lt hGne (by rw [← ha]; exact hu)
  -- one function on `(a, t]` which agrees with every partial one
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, ∀ b ∈ G, ∀ τ, Good b τ → ∀ u ∈ Icc b t, T u = τ u := by
    refine ⟨fun u => Classical.epsilon fun r => ∃ b ∈ G, ∃ τ, Good b τ ∧ b ≤ u ∧ u ≤ t ∧ τ u = r, ?_⟩
    intro b hb τ g u hu
    have hex : ∃ r, ∃ b ∈ G, ∃ τ, Good b τ ∧ b ≤ u ∧ u ≤ t ∧ τ u = r := ⟨τ u, b, hb, τ, g, hu.1, hu.2, rfl⟩
    obtain ⟨b', -, τ', g', hb'u, -, hr⟩ := Classical.epsilon_spec hex
    refine hr.symm.trans (huniq (max b b') τ' τ ?_ ?_ u ⟨max_le hu.1 hb'u, hu.2⟩)
    · exact hrestr _ _ _ g' (le_max_right _ _)
    · exact hrestr _ _ _ g (le_max_left _ _)
  have hTi : ∀ u ∈ Ioc a t, ∃ b τ, b ∈ G ∧ Good b τ ∧ b < u ∧ T u = τ u := by
    intro u hu
    obtain ⟨b, hb, hbu⟩ := hbelow u hu.1
    obtain ⟨-, -, τ, g⟩ := id hb
    exact ⟨b, τ, hb, g, hbu, hT b hb τ g u ⟨hbu.le, hu.2⟩⟩
  have hTpos : ∀ u ∈ Ioc a t, 0 < T u ∧ y u = deck m (x (T u)) := by
    intro u hu
    obtain ⟨b, τ, -, g, hbu, e⟩ := hTi u hu
    rw [e]
    exact g.2.2.2 u ⟨hbu.le, hu.2⟩
  have hTmono : ∀ u ∈ Ioc a t, ∀ v ∈ Ioc a t, u < v → T u < T v := by
    intro u hu v hv huv
    obtain ⟨b, τ, hb, g, hbu, e⟩ := hTi u hu
    have huI : u ∈ Icc b t := ⟨hbu.le, hu.2⟩
    have hvI : v ∈ Icc b t := ⟨hbu.le.trans huv.le, hv.2⟩
    rw [e, hT b hb τ g v hvI]
    exact g.2.1 huI hvI huv
  have himne : (T '' Ioc a t).Nonempty := ⟨T t, t, ⟨hat, le_rfl⟩, rfl⟩
  have himbdd : BddBelow (T '' Ioc a t) := ⟨0, by
    rintro _ ⟨u, hu, rfl⟩
    exact (hTpos u hu).1.le⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sInf (T '' Ioc a t) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact le_csInf himne (by rintro _ ⟨u, hu, rfl⟩; exact (hTpos u hu).1.le)
  have hσlt : ∀ u ∈ Ioc a t, σ < T u := by
    intro u hu
    obtain ⟨v, hav, hvu⟩ := exists_between hu.1
    have hv : v ∈ Ioc a t := ⟨hav, hvu.le.trans hu.2⟩
    have h1 : σ ≤ T v := by
      rw [hσ]
      exact csInf_le himbdd ⟨v, hv, rfl⟩
    exact h1.trans_lt (hTmono v hv u hu hvu)
  have hTlim : Tendsto T (𝓝[>] a) (𝓝 σ) := by
    refine tendsto_order.2 ⟨fun l hl => ?_, fun r hr => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hat] with u hu
      exact hl.trans (hσlt u ⟨hu.1, hu.2.le⟩)
    · obtain ⟨_, ⟨v, hv, rfl⟩, hvr⟩ := exists_lt_of_csInf_lt himne (by rw [← hσ]; exact hr)
      filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
      exact (hTmono u ⟨hu.1, hu.2.le.trans hv.2⟩ v hv hu.2).trans hvr
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ℝ → ℝ, τ' = fun u => if u ≤ a then σ else T u := ⟨_, rfl⟩
  have hτ'a : τ' a = σ := by rw [hτ']; exact ite_eq_left le_rfl
  have hτ'T : ∀ u, a < u → τ' u = T u := fun u hu => by rw [hτ']; exact ite_eq_right (not_le.2 hu)
  have hcont : ContinuousOn τ' (Icc a t) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with hua | hua
    · subst hua
      have h1 : ContinuousWithinAt τ' (Ioi a) a := by
        show Tendsto τ' (𝓝[>] a) (𝓝 (τ' a))
        rw [hτ'a]
        refine hTlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact (hτ'T v hv).symm
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
    · obtain ⟨b, hb, hbu⟩ := hbelow u hua
      obtain ⟨-, -, τ, g⟩ := id hb
      have h1 : ContinuousWithinAt τ (Icc a t) u := by
        refine (g.1 u ⟨hbu.le, hu.2⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbu), self_mem_nhdsWithin] with v h2 h3
        exact ⟨le_of_lt h2, h3.2⟩
      have h4 : ∀ v, a < v → b < v → v ≤ t → τ' v = τ v := fun v hav hbv hvt => by
        rw [hτ'T v hav, hT b hb τ g v ⟨hbv.le, hvt⟩]
      refine h1.congr_of_eventuallyEq ?_ (h4 u hua hbu hu.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbu), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hua),
        self_mem_nhdsWithin] with v h2 h3 h5
      exact h4 v h3 h2 h5.2
  have hmono : StrictMonoOn τ' (Icc a t) := by
    intro u hu v hv huv
    have hav : a < v := hu.1.trans_lt huv
    rcases eq_or_lt_of_le hu.1 with hua | hua
    · rw [← hua, hτ'a, hτ'T v hav]
      exact hσlt v ⟨hav, hv.2⟩
    · rw [hτ'T u hua, hτ'T v hav]
      exact hTmono u ⟨hua, hu.2⟩ v ⟨hav, hv.2⟩ huv
  have hτ't : τ' t = s := by
    obtain ⟨b, τ, -, g, -, e⟩ := hTi t ⟨hat, le_rfl⟩
    rw [hτ'T t hat, e, g.2.2.1]
  have hya : y a = deck m (x σ) := by
    have h1 : Tendsto y (𝓝[>] a) (𝓝 (y a)) := h.ly.cont.continuousAt.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun u => deck m (x (T u))) (𝓝[>] a) (𝓝 (deck m (x σ))) :=
      (((ev_deck_cont m).comp h.lx.cont).tendsto σ).comp hTlim
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hat] with u hu
    exact (hTpos u ⟨hu.1, hu.2.le⟩).2.symm
  have hσpos : 0 < σ := by
    rcases eq_or_lt_of_le hσ0 with h1 | h1
    · exact absurd (by rw [hya, ← h1] : y a = deck m (x 0)).symm (h.startx m a ha0)
    · exact h1
  have hgood : Good a τ' := by
    refine ⟨hcont, hmono, hτ't, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.1 with hua | hua
    · rw [← hua, hτ'a]
      exact ⟨hσpos, hya⟩
    · rw [hτ'T u hua]
      exact hTpos u ⟨hua, hu.2⟩
  have hapos : 0 < a := by
    rcases eq_or_lt_of_le ha0 with h1 | h1
    · exact absurd (by rw [h1]; exact hya.symm : deck m (x σ) = y 0) (h.starty m σ hσ0)
    · exact h1
  have hmeet : deck m (x σ) = y a := hya.symm
  have hnb : ¬Bef (up m x) y σ a := by
    rintro ⟨w, τ2, hw, hc, hmo, hτ2, he⟩
    obtain ⟨d, hd, hdw, hda, hpos⟩ := hshrink τ2 a w σ hw hapos hc hτ2 hσpos
    have hsub : Icc (a - d) a ⊆ Icc (a - w) a := Icc_subset_Icc (by linarith) le_rfl
    have h1 : a - d ≤ a := by linarith
    obtain ⟨E1, hE1⟩ : ∃ E : ℝ → ℝ, E = IccExtend h1 ((Icc (a - d) a).domRestrict τ2) := ⟨_, rfl⟩
    obtain ⟨E2, hE2⟩ : ∃ E : ℝ → ℝ, E = IccExtend hat.le ((Icc a t).domRestrict τ') := ⟨_, rfl⟩
    have v1 : ∀ u ∈ Icc (a - d) a, E1 u = τ2 u := fun u hu => by rw [hE1, IccExtend_of_mem h1 _ hu]; rfl
    have v2 : ∀ u ∈ Icc a t, E2 u = τ' u := fun u hu => by rw [hE2, IccExtend_of_mem hat.le _ hu]; rfl
    have c1 : Continuous E1 := hE1 ▸ (hc.mono hsub).domRestrict.Icc_extend'
    have c2 : Continuous E2 := hE2 ▸ hcont.domRestrict.Icc_extend'
    obtain ⟨τ3, hτ3⟩ : ∃ τ3 : ℝ → ℝ, τ3 = fun u => if u ≤ a then E1 u else E2 u := ⟨_, rfl⟩
    have hc3 : Continuous τ3 := by
      rw [hτ3]
      refine Continuous.if_le c1 c2 continuous_id continuous_const fun u hu => ?_
      have hua : u = a := hu
      rw [hua, v1 a ⟨h1, le_rfl⟩, v2 a ⟨le_rfl, hat.le⟩, hτ2, hτ'a]
    have w1 : ∀ u ∈ Icc (a - d) a, τ3 u = τ2 u := fun u hu => by
      rw [hτ3]
      exact (ite_eq_left hu.2).trans (v1 u hu)
    have w2 : ∀ u ∈ Icc a t, τ3 u = τ' u := fun u hu => by
      rcases eq_or_lt_of_le hu.1 with hua | hua
      · rw [← hua, w1 a ⟨h1, le_rfl⟩, hτ2, hτ'a]
      · rw [hτ3]
        exact (ite_eq_right (not_le.2 hua)).trans (v2 u hu)
    have hg3 : Good (a - d) τ3 := by
      refine ⟨hc3.continuousOn, ?_, ?_, ?_⟩
      · intro u hu v hv huv
        rcases le_or_gt v a with hva | hva
        · have hu' : u ∈ Icc (a - d) a := ⟨hu.1, huv.le.trans hva⟩
          have hv' : v ∈ Icc (a - d) a := ⟨hv.1, hva⟩
          rw [w1 u hu', w1 v hv']
          exact hmo (hsub hu') (hsub hv') huv
        have hv' : v ∈ Icc a t := ⟨hva.le, hv.2⟩
        rcases le_or_gt a u with hau | hau
        · have hu' : u ∈ Icc a t := ⟨hau, hu.2⟩
          rw [w2 u hu', w2 v hv']
          exact hmono hu' hv' huv
        have hu' : u ∈ Icc (a - d) a := ⟨hu.1, hau.le⟩
        have haa : a ∈ Icc (a - d) a := ⟨h1, le_rfl⟩
        have k1 : τ2 u < σ := hτ2 ▸ hmo (hsub hu') (hsub haa) hau
        have k2 : σ < τ' v := hτ'a ▸ hmono ⟨le_rfl, hat.le⟩ hv' hva
        rw [w1 u hu', w2 v hv']
        exact k1.trans k2
      · rw [w2 t ⟨hat.le, le_rfl⟩, hτ't]
      · intro u hu
        rcases le_or_gt u a with hua | hua
        · have hu' : u ∈ Icc (a - d) a := ⟨hu.1, hua⟩
          rw [w1 u hu']
          exact ⟨hpos u hu', he u (hsub hu')⟩
        · have hu' : u ∈ Icc a t := ⟨hua.le, hu.2⟩
          rw [w2 u hu']
          exact hgood.2.2.2 u hu'
    have hmemG : a - d ∈ G := ⟨by linarith, by linarith, τ3, hg3⟩
    have : a ≤ a - d := by
      have k : sInf G ≤ a - d := csInf_le hGbdd hmemG
      rwa [← ha] at k
    linarith
  have hQy : up m x σ = y a := hmeet
  have haft : Aft (up m x) y σ a := by
    have e : a + (t - a) = t := by ring
    refine ⟨t - a, τ', by linarith, ?_, ?_, hτ'a, fun u hu => ?_⟩
    · rw [e]; exact hcont
    · rw [e]; exact hmono
    · rw [e] at hu
      exact (hgood.2.2.2 u hu).2
  have hR := ((h.rule m hm σ a hσpos hapos hQy).2 hnb).1
  obtain ⟨e, D, hA⟩ := hR.ex
  have hzero : e.sign * (c + m * (P + β) + P * D) = 0 := by
    rcases lt_trichotomy (e.sign * (c + m * (P + β) + P * D)) 0 with hlt | heq | hgt'
    · exfalso
      obtain ⟨f, hstr, -, haf⟩ := hR.neg e D hA hlt
      obtain ⟨-, -, N, hN, -, him⟩ := hstr
      have h1 : ∀ᶠ u in 𝓝[>] a, T u ∈ N := hTlim.eventually hN
      have h2 : ∀ᶠ u in 𝓝[>] a, ht f e.opp y u = 0 := by
        filter_upwards [h1, Ioo_mem_nhdsGT hat] with u hu hu'
        have k : Complex.exp (y u) = Complex.exp (up m x (T u)) :=
          congrArg Complex.exp (hTpos u ⟨hu'.1, hu'.2.le⟩).2
        unfold ht
        rw [k, him _ hu, mul_zero]
      obtain ⟨u, hu, hu0⟩ := (haf.and_eventually h2).exists
      rw [hu0] at hu
      exact lt_irrefl _ hu
    · exact heq
    · exfalso
      obtain ⟨-, w, hw, hfree⟩ := hR.pos e D hA hgt'
      exact hfree σ a (by simpa using hw) (by simpa using hw) haft
  have hta : t0 < a := by
    by_contra hle
    have hle' : a ≤ t0 := not_lt.1 hle
    have htI : t0 ∈ Icc a t := ⟨hle', ht'.le⟩
    obtain ⟨hp0, hy0⟩ := hgood.2.2.2 t0 htI
    have hst := at_start h h0 hm hp0 hy0.symm
    rcases eq_or_lt_of_le hle' with h1 | h1
    · have e1 : τ' t0 = σ := by rw [← h1, hτ'a]
      rw [e1] at hst
      have := hst.2 e D (by rw [← h1]; exact hA)
      linarith
    · have e : t0 - (t0 - a) = a := by ring
      refine hst.1 ⟨t0 - a, τ', by linarith, ?_, ?_, rfl, fun u hu => ?_⟩
      · rw [e]; exact hcont.mono (Icc_subset_Icc le_rfl ht'.le)
      · rw [e]; exact hmono.mono (Icc_subset_Icc le_rfl ht'.le)
      · rw [e] at hu
        exact (hgood.2.2.2 u ⟨hu.1, hu.2.trans ht'.le⟩).2
  exact ⟨σ, a, hσpos, hta, hat, hmeet, hnb, e, D, hA, hzero⟩

/-- A later crossing gives a first event. -/
theorem first_event (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {n : ℤ} (hn : Adm β n) {s t : ℝ}
    {e : Side} (hs : 0 < s) (ht : t0 < t) (hst : deck n (x s) = y t) (hC : Crs (up n x) y s t e) :
    ∃ m s1 t1 e1 D1, Event P β c x y Sx Sy t0 m s1 t1 e1 D1 := by
  have hP := h.pos
  let F : Set ℝ := {u | t0 < u ∧ ∃ (m : ℤ) (s : ℝ), Adm β m ∧ 0 < s ∧ deck m (x s) = y u ∧ ¬Bef (up m x) y s u ∧
    ∃ e D, Arr (up m x) y Sx Sy s u e D ∧ e.sign * (c + m * (P + β) + P * D) ≤ 0}
  have hback : ∀ (m : ℤ) (s u : ℝ), Adm β m → 0 < s → t0 < u → deck m (x s) = y u → Bef (up m x) y s u →
      ∃ u' ∈ F, u' < u := by
    intro m s u hm hs' hu _ hB
    obtain ⟨s', t', h1, h2, h3, h4, h5, e, D, h6, h7⟩ := ev_back h h0 hm hs' hu hB
    exact ⟨t', ⟨h2, m, s', hm, h1, h4, h5, e, D, h6, h7.le⟩, h3⟩
  have hFne : F.Nonempty := by
    have htpos : 0 < t := h0.ht.trans ht
    have hnb : ¬Bef (up n x) y s t := crs_fresh hs htpos (h.rule n hn) hst hC
    obtain ⟨D, hA, hlt⟩ := ((h.rule n hn s t hs htpos hst).2 hnb).1.crs e hC
    exact ⟨t, ht, n, s, hn, hs, hst, hnb, e, D, hA, hlt.le⟩
  have hFbdd : BddBelow F := ⟨t0, fun u hu => hu.1.le⟩
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = sInf F := ⟨_, rfl⟩
  have ht10 : t0 ≤ t1 := by
    rw [ht1]
    exact le_csInf hFne fun u hu => hu.1.le
  have hinf : ∀ u ∈ F, t1 ≤ u := fun u hu => by
    rw [ht1]
    exact csInf_le hFbdd hu
  have ht1pos : 0 < t1 := h0.ht.trans_le ht10
  obtain ⟨v, hv, hvt⟩ : ∃ v : ℕ → ℝ, (∀ k, v k ∈ F) ∧ Tendsto v atTop (𝓝 t1) := by
    refine mem_closure_iff_seq_limit.1 ?_
    rw [ht1]
    exact csInf_mem_closure hFne hFbdd
  have hv' := fun k => (hv k).2
  choose m s' hm hs' hmeet hnb' e' D' hA hle using hv'
  have hyv : Tendsto (fun k => y (v k)) atTop (𝓝 (y t1)) := (h.ly.cont.tendsto t1).comp hvt
  have hny : ∀ᶠ k in atTop, ‖y (v k)‖ ≤ ‖y t1‖ + 1 :=
    (hyv.norm.eventually (gt_mem_nhds (lt_add_one ‖y t1‖))).mono fun k hk => le_of_lt hk
  obtain ⟨S0, hS0⟩ := eventually_atTop.1 (h.lx.esc.eventually_gt_atTop (‖y t1‖ + 1))
  have hsS : ∀ᶠ k in atTop, s' k ∈ Icc 0 S0 := by
    filter_upwards [hny] with k hk
    refine ⟨(hs' k).le, le_of_not_gt fun hlt => ?_⟩
    have h1 := hS0 (s' k) hlt.le
    have h2 : (x (s' k)).re = (y (v k)).re := by rw [← hmeet k, ev_deck_re]
    rw [h2] at h1
    exact absurd ((Complex.abs_re_le_norm _).trans hk) (not_le.2 h1)
  obtain ⟨Bx, hBx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S0)).exists_bound_of_continuousOn h.lx.cont.continuousOn
  have h2pi : (0 : ℝ) < fullTurn := by
    unfold fullTurn
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (‖y t1‖ + 1 + Bx) / fullTurn := ⟨_, rfl⟩
  have hmM : ∀ᶠ k in atTop, (m k : ℝ) ∈ Icc (-M) M := by
    filter_upwards [hny, hsS] with k hk hk'
    have h1 : (y (v k)).im = (x (s' k)).im + fullTurn * m k := by rw [← hmeet k, ev_deck_im]
    have h2 : |(y (v k)).im| ≤ ‖y t1‖ + 1 := (Complex.abs_im_le_norm _).trans hk
    have h3 : |(x (s' k)).im| ≤ Bx := (Complex.abs_im_le_norm _).trans (hBx _ hk')
    have h4 : |fullTurn * (m k : ℝ)| ≤ ‖y t1‖ + 1 + Bx := by
      rw [abs_le] at h2 h3 ⊢
      exact ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    have h5 : |(m k : ℝ)| ≤ M := by
      rw [hM, le_div_iff₀ h2pi]
      rw [abs_mul, abs_of_pos h2pi, mul_comm] at h4
      exact h4
    exact abs_le.1 h5
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsS.and hmM)
  have hK : IsCompact (Icc (0 : ℝ) S0 ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k => (s' (k + N), (m (k + N) : ℝ)))
    (fun k => ⟨(hN (k + N) (Nat.le_add_left N k)).1, (hN (k + N) (Nat.le_add_left N k)).2⟩)
  obtain ⟨σ, μ⟩ := p
  have hidx : Tendsto (fun k => φ k + N) atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hsl : Tendsto (fun k => s' (φ k + N)) atTop (𝓝 σ) := (continuous_fst.tendsto _).comp hlim
  have hml : Tendsto (fun k => (m (φ k + N) : ℝ)) atTop (𝓝 μ) := (continuous_snd.tendsto _).comp hlim
  have hvl : Tendsto (fun k => v (φ k + N)) atTop (𝓝 t1) := hvt.comp hidx
  obtain ⟨K, hKc⟩ := Metric.tendsto_atTop.1 hml (1 / 2) (by norm_num)
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = m (φ K + N) := ⟨_, rfl⟩
  have hconst : ∀ k, K ≤ k → m (φ k + N) = m0 := by
    intro k hk
    have h1 := hKc k hk
    have h2 := hKc K le_rfl
    have h3 : dist (m (φ k + N) : ℝ) (m0 : ℝ) < 1 := by
      rw [hm0]
      calc _ ≤ dist (m (φ k + N) : ℝ) μ + dist (m (φ K + N) : ℝ) μ := dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    rw [Real.dist_eq, abs_lt] at h3
    have h4 : (-1 : ℤ) < m (φ k + N) - m0 := by exact_mod_cast h3.1
    have h5 : m (φ k + N) - m0 < 1 := by exact_mod_cast h3.2
    omega
  have hadm : Adm β m0 := hm0 ▸ hm (φ K + N)
  have hmeet1 : deck m0 (x σ) = y t1 := by
    have h1 : Tendsto (fun k => deck m0 (x (s' (φ k + N)))) atTop (𝓝 (deck m0 (x σ))) :=
      (((ev_deck_cont m0).comp h.lx.cont).tendsto σ).comp hsl
    have h2 : Tendsto (fun k => y (v (φ k + N))) atTop (𝓝 (y t1)) := (h.ly.cont.tendsto t1).comp hvl
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [← hconst k hk]
    exact (hmeet _).symm
  have hσpos : 0 < σ := by
    have h1 : 0 ≤ σ := hp.1.1
    rcases eq_or_lt_of_le h1 with h2 | h2
    · exact absurd (by rw [h2]; exact hmeet1 : deck m0 (x 0) = y t1) (h.startx m0 t1 ht1pos.le)
    · exact h2
  have hnb1 : ¬Bef (up m0 x) y σ t1 := by
    rcases eq_or_lt_of_le ht10 with h1 | h1
    · have := (at_start h h0 hadm hσpos (h1 ▸ hmeet1)).1
      rwa [h1] at this
    · intro hB
      obtain ⟨u', hu', hlt⟩ := hback m0 σ t1 hadm hσpos h1 hmeet1 hB
      exact absurd (hinf u' hu') (not_le.2 hlt)
  have hQ : up m0 x σ = y t1 := hmeet1
  have hR := ((h.rule m0 hadm σ t1 hσpos ht1pos hQ).2 hnb1).1
  obtain ⟨e1, D1, hA1⟩ := hR.ex
  have hgap : e1.sign * (c + m0 * (P + β) + P * D1) ≤ 0 := by
    by_contra hpos
    obtain ⟨w, hw, hnear⟩ := near_touch hP hσpos ht1pos (sec_up m0 (h.lx.sec σ hσpos)) (h.ly.sec t1 ht1pos)
      (h.rule m0 hadm) hQ hnb1 hA1 (not_le.1 hpos)
    have k1 : ∀ᶠ k in atTop, |s' (φ k + N) - σ| < w := by
      refine (Metric.tendsto_nhds.1 hsl w hw).mono fun k hk => ?_
      rwa [Real.dist_eq] at hk
    have k2 : ∀ᶠ k in atTop, |v (φ k + N) - t1| < w := by
      refine (Metric.tendsto_nhds.1 hvl w hw).mono fun k hk => ?_
      rwa [Real.dist_eq] at hk
    obtain ⟨k, ⟨a1, a2⟩, a3⟩ := ((k1.and k2).and (eventually_ge_atTop K)).exists
    have hm' := hconst k a3
    have hmk : up m0 x (s' (φ k + N)) = y (v (φ k + N)) := by
      rw [← hm']
      exact hmeet _
    have hAk := hA (φ k + N)
    have hlek := hle (φ k + N)
    rw [hm'] at hAk hlek
    exact absurd ((hnear _ _ a1 a2 hmk).2 _ _ hAk) (not_lt.2 hlek)
  have ht01 : t0 < t1 := by
    rcases eq_or_lt_of_le ht10 with h1 | h1
    · have h2 := (at_start h h0 hadm hσpos (h1 ▸ hmeet1)).2 e1 D1 (by rw [h1]; exact hA1)
      exact absurd hgap (not_le.2 h2)
    · exact h1
  refine ⟨m0, σ, t1, e1, D1, ⟨hadm, hσpos, ht01, hmeet1, hA1, hR.low e1 D1 hA1, hgap, ?_, ?_⟩⟩
  · intro n' s u hn' hs'' hu hlt hm'
    rcases eq_or_lt_of_le hu with h1 | h1
    · subst h1
      exact at_start h h0 hn' hs'' hm'
    have hnbu : ¬Bef (up n' x) y s u := by
      intro hB
      obtain ⟨u', hu', hlt'⟩ := hback n' s u hn' hs'' h1 hm' hB
      exact absurd (hinf u' hu') (not_le.2 (hlt'.trans hlt))
    refine ⟨hnbu, fun e D hA' => ?_⟩
    by_contra hle'
    have : u ∈ F := ⟨h1, n', s, hn', hs'', hm', hnbu, e, D, hA', not_lt.1 hle'⟩
    exact absurd (hinf u this) (not_le.2 hlt)
  · intro n' s hn' hs'' hm' hB
    obtain ⟨u', hu', hlt'⟩ := hback n' s t1 hn' hs'' ht01 hm' hB
    exact absurd (hinf u' hu') (not_le.2 hlt')

variable {m : ℤ} {s1 t1 : ℝ} {e1 : Side} {D1 : ℤ}

private theorem ev_mem_ball (p q : ℝ × ℝ) (r : ℝ) :
    q ∈ Metric.closedBall p r ↔ |q.1 - p.1| ≤ r ∧ |q.2 - p.2| ≤ r := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]

private theorem ev_nrm {z : ℂ} (_hz : z.re ≠ 0) : (‖z‖ : ℂ) * Complex.exp ((nrm z : ℂ) * Complex.I) = z := by
  unfold nrm
  split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I z
  · have k := Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg] at k
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    linear_combination -k

private theorem ev_const {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hk : ∀ v ∈ Icc a b, ∃ k : ℤ, g v = k * (2 * π)) : ∀ v ∈ Icc a b, g v = g a := by
  intro v hv
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨k, e1⟩ := hk a ha
  obtain ⟨l, e2⟩ := hk v hv
  have odd : ∀ n : ℤ, ∀ u ∈ Icc a b, g u ≠ n * (2 * π) + π := by
    intro n u hu he
    obtain ⟨j, e3⟩ := hk u hu
    have h1 : ((2 * j - 2 * n - 1 : ℤ) : ℝ) * π = 0 := by
      push_cast
      linear_combination he - e3
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 : (2 * j - 2 * n - 1 : ℤ) = 0 := by exact_mod_cast h2
      omega
    · exact Real.pi_ne_zero h2
  have hpi := Real.pi_pos
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · have h1 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    have h2 : (k : ℝ) * (2 * π) + π ∈ Icc (g a) (g v) := by
      rw [e1, e2]
      exact ⟨by linarith, by nlinarith⟩
    obtain ⟨u, hu, he⟩ := isPreconnected_Icc.intermediate_value ha hv hg h2
    exact absurd he (odd k u hu)
  · rw [e1, e2, hkl]
  · have h1 : (l : ℝ) + 1 ≤ k := by exact_mod_cast hkl
    have h2 : (l : ℝ) * (2 * π) + π ∈ Icc (g v) (g a) := by
      rw [e1, e2]
      exact ⟨by linarith, by nlinarith⟩
    obtain ⟨u, hu, he⟩ := isPreconnected_Icc.intermediate_value hv ha hg h2
    exact absurd he (odd l u hu)

/-- 3.3: the lift on the rectangle up to the event, normalised at the far time. -/
theorem rect_lift (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {n : ℤ} (hn : Adm β n) {a T : ℝ} (ha : 0 < a) {d : Bool} (hT : Far x a T d)
    (hy : ∀ t ∈ Icc t0 t1, if d then (y t).re < (x T).re else (x T).re < (y t).re) :
    ∃ F : ℝ → ℝ → ℝ, LiftOn (Icc a T ×ˢ Icc t0 t1) (up n x) y F ∧ ∀ t ∈ Icc t0 t1, F T t = nrm (up n x T - y t) := by
  have haT : a < T := hT.1
  have ht01 : t0 < t1 := h1.ht
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set (ℝ × ℝ), Q = Icc a T ×ˢ Icc t0 t1 := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun p => up n x p.1 - y p.2 := ⟨_, rfl⟩
  have hwv : ∀ q : ℝ × ℝ, w q = up n x q.1 - y q.2 := fun q => by rw [hwdef]
  have hw0 : ∀ q : ℝ × ℝ, w q ≠ 0 ↔ up n x q.1 ≠ y q.2 := fun q => by rw [hwv, sub_ne_zero]
  have hQc : Convex ℝ Q := by
    rw [hQdef]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hQk : IsCompact Q := by
    rw [hQdef]
    exact isCompact_Icc.prod isCompact_Icc
  have hup : Continuous (up n x) := (ev_deck_cont n).comp h.lx.cont
  have hwc : Continuous w := by
    rw [hwdef]
    exact (hup.comp continuous_fst).sub (h.ly.cont.comp continuous_snd)
  have hbox : ∀ p ∈ Q, ∀ r : ℝ, Metric.closedBall p r ∩ Q =
      Icc (max a (p.1 - r)) (min T (p.1 + r)) ×ˢ Icc (max t0 (p.2 - r)) (min t1 (p.2 + r)) := by
    intro p _ r
    ext q
    simp only [hQdef, mem_inter_iff, ev_mem_ball, mem_prod, mem_Icc, abs_sub_le_iff, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨k5, k6⟩, k7, k8⟩
      exact ⟨⟨⟨k5, by linarith⟩, k6, by linarith⟩, ⟨k7, by linarith⟩, k8, by linarith⟩
    · rintro ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨k5, k6⟩, k7, k8⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ⟨k1, k3⟩, k5, k7⟩
  have hnhds : ∀ p : ℝ × ℝ, ∀ r : ℝ, 0 < r → Metric.closedBall p r ∩ Q ∈ 𝓝[Q] p := fun p r hr =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p hr)) self_mem_nhdsWithin
  have hzero : ∀ p ∈ Q, up n x p.1 = y p.2 → ∃ r : ℝ, 0 < r ∧ ∃ J : Set ℝ, (∀ v ∈ Icc t0 t1, v ∈ J) ∧
      Grid (up n x) y p.1 p.2 r J ∧ ∃ (e : Side) (D : ℤ) (F : ℝ → ℝ → ℝ), Form (up n x) y Sx Sy p.1 p.2 e D r J F := by
    intro p hp hz
    rw [hQdef] at hp
    have hs : 0 < p.1 := ha.trans_le hp.1.1
    have ht' : 0 < p.2 := h0.ht.trans_le hp.2.1
    have hO := h.rule n hn
    rcases lt_or_eq_of_le hp.2.2 with hlt | heq
    · have hc := h1.contacts n p.1 p.2 hn hs hp.2.1 hlt hz
      obtain ⟨e, D, hA⟩ := ((hO _ _ hs ht' hz).2 hc.1).1.ex
      have hTc := touch_of h.pos hs ht' (sec_up n (h.lx.sec _ hs)) (h.ly.sec _ ht') hO hz hc.1 hA (hc.2 e D hA)
      obtain ⟨r, hr, hG, F, hF⟩ := hTc.tch
      exact ⟨r, hr, univ, fun _ _ => trivial, hG, e, D, F, hF⟩
    · have hz1 : up n x p.1 = y t1 := heq ▸ hz
      have hnb : ¬Bef (up n x) y p.1 p.2 := by
        rw [heq]
        exact h1.last n p.1 hn hs hz1
      obtain ⟨e, D, hA⟩ := ((hO _ _ hs ht' hz).2 hnb).1.ex
      have hM := meet_of h.pos hs ht' (sec_up n (h.lx.sec _ hs)) (h.ly.sec _ ht') hO hz hnb (ev_low h hn hs ht' hz hnb) hA
      obtain ⟨r, hr, hG, F, hF⟩ := hM.toF
      exact ⟨r, hr, Iic p.2, fun v hv => by rw [heq]; exact hv.2, hG, e, D, F, hF⟩
  have hloc : ∀ p ∈ Q, ∀ U ∈ 𝓝 p, ∃ V, V ⊆ U ∩ Q ∧ V ∈ 𝓝[Q] p ∧ IsConnected {q | q ∈ V ∧ w q ≠ 0} := by
    intro p hp U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    by_cases hz : w p = 0
    · have hz' : up n x p.1 = y p.2 := by rwa [hwv, sub_eq_zero] at hz
      obtain ⟨r0, hr0, J, hJ, hG, e, D, F, hF⟩ := hzero p hp hz'
      obtain ⟨r, hrdef⟩ : ∃ r, r = min ε r0 := ⟨_, rfl⟩
      have hr : 0 < r := hrdef ▸ lt_min hε hr0
      have hrε : r ≤ ε := hrdef ▸ min_le_left _ _
      have hrr : r ≤ r0 := hrdef ▸ min_le_right _ _
      have hp' : p.1 ∈ Icc a T ∧ p.2 ∈ Icc t0 t1 := by rwa [hQdef] at hp
      obtain ⟨⟨pa, pT⟩, pt0, pt1⟩ := hp'
      refine ⟨Metric.closedBall p r ∩ Q, fun q hq => ⟨hεU (Metric.closedBall_subset_closedBall hrε hq.1), hq.2⟩,
        hnhds p r hr, ?_, ?_⟩
      · have hs12 : max a (p.1 - r) < min T (p.1 + r) :=
          max_lt (lt_min haT (by linarith)) (lt_min (by linarith) (by linarith))
        have k1 : max a (p.1 - r) ≤ p.1 := max_le pa (by linarith)
        have k2 : p.1 ≤ min T (p.1 + r) := le_min pT (by linarith)
        have k3 : p.1 - r0 ≤ max a (p.1 - r) := le_trans (by linarith) (le_max_right _ _)
        have k4 : min T (p.1 + r) ≤ p.1 + r0 := (min_le_right _ _).trans (by linarith)
        have mem : ∀ u ∈ Icc (max a (p.1 - r)) (min T (p.1 + r)), (u, p.2) ∈ Metric.closedBall p r ∩ Q := by
          intro u hu
          rw [hbox p hp r]
          exact ⟨hu, max_le pt0 (by linarith), le_min pt1 (by linarith)⟩
        rcases lt_or_ge p.1 (min T (p.1 + r)) with hlt | hge
        · refine ⟨(min T (p.1 + r), p.2), mem _ ⟨hs12.le, le_rfl⟩, ?_⟩
          rw [hw0]
          exact (hF.right _ ⟨hlt, k4⟩).1
        · have hlt : max a (p.1 - r) < p.1 := hs12.trans_le hge
          refine ⟨(max a (p.1 - r), p.2), mem _ ⟨le_rfl, hs12.le⟩, ?_⟩
          rw [hw0]
          exact (hF.left _ ⟨k3, hlt⟩).1
      · have hs12 : max a (p.1 - r) < min T (p.1 + r) :=
          max_lt (lt_min haT (by linarith)) (lt_min (by linarith) (by linarith))
        have ht12 : max t0 (p.2 - r) < min t1 (p.2 + r) :=
          max_lt (lt_min ht01 (by linarith)) (lt_min (by linarith) (by linarith))
        have hpre := hG (max a (p.1 - r)) (min T (p.1 + r)) (max t0 (p.2 - r)) (min t1 (p.2 + r))
          (le_trans (by linarith) (le_max_right _ _)) (max_le pa (by linarith)) (le_min pT (by linarith))
          ((min_le_right _ _).trans (by linarith)) hs12
          (le_trans (by linarith) (le_max_right _ _)) (max_le pt0 (by linarith)) (le_min pt1 (by linarith))
          ((min_le_right _ _).trans (by linarith)) ht12
          (fun v hv => hJ v ⟨(le_max_left _ _).trans hv.1, hv.2.trans (min_le_left _ _)⟩)
        have e : {q | q ∈ Metric.closedBall p r ∩ Q ∧ w q ≠ 0} = {q : ℝ × ℝ |
            q ∈ Icc (max a (p.1 - r)) (min T (p.1 + r)) ×ˢ Icc (max t0 (p.2 - r)) (min t1 (p.2 + r)) ∧
              up n x q.1 ≠ y q.2} := by
          ext q
          simp only [mem_ofPred_eq, hbox p hp r, hw0]
        rw [e]
        exact hpre
    · have h2 : {q | w q ≠ 0} ∈ 𝓝 p := (isOpen_ne.preimage hwc).mem_nhds hz
      obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hU h2)
      refine ⟨Metric.closedBall p r ∩ Q, fun q hq => ⟨(hrU hq.1).1, hq.2⟩, hnhds p r hr, ?_⟩
      have e : {q | q ∈ Metric.closedBall p r ∩ Q ∧ w q ≠ 0} = Metric.closedBall p r ∩ Q := by
        ext q
        exact ⟨fun k => k.1, fun k => ⟨k, (hrU k.1).2⟩⟩
      rw [e]
      exact ((convex_closedBall p r).inter hQc).isConnected ⟨p, Metric.mem_closedBall_self hr.le, hp⟩
  have hlift : ∀ p ∈ Q, ∃ V, V ⊆ Q ∧ V ∈ 𝓝[Q] p ∧ ∃ f : ℝ × ℝ → ℝ, ContinuousOn f {q | q ∈ V ∧ w q ≠ 0} ∧
      ∀ q ∈ V, w q ≠ 0 → w q = ‖w q‖ * Complex.exp (f q * Complex.I) := by
    intro p hp
    by_cases hz : w p = 0
    · have hz' : up n x p.1 = y p.2 := by rwa [hwv, sub_eq_zero] at hz
      obtain ⟨r, hr, J, hJ, -, e, D, F, hF⟩ := hzero p hp hz'
      have hsub : ∀ q ∈ Metric.closedBall p r ∩ Q,
          q ∈ Icc (p.1 - r) (p.1 + r) ×ˢ (Icc (p.2 - r) (p.2 + r) ∩ J) := by
        intro q hq
        obtain ⟨k1, k2⟩ := (ev_mem_ball p q r).1 hq.1
        rw [abs_le] at k1 k2
        have hq2 : q.1 ∈ Icc a T ∧ q.2 ∈ Icc t0 t1 := by
          have := hq.2
          rwa [hQdef] at this
        exact ⟨⟨by linarith [k1.1], by linarith [k1.2]⟩, ⟨by linarith [k2.1], by linarith [k2.2]⟩, hJ _ hq2.2⟩
      refine ⟨Metric.closedBall p r ∩ Q, inter_subset_right, hnhds p r hr, fun q => F q.1 q.2, ?_, ?_⟩
      · exact hF.lift.1.mono fun q hq => ⟨hsub q hq.1, (hw0 q).1 hq.2⟩
      · intro q hq hne
        have k := (hF.lift.2 q.1 q.2 (hsub q hq) ((hw0 q).1 hne)).2
        rw [← hwv] at k
        simpa only [cis] using k
    · have hpos : 0 < ‖w p‖ := norm_pos_iff.2 hz
      have h2 : {q | ‖w q - w p‖ < ‖w p‖} ∈ 𝓝 p :=
        (isOpen_lt (hwc.sub continuous_const).norm continuous_const).mem_nhds (by simpa using hpos)
      obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
      have hre : ∀ q ∈ Metric.closedBall p r, 0 < (w q / w p).re := by
        intro q hq
        have h3 : ‖w q / w p - 1‖ < 1 := by
          rw [div_sub_one hz, norm_div, div_lt_one hpos]
          exact hrU hq
        have h4 := (Complex.abs_re_le_norm (w q / w p - 1)).trans_lt h3
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h4
        linarith [h4.1]
      refine ⟨Metric.closedBall p r ∩ Q, inter_subset_right, hnhds p r hr,
        fun q => (w p).arg + (w q / w p).arg, ?_, ?_⟩
      · intro q hq
        refine (continuousAt_const.add ?_).continuousWithinAt
        have h5 : ContinuousAt (fun q => w q / w p) q := (hwc.div_const _).continuousAt
        exact (Complex.continuousAt_arg (Or.inl (hre q hq.1.1))).comp (f := fun q => w q / w p) h5
      · intro q hq _
        have k1 := Complex.norm_mul_exp_arg_mul_I (w p)
        have k2 := Complex.norm_mul_exp_arg_mul_I (w q / w p)
        have k3 : w p * (w q / w p) = w q := mul_div_cancel₀ _ hz
        have k4 : ‖w q‖ = ‖w p‖ * ‖w q / w p‖ := by rw [← norm_mul, k3]
        rw [k4]
        push_cast
        rw [add_mul, Complex.exp_add]
        linear_combination (-(‖w q / w p‖ : ℂ) * Complex.exp ((w q / w p).arg * Complex.I)) * k1 - (w p) * k2 - k3
  obtain ⟨-, F0, F0c, F0a⟩ := PatchLift.patch_lift hQc hQk hwc.continuousOn hloc hlift
  have hmemT : ∀ v ∈ Icc t0 t1, ((T, v) : ℝ × ℝ) ∈ Q := fun v hv => by
    rw [hQdef]
    exact ⟨⟨haT.le, le_rfl⟩, hv⟩
  have hre : ∀ v ∈ Icc t0 t1, if d then 0 < (w (T, v)).re else (w (T, v)).re < 0 := by
    intro v hv
    have k := hy v hv
    have e : (w (T, v)).re = (x T).re - (y v).re := by
      rw [hwv, Complex.sub_re]
      show (deck n (x T)).re - (y v).re = _
      rw [ev_deck_re]
    rw [e]
    cases d
    · simp only [Bool.false_eq_true, ite_false] at k ⊢
      linarith
    · simp only [ite_true] at k ⊢
      linarith
  have hne : ∀ v ∈ Icc t0 t1, (w (T, v)).re ≠ 0 := by
    intro v hv
    have k := hre v hv
    cases d
    · simp only [Bool.false_eq_true, ite_false] at k
      exact k.ne
    · simp only [ite_true] at k
      exact k.ne'
  have hne0 : ∀ v ∈ Icc t0 t1, w (T, v) ≠ 0 := fun v hv h0' => hne v hv (by rw [h0', Complex.zero_re])
  have hsl : Continuous (fun v : ℝ => w (T, v)) := hwc.comp (continuous_const.prodMk continuous_id)
  have hnc : ContinuousOn (fun v => nrm (w (T, v))) (Icc t0 t1) := by
    cases d
    · have k : ∀ v ∈ Icc t0 t1, (w (T, v)).re < 0 := fun v hv => by
        simpa only [Bool.false_eq_true, ite_false] using hre v hv
      have c1 : ContinuousOn (fun v => π + (-w (T, v)).arg) (Icc t0 t1) := by
        intro v hv
        have h5 : ContinuousAt (fun v => -w (T, v)) v := hsl.neg.continuousAt
        have h6 : -w (T, v) ∈ Complex.slitPlane := Or.inl (by rw [Complex.neg_re]; linarith [k v hv])
        exact (continuousAt_const.add ((Complex.continuousAt_arg h6).comp (f := fun v => -w (T, v)) h5)).continuousWithinAt
      refine c1.congr fun v hv => ?_
      unfold nrm
      rw [ite_eq_right (not_lt.2 (k v hv).le)]
    · have k : ∀ v ∈ Icc t0 t1, 0 < (w (T, v)).re := fun v hv => by
        simpa only [ite_true] using hre v hv
      have c1 : ContinuousOn (fun v => (w (T, v)).arg) (Icc t0 t1) := by
        intro v hv
        have h6 : w (T, v) ∈ Complex.slitPlane := Or.inl (k v hv)
        exact ((Complex.continuousAt_arg h6).comp (f := fun v => w (T, v)) hsl.continuousAt).continuousWithinAt
      refine c1.congr fun v hv => ?_
      unfold nrm
      rw [ite_eq_left (k v hv)]
  have hgc : ContinuousOn (fun v => F0 (T, v) - nrm (w (T, v))) (Icc t0 t1) := by
    refine ContinuousOn.sub ?_ hnc
    exact F0c.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv => ⟨hmemT v hv, hne0 v hv⟩
  have hgk : ∀ v ∈ Icc t0 t1, ∃ k : ℤ, F0 (T, v) - nrm (w (T, v)) = k * (2 * π) := by
    intro v hv
    have k1 := F0a (T, v) (hmemT v hv) (hne0 v hv)
    have k2 := ev_nrm (hne v hv)
    have hn0 : (‖w (T, v)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.2 (hne0 v hv)).ne'
    have k3 : Complex.exp ((F0 (T, v) : ℂ) * Complex.I) = Complex.exp ((nrm (w (T, v)) : ℂ) * Complex.I) :=
      mul_left_cancel₀ hn0 (k1.symm.trans k2.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 k3
    refine ⟨k, ?_⟩
    have k4 : ((F0 (T, v) - nrm (w (T, v)) : ℝ) : ℂ) * Complex.I = ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero k4
  have htm : t0 ∈ Icc t0 t1 := ⟨le_rfl, ht01.le⟩
  obtain ⟨k0, hk0⟩ := hgk t0 htm
  refine ⟨fun s t => F0 (s, t) - k0 * (2 * π), ⟨?_, ?_⟩, fun v hv => ?_⟩
  · rw [← hQdef]
    exact (F0c.mono fun q hq => ⟨hq.1, (hw0 q).2 hq.2⟩).sub continuousOn_const
  · intro s t hm' hne'
    rw [← hQdef] at hm'
    have hwne : w (s, t) ≠ 0 := (hw0 (s, t)).2 hne'
    have k1 := F0a (s, t) hm' hwne
    rw [hwv] at k1 hwne
    refine ⟨hwne, ?_⟩
    have per : Complex.exp (((F0 (s, t) - k0 * (2 * π) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((F0 (s, t) : ℂ) * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k0, ?_⟩
      push_cast
      ring
    unfold cis
    rw [per]
    exact k1
  · have k := ev_const ht01.le hgc hgk v hv
    have e : w (T, v) = up n x T - y v := hwv _
    rw [← e]
    linarith

private theorem ev_O0 (h : Lines P β c x y Sx Sy) : Obeys P x y Sx Sy c := by
  have := h.rule 0 (Or.inl rfl)
  simpa only [up_zero, Int.cast_zero, zero_mul, add_zero] using this

private theorem ev_M0 (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) :
    Meet x y Sx Sy s0 t0 e0 D0 := by
  have h00 : up 0 x s0 = y t0 := by rw [up_zero]; exact h0.meet
  have hb0 : ¬Bef (up 0 x) y s0 t0 := by rw [up_zero]; exact h0.nb
  have hl0 := ev_low h (n := 0) (Or.inl rfl) h0.hs h0.ht h00 hb0
  rw [up_zero] at hl0
  exact meet_of h.pos h0.hs h0.ht (h.lx.sec s0 h0.hs) (h.ly.sec t0 h0.ht) (ev_O0 h) h0.meet h0.nb hl0 h0.arr

private theorem ev_side_ne {e e' : Side} (h : e ≠ e') : e' = e.opp := by
  cases e <;> cases e' <;> first | rfl | exact absurd rfl h

private theorem ev_b0x (e e0 : Side) {U G p : ℝ} (hp : 0 < p) (h1 : p ≤ e.sign * U) (h2 : 0 < e0.sign * G)
    (h3 : e0.sign * G ≤ p / 2) (h4 : 0 < e.opp.sign * (U + G)) : False := by
  rw [opp_sign] at h4
  cases e <;> cases e0 <;> simp only [Side.sign] at * <;> linarith

private theorem ev_b0y (e e0 : Side) {V W G p : ℝ} (hp : 0 < p) (h1 : p ≤ e.opp.sign * V) (h2 : 0 < e0.sign * G)
    (h3 : e0.sign * G ≤ p / 2) (h4 : -(p / 2) < e.sign * W) (h5 : V = W + G) : False := by
  subst h5
  rw [opp_sign] at h1
  cases e <;> cases e0 <;> simp only [Side.sign] at * <;> linarith

private theorem ev_b1x (e e1 : Side) {U G p : ℝ} (hp : 0 < p) (h1 : p ≤ e.sign * U) (h2 : -(p / 2) < e1.sign * G)
    (h3 : e1.sign * G ≤ 0) (h4 : -(p / 2) < e.opp.sign * (U + G)) : False := by
  rw [opp_sign] at h4
  cases e <;> cases e1 <;> simp only [Side.sign] at * <;> linarith

private theorem ev_b1y (e e1 : Side) {V W G p : ℝ} (hp : 0 < p) (h1 : p ≤ e.opp.sign * V) (h2 : -(p / 2) < e1.sign * G)
    (h3 : e1.sign * G ≤ 0) (h4 : -(p / 2) < e.sign * W) (h5 : V = W + G) : False := by
  subst h5
  rw [opp_sign] at h1
  cases e <;> cases e1 <;> simp only [Side.sign] at * <;> linarith

/-- 3.4 (a) -/
theorem between0 (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {k : Bool × ℤ} (hk : Adm β k.2) {u : ℝ} (hu : 0 < u)
    (hy : k.1 = true → t0 < u ∧ u ≤ t1) (hx : k ≠ (false, 0) ∨ u ≠ s0) (hc : cv x y k u = y t0) {e e' : Side} {D D' : ℤ}
    (hA : Arr (cv x y k) x (sl Sx Sy k) Sx u s0 e D) (hB : Arr (cv x y k) y (sl Sx Sy k) Sy u t0 e' D') : e = e' := by
  have hP := h.pos
  have M0 := ev_M0 h h0
  by_contra hee
  have he' : e' = e.opp := ev_side_ne hee
  obtain ⟨b, n⟩ := k
  replace hk : Adm β n := hk
  cases b
  · replace hc : up n x u = y t0 := hc
    replace hA : Arr (up n x) x Sx Sx u s0 e D := hA
    replace hB : Arr (up n x) y Sx Sy u t0 e' D' := hB
    have hne : n ≠ 0 ∨ u ≠ s0 := hx.imp (fun hh hn => hh (by rw [hn])) id
    have hself : deck n (x u) = x s0 := hc.trans h0.meet.symm
    have hfree := self_free hP h.lx hk hu h0.hs hne hself
    have hg := self_gap hP h.lx hk hu h0.hs hne hself hA
    have T1 := touch_of hP hu h0.hs (sec_up n (h.lx.sec u hu)) (h.lx.sec s0 h0.hs) (h.lx.rule n hk) hself hfree hA
      (lt_of_lt_of_le hP hg)
    obtain ⟨hnb, hpos⟩ := at_start h h0 hk hu hc
    have hg' := hpos e' D' hB
    have M2 := meet_of hP hu h0.ht (sec_up n (h.lx.sec u hu)) (h.ly.sec t0 h0.ht) (h.rule n hk) hc hnb
      (ev_low h hk hu h0.ht hc hnb) hB
    have h3 := three (sec_up n (h.lx.sec u hu)) (h.lx.sec s0 h0.hs) (h.ly.sec t0 h0.ht) T1.toMeet M0 M2 (Or.inl T1)
    have hsum : c + (n : ℝ) * (P + β) + P * D' = ((n : ℝ) * (P + β) + P * D) + (c + P * D0) := by
      rw [h3.1]; push_cast; ring
    rw [hsum, he'] at hg'
    exact ev_b0x e e0 hP hg h0.pos h0.small hg'
  · obtain ⟨hu0, hu1⟩ := hy rfl
    replace hc : up n y u = y t0 := hc
    replace hA : Arr (up n y) x Sy Sx u s0 e D := hA
    replace hB : Arr (up n y) y Sy Sy u t0 e' D' := hB
    have hne : n ≠ 0 ∨ u ≠ t0 := Or.inr hu0.ne'
    have hfree := self_free hP h.ly hk hu h0.ht hne hc
    have hg := self_gap hP h.ly hk hu h0.ht hne hc hB
    have T1 := touch_of hP hu h0.ht (sec_up n (h.ly.sec u hu)) (h.ly.sec t0 h0.ht) (h.ly.rule n hk) hc hfree hB
      (lt_of_lt_of_le hP hg)
    have hc' : up n y u = x s0 := hc.trans h0.meet.symm
    have hback : deck (-n) (x s0) = y u := by
      have k1 : deck n (y u) = x s0 := hc'
      rw [← k1, ev_deck_deck, neg_add_cancel, ev_deck_zero]
    have hnbx : ¬Bef (up (-n) x) y s0 u := by
      rcases lt_or_eq_of_le hu1 with hlt | heq
      · exact (h1.contacts (-n) s0 u (ev_adm_neg hk) h0.hs hu0.le hlt hback).1
      · rw [heq]
        exact h1.last (-n) s0 (ev_adm_neg hk) h0.hs (heq ▸ hback)
    have hnb : ¬Bef (up n y) x u s0 := by
      intro hBf
      have k1 := ev_bef_up (-n) (bef_symm.1 hBf)
      rw [up_up, add_neg_cancel, up_zero] at k1
      exact hnbx k1
    have hO : Obeys P (up n y) x Sy Sx ((n : ℝ) * (P + β) - c) := by
      have k1 := obeys_all h (true, n) (false, 0) (by simpa using hk)
      rw [ev_cvT, ev_cvF, ev_slT, ev_slF, up_zero, ev_hgtT, ev_hgtF] at k1
      have e2 : -(((0 : ℤ) : ℝ) * (P + β)) - (c - (n : ℝ) * (P + β)) = (n : ℝ) * (P + β) - c := by
        push_cast; ring
      rwa [e2] at k1
    have hl : Low (up n y) x u s0 := by
      have k1 := low_of h (i := (true, n)) (j := (false, 0)) (s := u) (t := s0) (by simpa using hk) hu h0.hs
        (by simpa only [ev_cvF, ev_cvT, up_zero] using hc') (by simpa only [ev_cvF, ev_cvT, up_zero] using hnb)
      simpa only [ev_cvF, ev_cvT, up_zero] using k1
    have hlow := ((hO u s0 hu h0.hs hc').2 hnb).1.low e D hA
    have M2 := meet_of hP hu h0.hs (sec_up n (h.ly.sec u hu)) (h.lx.sec s0 h0.hs) hO hc' hnb hl hA
    have h3 := three (sec_up n (h.ly.sec u hu)) (h.ly.sec t0 h0.ht) (h.lx.sec s0 h0.hs) T1.toMeet M0.symm M2 (Or.inl T1)
    have hsum : (n : ℝ) * (P + β) + P * D' = ((n : ℝ) * (P + β) - c + P * D) + (c + P * D0) := by
      rw [h3.1]; push_cast; ring
    rw [he'] at hg
    exact ev_b0y e e0 hP hg h0.pos h0.small hlow hsum

/-- 3.4 (b) -/
theorem between1 (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {k : Bool × ℤ} (hk : Adm β k.2) {u : ℝ} (hu : 0 < u)
    (hy : k.1 = true → t0 ≤ u ∧ u < t1) (hx : k ≠ (false, m) ∨ u ≠ s1) (hc : cv x y k u = y t1) {e e' : Side} {D D' : ℤ}
    (hA : Arr (cv x y k) (up m x) (sl Sx Sy k) Sx u s1 e D) (hB : Arr (cv x y k) y (sl Sx Sy k) Sy u t1 e' D') :
    e = e' := by
  have hP := h.pos
  have ht1 : 0 < t1 := h0.ht.trans h1.ht
  have hnb1 : ¬Bef (up m x) y s1 t1 := h1.last m s1 h1.adm h1.hs h1.meet
  have M1 := meet_of hP h1.hs ht1 (sec_up m (h.lx.sec s1 h1.hs)) (h.ly.sec t1 ht1) (h.rule m h1.adm) h1.meet hnb1
    (ev_low h h1.adm h1.hs ht1 h1.meet hnb1) h1.arr
  by_contra hee
  have he' : e' = e.opp := ev_side_ne hee
  obtain ⟨b, n⟩ := k
  replace hk : Adm β n := hk
  cases b
  · replace hc : up n x u = y t1 := hc
    replace hA : Arr (up n x) (up m x) Sx Sx u s1 e D := hA
    replace hB : Arr (up n x) y Sx Sy u t1 e' D' := hB
    have hne : n - m ≠ 0 ∨ u ≠ s1 := hx.imp (fun hh hn => hh (by rw [sub_eq_zero.1 hn])) id
    have hadm : Adm β (n - m) := ev_adm_sub hk h1.adm
    have hself : deck (n - m) (x u) = x s1 := by
      apply (ev_deck_inj m).1
      rw [ev_deck_deck, add_sub_cancel, h1.meet]
      exact hc
    have hfree := self_free hP h.lx hadm hu h1.hs hne hself
    have hA' : Arr (up (n - m) x) x Sx Sx u s1 e D := by
      have k1 := ev_arr_up (-m) hA
      rwa [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg] at k1
    have hg := self_gap hP h.lx hadm hu h1.hs hne hself hA'
    have hO : Obeys P (up n x) (up m x) Sx Sx (((n - m : ℤ) : ℝ) * (P + β)) := by
      have k1 := obeys_up m (h.lx.rule (n - m) hadm)
      rwa [up_up, sub_add_cancel] at k1
    have hmeet : up n x u = up m x s1 := hc.trans h1.meet.symm
    have hnb : ¬Bef (up n x) (up m x) u s1 := by
      intro hBf
      have k1 := ev_bef_up (-m) hBf
      rw [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg] at k1
      exact hfree k1
    have T1 := touch_of hP hu h1.hs (sec_up n (h.lx.sec u hu)) (sec_up m (h.lx.sec s1 h1.hs)) hO hmeet hnb hA
      (lt_of_lt_of_le hP hg)
    have hnby := h1.last n u hk hu hc
    have hlow := ((h.rule n hk u t1 hu ht1 hc).2 hnby).1.low e' D' hB
    have M2 := meet_of hP hu ht1 (sec_up n (h.lx.sec u hu)) (h.ly.sec t1 ht1) (h.rule n hk) hc hnby
      (ev_low h hk hu ht1 hc hnby) hB
    have h3 := three (sec_up n (h.lx.sec u hu)) (sec_up m (h.lx.sec s1 h1.hs)) (h.ly.sec t1 ht1) T1.toMeet M1 M2
      (Or.inl T1)
    have hsum : c + (n : ℝ) * (P + β) + P * D' =
        (((n - m : ℤ) : ℝ) * (P + β) + P * D) + (c + (m : ℝ) * (P + β) + P * D1) := by
      rw [h3.1]; push_cast; ring
    rw [hsum, he'] at hlow
    exact ev_b1x e e1 hP hg h1.low h1.high hlow
  · obtain ⟨hu0, hu1⟩ := hy rfl
    replace hc : up n y u = y t1 := hc
    replace hA : Arr (up n y) (up m x) Sy Sx u s1 e D := hA
    replace hB : Arr (up n y) y Sy Sy u t1 e' D' := hB
    have hne : n ≠ 0 ∨ u ≠ t1 := Or.inr hu1.ne
    have hfree := self_free hP h.ly hk hu ht1 hne hc
    have hg := self_gap hP h.ly hk hu ht1 hne hc hB
    have T1 := touch_of hP hu ht1 (sec_up n (h.ly.sec u hu)) (h.ly.sec t1 ht1) (h.ly.rule n hk) hc hfree hB
      (lt_of_lt_of_le hP hg)
    have hadm : Adm β (m - n) := ev_adm_sub h1.adm hk
    have hmx : deck (m - n) (x s1) = y u := by
      apply (ev_deck_inj n).1
      rw [ev_deck_deck, add_sub_cancel, h1.meet]
      exact hc.symm
    have hnbx := (h1.contacts (m - n) s1 u hadm h1.hs hu0 hu1 hmx).1
    have hnb : ¬Bef (up n y) (up m x) u s1 := by
      intro hBf
      have k1 := ev_bef_up (-n) (bef_symm.1 hBf)
      rw [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg] at k1
      exact hnbx k1
    have hmeet : up n y u = up m x s1 := hc.trans h1.meet.symm
    have hij : Adm β (n - m) := ev_adm_sub hk h1.adm
    have hO : Obeys P (up n y) (up m x) Sy Sx (((n - m : ℤ) : ℝ) * (P + β) - c) := by
      have k1 := obeys_all h (true, n) (false, m) hij
      rw [ev_cvT, ev_cvF, ev_slT, ev_slF, ev_hgtT, ev_hgtF] at k1
      have e2 : -((m : ℝ) * (P + β)) - (c - (n : ℝ) * (P + β)) = ((n - m : ℤ) : ℝ) * (P + β) - c := by
        push_cast; ring
      rwa [e2] at k1
    have hl : Low (up n y) (up m x) u s1 := low_of h (i := (true, n)) (j := (false, m)) hij hu h1.hs hmeet hnb
    have hlow := ((hO u s1 hu h1.hs hmeet).2 hnb).1.low e D hA
    have M2 := meet_of hP hu h1.hs (sec_up n (h.ly.sec u hu)) (sec_up m (h.lx.sec s1 h1.hs)) hO hmeet hnb hl hA
    have h3 := three (sec_up n (h.ly.sec u hu)) (h.ly.sec t1 ht1) (sec_up m (h.lx.sec s1 h1.hs)) T1.toMeet M1.symm M2
      (Or.inl T1)
    have hsum : (n : ℝ) * (P + β) + P * D' =
        (((n - m : ℤ) : ℝ) * (P + β) - c + P * D) + (c + (m : ℝ) * (P + β) + P * D1) := by
      rw [h3.1]; push_cast; ring
    rw [he'] at hg
    exact ev_b1y e e1 hP hg h1.low h1.high hlow hsum

/-- The line of a mark: `x` for `false`, `y` for `true`. -/
private def ev_z (x y : ℝ → ℂ) (l : Bool) : ℝ → ℂ := if l then y else x

private def ev_W (Sx Sy : ℝ → ℝ → ℝ) (l : Bool) : ℝ → ℝ → ℝ := if l then Sy else Sx

private theorem ev_cvk (l : Bool) (k : ℤ) : cv x y (l, k) = up k (ev_z x y l) := rfl

private theorem ev_cv0 (l : Bool) : cv x y (l, 0) = ev_z x y l := up_zero _

private theorem ev_slz (l : Bool) (k : ℤ) : sl Sx Sy (l, k) = ev_W Sx Sy l := rfl

private theorem ev_L (h : Lines P β c x y Sx Sy) (l : Bool) : Line P β (ev_z x y l) (ev_W Sx Sy l) := by
  cases l
  · exact h.lx
  · exact h.ly

private theorem ev_adm_add {m n : ℤ} (hm : Adm β m) (hn : Adm β n) : Adm β (m + n) := by
  rcases hm with hm | hm
  · rcases hn with hn | hn
    · exact Or.inl (by rw [hm, hn, add_zero])
    · exact Or.inr hn
  · exact Or.inr hm

private theorem ev_deck_idx {k l : ℤ} {w : ℂ} (h : deck k w = deck l w) : k = l := by
  have k1 := congrArg Complex.im h
  rw [ev_deck_im, ev_deck_im] at k1
  have h2 : (0 : ℝ) < fullTurn := by
    unfold fullTurn
    positivity
  have k2 : fullTurn * (k : ℝ) = fullTurn * (l : ℝ) := by linarith
  exact_mod_cast mul_left_cancel₀ h2.ne' k2

/-- A contact of a line with its own moved copy, from the meeting. -/
private theorem ev_self_touch {z : ℝ → ℂ} {S : ℝ → ℝ → ℝ} (hP : 0 < P) (L : Line P β z S) {ka kb : ℤ}
    (hij : Adm β (ka - kb)) {ra rb : ℝ} (hra : 0 < ra) (hrb : 0 < rb) (hne : ka ≠ kb ∨ ra ≠ rb) {e : Side} {D : ℤ}
    (M : Meet (up ka z) (up kb z) S S ra rb e D) : Touch (up ka z) (up kb z) S S ra rb e D := by
  have hadm : Adm β (kb - ka) := by
    rw [← neg_sub]
    exact ev_adm_neg hij
  have hne' : kb - ka ≠ 0 ∨ rb ≠ ra := hne.imp (fun hh h0 => hh (sub_eq_zero.1 h0).symm) Ne.symm
  have hst : deck (kb - ka) (z rb) = z ra := by
    apply (ev_deck_inj ka).1
    rw [ev_deck_deck, add_sub_cancel]
    exact M.here.symm
  have hA : Arr (up (kb - ka) z) z S S rb ra e.opp (-D) := by
    have k1 := ev_arr_up (-ka) M.back
    rwa [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg] at k1
  have hg := self_gap hP L hadm hrb hra hne' hst hA
  have hnb : ¬Bef (up ka z) (up kb z) ra rb := by
    intro hB
    have k1 := ev_bef_up (-ka) hB
    rw [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg] at k1
    exact self_free hP L hadm hrb hra hne' hst (bef_symm.1 k1)
  have hO : Obeys P (up ka z) (up kb z) S S (((ka - kb : ℤ) : ℝ) * (P + β)) := by
    have k1 := obeys_up kb (L.rule (ka - kb) hij)
    rwa [up_up, sub_add_cancel] at k1
  refine touch_of hP hra hrb (sec_up ka (L.sec ra hra)) (sec_up kb (L.sec rb hrb)) hO M.here hnb M.arr
    (lt_of_lt_of_le hP (hg.trans_eq ?_))
  rw [opp_sign]
  push_cast
  ring

/-- A mark: a line and a time; on `y` the time lies between the two contacts. -/
private abbrev ev_V (t0 t1 : ℝ) (v : Bool × ℝ) : Prop := 0 < v.2 ∧ (v.1 = true → v.2 ∈ Icc t0 t1)

/-- The line of `v'` moved by `k` passes through the point of `v`. -/
private abbrev ev_R (β : ℝ) (x y : ℝ → ℂ) (v v' : Bool × ℝ) (k : ℤ) : Prop :=
  Adm β k ∧ deck k (ev_z x y v'.1 v'.2) = ev_z x y v.1 v.2

private theorem ev_nb (h : Lines P β c x y Sx Sy) (_h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {v v' : Bool × ℝ} (hv : ev_V t0 t1 v) (hv' : ev_V t0 t1 v')
    (hd : v ≠ v') {k : ℤ} (hR : ev_R β x y v v' k) : ¬Bef (ev_z x y v.1) (up k (ev_z x y v'.1)) v.2 v'.2 := by
  have hP := h.pos
  obtain ⟨l, r⟩ := v
  obtain ⟨l', r'⟩ := v'
  obtain ⟨hk, hm⟩ := hR
  have hr : 0 < r := hv.1
  have hr' : 0 < r' := hv'.1
  have mk : ev_z x y false = x := rfl
  have mk' : ev_z x y true = y := rfl
  cases l <;> cases l' <;> simp only [mk, mk'] at hm ⊢
  · have hne : k ≠ 0 ∨ r' ≠ r := Or.inr (fun hh => hd (by rw [hh]))
    exact fun hB => self_free hP h.lx hk hr' hr hne hm (bef_symm.1 hB)
  · obtain ⟨a1, a2⟩ := hv'.2 rfl
    have hm' : deck (-k) (x r) = y r' := by rw [← hm, ev_deck_deck, neg_add_cancel, ev_deck_zero]
    have hnb : ¬Bef (up (-k) x) y r r' := by
      rcases lt_or_eq_of_le (show r' ≤ t1 from a2) with hlt | heq
      · exact (h1.contacts (-k) r r' (ev_adm_neg hk) hr a1 hlt hm').1
      · rw [heq]
        exact h1.last (-k) r (ev_adm_neg hk) hr (heq ▸ hm')
    intro hB
    have k1 := ev_bef_up (-k) hB
    rw [up_up, add_neg_cancel, up_zero] at k1
    exact hnb k1
  · obtain ⟨a1, a2⟩ := hv.2 rfl
    have hnb : ¬Bef (up k x) y r' r := by
      rcases lt_or_eq_of_le (show r ≤ t1 from a2) with hlt | heq
      · exact (h1.contacts k r' r hk hr' a1 hlt hm).1
      · rw [heq]
        exact h1.last k r' hk hr' (heq ▸ hm)
    exact fun hB => hnb (bef_symm.1 hB)
  · have hne : k ≠ 0 ∨ r' ≠ r := Or.inr (fun hh => hd (by rw [hh]))
    exact fun hB => self_free hP h.ly hk hr' hr hne hm (bef_symm.1 hB)

private theorem ev_node_meet (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {v v' : Bool × ℝ} (hv : ev_V t0 t1 v) (hv' : ev_V t0 t1 v')
    (hd : v ≠ v') {k : ℤ} (hR : ev_R β x y v v' k) {e : Side} {D : ℤ}
    (hA : Arr (ev_z x y v.1) (up k (ev_z x y v'.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy v'.1) v.2 v'.2 e D) :
    Meet (ev_z x y v.1) (up k (ev_z x y v'.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy v'.1) v.2 v'.2 e D := by
  have hij : Adm β ((0 : ℤ) - k) := by
    rw [zero_sub]
    exact ev_adm_neg hR.1
  have hm : cv x y (v.1, 0) v.2 = cv x y (v'.1, k) v'.2 := by
    rw [ev_cv0, ev_cvk]
    exact hR.2.symm
  have hn : ¬Bef (cv x y (v.1, 0)) (cv x y (v'.1, k)) v.2 v'.2 := by
    rw [ev_cv0, ev_cvk]
    exact ev_nb h h0 h1 hv hv' hd hR
  have hA' : Arr (cv x y (v.1, 0)) (cv x y (v'.1, k)) (sl Sx Sy (v.1, 0)) (sl Sx Sy (v'.1, k)) v.2 v'.2 e D := by
    rw [ev_cv0, ev_cvk, ev_slz, ev_slz]
    exact hA
  have M := ev_meet h (i := (v.1, 0)) (j := (v'.1, k)) hij hv.1 hv'.1 hm hn hA'
  rwa [ev_cv0, ev_cvk, ev_slz, ev_slz] at M

private theorem ev_node_arr (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {v v' : Bool × ℝ} (hv : ev_V t0 t1 v) (hv' : ev_V t0 t1 v')
    (hd : v ≠ v') {k : ℤ} (hR : ev_R β x y v v' k) :
    ∃ e D, Arr (ev_z x y v.1) (up k (ev_z x y v'.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy v'.1) v.2 v'.2 e D := by
  have hij : Adm β ((0 : ℤ) - k) := by
    rw [zero_sub]
    exact ev_adm_neg hR.1
  have hm : cv x y (v.1, 0) v.2 = cv x y (v'.1, k) v'.2 := by
    rw [ev_cv0, ev_cvk]
    exact hR.2.symm
  have hn : ¬Bef (cv x y (v.1, 0)) (cv x y (v'.1, k)) v.2 v'.2 := by
    rw [ev_cv0, ev_cvk]
    exact ev_nb h h0 h1 hv hv' hd hR
  have k1 := ((obeys_all h (v.1, 0) (v'.1, k) hij v.2 v'.2 hv.1 hv'.1 hm).2 hn).1.ex
  rwa [ev_cv0, ev_cvk, ev_slz, ev_slz] at k1

/-- 3.6 -/
theorem pot (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) :
    ∃ T : Bool → ℝ → ℝ, ∀ (i j : Bool × ℤ) (s t : ℝ) (e : Side) (D : ℤ), Adm β (i.2 - j.2) → 0 < s → 0 < t →
      (i.1 = true → s ∈ Icc t0 t1) → (j.1 = true → t ∈ Icc t0 t1) → i ≠ j ∨ s ≠ t → cv x y i s = cv x y j t →
      Arr (cv x y i) (cv x y j) (sl Sx Sy i) (sl Sx Sy j) s t e D → T j.1 t - T i.1 s = fullTurn * D := by
  classical
  have hP := h.pos
  -- the integer of two marks at the same point
  obtain ⟨Δ, hΔ0, hΔ⟩ : ∃ Δ : Bool × ℝ → Bool × ℝ → ℤ, (∀ v, Δ v v = 0) ∧
      ∀ v v', v ≠ v' → ev_V t0 t1 v → ev_V t0 t1 v' → ∀ k, ev_R β x y v v' k →
        ∃ e, Meet (ev_z x y v.1) (up k (ev_z x y v'.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy v'.1) v.2 v'.2 e (Δ v v') := by
    refine ⟨fun v v' => if v = v' then 0 else Classical.epsilon fun D : ℤ => ∃ (k : ℤ) (e : Side), Adm β k ∧
      Meet (ev_z x y v.1) (up k (ev_z x y v'.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy v'.1) v.2 v'.2 e D,
      fun v => ite_eq_left rfl, fun v v' hd hv hv' k hR => ?_⟩
    obtain ⟨e, D, hA⟩ := ev_node_arr h h0 h1 hv hv' hd hR
    have M := ev_node_meet h h0 h1 hv hv' hd hR hA
    have hex : ∃ D : ℤ, ∃ (k : ℤ) (e : Side), Adm β k ∧
        Meet (ev_z x y v.1) (up k (ev_z x y v'.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy v'.1) v.2 v'.2 e D :=
      ⟨D, k, e, hR.1, M⟩
    obtain ⟨k', e', -, M'⟩ := Classical.epsilon_spec hex
    have hkk : k' = k := ev_deck_idx (M'.here.symm.trans M.here)
    rw [hkk] at M'
    refine ⟨e', ?_⟩
    simp only [ite_eq_right hd]
    exact M'
  have Rself : ∀ v, ev_R β x y v v 0 := fun v => ⟨Or.inl rfl, ev_deck_zero _⟩
  have Rsymm : ∀ v v' k, ev_R β x y v v' k → ev_R β x y v' v (-k) := fun v v' k hR =>
    ⟨ev_adm_neg hR.1, by rw [← hR.2, ev_deck_deck, neg_add_cancel, ev_deck_zero]⟩
  have Rtrans : ∀ u v w k l, ev_R β x y u v k → ev_R β x y v w l → ev_R β x y u w (k + l) := fun u v w k l a b =>
    ⟨ev_adm_add a.1 b.1, by rw [← ev_deck_deck, b.2, a.2]⟩
  have hanti : ∀ v v', ev_V t0 t1 v → ev_V t0 t1 v' → ∀ k, ev_R β x y v v' k → Δ v' v = -Δ v v' := by
    intro v v' hv hv' k hR
    by_cases hd : v = v'
    · rw [hd, hΔ0, neg_zero]
    obtain ⟨e, M⟩ := hΔ v v' hd hv hv' k hR
    obtain ⟨e2, M2⟩ := hΔ v' v (Ne.symm hd) hv' hv (-k) (Rsymm v v' k hR)
    have A1 : Arr (up k (ev_z x y v'.1)) (ev_z x y v.1) (ev_W Sx Sy v'.1) (ev_W Sx Sy v.1) v'.2 v.2 e2 (Δ v' v) := by
      have k1 := ev_arr_up k M2.arr
      rwa [up_up, neg_add_cancel, up_zero] at k1
    have hij : Adm β (k - (0 : ℤ)) := by
      rw [sub_zero]
      exact hR.1
    have hm : cv x y (v'.1, k) v'.2 = cv x y (v.1, 0) v.2 := by
      rw [ev_cv0, ev_cvk]
      exact M.here.symm
    have hn : ¬Bef (cv x y (v'.1, k)) (cv x y (v.1, 0)) v'.2 v.2 := by
      rw [ev_cv0, ev_cvk]
      exact fun hB => ev_nb h h0 h1 hv hv' hd hR (bef_symm.1 hB)
    have A1' : Arr (cv x y (v'.1, k)) (cv x y (v.1, 0)) (sl Sx Sy (v'.1, k)) (sl Sx Sy (v.1, 0)) v'.2 v.2 e2 (Δ v' v) := by
      rw [ev_cv0, ev_cvk, ev_slz, ev_slz]
      exact A1
    have M1 := ev_meet h (i := (v'.1, k)) (j := (v.1, 0)) hij hv'.1 hv.1 hm hn A1'
    rw [ev_cv0, ev_cvk, ev_slz, ev_slz] at M1
    exact (arrF_unique M1.toF M.backF).2
  have hadd : ∀ u v w, ev_V t0 t1 u → ev_V t0 t1 v → ev_V t0 t1 w → ∀ k2 k3, ev_R β x y u v k2 → ev_R β x y u w k3 →
      Δ u w = Δ u v + Δ v w := by
    intro u v w hu hv hw k2 k3 R2 R3
    by_cases huv : u = v
    · rw [huv, hΔ0, zero_add]
    by_cases hvw : v = w
    · rw [hvw, hΔ0, add_zero]
    by_cases huw : u = w
    · have := hanti u v hu hv k2 R2
      rw [← huw, hΔ0, this, add_neg_cancel]
    have R4 : ev_R β x y v w (k3 - k2) := by
      have k1 := Rtrans v u w (-k2) k3 (Rsymm u v k2 R2) R3
      rwa [neg_add_eq_sub] at k1
    obtain ⟨e12, M2⟩ := hΔ u v huv hu hv k2 R2
    obtain ⟨e13, M3⟩ := hΔ u w huw hu hw k3 R3
    obtain ⟨e23, M4⟩ := hΔ v w hvw hv hw (k3 - k2) R4
    have A : Arr (up k2 (ev_z x y v.1)) (up k3 (ev_z x y w.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy w.1) v.2 w.2 e23 (Δ v w) := by
      have k1 := ev_arr_up k2 M4.arr
      rwa [up_up, sub_add_cancel] at k1
    have hij : Adm β (k2 - k3) := ev_adm_sub R2.1 R3.1
    have hm : cv x y (v.1, k2) v.2 = cv x y (w.1, k3) w.2 := by
      rw [ev_cvk, ev_cvk]
      exact M2.here.symm.trans M3.here
    have hn : ¬Bef (cv x y (v.1, k2)) (cv x y (w.1, k3)) v.2 w.2 := by
      rw [ev_cvk, ev_cvk]
      intro hB
      have k1 := ev_bef_up (-k2) hB
      rw [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg] at k1
      exact ev_nb h h0 h1 hv hw hvw R4 k1
    have A' : Arr (cv x y (v.1, k2)) (cv x y (w.1, k3)) (sl Sx Sy (v.1, k2)) (sl Sx Sy (w.1, k3)) v.2 w.2 e23 (Δ v w) := by
      rw [ev_cvk, ev_cvk, ev_slz, ev_slz]
      exact A
    have M5 := ev_meet h (i := (v.1, k2)) (j := (w.1, k3)) hij hv.1 hw.1 hm hn A'
    rw [ev_cvk, ev_cvk, ev_slz, ev_slz] at M5
    have hT : Touch (ev_z x y u.1) (up k2 (ev_z x y v.1)) (ev_W Sx Sy u.1) (ev_W Sx Sy v.1) u.2 v.2 e12 (Δ u v) ∨
        Touch (up k2 (ev_z x y v.1)) (up k3 (ev_z x y w.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy w.1) v.2 w.2 e23 (Δ v w) ∨
        Touch (ev_z x y u.1) (up k3 (ev_z x y w.1)) (ev_W Sx Sy u.1) (ev_W Sx Sy w.1) u.2 w.2 e13 (Δ u w) := by
      have two : u.1 = v.1 ∨ v.1 = w.1 ∨ u.1 = w.1 := by
        cases u.1 <;> cases v.1 <;> cases w.1 <;> simp
      have zadm : ∀ k : ℤ, Adm β k → Adm β ((0 : ℤ) - k) := fun k hk => by
        rw [zero_sub]
        exact ev_adm_neg hk
      rcases two with q | q | q
      · left
        have hne : (0 : ℤ) ≠ k2 ∨ u.2 ≠ v.2 := Or.inr (fun hh => huv (Prod.ext q hh))
        have M : Meet (up 0 (ev_z x y u.1)) (up k2 (ev_z x y u.1)) (ev_W Sx Sy u.1) (ev_W Sx Sy u.1) u.2 v.2 e12 (Δ u v) := by
          rw [up_zero]
          have k1 := M2
          rwa [← q] at k1
        have k1 := ev_self_touch hP (ev_L h u.1) (zadm k2 R2.1) hu.1 hv.1 hne M
        rw [up_zero] at k1
        rwa [← q]
      · right; left
        have hne : k2 ≠ k3 ∨ v.2 ≠ w.2 := Or.inr (fun hh => hvw (Prod.ext q hh))
        have M : Meet (up k2 (ev_z x y v.1)) (up k3 (ev_z x y v.1)) (ev_W Sx Sy v.1) (ev_W Sx Sy v.1) v.2 w.2 e23 (Δ v w) := by
          have k1 := M5
          rwa [← q] at k1
        have k1 := ev_self_touch hP (ev_L h v.1) hij hv.1 hw.1 hne M
        rwa [← q]
      · right; right
        have hne : (0 : ℤ) ≠ k3 ∨ u.2 ≠ w.2 := Or.inr (fun hh => huw (Prod.ext q hh))
        have M : Meet (up 0 (ev_z x y u.1)) (up k3 (ev_z x y u.1)) (ev_W Sx Sy u.1) (ev_W Sx Sy u.1) u.2 w.2 e13 (Δ u w) := by
          rw [up_zero]
          have k1 := M3
          rwa [← q] at k1
        have k1 := ev_self_touch hP (ev_L h u.1) (zadm k3 R3.1) hu.1 hw.1 hne M
        rw [up_zero] at k1
        rwa [← q]
    exact (three ((ev_L h u.1).sec u.2 hu.1) (sec_up k2 ((ev_L h v.1).sec v.2 hv.1))
      (sec_up k3 ((ev_L h w.1).sec w.2 hw.1)) M2 M5 M3 hT).1
  -- one mark for each class of marks at the same point
  obtain ⟨base, hbase, hsame⟩ : ∃ base : Bool × ℝ → Bool × ℝ,
      (∀ v, ev_V t0 t1 v → ev_V t0 t1 (base v) ∧ ∃ k, ev_R β x y (base v) v k) ∧
      ∀ v v' k, ev_R β x y v v' k → base v = base v' := by
    refine ⟨fun v => Classical.epsilon fun u => ev_V t0 t1 u ∧ ∃ k, ev_R β x y u v k, fun v hv => ?_,
      fun v v' k hR => ?_⟩
    · exact Classical.epsilon_spec (p := fun u => ev_V t0 t1 u ∧ ∃ k, ev_R β x y u v k) ⟨v, hv, 0, Rself v⟩
    · refine congrArg Classical.epsilon (funext fun u => propext ?_)
      constructor
      · rintro ⟨hu, l, hl⟩
        exact ⟨hu, l + k, Rtrans u v v' l k hl hR⟩
      · rintro ⟨hu, l, hl⟩
        exact ⟨hu, l + -k, Rtrans u v' v l (-k) hl (Rsymm v v' k hR)⟩
  refine ⟨fun l r => if ev_V t0 t1 (l, r) then fullTurn * ((Δ (base (l, r)) (l, r) : ℤ) : ℝ) else 0,
    fun i j s t e D hij hs ht' hi hj hne hmeet hA => ?_⟩
  have hv : ev_V t0 t1 (i.1, s) := ⟨hs, hi⟩
  have hv' : ev_V t0 t1 (j.1, t) := ⟨ht', hj⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = j.2 - i.2 := ⟨_, rfl⟩
  have hadm : Adm β k := by
    rw [hk, ← neg_sub]
    exact ev_adm_neg hij
  have hm0 : deck i.2 (ev_z x y i.1 s) = deck j.2 (ev_z x y j.1 t) := hmeet
  have hR : ev_R β x y (i.1, s) (j.1, t) k := by
    refine ⟨hadm, ?_⟩
    apply (ev_deck_inj i.2).1
    rw [ev_deck_deck, hk, add_sub_cancel]
    exact hm0.symm
  have hd : ((i.1, s) : Bool × ℝ) ≠ (j.1, t) := by
    intro hh
    obtain ⟨q1, q2⟩ := Prod.ext_iff.1 hh
    replace q1 : i.1 = j.1 := q1
    replace q2 : s = t := q2
    rw [← q1, ← q2] at hm0
    have q3 : i.2 = j.2 := ev_deck_idx hm0
    rcases hne with hne | hne
    · exact hne (Prod.ext q1 q3)
    · exact hne q2
  have hA0 : Arr (ev_z x y i.1) (up k (ev_z x y j.1)) (ev_W Sx Sy i.1) (ev_W Sx Sy j.1) s t e D := by
    have k0 : Arr (up i.2 (ev_z x y i.1)) (up j.2 (ev_z x y j.1)) (ev_W Sx Sy i.1) (ev_W Sx Sy j.1) s t e D := hA
    have k1 := ev_arr_up (-i.2) k0
    rwa [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg, ← hk] at k1
  have M1 := ev_node_meet h h0 h1 hv hv' hd hR hA0
  obtain ⟨e', M⟩ := hΔ _ _ hd hv hv' k hR
  have hD : D = Δ (i.1, s) (j.1, t) := (arrF_unique M1.toF M.toF).2
  obtain ⟨hb, kb, hRb⟩ := hbase _ hv
  have hbb := hsame _ _ k hR
  have hsum := hadd _ _ _ hb hv hv' kb (kb + k) hRb (Rtrans _ _ _ kb k hRb hR)
  show (if ev_V t0 t1 (j.1, t) then fullTurn * ((Δ (base (j.1, t)) (j.1, t) : ℤ) : ℝ) else 0) -
    (if ev_V t0 t1 (i.1, s) then fullTurn * ((Δ (base (i.1, s)) (i.1, s) : ℤ) : ℝ) else 0) = fullTurn * (D : ℝ)
  rw [ite_eq_left hv, ite_eq_left hv', ← hbb, hsum, hD]
  push_cast
  ring

end IGBlueprint.NoCross
